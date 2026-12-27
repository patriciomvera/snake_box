import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s28525 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080956280485314600) (lf 90117) (lf 90117)) (node (lf 64325524299827) (lf 1056818) (lf 64325524299827) (lf 64325524299827)) (node (lf 65426780905495) (lf 15570108452) (lf 65426780905495) (lf 65426780905495)) (lf 3514795)) (node (node (lf 113810124972175) (lf 1135014320695902262) (lf 113810124972175) (lf 113810124972175)) (node (lf 8389107765) (lf 115457848393736) (lf 8389107765) (lf 8389107765)) (node (lf 16980353229) (lf 137455328985138) (lf 16980353229) (lf 16980353229)) (lf 3424567)) (node (node (lf 10404369013426501148682) (lf 1144031966183538774) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1459212463588810756) (lf 78067876003854) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 1657395039200477232) (lf 3506545)) (node (node (lf 89464347826477860678565896) (lf 9298059819944828796958) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 131405666967751) (lf 108861718052886) (lf 131405666967751) (lf 131405666967751)) (lf 136905775456441) (lf 810737553593761820))) (node (node (node (lf 13490069641) (lf 981879287706239020) (lf 13490069641) (lf 13490069641)) (node (lf 34638307581975) (lf 2105594) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108003719927611542) (lf 127550328553510) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3227927)) (node (node (lf 114908697059469) (lf 927851487487967304) (lf 114908697059469) (lf 114908697059469)) (node (lf 4228341807) (lf 1071934786035105804) (lf 4228341807) (lf 4228341807)) (node (lf 778273) (lf 15973531718) (lf 778273) (lf 778273)) (lf 3162439)) (node (node (lf 10478164998020239958028) (lf 6346391609265000529936) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 117661570228418) (lf 1071964472983715854) (lf 117661570228418) (lf 117661570228418)) (lf 16443662547) (lf 3539321)) (node (node (lf 1417261) (lf 74769341095944) (lf 1417261) (lf 1417261)) (node (lf 7583965257) (lf 9076897045045469675542) (lf 7583965257) (lf 7583965257)) (lf 1144052860663316666) (lf 1080971123422527516))) (node (node (node (lf 15944059559941) (lf 963877534318641198) (lf 15944059559941) (lf 15944059559941)) (node (lf 8120639541) (lf 675614713312362504) (lf 8120639541) (lf 8120639541)) (node (lf 1777865) (lf 16509747238) (lf 1777865) (lf 1777865)) (lf 3473695)) (node (node (lf 14228553884) (lf 963882483530252364) (lf 14228553884) (lf 14228553884)) (node (lf 12819226783) (lf 130851279257612) (lf 12819226783) (lf 12819226783)) (node (lf 66528037642281) (lf 16779116648) (lf 66528037642281) (lf 66528037642281)) (lf 3162451)) (node (node (lf 105014032031895) (lf 7600770212876601507868) (lf 105014032031895) (lf 105014032031895)) (node (lf 114912455614601) (lf 137454926544910) (lf 114912455614601) (lf 114912455614601)) (lf 139104664330421) (lf 3539327)) (node (node (lf 130854635831471) (lf 9530515470) (lf 130854635831471) (lf 130854635831471)) (node (lf 1522266157846528083) (lf 137449288646682) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 2089087) (lf 900809546275553310))) (node (node (node (lf 918820095555379338) (lf 1135006073083625524) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 4228341787) (lf 74770146443272) (lf 4228341787) (lf 4228341787)) (node (lf 6241869901) (lf 13288128562) (lf 6241869901) (lf 6241869901)) (lf 3506473)) (node (node (lf 14563860617) (lf 1135020368882270286) (lf 14563860617) (lf 14563860617)) (node (lf 2105535) (lf 675618011847245838) (lf 2105535) (lf 2105535)) (lf 16174915757) (lf 3408225)) (node (node (lf 1315079681179164676) (lf 7379472335485979164702) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1679437) (lf 945838390623125526) (lf 1679437) (lf 1679437)) (lf 140204444672183) (lf 954852740864573456)) (node (node (lf 11879702673) (lf 2550431777) (lf 11879702673) (lf 11879702673)) (node (lf 134704470319301) (lf 15972220964) (lf 134704470319301) (lf 134704470319301)) (lf 2105599) (lf 783718705078321192)))) (node (node (node (node (lf 13020446858) (lf 1135014319756378152) (lf 13020446858) (lf 13020446858)) (node (lf 11363716799950966136882) (lf 135247849472033) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 119311441748167) (lf 2048036) (lf 119311441748167) (lf 119311441748167)) (lf 3211529)) (node (node (lf 927828394321764490) (lf 927843788759089210) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12685107381) (lf 135249057988616) (lf 12685107381) (lf 12685107381)) (node (lf 6376087639) (lf 115461874925636) (lf 6376087639) (lf 6376087639)) (lf 3375425)) (node (node (lf 120407060603019) (lf 1144034163059310682) (lf 120407060603019) (lf 120407060603019)) (node (lf 112163609419970) (lf 130851413458958) (lf 112163609419970) (lf 112163609419970)) (lf 16175194321) (lf 3342709)) (node (node (lf 127555698294953) (lf 9297978760649094119464) (lf 127555698294953) (lf 127555698294953)) (node (lf 130855844044998) (lf 9076689879462610255894) (lf 130855844044998) (lf 130855844044998)) (lf 9445854497302812229816) (lf 900827138327379996))) (node (node (node (lf 1006739467) (lf 1135014320024813612) (lf 1006739467) (lf 1006739467)) (node (lf 135802102669463) (lf 630578717172793352) (lf 135802102669463) (lf 135802102669463)) (node (lf 8120901719) (lf 13153894438) (lf 8120901719) (lf 8120901719)) (lf 3244315)) (node (node (lf 97316510998665) (lf 963880284506996808) (lf 97316510998665) (lf 97316510998665)) (node (lf 4228309023) (lf 7748308127873434304524) (lf 4228309023) (lf 4228309023)) (node (lf 663585) (lf 8560235114981610897478) (lf 663585) (lf 663585)) (lf 3342663)) (node (node (lf 103914386186381) (lf 7379409277394614468624) (lf 103914386186381) (lf 103914386186381)) (node (lf 57729259987013) (lf 9076689875064563744782) (lf 57729259987013) (lf 57729259987013)) (lf 2007157) (lf 3391869)) (node (node (lf 11879686285) (lf 675616918576742412) (lf 11879686285) (lf 11879686285)) (node (lf 14027448521) (lf 1107970178647621658) (lf 14027448521) (lf 14027448521)) (lf 1711438235534524508) (lf 1144003926019784732))) (node (node (node (lf 42334217805837) (lf 1135002774548742190) (lf 42334217805837) (lf 42334217805837)) (node (lf 1515703) (lf 7748308125674411048968) (lf 1515703) (lf 1515703)) (node (lf 52232909905947) (lf 130857453813798) (lf 52232909905947) (lf 52232909905947)) (lf 3195173)) (node (node (lf 152837887868951) (lf 1135019267223158860) (lf 152837887868951) (lf 152837887868951)) (node (lf 516157) (lf 1107962482066341900) (lf 516157) (lf 516157)) (node (lf 1621361844068098088) (lf 135256305746036) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3342675)) (node (node (lf 104464276209814) (lf 9150296715071022415900) (lf 104464276209814) (lf 104464276209814)) (node (lf 114912455598217) (lf 1071941383776059414) (lf 114912455598217) (lf 114912455598217)) (lf 1135041812513849524) (lf 756694357259911184)) (node (node (lf 3288719405) (lf 82465788272662) (lf 3288719405) (lf 3288719405)) (node (lf 120410953392339) (lf 127553684439066) (lf 120410953392339) (lf 120410953392339)) (lf 140204578889967) (lf 927831144039825438))) (node (node (node (lf 25840603766799) (lf 900827140072210486) (lf 25840603766799) (lf 25840603766799)) (node (lf 138001528610971) (lf 1044909887320277000) (lf 138001528610971) (lf 138001528610971)) (node (lf 8389369941) (lf 1107994367903711282) (lf 8389369941) (lf 8389369941)) (lf 3506477)) (node (node (lf 118759605059720) (lf 981901277938794580) (lf 118759605059720) (lf 118759605059720)) (node (lf 1515697) (lf 82472901722126) (lf 1515697) (lf 1515697)) (lf 16107798700) (lf 3514795)) (node (node (lf 161631296618535) (lf 7379481342685233922078) (lf 161631296618535) (lf 161631296618535)) (node (lf 114912724033677) (lf 1107967979624382486) (lf 114912724033677) (lf 114912724033677)) (lf 1144050661371822262) (lf 1080953530431176720)) (node (node (lf 16174686381) (lf 2105380) (lf 16174686381) (lf 16174686381)) (node (lf 14832804037) (lf 127550328553508) (lf 14832804037) (lf 14832804037)) (lf 3162371) (lf 837761900606865448)))) (node (node (node (node (lf 2483134469) (lf 819749701120606252) (lf 2483134469) (lf 2483134469)) (node (lf 1499191) (lf 17248583748) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 130857453813796) (lf 135804116164807) (lf 135804116164807)) (lf 3244303)) (node (node (lf 9346855575561) (lf 1080966176089964602) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685058221) (lf 9076842994153359736840) (lf 12685058221) (lf 12685058221)) (node (lf 6376054863) (lf 135253084520516) (lf 6376054863) (lf 6376054863)) (lf 3506497)) (node (node (lf 981871590655615114) (lf 1144046257687216240) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 47834058006599) (lf 78068681326606) (lf 47834058006599) (lf 47834058006599)) (lf 132507191877809) (lf 3309943)) (node (node (lf 385069) (lf 9371900848231422787630) (lf 385069) (lf 385069)) (node (lf 1712209) (lf 134150485868566) (lf 1712209) (lf 1712209)) (lf 140204713140443) (lf 927848736091652124))) (node (node (node (lf 122891) (lf 837765199141748782) (lf 122891) (lf 122891)) (node (lf 135252279746710) (lf 5682236760618164142088) (lf 135252279746710) (lf 135252279746710)) (node (lf 14564384981) (lf 13288128550) (lf 14564384981) (lf 14564384981)) (lf 3391773)) (node (node (lf 936828446616682632) (lf 1117002669690388552) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8523341855) (lf 7748326142271943819276) (lf 8523341855) (lf 8523341855)) (node (lf 1777873) (lf 137454927003718) (lf 1777873) (lf 1777873)) (lf 3539273)) (node (node (lf 14832607389) (lf 8855148803294062952464) (lf 14832607389) (lf 14832607389)) (node (lf 99135164195684672269221896) (lf 134149948997646) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 68727329169461) (lf 3506557)) (node (node (lf 3288719399) (lf 9396297740) (lf 3288719399) (lf 3288719399)) (node (lf 16174948557) (lf 10335076378) (lf 16174948557) (lf 16174948557)) (lf 14020102025498824769596) (lf 774708756708950046))) (node (node (node (lf 95118293049483) (lf 900818892459933748) (lf 95118293049483) (lf 95118293049483)) (node (lf 16711622837) (lf 84671522357256) (lf 16711622837) (lf 16711622837)) (node (lf 138003542139035) (lf 16779165734) (lf 138003542139035) (lf 138003542139035)) (lf 3162407)) (node (node (lf 12282224791) (lf 954876383787122766) (lf 12282224791) (lf 12282224791)) (node (lf 499745) (lf 108861046964236) (lf 499745) (lf 499745)) (node (lf 136905372803241) (lf 1108016364310675538) (lf 136905372803241) (lf 136905372803241)) (lf 3359063)) (node (node (lf 270365) (lf 7822239228152575868956) (lf 270365) (lf 270365)) (node (lf 128107132035209) (lf 891795194289356822) (lf 128107132035209) (lf 128107132035209)) (lf 66528440148023) (lf 810737552788455440)) (node (node (lf 3288703017) (lf 1107967979624341526) (lf 3288703017) (lf 3288703017)) (node (lf 1089990970954113218) (lf 16778477594) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 1153061709118619886) (lf 963877533244899358))) (node (node (node (lf 43432789794827) (lf 954863187500105782) (lf 43432789794827) (lf 43432789794827)) (node (lf 137451705688218) (lf 9127215112) (lf 137451705688218) (lf 137451705688218)) (node (lf 8389369885) (lf 16375513138) (lf 8389369885) (lf 8389369885)) (lf 3227955)) (node (node (lf 50029725442059) (lf 1135023667417153620) (lf 50029725442059) (lf 50029725442059)) (node (lf 1630403) (lf 9076473702282449567758) (lf 1630403) (lf 1630403)) (lf 140203773255855) (lf 3309929)) (node (node (lf 26940786663461) (lf 7379508364282998194206) (lf 26940786663461) (lf 26940786663461)) (node (lf 13758931085) (lf 945838390623223830) (lf 13758931085) (lf 13758931085)) (lf 66528440393833) (lf 1144003925214478352)) (node (node (lf 8855234388183685070992) (lf 3355754529) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1761367) (lf 130855037599780) (lf 1761367) (lf 1761367)) (lf 3260675) (lf 927833893154439208)))) (node (node (node (node (lf 40134926016521) (lf 927836092177694764) (lf 40134926016521) (lf 40134926016521)) (node (lf 65425170161715) (lf 17248878696) (lf 65425170161715) (lf 65425170161715)) (node (lf 1108004270019068102) (lf 107756703334438) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3457297)) (node (node (lf 82209907429036952849072136) (lf 1144016570873266234) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16980091053) (lf 639588115450806284) (lf 16980091053) (lf 16980091053)) (node (lf 6375989279) (lf 9076843027138708570180) (lf 6375989279) (lf 6375989279)) (lf 3195205)) (node (node (lf 10478020867438799962124) (lf 1144052856904466556) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 118211393167559) (lf 891790796242960398) (lf 118211393167559) (lf 118211393167559)) (lf 132506789224625) (lf 3424633)) (node (node (lf 483375) (lf 9150548930943806783542) (lf 483375) (lf 483375)) (node (lf 5436465169) (lf 9076843001849941131286) (lf 5436465169) (lf 5436465169)) (lf 140204578857147) (lf 963877533110681628))) (node (node (node (lf 10403045515) (lf 927837191689322542) (lf 10403045515) (lf 10403045515)) (node (lf 3825655861) (lf 78074452492296) (lf 3825655861) (lf 3825655861)) (node (lf 14564368585) (lf 14093533222) (lf 14564368585) (lf 14564368585)) (lf 3522845)) (node (node (lf 1482909) (lf 1144024269602144328) (lf 1482909) (lf 1482909)) (node (lf 17114325179) (lf 9395535884) (lf 17114325179) (lf 17114325179)) (node (lf 1597603) (lf 135254024044626) (lf 1597603) (lf 1597603)) (lf 3490125)) (node (node (lf 86441664369572614550798358) (lf 6346391615862070296604) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 119310502125765) (lf 1071984264193310734) (lf 119310502125765) (lf 119310502125765)) (lf 139104933028083) (lf 3408255)) (node (node (lf 11142112670088899641358) (lf 78073982910478) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 16174948497) (lf 891797393312727066) (lf 16174948497) (lf 16174948497)) (lf 16980599005) (lf 878300893987373086))) (node (node (node (lf 112710479126669) (lf 963869287243235380) (lf 112710479126669) (lf 112710479126669)) (node (lf 1531963) (lf 9127100424) (lf 1531963) (lf 1531963)) (node (lf 137453719216282) (lf 13153894450) (lf 137453719216282) (lf 137453719216282)) (lf 3326247)) (node (node (lf 117659959279767) (lf 1080977171206242382) (lf 117659959279767) (lf 117659959279767)) (node (lf 96718788214909369626001440) (lf 134149814779916) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 136355549880488) (lf 137455329984628) (lf 136355549880488) (lf 136355549880488)) (lf 3391835)) (node (node (lf 29139809902597) (lf 6346436652957855711262) (lf 29139809902597) (lf 29139809902597)) (node (lf 8560226109437932765320) (lf 1107967979624366102) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1684412239320891446) (lf 900827137522073616)) (node (node (lf 7583703081) (lf 891797397272313882) (lf 7583703081) (lf 7583703081)) (node (lf 12544308438262711230532) (lf 3355754532) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 1056895) (lf 1134996726899245086))) (node (node (node (lf 9961593097067841052682) (lf 1080963977066709046) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 4094124061) (lf 107761266884616) (lf 4094124061) (lf 4094124061)) (node (lf 14832853149) (lf 130857453813810) (lf 14832853149) (lf 14832853149)) (lf 3375413)) (node (node (lf 50031738740763) (lf 1117010366271782998) (lf 50031738740763) (lf 50031738740763)) (node (lf 42336097181701) (lf 7748326143371455447054) (lf 42336097181701) (lf 42336097181701)) (lf 139654017433774) (lf 3408241)) (node (node (lf 57727112241161) (lf 7379535385880762466334) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535523106831) (lf 7305793441184017317910) (lf 44535523106831) (lf 44535523106831)) (lf 113643749955257345633878072) (lf 774708756574732316)) (node (node (lf 168229171806259) (lf 1056806) (lf 168229171806259) (lf 168229171806259)) (node (lf 47834326425623) (lf 130855171833892) (lf 47834326425623) (lf 47834326425623)) (lf 3326211) (lf 963862690173468712))))) (node (node (node (node (node (lf 17314168836) (lf 1080971124227833896) (lf 17314168836) (lf 17314168836)) (node (lf 64324987412517) (lf 2105394) (lf 64324987412517) (lf 64324987412517)) (node (lf 103366625961301253300994070) (lf 1949732) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3547567)) (node (node (lf 113811198713999) (lf 1144014371850010678) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094009373) (lf 127552476479496) (lf 4094009373) (lf 4094009373)) (node (lf 14832738461) (lf 108864805060676) (lf 14832738461) (lf 14832738461)) (lf 3359035)) (node (node (lf 102815008792731) (lf 1080983768276009050) (lf 102815008792731) (lf 102815008792731)) (node (lf 1459212463857246212) (lf 78068681310222) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 13577380161131920359472) (lf 3539313)) (node (node (lf 128104984289417) (lf 9298086841542593069086) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912858267791) (lf 7748524306153106620438) (lf 114912858267791) (lf 114912858267791)) (lf 136905641238745) (lf 819744752848519196))) (node (node (node (lf 13490266249) (lf 1080958479508570156) (lf 13490266249) (lf 13490266249)) (node (lf 65425170161703) (lf 1044950569250865185) (lf 65425170161703) (lf 65425170161703)) (node (lf 1777753) (lf 15972319270) (lf 1777753) (lf 1777753)) (lf 3277079)) (node (node (lf 97316511015049) (lf 954873083104755784) (lf 97316511015049) (lf 97316511015049)) (node (lf 4228341791) (lf 9002650696090946486284) (lf 4228341791) (lf 4228341791)) (node (lf 761945) (lf 134153707094086) (lf 761945) (lf 761945)) (lf 3211591)) (node (node (lf 10537361549) (lf 6420178585559972954128) (lf 10537361549) (lf 10537361549)) (node (lf 1646665) (lf 108861181181966) (lf 1646665) (lf 1646665)) (lf 16846348531) (lf 3187075)) (node (node (lf 3288703013) (lf 1044909887320236040) (lf 3288703013) (lf 3288703013)) (node (lf 5436416017) (lf 84665751076890) (lf 5436416017) (lf 5436416017)) (lf 1135045111048782010) (lf 1116982328255512604))) (node (node (node (lf 24740957921293) (lf 981880387217866798) (lf 24740957921293) (lf 24740957921293)) (node (lf 8120639529) (lf 675614713446580232) (lf 8120639529) (lf 8120639529)) (node (lf 2040025) (lf 2048038) (lf 2040025) (lf 2040025)) (lf 3490079)) (node (node (lf 1237015) (lf 981896879892283468) (lf 1237015) (lf 1237015)) (node (lf 17114325167) (lf 1107962482066243596) (lf 17114325167) (lf 17114325167)) (node (lf 62129453998121) (lf 16376512628) (lf 62129453998121) (lf 62129453998121)) (lf 3195219)) (node (node (lf 105014032031887) (lf 7822131141761518780444) (lf 105014032031887) (lf 105014032031887)) (node (lf 128107668906183) (lf 693636808537489430) (lf 128107668906183) (lf 128107668906183)) (lf 1135043461982863572) (lf 734172510832263184)) (node (node (lf 130853696299150) (lf 1044913185855119374) (lf 130853696299150) (lf 130853696299150)) (node (lf 185823237144659) (lf 107762474844186) (lf 185823237144659) (lf 185823237144659)) (lf 1720445434923499582) (lf 900827138461597726))) (node (node (node (lf 918828891648401546) (lf 1144013272338382900) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3959840795) (lf 882780298319020040) (lf 3959840795) (lf 3959840795)) (node (lf 8389369947) (lf 945864778902454322) (lf 8389369947) (lf 8389369947)) (lf 3522857)) (node (node (lf 1515657) (lf 1144027565989544014) (lf 1515657) (lf 1515657)) (node (lf 1548473) (lf 675618011981463566) (lf 1548473) (lf 1548473)) (lf 16980222125) (lf 3440993)) (node (node (lf 1315079681447600132) (lf 7527046288075924013086) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1495245659191222284) (lf 1044917583901671446) (lf 1495245659191222284) (lf 1495245659191222284)) (lf 136905775308983) (lf 963859940119330832)) (node (node (lf 16174686383) (lf 3355738145) (lf 16174686383) (lf 16174686383)) (node (lf 14295916741) (lf 135247849373732) (lf 14295916741) (lf 14295916741)) (lf 2105597) (lf 878297596123529256)))) (node (node (node (node (lf 872488965) (lf 1144006675268616232) (lf 872488965) (lf 872488965)) (node (lf 11363716799950966136868) (lf 16777625633) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 119311441748119) (lf 1044950569250865188) (lf 119311441748119) (lf 119311441748119)) (lf 3293449)) (node (node (lf 927837190414786698) (lf 954865386523361338) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12685107373) (lf 16778330120) (lf 12685107373) (lf 12685107373)) (node (lf 6376087631) (lf 127556503011396) (lf 6376087631) (lf 6376087631)) (lf 3408193)) (node (node (lf 120409073885339) (lf 1117024659922944112) (lf 120409073885339) (lf 120409073885339)) (node (lf 116561655931074) (lf 1098956382188896270) (lf 116561655931074) (lf 116561655931074)) (lf 16175194289) (lf 3211639)) (node (node (lf 127555161366664) (lf 8043681228427855724584) (lf 127555161366664) (lf 127555161366664)) (node (lf 114363102445710) (lf 115458787917846) (lf 114363102445710) (lf 114363102445710)) (lf 9445854497302006923448) (lf 918823944650850332))) (node (node (node (lf 1812045835) (lf 1144008874291871788) (lf 1812045835) (lf 1812045835)) (node (lf 135802505322647) (lf 7231754255613330292744) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973385289) (lf 1044942872669356070) (lf 5973385289) (lf 5973385289)) (lf 3277083)) (node (node (lf 114908697043081) (lf 981894680869027912) (lf 114908697043081) (lf 114908697043081)) (node (lf 8523341879) (lf 9076473701182937939980) (lf 8523341879) (lf 8523341879)) (node (lf 106390194915959185433296928) (lf 1071984267951407174) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3424585)) (node (node (lf 121506572230797) (lf 7526983229984559317008) (lf 121506572230797) (lf 121506572230797)) (node (lf 40136939708425) (lf 115458251046926) (lf 40136939708425) (lf 40136939708425)) (lf 68727597867093) (lf 3416479)) (node (node (lf 12684992653) (lf 76974471397388) (lf 12684992653) (lf 12684992653)) (node (lf 16174948559) (lf 137449288531994) (lf 16174948559) (lf 16174948559)) (lf 1711438235534524476) (lf 1144021518205829148))) (node (node (node (lf 81000834017453136196747268) (lf 1144009973803499566) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16711622839) (lf 8559964864919107715080) (lf 16711622839) (lf 16711622839)) (node (lf 12765570287955625000986) (lf 1108013059601661990) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3260709)) (node (node (lf 152837888065559) (lf 1135019269370642508) (lf 152837888065559) (lf 152837888065559)) (node (lf 516145) (lf 137448349122572) (lf 516145) (lf 516145)) (node (lf 1621357445551554600) (lf 16779214964) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3375445)) (node (node (lf 104464276209806) (lf 9297870667660967264284) (lf 104464276209806) (lf 104464276209806)) (node (lf 128107668906181) (lf 9076491721079005593622) (lf 128107668906181) (lf 128107668906181)) (lf 2023543) (lf 878294295977984016)) (node (node (lf 3288719401) (lf 882787994900373526) (lf 3288719401) (lf 3288719401)) (node (lf 981902380739748034) (lf 15973171226) (lf 981902380739748034) (lf 981902380739748034)) (lf 140204578889919) (lf 954852741804097566))) (node (node (node (lf 43432789811215) (lf 918834390481076278) (lf 43432789811215) (lf 43432789811215)) (node (lf 104466222637210) (lf 130851010822152) (lf 104466222637210) (lf 104466222637210)) (node (lf 6241820701) (lf 14093533234) (lf 6241820701) (lf 6241820701)) (lf 3457327)) (node (node (lf 1269787) (lf 1080980469741125716) (lf 1269787) (lf 1269787)) (node (lf 2105521) (lf 7748308128972945932302) (lf 2105521) (lf 2105521)) (lf 16913105068) (lf 3539297)) (node (node (lf 161631833489447) (lf 7527055295275178770462) (lf 161631833489447) (lf 161631833489447)) (node (lf 14027432077) (lf 882787994900512790) (lf 14027432077) (lf 14027432077)) (lf 1117028513516011702) (lf 1116982327450206224)) (node (node (lf 11879653521) (lf 115454224138273) (lf 11879653521) (lf 11879653521)) (node (lf 16443482325) (lf 135247849472036) (lf 16443482325) (lf 16443482325)) (lf 3187075) (lf 900812295390167080)))) (node (node (node (node (lf 4630618117) (lf 837764099630121004) (lf 4630618117) (lf 4630618117)) (node (lf 31339772796967) (lf 1107993268392067105) (lf 31339772796967) (lf 31339772796967)) (node (lf 118211661586583) (lf 1108013059601661988) (lf 118211661586583) (lf 118211661586583)) (lf 3260687)) (node (node (lf 82208726765350394861289480) (lf 1116994973108994106) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12685058205) (lf 1126027459319103496) (lf 12685058205) (lf 12685058205)) (node (lf 8523604055) (lf 16778821700) (lf 8523604055) (lf 8523604055)) (lf 3522881)) (node (node (lf 981886983818403978) (lf 1135043456478969976) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 179225630408775) (lf 9529769998) (lf 179225630408775) (lf 179225630408775)) (lf 16175145169) (lf 3342711)) (node (node (lf 3959791627) (lf 9298059833138968330294) (lf 3959791627) (lf 3959791627)) (node (lf 5436465229) (lf 135249997512726) (lf 5436465229) (lf 5436465229)) (lf 140204713140411) (lf 954852741669879836))) (node (node (node (lf 221195) (lf 900815593925050414) (lf 221195) (lf 221195)) (node (lf 1107989974287310998) (lf 639585916427550728) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14564384969) (lf 945864778902454310) (lf 14564384969) (lf 14564384969)) (lf 3440925)) (node (node (lf 936845489248256140) (lf 1135017068199903304) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12819325111) (lf 1125984578633416716) (lf 12819325111) (lf 12819325111)) (node (lf 140752254075088) (lf 127557442535506) (lf 140752254075088) (lf 140752254075088)) (lf 3391821)) (node (node (lf 990895282651873420) (lf 9297870661063897497616) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 99135754527527676485877768) (lf 135249460641806) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1675407239156768820) (lf 3539325)) (node (node (lf 3288719375) (lf 675618011645919246) (lf 3288719375) (lf 3288719375)) (node (lf 14027432081) (lf 945840589646381082) (lf 14027432081) (lf 14027432081)) (lf 16980599029) (lf 878296495940796446))) (node (node (node (lf 112710479093899) (lf 918833290969448500) (lf 112710479093899) (lf 112710479093899)) (node (lf 1515689) (lf 74770146426888) (lf 1515689) (lf 1515689)) (node (lf 138003407855771) (lf 1108019656671526950) (lf 138003407855771) (lf 138003407855771)) (lf 3211559)) (node (node (lf 14429708439) (lf 963883580894396494) (lf 14429708439) (lf 14429708439)) (node (lf 1056829) (lf 115458116829196) (lf 1056829) (lf 1056829)) (node (lf 132506789159081) (lf 1099009166532313192) (lf 132506789159081) (lf 132506789159081)) (lf 3424599)) (node (node (lf 270353) (lf 9297978754052024352796) (lf 270353) (lf 270353)) (node (lf 128107668906121) (lf 10066624534) (lf 128107668906121) (lf 128107668906121)) (lf 69826975031351) (lf 819744752043212816)) (node (node (lf 3288702993) (lf 1107967980363235350) (lf 3288702993) (lf 3288702993)) (node (lf 1744981) (lf 1126015365898977306) (lf 1744981) (lf 1744981)) (lf 1153061709118619838) (lf 981874339568369694))) (node (node (node (lf 43433863536651) (lf 963870386754863158) (lf 43433863536651) (lf 43433863536651)) (node (lf 1548349) (lf 945830694041829384) (lf 1548349) (lf 1548349)) (node (lf 14832853205) (lf 16509747250) (lf 14832853205) (lf 14832853205)) (lf 3277107)) (node (node (lf 50031738724379) (lf 1144030864524427348) (lf 50031738724379) (lf 50031738724379)) (node (lf 1728707) (lf 693632410356760590) (lf 1728707) (lf 1728707)) (lf 139654084813006) (lf 3342697)) (node (node (lf 31338833174565) (lf 7379517371482252951582) (lf 31338833174565) (lf 31338833174565)) (node (lf 14832738445) (lf 130851950444566) (lf 14832738445) (lf 14832738445)) (lf 113643749955258445950943288) (lf 734173611149213724)) (node (node (lf 32439284441139) (lf 107756703236129) (lf 32439284441139) (lf 32439284441139)) (node (lf 48934106587207) (lf 13288128548) (lf 48934106587207) (lf 48934106587207)) (lf 3285391) (lf 927848736896958504)))) (node (node (node (node (lf 9740205152083120300036) (lf 954857689941966892) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 30239992635415) (lf 1949729) (lf 30239992635415) (lf 30239992635415)) (node (lf 972895731106496662) (lf 108856349179942) (lf 972895731106496662) (lf 972895731106496662)) (lf 3490065)) (node (node (lf 82209907429036952849055752) (lf 918844286085726280) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16980091037) (lf 639588116256112652) (lf 16980091037) (lf 16980091037)) (node (lf 8523603999) (lf 1099009164116394052) (lf 8523603999) (lf 8523603999)) (lf 3227973)) (node (node (lf 10478164982626875817996) (lf 5829873768000938803216) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 963883583378350274) (lf 9529868302) (lf 963883583378350274) (lf 963883583378350274)) (lf 9445818464106941382832) (lf 3449251)) (node (node (lf 385035) (lf 9298239977124063477814) (lf 385035) (lf 385035)) (node (lf 5436448841) (lf 1099009161029386262) (lf 5436448841) (lf 5436448841)) (lf 140204578660539) (lf 981874339434151964))) (node (node (node (lf 84671925944459) (lf 927848737299611694) (lf 84671925944459) (lf 84671925944459)) (node (lf 3825655849) (lf 8559928836122088685576) (lf 3825655849) (lf 3825655849)) (node (lf 16711885013) (lf 15570108454) (lf 16711885013) (lf 16711885013)) (lf 3359007)) (node (node (lf 1745053) (lf 927853684363739212) (lf 1745053) (lf 1745053)) (node (lf 12819292335) (lf 130851279241228) (lf 12819292335) (lf 12819292335)) (node (lf 16241934498) (lf 16778936402) (lf 16241934498) (lf 16241934498)) (lf 3359055)) (node (node (lf 86441664369572614550798350) (lf 6420178592157042720796) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 128106595147973) (lf 9076842997451894620174) (lf 128106595147973) (lf 128106595147973)) (lf 139104933028053) (lf 3441023)) (node (node (lf 131403519221903) (lf 882783596853862414) (lf 131403519221903) (lf 131403519221903)) (node (lf 8855378520966094717072) (lf 10335174682) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 16980598973) (lf 819744752982736926))) (node (node (node (lf 112711552868493) (lf 981883685752750132) (lf 112711552868493) (lf 112711552868493)) (node (lf 4094124083) (lf 1044909887320260616) (lf 4094124083) (lf 4094124083)) (node (lf 137453652033690) (lf 1044942872669356082) (lf 137453652033690) (lf 137453652033690)) (lf 3375401)) (node (node (lf 1237129) (lf 1080977173353726030) (lf 1237129) (lf 1237129)) (node (lf 1564861) (lf 135249326424076) (lf 1564861) (lf 1564861)) (node (lf 131957033337000) (lf 137455464202358) (lf 131957033337000) (lf 131957033337000)) (lf 3440987)) (node (node (lf 29140078338053) (lf 6641584558137745408030) (lf 29140078338053) (lf 29140078338053)) (node (lf 8560262138234951729288) (lf 882787994900414486) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1684415537855774774) (lf 918823943845543952)) (node (node (lf 7583703057) (lf 10335035418) (lf 7583703057) (lf 7583703057)) (node (lf 119311307530437) (lf 107756703236132) (lf 119311307530437) (lf 119311307530437)) (lf 1056893) (lf 1135014319085289502))) (node (node (node (lf 96216999387275) (lf 1080971125167358006) (lf 96216999387275) (lf 96216999387275)) (node (lf 8389107771) (lf 8560172030501967134728) (lf 8389107771) (lf 8389107771)) (node (lf 14832804045) (lf 1108013059601662002) (lf 14832804045) (lf 14832804045)) (lf 3391797)) (node (node (lf 50031738707979) (lf 1135024764781297750) (lf 50031738707979) (lf 50031738707979)) (node (lf 46734143692805) (lf 8559982882616152113166) (lf 46734143692805) (lf 46734143692805)) (lf 1974385) (lf 3441009)) (node (node (lf 57727112224777) (lf 7527109338470707314718) (lf 57727112224777) (lf 57727112224777)) (node (lf 52232104501263) (lf 107762206408726) (lf 52232104501263) (lf 52232104501263)) (lf 136905775554793) (lf 878296495806578716)) (node (node (lf 1482805) (lf 127550328455201) (lf 1482805) (lf 1482805)) (node (lf 65426781003799) (lf 1107994367903711268) (lf 65426781003799) (lf 65426781003799)) (lf 3350935) (lf 963877533915988008))))) (node (node (node (node (node (lf 1335435) (lf 1116985077504344104) (lf 1335435) (lf 1335435)) (node (lf 64325255864357) (lf 15972319265) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215151126) (lf 16375513124) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3383707)) (node (node (lf 113811198828687) (lf 900822190994817082) (lf 113811198828687) (lf 113811198828687)) (node (lf 8389107757) (lf 15973023752) (lf 8389107757) (lf 8389107757)) (node (lf 16980353181) (lf 7748524331441874059332) (lf 16980353181) (lf 16980353181)) (lf 3391803)) (node (node (lf 120407194837147) (lf 1117012565295038554) (lf 120407194837147) (lf 120407194837147)) (node (lf 117111747322053) (lf 9529753614) (lf 117111747322053) (lf 117111747322053)) (lf 13577380161131920359472) (lf 3178869)) (node (node (lf 128105521160329) (lf 9298113863140357341214) (lf 128105521160329) (lf 128105521160329)) (node (lf 131405666967695) (lf 8560181045397803286550) (lf 131405666967695) (lf 131405666967695)) (lf 9445854497302812360920) (lf 837759151358033948))) (node (node (node (lf 109962438246537) (lf 1116987276527599660) (lf 109962438246537) (lf 109962438246537)) (node (lf 65424633159703) (lf 1108013059601661985) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401685) (lf 134148203626534) (lf 5973401685) (lf 5973401685)) (lf 3293463)) (node (node (lf 114908697059465) (lf 954873085252239432) (lf 114908697059465) (lf 114908697059465)) (node (lf 8523341883) (lf 9076437672385918910476) (lf 8523341883) (lf 8523341883)) (node (lf 761889) (lf 135253218738246) (lf 761889) (lf 761889)) (lf 3260743)) (node (node (lf 12684861595) (lf 6641539514444890226704) (lf 12684861595) (lf 12684861595)) (node (lf 44535120453701) (lf 8560181040999756775438) (lf 44535120453701) (lf 44535120453701)) (lf 16577880275) (lf 3219847)) (node (node (lf 3020201997) (lf 639588115115261964) (lf 3020201997) (lf 3020201997)) (node (lf 7583965201) (lf 10335059994) (lf 7583965201) (lf 7583965201)) (lf 1144052310303523002) (lf 1134996726765027356))) (node (node (node (lf 42333143965709) (lf 1080959579020197934) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416639157) (lf 675614714251886600) (lf 12416639157) (lf 12416639157)) (node (lf 1794139) (lf 130855977238566) (lf 1794139) (lf 1794139)) (lf 3522847)) (node (node (lf 47832447049751) (lf 1080976071694614604) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114325151) (lf 9395650572) (lf 17114325151) (lf 17114325151)) (node (lf 66527500509225) (lf 16510730358) (lf 66527500509225) (lf 66527500509225)) (lf 3277139)) (node (node (lf 105014031999119) (lf 7895918118056491204636) (lf 105014031999119) (lf 105014031999119)) (node (lf 128106595147913) (lf 693636809342795798) (lf 128106595147913) (lf 128106595147913)) (lf 1135043461982863540) (lf 734173610343907344)) (node (node (lf 130854635823246) (lf 130851413434382) (lf 130854635823246) (lf 130854635823246)) (node (lf 185823505580115) (lf 108861986488346) (lf 185823505580115) (lf 185823505580115)) (lf 1720445434923302974) (lf 918823944785068062))) (node (node (node (lf 918828892453707914) (lf 837769597188259894) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11584834534455804051482) (lf 891787497707978760) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6241869853) (lf 1044943972181000242) (lf 6241869853) (lf 6241869853)) (lf 3244331)) (node (node (lf 1777801) (lf 963886879429279828) (lf 1777801) (lf 1777801)) (node (lf 1548465) (lf 675618012786769934) (lf 1548465) (lf 1548465)) (lf 16913400012) (lf 3473761)) (node (node (lf 30239724216359) (lf 7822194193255813709854) (lf 30239724216359) (lf 30239724216359)) (node (lf 12249052440094493409292) (lf 130851950346262) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 140204310192311) (lf 963877532305375248)) (node (node (lf 11879686313) (lf 107756703219745) (lf 11879686313) (lf 11879686313)) (node (lf 16443416787) (lf 409636) (lf 16443416787) (lf 16443416787)) (lf 2105593) (lf 810740302842593320)))) (node (node (node (node (lf 2483101701) (lf 783720904101576748) (lf 2483101701) (lf 2483101701)) (node (lf 16443220149) (lf 13153894433) (lf 16443220149) (lf 16443220149)) (node (lf 119311441649815) (lf 130855977238564) (lf 119311441649815) (lf 119311441649815)) (lf 3244301)) (node (node (lf 927837191354310794) (lf 963872585778118714) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12685107357) (lf 1071984263790657544) (lf 12685107357) (lf 12685107357)) (node (lf 8523604059) (lf 15973515332) (lf 8523604059) (lf 8523604059)) (lf 3440961)) (node (node (lf 120409073901723) (lf 1135039058432458864) (lf 120409073901723) (lf 120409073901723)) (node (lf 116561924366530) (lf 1107963581577854990) (lf 116561924366530) (lf 116561924366530)) (lf 132507192074449) (lf 3252619)) (node (node (lf 127555698237576) (lf 9371900844932887904296) (lf 127555698237576) (lf 127555698237576)) (node (lf 130855844044942) (lf 127553416003606) (lf 130855844044942) (lf 130855844044942)) (lf 9445854496202495295672) (lf 918841536836894748))) (node (node (node (lf 106507) (lf 810743601377476654) (lf 106507) (lf 106507)) (node (lf 104465954168982) (lf 76974940848136) (lf 104465954168982) (lf 104465954168982)) (node (lf 8120901717) (lf 130855037599782) (lf 8120901717) (lf 8120901717)) (lf 3293467)) (node (node (lf 114910844559501) (lf 1080973872671359048) (lf 114910844559501) (lf 114910844559501)) (node (lf 4228243487) (lf 7231817308207136849932) (lf 4228243487) (lf 4228243487)) (node (lf 1810649) (lf 9076843028238220197958) (lf 1810649) (lf 1810649)) (lf 3457353)) (node (node (lf 12684861581) (lf 7822131135164449013776) (lf 12684861581) (lf 12684861581)) (node (lf 57729259986953) (lf 127552879132686) (lf 57729259986953) (lf 57729259986953)) (lf 68727597867061) (lf 3441021)) (node (node (lf 103365905588364) (lf 882782497342234636) (lf 103365905588364) (lf 103365905588364)) (node (lf 14027448465) (lf 84665751093274) (lf 14027448465) (lf 14027448465)) (lf 14020102025498824769596) (lf 756694358199435294))) (node (node (node (lf 86321394720907) (lf 819754099167117364) (lf 86321394720907) (lf 86321394720907)) (node (lf 12416622761) (lf 9076473698983914684424) (lf 12416622761) (lf 12416622761)) (node (lf 1558297154291458074) (lf 134156391448614) (lf 1558297154291458074) (lf 1558297154291458074)) (lf 3309861)) (node (node (lf 1252047979033116695) (lf 1144026466477916236) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 516129) (lf 107761535320076) (lf 516129) (lf 516129)) (node (lf 1621361843598065704) (lf 16779231350) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3391829)) (node (node (lf 104464276177038) (lf 9371657643955939688476) (lf 104464276177038) (lf 104464276177038)) (node (lf 119310502109321) (lf 1125984579304505366) (lf 119310502109321) (lf 119310502109321)) (lf 69827109511255) (lf 774708755769425936)) (node (node (lf 3288719377) (lf 10066599958) (lf 3288719377) (lf 3288719377)) (node (lf 1089988771796639938) (lf 134150754304026) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 140204578824383) (lf 954870333990141982))) (node (node (node (lf 43433863553039) (lf 927841589735833654) (lf 43433863553039) (lf 43433863553039)) (node (lf 137451705696443) (lf 1107960283042988040) (lf 137451705696443) (lf 137451705696443)) (node (lf 8389369933) (lf 15570108466) (lf 8389369933) (lf 8389369933)) (lf 3162419)) (node (node (lf 32437673631771) (lf 1117009266760155220) (lf 32437673631771) (lf 32437673631771)) (node (lf 1153025970829459632) (lf 8559964868217642598414) (lf 1153025970829459632) (lf 1153025970829459632)) (lf 140203907735759) (lf 3178857)) (node (node (lf 161631833538599) (lf 7822203200455068467230) (lf 161631833538599) (lf 161631833538599)) (node (lf 14832738501) (lf 891795194289471510) (lf 14832738501) (lf 14832738501)) (lf 1144050111280234678) (lf 1134996725959720976)) (node (node (lf 16174686377) (lf 127550328438817) (lf 16174686377) (lf 16174686377)) (node (lf 16443416773) (lf 13153894436) (lf 16443416773) (lf 16443416773)) (lf 3195139) (lf 900827139132686376)))) (node (node (node (node (lf 4630814725) (lf 900814494413422636) (lf 4630814725) (lf 4630814725)) (node (lf 31339772698647) (lf 17248600134) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164759) (lf 135255903092772) (lf 135804116164759) (lf 135804116164759)) (lf 3375377)) (node (node (lf 82209907356971112272592904) (lf 1135009371618508858) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16980091061) (lf 1108016359344619528) (lf 16980091061) (lf 16980091061)) (node (lf 6376054815) (lf 9076743947946906239044) (lf 6376054815) (lf 6376054815)) (lf 3547567)) (node (node (lf 981886983952621706) (lf 1144050655733727352) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 179226167279687) (lf 1044913185855160334) (lf 179226167279687) (lf 179226167279687)) (lf 16175145137) (lf 3375481)) (node (node (lf 483373) (lf 9298086854736732602422) (lf 483373) (lf 483373)) (node (lf 5436465225) (lf 16778444822) (lf 5436465225) (lf 5436465225)) (lf 139105067229371) (lf 954870333855924252))) (node (node (node (lf 9597722763) (lf 900827139535339566) (lf 9597722763) (lf 9597722763)) (node (lf 135252682399894) (lf 639585917232857096) (lf 135252682399894) (lf 135252682399894)) (node (lf 16711885015) (lf 130855171833894) (lf 16711885015) (lf 16711885015)) (lf 3473693)) (node (node (lf 936845489248256136) (lf 1135017070347386952) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12819325103) (lf 76968364376076) (lf 12819325103) (lf 12819325103)) (node (lf 1990851) (lf 15973630034) (lf 1990851) (lf 1990851)) (lf 3440973)) (node (node (lf 1302559) (lf 9297978747454954586128) (lf 1302559) (lf 1302559)) (node (lf 99135754527527676485861384) (lf 16778379278) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1675405039931916340) (lf 3359103)) (node (node (lf 4228243495) (lf 693632410155433998) (lf 4228243495) (lf 4228243495)) (node (lf 16174948553) (lf 1107970178647638042) (lf 16174948553) (lf 16174948553)) (lf 139105067245789) (lf 783715955963707422))) (node (node (node (lf 112711552835723) (lf 927840490224205876) (lf 112711552835723) (lf 112711552835723)) (node (lf 16711622825) (lf 882780298319003656) (lf 16711622825) (lf 16711622825)) (node (lf 137453719216338) (lf 137455463219238) (lf 137453719216338) (lf 137453719216338)) (lf 3260711)) (node (node (lf 14429905047) (lf 963883583041880142) (lf 14429905047) (lf 14429905047)) (node (lf 466977) (lf 127552744914956) (lf 466977) (lf 466977)) (node (lf 136904835670185) (lf 1108016365787070568) (lf 136904835670185) (lf 136904835670185)) (lf 3473751)) (node (node (lf 29140078370853) (lf 9298086840443081441308) (lf 29140078370853) (lf 29140078370853)) (node (lf 8560262142083443769540) (lf 1044917583901655062) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1684415537923154006) (lf 837759150552727568)) (node (node (lf 7583703085) (lf 84664811528218) (lf 7583703085) (lf 7583703085)) (node (lf 64327135158341) (lf 1099009161297821722) (lf 64327135158341) (lf 64327135158341)) (lf 1153061709118554302) (lf 1080953531370700830))) (node (node (node (lf 43433863667727) (lf 963877534855512118) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094124085) (lf 1044909887320375304) (lf 4094124085) (lf 4094124085)) (node (lf 14832853197) (lf 2048050) (lf 14832853197) (lf 14832853197)) (lf 3309875)) (node (node (lf 32437673615371) (lf 981902377450422358) (lf 32437673615371) (lf 32437673615371)) (node (lf 1613893) (lf 693632410490978318) (lf 1613893) (lf 1613893)) (lf 139654084812974) (lf 3285391)) (node (node (lf 22542605918217) (lf 7600878300367170224158) (lf 22542605918217) (lf 22542605918217)) (node (lf 990906280989720716) (lf 1098960780235522070) (lf 990906280989720716) (lf 990906280989720716)) (lf 113643749955258445950812216) (lf 878288799225069596)) (node (node (lf 168228903354419) (lf 108856349081633) (lf 168228903354419) (lf 168228903354419)) (node (lf 65426915254295) (lf 945864778902454308) (lf 65426915254295) (lf 65426915254295)) (lf 3293443) (lf 954855490918711336)))) (node (node (node (node (lf 1188989886728839172) (lf 963864889196724268) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 65424633258023) (lf 2105582) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108004270019068054) (lf 409638) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3522833)) (node (node (lf 79724190736521) (lf 918844288233209928) (lf 79724190736521) (lf 79724190736521)) (node (lf 1564735) (lf 7305550241306580729868) (lf 1564735) (lf 1564735)) (node (lf 778333) (lf 115462009143366) (lf 778333) (lf 778333)) (lf 3293509)) (node (node (lf 10478164998020239958042) (lf 7895909104260166680592) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 113263121064130) (lf 130851413573646) (lf 113263121064130) (lf 113263121064130)) (lf 16577896691) (lf 3473785)) (node (node (lf 483339) (lf 9372080996614564446262) (lf 483339) (lf 483339)) (node (lf 7583965261) (lf 1108016360284143638) (lf 7583965261) (lf 7583965261)) (lf 1144052860663513306) (lf 981891931620196380))) (node (node (node (lf 1155085) (lf 954858789453594670) (lf 1155085) (lf 1155085)) (node (lf 8120639543) (lf 1071934785766670344) (lf 8120639543) (lf 8120639543)) (node (lf 1777877) (lf 1949734) (lf 1777877) (lf 1777877)) (lf 3408159)) (node (node (lf 1745077) (lf 954875282128011340) (lf 1745077) (lf 1745077)) (node (lf 12819292319) (lf 9395552268) (lf 12819292319) (lf 12819292319)) (node (lf 1908841) (lf 15973810280) (lf 1908841) (lf 1908841)) (lf 3440975)) (node (node (lf 86441664369572614550765582) (lf 6715326497336932417564) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 110514274869385) (lf 1099009160492515342) (lf 110514274869385) (lf 110514274869385)) (lf 139104933028021) (lf 3473791)) (node (node (lf 131404458745999) (lf 891790796242821134) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728595) (lf 1098962979258777626) (lf 1728595) (lf 1728595)) (lf 16980549853) (lf 837759151492251678))) (node (node (node (lf 112711552966797) (lf 1080962877555081268) (lf 112711552966797) (lf 112711552966797)) (node (lf 33539064487963) (lf 130851010805768) (lf 33539064487963) (lf 33539064487963)) (node (lf 1810525) (lf 130855037599794) (lf 1810525) (lf 1810525)) (lf 3408169)) (node (node (lf 1515671) (lf 1117005968225271886) (lf 1515671) (lf 1515671)) (node (lf 1564857) (lf 16778362892) (lf 1564857) (lf 1564857)) (node (lf 136355079848104) (lf 1126035163148370036) (lf 136355079848104) (lf 136355079848104)) (lf 3318163)) (node (node (lf 1315079681447624741) (lf 7379454321087469649950) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8560262142083443769480) (lf 891795194289373206) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 136905775538359) (lf 927831143100301328)) (node (node (lf 11879702701) (lf 137449288507418) (lf 11879702701) (lf 11879702701)) (node (lf 14564368595) (lf 311332) (lf 14564368595) (lf 14564368595)) (lf 1056889) (lf 1144003926154002462))) (node (node (node (lf 113809185431691) (lf 1116992774085738550) (lf 113809185431691) (lf 113809185431691)) (node (lf 4094074925) (lf 108860778528776) (lf 4094074925) (lf 4094074925)) (node (lf 16980353237) (lf 135255903092786) (lf 16980353237) (lf 16980353237)) (lf 3424565)) (node (node (lf 10404224882845128286218) (lf 1135024766928781398) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 46734412128261) (lf 1071941383239188494) (lf 46734412128261) (lf 46734412128261)) (lf 1657395039200673872) (lf 3457393)) (node (node (lf 89464347826477860678582308) (lf 7822257243650597011486) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1504253957957607438) (lf 7748515298953851863062) (lf 1504253957957607438) (lf 1504253957957607438)) (lf 136905775554777) (lf 783715955829489692)) (node (node (lf 31339638579237) (lf 15972220961) (lf 31339638579237) (lf 31339638579237)) (node (lf 65427317907527) (lf 137452241600548) (lf 65427317907527) (lf 65427317907527)) (lf 3449251) (lf 981877088682983464))))) (node (node (node (node (node (lf 1597579) (lf 1134999476013858856) (lf 1597579) (lf 1597579)) (node (lf 64325524299813) (lf 15972966450) (lf 64325524299813) (lf 64325524299813)) (node (lf 103367511432038939215052822) (lf 16509747236) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3178761)) (node (node (lf 783713206245908618) (lf 918836589504331834) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8389107741) (lf 134149546344456) (lf 8389107741) (lf 8389107741)) (node (lf 9298154428528259072156) (lf 8560181070686570725444) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3350935)) (node (node (lf 102814874558603) (lf 1135026963804553306) (lf 102814874558603) (lf 102814874558603)) (node (lf 954875284611965122) (lf 1044913185855143950) (lf 954875284611965122) (lf 954875284611965122)) (lf 16175194345) (lf 3277173)) (node (node (lf 101166882300040) (lf 9372080983420424912926) (lf 101166882300040) (lf 101166882300040)) (node (lf 131405532684431) (lf 9002902903167637831702) (lf 131405532684431) (lf 131405532684431)) (lf 9445854497302812360888) (lf 900809546141335580))) (node (node (node (lf 1138699) (lf 1135001675037114412) (lf 1138699) (lf 1138699)) (node (lf 93696104730989123407757334) (lf 630578717038575624) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973401673) (lf 135247849472038) (lf 5973401673) (lf 5973401673)) (lf 3326231)) (node (node (lf 114910844559503) (lf 963880282359513160) (lf 114910844559503) (lf 114910844559503)) (node (lf 4228309039) (lf 82472767504396) (lf 4228309039) (lf 4228309039)) (node (lf 729121) (lf 16778838086) (lf 729121) (lf 729121)) (lf 3293511)) (node (node (lf 14832345243) (lf 6862900443329807499280) (lf 14832345243) (lf 14832345243)) (node (lf 48933166964805) (lf 1071965572495360014) (lf 48933166964805) (lf 48933166964805)) (lf 16846315731) (lf 3375485)) (node (node (lf 11068316686594672459788) (lf 675616912134291468) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027448525) (lf 130852218765338) (lf 14027448525) (lf 14027448525)) (lf 2072701) (lf 1135014318951071772))) (node (node (node (lf 42334217707533) (lf 1116988376039227438) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416639145) (lf 82472499068936) (lf 12416639145) (lf 12416639145)) (node (lf 51133398278171) (lf 1108000964973576230) (lf 51133398278171) (lf 51133398278171)) (lf 3178789)) (node (node (lf 152835740385303) (lf 1117004868713644108) (lf 152835740385303) (lf 152835740385303)) (node (lf 9371806279240076607646) (lf 1044912086343630860) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1621361844068098120) (lf 2048238) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3293523)) (node (node (lf 87421510402190) (lf 8855148809891132719132) (lf 87421510402190) (lf 87421510402190)) (node (lf 128107132035269) (lf 84672461881366) (lf 128107132035269) (lf 128107132035269)) (lf 1117027414004367540) (lf 878288798419763216)) (node (node (lf 1450033) (lf 130851414220814) (lf 1450033) (lf 1450033)) (node (lf 185823505596499) (lf 115459056353306) (lf 185823505596499) (lf 185823505596499)) (lf 14093889002893308837950) (lf 918841536971112478))) (node (node (node (lf 1171471) (lf 900819991971561526) (lf 1171471) (lf 1171471)) (node (lf 138001394393243) (lf 9127116808) (lf 138001394393243) (lf 138001394393243)) (node (lf 6241820749) (lf 130855171833906) (lf 6241820749) (lf 6241820749)) (lf 3309867)) (node (node (lf 1777849) (lf 963886881576763476) (lf 1777849) (lf 1777849)) (node (lf 2105533) (lf 7305586271203111387150) (lf 2105533) (lf 2105533)) (lf 16913399980) (lf 3490145)) (node (node (lf 1324087980348211239) (lf 8855211861385427648542) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14027432133) (lf 1098960780235423766) (lf 14027432133) (lf 14027432133)) (lf 1144050661371822294) (lf 981874338628845584)) (node (node (lf 11879686289) (lf 294945) (lf 11879686289) (lf 11879686289)) (node (lf 14564368581) (lf 115454224252964) (lf 14564368581) (lf 14564368581)) (lf 2105585) (lf 819747502097350696)))) (node (node (node (node (lf 4630585349) (lf 810742501865848876) (lf 4630585349) (lf 4630585349)) (node (lf 134153036562613) (lf 13154394180) (lf 134153036562613) (lf 134153036562613)) (node (lf 135804250415255) (lf 1108000964973576228) (lf 135804250415255) (lf 135804250415255)) (lf 3211535)) (node (node (lf 1187857) (lf 981886984287633466) (lf 1187857) (lf 1187857)) (node (lf 16980091067) (lf 9003056017858387312648) (lf 16980091067) (lf 16980091067)) (node (lf 6376087583) (lf 134153572876356) (lf 6376087583) (lf 6376087583)) (lf 3473729)) (node (node (lf 837756402579759242) (lf 1135039060579942512) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1630279) (lf 137448483225614) (lf 1630279) (lf 1630279)) (lf 132507192074417) (lf 3277175)) (node (node (lf 3959808045) (lf 9297978763947629002798) (lf 3959808045) (lf 3959808045)) (node (lf 130855776862350) (lf 15973138454) (lf 130855776862350) (lf 130855776862350)) (lf 140204713140467) (lf 927831143905607708))) (node (node (node (lf 1812062219) (lf 819750800632234030) (lf 1812062219) (lf 1812062219)) (node (lf 135252682408119) (lf 8559919828922833928200) (lf 135252682408119) (lf 135252682408119)) (node (lf 8120901705) (lf 1107993268392067110) (lf 8120901705) (lf 8120901705)) (lf 3375389)) (node (node (lf 114910844559497) (lf 1080973874818842696) (lf 114910844559497) (lf 114910844559497)) (node (lf 8523341871) (lf 84671790792716) (lf 8523341871) (lf 8523341871)) (node (lf 1810641) (lf 1108016363505369158) (lf 1810641) (lf 1810641)) (lf 3490121)) (node (node (lf 14832345229) (lf 8043492064049366286352) (lf 14832345229) (lf 14832345229)) (node (lf 57729259970569) (lf 15973072910) (lf 57729259970569) (lf 57729259970569)) (lf 66528305913909) (lf 3473789)) (node (node (lf 1433647) (lf 9395511308) (lf 1433647) (lf 1433647)) (node (lf 14027432137) (lf 891797393312628762) (lf 14027432137) (lf 14027432137)) (lf 1711438235534327868) (lf 878294296917508126))) (node (node (node (lf 95117487743115) (lf 837768497676632116) (lf 95117487743115) (lf 95117487743115)) (node (lf 1515701) (lf 693629112761401352) (lf 1515701) (lf 1515701)) (node (lf 138003542139091) (lf 135255903092774) (lf 138003542139091) (lf 138003542139091)) (lf 3326245)) (node (node (lf 1252047979033116695) (lf 954876381639639118) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 499761) (lf 1126007668377944076) (lf 499761) (lf 499761)) (node (lf 136905372803273) (lf 1099009165055918162) (lf 136905372803273) (lf 136905372803273)) (lf 3424597)) (node (node (lf 270367) (lf 9297942725255005323292) (lf 270367) (lf 270367)) (node (lf 128106595131529) (lf 82465922514966) (lf 128106595131529) (lf 128106595131529)) (lf 69827109511223) (lf 783715955024183312)) (node (node (lf 7583703087) (lf 1044917583901630486) (lf 7583703087) (lf 7583703087)) (node (lf 1089990970819895490) (lf 135250265948186) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 140204310388927) (lf 963859941058854942))) (node (node (node (lf 25840603750411) (lf 927848737836482614) (lf 25840603750411) (lf 25840603750411)) (node (lf 137451571470490) (lf 137448080588808) (lf 137451571470490) (lf 137451571470490)) (node (lf 6241755165) (lf 1949746) (lf 6241755165) (lf 6241755165)) (lf 3195187)) (node (node (lf 50029859676187) (lf 1135023665269669972) (lf 50029859676187) (lf 50029859676187)) (node (lf 1614019) (lf 1071939184215900174) (lf 1614019) (lf 1614019)) (lf 140203907735727) (lf 3211625)) (node (node (lf 1384489) (lf 9297942726354516951070) (lf 1384489) (lf 1384489)) (node (lf 121509793800333) (lf 10066739222) (lf 121509793800333) (lf 121509793800333)) (lf 2039929) (lf 1135014318145765392)) (node (node (lf 16174686353) (lf 135247849357345) (lf 16174686353) (lf 16174686353)) (node (lf 9003002018649834406084) (lf 1044942872669356068) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3219847) (lf 918826693899681832)))) (node (node (node (node (lf 1122313) (lf 918828892922937388) (lf 1122313) (lf 1122313)) (node (lf 34638307680295) (lf 1044943972181000225) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804116066455) (lf 16779165732) (lf 135804116066455) (lf 135804116066455)) (lf 3408145)) (node (node (lf 82209907429036952849072140) (lf 1135014320964337722) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12684992669) (lf 639588115316588556) (lf 12684992669) (lf 12684992669)) (node (lf 8523604047) (lf 1071984267817189444) (lf 8523604047) (lf 8523604047)) (lf 3178821)) (node (node (lf 1286173) (lf 1144052854756982908) (lf 1286173) (lf 1286173)) (node (lf 179226167328839) (lf 130851413475342) (lf 179226167328839) (lf 179226167328839)) (lf 16174948529) (lf 3408249)) (node (node (lf 368651) (lf 9298113876334496874550) (lf 368651) (lf 368651)) (node (lf 7583965263) (lf 9076743922658138800150) (lf 7583965263) (lf 7583965263)) (lf 139105067032763) (lf 963859940924637212))) (node (node (node (lf 10403029131) (lf 918829992434565166) (lf 10403029131) (lf 10403029131)) (node (lf 1515577) (lf 7305550239107557474312) (lf 1515577) (lf 1515577)) (node (lf 1777879) (lf 1107994367903711270) (lf 1777879) (lf 1777879)) (lf 3490077)) (node (node (lf 936845489248239752) (lf 1144024267454660680) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12819325087) (lf 882782497342259212) (lf 12819325087) (lf 12819325087)) (node (lf 1990819) (lf 134154512400466) (lf 1990819) (lf 1990819)) (lf 3457357)) (node (node (lf 17044242358287) (lf 6198817663272125448220) (lf 17044242358287) (lf 17044242358287)) (node (lf 114912455614661) (lf 1071972169565224974) (lf 114912455614661) (lf 114912455614661)) (lf 1675407238955171892) (lf 3383707)) (node (node (lf 3154436111) (lf 78067741761550) (lf 3154436111) (lf 3154436111)) (node (lf 14027399313) (lf 137449288548378) (lf 14027399313) (lf 14027399313)) (lf 139105067245757) (lf 810737553727979550))) (node (node (node (lf 95118293082253) (lf 954862087988478004) (lf 95118293082253) (lf 95118293082253)) (node (lf 2039993) (lf 891787497707962376) (lf 2039993) (lf 2039993)) (node (lf 120960977617050) (lf 891820483057057842) (lf 120960977617050) (lf 120960977617050)) (lf 3309863)) (node (node (lf 118209782210711) (lf 981897979403911246) (lf 118209782210711) (lf 118209782210711)) (node (lf 401441) (lf 15973056524) (lf 401441) (lf 401441)) (node (lf 136355549880520) (lf 137454927282280) (lf 136355549880520) (lf 136355549880520)) (lf 3359067)) (node (node (lf 24741763391493) (lf 9372080982320913285148) (lf 24741763391493) (lf 24741763391493)) (node (lf 7969930299079227113608) (lf 130851950329878) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1684415537923153974) (lf 900809545336029200)) (node (node (lf 3288670225) (lf 84671052791834) (lf 3288670225) (lf 3288670225)) (node (lf 12544308438262711230546) (lf 1126034057596928026) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 1153061708850118846) (lf 1116982328389730334))) (node (node (node (lf 9961448981879765196810) (lf 981884785264377910) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 4094124077) (lf 1107960283043086344) (lf 4094124077) (lf 4094124077)) (node (lf 16980353243) (lf 1108000964973576242) (lf 16980353243) (lf 16980353243)) (lf 3326259)) (node (node (lf 50029859659787) (lf 1080981569252753494) (lf 50029859659787) (lf 50029859659787)) (node (lf 46734412161093) (lf 84671925010446) (lf 46734412161093) (lf 46734412161093)) (lf 131957436039342) (lf 3375473)) (node (node (lf 57727112241189) (lf 9297978755151535980574) (lf 57727112241189) (lf 57727112241189)) (node (lf 1695823) (lf 1107967979624480790) (lf 1695823) (lf 1695823)) (lf 113643749955258445145505848) (lf 756694358065217564)) (node (node (lf 168229171789875) (lf 311329) (lf 168229171789875) (lf 168229171789875)) (node (lf 65426781003847) (lf 1044943972181000228) (lf 65426781003847) (lf 65426781003847)) (lf 3318163) (lf 954870334661230632)))) (node (node (node (node (lf 11342585993) (lf 963877534184423468) (lf 11342585993) (lf 11342585993)) (node (lf 65424633258007) (lf 17248977012) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108004270018969750) (lf 115454224252966) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3211543)) (node (node (lf 97316511015053) (lf 927851485340483656) (lf 97316511015053) (lf 97316511015053)) (node (lf 4228341815) (lf 78074720927756) (lf 4228341815) (lf 4228341815)) (node (lf 778321) (lf 127556637229126) (lf 778321) (lf 778321)) (lf 3342661)) (node (node (lf 85837127663781805736280076) (lf 6198817656675055681552) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 117661167575234) (lf 107761669537806) (lf 117661167575234) (lf 117661167575234)) (lf 16846332147) (lf 3506553)) (node (node (lf 1342104577880981514) (lf 74769206878216) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 5436448785) (lf 137454926610454) (lf 5436448785) (lf 5436448785)) (lf 1144052860663513274) (lf 1080953531236483100))) (node (node (node (lf 42334217674763) (lf 963865988708352046) (lf 42334217674763) (lf 42334217674763)) (node (lf 3825639465) (lf 9002650693891923230728) (lf 3825639465) (lf 3825639465)) (node (lf 16711885001) (lf 16375513126) (lf 16711885001) (lf 16711885001)) (lf 3440927)) (node (node (lf 14295670941) (lf 963882481382768716) (lf 14295670941) (lf 14295670941)) (node (lf 17114325175) (lf 1044912086343532556) (lf 17114325175) (lf 17114325175)) (node (lf 66528037642313) (lf 134155988795496) (lf 66528037642313) (lf 66528037642313)) (lf 3457359)) (node (node (lf 87421577519247) (lf 7379409283991684235292) (lf 87421577519247) (lf 87421577519247)) (node (lf 128107132035271) (lf 1108016359747272718) (lf 128107132035271) (lf 128107132035271)) (lf 136905641074869) (lf 3506559)) (node (node (lf 104465417232526) (lf 9529729038) (lf 104465417232526) (lf 104465417232526)) (node (lf 50033618231379) (lf 1107970178647736346) (lf 50033618231379) (lf 50033618231379)) (lf 9445872513900345000124) (lf 878304192522305566))) (node (node (node (lf 774704907479523466) (lf 1116991674574110772) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 4228341811) (lf 137448080572424) (lf 4228341811) (lf 4228341811)) (node (lf 6241869909) (lf 1107993268392067122) (lf 6241869909) (lf 6241869909)) (lf 3424553)) (node (node (lf 1777815) (lf 1135020366734786638) (lf 1777815) (lf 1777815)) (node (lf 1564849) (lf 5682272792713718054926) (lf 1564849) (lf 1564849)) (lf 16980517037) (lf 3375457)) (node (node (lf 1315075283132653572) (lf 6641602572536254922782) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 8560262142083443753096) (lf 10066640918) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 140204444672215) (lf 927848735286345744)) (node (node (lf 11879702697) (lf 137449289293850) (lf 11879702697) (lf 11879702697)) (node (lf 14832804051) (lf 127550328455204) (lf 14832804051) (lf 14832804051)) (lf 1056881) (lf 774711505823563816))) (node (node (node (lf 96217938927759) (lf 1135007172595253302) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094074909) (lf 8560181037701221892104) (lf 4094074909) (lf 4094074909)) (node (lf 14832803997) (lf 1108019656671526962) (lf 14832803997) (lf 14832803997)) (lf 3359031)) (node (node (lf 10404369013426366930954) (lf 1144031964036055126) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1459208065542299652) (lf 1125984578767634446) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 1657395039200673840) (lf 3482023)) (node (node (lf 89464347826477860678582280) (lf 9150422816960100646942) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12322848423588720590862) (lf 9076680872263355498518) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 136905775456473) (lf 878297595318222876)) (node (node (lf 33538661834789) (lf 409633) (lf 33538661834789) (lf 33538661834789)) (node (lf 65427317907479) (lf 14093533220) (lf 65427317907479) (lf 65427317907479)) (lf 3482023) (lf 981891932425502760))))))
set_option maxRecDepth 524288 in
private def p28525 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x54c6f14dbb88ca37c26d6c5df1b5935c61778d709aef10e46bb4d73875e35ca184c2ef0611146e2f3851a879b0bcc1e643cb85e60f2a670c5df19c10c1e1778306863f0bc418f431d85e20c721e7c2f3079d0f4617983d08b1b17942c645d78bc2175a2c5c5e50b1516262f285888b0f17942c345858bca16122eac5e10ba9174e2f085d28ba317842e845bf8bc616fa6b2c2ef1b75358e14b8d628cbf1c6c32f469385b212ac6b286929c4f048c08946478c8e1942344c68905b1389616c86950d25388e09f80889c4300d404e806286430bc41c383209c13027404341c5807238220e1c1c305be071270fcce90c91387605f810e82bb080c0ae4e1b84220fc47034e198ae2156236ac6bf0dfe1b5270bc66f19fd1c3e37a870e8c8f1c8c323815e9c2b339434c4e1386c21392708c16d0beb000c2fa86569c1f0fe47054e0d827e0362705c3170d47000c35187250bd9382609f808c9c0f34840b64e0586e21392701c1e701650d6e1dc81ef01690d661ac84b106b518ee1d3838a859f04ec31d87370c2a18bc04b82cf023d38061d784750965140e2ef85029bff034c0a64dfd876e02ca6fdc1cf0a0115062a0847d0b7d37e614385ae9bef10cc1d484b29beb133c268802486cb0bdc1cd83649be7053c1c980750c3312ac30c813c866310ac17b83309be3054413c80f3023904860a9804508de04826f7c1510506010c0904ded8bb611a429885b09bd7148417983e5079d37a600f80869bcf19640b54db79b6e0c0230ec61d0d2a1ac26f2c7010c371ba430d4de383b60e9404b4dd1850e05442388dd08c0305443004de185e20cf4184460188e20a1c3004ddf8e6218de374863699cf147425d464585e2148467346038c0619126eec4c10486188a6edc72d0bfb17f46ed46058c0a1b5c22646018c0204726edc6cf07ad16b614384710b5a36a42ba4dd9850e11c46ebc151024137560e0838709e51a3634682d88cff1cdc33f4dd19ba2180631b86010e6216b2318c631023d14160e785049ba703540744dd1850e04826d5c52d1b55373e25580970bfe1b9230ccdcb0dbd17fe2ff86189b9b1bdc6e5c7370c7536866d086ce9b93020c27a430d85de0c326e3c55b1b8b19bc385c7250e15370e1e18d0703e91b1636283c28be317c4001467d8cfa08226e0c4d7031136f61778dbc9b7f02fc2a14dbd87da0c3233dc52d050208242bc867b0e561c5a6ddc34f0611368e6d181609b73085c6984db79b46057a37ec5ff0df9013e02780089b6b1c74356c6ff0d5936ce355871b0df5198e30186629b63179c2f284d680ab01540044daf99ee1a826d6c1db074a14126d5c2810b6136a638b87298e561ca26d3c52b085a11a42bc83d70d9a1c5a6d2c01506061a7c32781629a4f349c0b54da38c9a1a7636e869c8cfb19f46d0c71b0e59367e0d684e69a3f0f1c362c0030d8a1bd42f846078e46181a32cc6591a3e0c526cec21b1a09366e2098d909b3300e40044d978bc212ca084c479021204ca6cac4d10b19364e0f281868d1b1c643464d9185e20c826bbc3af1aed363e31881209b1b041c0044d8b821200220d3c277034d35862558d6107b136262ec845f1ab9361e15d8d829b0b17842f384f49b07077c0df47358e6a1cdc3934d81851a0acc1764d7f857608b26b7cd6f08ad35f61748d7b85ba06fa6bcc51f097535de18283569aeb00dc0044d73860a11ec1ba4d7188e611d4186468b8d160b626b7c3cb079a149c22c4d6d85de0c2a6abcd5705b135ae17880089ad300dc02f4d678a46159a6b2c6030dd51c662fe87188c6312ac318872b0dc104666a281189ac7120c02e81329ac31b84366c72b0d991b9e30086e70955357e24985531abb12ac36f86050e6a34da334cbfb07f2303a0d3c467034d014e0298008834f069c1b286690d731ba435c4d5b831e03f26acc2d91a6e355e3448d558e6e1cd230fc7250c3d354e395867a8c531c343144d5189aa16326a7c1e5052206b26a6c71b0cf9352e29184ba9a930a441074d47852207941764d458c6e0b6430086909a870acc1354d15878e345430f4d4184a610f40744d3f85de002269ec44101d1194e68a86529a770bbc5664d35850e34d2308c70d0c21171e2ec84930b8d34e62e4856c8d071cdc341431b85e20c6a69bc5d90b8d34d62ed847105b204843458d338e5618c2698c5df0c47140c16c86fd0dfe1a3a2f9c0c70c4617cc32a816a8da31cdc3684d2f8dee1aee39b86ba9a5b0bbc25d4d2b8caa34a637a86228d4f1b743534d2799f61942692c0db083d348e33385f7800617d62fb85f48bf717ec32c4d218cb20c5c68fc5fb0d5117be2f786a3062d183e392860e9a0b34140b64d1d8d4e1b7432b4d1b862e34661e38d178d46345639286c28d2f0c0c2f5c6970bd617a62f480029a2700540b1464f8bf6193a688ccf70d8133b60018ced02c5343e0fb8d0707891b1e36e86c69a1b1bd43624d0b8676135a684c3c703f2341e36386dd0ce9341632985ef0cde07e2681cce50cdd340633785ef0ca605aa67fc21d03f133f63368cfb8e46191a67cc20303ed19ce37a867299ef1c8c34b4cf584c607e2679c035013a022a678c16119df000c676c6470e4617a2675c035001133a639286a28ccb1c343324ce788260f42672c7250ca5338e17582e1037d33861d081d90986140a66fc31906a9) (q (ReplayFast.packedGroup 6 0x3c966728ce9062a15440b54db7802a36da6e4cdc909e515762ae84ba9e47158c7474f21886a162a78fc4310792107278ec4150a4a0f3234ac2550d2905f63318e25042e05f278dc29f04721a2a78cc7290b5d3c5e23880491e2b047c6ef85ae9e27090429685748237011408d4f11857e15942e945e182f213342f0816a9e1f110c2c64f0d86e20c22785c5071e0e3c2616184f29e0f141c27b4eb188ea11ec1e743df87be030412780e89cef141c27442e185c23ac271bc2e11c6d395e1708e5682570b840954e3585c239da700c2e11c6937de1708e009b030b846fb46af85c21aba259c2e11b010bb617084b284e30b84176426f84de0b6c1384f05805217da6d1c0151b460c02781c49b05623572780c2b10b8935fe1ea8d7e9dff0f2422b4efd896e1674086859e9df71cc477cc63702393bde08f8de31deb17fc31a4e638a061bf438e4e1382f205a26eac21b03e936c67318dfa9b2b00e47114d2388260f4230ec61d0665338e00a82fe94430f541804a1f8ce607d250ec0371b29285609180c0942300546914a0387ca0f32318c54b1a6d179e14380450c610a0e0a88283009218c2175c1390c0612aa173c21d1c0d0b8617385e705d628741708a1493d30054181464f82ee05a22f3c2eb064636c22f2cd110785178e1e484548bc317ec37942eb85ce288450889e9002a179434f864f0cee280c2f185e105d609640ca859f02c6147c1018a1e8bcb179c2f18e1305fd0bae2f285e303ee33e40fd8a1f0a3e1512170c5e70bc20bac1708dd519c53bce71e83168aab15c42aa4ef182de06846cf4eef832219340af4eed805e17da33dc2410cf53bae39486909c0b36b46f28de29b3f00540af4d858dee28666aa85c485cf179c2f18e050bce178c17582e71b3d285650c8a150652284250ecd8514393ba61be8ee78d7e1cf2772cdaf06253b8e27885d69dc3092c2c54edf88e6116276ec2c102953b6e2938453079d3b6635183129daf0c8c26d4ed585763932769c1e1016d3b461fb83169d9f09ec2d88ecd8e521a2a765c3fb07853b2610e816a9d8f06dc58e4ec5856e09aa761c22502d53b061e983cc9d7f114c7384ebd84d6169275dc28904d53ae610f81f89d6f0bcc6ba4eb585e63662759c4530b493ac614881dd05d93abe1bf8d2f0a053ab62b884cc82cf08740b34eab87aa14da754c21d03e93a9e38786549cd30fec7344ea587ee0c526abcd570b893a8e27b8ea183de022a74fc44507893a761e1832307e20c7a74dc3f1062d3a661f8855a9d2f0d3c6b64e958ce617c2749c3811ccd3a462cf82bf0bad3a3e12585889d1b0e04745c33f0639398e731864c9d130cf418f423590e608c611a82dd04613a1e1318cfe9d0b0f846b64e29835e38a2741c17902d53a0619d83089cff0f7c1e74a45843a291273ec3e31ad939ee26d84d704aa162273cc1850b1139de22784b29ceb33ec6fd4e7387c20f32738c52707a1027e04f805e9cdf17ac17f4e6d8b82156a095c111025612ca735c21f1c9d39a611280ce9ccf0cdc18e4e6586760c726fdc1751bf5398e00685f69cc308940b64e5f8c3e033a6c7cd8f0e2139760db816c9cb71afc3704e5986760c7a72bcd6d061210c423d84b29cab10d42c44e538d0a1a2a728c7290df1393e10181f49c9b09241174e4b86460f4c6b64e498ab213140b54e4786520c526d3c5590aaa17641558da70b89391604e80249c870cb418a4e379c6a38da720c309061a0c8c1e98e3f862a38f668b83c29c7734a42f84e39827e021a71ac2671c6938de28f85a50b4617342db82ec9c6b09a41764e338e2e1ca42d84e318dca19b21b7c36f061938be0fd81f69c5b07ec2a34e2b86560c52714c5c109f1389e0bd8dfb801a057a2dac51f0b6a168a6fcc1f519fb33f40b14df38022057a6eec0371a7d36ae1568df29b4f1b9c39f4d95824601926c7c6c7078536262f68ce9062935fe1e18d110605354601b8e269a8f0bc46ba4d358b82155239bc5010dfa1b82395c02101691c962ad83c70b8211142d242cf82a20b3a391c1d91bb91c6e0a88d8e8233054408c41a783aa069a386c2a51b1116b62ed85ac8cf7176c33d4707848e35fa382c5db1b4d1bfe0a88d348deb177c6fd433187360cc21b2c46706c91bbe2ed8df88dd317746d545058bbe141236ec5e51b291abe1268d468d2b17946a845798bba15e22bbc5dd0aed15ce2ee8572823f054408f411d82a2047208dc151023517162ec85c48b8717642e1409382a6024a04ac153012915d62ee85748b57176c2d5409b82a6026a04bc153012d13fe2ef84fe89fb177c27e45b18bb616c22d4c5db0b5116be2ed85ae8a03177c28046398d2a18e2343c6e90d5d190e374864280071a1c00146778d0e19da313c6870c4d18b636e862c8c4b1b74312460b8dba182a35fc6ff0d7d1ade37f86b68cd71bfc33546d38e361b4a367c71b0d9d1aae38d86aa8d031c6c34046d98e561b62359c72b0d651a1639586848daf1cdc36b46ed8dea1c1a315c6f50c551836386860c8dd71c9437746098e4a1822372c7230e091b8e39186ec89571bac25546e18dca12aa36fc6e309551a4637084aa8d1f1b7c25542d98d220b622fcc68f05b1000e2fc80028bdb17b40014df185de33aa09cc14f027104ee0a7813a8133054c04c413d829e04f22a0c5e30a8137b61408dec9bc7) (ReplayFast.packedGroup 6 0x311a824d0491cd142260178137211217c270cc02f026e38642f85047a08e159a845ce691cc201bc0014e2d8ade38b2844cd29019d363e1ea8d8ea10f0fec8048eb8a10b147483e508398020d1452c50819a6e04f483fc6030e8141f62bd8546a0f715ec2b35079870e3daa83bc59d20eb0ae42eb50738a92150c1288f20a0e32d2c10d8bb4a0df086c708506d882e0c82835c2c309e21752834c5d50ad93db610d8f6ca0cf08ec13b4e6f801e0cbc737506587a60c026dac5771b6a0cca1b9c36b06e5418e00a8fde99c70d8467150618822364282fc38305d941760db864e9bbf377c377505987aa416282dc3bf01912abe0168aaea0b33cbc8285057813a01826ecc5b11bbe376282ac5d50ad13866315810099e70e1c6794d8f87f6087c6c78e18a0a70aec0df50518d921a7c827ce9d060141361318d9ca09706dc682504981ee0f1a823c56b057e1752822c4570b49092e125858ca0870adc0a44d7f87f235fa820c68f207f1aec1be503d9cbe07e281dc0cf01f207e281cc19503ed40de19490128d471a8c8095035802a004c55c5033802200b40d28cec9d370ddc74d50318b921692817c17702bd191e0bb86470c9d40761ea8f588c0b18142d74d17a026345c7ac4e3d87f20f5471e90129bab05fc33187029a07080c80e46058c0a1c9a307cdd51a06409203cc60f00f136760db8d9ca05b086c815c1752053349c0b0502582ee4092683cd07078d397e72f866ea04f172427a5025843605aa2f2c5e513d1408e10e8de69a330fe468c9012a0430ca452d501f97d205e45ec4d098d86342430f80f5019d371e10f8dc6a03b19340b1501b87aa36da7e2c32b06253b961948ee51f8940660f082708bdf0fe42f78f58a02f169c2ce501585820522809c3f906290dce1b982eca0230fc47f2500f83d207bc031500d84a21632805c289041d402668383c2a00f0cac6d1500586d602ac031500386e604bc0325001865639ba7ffc35100493ff6159827095cb17242ce4adf95ca098c56f4ffb825e03027fcc50909ed3fde0f080b49feb0e9c18e4a1f82c2287c3254e31858617520d5c1ab035209c229bce310a6d3fce2e485689fe3102418f43438686103418f4fef82ee08940b58ea79d4e38627c4c2031d510f761ee83cc8d8300547c443c18d820f027f6c3011b5e3a927f5cee506011b063608cf713d13f3e1948fce9fd315bc7934fe799f619b467c4fe5868a0c7a7f1c61f019537561018dd48ddb1bb43254fe186c228727efc03304c63a5467c4fdd87e208442b7856a9fb7098c67c4fd986c227a27ebc32b02ea368a7eac1e3037d3cc61fc8f891e6105f611d817c8c47054c311473782a61cda781c14f1e050a0e2378282825700dc09547238bba1c8a0d3c39d034d1c36246870c9f6f0a7c7db427782a609da7afc1531ebd3c6e13a8f1a9ce714847394fc183b63f020afc01102bd046e237811a9e2f0a1478b46018bb618027d2c3a51f493dc62388f70831b0fb46b6418b831a0ba40c54d398a4634e2793c5231e4d1b7612a86dc9f1f0af47c74fd3858a174a7e8c2c502991a5621f86949e1f095c787430b85de0c2a791c4351e453d1e15c8f469e4b3c942664fcf87aa3f3675283f71c793f2e007832f06013f261d680b29f8f141c26c4fc58652338a7e1c2df05d208b27e0c3a5012e37947d24fbf85be06b27dec42f097e15da7ddc4770b7d3ee60ee81be9f6f09d411c85f884ef09dc0e98e249f6b1bf42804fb3882e0c7a7d8c5270975188e0ed83a50c453ebe23185a89f5b16ac7d5ca190e4d163e28384bb1f52163c2724fa98a0e13d27d3c52508220f427d2c1db0a011cde0ed83a50e6d3bd677a809a9f47118c2264fa18af6135a7cfc57b09b10b9e1fb82e69f3b18dc6dd4f9b9df20b627ccc6911a66047278ccf190d213c0624d8f009f2f38cc2bc46ef88e21bba7cace250e0614027c9c6df1ea71b4c20249fb8bfe17e22dac4750b69057e0d2815e93473e1c7a9493f82a2054c0a7891b004224fa4d0c9fb134605dc4d049fb82ea05ec4fd49ef9412080c4f74f9188f204ca7c7c0d702913e360f380b69f1700bc0014f898066000a7c3c31f075236427c2c137018d3e0e14c81dd03593e0628f85b30b453dfe1f1830c9efb0ce46b64f7b8676136a2f7c5ef0d853de62e484f299fb000467e81f69eef15ec2a24f75823a04e46e5862e9ee7126c158813a9ee30a1c2d84f6f823e3bd404b4f6d9d2a07e27a5c3ad1e953bfe2398efe9ed70d1418e4f6985e213b41d583889ecf0b0427785d69ecb0bcc178838b096210627b1c069055a04f27b0c2f107520e2a7afc39f08ce1b7a21cc43908620c7a688c3c31a220c027aec2bf0aca175a2a0c2950a813d6e632851b077200927acc3f907853d5e1db80b49eab048c0874f5386be0c7a7a8c2c502953d3e1d680b69e9b14b45ba4f4b83c2020c0594f4986520bfa7a3c59b0ba50c2e21f843b06153b8e1618ee29e8b0afc2e94f43863a3cec6c84f41849208b2632c3b50a35316e632832b18b53cfe2b4856d086a163279ec6f109993cee2198df68abb15747704f39857a035c0a64f37811e022a79ac1e5051609c2799c31907153cb679683029e631b241e14f2f8062000a796cd11078939d60ba81691cea1942795c32909960c4c378c6a70de13ca606783170c4e1aa2793c5c90acd))) (q (q (ReplayFast.packedGroup 6 0xbf46c38923031e249c1468133034e120c49542fd829e054c492892102a2247c0aa89d5136e27240198f85025b188430886291ab601da029c153029e1d1c3a2812d00a624aa096c14f02a604b47728926834f054c0a7892d06c2008c494830705ee26ec0db89f2825b01441b08063004e00f40a9814f12420924108818f1246361c48f80db017202ec0968925125a40f40aa89311392069c17e8e3a80a30a5c82d8fa300a242ee0a9814f0e8e1d140044fa382a6053c7c88133017202ec4978485124a24b44998fa31a86249a7d1c531094a0b5416884a10b621c9c39686d71a9a08241318fa2a0b70a5c02b905b095e04ca84cc1e1037d41be146826aa0b7015c7014f2b80b241ba6d4cda90af125c617b8c9292bb25c44b08f2b12b9288e2ea8566942f0ee482d49cf942e273c1fc8a229e5705546044ee5851a350a71dce3b216d374e12490988d7309246e9403f82ee00541948ee51e560c4c7f586a908ce17ec0b48ed9007e0e741b186b90e021bd2856c2ad02753ff61228ffca1433e0423984569c931c2c6728ce907ee08747248ea4a13f3a1c0198e949fc70f9429083cd210a3f8c20f502387ee408a84cc4371ba50406017810097f32d5c60a840117f1421e0a48086a0c709d483150838772146a83ec485026541be2418132a0c708fc344505b83de02ca828c521079d40f615d81e304e140ee27484e5053211f42df5037865a3b627facd4f09b5397e72f8d6c9fc7110c2a34fdd876a13927acc12f090d3d0e26b81ed030d3cc615e822e9e0709bc13682b702213bc6069855f083939a621a855f05da3fd420c4e5f861a3cec1e74e1987aa3442376c6ed0a65097610d90a504b9374619581751bcd36ae24c8daa8e6f177c39b46238bbe188a6c7c5d91e05354e2ed8dd09a2b0e5c2824cf5849e083a352c1b7006241ba351c3d31429189e7788e2084bb3db40cc906e81f7031c1fc80fb0652346481b86a51a5219cc81d821b0d522f7400a86270d4503ee063825d01f630ea679c2f119d5031e063800f002a2964063801519ea004c55c8bdd043641341318d0518062c140d78cf299eb031c00a8bf2818f39a407d80c7218a428c62083fb043e363c1318fdd210e310c28f8cf4818f34540178f8b0be21b2433990d72146098c0fc81f7187a084469c83f1018e0f0a68ad06321ae428c589852301d63f7c7ee85b3187a17241c3859f0b3a13e47a181bd09d63426145826a99eb0f4c85e4ce38b6616725fec47509d52fee1918ce2818f00bc2f6861f026e2fec0f980c697f700bc2f88d29026e2fea312c34509b903ee25e862504ba03ec5fe801517c6430c7ac4bfd81f612f4312825d1cbe00cc79882630bee0f4c1ea867518a607dc62a81fb0cbb147c84c425d84ba03da07dc62501f612f412e801517b90976007801507f2086c85686570cea05b40b581f903ea072c12e823f030219746a9820b203a3f8c36140fb8c4a2ff428e80331e62098c2fb83d30cea38bc83e40f787f2086c67a8d0901f603dc81e4cf584360fe42f88d1f21823db2313c0f70c4e03225fec6251fba0f547984bfba0b63862360c3d500064142312c6c1018608c467a8625002a2fec5fe821f05e2003c00a84bd21aa35e4131908721060bec4334bfd802a301a5fdc0c304620ef42108bfb07f6087c43a88731af22ff2312c6c1217e428207ac3fb0c4a427c33a8eb901ea03ec68a5011835e0ddc7834fd999de37ea734d0a3186133d63608fd907aa39a486c800f21764044364867719ea436e10d8c40a0230f541e19011151143667ec83d50d8242ec850d0a3188139a67ec83d50d8239a400a90bb17f539a67ec83d50d8242ec8518c3681eb39a407a909e9fb31b046028015217e428c62946c1a1b23f6436090a1001e2f7486f83d307aa436c60250df84c6086c0fc86750d8e0f0c1f88fe514b142863609063a1462f72360c0150d8241441e983d521b63f7601990a1187d3f665f990d901860ef48318ca30b663f641e990aa8a6b0f54101853507863f740fa50dd8af63c9a86dc5b321553f662bd85230b6642ac7bb81fb1fb208442b5843108353f6600a81f51bf219d40d0869d1fb213aa86cd0d521af428c62150d5802a30227bbc51d1eed434e2d984eaa1a3087472e50cf8a0e135a866c3f71a21432e2d984e6a1930ddc7794ed799d233941898ed702d138fe1ea8e3e9a23005468850c7834213aa862d0a31875430e1fc821f1cbe0bec8568d19202619d43528eb9218334a407c80ce9cbf0fe410f909f1a1203ec07b8e5f1d7134261fc8d09078d3d667ac86c30c3e0fe410f80caa17b16cc85e50bf8066427a85ec5490a8607ec2b781f51b8b37142ac50bb84c6421a804c3f7201233fa85cc4310ad542de0a780c6a117189c2fd908aa16b141c76b50b382de136a858c3f7078542be2b78568a15b1a9c363901305f63d62855c51d0af6150a854c5b309c9189631285f6a14f141c26d50a5833a066c6824ed782de3b5a312c3fb0c49412616285d68c4b18943639048a14700cc850c2631ed9427e1fd821f0be2347c6948673019e03e475c4dc3843e0fec6e1509d9d2a3ae284dc59d0b460ae413550778b6641dc7c0509784c6425a84cc5b30a91425e10e904aa12b00bc5954101826e0402827c3d5209d424e3688406a1231a342ba508f843e41c2846c21b043e) (ReplayFast.packedGroup 6 0x25160b68d2b019d25065478a5b040629d249fc523206124ee1d38939868e0c2249bc309074e395a498c3cd1dbe0f42497c52107c224aa496c2f31f610da618483691cad24ae72f83cc925334840b4492787520ed47bc489d9136227425d49259cda1692491c05b1f1924862088ebe923b06dc3d7469786c21a5a48dc3771c151efe0088cec8f73148c2b547b38036181c2f446598cb205b23d7c5f502d11d1e00a81608e0f04f4321873f1e011bc6006817519e11b661ea90068d5b33e40068e948d0f001400384ba8cc716cc2cf4661822209aa2f0c5710bc1197e0c384da8cb7148c5724629835e067a310c1b702d118761f383e905d9184e19684cd0de20c52308c43f1d1d168621b83dc8abb10cc66f44a983d602da253c43108fa0bb2240c2950b7d0cce24b85d903b6356216ac56b0ba50b362c985d28413164c7e94193847207cc1044181885e0064262861d013105fe1d380fd86ea120427340a988c2028e0c98690809b028c026407d8d7e0df2027c311066501360a8804d029e054c48d801f126e013c3b9893f0eea12a425080fd0d7a02a40c0854b059a05fc03e42cd8ee61dd4033837f00f908ce188837e8303053c0a8804d009e054c48d87730eea060403ec07d1281060607e86bd0e7601340a8814f02a6246c00f8937009e24fc03384a9094e0b5416684a1002e060438e8577129234dc1bf894d0ac205fa0c0c6ad066606041888d37128a15944a640fd829e05440268017009e24fc0a9891b003e24dc25484a705aa1c643558233128203f40c0894d0a9615844a484c50aed08ce0a8814f0ee61dd40a9891b00fb01f400440a98ee61dd405440fd8d561c640268151029e054c48d801f126e013c49f8067049212a425382d5059a128400b81810a9634dc39e86bf06fe0c444a280fd0ac615dc4a4418182fe0ccc25e84c51292110c770417f8622251406a8230809f01340a88153029e005c02780a3123624fc00f8a17126e251c261823312823f247a581e7127624e40bf865f0df633820bfc2d705aa05fc0c081b7034a2692119c4c3029e054425484a70aba253467082bf04921c0434383330622251406a856504651576261844c8967078c829444d89520b5c16684a11b0a140a0c9c6d90899013e0278109857a0336068814c809f01340a88153029e246c3ba893f0ee6007c49b804f015312f4262894908861572027c151009a053c0a9891b003e02a4010893f009e005c0669053127606dc4e190a7138903360a8814f126e12a425382d705aa05fc32d86610cbe355434386fb06660c3c1c78151029e24dc16684a119c2251c27680cc809f04240a8814f009a054c0c980a3128a0354054804e81fb12f426289490ac63c82066c5c51299013e0a781510eea1dcc6ba815303260844829893b096626d44d98033019a188431480fd031e013c49c44b3836e27da0c9c91b1e722472084c3f11b2201340a88153029e028c48d893f128202a418889bd0212414c49d4109836e27d2083c17f0cc61c82026c04d01470af403dc24900ef0344116405383ca06b2026c0db009a0494091824902a6053c0298077124206b416f822c80ef054c0a780530e8e1d140268d8d02a602ec0a7892d017224943a3874501b601341088927031e064c4918707123e05544e490bb1b1600e449789b700ee184c69480cd07e20efc1e589ea80a702ec0268125024e048c124814f004204b402982fb0146041c084807a8147039405184a587660bb217ec2b3045904260a781071ada1294105810885f70aec80c40538042007c05d8127024612a4253814f002e014c01c8a1712b225844b2896709860bec19a86870e02338217dc2f505ee258c105c3b306e904b60f381ac8213082c17b82fa80a30efc225404d80a20134029c14f05fa42ec14b81e700ae06b2026c051009a014c04e90ba80a7014402680bb2176029401080530147053c0108307094a028c08482f70f8a1f1c00441098f9a1f2c00440a38f821f0c004407b92f2063c4b44051829e0144026812d00f6092405184b3006a029401080530416007c0d080db017202ec183822d05b60afc0848133090a168417d84a505ee2572252c9ad034a279217dc97d031e25b2105c96b031e25ea096c051009a00d40a9814f025a0a3414d82931266053c0a98927031e248c49282d505a2036c05d8707125a247c2988ded02aa056e3968d4d041504b625384a505aa0b440a9814f026602e405d8483090a2494496892b126614c46f6872d1a9a1b3c10583d902aa0bdc48f802312510146026803502a6053c0288921052e3e8a028c04d006a028c02880b3852e06b2028c01f00a1014e2418375017635b2028c0270422014406d89cc80a3053c4ac8e3b13ce053c0ac80b912bd01360a7821100a2014c00f802101b602e405d82fb004e0134096896112ca02cc183896305ee26b44e589e5002238ea059c3b31e560b94059412d829e04b40d289a702b6256c0ab8e3a82b7056c71d412d82a2054c0a789d5136e272409690b685f70144029801f017202ec06d8021029e084417e861105de1f343d787c30f7205544ea89c913ca00cc17d8e3a8c23053c028805305fa007c05c80db049200243db87ad1f86055425989d513c6098c0d342fd8f621ecc00441a78f7a1efc004405380a6054c0a780511242084406d80b90176)) (q (ReplayFast.packedGroup 6 0x46623d84eb02e605c4239804108ba04644308781109e0a1c4da825f04c1046623d847302e205cc08c8177000a044c1f588950f0a223c443828112f6080c5dd878502a222542ed800501de069c0a589b7106206d44d349b7910e1e14002896b00fe01843aa804509ca141c563497b82a2176c257845d000a16c46a986010e6600f402280ef1c4a1d540d381b51c0601fc41843eb800a11cc08984b70b46117413a82610406098c1f58bd684c3001408984b70b4609844bd85db0b5e282c76649b58bb605444d3c68b0e521bba4bdc7a5120e05440798dbb13ae351237fc48b06fb0e4c1be426184c22f0208cc29d05b6259c01e8005022612dc2d180410dfe21843d28895120e09fc07989df02311bfe0028113008211742ed86ff0f021e1414085af0e663894505826313b925ae0ee81c092c7201c3bb89a51aa603ac131803d034a1fa43ef828b1f7e09aa2dec04110a62184143845d04ce3c5c377880f0e62259c31b803d023d157602085bd018215744d384eb183a0104131820312c6213c01e80b68b7b12dc00285bd12d625ec4d38967051626b423985a302262eda4d9c203109d26b602080c0934f01044b6497b808213ac4b6c47b018125ae01e8c1d12c7010422e820310c21e041438ddf1bad16f602080c10abb0fac61f40b78516259a020c4ad096e02f402085bd016e14a42a1825112d625b423a897b0b6a167414482b904d609c4075855d12c6139c1b9850b0a2a07b44d28ac102ee2b524d2c8070c021dda4cfc1b702ea1f824b1c55d12da11d405b897b0b6a0a242de84b70b3a0ae405e854304a209c402084ad12c60dcc55d49638cb6162c28784e68abb02f44b584b70b7a02dc2a1825112da25ec2da828908ea167415c827104d6258c02081a517ba03ac25b859d0a52139c28581ef03c607b483b85610aba010c300876c92fb142c27b497b92c625ec0d28c0892f725ac4b68475134a16f44bd87a5112a241c079899e92f725f4002896b12da11d44d28113095a1e141b9897a933f00144b5896d08ea269408984ad06e62aca4b1c96d08ea25ac05b85290b7a01044138963133d269600289a492c701042de882712d61de4143896d08ea208425b80b70a52117400285b50b3a3dc414482b90e6209ac31b89630221267e002899f102626961448f02933f20843bc8f711f3a1cc24bec287016e14a422e8dd886630c44198497b9596098c559496b8b7a01044b540b78b7a010405b896b890613aa05bc0bd016e121e1b6830c816f25ac24380bd049e083c144827305ca0b6c2de8041095a12dc002896d1d6211d44838113104223a444783730bb6117405b87670086074c6f786370e6216c44bd80ed0fa6052406d80d1030e21dc3fe829f04761bfa4bdcaad07aa2ac205bc151095e117405b80db003e08b40a487fd10ee1f4c0e8829f047625e60768f9a92db01042de84ea92d7121c2de804117fa1e6a35ac0690ef9121e05e824f041e0a2413982e505b616f402084af08ba12dc0028445079e121c2d1811320060db46048c930d6a1de43d287930f0a25b42ed80f90b5e1dcc399814901b603440c380b70f061ddc3a1829f20cd1ad625b80bd088a0f3c127820f051216f42d184ad000a310c604804109ce400c17282db12d61c14409896d01de1ad40d3900d0b12052428380d301a241a24b6cbcd07aa0694558470581e61c141ea8bd292d723bc4458ddf1b7525a644a88930a56222a382c0f317ad1ad600280ef01e6069c0a480db01a603440c388951126222c44688650fd20efc11e81770e0916f614a85bd19e915763bb878302ca1df21afc023030d03c60218045102d010607885bd008103c61278d4880830a4405e80f1088a01047ac896680830a44256804106330dcc0d6404186be138405e80f1008212b41b981e503ba079c0a884b7088a0f3c294845d06da354c477890d0eda212440385df074a17f447d86b5063222cc01284db0032130c5174319895e0c642ae46b590921db400284f711be022c0368aa08633243425684bd1f3e381420c806d0632237a1afc4e1090603c42228529052212b41b9812d035a071c4b540f181e20d7c24184750f350d7e14884b7017a150c294804108ba00141868967025e01843c9878b09ca0d7c35a878681e30a4425b80bd0a8614a4020845d000a045c078890711de11d46b888c912ce0184272835f11661ad621582f706ca0f6436786b486bf12bc2568021099e0d7a078cd5300830a4422e803d025a06b40e382e903d2083c29485bd09ca120c23a896b0082240c4838767050e0e944b485b080830a4401e8d4f025a06b416f81c703ba07a4174820f0a5216f4272848308ea25ac0a880bd096e3ac42a181a103f612b422e80050082180440388ef0eda212448683a50bbe03c443f816512da0444089826d0b3a17f477888fa8bfb12241df84250bfa1b7a4b6c26b0b6a310a078c8490eda00147e180d501a223ec04381110fb20efc0348af8808303ac079826b0eaa16d402080f092d71e6c3d287430f3e0e947d789699f6a1cba4b3c4e503d206b2078c0f119da30221c6c08109da0e324b2c48b072602a24b1cdbb023a204c07582b71d7525865348a91043a29d2026c4bd009a26844f08179133d257e12184c10aed25760ed809892b70f8c49549599f0e0bb24a4c111051a09b24a3c02d1579) (ReplayFast.packedGroup 6 0x334e1d782ec92470ecc4914cd1806a388414b80609903110c12b858898f3154c69b439d873a1402119c4910465316e2af8e5498af12540628f74859b0ae4166495d874a2572626c43705d930866ed85b097fb0b940c34bd785120ad41384bd38a0e13ca5e0c00f0026289a5dbcdc71d712eae2a9883e96c710fc1d482ec93ab292c4ea4af994ee05dc669820318f129de62682031845293622182ec948b29dc5228a4c95cb07640e888229597279c6374a779496089453b4ac790da059441c4ac189de070255dcdcd02792ace28684da956331240bd8be0955b01b45894a8f90f238143a94a758a1a13da536c203150d29a6135826d0b3603ac4b287fc94cb110c4f04a63843a296e5b683f716e1295e5bb8b5904062e82525c21f043629b2520ca41149527d64fa8961148329040bb8a4293eb27cc4fa8b4f14a705ec5b149f582ea27d2505c3c90a91281e44f83b70eb927d60bc821d182527ce80f817502f630824f5c3af1fb9279e43b885b03e6223a4f2c17714c60ca453249e394ae408452a49d593aa294a4f0c04105d9277e1dc89dd876613924ebcc5b065a0cbc62b49d594c205dc53a49cd81da2d124e5c7e102aa20324e4c7870f2e0c443c749c3876e0bb24decb5d16d20fdc5b049bb9022015c3c149b584be126c4da49b783da010421b825305da14340c449b584c6226e44d8138935b177c0ec8688934f125424d88fe92f714bc120857492db0acc726496387f233424a4c00504de0ad44a4489ba0fe34da1eec4b707b9209e06f82ec901f092415f822e8e2f164427246dd80820c7431bc38105d918d61b8830c8c0b3b5406c45bd82ea00343d7448789aa062a23fc39f08da025c2d787290c2d0fae48988ef0a5e21821c6c005111e03bc0d34261875e0ec426b4173831611041298f4282630d6408f817314aa295c194813082e7047c0bc8bdb065e04c645884c11159047e4008805097e1faa08cc8dd062222c205bc28f04d90106020847d08f602dc2758005008211fc23e847b08e60464257845d096e0a2c13084e512ce167401e8061057209ac075811102620e3408f878f0f4a122c1408604823f010423e847b0232117413f811f0c6a18dc35b87310dde232446f839306c504c6020847f08fa11cc08c845d120e1e6c1408f14816f010423e8473016e1b72020c04102e60104060848309ca13ac0f485bd0165046624380b7096e046423c81270262426c60441198082030405b8041096e0014239847f07d6213c08c81130b46098c5d543eb808211fc3c0847b08e60fac27546dd896e168c60445bd80823fea254c4ed0ba9121e020847d02e712140604119909e1e0425b800510b6044c2d180f3178102de05b8483090a139427581e9025e02ca05bc4a902e6046405b847b08e613ac24383eb896e0a2c130859d05720faa243c041095205cc08c80b708e6216c00284b7109e168c08980f317a102de0b98119008212a443080b7095a12dc2a4848710ae203c0f28717035a1c1417181890b7a139442986dd09a6141c42f88510a560bdc64d45bd808212dc75884750b791c5e0208857096e152443084ad007a0dcc27286dd0e2d203e02084a910ae12dc0b981190a92218405b84ad09ce203c36e81a50e2f217c2958d528e0b0794374c28b035916f642d84b7000a213c2d181130e0a324a254c4a9023216f2345c253000a019403081e50c67007c0c345bd808225b4272458183ca139a254c173023202dc0f684a904a60d7c0c381891166007c25e84d1122610bc120876d04fe11742c085790e2e34cc0908def1192138441345818eda0014101852f11de11ec4648061008a2b12254c0b703da12a425e855c895302dc0f6855d016e07b40b9804109a2134c2c088b10dde1cbc35b84a912da231a254c4af08ba0e6c1b1803d008a1dac00f84a88b0309fc22e86e9036a1cc4217842d0c6e228c129847b030e226c00f81210ead05ce05b804108ba1e040b981190f4a160425e84d109a61e8c3c3842f0369160605b81730ae707b42aec253031106d612086e90a5a36a20b9c0410f0202dc25684b7000a04643d284e509ce11ec23a837303ca15243c981ad0a620a2c2d181130f0a2f341318c80816f010405b847d0181046623e89ac816f01042ae89ad08f611cc08c80b710c21e043f2828702a205c40b981770ae606d4130828b09d506d602088610bb6117425b859d0b5e0ae439787330dfa38940da882d038213bc27f885c8ae701043c082df05ca09841f5c26b01d616f205bc119135a11cc23d855d08ba02dc0b8817302ee13ac257845d096e0014145896704c200f4030859d03ce0ae4138826b09ca03ac08883eb040607fc345811f1aa618bc31988c9120e1aec38c89630a3641242a585810ae6244a4b1c4ef09da21244b188de8d171394257845d0f4a1e2c3cd85af0e4e1cb435d87190d16146c27784ed0efa1e3c4b1c1b70dfd1a2e28390490a9616042b987a287d7139422e83eb0f4a176c14085af0e5231b428381c10efa06d4502868a87d713940a8827f023e18dc69987310dde0fac2838c6c87d7070442481b5140e1a2a05bc4b7100e1ddc14080b709d60a2c130859d0b5e0ae4398826b0c6e03ac08f4261800a3c0a05bc03d034a02dc3ef4119935a11cc2ae8041096e00142d1811302321f943bb87e90ffa03cc5e0820312c5)))) (q (q (q (ReplayFast.packedGroup 6 0x94473482210d5e0b8413884db004a13dc0e3858b0ac21e643ac874b10de20ec3f9875f11b61e9e11d81651ba91e7628090b90df21ffc3948fae8eb322a445288a10eb222bc24884250f391d2e85c87fb10061fdc3a5842709221e7623487368f3322d485c8808844309442e582208f1316cc28f81e91c0209c42d1859f0b9a172c228877b0962144c2c5477b9b52146a285c51f0b66150c86984e70762142c5eb47658f2a1e9c3cc87890f22176c23485a909220e54775450b92ae434c4bb82f31d420b142d984e71ed2147c2a183b105e225d417780070cba094429482890b3609c428a850b03da078c0f78e952092022c2be814b05da03ac081845d0eca207c3ce87950ef61e9c3c483bf08560a14610481f8c0222d4470882910121dbc1cc80191bdd1d9640f88fd0eca254c3cc4ea18b66147c2cf8ce308ea043422b4da183c63a825ebc5b51499255e28f85b30a86434c27383b112ee0bc4179897512ae0ec406c844317ae404c6714bd7857e158477085070bad25d621a901319c6157c20c49578cba147c2d9854304a2434c273897712ae0bcc17883b10b66147c6d08f810b3e2f5c4ba83890a1638025ebc007011a02240f08bd69f030ec4177847506ea0bcc0038f690b36022422b8059021d36860038ce31f023da414482b9011a40640444957a1a616cc27383b10a3e150c4ab90ab0a0e160c809907692af16cc28f85430cba094486f851f0b66150c86984e7076225dc17882ef1d2a36844ab50df8b6628bc2734e95887e0d526d0c025142e110c1b949578b66147c6a2854292ab0fec112887292a7010c6a9494f88d20f646d085a8929725544ab894b129e254c1558e9492ef147c25d804121a616cc27383b1149a150a4bac47508ad25ce4ba897312ee12441ca85db1bb1436617680410975404e23a82ec96932d342e48b489feb098c29bc2030a6e33e26b4c5611e8933ee34e86c7209d1ee6186830907521872350c1df05760702303c57b20f61ee42e5822c8997048c6b442219fea162a10ac00d02f20cb41fc90131bce1a8411082150c0e33ec371801b1c4e058426581d31bc609f44fd501581124054045452585e6149425d50d78e761b4c20345878aa6161a86ac4ad08a92ca61d186908e6b0c440358b288b5f1cd42d750c58a621802861c4931ab94306133859ea17f01fc76e50bd8f12354c45a44858886121229cc1530dcd121629c82ef05da121417990bb0a7a030285dc53b08fa0fba85cc2ef05e2416c5144d5d8bb2357229ec2950a7914e65328538a16f17646b0509b90c621543db8bef105941fe4e581550f6220ac40c8bef855a3a525edc155145128be0f68188945328a44f1832f06562fda514ca5517de05e45ed4a27944e28bc0bb8a289aaf17646ab50698886095c2c54d618736119c6b0506788ce10ac37086b706c9416e2e38ab114d5171e0ba8177151914ce37285328a7314e425d851d1e1d161e15585c68a73095c2c38539097541462ec82a51432418a509c2f7092617641558553142635726afc5d91abd14f6128853d041d40c61588d369e9312c420d4daf9e9236bc723502187620bb2671c51f19c53c6e2928f1aa03f0f84828500d857217526f7c1d31bdd282e29085971415401e1d483b70111400e293895a9d133a2449b831c9ffb010418f8f871ff711041764f7b875a3dea30fc5ed0c3e0322259cf79096613e27fbc2f114f93f761ad80b51f930ecc274409f806a027a557c033155d0246258838a80f300a404880790bd93c6e208847387a210e61e68f8708e610e4176468584ea07cc78d868504c93efe0e8827d05b13eee220843d096212b46b683749f6b03bc08e4fb1856a3cd2778c0211de1179e1448ffc8727176c1c985e69bdb0e9c176415b8a62056c6f64f6b887e16226f0cfe51d2e37847b5843108f624ec17640cb9a52032a7d1c2f109753e7621d90b89f1b0dc46b24e6585b60b940df4e599cb2399419d89369f0b10e46b64f7b81063fda6fcc203002206946fc4d7b83be35ec0c34f6f848a08bc16d820e9e2b3c540b44f59863a3d5e19c82ec9e97095c114856a9e870c246b683a70c39374610e8dd09a4f05dc10e8d270e8d3ce60888d2b0225178610e85e09e570b94174820e9e430f8c76d4f1580da006a781c0a501113bd67c38d969d3313e46c885c11d313bc60f08f569dcb0b140a44d8b8926362a63cc49318f13b7e6e581389dab07b4123827089033eec2408ecf853603026f7cdef00863bd275dc5db05463b3a113c23b02ca089a75cc3a31ae13ac61ca82329d5f02047e841078982041c4af4dd599c200642618dd49d2b126c03a90809d1f094c0c34abb9a2a01d41568aba9a5f0e5c757437f872e3454697837e9cdb0aa424c813c9cbf0b0c2e94d0b89ca3e0c27442559a163dec12a8e551cb138ee1598f349c47177c2ed890e9c4336b46f2895c9c07001c7114ddf89b6135c0ef8ddb84aa09c2501c521140537660a884711dd61bba6b0c42b05ee35826ebc29b1e550d2e1a58d6c9b9b14ec2c64dc783b612fc698471b808a1c6a6ddc73f0b8936a62c182ec9b1b0a8c09d4d8b8a9a34da6c2c53b0b112ff61718bfc9ae301a40e6809892f710b44bd4d5b829e0e640358d4c9ab30efc2448f929a9b126430c4d4584ae110c0744d2b856e0532690c0d10291337e16582c91edd) (ReplayFast.packedGroup 6 0x1043bd475f8b66147c2cf85cb0b9a1d642c1851321b11d6628d84b10b151cde16182b50b3d1cb62d9865d0a160a4411384e10e5a00144b380b900c11cbe4f289e28e5b147c11084ba8d030adc086814a8907076428142278b66147c2a182270cba142c24186808d9f0e5c28144838b0616cc24184e48d03147c2d98543044e160c11084bb0b6613940208cd309b50dfe188837e8cff053c0a9891e8b6b0acc117457d858a0232113c5b3044e147c83485428633042c6b142278b66139432e850b0522147c2a1857d044e0c622d4c1db0f4d089e28f85b30a8615f4272822706da0c6e1b382ec844f142c0ee902703ce079428f85b30a8615f427282210cba14a411385a30b3e16d46f6855f1ade37dc25d831b01d6001404585a911ee20fc45388d30ec61fe4261806d167116a605c89a5095e180447788df0eda2434212846b09221cda257c79f13921e1c2618caa846702e408742278a16077481381e703ca06a416f851f0b66150c2be854b09ca088432e82910a52089c11984bb008209ac1ba80eb1db60e9c1d7831d0b52106c73480c3017212ba2d4c135000a021c47b883f114e1d8c3fc84c305c301a459c4233844e16cc272850b03520b7c110865d0522147c2d985430a5212ec020826b06ea03ac76d83af05c21804119855f0f9e040c3cb423381d616cc2948ce31d42042c11942e1808216cc47d87d91cd23a82113c50b03ce079428f85b30a8615f427282210cba14a41f882e1044e166c25d80411dea0bb43af83a70cfe16a447788df0eda241c48684250922117c39b45a981d61804340842508d216a4396872f0d9e1bf41eb83bf120622ac67087fc8d031f2c08187928cff001409a80b9022117f622f85fc844f142c28f85b30a863b6c07581e703ca07740e3857d0442152c272852919c63a84228810b05da37b46fb8391044e3f0c25d80c3046612be169860111be245c5f7884885a71ea43be8bef0f1d08ce3ec86010ee5089e113842505a612bc33f8681055631e439c873d0e521afc2d4898112de260c499806d046512be212814f092a03142578993131226544c7899b126a0c4403484c31a5d0b4e21282d30d02053c24a84af132a263c5f7899c8d0325cc49e42d385a619fc1558c790926109439c873b0e521b4c20385a913020c444c145a988d216a233fc9870c022532169c425029e125415484af0272252c6e5846b18ae0b4c34742278cfe12543ac80c5055204e431f86430d021cfc63c898d044e26423acc9510c02265a33fc9430c022612257c5db08d21d62170c76f0a15088632e850b0a3e16cc2a1825105e20bbc179822105c21d7c33f84ae8edf0b7c6844765895a12c41ba44af8b46167c22b84ad095e11d42c584e50b9207a428d475f93d63a5233fc50b044219fc15b8d088d5f126c840467f85c2147c2d9865d0a86142c11082f305e20a44294826b1a860b7c15c81ad007a19fc1b589750ada41a233fc76f029e02e485e867f11e2246446585d90936358233fcd530f2a1d943c642e18a3e16cc32e854304a2142c17982f1052214a4855858305c213840f484d1099e09c40d6867f05720adc2f382b50ebe1064357475f8ede0fc406c875e8edf1f343ed87c70f861d9621582f7129d1d7e3af88350fda22e4434855302ca03145b4475f892a053c3af88f1123242dc465475f884e12540a7803d1aa61d7c05c878c8ebf176c1cd846d0eb31a443a5c7290b511abe3e888c111fa239c4548901029e126c357467f8cba142c14882e103d2147c2d9854304a206b401e8271053a133c289850709c2160c85582f305e214a42d1859f1d223da420c90490ef6117423c90bd0cfe1f4446088fd11ce23540a784990d5f176c6b0467fa17a109c33f8775029e1d9233fcd53112e22043ed827901da315a1abc153084e2ca2170c5b309ca147c2a1858321560884177850b0cba094417083570cfe136c1a886af03560dd423a90768d5f147c2d9854309ca1974285858305220b7c18c467f8a1616cc272851f0a86160c32e848386e6353a1abc4e506ae364c26d435785de0bc41d7835685c316cc27283730b66139414881ad1a9e0b7c0ee84db09ea3c1c1d48d971a1216d2110c2ef05e2197428582910a3e16cc2a182510a5203ac3c484e504421d2c17086af0cfe1d7c25e90ab0b06136c0d5827106ae0dd409681c7002e117424185d71e0e3d8403387590b52180439787a10dfa13fa3acc90f1c421dba357c2910ebe1aba170c2c305c119fe28f85b30a861974128850b05221e2427282210e960bc41778e9505e625d400385290ebe06ac1ba84ad08a2120c088812d004a19fc2c58d4501a234e233fc2f105de3a543af81ab025a009471183890f320bc41778e95000e248c04587590cfe23443f988db08d2338472885a88cff0e54177875f035619fc1ba88410906109c2488dd90efd1d7e00382df05720b140d6805d021d19fe1ca82ef000e06ac1388375038e117422884830b52175c3ce8f390e4e152c2b0887b1006030c33f82a7044d1d2e17785b30a3e167c671826908ea06ac1ba42218b66147c2a1865d04a2142c148878909ca03ac179852909620e9c1d9836b075e08842cf8ce31d4213cc134810b1a9e0b8426d80251a8a162c3cc86010186152c3d587750efe2fbc3c8422189ca0ebc1b583b3074e12c425782f30522)) (q (ReplayFast.packedGroup 6 0xa3c13580eb02221e3c198444d80820e44176437f896e15b46b3825706660aec11680c3029e056c2a5837f0b4a0a3c135903d01d61e3c47f890912220e86212845f0bbe35621bfc4b707a60f346b3856d04ae0ccc15d822d0886030c4d3814f009a056c2a580410b2e37b417683ab08ae03ac3c7879111fe22644888467084a0a8c2ef82ea8667359c0ad804d066601040028b63063e110c17683ad010e0e3a1afc4250ede229a199d0270756141c2424331817623ca16cc309119a22dc479809385ee089a026cd6702b614f412b84b70ada152c0208005009a169414782b304d608b407580c308860bb416c84f9011a024c84d814f134e1e3c471884b18de0ab403a81391b96190c198880b047e0ccc26f882b20fe26e47df4333847e238c4258075055a13e425181ff16110cc627c82b304e2071c71d882b04fa271c2268b088127001404684f9056608b406182710fa61f3c3ee87c90f6e12243da809318de0abc3d68e3b1daa07ac3d887d50e8a09f40a9806d066607f458442d9800a0bec81e80891ef2070a049c7c90fba0e440e3800509f202343da82af1a6e1cf42ff86fd01261d14036809916120b4e0ba8b16812707bc3ba8ce10fa901366b3815b0a7a12dc2b6854b000a165c026829d05b60b7c11582bb09f2023404981a70f9e1f743e487b70f6a124c69b873d0dfa0b4c3d681cb20a227140db89fc85a7095c0c484bd09a234543ea409389f2095c4d38093030e062400b84bd09aa134416990310e761cf439f86ab0dfa190c16c8839113e23641d0850485b30b6441f8833084e0e5402742d986be345444842d3934e23fc471884b116e244403a837e8127269c0a784f90a7a0b4c47f889911c6218c405884b04ea08fc0e58075138e418c71282d91b961ac430d8d8d01d603b43d48f911a8a02ec01e801711e6024c3b880211bae22dc19888cc85a7053c2ec90310e7e355432182d307b201d41af8b09162e2c7442787e903fe05c4226c1fd0d110f6641687e10b5e07640e8884509be20321afc0751b1a098c58e42d3911221543f888390396418a026c15b0b2e359c29e8257096e15b42a5822d01860d7c026814f134e0f6422685d9056240c439f8d550c8604f403384b303860b4c84d829b04e2071c2d78bef1112418c3f845af9062418c3f0444d9132218c3d4880b054609d414d823f0946137c81e844c8947238c0a78f79122226b46e5813d00ce01d40e1884a87b301340ad8d6704ae0f6444c87a9053609c40f281df089b20ac0c7884a87b3269c25b856d04ae08b4061854b056240c439e873f0dfa190c09e80671b0e0b4c14d82711daa036c0e381eb031612f427f876900d62362026cd6702b614f412b84b70ada152c00281a70f9e1f743b987b7054a124c14d8d3704e2355402687ad03ca077c3d8818f0f6901360e385d9054a418c0a9804d089a1d140f787d486bf12dc2b68d6704ae08b4061815b0b2e14f42a58005022e05441af83d90bb21cb424984a30d2a069c1528d371aaa16bc06046958a960ac481880ed0e7e22243218bef027a20c403384b3038516be22182570a76373405e8695099e1edc3d687d503b2418a251c54b01861cb4249835f1b2200143c781a704f20a9469b87391a66036c08e846f08d61f146bb87ca87b3152c0ad8597096e15b46b38257045a030c1af84431b2223fc3ee889911c61254151827901da0f6424ec4a31ee90f662cb889901da0a8c13c84b70ada359c12b822d018623fc24a81390c7a190437e86cd07b223342378f7487b3359c12b84b7075e16ec13881c7093a14a483d853b1d2a23cc17a846b07b1127612b858d097a133c367891086bf0d7c47f87dd1132238c45b8495054603b418884270272101c369863e86bf1274396835f110a16bc3e0472d8f9e22342d7c0ed0f1d0d7e002842706be069c3e482a50622435c69b435f884e1e3c81880ed0e7622243698311080d056e6b38257096e15b42a580410b3e1674159822d0186110c3968ded02b6127c6fb849d0b5e0d7c45988fb0fb2237c213831121ae40c22d7c7730f2e12744e487872062109c86b449f821641ba24ec49d093d0d7e0ad8041096e16746b384430e5a37b42a584711bee0d7c24fc49f0926125c3bd88a686bf359c25b859f0b3a15b41598257045a110c39680411bda37dc238828702a2056c2ec80c30a960c142d79030860b1f3c3e4868f0f81056e02084b70b3a359c2b682570b3e0acc11684430e5a37b46c880c30a9623fc3ee891711c612540a785db0f2a09ac68482e504e60a24146882b10c61ea4238868f116e0ebc1af8e35101608fc0aa815b11e60c141f7907b1d291a3e2138311072a1a3a3cac5db008237b4471810b1bee0bb43d488b7072211c421383110d1f424c34747918f8a23343c7c9a70562226a3c6c801115a208c5ed885c8eff0eb4012477b91a61f2447184271b1d1cb66b38257096e167c2b682b30e5a13aa3bac08f075a0edc50387c1116e2fbc419476f8856109c472475f870a0bb2396c28b0356259a32ec46d08de1e921c6c0190e9903ce1c680f301da1f4a128c5df0bba242a113ca29044e05ec0ba8c2a844f1cbc53d42218a3e16cc2a18221044e09441d58a650975142e2e28f0109261f3a128c2270cba142c0f4851f0b66150c1288221052209c43af872d07720ae439b84bb09f2) (ReplayFast.packedGroup 6 0xdfc1588b111e021cfc321813d0186089411a437f82b620fc020807500d2234c3b182f9875a0bb20fec1fd00ce056c47f82b1134e00cc7b982858c8636ea0fec1fd000a0a1448d808c850b056c47f82b101fe269c02684b70c0a08c4439854f11f2095c2c485290b66338c2cf88fb0e6e127c3cb8fab1ee107f607f804d00820bb40029007114e07f41bb808907660ee418488bf1b920be462e41fd800a401c45388d3062e0e9c1d686a9061222fc04385fb05f206bc3028b6b1cc230620fac3b909e503fe07f804d18e5068e05d878281ff056c02681a303ea07f41bf8259096e0f344d38231050a220c43990310e7e190c07f8f7307b20fe47fe904b186d0f668258c4681ff269c118888320621ce439482b110e621c412c84b7079a053c02084b901d603fc6238c0f1a0a06c4225884d1ade02e443b80ef0f0503fe0198259077e07e443b86750b2e18b443f86ef01fd07f6026821101b2436c5c941f582b601340fa821101b207f48388b9306630314131888c83fb01340ad81f504220364002810f03fa22340628b9283fb07cc5c980c5017221620fac4b70b3e169c0d1804d03fa301c19881f50cda1b942d98cc91bf23aac56d863519210cc60268c070346080c1108cc883fb12dc1e68cb88347056c4d3804d096e068c0fe859f0662220c43990310e761cfc3a08d550e32190c43280bd109a09d415885d9029e098c7b98067094608dc1298d7d1c4a06cc1ec44a3817a213421e80051b0a02ec43e810f085209045d482030ae90cc625b81fd0b4a11142cf81a307a6056c026823101861814124843d045e361414e83310946098c44c8831036e1aba251c5a717c63fd42d98c528663269c0a7878f027223fc4258899122a18fc6e585dd08521c643698405078a1b2433b81f504ea090434485750362080c5f141fd809a0dfc12c81a302b6269c0a7804d0462220c2ec82b120621cfc3a08643050a02f442683311ee6412c0338be3176a07f40ff82691c4a071c0d981bf105d0cc60d1804d046202f4426833117c6080c62983e507da311c07d8c2e8663056c09b804d0462220c15889a7029e00cc68281af03620cc2226ce351ce1112e0fe81ff1aad0cc611881f91eda19bc672816b000a08fc0ac8d57161a09cc13f827d010e20444dd812c850b269c118888320621cfc32182b116d21e3c09e80eb00ce06dc198882e8347056c0a7804d04220aa406c844b11fe03145b48213089a128c07585051056068c52b80bd10c5068e5ac81a313a614a42d98917050a3b342d5450596d200141458d0905ba0b7c15a81ad109605940db880b15e238240c344a384b223fc1e989a7169604e475f863d0c7e2e5c3948719094614a429b853b0a0a245229bc4b70b3a245c0858f710f51128e5ac84b71742295c6878537088a405a226c005113207cc13184a310c5112e1e989a7096e40c439c873b1a661c642268b6916b21e3c2258213136a167c44685a71fea2e8429d88930a0b10a42ba444d87a6031410d8be3017a216410181ff18a60f941f680bb211a30bc3cb80fb0bca11bc08e444b84b2269c818873f0c861d042ec82a9029e2da45ac878f027a084c075803300ce06dc05e8331105a295c0ff8e2507da068c5bf8a11033d0cc615a8e6504d5056e02687dd02b61f2c22585050b5e1f3c11887bb055631e43a085530bb210f405e87b7089a086c19884d5186d113611887bb047227445b48b5903fe38940d881a302e21ed43d887ad04a63ec2198c7cf04621eec2a9821b07f22f8c226820307ca0cc22d7c7cf04621eec29cc55318e514163e787dd009a112c11887bb055631e43a0855302b61f2c2ec84b7000a167c0d380bd0f6e09d411c81f31412309c5f58e25038e068c0b887b10f5a137c747801f0faa076c3a244d580822562251ce1d1695112e0ad87cb0fba17643e78493009a12dc00280c30c0a03643da8211049210f415785b50b3e16940d38d85088a1f5c2a684291b161cec3a087190da61014225818f18fa1ec4242c4df09e9112e1e286c90cee07d412082750aea27bc1018e2503622f8a0adc7dd0f9e013425b83d3079a112c0ad85a50fa60efc4b6844d8f9e03643dd855318ee311c10d8b9688971f743e7804d096e167c3ec844b04ae16d406c87bb0556154c63c87390e521134294853120161eda226c7d907a612dc19885491ee202e43b9444b8fb20f4c3e784b70a861f5c295854d06620dfe4b680d8866331fc62982311742086c3dd415b8f9e1f740028597034e0a940ad87d70a9a362c39d871912f61edc14a824f0b66083a0adc04d024316cc640404d896e00142a5856d1ace095c0ad804d06621f3c3ee84930bb204843e5842506fe165c0d382a51a6e1cfc22180411bda0bb43e28391075a119c29c874486ff10943ee8493096e16943e9828f056609ac22f83bf045a03ac22580c31ea61b6a090c3310fba1f3c249804d02b6359c25b856d0a96001409085a5051e0acc135833381760442090c43b0a7a1edc02080050b2e37b40d382ed0f8a0a9413a83ad1a6e1d1439c8d33024202ec3b94331809a056c6b38257096e15b42a5804109720ccc15d822d0186110c226837f06622d8c17683ab090a23cc6b780eb0f1d121622182571b9a136c06d81df030d0cc62a584b70ada359c12b815b06660aec1168443089a0dfc06180050b4a))) (q (q (ReplayFast.packedGroup 6 0x41a0d8cb1d036e308a0adc0050469048606d80be823b056c0e040ef838620fa05fc7cf029e013402084b7000a03bc44681b10242172c2e4822d10e615ac05f84431a8a3bd4176839103fa086c0f9833110b2096c29e80bd0172168c47d83cd11ca043c3cb84450bb611a45d98baf023a346c68c8d3309321dbc34841fd83fa308a11ac0a5010d07f600281fd038220fc0b281b70ff237a458e41fd800a02bc0ad883f010e3b1a0adc0af000a070c0ef9007004902fe02681210b922dcc077888d04c603bc44684b7024206c402685cb045a15ac43981f310b214f447d85c90f9e00145b28213017e043c5a440bf829e0a4c1078271017e14a40e388e508d23aea090c1b101de22340268005046221cc0ad88f9024216440fe823503e621641318325021e0a4c10780bf044108d6077815b11f20134090859116de07f644688fb04f608c443987cf096e320429481fd046a23942a48469017216c43cb873101da3be20fec7cf046221cc44680050436087c0f98331176a08cc42c4121846221cc44687cf000a23d408a812107820c9a0adc23110e606c4077888d0f9e013400281fd02b6164447a811502420f0607c908e82b715bc1188873111a12dc47d83c110b215140f9852d02b50f0647d87cf046221cc2b7888d096e001405e837f11ca150c08787970a5603b48478bbc83fb15bc0d880ef111a1f3c0268005064e16441e081fd06fe043c4e6879683fb23ec2b784b703fa21621e0c23110e622343e7800503e621641bf810f0f2e03b4192437f896e0a4c6df820e864f08c4439888d0f9e001447a8115024203e4192cb43043a2d2a18dc1cb03b220fc56088f683fb15147a641b184ae23e4077888d009a12dc124824f10e615ac42c81f30242164447d85450a5a2dd40adcc25044a31fa090c88d0f9e001447a811501f22efc5a28225175903be026859311f603bc0908257049e056a090c04d0b2623ec07785290b3612dc1e8804120162164298852d11ca23e421d83ef1e1e351418d8d6481df1f3c02682b90b3623d4077848f0b2623ec23181b111f2095c1168873055206cc42c8281047204820d9c005051202e433041b18f9e013415c859b11ea03bc247859311f6118c0d88873055208f40fe812105020a1c42c80b90f2d04862ed814f0b621c9c3998dcb1c4a04ec0e38067036604820fec5db029e093c12988590ff20a042d887270e66372c712813b03960744033883f1f7220720d8c2b91e81056e47c852d10b103be07580ef04d60a343cb412184e2399441f40ff87a60882026c4b7009a056c0a789a701fe04840d888ff03fa08c4439821d043e153c47c8257064a216429e859f0b3a096480584450a7e0f345b08d0703ed0c9647f823110e6153c47c821f043a2d3c25b81fb04062d9c5018b610b66167447d8549088a0dfc1e983ed078e2d745ad86c307823444385846d064a0c9c6d341fd82b606c447f82b10242269c02680c301b209242da81fd11190a1644c854d112506c609080ff02b6269c02681b10462141426a828508960ac42a98c810a5212142cb853b10ee21c421283bf08be286436583d6890b08c428284d50896154c2428c81134e21fc294828105623eb2242c5530562141426a8257134e2134805853d0a7e14a443f8871090a1ce42e2448588d21d2a225c2310a0a135412b84b71106087410f848510c6402c29f83cd089512165a7820316ce280c225c37f13790a1607f804d036208c428284d5024212dc2cf853d050a220c44c81f310c50a1607f804d036208c428284d5096e0dfc2cf853d0242056c4d3814f0bb20ac42a98865109a0a1422581951021112e12b8f83007a16cc27185891ed621ac21d88670736419c4384285846220bc0c7881109be13d443c81cf08962fe20d8c04d096e036412485b50b3e16cc0d841fd84c60a1409c41b1809a0364124822f05be0a742da86050186048407f815b134e053c6408f6f0b5e036c0c381fd0bb215344498847100a098c0d841fd829e226442589151016098c2ee81b183963b7c831412181fe056c4d3814f009a07f424283f70946181406c82490b6a08bc16f81210a6e3dbc2d580db036116be431854d10bd06c660f8be7030e29cc0d88175101516ae026815b01fe07f424284a301b214dc7b78249045e12dc2da814f134e181416f81211d7e0f3406d80bb030e16ac5ec8ba30362226407687a88b5730740a781b111321ea440580ed02ea293a0d8c54d1126211c402885f0362414229bc04d01fe07f424284a301b209242da84b70cc5048625b81210b3d128e1fb8401096e08c45b88505079a135421d825714061622242c1fd01fe01342428231094614141bf84d48a0b15342a8888289ab24542a9887c894708c425b8b6d07b20fec4418c630a9a0f3443e80bd20d23f8c640448583fa03fc02684b70c0a036412485b50b3e3ff4242884b0a9a04844234485983601040db8c67163213e41c2882683fb03fc02684b703fa128c30280d9107e09242da859f111a3ff40c7881d090a319a251c8ff046221cc2a783d906fe23e21eccb6d044a306a1bfc31f087e135211ac5290a7614fc05d88fb10b21e5c11c82810cfa3dc20fec8ff01fe01340fe80df046221cc2a7844311f107f60fe804d0c0a2dbc02681fd0c0a08c443980ff044a30720fec1fd11fe03fc0ad89a7009a) (ReplayFast.packedGroup 6 0x8bc2e48561022e0f4405485a3027206cc2ed83050fa6241442d814f092a10a478982410a5a1c7c2d686e70f3611a405d88e8860b0e44002848908c60c142328429084a12741fa9007076e18bc0e1876b1b963d8c4234465829e118c24485db09561b7c6ac86390e320fd4789885701761e041438fb487eb118c476885f050202ec7da87a2860b1f5c3db842905023c4c2968e328153001415f859307ea02a41d583ad071e021c164c96b09d106d623284610f1502a61fa8005022a0e4411a808d036a0ee41da84df00c602a43e988d711561d9c4618821062201ac0238a9c8153001404682c901521f5c3e287c10f921d142ee846102a61a3a054c49d01521774449811901f227620dac2c9000a04541c881b5076e0c1421489050fae224c07c8bca860b0944002808d022a0c143e988d70ece01ac5974305800a023405487c90e8a1ed4175c06d165d06d61288005011a0b2408a849d0a9a06d405487c50f821f242308a1b0d1d02a60a780a9111222ec07c82a308c20baa054c14f060a20c441b80f901511536002808d120a1f5c423830511b90fd61c883a7075e0ec41d98261046a0fd424ec429084e22c21fac251000a02341648115093a24143eb83f511b91276002808d059204540da849d0f821f243ea87450f6a12fc188806d164912761fa88890eba20e446c889f01f201a425f8afa87eb0c14418874f01f201ac57b4305829e0ab403a861915ee111c59541b58fa6235c4558903036a210a09cc4b1072212dc2d18907122606cc24485dd0852151409c83a7075e0ec411a854c82731f640a78041119211846ac88ef07de1ee411a88df1b56212208bc04d01b20afc124822f0ac2172406183d9024202fc02080050b22166c1fa849d060a04e408b810f08ad0c162d784b1072237dc1d383b1076608d416482510a9a0c140a785e50b6223b42da88dc860b1f2c3a2846902a60c122d8c14f0bca16c447585b511b117964518833113e1d5c23482ad1ab516c60a784bf0b6220f441c85b588d21a3a2d8c14f055a2aec467875d08d201a430c454d8fb2244c45988df121a21240dac4bf157504e62d780d904920e4409c87d911de1e9448988c9029e1254233837f0bba1b7c430871912f504e62d780d90492153409c849505921f5c3b983ab07520dfc3ea87c10f6e12fc0da413981b209240618391008204e40758456827312dc2a181391a9213aa09cc54d0272053c16887d70f961edc789852b1c6516be214842511d90b2624a84910f9104e62ed854d09561b7c37386030e321cc409c87d71e261eda09cc13905920a8c4b485b08a9b11a423688bc893b01040028457080702ec08743f5809a166c2c880d9057e092411785610b92030c1ec8121017e0ef478e83f5080602ec3b987a5092a1e8c20286d10e2a3c4c05e8780880710a405d87a287eb030c7c3839107ea09e4201849501da0a8c09c863f0da61274202440382a20e443eb87d90bba10a42388f9309221f241d383ab07520eb41c787c50faa1f043a28067097e011470243f582a21ef44498895092a177421484711f250f66026854b07b2203c06c43d98a9604847c38391017e013425b82310a9a0ef475f8e71079a16442cd840308020ffc1fa80bb0b5e0f645dc87bb10ca03b43c145af843e21fc2ed8dd90f05100e2a5840316be08745b745ab874e0eac2724403846200143dd8865080621b477183ad105e1d4c043806915bd100e3dd82a308062b7c03a85b488071eec24a800500ce401c09e88670c7e109c18886d3080515362a5823102423e1c05f804d000a0f5c24287bb0b5615341fb85af10da1794044808d07660ee4316c0a11a15179657381b70b6b01ac4178753058642622d7c231000a3b8c1d6882f010e06dc573454d87ae08c40028b830a9a219c188886d1dc60eb44178087036e2baa2a6c7bb000a401c1db83a90a9a2baa2d5c1211f0e02fc4aa8401193915363a9806b10d9048605f804d096e048406c844b063e278422185a1087a15ac6b683d70a3215244aa840117ea32142518c628a9312dc2d083d7090a219c21e8d6d088615245c18b7d06560394524454990e212dc1fb83bf16f221dc1ea85910a862e1a28cc4b7088615ac2d0831f07ae14645c9453786561faa28ccca5087a35b425b85a107f2303c63b8c950947005412e43d7937a0f5c1fd840118650f5e1eb8cb8890b08741128a5a889701047fd43d787f230da12dc9bd14c62e4a11ac0050382070c0f0808883fb290411a81fc82430924090423582ea294a0feca41169e05e45aa4121809a0afc0208827045902fe02080bf104e013405f80d9057e092411785c902421f3c15f822f0a96158447c81fd107e0ab41c885dd029e001412d8271030e09cc3fc8243063617e471285ff0e420c941eb88f7046a3ef42259007114d0f5e8418c650ec6229c00c8d70864b13741da84d884b720fc12d83250ff20f5c225851909b1112e19381b715610c9e193817902f62c021ebc005014e021a1e0c1b718910c9e583817516290c961728ed503ca062c13084e884b70b9441f8f8704221f3c002825b02de3b540f5818b0ec6021c26b8069064628cc6f38a3684b7145c11ac7f911f223dc26c84c1151907f61c88211000a06bc0e186a1038207840f18067200e02243fc81c70ec623dc45383770486060421780191c0e)) (q (ReplayFast.packedGroup 6 0x23e40f087f904b7036c0c541e1847a23dc1c884c103b2140c0f084f7107e0ea41d68165114e37543b141e18df21ca4381804d1ea20b140df8fb903c220743b1825b111a0a7c13b425b809a164c08188fb0dde1e5a08ec4b10b16047402682c5045e41247c3839100ce0e142d8818904e209cc2da8f6700fe096c202887311f21fe447b8763047a0c6c260861902a618ba202c25109a2101443e88dd12161dac2488603095518be6988e21043227ca301c15303b208ec46e839100fa17e410c8223183912ae3018c4102a6076411d817702f22fac4ae821713f510161c8846d080a21b431788d888db090c3a987690aa213040ec8a25189636e463d4405872210141d7846d10ce18bc456446d83ae0c440c04405880a21ac31788c4880b054c2488429072201041be86330b22115c1de84050aa221e4255887e880b10a47c9840508da1b44486871512bd18ce43b89030c5f154430cc4c10c07312c60981751c41134612883910fce20143f888010e9210a42a8849102a613441d787ef0956201c1be85910ff90df61be84611cb513463f5811f062232b212dc0670962162c7c3804d1d7e04fc30184d104b61f9a268c1fd09a200941d78b9304b60494668886b07ee1d4c3c180451551180e47c87f911ee1d8c0fe84c10bcb005c71045b5870a001404583b909ed16c61c280050b6104760269049058a3e1c2588005018605247e88385023a162c12f82710b6306ec053808a84bf013475f80eb058a08bc172827304ce062412f8873111a23e43fc823d053e177418d85ad044a087c13289f11ca516b6620849d84362fac0bb8c7a84bf030c1eb83d90cd20ffc10d887d10ca1f9c2ee84290486097c0bb81710aee273c34643ff98d20fe463b43d981862554200848517ea32a40bb87e6823b0e14033804d0186052475f822f1f0e12c425e850d14ea01fc0dd8271024216242948e370b6e04141b583d7023a121420083ff10f21d4c43681db1a5d0dae47b876311f636b43cb86f90e523dc2090c50d09b2135c1a88186823b3e1c700850d01d612c402685891c6e16dc08280a9020f0ebc27240a98a5209cc25e84db030e005c10680a9017e2434710876c817f3dc42388efa81531e143c08783139207cc634404d809a02fc09084b11f0e0f64054810704ae0474118858b0b122e4c6a2801708ca0d4426d801f03060dac1618ee304650dae0d9836b0b9a29d413883a70a9908ce00281df030e3c0c0df411d820e095c05481211f0e01342e585c90466047424e85ad0b5f077c0e045ad83660e3a255c46d0bbe3c6224ec235036612743e4883902b61d740348aee893b08d40d98aef00da056e0f5863280db16c43da806d0e89047609080a9020e01342e585c90ac208cc24e8d45023a056c2d6802507520d4425581390b5e2d7c2d88ae102ee2bb22d8c07500d61d3a2d7c75d10722b1c0348ae28b5b02a40838121009a172c24e8d4504ae12c41db83b3015e136c138858d0a9b16dc27244d196ba2d440bb8b8489571eb43a487f100d62bba24ec4651a890fd612b83f488cb0ee412b81171bea28ba119c04d020e15842e485cb015204847c380bf1a8a005c08e815b0466008c00f836a87eb1344517436b86d61ed43e08745071e1f24188806d164d0dae062882f10ce1d4c0348eb90c2a1aec758838f10d908ce0ad8017072208cc08b8139018a20bc43c836b004a219c1d68427098621b40278db31a290dae1db875300d23884120cb1302ee2c2209cc7bb0f6a059409c83b707521d1455687c882731f543e084db09860f0458a411787720ed401241078152013425b8117048204e405483d902423e1c25880bf009a08c4083825301d2005c011801f06d60314433875307ea0eac39a886c87eb219c43e84d710f2062425f81df18962cec0db882e86d712743dd87d70f8208f41b584d70faa12fc2328c4a86d70e441d58a2f0f9212f41888db4820f08c4192823307ea005c1b587bb0fae08f421484ab0f6a05940e5810718961f5426283b50f8112ae11e82c3038606fc27781c70faa13040838465843631ea1b5c017064a031443e842906d6119441782c3038606fc77184ef03c221b443c8753098201ac71044658486005c0d781cb08ca09cc25585d705be3d6c43c84c1020e06dc59d44ab8b9a09c428880af09ee0ea4012446583960ab412185dd029e0e442fc8e250bfe1c846b8895f0ea60ee443c436b829e0b7417482e3049e35f42eb884d06d620ba1fac23104660c9425880e905ba0ba4171824f1afa175c1fa814f018a20bc43e884d06d70ab41b5881102aa2f8c0db8b0c86d70e440d6836b0a12139443c85930e4609d443243f58f761ed44ea816517c605ec625424181520484026800503660b0c120838509de0224182c3b30c5908ce3f380c50f5904e605483d9024201340028139200e06cc16182411e4e0e14277808909ae02945cc81fd0316047a09cc0a907b2048402681390586070c0df8f2709e2077c0f08b5916d22bc41928b9902ee1eb43f8806b0e9104e609c80a907b200141fa823116ee0c14417883103e6098c416823316950fd6054804d096e045e2e58116860b2da40db8af0848312dc2eb81c11f8615aa0d9c005010e0eb40464139809a12dc15c80a907b22e4c08bcf410ad502a61ec81211f0e0e4405f804d096e030c06c82bf0492) (ReplayFast.packedGroup 6 0x95c2588dcd217624ec1a38367077506a625b80990ad6095c02682c5020e0a6c138811d035204fc25880e9017608842c683510306136a0d4c4b70ad6095c162829b04e241f40d4828681270c343ad875701261d8216bc30d117e229c04988e485a31d2440087f90fd61fbc3fa87fd02a6177c2448d60850f029c00284b106e6018a083c4b7009a0b1408381d3050e41bc2d14287808212e405d8d6e83a712dc08282d6820f12dc04c856b023a172402681d3020d03c63ad804981e201243a641d382de095c1628f87096200142d584e509ce0ebc1d9896b09b6022c2c684af1ea214a40758601121a1db4459887f0b522122011c023090d041e08e81070b56074a0f1c0f11ded074e08e89dd009a0b1404c85c9023a078c002808b1ea203ac0268005058a02642e4811d03c6022c7e880db03a5013e213804e8413026c0ed81cd1089078e4b584e683a712dc04c856b04ae047402682c50962074c1388581017f095c26d8777100e163414380be83a7095c1728273030e136c3bb88070b1a02fe29480be823b02642e4804d058a12dc00283ab07620ee41da818101163d440758fd10a2e078c1388e0105a215ac1fa8125022616440e987f90e921fbc3f887eb0eee201c21381530cba04720e9c005009a0ee41d582c5013217240c0808b1ea2145c7e881e31c0209c425b82d10ad6119409281130b220ec413980eb076a0c240e982910a260822168c00507720eac16285c90302022c066420983c63e1c25884b70ad6163429481930412221420288508413006451489e51505078e25b8f4a83a702642e4804d058a060428b800507720eac0458fd1076213ac2dd80dd04e106060f181c081530b1400282e9045207040458fd0813301348248509009a02a404c80670411026605482570132242c16882e305d2060441281ad007a3f020c0c0a904ae026448582d10302231c0e983af1b5a22c41298ce1023d06060238fc0813302a416881810e02186c04c836300ce11b402690490b6a0e141b0815304ae094417182e907220f64255803d1bc623641b5849106f912ae1b08d0a88db0b8c17488f71bc600f402381ad10390f66214842d11ee23946f1803d008a011c05d81ad0ef10d8e02680a9041303747e8409983020b44054804d20920b8c17481d30132205c46281ad09ca00f410485911f82019c6a88f5081331c0430d86f70d760e441d383af09ee35f4033809904a60f643fc409985c60ba40eb8097013200f400c81ad1029074e380861b0dee1aec168804d209202a412b82e31f0e0e4402084b70342074c1b183a7075e098427b8d7d00ce025c04c803d0086005c0c584e70b220f44255846d027e04cc3bb80190f0d12ae45380190ff111b6118818b02320f663f88eb10fd50b5e08185a283030b440c08fa511ed0606168804d209202a417182e9096210a416b818107b206b41b98fa511890f6641188171b5a0ebc25f88148303074c7d28391118a0e9c1d784f711b222b46be831100ce0604129880085af0b44054825704a20b8c17482d706c23e941b5c71712050b5e1b081530722122423086e10d6e0b5c1b1c1a109d10b5e23083911f4a208c0d6803d06c50b46054825704a20134162904904ca0b8c17484b107221d8c3b4876b08520dac3a681ad06e613943ad85910ece122423082d10e020e7437a84fd05ae1d3c25f8d7d1dc6281c033837c85a3095c3b5842904a20e4437382d10492094c192846d0e910dae3b48391034207542748501074e0ebc37b84f70eba1d5c35d8d7d00ce3ac2132c3b9095504661eb81fd07b2127443e861910f102a60269049058a0464286857901523b947a885b104e216dc27283af09b6036c0c340a9809a412408c85790a520b1428684ab097a08bc7c380eb1d7e13441d383af09ee136c0ef82711c0238dc0df82730b6e0414033813f06d60f5c054848504c913460269049023215e4162850d09a218bc2a682708c5f07740f28a7507522aca0c9c7530ea21d5413a819284ef21ac462888704ee214a268c04d2092134408c46038a1a136426b81df075229d22bcc50d0962162473d84d902420ea40ef84f689a3143427444ab875a0ff403f84f6880b064c132c783017e21fa0c9c29f032607cc33c868304c90e4e43688d91112215413bc5df03c30a7c3424119809a41242848118823b12441c94119809a0b14117811d1fa23d4475f80eb0962162c8248f87072209440f083fd023221e44858769047a1544214815304ee3b8c0df8fb911b2077c41184911002101445683af118a25941418903020a1e7a202c429062200642628db484ef12c42c5890b09ee21141d488ad04b620040b284c5189504661fe84b10b1608bc13b887d0ed6046427b8847074e0ea427488b10b5220140f2818882331dac77181bf1f72077c40284e9075e22c408c80250986006453f43fd875a426427b42778962162c13b84c107fa096c08f43fd87520ebc27b831b9f7213a213bc4b10b160944117839104ee1d4c0a98dad0df61bf438c831b09ee0e9c1d4830910d6219c1fe824304b61f9a1fec429008215e42bb852907de21c423382f70dc20ff4643431b885206fc7328fb903be20443f3824312be15e4294820f109a055460583f717ed09de214823d0aa22cec6258577036e1c7437e8dad0a061d3c0e381be83c309440268fd110e6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8c020843305da0ed46c08091096e0014493809f0116051c7e88d2b09163bf42b485a50a7a114c078409f85820702048c02301ae0af47a0405f87060c72026c187031607b426b40238046010417680df0099014619687ea809b01340288ee5096e410c2d2802300820bb41ee845680a3008c02082ed009a027c238848b058a024409f80510712175c18f843f0a990146011804105da110c026847109160b140738091027e08b469c832100ce017c0e981051d7e008c2d984df058a0a5c13881e509b208b40f384e300820bb46a48441004a10f424e805102321fd4402852f05a1046601282d70232024a048c09f004601041768ffd0121128625f84f488e3017c011804105da039c21e84d50442352202fc02300820bb406f802300820bb402f825f88820c7a02fc02300820bb422084a1013e03ac011804105da039c02684b7000a110c21e8d6d0a9a3cc406080e502e6137424e84ab03523abc2a1805f041e1d9412f854908e11276221817309ba146447c8873114e1fe44fa84c5093a312a2a6c0e7096e359c2e5822d0ad5128604f802300820bb4073804d096e122c24b82c504e2110c413822d029a15ac2eb84ed094213fe072817289fb15341eb44d18bbe13fc70286fd0ea23edc3aa44a1810202140f8409f804601041768443013d125e14d81d2831f00140f381dd0115027e026809f031e16cc77e4405896e16dc860409f896e0134202814301ce04fc116856b1b223afc011804105da108c0c7811d013e12846a48497097e13cc6578963173912fe25b84df03d238042cf4497896e15ac08e88f910e623fc46987f910b208f4155849714ae34dc39d85ad0e3212f42bb409f831e0134202814301ce001425f809f1b4213a204fc405009a063c24580e7028612fc04f802300823eec17644bf896e380413885bb0b3d063e25b804d080a050c073813f045a15ac2eb84bf09a209c427e8291031e139a2a6c4850a0b2aac10d8ac888e31e5c47d881d1e2e22fa0c7c4fd009a10140a180e7096e04fc116856b0bae1344138829104e6380425f81d301d63d9c28285dd031e21cc3cb88fb111a20fc40e823d02a211c414f81c91f35063e6c8804d080a04fc0a180e7045a12dc2b585d709a2380427e827105223d9c0c7850704bd0ffe10d83fe831f1534432882f031e20422a6c4b70ad614142a88b928a0b211c449818f104913f6202804d028612dc073813f045a15ac2eb84bf03a61356011804105da10f406044d1800a06ec75144bf83520a6c13881bb12f91016011804105da013420280df1fa112e614a84e6895f117c6ac44058046010417684050886359a202c405009a122c011804105da039c79880df029a0a742118441087a146445388e50f2e23fc469815108d60e5424b8d5c880b013401180e70a963cc4020840505d912ae2a5844306d60472202c4430239039e011804101ce0bb203bc9d713e61faa028c859109a12141eb402380460144289804d07560ee428480770b663c3c2024077896e167c15b807688db056c26d40cda0b603345f08179182101de25b80050b3e167408686811d8a022c17281c080a30134011846d04ae12c425b80510956139c2d9858900ee15b2255c4b709c6167c2ce82b7021a3422250c4b71e6a07942cf829904e10146011846d04ae12c425b84a10ada42a42c4404980a2012440b44a188da095c0268077857a01da245c4b7020a040c2d2446d80460134236831b89ea13cc1c282c1074e0c6a236c023009a101625b856706d6047466243d991ba130446c4393810a070a1b5c2bd1c99047608e84d511f104c682d81311821047628288ff0a9e21ca083c2c10b5d026604c890b098622c204cc4c1098a22b2011c04d058a008c04c8d20819b29742e38a6a815302cc2744099820e0264011811d0b92013416280cd027e08b47e180a9024602ca054cfc901520bae1d384e8850f06b427440cd809a008c16280cc8353001414341078352047404c85c9009a0b14002810705d625ac1b384e5061216442c983a90226022c7a842eb820e04741b384e8850f16442c9811284ef06240f284e8809301440248778820f008c02682c5020e3afc69041078046013416284b10082041c1f782770181041e04c80230ac2013416284b7000a0a1c2a28591020d0a1e011804d058a09de1228076835306a42c8811d13b906a608e83b309ca008c02682c5000a041e2c981131a41008e04c84b1096e15ac08385910a7a0f4401181a9076e0ecc18490bb018106a60838591004612dc1e880990ad614f408e80f1850e0302028c051008603c2028c743008e1e2a011c1070b2212dc1e880990ad614f42c98257023a172402682c51f0e0a6c13881c70352070c7a8838f01d62b2c1be85df0046079c143839318de138c028825b02a609dc4b282eb107e109441e425b8ea607cc3aa405190b21d444298857084a054c4b24023823a041c2c984b7013215ac29e8257009a0b1414d8271038e16447c385c903520e3c7a880eb07a2070c7e88acb06d607ac143802306fa0e4402884bd04b50e4e3ae815307250df643c889110ba07cc63740518bbe140c37b86fd0dae01441be885680a3117c1af83d902a61284028876287b30e4c24586e086fb1d84445887102a63eda1b5c257058a0a6c1388fc903e10d8e40087e70fd21f942ef8fb6850f) (ReplayFast.packedGroup 6 0x141d8900f0a26142401184b704ae1d642c6855f04421e2477f859c817f02fc04841e9896e167424f859e825b136402081311b020b82078c069050211fa05fc37309c9024602f8041096e001404884e109c602fc07881d305da16ac04484f70e6e3ee2078c1e7025a08fc059829103d102fe01180bf086e08fa05fc0bf01220464011804104160e9c07840bf8122138c25b87051a9e02fc2d1420b800a017c04481c30122138c08c84e1004612dc26d813104ae10d42c6858b0442157c29f80bf0b3904660118433041503c672b8374817f008c04880bf01e202cc16f811900be0a5c09681dd03ca138479d813081e3024427184b70b3a0c642cf40bf804607a404884e3041608fc13f80250d72138426d805f0082001417683670b5602240e180f10dd20b7c68480eb0222166c05380cd017d09fe04884e309c2008c25b82530e0a07942cf81ad03120b6c08c84d6847f024402084a48417010466941e9804610c406040918122137c0f489670dd202cc14880f1896e168c02f8005021e082c011406d80da1f243ae8069107103b659e8b211612386459b40918046010462690a909ca0a640d68f2b03ca0ba40e382df00be342c00280f1010e01041c884b10122342409982d307de101420e80ed047e1d143b48751029e0a8c2ef8464847f017c03680230082054c15082a300d21df44168845107209fc11f8d810c46130c41942a180be008c3ea87b70bbe078435c87ba81db03b40a984570faa1ed43db85df0542119611f82751f2903b63a280ed0e85115e07686b4883b1ef43aa8069106110162728299008204cc16f8d0901e2101420e8a971606098c3c28755008a221a20ecf2b083a0c9c0ba862f162d107651a8a3f04c626ca202caf5146205d457943ef8f5a1d243f087ef10021f943f4877700d209d4076846f008a3bda169c4b100be00140438023008200946c083510b1a0b4c3d687490fe21fa43bb806b01da2bda169c05f09ee001404383ee84173bfc060409189620e4485484e5053206b479581e505d2017c685800501e2021c0118041012212840d48d8104160b4c1a88f0f07df0b841eec06d04822ce2170c85507b22be460842d3808236040028087019a0c946018f23056e01b442a8ac714ed0ade1698a3c84171eb43f887e11016126c78080751dd106a626d858d0261063e1938a3a8263136c01281310132416c608413189b6001404387ad0e921f8408f82e081cf12c406d83410835024602f80050b26164408a405f80460104073805f0122285c62683b30262051607884e48263039c0208023015b0d94626409180be04c40738023008200140e982ed07660244032810501a6051a048c1a901ce01040e982ed07660edc18480ab0772017c04880ad028e42fc7a8818f014d02b607381a9004601040e982ed076e0c740568131012212dc229841b083205040a28591053215a412b8270828b074c07380410289074e21b802283530104011814b01cd04c60738023008204c40a5c3ad189905164ef82ec8263017c0988145004600140e980d31e71051609880e7004601040a281a902960ecc02c82ed094e082c2198d6c8297017c0a280e70b2604c40a58d51142d052e073814b0046051416280e700be426427b80411fa2412420782ed026206a405680ab00ae3f720a5c0f109d1051602f8023096e169415b8dfe8263017c25b814b1ea20adc2d240f1853204b202fc023086e017a053c4b70ad213e418e84d70261017e073807f0122008c02082ed076e0ecc1dc80a7014a017c2da830901e20f7412b838907de09c40a28d4487df008c02084b70b6e10142cf859d0512282c22b43dd896e135c2b48131831604c440587e7100a047c2a78cd481e3039c011804105da0edc02f80a1014e034c073802300820bb4162841b1dca114c07882e3025a0d961dc8fc881e300141388e01092e044a073c0910046010425b800501ce034c21b82ed06ca0fbc078805f0836107c2b485c9058a3b9476d83dd083a022c1d3846504a609da232c023086e001401280e901760ba41718061035206b4275441d813e041c174802501d10f7600283ab07b903c61b28023086e034c04884b701e23f442b4841c87df0d940118041086e0bb406980e7000a135c19283ab0a1a0c74083841b011603c21b2c023008210dc176839101a6039c04884b7000a095c6a2801708ca009425584bf0a7a0fbc0a381492086019c80a82db05be0b042d283a7070a062477f84bd018241f401e8a8f09160d943b4825b059a28142684365812a381430b88ad11d62314359836489171d44702885c87df008c06980e7086e12ac25f853d1a8a009412b8041096e122c060853b1b9a060c70085a508a6106c74483ee897f3bf425f44ab858a12ac262c55f083d12fe25b8ee52086167a255c04105da1b7402f9049082e0532238ca991536087455243dd8302022a1c4c257086a197c2c642d7804601042d9822121a6139c218902085a321f42628866859b073c0ed874e831f095c0118041096e42a40d58e5518b60adc0a084152089039e01180d30046010421982ed075e0ed46c080e705be05340c784e88233157c2eb40e78046010421982ed075e0ed46c0800501ce1074078808b202a027c2798119059a139208cc023083a3b6c22980050176044a078c4b7028e3f446958eb281cf)) (q (ReplayFast.packedGroup 6 0x3d241158418815b126c09e4091803e008c16d80d50459019601184b71e5609147b785e7041e159414a859e8043077c0c382dd0381007e010801f00b6008c0208c4d00bb0eac274405982960092010c023003e01041d38c4c803f016c02f80230082001400f81c3015a022200fc00500be02345978c6f00be024402c8005003e09640f9810f00ba0a4c67a401f80be02440368059000a023402d801f0f6a20e441882a904ce03b40328021046e08e4805805c81db016c40681c703a2075470087e1108a0d6c0c2908280cb203413e81188043017c3da8499029e008c0208d57109641d42c9859b0abe047c4248843108e20cc2ed8463072a10bc349401f80be024402c8065003e00843d681651879008602f806d03d6094c700401f80be02440368059000a023402d8075103200840768e0104ae04b400f80b503160edc26b412d8fe213640b283d9189103b603681eb1e561fc402e816502aa2f82010c3b906b607bc28d8e0104ae061401084dc80cb03b43de405980be008c020806500b201b41dc8c4c81db01d4444405998de0164002805f011a016c096406580b2001402f808d00b60194076812d95fa098c4098191106103b6002805f011a2c72032c05900be008c020806d023e03b40328257086a316c2c682c709b607ac138406581da0104011805900be01b408f805b09ae019400f818a80cb135c048809900ca046667a805c81db016c25c82e30082008c02c805f00da047c048805b096e01740768c5b0b3e169477f8ece81db0b8c17284d703120264032c3c11062272c0f98be880c700140468065142e01b4024847080b30164002805f011a008c0208b2f00da0ecc626405d905a215403a87b680b30164002805f011a016c01180ed0232165c274806300ca285c02e4063808213a42d3826b05ba0b7c0028309011a31bc12c813300c63f741dc9083094e12dc1e7815b01b613742b78139025a2fc45ab8c0d01f62e9a09ccb9b17aa326c07d8cce825b33e410185330cd90466002805901da09ac16e900b05720b7c184805b0046010425b859d1dfe03040998063086e0bb41dc80ab0712029a076c05b051e13aa02cc05b00be0164172828d023204b202cc26b05ba0b7c80580590232017c02d80bb02590166002805f011a016c02080c10266016403183b70e550166191800500be023401183f1096e016479d837100da0f3c076412d800a02340328dfd00bb01b40248aa080b7008c020805d00b6047e21989c281231eec4368075105d016e048805d00b602ac04bc04101ca0bb202dc05b00ba3dec04b809100ba0284073c023018f01046264097812e070a02dc09100ba079c02f802307e2039c1ad80b500b6031c26d83ad09ee03e607c80cd0fc103e606687f100ea1eb2073c05f004602fe02081b31899016e02d830903ce06841ad80b5075a0c7427b80be818f062c6c9825709ad02fe51e8b09162e2c8459381751b3e387c715405d804610dc02e40998132047a04bc4b71f721cdc2e684df09e501760d0805f00460fc40208005017e169c26f805d012e03c406381af1f723c2c2d983771b021b7426d84d702de15bc07c812d1252328c0738c60825b30fc0738c1c81f32fcc4948bdc818f008c02084f709ea409c6c08d971cf60e9c8544097804602fc26f805d0082025c6c084d709b616cc791825718b639ec6c9809105da06ac29e856f02de0da41bb84bd007a068402f83f1018e019c0d9905f091606bc6018a7701f224a463340f98406330a063c5a700be070c163859704d20e3c06d830f1f4e31bc07c8ba717e22d5c0638c0c81f3039c5ea8c9b199e031c5cd40e784061bb40ae409780be001404481c3012701b4597405d80ba07942ae405d817e137c0118041012e024c02e82dd0b6616346a481d700be008c002808903860f74096405d8126025c05f82990122017c01184b7000a033401280f901ce017479d81111d79039e0498097019a01041768005012201844b580bf09be0a6401280f90046039c05d8391000a018400b805f010e00f476d826b0172038c06d8271045a071c09c837d029e177c0f482090c2a17fc6aa8f011106218c7db889883d31d4412d8c6e81cf039c01240f98046010425b80050b220bb41d7806101f2039a0ebcd81004a0332049c0bf09be024402f8023008212dc002809301e23ee427b84f5204e36042c88d970dba0e9c20c806101f302ec1e740f18ebe0222049c097017e137c048803d00be008c02084b7053a0b742e684f509e616cc27182b5057636042c685a50ad2009436e809905da10641c883c901260b640eb80f10e7a17fc37e809b0906006445640f19e02170c3eb854f0f75025e05f84df012200f402f867f0e9220040ed809703ba16cc27187ef073a3f0437e80671f7235f482982b51a920d8a04bc801074a076c02f87ad0fc201a404b86151aaa372c07885930b221fa43fe848f01f242b2078cf01101502fe048803d00be010400282ed017e0ec480783ab076a018404482970a12144c0e1820b01e20b7412981e91eb6033433f88070fde20143f587f1047e176c2178a68847f1eb43a487e1100e1fbc3f481cd00d209ec23f40f1817e0244002804105da0ec403082970416017c1d58089201e14240e18513007a0dfc0c48f5b019a1eb43a487e1100e1fbc3f281cd01e1082e02082ed0122) (ReplayFast.packedGroup 6 0xd6e035823307563d4476e814709ea034c7fe838e84bf02ec445423380820bb41c5843704bd01ae2318005003e09bc23b81a711120104206843700d60bb4119883100ea2cbc020843705da13dc4db8a7507620ed43f48117064e0c2418e88850e5e28ea119c005034e222400f81c31afa13bc72f82c31122157c84c823311260c94238875480d7007c1378889000a11dc0d38499113211a415881c309e6171439f864308ca030c00f826f015a01ac3aa80db06b51036002801f04de11dc0d3846501b210342358468881b11fc00f826f111222346c88ca70622221423b846501b2092400281a70ac2224c20681c31cca3bc4829903d1b0e1d540f7889108e31fa4035832709823882206c01f04de22244468d91194e0c44442844108be01044188471081a13da23fc47708ca03641248005003e09bc0d38605045e0afc2344477828e007c1378f51113212dc06980d1111a15b44328553199911c60db8b2e88d7070c7328d7d207a13ca234c01f04de222441884f900ea2cba232c01f04de001423181a708ca2cd409b8b9488cb007c22f841d169a367457f4463883a007c1318bd088bf007c6214457803e2e7a227c01f18a110ce00f8b40886320dc41e82f7106510be41c883f062220ca216c01f00821162212ccef205d107600f8c74883342bc264424b8ace092c2b6440d876a0bb2202c3b901150fbe51c81b714cd0f2e1e583af1ead0f7684b8c90879711d423d83ca871b1aac35e43378a4241cc23b901e860f0cdc1c6830687b30d24176439d86763a12170c22505c10e361d38e668713007c6bc4381803e24b21bfc527089e39fa1bec45f01450dd620682ec86d30cf40c643638ba606fc27c435f8e161bac2b88555098e170427d84f286730ce4008800b14a90ce655b800d14550c660ba8746862f334c18e427d801a09f2175c1e51bb50b8609b81b712890b665f28ba517fe03ec5a942d78e161922169c69d0d8e3a74073416182c2387c72142cf87aa4332163c17b0c250a860b6837705410ace33b8e868547065c6fd42a1835e071214ac3231f650a4e6748e4685230cac71f428187e2383213fc01f1a9509f60d28fd88293034c0a4427b884e357a135c7e30fc20022067c31d1e9101ce01c808c806f00dc7aa407180622472037c06f128a033c7948d2900e617c2037c06f0d520c5c03a80711c2101be2fd800300de05b212dc52f0ab1090e19c8ff0847f15c41fd821f1b8a39aa10cc19d032e33f2105c21d0415040613181008417340472741f1843a07c2104cb21036e30b20fac01f05e235e20f8c00d205507be28784d882c305ec006816083d311dc24041d7884a12ba0ead0a10441074e007900080f3002c03c41d186723e120bec0c3211d018e1e980628243180c090414f867a3a22056c2b10159052e1e9835e80bf435402f41398a3a41ea099c2bd1a4104b600a8bc081cf00541804065870e0c7202fc4751bd9017666f82ce80b70ad47ea40238fbe20540c783270e5d007e02d82d7003e074c032401f80ba094c011801f0b92017421b805e80c7039c1f5852b10bd017e02082ed0af2017c288818b03be018c27b40ed80820014176811901da052a08cc38503ea03c2076c2b51b050196020813905d9018e1c08d2480bf15e40c4405d803e016c02f8023008212dc02e806501da083c805827305260a542cf85c918b610dc05e82ed02321f2c3d687d70f761f6421684690a5608ec0318f9709821f5208cc11909ce018e27684ef0762018a08cc14f102221f43f388650f0621c40e885dd04860a8c235897881db093c02ec02300ba10cc020805b05da0ebc09640e78a620faa02ec05d01cd0246406827d1059017607682e905be024400f805b00be008c1f884b7072212c455981850a2216c436e858d01320ff408c81f1083206bc4ad805d026605f442688510ea200644b0417d84fa25041c6881482671f9413e87de80bb1e3402e87e70fca1fac3d688050e9219fc11c82a91b8d03b6048801f00b6017c01183f1008212dc21b86dd02660b6c13982e301da0bb4061839115663c3c08c8419030a256c0ea81d7013207a41d684f309ee06bc0be859100ba1f9c3f287eb100a201c3f481f3085e19ea02ec09904a201720bec3b3096e256c1e780bb02f907a6011843700b6017c020800501e206fc17584f683af008c21b801f0082142417641d5803e008c21b813300820bb402d828f0a12139a0bec09904a206145598391075a0ff427b8067035e05f402ec05d0476090c43e417d8fce1fac3d688050ffa1fc4217814f055206d46a6405d8f1a2b94281870303aa34c402e817d12c201dc10b8219189505f64088155109901765f4817d00b907564d089ec830b009408b815d814a0ff2099c023086e0104099827105da007c2e68138829713d41d584f88267024406e81328273007c02d850905d613ca099c01f004610dc36e80ed04ae107c08cc4b71fe503b600f8023008212dc36e82ed083e2acc2e48f3e8123007c01180410122173415d84f509f20eac62640918046374c06d8f4080bb28a45fb865917bd007e02e8249003d0176011801f1eba017406a8fc280bb007c02d8023008212dc048827105661694626811901da04cc18e83a700b904ce79d812d876a13a208cc4b100ca016c0118041000a0f2422980c10266401435c40ed8962))) (q (q (ReplayFast.packedGroup 6 0x3f0c1188563008210dc6e9824905da02941d58dc1004901fe00f8ccc8043118c010406b800a0eac202402180d6007c1378041096e0014010813b015a03cc2e7807f0b6a0bb4040889109da0234772840f08860b52040c01f04de04ec25b80ad00820084035807f0b6a0bb47ce888b10ca20c4153854b00ce107400284fb039e13dc216888f08be086c0b287e9011e1d5404081a7091e04f40dc863f04ae093438c889312f6213a047c01f04de02b4432841d004201ac03f84b70276010407985b505da3e74216845f0436223c2ef888b0b9e152c002808f02a60e9484381d7081e223203fc13b004203cc2e7801f04de02b4432806b00ce107425b84ef037622442ef811905aa095c1388273023e073403f875502a604cc0a487e9047617e410b845e829306240c384bd0bc904ce00f826f00d60084079811909e22224446849109de22441cb806700f9047e00f826f004203cc278888902322234248813b096e02b42e782d510ca01ac0338041000a069c15480c5027a190435f8eb1110a10fc80382ec8233007c137802101e613c444484ef11220e5c09d80ad10ca152c0358067008200142af8893047a04640d380890932047c4428fbd207e1c5208cc13b01e600842e7814881e7007c13780ad0276008403584b7113215b40be8831037a052400f826f113205f441880ad096e04ec2b4856d086a2194155854b004201ac033841d008200140d380f10936020c69b88890e7e190c22f821b1cd902b609d854b004201ac033801f04de001409982cb0232224c0798f111f1e22640d3817d093620c469b81bd0159046609d801f04de158408c889881e704cc09d8021003e09bc25b856f0ace03cc83584ed1062073c44840f38276008425b856f0ace173c099806b003e09bc00281c701e608b4046824709de1fa40ec8890838f007c13788890276008425b856f0ace223421481330a9601ac0338041000a030c11481ed110a071c0e690071ff5071e0e3883109ee072c3f484d303110736010806b003e09bc277807f1122076c3aa4133826607320f6c49106223ac436a8406839b007c137813b039a22642b088931e222234214806b0042173c0208249045a07b42da882683db04ec2a5802100d6007c137800509e213bc44480891122056c1cb87e912be130473141cd8276152c010806b00ce007c13784b7000a17040be8831037a04642b38f8f034e126c1588d37015b1cfc32180ad01863d0208cc13b0ac601ac0108321003e09bc44685c100820014653844305da0e1408c831b11120ed4188888482fb1704010806b008206bc2da82ed08860104176813b096e10dc2b3413b804201ac20e801f04de010409d8fd3113205f441885b509f20abc176808108461d540a981cd03da21947c78f31111a08dc12b82451812224c14281ff109d07b600f826f02763f4c44c802102fa13e4035842d111e123441880810eaa07340a980410b6a0bb421182af09ea176420e845f043a084c0b28d370fd21cec3a083f503da1c6471288930aee15d425e820103120934427417d82760dac00f826f027601ac042888900fe3f4c44c806700820014432901502fa0bb42208885046a22342c38ee71d6108d6069813a82fb007c137813b1fa62264155806b010a222403f87550732054c01084f3076a0ec44428887085a223c230827b01a6223209dc01f04de04ec44c8e5f003e09bc09d8899000a069c010806b083a0104418808d010e06cc2768d97085a3d142e98891111e219416e81cf091e06e40be8437066106e600f826f10ca20c4156806b00ce04f4320866b037205940ad87e88277001400f826f034e01ac033849b056204ec11a88650462030c3834235800a007c13781a70562126c0358067083a087c383413b800a007c13781a70562126c0358067083a34dc39f8643015a030c118886504363152010c06b003e09bc010888d027608d412f85d111320af405f886501b2154c5ce42bd803e09bc12f85d11132008444682bd050a154c12b8f3110c90af612f801f19b5097e11a802100d612dc15e856d04be02fa15ec01f000a1754718857c846b0084035801f008212dc11a82bd208e15b483585d5058a06cc52642bd803e09bc010888d046a21942e888990aa633120ffc5dd040607fc8484235804208d412fc0d101e508d609d801f04de0084446806b00ce00140d38495046a175444c82b1015a190c39f86311c9908d600f826f0042223400281a7092a04ec0358067053a0afc09e88990c861cfc285413b803e09bc010888d00d6107402084b70186117c10d8865046203cc05f8931208e110c82f8ca707f232d2079c231096e3b9415e856704ae08b205fc005011a0aec11a4021803e09bc05f883100d6010421b82ed01e60ee41db80a500421fa426d80cc81e703cc0358005202a034c04440f3808210dc1768391003e09bc05f88311c6222642ec806b00ce00146c083ad07560e9c1c98459110a1d544488887034e223c0a981db08c20ac424d835b1b9e378c30a8dcb027603cc3c2842b04bd0d6e01e8d0a817f01ac0d7835b1f1e02fa1adc35b089d0dd602081b305d90d6e00f826f10ca06bc035841d000a086c0b284570fd2034c129815b010d08ce1ba838a80d7007c5e8806b083a007c1378263085a08cc1d483a7110a0c24443835b01e61e1405d89711115) (ReplayFast.packedGroup 6 0xeb41d3830901a60c7c25b80d10ad6050400f82d5023a0134059c4d7013200946098c4b193232b454881750a6d01a602280dd00420014034810f024a010403482ed000a0084087801f096e02e405d854702310136024804501b60132034c049003e010417683ab074e0eb426b80690312020e16f82e504d901a6010801f096e01a414680b9021602ec13689490a8e0ae427a81a880d3007c002806109d20a2c02ec6e905be09b202cc06307d614b44764053803e3372022c04500930ea42254045804203ac02c80530106094c0ad811f008a02cc382811b0092229c3b188ff117e20741cf85d9008e0314086810b0f9e1e5c4d3846f05060174211806700d203b407740c584a6056c3b188bf008e17641cf815311ea1234230906711ca350405d80171bde1e5a024c705096e15b4129815b063e012444188cd116e1dc4415839b084e011c06283d109f9031601080eb021a042c3ee87a9092a03144d4828280931c1425b856d04a6056c18f80210266154c09d810b00921414561413b8aa612dc1e883d707fe2e4a099c4930bb2008407588670ea621ac40884270736054c023828320ce04ea059c04102660e9c17680b3010504ce041813300410116041802102360114099c1230d15046e0418041074e0bb4059c44309fd011602984b700b2047c2b6808304a6056c18f8309016601141e9814b079a046c233814902661d5c3a9839b142505261eb8883116e121417b8c5f04362dfa099c14b0292219444282ab026505260a9814b073e119c2ec84930dce1cfc15281330b0e219a099c4930bb23d7c355839f02a6119c25b856d05ee04cc08e90c2826735148348017097a0cd208dc053096e016408f83d3079a052c041825302b6007c020889d10d61d6c44388cd0746154c0a9870d08aa230a022c0b30612014c25b8059023e15b4041825302b60c7c0208045113a21ac3ad8887117a23341d185530556054c21e80bd05da214c1d581f3047209d44628c5f18d2076c1948d30808b02cc041825302b6014c01080eb008a1d5c3b887550ec2109c1cd85d9092602f405d87510e8609d40a8846f1f31011608f8053004203ac02081530236220c4798899087a02f405d829f05da218c3d483ab03e608e413a804508de24444d58132823702cc02984b700b2047c2b6801f023611bc09d81490f0a19743c985390a8207cc3c04149817202ec445885703e614e209dc1a310e1046e05984930bb2047c01080eb0276219c4388357017634cc08d8782827702cc1cf815300a612dc02c811f0ada020c2a982ab0a3204ec13d8884827714e40f9813b017202ec42b413b84a603a400b839f027602f46a7881b1bde1e4a09dc4930bb20e7c4288781084e09e438d40b380a6016408f808304a6056c01080eb00821d8c43988ff117e22340a985d9055602cc472843d017a0bb442c80bb075608e413a879711ee11bc099c1db1f3502ce3b188a7117e0c2401080eb05ee04cc40e81e51a9e06b4059829910b21e5c86288fa8267007c0238ace823f020c129805300b2007c02084b704623f0c116856703120b6c22183f51f420bb408cc5bf0b55020e0298059008203cc08c82490105046608c805300b203cc020811f1a89046602984b700b215b4079831f0082137408e813305da3d0c1d58119013201dc64c8c131896128c5cc413380b2014c0798041023f0be401240f3896e110c2b38231023a017e072849c80a70164010800500a6020416d82bf058a0ae408780b901e6110c21e801f0042001408a8041096e168402f856b0276151c2df84e481e70164029808105ba0104041c2ed0efe03a2040c01f096e17540408f4105a9020602084431a8a0614176405380b2007c02084b704a6014c6cb8443010208b416a4081803e12dc16f82bf031215ac09d84d680a70204010800507560e9c02982df058a043c01b80a880a7094c040801f20d6016401084b7000a08b416a85d50b6a053420180528103094c00f82b91e6a12a4136828f09cd01660208c4d01020eb402c84b107560e9c012802101d20b7417482e3011e053401b828681030164020843704a60bb41d583a70102014c26b827680a70e9c1d5802101060494091805309d1020e060853d0b5502060208021003e001405d85e31e710166040804101e6016404181af0082047c0358c4c823f010462680f3023e04cc04181af0042007c1c283a707063d240d981430baa09dc25b8569074e00840c1857b04e204940a48f3509d10526010801f000a044c1e481e90b5504f643387e7098621e208fc041023d046626e801f02321f9c1688a928233291408c8a60827713b42e84133810606bc02082dd04ae04cc08fc11f189904ce00f8041096e15a42ea85b51899047e2588383083d04665228a4b1485020e04180f2815b023c17e4083802e020c033802101d6010421b80ad05da20c404083ab074e0eb44178845106e1d3c2ef81db12ba054c30b85ff1a663edc08d882d01721df2041c08301e5040e204905e81e7374c00f8041096e10dc6a280e905da417c20f82dd070a4152047c01f011d02b6033802101d6007c020843705da0dd41d583a7075a050c0868103108a00943a7826d10861df40da82531e6a09cc0f140838042010400280850106009421b81df05da03c40e083ab074e0ad401b8d0a811f0b74171826c8103)) (q (ReplayFast.packedGroup 6 0x12c40208317075e0084002808100f60452040c1c3003e020c8068e8f09b603b451e80ef164101f60298021000a01ec08a81110106048c054407b80e6017c0e180230962016435c83f100a6011400f8041096e11546cd83c9082a31bc49585d100f601260368b09162e28f45938049167d01ee0118045076e029c12b846d20d1017e01180450042017c0e2407380b2014c0228021003e010400284f309ee0b0c2e9841508aa01ea02cc05300460114010801f008212dc0028d9101b2092402c9007076a01cc27984f71ad2414c090808306b204544ad845480e7008c1db8005200e092400f84b700e63a3c24382df144608ba039c045038601b458482b7008a01b40118391004203ac002826b0fe21eb43fc849100fa1904856405980a6036402c80450046001428b83b90112414c0368073165d01a6022806d000a02246c880cd00d209aa039c5090045016602980d9008a008400f8041096e001402c84f700e6414c0418115021e02ec1e6845480e7011427b80230042017e1828d9480b3014c06c8249008a007c05f81c316820114036815b09b603e2029c0c300460114010801f027e03440a080d31b22036c04082e90106145c02f8fd30162070c0398059189e2cfc0298cae80b3070c010811d012e41a40d884db02b6364c2658059162e2c2410e805c80b301146c8801f015a016462840ad803e32c2039c1c3003e331408e848700e6314202fc023008a007c25b854b0ada15ac2ea826509ee35ec7dc805f075e13a202fc021099601146c880230722136c78785291406063402f80b9017604143c680b30bbe02bc0a980ad1042206c2fe881c815f00840758192815b01146c88153015a006451481a5144d02b60118391114e22ac0eb88a280bf008400f8041000a017a040c04501a600840a080d1027e008c00f84b7037e02042b68ff90ba902060108141027e06fc06d8e8f01a6034400f8fd3017a01cc58b8021027e034406980db1d1e05040df801f1fa602f403980451b2200c46278a6b186a2f8408e800d01ba32041388a03041a049462280c107ee0f4c362407380e602040db809790962eac4174081952a267c60a4073947a2cfc5848b1d02ea08743f34059808a014e0db842e80a3008c05781831ffd008e04b80c7096e008c05b8d450ace15ac15f8f4080470104011843d05d9008e02280c71b2201cc0288021003e12dc05b82311a8a150c02980e91a7a12740b98d6d023a020426e8fd31cbe0b6c16f82b9006e083c05a81ad00b201b40118aa3034a2c2a029c4b700a202dc6a285430462031c16e824f015a016408e8052817b0114010801f02820d8a058c045003e13dc2798fd30c09026e0108005066501ce0208c4d00e501ee4a4811480e701047fd8041149a01cc0228021008212dc002809b0ad6159c12482bf045a04fc0e28d95021e0bec176812901c201ea04dc04500420014058809b0286023204dc0b105760b0c04d40b1815a393404dc11d013502b600f85d2813701440108e0d013612dc05688f9016202f42a188e50a56014a058c8f9096e151405840ad80423834020851905d9026e0228d9111be23ec459887f12260c442a8809a80e712dc53280b7015a15ac039804101e60bb2039c0450042007c7e98f47129201ca05bc041104d020e00f808281632164296805280f7011401080b11da601ca02fc45502250146010801f00820014532805100c6017c17685d3016e043c25b843700f615aa05bc04105da299400f84b7053616fc21e80b90a8d01fe3fa87eb05ee1fba02fc0c7096e299402f8569023a01fa04dcb89186e086c634405f80be01445328249096e08bc11680d70acd017e0288a6500820bb421b84b70ace393406c811d0882017a031c01f016d017640881a515410146020802100a20b140a082ed086e110407940518082007c16d85bf14ca008402084b7000a0bb421b843d0882151c06f80b901e60ae4087404d80da2d02024cdd116410116024804d08860114010801f0082001403180d305da0eac1d383ad00a2018408785ab09d20a3c02e40518042049402680410886018c17683a707560114069893709d2031404d8d0b035a036c0d981e509b641a42af8fb309ea01e402881b700d103be27a832f065632aa076c4f509b603343f5409b8246008203bcde50135018e02280db009a110c02080ed00ee14f403140ed809a110c02082ed018b0e9c1d5804d003e16ac29d903a80ef01342218045004201040028a1505da0eac1d383ad00ee342c71c4077809a00840608125003e285412b83ab074e13a46858d93035a136c16f906904da0c7c1d383ab09b601e42a583ad072212dc1e68d6d009a0114061801f008201dc0db806909ea11542b080b302ca04f40c740b381661ff2034c209019a01a451e832f0fd501de18f83ab00ee014203ccd6d000a20cc1358431044d01de2a583ad07560e4425b83cd009a007c02084f508aa15845378021000a045409a84db1ada0c7c02280c306ee01dc4f380b3064e01e455f817b156902ce3fa874910021fe40a983a080a3136c0668c49186a014453540638b560bb202cc06300b2215a026c04d01be0112034c0cd151a325c29b8caa809b01240228021003e010425b806902820bb41d583a7075a0c2406980d1063e0b542b5811d0166094c02280490082008403482ed0756) (ReplayFast.packedGroup 6 0xc1c17640518a4210e4322404f9f963854709404d82060c72024c4130872348a022c0051f45010e00a825d168d0106006902c804b001449685230b6615ec7d081d51eee137428a85e7051209342b485cb04e1008e8678bd30ade34d200fce3f07e2007c793824b087e2292010c34d07b1007e2e48f270876092a00cc57f06a6135a002c005008a008c1c884b10092006400b801f075e0ec41d9831d004a094c0108067011602240ef8107031213cc86784bd0085008600c8023003e0ebc1d980250762010402c8049008a008416f81df029a21143a7806d1f810086011801f09620dcc0108019075e0ecc012825307620164022818904e206b425e8261053a3c2c27381c30a7a01ac42240218032008c00f83af0766009412982db05ca39940c484bd00bd007e00f8045009a013c27b84f3058600640ae8022803f0114026804f09ee13cc1618005003201240118021003e12dc1dd832306a20d241a0805103423ee40448d0b0356018412b810500b6092416a8f4900ba0f3c1e9806303e6014c3b4876b18b231b45f284c11b6d014e0108045000a013402784f709e60b0c0288fb90112342c03081050082019c0298019002e008c1c880951f82185446c89030d761bfa031c01f009a0144022804f09ee139425b8021000a13cc1618fb90112342c0308105004600641dd8341009206ac12b824905aa3d241e7854100ce010442e8fc10ea10176022804d009e13dc0288d0b09e60b0c0d582491f72019c02088791f821d4a02dc045009a013c27b84f30586014427280631f72019c02088911f821d52027c04d0032008c0228005009e070c052808905820b22027c04f008201643a780230722006400b804d108a0b3402d4051809a13a2027c04d00ea0062026c0190046144c034404180460134020851300b9010600c8023009a0d440288079097a005c02484b10722011400283b10766098402080670116022404f84f3008713140278e210eae1d740218762809f00640118351097a005c1c88045115a236447b80439d620e34027404180460ec400c804d00a201140208019004601341d983b100a212f401e8059108a1d3c02f829d05b606b440680430efa02e4035c82d012201643a78153059a006400b8023072201147108d3100da08e4084882e80bf011401183b1076601643a788450032005c024814d00da3882026c0190092008c022801f000a01a402e83af07660094129818905be077c04584f7029a013202ec05d007a0164685883680bb00f402c8049008a00141b0805d00be13946858299011613dc63781ad05be3f0c0a6882f00da115c10d8b1680bb0d84274404183863c240df40198046010428480188083010403b818a80a723147e0875a8083011400c84f309ee0b0c0118041076618b41fe4041803e008c022801909ee13cc72f8049096212dc0748d4505d20b8c047824f049215ac02081ad09d20ebc067804900ee00646a28023096203a4047824f0492011427b8d7d00a607f40028089026a007c2798e5f096e15ac1f8805d008241844ad835901322b52020c021003e010450a85e31aa10176016805d003e032469485f10022297a02ec00b0c3d014e128802101d620043a487e70fd21f940a981db03c1006603b8059004601140c58053076a0ee41d8831d061201743a787e1106600643978cbc80bb008c1dc8045004200140e1818102860222029c18b00b2012401184b1008a001402980cd04d6070c044809f05d203a2029c023031601641db805d00a501660118045000a06bc02c806b01160176050807280b3016402e807680f3008c0228e8a80ef012401184b101d23514129832480bb008c03b83b900ba045a03bc05900ee0164011835109b601760b78045035e008c02c8a750092007c02e806d026a115c6288045035e008c02c8a750362086c2f9405d808a06bc011805914ea10ca02cc1af008a016403484f700b901a60118573022d01760d88059035e01240118045004201a41d783b3004a094c0c482df1f8607940a684cb00da2c245778b1704360172034c04503620164024802300ea0eec1a4820900f22c240348aee80f306dc61e407580ea008a034c4a3162d01660d78023008a01ec02c83b70126008c02484b1029a0b740744059835e01a403d818b0092008c2588059076603a46a282dd029a04c202cc045063a06bc1f7806900f6062c024830900b208247e880ef01d901a603d818b0092008c2588021003e12dc00283b507720ec418480e91a8a0b740478249029a175408a856900d23c7c03c407b804601147fc407780460edc26d84d703d6095c0c38075815601ce1b2805f80460ecc0a2405b80ee1402024c0db0091016626d804500a6082402c88d9113e1fc426183c11671016602984db008a0c7465e80590fd61eb41948075164d0166022831d00b21f0403a824080b30ca42618b2700ea1f52029c1c309b6211441987e1098632f2024c05300460114010801f0082001402c805f076a0ee41d8808900e6012420a8455022a0444041805b051a3a3c13682b909f2144c03cc045000a0224184831d019a01e403f82088093008c1d883b9076a1424002804501120c2418e83f1038601246374073803e01042f1809a80bf014c0118021000a01f41d7805f1ada01ec199405f80e6017c0e18053008a008c03e83b300da)))) (q (q (q (ReplayFast.packedGroup 6 0x940068a3900ee009401d812500220bbc54f807304fe0fdc5994125802a2c7a01dc077004a00540758b2300762c7a090c57b0272386c2b4407780ee00940068a81024201dc131904b0436036c5c5412180ee31aa05bc015191101de01280b7001a01dc84b82632096086c09080db024904860838b9280ef009405b8077024104960838a888243041c6394077804a01dc00683f705c229c406d8b6e816f04740068015016d047e06d8b7a823b005462c411b8d9219dc3618ce51d920564754410d958a2b5456c860f154d01de012800d002a04340838076821b316405bca7901b641345bd4077804a043400a80eb036e02dc08d800d0022005403b864f0caa19cc01d8079020500ee177833d00123c3401d411b994a425c630410d801a004400a80b7020b04147408de106e228b2082cad11f1a29f205bc3dd18b101de56a8c9f19162a0c19e8f0c804b01dc595802500ee041484a8c6b213e32e42f68cb5022e141c85980b0810705bc0414077804a01dc05b8b2d006605dc085c5f71dde1eba05bcb1b016e2ccc019852301122c7c07580030bee1b2438486750a6a2cc40ea85b3021502de1fb89c1137e00cc05b8e0b1b121b142248447072a10ac82040d187ee000c36286a90d920f4c1108b3107aa016c58f4077804a01dc08680d0823331b463781770161043677686750cce195c01785ed0232046c08680b0823702f465e4119a0ba31b2068ceed0cea195c06881b70212193c63640d181a2088203bc0770049045e1918ed91b120ddc1f88f79099e3c9a08acc7300b6033e6398c71019e3162068cf8b0d920f4c858802f0bda18243548eed0cae31cc07b8b9307da036c64880d115110436063826302aa07da03bcf8b0d523bb433a86670cae00bc07581b700e239740b78211021a01dc0898507214e34e47bc89271e65044e6378fdf198501de0848c6f00ee31ca086c1d504b2067c0d08155219607dc2838c6e821709647178f7681f316cc661407787ee01dc18a4025804a03e2082c0bd196503e664e82f101eb0e246358fdf196d00960128b2305e200cc1c4827f163603d45988b33163e0f547c482d30ce9009601280f9005e17dc32b81b70c9e31b47ef81f5197d03e605e8c9e804b00bc2fb8675004a0414178827f071200bc2f88d0d0bd233dc2fb867501f204267438fdf199103e662c904f18e1009601785f7004a0bbc07c4025805e17a467b85f70cea320c6308109064603ac7438fdf194a009465141099442039c07f8ca281df2b14516817504fe03ba07ac10716662c6c07a8ae900f22cc410186f101b628e2083c52301110416177838904fe09542838c6f198a3e24661410394e22a1c7c48a8881f319d4075827f194a31847c48cff194609640ea40f3a14e0bac86740ef9d922b6a076c01101b903a60ba892881bf086c1fc8e0681bb00b40d28f05036e195c333816d033e07cc676401ba06e384c00d8377035e3cda06bcfe90999031e13180c681a71b24354805b80b642c2068c01502ea3f141958f14819f0f5485840cd800617b43798f248193098c0af81a5018f07e40b2819e80ff087403f40c59fce058a060c2030f7d02fe1018cec817b05dc03840bb843a37e205cc3e5044102de1fb8d1e816b141c2734059873a0162024c527009102ce1bb832300450136176833f009902c66728ce90b9205ac0b48211035e34e474d84f8800b001469f40af800a149202ac00500a902b60028cf2815700142c740a9800a33aa053c0051d6d02960028eb4814300146ee409f800a366204dc0051a8d02660028d74812f00146b54095800a37c2049c22119c63bfc09c40918c4e3912047c64d1b3d00fe01f86468117429c73c90ce80b301647394089800a34b2041c1a10103429c5fd8e7680130014004407f82da05ac0d7816f1f523f1c2e0856f0aad01462098050809b013418f407d877a08840ea83d304b2402203dc1af1d3101e61f6822080ef0c8c853407386e23902036c3f71c55010e85386111f8d0076002801d00860bbc6a58bd08083080c020406986763eca02ec00505de339a00ec01d179e010c5d8805d174a2eec0348b4700da2f2411f9025179a195c1b4818d0d4e2f141918ea480db01741a78e9707a6370c101818d179901a606d801c80b7392c752401d94a22e940068bb102ea2f3c0218bbb1d92195c32a860b0ce63aa41018bcd031a0c8c00e404f87f6089476190290cae1954363870f04b63b2a021cba517862ec45dd804f01b6010a027c05d177601cc5288bc317622e940ba804f179a0f5410186d90082368c5e28295168d013e5e18ba5176229445dd8073001e016c5e4818b009e01b4741404f94a22f0c02d8bc9065e14740ba805d0a960ef44ed82110436085c1098b4700ee2f141ac804f07a601a41f883bf1316116c69c8bca809f0cbc0ba8fd71f96013c6888db70d320fcc0e486eb03fe133203bc4171346110c2b5405b94a205d4007805b143e07ec84283d300ee2f140b58e1500d501de28e804480b715ec28e805d0422086c2b58b4707e2105c5e2832b00b634440fd83d3210901ce5e18bcf176229440398ba480eb0fdc1484073801e05d45dd821d1d9201b632b90a50bed01ae19580e680d30b1c716816080c71484179805f800a12ea02ec005178e24b45e8405b9c56387c18c4059882210241f0833700a7) (ReplayFast.packedGroup 6 0xfe46bf805b18e2106c303403d805a000c2fb869f0c9a00f463740bb804a010c01c80971906318425180d4816f2b140568c60808702ec0218025016e149c4ad8025017600540088043016e0bcc0548acc816f004405b80d985de02a456940bb8176400c05d82ef008603d400e40bb870202ea063c03301f22a0205dc01d008632240198c6b1fbe32dc65a80838a0e01ca03ec003010501ce11085b307a61a5c27240438176003400880150086007401280d900fa0bbc13180c7145a09fc03983f71511031e1778e9701520f4c804809384fe2b6a03ec015002203640008263191a01f46478cf90cde19c42838ce50e16199403f8c910162409c0ab862880fb01f404940bb8086007405d80f70066098c84f8fdf0bee17b4333867503ee07ec06f80f901e604240588155018d03ce07480f28127024c64840f99b6206442de40f39512024e2e48092819300cc06440e98b663ddc06d8b9281bf044c07c8f771989037606d8aa68177010c00e8025214602ec06e80df05e20e247ef8b9120da427c66440df806629f46d885071fbe06848658ca281bb32841788389022502ee00e80432146009405d907901ab036c5c040c58406031205dcca1068a02b456b82f1171e0e247d98cc301763312021c0250086033e00a801100d1010e00e802501ba010c177803300061b24354807904fe0452021c03300061aa42f68c5918de010c538817500da012e0588c72808731bc62c80330bee1934001869f061e0ef401e8ac501ca02a425a804b008631cc2e4857b027215a406a841a80973164001869f0d9217b463880cf144242d4058403d807a06946f9816f214e141c191804b144231c206ec02501ba01060128c5918c20bc46378389064201940208c7081bb318419d806518dd036606c8c83012a2b4206cce59017b02b4566406998b20254562405b96de08c46398421044a21d4004404387ee03fc362404187e20c8c70c4025804a0074020804300b60284092405b808601040088a9e80870104012801d00d2010c05080111e422b4a021c06905de01040218025003a06dc02d80a104fe037a02dc06900b60104012801d014202f2068c107020502f6006801101572b44516836901b60432034c041002a009400e80dd00b6010400680150086009403481b7141a283c53c8c8b191a02f40bb864f1922194437180d10b92148c7bc84b309f6106202dc041001a004402180250156036402d80e920063e3454040e9a0062b4a02dc2ef001a06dc13f80df00b63e34544405b8236016c86840df802226c44d780bd15b503660208015004a007406c80dd81ba029c64440dd8022005456640d98082003400a8a79008602ac0208015004a06dc5068a0f191a141c05e8c911ef203461bb80df023d02f608d821d07ee0b9c85883c70cb20de41bd842b06f902ae020800d00220414034c04100220054012801d1906026c5664045843a392485285ec808301040558045008602f4177806904fe2cca034c21d214a0342020c041008a02ac0838b3280830114055804100862cb40bb820b00f22cc2020c0450156010c06c8b231bc22ccc51c806900ba2ba40208b3081b302ac022804301b2378419d8a3902ea082c0c68b3081b32c8c055c04500860094055801c817f087475390d0815700c417780dd0bee195c868810701322b6a051c5f521a10116012801d0086011458f80a3164602ac05ec381165502ae2518ae901b628e40ba832b20462cbc59980b10c920a8c2f640a38146026c54f40a385e200b40d28389017e2cc2022c043014606dc01885f70cae43443278c911916148c0228c830f5e32340b78117214d028e01885f70cea199c32b864d036e18840b6806f02aa07cc0cf406fa072344a02ac69d0d8e27a407383c3078a122423084270736028a021c025003a010c08e801101422b12021c043163602f4636404f8b6604e46718fa11e761392025c2210b6635cc272404387022c6c0258025003a31ac0188c6f0a0e013c0218b6e809f013c707822506ee3de46394043836e0c3c283806f0422397432b869d00860bbc62c8055204e08ac6c38fb9010101561088e5d0caa1c3c32b86a7036e31cc1fb8055057604c2021c27f071202ac6c3804280df141c03780e9096a03642e4893f0ada3de422883f11b020ddc853816f1251036663983f7026203cc1608f0b1eca0362079c5071f7206fc86580f282633c1c7b2884081d30c3c13f838918e60fdc05580f3037e3c2c06d837701d229c2079c1df05d207bc7b590a681573c1c31d80aa80df141c134826700de017c0448c5901e639dc27381310b2616e46398bd30ada0e9c11940f39f7203cc7b08f068263141c86584e718e2164c1678fa90646377a037c5070b3216547d48fb909cd015610883f71da23a942ad855906ee0c8c2e0856f09e613e426e8e651da9013e1fc806e80972c6c635802518c231bc178827f071231cc638804b16de422c11283fb009e1c4c2ac816f02ea15bc3128a7080973184178838918e209fc6398a0113fe0d0c7468031036e141c12a82ed18b211742dc83d509ca139c1b0805503420c0c6d28ac50d321a6c102820719ca18340b681690096088c0b88f9a810733b4678869f0105016e68e805a8253149c195800d0006362434f83f11d8201aa03bc4011fdd00ee2938686804b0e0403b8b2b00ee)) (q (ReplayFast.packedGroup 6 0x19c04180fb000a024e06d8b94810700dc649406798522f74024806700ff0bc402fc05f1886147c61f4067802a33ec33a8fda80b303ac01280db05b101260128bff004a30e401dc005197500be01a847508f2415a012c03b004a00bc2098321198d00be78d802e806f00145f6402f806e0094024838700b20094017832080b33c1c72f8bd2809300dc6638527004a00bc2394037809200ec5ca8025014a00ec6668067004a016401b40678076310a02cc32107e20e1c033821b176e38a46824037806e31ba029c033003900de5c78037187a00fc66c8cd70c1e305a01fc005180500de05c8cc6805f0dfc01f40278702310a012c02f004a014c78d8ccc804b016401380370049016600e854b004e014c63a826f04c600dc02c8147172a332c1218e59026e1614660857112fd014e801802680a3001463a4027804e01261c08c74804f009c017c3811669009e013802f16a60124604402f804e014c0178c43172a014420982031e36333469381f119823f945454053809201b2028cb9500a2332a017cb7b0092324a013c02f00fe009c6048bed0a4e114c76d892107a6301c01880831e5e427434f82590602168c191847d00a5020e053807a804f020c013408f813601ea041c0830d49009e0178f1b0106310c01380a715b640cc10181f51991009e75f83f108a6087c29382f10012009c2fb909d0e220964492402f805e021e1c08c08805f00740418f1b010e00bc2fb86752112393c1f88473070214846654087805e17c4315821f02023f7c2228deb1991020e00a803b192501fe1c08cc680f740d4566801117d901de5898005160901b65a9800516bd01a65ee80151851016e283825480a70c7c18e84090c6d00960a783e3004a3df4029403b8076025a026c5c90965009625680248087000403b4041825a0ce201fc409009900de209831f08260f2c7bf4025824e0f7a002c025006e00fc00280150022003403482f30082010c05480dc808701b453c404185e6030c054810d125e2b32002c005007e00dc0128cb3014a00fc01b80051966010400e8fdf017232fa002c00505e6009404f8025000a0bcc0548177155e042a002c03f00862e2c00280db1501001601f805b193a00940bb8037002e0cb40c580c7003a00e400283590fda027a02dc025007e010c02080ad15a605dc8178649196a3394385805b070e087403d816680cf098c00e405b971632e465a80b120da3272021c25d00830094067804100ce0bcc02d802480830104021406981b23222033c03f18d5016e0548ac4808700dc636403f80ce009401b804305de0044034803f00b602a404f801d04fe2b6c724866f1d0d019e033817700ee042a033c043007e0bbc01b8025000a01a401380390bee007432686670cea032202dc043006e009402d8011001a0bbc05480aa80b7010c01280950086016c04182ef00ee019c817807f0c9629f40fa867301a1020e1778037004a02a400b80410155016e0218037004a327c04a808315a9010e021803f006e009405e800d002a322c53c80db16f6086c1fc902501961952022ce9f0cb5010e01f825d00b600fc012804302ee01dc04380bb008a17b464880b11919021e03b81770f5e17dc0c8808e80ef065c0cd864680cf17dc32b80ee808700dc5c6803700c2010a032c039012d016e020803f006e322c02d84a31719016e01b81a5005a36c4021c0db150500fe033801100b600fc012808700860bbc03c80a915b201dc0494043804a0bbc054800d00222b44516833d00ca010a043c01105de00dc012806981522b52033c05b006e009417a8c6d008201a202dc03f006e00940338c5913fe2804636801500822b1405b821507f20ca46d78a71019a0d8402d403f807e00dc0128c6d012a2b1403ac011008300b4212403f80820c3c01b802516de31b462c8177002a0ca406a8ac5006a033401f818b00e900fe09f8035002a02a404e8e03010e0ddc0d7803e819b00dc6368177003a00cc2f680cd023231ca06acc59034a406c6db80ff18e102f600a8011017702f464140418082041c0208037004a31cc6308c6d012a05dc562815f0c9231bc190838700ca07d41f8832306be31c2041c07f150632f419e806480eb0d643f6800880df0bc413f4043994202b456b403780860094052803680db02545164037804a010c01b804b8072001201bc037002a003453c8025008600dc0088015159a00f6072837300b500de0128043007a012c01b806180c203e201bca7900722a0403684a3148e04fc037802d043228b40fd8203024600dc50a8a87022209641e9859720123ddc544406f8bee193433a8a85010629b4037406d94fa3fdc542832100ca0e241f883231c322a1a025cc59007a31ac538817501760cac0368c71144201d4637804b0d3101b619585b304420f4c7eb80e703f61a647bb8ce900da31ca05dca71004a31840568ac500ff00b413e40618336065c73a405b8072048c82b403d8086009401c8009017600f462c805b1a76048c072809d06e6018202dc02d000617dc2f687130cae323403f850719223de48138377035e3b5a01ec0bb004a010c01e84a300b6086410180d5043207ec25190a5043a03a202dc4a30bee193433a806f0406016c06ac0db1721016e04180db171d00f601c8009096a025c635803d158a048c072809d00c20d8406d80e316de) (ReplayFast.packedGroup 6 0xcac04a81d31fda3cb40ce81971882111406580088047001c0118005003e01945f9801117da003c195807d0d3217b417f8fe10105008e0038061181100860388b34803301840034015838a3d3c71c4013802201ea004cc1d018a30fa003c023002a00140048a5907022ffc00383d30442301474b83d517d9001e0028c0307022ffc01d8bf3003e141c04c8c070b9209fc7bc8019204e37240038377035e02140788ed70b721b0c022400980460054002800917e600ec52c4009804600540028be5004600540028a59013e001460180a7003e0084603800904ba427c036801d004e02940098bfe804f03840174009843a0ca400f9035006a00245ff80ab07ee012a010c2f5000a300c18780a7003e148c010816f004e01bc81a4027800a0bd40538523180602bc5ff802102de0c3c00f825d00da004c72280e100cd004e0538329000a2ae4021801301861a7c0498c04802b009c0118077002a018c6654015981200540128ca70062000c014802d198100c60188053014a2cd2016c6f302ee0ca475680af199900a6663805b040631d2013c023198e2a2c6048cbb0022324c00a802715ba00b40d2803b194e004c03a85f70d521a7c660864d1be605bc85383231d4a2884666808f1995009e013803b194d009e6048011192600546638027000617dc2f6869f0c9a195c0148cc102ee193c0c88d9e80530054283803d166a06dc0388ed702de0ddc0148080807b03941b9805d012204bc1a882ec804f00c4029803d1669008e61e8c4314ce009c0448022809f1724027408994ce30e4621808b013a310c29180891852025404583c300761b0c1498c30813b30e42918089185202542e48a67187600ec5e990c9186102561e983d50145022e01d8c3107f2036c5af40239872310401183f70129008e6208c39011601e40fa82210b6630a461883d31f9a0c8c1948c3b0a0e02d485390cf215206840b7858308f637b45ee802305ae367a045c0db0115025601d8c30811730fc6208c3916be027401d808b186230a480e8e3d07aa025204ecc3916be30fc6208c3b0ae200ec60e82311862108410f8fcf133230a4185858480d3149c03483cc805f027401a813f1b2a03c41c2802f0255022e74b834f219e10ec04540ab9c92385a053c005180101360268ca68147088461f409f80222fb204cc3f721623f3404acef30d860c8c1bb870b0045023e00186a90a0e3e847cf832302de0c4c80887ae8087020c016804315a9006e2f68ce5003501f6674807d011e38aa00dc5ed0c120cb40bc801a8127419411040878072099c14b80b880fb33a467282a11f8901de0088c9280df39140728067924e0d52025c1990cb1008619485c90042084469c856907e215bc79e8e46804305ac6f3865107e21b8c06b4013805a004c001401180420e040088021000a2f92008c021000a007c177804b013e007401d8005003e02b4008909f0175012e0258021009b00145f9404b804200145f2804d00960084002801d00ce2ffc60382b301a5019e0838020809b0084002801e8043008403383e3004a01347bf8367018235b2026c06f00cd008603383e31ada0134010406f9cfa0d1c0434067997601bc033809500f9019e60480770156019a03bccc71812019c0378f0d0c6a0dc419183d307ce40ec2848077061e345c049835c80ef01dc653406798ea019c59a406f80de021e02680ce80fb3024660807515b901de02f83e906dd01be1b3893880bf3a4c0e880bc8023004404c405d806a415a02dc01500f900a67858fb91e0d007e014801f00ed00a6587801f97ba007c5f9802903ea3022014c01f17e630240148bed00622f9401d8a59001e028c0378c068053300c604805b157200a40838be50076301c04c80a280b730246028be50076041c7868a59180e016c19185e1180101361b683e90619007e0438bff17ba2f94604801f0a3e0134603821d21a2412c32b865504b21b1c38780b6809b302400f81b70a3e300c2e4805d180215ec090856906ee013202ecc09003e01745f680870652017c0078a59014e345c06d806c803f021c5ff8bdd17ca302405981b7006230145f683d5003e301c858865321a1007e60185c9180a0f5413f801f0a0e2f4c1bb85ef1dae01b42f6800f01b6296200fcc030b92148c60283d518020ca400f40b3810e2ffc5ee8be51812300c6028107180e0fdc86880bf0bf602cc60040cf8c3a0d2c17640b38d521c4c059405f97fe017c19480cd814e0c02065c5b30cb5032600180d2818f17ac035404f8a0e013a059c3f71da202cc75240c38bd62882060c44106b902f631b8f588177041c60340998132296205cc13f021d00261798008802300440068a2c816f0fdc39240ab86e236f2053c3d307aa0884602409980162ae2047c2110501020e0168ab880d30f6c22640498a0e03f473b403b829e00ec63a803b00920074178800900722c6c04c8ac518b2004c0128c6b07124164638405f9e5e1a7a01dc14f007501660608c3e807701a45f68049003a016401d808f00be0bc479786c90d3e30241c4904f180901a6024801d00b20bc404c8069000a0bc404f8b3480d30014033c0ed15b900ee012803b17fd017e0328b0480b30164024801d185201a45ee82f101322af40d2805f19f6340a02cc025187101260a7804900a330740288be48093019c04180590092))) (q (q (ReplayFast.packedGroup 4 0x2a401a82f317fe030c6c4801b180a0fdc053804f180d008e0268c3080430094056801f004230e4589905900fd0086003800502ea0082005c02306da0d9c0178039002230e400a801d002200bc018802306e20bbc0038abd1862002c01580c904fe310201cc2ed081601a2018c01100460db402f8c3c80470c34011802f8022310a011c015003a0bbc1c4801107a6001c5ee8c3f183a00347fa82630b4e431c06240158062007c01c80970062007c0118c09010e00bc00380a517e62ffc00a81dd035a02845f6800f00fa0cac34c80cc802b00c4604801f000e005c0118bf3007204fc0468e39002a0ddc0f38057014202e45f68e01001e0cac7f5824f0d4500c6017800702ea008c0d08dfb0c9233940b4800d0c9a066c2fb4015807200540f38e38805f2f740288023034203ac0138029005b30f44fc89f71886001c110807907a630a402a864d1c4e30ec01681f5186100b603c8c2904420f4c003800d065634447f683f121ba3102014c007001a30fc0048203033a33b2013c0291885008e0118c43004e00a61c08c38804f01440118bdd188603ac0138947157a0694014807900b100a655e81a5000e27e461e89f71852025402a864d02be389c0b78c3b214e39dc1d78048804f001c0118bdd001a30f46218a1d06c20dc404d8c291862) (ReplayFast.packedGroup 3 0x2f72009c013003a007c621800b000e30a461d832f02f6389c6db864907a602543758221187230fc78e8ead1881007e00a8013003a001c0298db0803b006c00a80530016001c00b8c0917ba00740538041003e05e4028909f180e17b483680b117e5004e283802518120e045ee8c09002a006c0298007002600845ff8073180a030c360832b17e500960108015003a001c006805300a236c4621838104c630e4004802503ea008a00dc0070042003c00d40218016324c01b8c288037005400e800700660084011801b17ba310c0128129187100960038095018d006e003802100460cac00a801d00660064604801f1806)) (q (ReplayFast.packedGroup 2 0x65c013802d0011001600c8005000e2d4c0088bed001e09745f24005800a331c01f8c3c800b004c012801d0036007c0028add1982001c0ba8015002e002c020805300420cbc73780470f65009600981a10036002c00380170a0e39dc024817f075e3c1c78590a7219e077c5fe8dda803f004c00d8abd034a) (ReplayFast.packedGroup 1 0x1000a001c60e8c4317ba0034004800303ea088434f802307a60fb40358c28801300140038029187e06543564001800a00045ee8033033a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28525 : (runProg 6 (evenMask 217) (s28525,get4 s28525 0) p28525).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h53 h57 h66 h67 h73 h74 h76 h82 h83 h85 h89 h101 h111 h114 h115 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u117 := (R u53 Z2681 53)
  have u54 := (R u53 (R u49 (R u21 Z2688 21) 49) 53)
  have u55 := (R u53 (R u49 (R u21 Z2694 21) 49) 53)
  have u61 := (R u53 (R u49 (R u21 Z2699 21) 49) 53)
  have u37 := (R u53 (R u49 (R u21 Z2700 21) 49) 53)
  have u80 := (R u112 (R u96 (R u76 Z822 76) 96) 112)
  have good : Claims4 f s28525 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4298,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1314,(R (R (R Z6503 u37 37) u89 89) u101 101),Z1314,Z1314⟩,⟨Z2209,(R (R (R Z7540 u37 37) u82 82) u101 101),Z2209,Z2209⟩,Z3337⟩,⟨⟨Z335,Z4508,Z335,Z335⟩,⟨(R u32 Z1532 32),(R (R Z6856 u37 37) u101 101),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2388 112),(R (R Z7731 u61 61) u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3575⟩,⟨⟨(R Z644 u9 9),Z4692,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R Z7082 u82 82) u83 83),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,(R (R Z2864 u54 54) u55 55),Z3831⟩,⟨⟨Z1015,Z5275,Z1015,Z1015⟩,⟨Z2009,(R (R Z7362 u37 37) u101 101),Z2009,Z2009⟩,Z3087,Z4138⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4350,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1377,(R (R (R Z6628 u37 37) u61 61) u101 101),Z1377,Z1377⟩,⟨(R Z2241 u111 111),(R (R Z7582 u83 83) u89 89),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3425⟩,⟨⟨Z383,Z4560,Z383,Z383⟩,⟨(R u32 Z1574 32),(R Z6897 u55 55),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2460 48),(R (R (R Z7772 u37 37) u55 55) u101 101),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3642⟩,⟨⟨(R Z697 u10 10),Z4769,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z7133 u55 55),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,(R u113 Z2927 113),Z3864⟩,⟨⟨Z1095,(R Z5977 u83 83),Z1095,Z1095⟩,⟨(R u48 Z2047 48),Z7395,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z3155 u117 117),Z4176⟩⟩,⟨⟨⟨Z258,Z4400,Z258,Z258⟩,⟨(R u32 Z1426 32),(R Z6765 u82 82),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 (R u76 Z2286 76) 112),(R (R (R Z7610 u37 37) u83 83) u101 101),(R u112 (R u76 Z2286 76) 112),(R u112 (R u76 Z2286 76) 112)⟩,Z3464⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4600,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1606 96),(R (R Z6967 u55 55) u83 83),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2646,(R (R (R Z7807 u37 37) u61 61) u101 101),Z2646,Z2646⟩,Z3697⟩,⟨⟨Z762,Z5065,Z762,Z762⟩,⟨Z1851,(R (R Z7169 u55 55) u61 61),Z1851,Z1851⟩,Z2991,Z3886⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R (R Z6139 u37 37) u101 101),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z7443 u61 61) u89 89),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3211,Z4214⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4462,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u21 Z1480 21),(R (R Z6807 u83 83) u89 89),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2350 48),(R (R (R Z7697 u37 37) u89 89) u101 101),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3514⟩,⟨⟨(R u76 Z600 76),Z4644,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u96 Z1647 96),(R Z7054 u82 82),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u118 Z2776 118),Z3759⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5212,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1924,(R Z7325 u83 83),Z1924,Z1924⟩,Z3032,Z4022⟩,⟨⟨(R u96 Z1235 96),(R (R Z6349 u82 82) u83 83),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2170,(R (R (R Z7497 u55 55) u82 82) u83 83),Z2170,Z2170⟩,(R u112 (R u96 Z3300 96) 112),Z4258⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z4308,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨(R Z1330 u10 10),(R Z6525 u89 89),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2217,(R (R (R (R Z7545 u37 37) u61 61) u82 82) u101 101),Z2217,Z2217⟩,Z3352⟩,⟨⟨(R Z348 u67 67),Z4522,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1546 96),(R (R Z6861 u37 37) u101 101),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2402 48),(R (R Z7741 u37 37) u101 101),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3614⟩,⟨⟨Z653,Z4706,Z653,Z653⟩,⟨(R (R Z1761 u66 66) u114 114),(R (R Z7091 u55 55) u82 82),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,(R u118 Z2869 118),Z3849⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z5361,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R (R Z2024 u101 101) u111 111),Z7368,(R (R Z2024 u101 101) u111 111),(R (R Z2024 u101 101) u111 111)⟩,Z3101,Z4152⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4364,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1396,(R Z6718 u83 83),Z1396,Z1396⟩,⟨(R u48 Z2248 48),(R (R (R Z7589 u37 37) u83 83) u101 101),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3445⟩,⟨⟨Z391,Z4568,Z391,Z391⟩,⟨(R u32 Z1578 32),Z6925,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2469 48),Z7776,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3651⟩,⟨⟨Z705,Z4774,Z705,Z705⟩,⟨Z1821,Z7143,Z1821,Z1821⟩,Z2946,Z3874⟩,⟨⟨(R u118 Z1137 118),Z6039,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u112 Z2061 112),(R Z7409 u82 82),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R (R Z3179 u54 54) u61 61),Z4186⟩⟩,⟨⟨⟨Z267,Z4414,Z267,Z267⟩,⟨(R u96 (R u76 Z1445 76) 96),Z6772,(R u96 (R u76 Z1445 76) 96),(R u96 (R u76 Z1445 76) 96)⟩,⟨Z2308,(R (R Z7619 u55 55) u83 83),Z2308,Z2308⟩,Z3489⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u12 12),Z4614,(R (R (R Z534 u3 3) u9 9) u12 12),(R (R (R Z534 u3 3) u9 9) u12 12)⟩,⟨(R u32 Z1627 32),(R Z6990 u89 89),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7815 u37 37) u101 101),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3706⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z5070,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1857,(R Z7303 u55 55),Z1857,Z1857⟩,(R Z2997 u114 114),Z3986⟩,⟨⟨(R u32 Z1203 32),(R Z6237 u82 82),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2110,(R (R Z7462 u37 37) u101 101),Z2110,Z2110⟩,Z3248,Z4222⟩⟩,⟨⟨⟨Z308,Z4476,Z308,Z308⟩,⟨Z1508,(R Z6812 u83 83),Z1508,Z1508⟩,⟨(R u48 Z2360 48),(R Z7703 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3533⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4654,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u96 Z1652 96),(R (R Z7060 u37 37) u101 101),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u118 (R (R Z2783 u114 114) u117 117) 118),Z3763⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5225,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1963,(R Z7330 u83 83),Z1963,Z1963⟩,(R Z3047 u115 115),Z4034⟩,⟨⟨(R u96 Z1242 96),(R (R (R Z6372 u37 37) u82 82) u101 101),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u74 Z2180 74),(R (R Z7516 u82 82) u89 89),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3317,Z4270⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4322,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1360,(R (R Z6540 u37 37) u101 101),Z1360,Z1360⟩,⟨Z2229,(R (R Z7553 u55 55) u82 82),Z2229,Z2229⟩,Z3385⟩,⟨⟨Z354,Z4538,Z354,Z354⟩,⟨(R u96 Z1556 96),Z6872,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2406 48),(R (R Z7746 u37 37) u101 101),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3618⟩,⟨⟨(R Z666 u73 73),Z4718,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1770,(R (R Z7096 u83 83) u89 89),Z1770,Z1770⟩,Z2876,Z3856⟩,⟨⟨(R u53 (R u21 Z1046 21) 53),Z5571,(R u53 (R u21 Z1046 21) 53),(R u53 (R u21 Z1046 21) 53)⟩,⟨Z2030,(R (R Z7374 u37 37) u101 101),Z2030,Z2030⟩,Z3134,Z4160⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4378,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R (R Z1410 u83 83) u89 89),Z6733,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u112 Z2269 112),(R (R (R Z7597 u37 37) u83 83) u101 101),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3452⟩,⟨⟨(R Z401 u80 80),Z4578,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u32 Z1582 32),Z6939,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2481 112),(R (R Z7793 u55 55) u61 61),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3660⟩,⟨⟨(R u74 Z716 74),Z4780,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1840,(R (R Z7149 u37 37) u101 101),Z1840,Z1840⟩,Z2965,Z3878⟩,⟨⟨(R u21 Z1149 21),(R (R Z6071 u37 37) u101 101),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u112 Z2070 112),(R (R (R Z7415 u37 37) u83 83) u101 101),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z3184 u54 54),Z4194⟩⟩,⟨⟨⟨Z281,Z4430,Z281,Z281⟩,⟨(R u96 Z1452 96),(R (R Z6785 u37 37) u101 101),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2331,(R (R (R Z7629 u55 55) u61 61) u83 83),Z2331,Z2331⟩,Z3498⟩,⟨⟨(R u76 Z544 76),Z4624,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u32 Z1634 32),(R (R Z7001 u37 37) u101 101),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2672,(R Z7828 u55 55),Z2672,Z2672⟩,Z3716⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5131,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1863,(R Z7311 u82 82),Z1863,Z1863⟩,Z3009,Z3998⟩,⟨⟨(R u32 Z1212 32),Z6285,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2135 u73 73),(R (R (R Z7467 u37 37) u61 61) u101 101),(R Z2135 u73 73),(R Z2135 u73 73)⟩,(R Z3258 u111 111),Z4232⟩⟩,⟨⟨⟨Z315,Z4486,Z315,Z315⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R (R Z6831 u37 37) u89 89) u101 101),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2364 48),(R (R (R Z7709 u37 37) u89 89) u101 101),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3557⟩,⟨⟨Z627,Z4668,Z627,Z627⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7066,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2833,Z3799⟩,⟨⟨Z990,Z5237,Z990,Z990⟩,⟨(R u118 Z1969 118),(R Z7346 u89 89),(R u118 Z1969 118),(R u118 Z1969 118)⟩,Z3054,Z4046⟩,⟨⟨Z1250,(R (R Z6405 u83 83) u89 89),Z1250,Z1250⟩,⟨Z2189,(R (R Z7527 u55 55) u82 82),Z2189,Z2189⟩,Z3323,Z4282⟩⟩⟩,⟨⟨⟨⟨Z160,Z4338,Z160,Z160⟩,⟨Z1373,(R (R Z6608 u37 37) u101 101),Z1373,Z1373⟩,⟨(R Z2236 u111 111),(R (R Z7578 u83 83) u89 89),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3395⟩,⟨⟨Z378,Z4550,Z378,Z378⟩,⟨(R u96 Z1560 96),(R Z6888 u83 83),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2410 48),Z7757,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3633⟩,⟨⟨(R Z692 u10 10),Z4732,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1796,(R Z7119 u89 89),Z1796,Z1796⟩,Z2885,Z3860⟩,⟨⟨(R u53 (R u21 Z1057 21) 53),Z5695,(R u53 (R u21 Z1057 21) 53),(R u53 (R u21 Z1057 21) 53)⟩,⟨(R u48 Z2039 48),Z7386,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3144,Z4168⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4390,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1414 32),(R (R Z6740 u37 37) u101 101),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2279 112),(R (R (R Z7605 u37 37) u83 83) u101 101),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3458⟩,⟨⟨(R u76 (R u74 Z497 74) 76),Z4588,(R u76 (R u74 Z497 74) 76),(R u76 (R u74 Z497 74) 76)⟩,⟨(R u96 Z1602 96),(R (R (R Z6951 u37 37) u82 82) u101 101),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2520 113),(R (R Z7801 u37 37) u101 101),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3677⟩,⟨⟨Z747,Z5058,Z747,Z747⟩,⟨Z1846,(R Z7159 u55 55),Z1846,Z1846⟩,Z2973,Z3882⟩,⟨⟨(R Z1173 u55 55),(R Z6115 u82 82),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u112 Z2076 112),(R Z7435 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u118 Z3192 118),Z4204⟩⟩,⟨⟨⟨Z288,Z4446,Z288,Z288⟩,⟨Z1466,(R (R (R Z6798 u37 37) u82 82) u101 101),Z1466,Z1466⟩,⟨(R (R Z2345 u101 101) u111 111),(R (R (R Z7689 u37 37) u89 89) u101 101),(R (R Z2345 u101 101) u111 111),(R (R Z2345 u101 101) u111 111)⟩,Z3506⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4634,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1642 32),(R (R Z7013 u37 37) u101 101),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z7850 u55 55) u61 61),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3735⟩,⟨⟨Z897,Z5193,Z897,Z897⟩,⟨Z1867,(R Z7318 u82 82),Z1867,Z1867⟩,(R (R Z3023 u51 51) u57 57),Z4012⟩,⟨⟨(R u32 Z1219 32),Z6315,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2162 u10 10),(R (R (R Z7490 u82 82) u83 83) u89 89),(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R u48 (R u32 Z3274 32) 48),Z4246⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4498,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1522 32),(R (R Z6840 u37 37) u101 101),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2378 112),(R (R Z7719 u55 55) u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3563⟩,⟨⟨Z634,Z4682,Z634,Z634⟩,⟨Z1725,Z7075,Z1725,Z1725⟩,(R (R Z2839 u115 115) u117 117),Z3827⟩,⟨⟨Z999,Z5258,Z999,Z999⟩,⟨Z1984,Z7353,Z1984,Z1984⟩,Z3078,Z4130⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z6419 u37 37) u83 83) u101 101),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2204,(R (R Z7535 u55 55) u82 82),Z2204,Z2204⟩,Z3327,Z4290⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),Z4300,(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,⟨Z1316,(R (R (R Z6504 u37 37) u89 89) u101 101),Z1316,Z1316⟩,⟨Z2211,(R (R (R (R Z7542 u37 37) u55 55) u82 82) u101 101),Z2211,Z2211⟩,Z3339⟩,⟨⟨Z336,Z4510,Z336,Z336⟩,⟨(R u32 Z1533 32),(R (R Z6857 u37 37) u101 101),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2389 112),(R (R Z7733 u37 37) u101 101),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3589⟩,⟨⟨Z647,Z4694,Z647,Z647⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R Z7084 u82 82) u89 89),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,(R Z2865 u55 55),Z3832⟩,⟨⟨Z1034,Z5290,Z1034,Z1034⟩,⟨Z2010,Z7363,Z2010,Z2010⟩,Z3092,Z4142⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4354,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1378,Z6629,Z1378,Z1378⟩,⟨Z2242,(R (R (R Z7584 u55 55) u83 83) u89 89),Z2242,Z2242⟩,Z3427⟩,⟨⟨Z385,Z4562,Z385,Z385⟩,⟨(R u32 Z1575 32),Z6898,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2461 48),(R (R Z7773 u37 37) u101 101),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3644⟩,⟨⟨(R u74 Z702 74),Z4770,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1818,(R (R Z7137 u37 37) u101 101),Z1818,Z1818⟩,(R u113 Z2930 113),Z3866⟩,⟨⟨(R u21 Z1096 21),Z6005,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u48 Z2048 48),(R (R Z7400 u82 82) u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z3156 u117 117),Z4178⟩⟩,⟨⟨⟨Z261,Z4402,Z261,Z261⟩,⟨(R u32 Z1431 32),(R Z6766 u83 83),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 (R u76 Z2287 76) 112),(R (R (R (R Z7611 u37 37) u61 61) u83 83) u101 101),(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,Z3465⟩,⟨⟨Z512,Z4602,Z512,Z512⟩,⟨(R u96 Z1607 96),(R Z6969 u83 83),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2647,(R (R (R Z7812 u37 37) u55 55) u101 101),Z2647,Z2647⟩,Z3699⟩,⟨⟨Z764,Z5066,Z764,Z764⟩,⟨Z1852,(R Z7294 u83 83),Z1852,Z1852⟩,(R Z2993 u114 114),Z3978⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z6145,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7445 u37 37) u101 101),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R (R Z3233 u55 55) u61 61),Z4216⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4466,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u21 Z1483 21),(R Z6808 u83 83),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2351 48),(R Z7698 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3515⟩,⟨⟨(R u76 (R u74 Z605 74) 76),Z4646,(R u76 (R u74 Z605 74) 76),(R u76 (R u74 Z605 74) 76)⟩,⟨(R u96 Z1648 96),(R Z7055 u83 83),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u118 Z2780 118),Z3760⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5213,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R Z1948 u37 37) u54 54),(R Z7326 u83 83),(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,Z3035,Z4026⟩,⟨⟨(R u96 Z1236 96),(R (R Z6357 u82 82) u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u74 Z2171 74),(R (R Z7499 u82 82) u83 83),(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R u112 (R u96 Z3306 96) 112),Z4260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4310,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1333 u10 10),(R (R Z6529 u61 61) u89 89),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2219,(R Z7546 u82 82),Z2219,Z2219⟩,Z3357⟩,⟨⟨(R Z349 u67 67),Z4526,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1547 96),(R (R (R Z6862 u37 37) u61 61) u101 101),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2403 48),(R (R Z7742 u37 37) u101 101),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3615⟩,⟨⟨Z654,Z4710,Z654,Z654⟩,⟨(R (R Z1762 u66 66) u114 114),(R Z7092 u82 82),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,(R u118 Z2870 118),Z3852⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z5377,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨(R (R Z2025 u101 101) u111 111),(R (R Z7370 u37 37) u101 101),(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,Z3103,Z4154⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4366,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1405,Z6721,Z1405,Z1405⟩,⟨(R u48 Z2253 48),(R Z7591 u83 83),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3446⟩,⟨⟨Z392,Z4570,Z392,Z392⟩,⟨(R u32 Z1579 32),Z6930,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2471 48),(R Z7783 u55 55),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3654⟩,⟨⟨Z706,Z4775,Z706,Z706⟩,⟨Z1822,(R (R Z7145 u37 37) u101 101),Z1822,Z1822⟩,Z2958,Z3875⟩,⟨⟨(R u118 Z1141 118),(R Z6059 u89 89),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u112 Z2064 112),(R (R Z7410 u61 61) u82 82),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R (R Z3180 u54 54) u61 61),Z4188⟩⟩,⟨⟨⟨Z272,Z4418,Z272,Z272⟩,⟨(R u96 Z1446 96),Z6773,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2318 u61 61),(R Z7621 u83 83),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3493⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u12 12),Z4616,(R (R (R Z536 u3 3) u9 9) u12 12),(R (R (R Z536 u3 3) u9 9) u12 12)⟩,⟨(R u32 Z1629 32),(R (R Z6991 u61 61) u89 89),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R (R Z7816 u37 37) u61 61) u101 101),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3707⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z5071,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1858,Z7305,Z1858,Z1858⟩,Z2999,Z3988⟩,⟨⟨(R u32 Z1206 32),Z6253,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2131 u73 73),(R (R (R Z7464 u37 37) u55 55) u101 101),(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z3250,Z4226⟩⟩,⟨⟨⟨Z309,Z4478,Z309,Z309⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R Z6814 u55 55) u83 83),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2361 48),(R (R (R Z7705 u37 37) u89 89) u101 101),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3540⟩,⟨⟨Z618,Z4658,Z618,Z618⟩,⟨(R u96 Z1656 96),Z7061,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u118 (R (R Z2785 u114 114) u117 117) 118),Z3764⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5226,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u118 Z1966 118),(R Z7343 u89 89),(R u118 Z1966 118),(R u118 Z1966 118)⟩,(R Z3049 u115 115),Z4038⟩,⟨⟨(R u96 Z1244 96),(R Z6373 u82 82),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u74 Z2181 74),(R (R Z7520 u82 82) u89 89),(R u74 Z2181 74),(R u74 Z2181 74)⟩,Z3318,Z4274⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4326,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1362,Z6561,Z1362,Z1362⟩,⟨Z2230,(R Z7555 u82 82),Z2230,Z2230⟩,Z3386⟩,⟨⟨Z374,Z4542,Z374,Z374⟩,⟨(R u96 Z1557 96),(R Z6873 u61 61),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2407 48),(R (R (R Z7747 u37 37) u61 61) u101 101),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3619⟩,⟨⟨(R Z669 u73 73),Z4722,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z7099 u37 37) u83 83) u101 101),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R u118 Z2878 118),Z3857⟩,⟨⟨(R u21 Z1050 21),Z5670,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R u48 Z2032 48),(R (R Z7375 u37 37) u101 101),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3135,Z4162⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4382,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R Z1411 u83 83),(R Z6735 u83 83),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u112 Z2273 112),(R Z7598 u83 83),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3454⟩,⟨⟨(R Z403 u80 80),Z4582,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u96 Z1599 96),(R Z6945 u61 61),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 (R (R Z2487 u80 80) u111 111) 112),(R (R Z7797 u37 37) u101 101),(R u112 (R (R Z2487 u80 80) u111 111) 112),(R u112 (R (R Z2487 u80 80) u111 111) 112)⟩,Z3672⟩,⟨⟨(R Z721 u80 80),Z4782,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1843,(R (R Z7150 u37 37) u101 101),Z1843,Z1843⟩,(R (R Z2968 u50 50) u57 57),Z3879⟩,⟨⟨(R u21 Z1151 21),Z6105,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u112 Z2071 112),(R Z7416 u83 83),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u118 Z3189 118),Z4196⟩⟩,⟨⟨⟨Z282,Z4434,Z282,Z282⟩,⟨(R u96 (R u76 Z1456 76) 96),(R (R Z6795 u82 82) u89 89),(R u96 (R u76 Z1456 76) 96),(R u96 (R u76 Z1456 76) 96)⟩,⟨Z2340,(R Z7630 u83 83),Z2340,Z2340⟩,Z3500⟩,⟨⟨(R u76 Z545 76),Z4626,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u32 Z1635 32),(R (R Z7009 u37 37) u101 101),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨Z2673,(R Z7837 u55 55),Z2673,Z2673⟩,Z3719⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5136,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1864,(R (R (R Z7312 u37 37) u82 82) u101 101),Z1864,Z1864⟩,Z3018,Z4002⟩,⟨⟨(R u32 Z1215 32),Z6287,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2136,(R Z7473 u61 61),Z2136,Z2136⟩,(R Z3260 u111 111),Z4234⟩⟩,⟨⟨⟨Z316,Z4490,Z316,Z316⟩,⟨Z1519,(R Z6832 u89 89),Z1519,Z1519⟩,⟨(R u112 Z2375 112),(R (R (R Z7710 u37 37) u89 89) u101 101),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3559⟩,⟨⟨Z628,Z4670,Z628,Z628⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7068 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z2834 u115 115) u117 117),Z3800⟩,⟨⟨Z991,Z5248,Z991,Z991⟩,⟨(R u118 Z1970 118),(R (R Z7349 u55 55) u89 89),(R u118 Z1970 118),(R u118 Z1970 118)⟩,Z3074,Z4122⟩,⟨⟨Z1255,(R Z6409 u83 83),Z1255,Z1255⟩,⟨Z2191,(R (R (R Z7531 u37 37) u82 82) u101 101),Z2191,Z2191⟩,Z3324,Z4284⟩⟩⟩,⟨⟨⟨⟨(R Z164 u3 3),Z4342,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1374,(R (R (R Z6613 u37 37) u55 55) u101 101),Z1374,Z1374⟩,⟨(R Z2237 u111 111),(R (R Z7579 u83 83) u89 89),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3397⟩,⟨⟨Z379,Z4554,Z379,Z379⟩,⟨(R u96 Z1561 96),(R Z6890 u89 89),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2411 48),(R Z7763 u55 55),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3635⟩,⟨⟨(R Z693 u10 10),Z4751,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R Z1812 u115 115),(R (R (R Z7120 u37 37) u89 89) u101 101),(R Z1812 u115 115),(R Z1812 u115 115)⟩,Z2891,Z3861⟩,⟨⟨(R u53 (R u21 Z1058 21) 53),Z5703,(R u53 (R u21 Z1058 21) 53),(R u53 (R u21 Z1058 21) 53)⟩,⟨(R u48 Z2041 48),(R Z7392 u55 55),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3147,Z4170⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z4392,(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,⟨(R u32 Z1418 32),Z6742,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2280 112),(R (R (R Z7606 u37 37) u83 83) u101 101),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3460⟩,⟨⟨(R u76 (R u74 Z498 74) 76),Z4590,(R u76 (R u74 Z498 74) 76),(R u76 (R u74 Z498 74) 76)⟩,⟨(R u96 Z1603 96),(R (R Z6955 u55 55) u82 82),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R (R (R Z7802 u37 37) u61 61) u101 101),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117)⟩,Z3680⟩,⟨⟨Z748,Z5059,Z748,Z748⟩,⟨Z1847,Z7161,Z1847,Z1847⟩,Z2984,Z3883⟩,⟨⟨Z1184,Z6129,Z1184,Z1184⟩,⟨Z2079,(R (R (R Z7436 u37 37) u89 89) u101 101),Z2079,Z2079⟩,(R u118 Z3193 118),Z4206⟩⟩,⟨⟨⟨Z289,Z4450,Z289,Z289⟩,⟨(R u21 Z1471 21),(R Z6800 u82 82),(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R (R Z2347 u101 101) u111 111),(R Z7691 u89 89),(R (R Z2347 u101 101) u111 111),(R (R Z2347 u101 101) u111 111)⟩,Z3508⟩,⟨⟨(R u76 (R u74 Z593 74) 76),Z4636,(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨(R u96 Z1643 96),(R (R Z7014 u37 37) u101 101),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R Z7851 u55 55) u61 61),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3737⟩,⟨⟨Z900,Z5195,Z900,Z900⟩,⟨Z1868,(R Z7322 u83 83),Z1868,Z1868⟩,(R (R Z3025 u51 51) u57 57),Z4014⟩,⟨⟨(R u32 Z1221 32),(R (R Z6317 u37 37) u101 101),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2164,(R (R Z7491 u82 82) u83 83),Z2164,Z2164⟩,(R u48 (R u32 Z3280 32) 48),Z4248⟩⟩,⟨⟨⟨Z329,Z4500,Z329,Z329⟩,⟨(R u32 Z1523 32),Z6842,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2385 112),(R Z7721 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3564⟩,⟨⟨Z638,Z4686,Z638,Z638⟩,⟨Z1727,Z7076,Z1727,Z1727⟩,Z2840,Z3828⟩,⟨⟨Z1005,Z5259,Z1005,Z1005⟩,⟨Z1995,(R (R Z7354 u37 37) u101 101),Z1995,Z1995⟩,Z3080,Z4132⟩,⟨⟨Z1307,(R Z6425 u83 83),Z1307,Z1307⟩,⟨Z2205,(R Z7537 u82 82),Z2205,Z2205⟩,Z3328,Z4292⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4302,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1322,(R (R Z6517 u55 55) u89 89),Z1322,Z1322⟩,⟨Z2212,(R (R (R Z7543 u37 37) u82 82) u101 101),Z2212,Z2212⟩,Z3341⟩,⟨⟨Z346,Z4514,Z346,Z346⟩,⟨(R u32 Z1534 32),(R (R (R Z6859 u37 37) u55 55) u101 101),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2390 112),Z7734,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3591⟩,⟨⟨Z648,Z4698,Z648,Z648⟩,⟨Z1749,(R (R (R Z7087 u37 37) u82 82) u101 101),Z1749,Z1749⟩,(R Z2866 u54 54),Z3842⟩,⟨⟨Z1035,Z5296,Z1035,Z1035⟩,⟨Z2013,Z7364,Z2013,Z2013⟩,Z3099,Z4146⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4358,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1380,Z6665,Z1380,Z1380⟩,⟨(R u48 Z2243 48),(R (R Z7585 u83 83) u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3428⟩,⟨⟨Z386,Z4564,Z386,Z386⟩,⟨(R u32 Z1576 32),Z6899,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2464 48),(R (R Z7774 u37 37) u101 101),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3647⟩,⟨⟨(R u74 Z703 74),Z4771,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1819,Z7139,Z1819,Z1819⟩,(R u113 Z2933 113),Z3868⟩,⟨⟨(R u21 Z1101 21),Z6029,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u48 Z2050 48),(R (R (R Z7403 u37 37) u82 82) u101 101),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z3157 u117 117),Z4182⟩⟩,⟨⟨⟨Z262,Z4406,Z262,Z262⟩,⟨(R u96 Z1440 96),(R Z6768 u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2295,(R (R Z7614 u55 55) u83 83),Z2295,Z2295⟩,Z3467⟩,⟨⟨Z531,Z4606,Z531,Z531⟩,⟨(R u96 Z1608 96),(R (R (R Z6984 u37 37) u89 89) u101 101),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2648,(R (R (R Z7813 u37 37) u55 55) u101 101),Z2648,Z2648⟩,Z3703⟩,⟨⟨Z767,Z5067,Z767,Z767⟩,⟨Z1854,(R Z7296 u89 89),Z1854,Z1854⟩,(R Z2994 u114 114),Z3982⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R Z6153 u55 55),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7453 u37 37) u101 101),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R (R Z3235 u55 55) u61 61),Z4218⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4470,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R Z1489 u61 61),(R Z6809 u83 83),(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u48 Z2352 48),(R Z7699 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3521⟩,⟨⟨(R u76 (R u74 Z606 74) 76),Z4650,(R u76 (R u74 Z606 74) 76),(R u76 (R u74 Z606 74) 76)⟩,⟨(R u96 Z1649 96),(R Z7057 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u118 (R (R Z2781 u114 114) u117 117) 118),Z3761⟩,⟨⟨Z941,Z5215,Z941,Z941⟩,⟨(R Z1950 u54 54),(R (R Z7328 u55 55) u83 83),(R Z1950 u54 54),(R Z1950 u54 54)⟩,Z3044,Z4028⟩,⟨⟨(R u96 Z1238 96),(R Z6361 u82 82),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u74 Z2172 74),(R (R (R (R Z7514 u37 37) u82 82) u89 89) u101 101),(R u74 Z2172 74),(R u74 Z2172 74)⟩,(R u112 (R u96 Z3309 96) 112),Z4262⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4314,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u74 Z1352 74),(R (R Z6537 u37 37) u101 101),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2224,(R (R Z7548 u55 55) u82 82),Z2224,Z2224⟩,Z3375⟩,⟨⟨(R Z352 u67 67),Z4530,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1548 96),(R Z6870 u55 55),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2404 48),(R (R (R Z7744 u37 37) u55 55) u101 101),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3616⟩,⟨⟨Z660,Z4714,Z660,Z660⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z7093 u82 82),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,Z2872,Z3854⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z5402,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨(R (R Z2027 u101 101) u111 111),(R (R Z7371 u37 37) u101 101),(R (R Z2027 u101 101) u111 111),(R (R Z2027 u101 101) u111 111)⟩,Z3104,Z4156⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4370,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R (R Z1407 u83 83) u89 89),(R (R Z6723 u37 37) u101 101),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u48 Z2254 48),(R (R Z7593 u55 55) u83 83),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3447⟩,⟨⟨Z395,Z4574,Z395,Z395⟩,⟨(R u32 Z1580 32),Z6936,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2477 112),Z7785,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3656⟩,⟨⟨(R u74 Z714 74),Z4777,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1828,(R (R Z7146 u37 37) u101 101),Z1828,Z1828⟩,Z2959,Z3876⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z6061,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u112 Z2065 112),(R (R Z7412 u83 83) u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z3181 u61 61),Z4190⟩⟩,⟨⟨⟨Z275,Z4422,Z275,Z275⟩,⟨(R u96 Z1450 96),Z6777,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R Z2319 u37 37) u61 61),(R (R Z7627 u55 55) u83 83),(R (R Z2319 u37 37) u61 61),(R (R Z2319 u37 37) u61 61)⟩,Z3495⟩,⟨⟨(R (R Z537 u3 3) u12 12),Z4618,(R (R Z537 u3 3) u12 12),(R (R Z537 u3 3) u12 12)⟩,⟨(R u32 Z1630 32),(R (R Z6993 u37 37) u101 101),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z7817 u37 37) u61 61) u101 101),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3708⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z5072,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1859,(R Z7306 u61 61),Z1859,Z1859⟩,Z3005,Z3990⟩,⟨⟨(R u32 Z1209 32),(R (R Z6261 u37 37) u101 101),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2133 u73 73),(R (R Z7465 u37 37) u101 101),(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z3252,Z4228⟩⟩,⟨⟨⟨Z310,Z4482,Z310,Z310⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6816 u83 83),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2362 48),(R (R (R Z7706 u37 37) u89 89) u101 101),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3553⟩,⟨⟨Z621,Z4662,Z621,Z621⟩,⟨(R u96 (R Z1658 u80 80) 96),Z7062,(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,Z2821,Z3793⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5228,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u118 Z1967 118),(R Z7344 u89 89),(R u118 Z1967 118),(R u118 Z1967 118)⟩,(R Z3051 u115 115),Z4042⟩,⟨⟨(R u96 Z1245 96),(R Z6377 u82 82),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u74 Z2182 74),(R (R (R Z7523 u37 37) u82 82) u101 101),(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3319,Z4276⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4330,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1368,(R (R Z6572 u37 37) u101 101),Z1368,Z1368⟩,⟨Z2231,(R (R Z7562 u55 55) u82 82),Z2231,Z2231⟩,Z3392⟩,⟨⟨Z375,Z4546,Z375,Z375⟩,⟨(R u96 Z1558 96),(R Z6879 u55 55),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2408 48),Z7752,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3620⟩,⟨⟨(R Z670 u73 73),Z4726,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7101 u83 83),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R u118 Z2879 118),Z3858⟩,⟨⟨(R u53 (R u21 Z1051 21) 53),Z5685,(R u53 (R u21 Z1051 21) 53),(R u53 (R u21 Z1051 21) 53)⟩,⟨(R u48 Z2035 48),(R (R (R Z7376 u37 37) u61 61) u101 101),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3138,Z4164⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4384,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1412 u83 83) u89 89),(R Z6737 u89 89),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u112 Z2274 112),(R (R Z7601 u55 55) u83 83),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3455⟩,⟨⟨(R Z404 u80 80),Z4584,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u96 Z1600 96),(R (R Z6946 u82 82) u83 83),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u113 Z2518 113),(R (R (R Z7799 u37 37) u55 55) u101 101),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3674⟩,⟨⟨Z724,Z4847,Z724,Z724⟩,⟨Z1844,(R (R (R Z7151 u37 37) u61 61) u101 101),Z1844,Z1844⟩,(R (R Z2970 u50 50) u57 57),Z3880⟩,⟨⟨(R u21 Z1159 21),Z6109,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u112 Z2073 112),(R Z7421 u83 83),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3190,Z4198⟩⟩,⟨⟨⟨Z283,Z4438,Z283,Z283⟩,⟨(R u96 Z1457 96),(R Z6796 u82 82),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z2342 u101 101) u111 111),(R (R Z7632 u61 61) u83 83),(R (R Z2342 u101 101) u111 111),(R (R Z2342 u101 101) u111 111)⟩,Z3503⟩,⟨⟨(R u76 Z548 76),Z4628,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u32 Z1637 32),(R (R Z7010 u37 37) u101 101),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2674,(R Z7838 u55 55),Z2674,Z2674⟩,Z3721⟩,⟨⟨Z894,Z5170,Z894,Z894⟩,⟨Z1865,(R Z7314 u82 82),Z1865,Z1865⟩,(R (R Z3020 u51 51) u57 57),Z4006⟩,⟨⟨(R u32 Z1216 32),(R Z6293 u82 82),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2144,(R Z7483 u55 55),Z2144,Z2144⟩,(R Z3261 u111 111),Z4238⟩⟩,⟨⟨⟨Z320,Z4492,Z320,Z320⟩,⟨(R u32 Z1520 32),(R Z6833 u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2376 112),(R (R (R (R Z7711 u37 37) u61 61) u89 89) u101 101),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3560⟩,⟨⟨Z632,Z4674,Z632,Z632⟩,⟨Z1712,(R Z7069 u83 83),Z1712,Z1712⟩,(R (R Z2835 u115 115) u117 117),Z3823⟩,⟨⟨Z992,Z5250,Z992,Z992⟩,⟨(R Z1972 u101 101),(R Z7350 u89 89),(R Z1972 u101 101),(R Z1972 u101 101)⟩,Z3075,Z4124⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6413 u83 83),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2199,(R Z7532 u82 82),Z2199,Z2199⟩,Z3325,Z4286⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u3 3) u12 12),Z4346,(R (R Z165 u3 3) u12 12),(R (R Z165 u3 3) u12 12)⟩,⟨Z1375,(R (R (R Z6616 u37 37) u55 55) u101 101),Z1375,Z1375⟩,⟨(R Z2238 u111 111),(R (R (R (R Z7580 u37 37) u83 83) u89 89) u101 101),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3399⟩,⟨⟨Z380,Z4556,Z380,Z380⟩,⟨Z1572,Z6892,Z1572,Z1572⟩,⟨(R u48 Z2456 48),(R (R Z7769 u37 37) u101 101),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3639⟩,⟨⟨(R Z694 u10 10),Z4762,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R Z7124 u55 55) u89 89),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R u113 Z2921 113),Z3862⟩,⟨⟨(R u53 (R u21 Z1062 21) 53),Z5707,(R u53 (R u21 Z1062 21) 53),(R u53 (R u21 Z1062 21) 53)⟩,⟨(R u48 Z2044 48),(R Z7393 u55 55),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R Z3152 u117 117),Z4172⟩⟩,⟨⟨⟨Z247,Z4394,Z247,Z247⟩,⟨(R u32 Z1420 32),(R Z6744 u55 55),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 (R u76 Z2281 76) 112),(R (R (R (R Z7608 u37 37) u55 55) u83 83) u101 101),(R u112 (R u76 Z2281 76) 112),(R u112 (R u76 Z2281 76) 112)⟩,Z3462⟩,⟨⟨(R u76 (R u74 Z501 74) 76),Z4594,(R u76 (R u74 Z501 74) 76),(R u76 (R u74 Z501 74) 76)⟩,⟨(R u96 Z1604 96),(R (R (R Z6963 u37 37) u83 83) u101 101),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2628,(R (R (R Z7804 u37 37) u55 55) u101 101),Z2628,Z2628⟩,Z3683⟩,⟨⟨Z749,Z5061,Z749,Z749⟩,⟨Z1848,(R Z7167 u55 55),Z1848,Z1848⟩,Z2985,Z3884⟩,⟨⟨Z1194,Z6133,Z1194,Z1194⟩,⟨Z2083,(R Z7441 u89 89),Z2083,Z2083⟩,(R u118 Z3201 118),Z4210⟩⟩,⟨⟨⟨Z293,Z4454,Z293,Z293⟩,⟨Z1472,(R (R Z6802 u55 55) u82 82),Z1472,Z1472⟩,⟨Z2348,(R (R Z7693 u55 55) u89 89),Z2348,Z2348⟩,Z3509⟩,⟨⟨(R u76 (R u74 Z594 74) 76),Z4638,(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨(R u96 Z1644 96),(R (R (R Z7015 u37 37) u61 61) u101 101),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z7852 u61 61),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3756⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5198,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1869,(R Z7323 u83 83),Z1869,Z1869⟩,Z3029,Z4018⟩,⟨⟨(R u96 Z1229 96),(R Z6345 u61 61),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u74 Z2166 74),(R (R (R (R Z7493 u37 37) u82 82) u83 83) u101 101),(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R u48 (R u32 Z3283 32) 48),Z4250⟩⟩,⟨⟨⟨Z330,Z4502,Z330,Z330⟩,⟨(R u32 Z1530 32),(R (R Z6848 u37 37) u101 101),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2386 112),(R (R Z7728 u55 55) u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3566⟩,⟨⟨(R Z639 u9 9),Z4688,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1730,(R Z7078 u55 55),Z1730,Z1730⟩,(R (R Z2861 u54 54) u55 55),Z3829⟩,⟨⟨Z1011,Z5261,Z1011,Z1011⟩,⟨(R (R Z2001 u37 37) u55 55),Z7355,(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,Z3081,Z4134⟩,⟨⟨Z1309,(R (R Z6433 u55 55) u83 83),Z1309,Z1309⟩,⟨Z2206,(R (R Z7538 u61 61) u82 82),Z2206,Z2206⟩,Z3333,Z4294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4306,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1325,(R (R Z6519 u55 55) u89 89),Z1325,Z1325⟩,⟨Z2214,(R (R (R Z7544 u37 37) u82 82) u101 101),Z2214,Z2214⟩,Z3351⟩,⟨⟨(R Z347 u67 67),Z4518,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1535 32),(R (R Z6860 u37 37) u101 101),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2399,Z7735,Z2399,Z2399⟩,Z3613⟩,⟨⟨Z652,Z4702,Z652,Z652⟩,⟨(R Z1759 u114 114),(R Z7089 u82 82),(R Z1759 u114 114),(R Z1759 u114 114)⟩,(R u118 Z2867 118),Z3847⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z5312,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z2022,Z7367,Z2022,Z2022⟩,Z3100,Z4150⟩⟩,⟨⟨⟨Z194,Z4362,Z194,Z194⟩,⟨Z1385,(R Z6717 u82 82),Z1385,Z1385⟩,⟨(R u48 Z2247 48),(R (R Z7586 u83 83) u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3430⟩,⟨⟨Z389,Z4566,Z389,Z389⟩,⟨(R u32 Z1577 32),(R (R Z6924 u37 37) u101 101),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2467 48),(R (R (R Z7775 u37 37) u61 61) u101 101),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3649⟩,⟨⟨(R u74 Z704 74),Z4773,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1820,(R Z7141 u55 55),Z1820,Z1820⟩,(R u113 Z2936 113),Z3873⟩,⟨⟨(R Z1121 u54 54),Z6037,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u112 Z2058 112),(R (R Z7407 u55 55) u82 82),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3158,Z4184⟩⟩,⟨⟨⟨Z263,Z4410,Z263,Z263⟩,⟨(R u96 Z1444 96),(R (R Z6771 u37 37) u101 101),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2302,(R Z7616 u83 83),Z2302,Z2302⟩,Z3488⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u12 12),Z4610,(R (R (R Z533 u3 3) u9 9) u12 12),(R (R (R Z533 u3 3) u9 9) u12 12)⟩,⟨Z1624,(R Z6986 u89 89),Z1624,Z1624⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R (R (R Z7814 u37 37) u55 55) u61 61) u101 101),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3704⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z5069,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1856,(R (R Z7299 u37 37) u101 101),Z1856,Z1856⟩,(R Z2996 u114 114),Z3984⟩,⟨⟨Z1201,(R Z6155 u55 55),Z1201,Z1201⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7461 u37 37) u101 101),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R Z3236 u55 55),Z4220⟩⟩,⟨⟨⟨Z300,Z4474,Z300,Z300⟩,⟨Z1502,(R (R (R Z6810 u37 37) u83 83) u101 101),Z1502,Z1502⟩,⟨(R u48 Z2359 48),(R (R Z7701 u55 55) u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3524⟩,⟨⟨(R u76 (R u74 Z607 74) 76),Z4652,(R u76 (R u74 Z607 74) 76),(R u76 (R u74 Z607 74) 76)⟩,⟨(R u96 Z1651 96),Z7059,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u118 (R (R Z2782 u114 114) u117 117) 118),Z3762⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5218,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u118 Z1962 118),(R Z7329 u83 83),(R u118 Z1962 118),(R u118 Z1962 118)⟩,(R Z3046 u115 115),Z4030⟩,⟨⟨(R u96 Z1241 96),(R (R (R Z6369 u37 37) u82 82) u101 101),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u74 Z2177 74),(R (R Z7515 u82 82) u89 89),(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R u112 (R u96 Z3310 96) 112),Z4266⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4318,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1355 u82 82) u89 89),(R (R Z6539 u37 37) u101 101),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2225,(R Z7550 u82 82),Z2225,Z2225⟩,Z3384⟩,⟨⟨Z353,Z4534,Z353,Z353⟩,⟨(R u96 Z1549 96),Z6871,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2405 48),(R (R Z7745 u37 37) u101 101),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3617⟩,⟨⟨(R Z665 u73 73),Z4716,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1765,(R (R Z7094 u61 61) u82 82),Z1765,Z1765⟩,Z2873,Z3855⟩,⟨⟨(R u21 Z1044 21),Z5530,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R Z2029 u101 101) u111 111),(R (R (R Z7373 u37 37) u55 55) u101 101),(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,Z3132,Z4158⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4374,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R Z1408 u83 83) u89 89),Z6725,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u48 Z2259 48),(R Z7595 u83 83),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3451⟩,⟨⟨Z398,Z4576,Z398,Z398⟩,⟨(R u32 Z1581 32),(R (R Z6938 u37 37) u101 101),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2478 112),(R Z7792 u55 55),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3658⟩,⟨⟨(R u74 Z715 74),Z4779,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1834,(R (R (R Z7148 u37 37) u55 55) u101 101),Z1834,Z1834⟩,Z2962,Z3877⟩,⟨⟨Z1148,(R (R Z6069 u37 37) u101 101),Z1148,Z1148⟩,⟨(R u112 Z2067 112),(R Z7414 u83 83),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R Z3182 u54 54) u61 61),Z4192⟩⟩,⟨⟨⟨Z276,Z4426,Z276,Z276⟩,⟨(R u96 (R u76 Z1451 76) 96),(R Z6782 u89 89),(R u96 (R u76 Z1451 76) 96),(R u96 (R u76 Z1451 76) 96)⟩,⟨Z2327,(R (R Z7628 u55 55) u83 83),Z2327,Z2327⟩,Z3496⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4622,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1633 32),(R Z7000 u61 61),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2671,(R Z7827 u55 55),Z2671,Z2671⟩,Z3710⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5113,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1860,(R (R Z7307 u82 82) u83 83),Z1860,Z1860⟩,Z3006,Z3994⟩,⟨⟨(R u32 Z1210 32),Z6269,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2134 u73 73),(R (R Z7466 u37 37) u101 101),(R Z2134 u73 73),(R Z2134 u73 73)⟩,Z3255,Z4230⟩⟩,⟨⟨⟨Z314,Z4484,Z314,Z314⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z6817 u61 61) u83 83),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2363 48),(R (R (R (R Z7708 u37 37) u55 55) u89 89) u101 101),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3555⟩,⟨⟨Z622,Z4666,Z622,Z622⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7064 u55 55),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2822,Z3794⟩,⟨⟨Z989,Z5233,Z989,Z989⟩,⟨Z1968,(R (R (R Z7345 u37 37) u89 89) u101 101),Z1968,Z1968⟩,Z3052,Z4044⟩,⟨⟨(R u96 Z1247 96),(R Z6393 u82 82),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2183,(R Z7525 u82 82),Z2183,Z2183⟩,Z3320,Z4278⟩⟩⟩,⟨⟨⟨⟨Z141,Z4334,Z141,Z141⟩,⟨Z1371,Z6577,Z1371,Z1371⟩,⟨Z2235,(R (R (R Z7563 u55 55) u61 61) u82 82),Z2235,Z2235⟩,Z3393⟩,⟨⟨Z377,Z4548,Z377,Z377⟩,⟨(R u96 Z1559 96),(R Z6887 u82 82),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2409 48),(R Z7755 u55 55),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3632⟩,⟨⟨Z671,Z4730,Z671,Z671⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7103 u55 55) u83 83),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R u118 Z2882 118),Z3859⟩,⟨⟨(R u53 (R u21 Z1052 21) 53),Z5691,(R u53 (R u21 Z1052 21) 53),(R u53 (R u21 Z1052 21) 53)⟩,⟨(R u48 Z2038 48),Z7381,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3141,Z4166⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4386,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1413,Z6739,Z1413,Z1413⟩,⟨(R u112 (R u76 Z2275 76) 112),(R Z7603 u83 83),(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,Z3456⟩,⟨⟨(R Z405 u80 80),Z4586,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u96 Z1601 96),(R Z6949 u82 82),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2519 113),(R (R Z7800 u37 37) u101 101),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3675⟩,⟨⟨Z735,Z5057,Z735,Z735⟩,⟨Z1845,(R Z7154 u55 55),Z1845,Z1845⟩,(R (R Z2971 u50 50) u57 57),Z3881⟩,⟨⟨(R u21 Z1160 21),(R Z6113 u82 82),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u112 Z2074 112),(R (R Z7422 u61 61) u83 83),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3191,Z4202⟩⟩,⟨⟨⟨Z287,Z4442,Z287,Z287⟩,⟨(R u96 (R u76 Z1458 76) 96),(R Z6797 u82 82),(R u96 (R u76 Z1458 76) 96),(R u96 (R u76 Z1458 76) 96)⟩,⟨(R (R Z2343 u101 101) u111 111),(R Z7688 u89 89),(R (R Z2343 u101 101) u111 111),(R (R Z2343 u101 101) u111 111)⟩,Z3505⟩,⟨⟨Z557,Z4630,Z557,Z557⟩,⟨(R u32 Z1639 32),(R (R (R Z7012 u37 37) u55 55) u101 101),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R Z7839 u55 55) u61 61),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3733⟩,⟨⟨Z895,Z5192,Z895,Z895⟩,⟨Z1866,(R (R Z7316 u55 55) u82 82),Z1866,Z1866⟩,(R (R Z3021 u51 51) u57 57),Z4010⟩,⟨⟨(R u32 Z1218 32),(R Z6307 u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2159 u10 10),(R Z7487 u61 61),(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R Z3262 u111 111),Z4242⟩⟩,⟨⟨⟨(R Z321 u3 3),Z4494,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u32 Z1521 32),(R Z6837 u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2377 112),(R Z7716 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3561⟩,⟨⟨Z633,Z4678,Z633,Z633⟩,⟨Z1723,(R (R Z7074 u37 37) u101 101),Z1723,Z1723⟩,(R (R Z2836 u115 115) u117 117),Z3826⟩,⟨⟨Z993,Z5256,Z993,Z993⟩,⟨Z1977,(R Z7351 u89 89),Z1977,Z1977⟩,Z3077,Z4126⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z6417 u37 37) u83 83) u101 101),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2203,(R Z7533 u82 82),Z2203,Z2203⟩,Z3326,Z4288⟩⟩⟩,⟨⟨⟨⟨(R u76 Z184 76),Z4348,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1376,(R (R Z6620 u37 37) u101 101),Z1376,Z1376⟩,⟨(R Z2240 u111 111),(R (R Z7581 u83 83) u89 89),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3424⟩,⟨⟨Z382,Z4558,Z382,Z382⟩,⟨(R u32 Z1573 32),(R (R Z6893 u37 37) u101 101),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2458 48),(R (R Z7770 u37 37) u101 101),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3641⟩,⟨⟨Z695,Z4768,Z695,Z695⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z7129 u37 37) u101 101),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R u113 Z2924 113),Z3863⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),(R Z5973 u82 82),(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R u48 Z2045 48),(R (R Z7394 u55 55) u61 61),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R Z3153 u117 117),Z4174⟩⟩,⟨⟨⟨Z257,Z4398,Z257,Z257⟩,⟨(R u32 Z1424 32),Z6745,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2285 112),(R (R (R Z7609 u37 37) u83 83) u101 101),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3463⟩,⟨⟨(R u74 Z504 74),Z4598,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1605 96),(R Z6965 u83 83),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2645,(R (R Z7805 u37 37) u101 101),Z2645,Z2645⟩,Z3684⟩,⟨⟨Z761,Z5063,Z761,Z761⟩,⟨Z1850,(R Z7168 u55 55),Z1850,Z1850⟩,Z2988,Z3885⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R (R Z6137 u37 37) u101 101),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2084,(R Z7442 u89 89),Z2084,Z2084⟩,Z3207,Z4212⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4458,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u21 Z1477 21),(R (R Z6805 u61 61) u82 82),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2349 48),(R Z7695 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3510⟩,⟨⟨(R u76 (R u74 Z595 74) 76),Z4642,(R u76 (R u74 Z595 74) 76),(R u76 (R u74 Z595 74) 76)⟩,⟨(R u96 Z1645 96),Z7053,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u118 Z2775 118),Z3758⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5209,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1870,(R (R (R Z7324 u37 37) u83 83) u101 101),Z1870,Z1870⟩,Z3031,Z4020⟩,⟨⟨(R u96 Z1232 96),(R Z6347 u61 61),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u74 Z2169 74),(R (R Z7495 u82 82) u83 83),(R u74 Z2169 74),(R u74 Z2169 74)⟩,(R u48 (R u32 Z3284 32) 48),Z4254⟩⟩,⟨⟨⟨Z334,Z4506,Z334,Z334⟩,⟨(R u32 Z1531 32),Z6850,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2387 112),(R Z7730 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3572⟩,⟨⟨(R Z643 u9 9),Z4690,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z7081 u61 61),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,(R (R Z2862 u54 54) u55 55),Z3830⟩,⟨⟨Z1014,Z5265,Z1014,Z1014⟩,⟨(R Z2002 u55 55),Z7360,(R Z2002 u55 55),(R Z2002 u55 55)⟩,Z3086,Z4136⟩,⟨⟨Z1312,(R (R (R Z6501 u37 37) u89 89) u101 101),Z1312,Z1312⟩,⟨Z2208,(R (R (R Z7539 u37 37) u82 82) u101 101),Z2208,Z2208⟩,Z3335,Z4296⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28525 ok28525)
