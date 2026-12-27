import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s39636 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424565) (lf 1071934784022134798) (lf 90117)) (node (lf 15637881001) (lf 6715371531134182948888) (lf 15637881001) (lf 15637881001)) (node (lf 6241755205) (lf 8043699245025388494892) (lf 6241755205) (lf 6241755205)) (node (lf 62129722466349) (lf 1157554856136638478) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112711552868493) (lf 3178857) (lf 15570108454) (lf 112711552868493)) (node (lf 30239992635415) (lf 8043744270026546003992) (lf 30239992635415) (lf 30239992635415)) (node (lf 185823505580115) (lf 7527172400960118521908) (lf 185823505580115) (lf 185823505580115)) (node (lf 66528305913909) (lf 14093533217) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 47832447049751) (lf 963877532842246168) (lf 137454523727976) (lf 47832447049751)) (node (lf 12685107381) (lf 8043708243428550230044) (lf 12685107381) (lf 12685107381)) (node (lf 5973401625) (lf 9298077857433082495048) (lf 5973401625) (lf 5973401625)) (node (lf 138005018534075) (lf 1157562558757945448) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 10478164998020239958028) (lf 8043483056850111528976) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 117111747322053) (lf 9298077834343338311710) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523604047) (lf 1135043453995942008) (lf 8523604047) (lf 8523604047)) (node (lf 3293449) (lf 7231799293808627335180) (lf 3293449) (lf 3293449)))) (node (node (node (lf 40133852274697) (lf 3293509) (lf 945838390623125526) (lf 40133852274697)) (node (lf 61026184060967) (lf 6862972505321892069400) (lf 61026184060967) (lf 61026184060967)) (node (lf 1062963875027648652) (lf 7600869301964008489006) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1135039063399415980) (lf 1157554856673509398) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 9961593105864873598986) (lf 3539313) (lf 1062958370958917670) (lf 9961593105864873598986)) (node (lf 3825655861) (lf 7379409283991684235292) (lf 3825655861) (lf 3825655861)) (node (lf 12544200349672429731908) (lf 7822320307239519846454) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1135043461982617780) (lf 16509747233) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 48929945346057) (lf 963877534855512118) (lf 1071965570347876402) (lf 48929945346057)) (node (lf 4228243487) (lf 7379454321087469649950) (lf 4228243487) (lf 4228243487)) (node (lf 16711884953) (lf 1135017065716875336) (lf 16711884953) (lf 16711884953)) (node (lf 114852675792889672658288700) (lf 76974940848136) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 52228882882575) (lf 7600842263873569800208) (lf 52228882882575) (lf 52228882882575)) (node (lf 117661167575234) (lf 9298275992726942973982) (lf 117661167575234) (lf 117661167575234)) (node (lf 1810641) (lf 88519813251080) (lf 1810641) (lf 1810641)) (node (lf 3227927) (lf 108861046964236) (lf 3227927) (lf 3227927)))) (node (node (node (lf 900812294652559497) (lf 3293515) (lf 8707754997987748134934) (lf 900812294652559497)) (node (lf 7583703085) (lf 7527091320773662916632) (lf 7583703085) (lf 7583703085)) (node (lf 114912858267791) (lf 7896107279136445759534) (lf 114912858267791) (lf 114912858267791)) (node (lf 131407411798191) (lf 1157560354500165658) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 44531361898509) (lf 3539321) (lf 14093533234) (lf 44531361898509)) (node (lf 12416524441) (lf 7527046286976412385308) (lf 12416524441) (lf 12416524441)) (node (lf 9003002018649834406084) (lf 981884782781349942) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136356019486902) (lf 1157533969039278148) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 50029725442059) (lf 1117005970372755534) (lf 9224444009022999085138) (lf 50029725442059)) (node (lf 1056829) (lf 8043564129339985739806) (lf 1056829) (lf 1056829)) (node (lf 137453719216338) (lf 1135019264740130892) (lf 137453719216338) (lf 137453719216338)) (node (lf 115457138711704186097745982) (lf 9224065665972369047560) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 270367) (lf 6198808653873847435288) (lf 270367) (lf 270367)) (node (lf 128107132035271) (lf 8043618178033072422952) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642313) (lf 1157507577001721868) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440925) (lf 8707809035685718540300) (lf 3440925) (lf 3440925)))) (node (node (node (lf 42333143965709) (lf 3359063) (lf 127553684439066) (lf 42333143965709)) (node (lf 1378131176279400482) (lf 8043681219631762702360) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 5436416017) (lf 954858786970566702) (lf 5436416017) (lf 5436416017)) (node (lf 132507192074449) (lf 141303619682342) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7674638256168252850312) (lf 3408255) (lf 127556637229126) (lf 7674638256168252850312)) (node (lf 137451705696443) (lf 7527109337371195686940) (lf 137451705696443) (lf 137451705696443)) (node (lf 135804250415303) (lf 927843786276061242) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302812229816) (lf 1044950573076250706) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 102815008776331) (lf 136352529105016) (lf 102815008776331) (lf 102815008776331)) (node (lf 1450145) (lf 8043618172535514284062) (lf 1450145) (lf 1450145)) (node (lf 14832853197) (lf 981902374967394390) (lf 14832853197) (lf 14832853197)) (node (lf 3260675) (lf 137448081276936) (lf 3260675) (lf 3260675))) (node (node (lf 10846928735012546469922) (lf 6641539518842936737816) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 7181295693) (lf 1134999473530830888) (lf 7181295693) (lf 7181295693)) (node (lf 1117024664621220008) (lf 1157554856002420748) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3457321) (lf 1125977980355788814) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1597579) (lf 3350935) (lf 8707745986390446866446) (lf 1597579)) (node (lf 1417261) (lf 7600815246673852039192) (lf 1417261) (lf 1417261)) (node (lf 7315496973) (lf 927836089694666796) (lf 7315496973) (lf 7315496973)) (node (lf 13429734148749316948012) (lf 1157562552718147598) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 918828891648401546) (lf 3178861) (lf 16509747238) (lf 918828891648401546)) (node (lf 65425170161687) (lf 981868290106933272) (lf 65425170161687) (lf 65425170161687)) (node (lf 133605361361107) (lf 918833288486420532) (lf 133605361361107) (lf 133605361361107)) (node (lf 1675405039931916340) (lf 15570575464) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 10256777044239291973655) (lf 85770362970140) (lf 137454792163436) (lf 10256777044239291973655)) (node (lf 12685058205) (lf 9150566931048665137180) (lf 12685058205) (lf 12685058205)) (node (lf 8120901705) (lf 927851482857455688) (lf 8120901705) (lf 8120901705)) (node (lf 1135045111048782010) (lf 1157562559026380908) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 103914386186381) (lf 6862900443329807499280) (lf 103914386186381) (lf 103914386186381)) (node (lf 116561924366530) (lf 9298086841542593069086) (lf 116561924366530) (lf 116561924366530)) (node (lf 778329) (lf 141303082745889) (lf 778329) (lf 778329)) (node (lf 3211535) (lf 7231817308207136849932) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9740205152083120300036) (lf 3227975) (lf 108861718052886) (lf 9740205152083120300036)) (node (lf 91277957943850287122137102) (lf 7822203197156533583896) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1695823) (lf 7896026214343152943150) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 1157562553255018518) (lf 1957999) (lf 1957999))) (node (node (lf 113811198713999) (lf 3342709) (lf 1126008766681628710) (lf 113811198713999)) (node (lf 3825639449) (lf 7895918118056491204636) (lf 3825639449) (lf 3825639449)) (node (lf 119311307530437) (lf 900819989488533558) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528440148023) (lf 17249026170) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10330573028833030774792) (lf 981891933633462330) (lf 1108015258624950322) (lf 10330573028833030774792)) (node (lf 12819325103) (lf 7895963155152276619294) (lf 12819325103) (lf 12819325103)) (node (lf 8255152219) (lf 8043735291414593568844) (lf 8255152219) (lf 8255152219)) (node (lf 139105067245757) (lf 9076428662987640897544) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 86441664369572614550798350) (lf 8043681215233716191248) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 57729259987013) (lf 6715398561528040243240) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105561) (lf 1157540562082611208) (lf 2105561) (lf 2105561)) (node (lf 3408153) (lf 130851279847436) (lf 3408153) (lf 3408153)))) (node (node (node (lf 106507) (lf 3457357) (lf 882790193923670042) (lf 106507)) (node (lf 11879702701) (lf 8043600154838469885976) (lf 11879702701) (lf 11879702701)) (node (lf 114363102445710) (lf 9298059828740921819182) (lf 114363102445710) (lf 114363102445710)) (node (lf 131957436039342) (lf 2105382) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 82208726765350394861289480) (lf 3277179) (lf 16375513138) (lf 82208726765350394861289480)) (node (lf 33539064487963) (lf 774704906270769180) (lf 33539064487963) (lf 33539064487963)) (node (lf 52232641470535) (lf 7822320309438543102010) (lf 52232641470535) (lf 52232641470535)) (node (lf 66528306077785) (lf 1157554859760517188) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 50031738740763) (lf 963886881576763476) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564861) (lf 6863008537417445982238) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 8855419053356566134862) (lf 1810525) (lf 1810525)) (node (lf 1056893) (lf 891787497707978760) (lf 1056893) (lf 1056893))) (node (node (lf 1319071) (lf 6862891440528599253016) (lf 1319071) (lf 1319071)) (node (lf 128106595147913) (lf 7600959370658021179432) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621361844068098120) (lf 141296639721484) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3359007) (lf 8559964868217642598414) (lf 3359007) (lf 3359007)))) (node (node (node (lf 81000833945388945089052676) (lf 3408225) (lf 135250265948186) (lf 81000833945388945089052676)) (node (lf 64325255864371) (lf 900803496814116888) (lf 64325255864371) (lf 64325255864371)) (node (lf 16174948559) (lf 9150566940944269787182) (lf 16174948559) (lf 16174948559)) (node (lf 9445818464106941382832) (lf 409633) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14295670937) (lf 3539327) (lf 135253218738246) (lf 14295670937)) (node (lf 137451705688218) (lf 8855274910680699322396) (lf 137451705688218) (lf 137451705688218)) (node (lf 118211661586583) (lf 963872583295090746) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827377979499) (lf 1098993768604794962) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 837756402579759242) (lf 6346364587667236257808) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1614019) (lf 837756400565698590) (lf 1614019) (lf 1614019)) (node (lf 16980353237) (lf 9298276023513268551766) (lf 16980353237) (lf 16980353237)) (node (lf 3326211) (lf 9224254817156718952456) (lf 3326211) (lf 3326211))) (node (node (lf 1324087980348203042) (lf 7526983234382605828120) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 7181393999) (lf 783720901618548780) (lf 7181393999) (lf 7181393999)) (node (lf 8255283307) (lf 1125988426924900364) (lf 8255283307) (lf 8255283307)) (node (lf 3440941) (lf 115458251046926) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 4630618117) (lf 3473729) (lf 9224317870850037137422) (lf 4630618117)) (node (lf 11879686285) (lf 9150341748868272947224) (lf 11879686285) (lf 11879686285)) (node (lf 114912724033677) (lf 9298140892434703007788) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639757) (lf 10805755926) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 25840603766799) (lf 3285391) (lf 129749620244518) (lf 25840603766799)) (node (lf 135802505322647) (lf 1116976278928293912) (lf 135802505322647) (lf 135802505322647)) (node (lf 1089990970819895490) (lf 981883683269722164) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 139104933028053) (lf 17248911468) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 118209782161559) (lf 927848736225869854) (lf 135256305746036) (lf 118209782161559)) (node (lf 16980091037) (lf 1080949680932519964) (lf 16980091037) (lf 16980091037)) (node (lf 14564384969) (lf 9298122893429356281928) (lf 14564384969) (lf 14564384969)) (node (lf 2072701) (lf 1157560360539963508) (lf 2072701) (lf 2072701))) (node (node (lf 1302559) (lf 7895918111459421437968) (lf 1302559) (lf 1302559)) (node (lf 1468220762757857351) (lf 8043744273325080887326) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1056861) (lf 141304022384673) (lf 1056861) (lf 1056861)) (node (lf 3375377) (lf 882782497342275596) (lf 3375377) (lf 3375377)))) (node (node (node (lf 110511187435657) (lf 3408201) (lf 130851950936086) (lf 110511187435657)) (node (lf 130854635831471) (lf 9297942723055982067736) (lf 130854635831471) (lf 130854635831471)) (node (lf 5302181903) (lf 7600896323561772761134) (lf 5302181903) (lf 5302181903)) (node (lf 62129856700463) (lf 882794047985975322) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 783713206245908618) (lf 3277175) (lf 1099005860212703270) (lf 783713206245908618)) (node (lf 8120639513) (lf 9297870667660967264284) (lf 8120639513) (lf 8120639513)) (node (lf 134704470319301) (lf 9150512902146787754038) (lf 134704470319301) (lf 134704470319301)) (node (lf 1684415537855774774) (lf 141301337702450) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 101715094462601) (lf 963882483530252364) (lf 1126034055449444402) (lf 101715094462601)) (node (lf 12819226783) (lf 7379472335485979164702) (lf 12819226783) (lf 12819226783)) (node (lf 8255135827) (lf 8855419052257054507084) (lf 8255135827) (lf 8255135827)) (node (lf 9445872510601273245884) (lf 78074452492296) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 105014032031887) (lf 8855364976076177129488) (lf 105014032031887) (lf 105014032031887)) (node (lf 57729259970569) (lf 8043564134837543878696) (lf 57729259970569) (lf 57729259970569)) (node (lf 1153042465383121056) (lf 1071945231127920648) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3522841) (lf 882782497342373900) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9597722763) (lf 3195219) (lf 1062934181702844442) (lf 9597722763)) (node (lf 11879686313) (lf 7379535382582227583000) (lf 11879686313) (lf 11879686313)) (node (lf 1712209) (lf 8855355985369596788782) (lf 1712209) (lf 1712209)) (node (lf 62129856946257) (lf 108862456250406) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 79724190736521) (lf 3391869) (lf 115461874925636) (lf 79724190736521)) (node (lf 67624193450035) (lf 6862999529118679597084) (lf 67624193450035) (lf 67624193450035)) (node (lf 47834326425623) (lf 9298059835337991585850) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445145505848) (lf 1126007669787672644) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10404369013426501156891) (lf 1080983764853276707) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 2105535) (lf 8043600158137004769310) (lf 2105535) (lf 2105535)) (node (lf 6241869853) (lf 1135020364251758670) (lf 6241869853) (lf 6241869853)) (node (lf 2105593) (lf 107761266884616) (lf 2105593) (lf 2105593))) (node (node (lf 319523) (lf 7895909108658213191704) (lf 319523) (lf 319523)) (node (lf 119310502109321) (lf 9298059825442386935848) (lf 119310502109321) (lf 119310502109321)) (node (lf 136905372803273) (lf 88520081686540) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162407) (lf 84671925010446) (lf 3162407) (lf 3162407)))) (node (node (node (lf 86321394720907) (lf 3514795) (lf 7305793443383040573466) (lf 86321394720907)) (node (lf 1387172460931514421) (lf 7896134288639582126104) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 14027432081) (lf 9298239972726016966702) (lf 14027432081) (lf 14027432081)) (node (lf 16443662547) (lf 13153894433) (lf 16443662547) (lf 16443662547))) (node (node (lf 116560313417880) (lf 878287699444989976) (lf 130855977467986) (lf 116560313417880)) (node (lf 4094124061) (lf 8043681221830785957916) (lf 4094124061) (lf 4094124061)) (node (lf 972895731106496662) (lf 981886981804605498) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 69827243630651) (lf 1126015366369067090) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 981886983952621706) (lf 7895891089861657165840) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 46734412161093) (lf 7896107270340352737310) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980353181) (lf 9298239996915272777818) (lf 16980353181) (lf 16980353181)) (node (lf 3482023) (lf 639588115450806284) (lf 3482023) (lf 3482023))) (node (node (lf 31338833174537) (lf 8043492068447412797464) (lf 31338833174537) (lf 31338833174537)) (node (lf 1486246157188972620) (lf 7527109346167288709164) (lf 1486246157188972620) (lf 1486246157188972620)) (node (lf 1007723) (lf 10805690382) (lf 1007723) (lf 1007723)) (node (lf 3457327) (lf 134149948997646) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 40133315338245) (lf 3178821) (lf 84672461881366) (lf 40133315338245)) (node (lf 15906218125) (lf 7527046284777389129752) (lf 15906218125) (lf 15906218125)) (node (lf 130305886822541) (lf 9298276000423524368428) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091565) (lf 945844442500841494) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 43433863667727) (lf 3441009) (lf 945863679390810150) (lf 43433863667727)) (node (lf 135252279746710) (lf 6420178592157042720796) (lf 135252279746710) (lf 135252279746710)) (node (lf 64327403610195) (lf 7379535399074901999670) (lf 64327403610195) (lf 64327403610195)) (node (lf 1135043461982863572) (lf 16375513121) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 117659959230615) (lf 900827139535339566) (lf 1071964470836232242) (lf 117659959230615)) (node (lf 8523341883) (lf 6420223629252828135454) (lf 8523341883) (lf 8523341883)) (node (lf 16711885013) (lf 981894678385999944) (lf 16711885013) (lf 16711885013)) (node (lf 68727329366109) (lf 5239505895649074839560) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 34636696870927) (lf 7600833256674315042832) (lf 34636696870927) (lf 34636696870927)) (node (lf 118211393167559) (lf 981871588641816606) (lf 118211393167559) (lf 118211393167559)) (node (lf 1056849) (lf 725162012505718792) (lf 1056849) (lf 1056849)) (node (lf 3490065) (lf 1098955282677284876) (lf 3490065) (lf 3490065)))) (node (node (node (lf 109961364504713) (lf 3162443) (lf 882787994900512790) (lf 109961364504713)) (node (lf 130854635823246) (lf 7600869289869380583448) (lf 130854635823246) (lf 130854635823246)) (node (lf 61028197523471) (lf 837765196658720814) (lf 61028197523471) (lf 61028197523471)) (node (lf 13503521126143666798638) (lf 1157552657918656538) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 927837191354310794) (lf 3424633) (lf 1099009158747635750) (lf 927837191354310794)) (node (lf 16711622839) (lf 7379454319987958022172) (lf 16711622839) (lf 16711622839)) (node (lf 16443449557) (lf 9150548930943806783542) (lf 16443449557) (lf 16443449557)) (node (lf 135805995245751) (lf 141303619682354) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1269787) (lf 1117004865827602467) (lf 9224480030123436720196) (lf 1269787)) (node (lf 516145) (lf 6715398556030482104350) (lf 516145) (lf 516145)) (node (lf 138003542139091) (lf 9298239989218691383372) (lf 138003542139091) (lf 138003542139091)) (node (lf 69826975227999) (lf 82472499068936) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 855771900802187414) (lf 9298275985030361579536) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 114912455614661) (lf 783718702595293224) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925315) (lf 1107974028146950152) (lf 1925315) (lf 1925315)) (node (lf 3293467) (lf 7305793435686459179020) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1155085) (lf 3342675) (lf 10335174682) (lf 1155085)) (node (lf 16174686377) (lf 7527172385566955733016) (lf 16174686377) (lf 16174686377)) (node (lf 5436448841) (lf 8855364992568851546158) (lf 5436448841) (lf 5436448841)) (node (lf 111225898279995991730552880) (lf 141302814277670) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 114908697059465) (lf 3506557) (lf 134153572876356) (lf 114908697059465)) (node (lf 11585104751533025091610) (lf 7896026204447548293148) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 103367511432038939215151174) (lf 9150503897146556252218) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775554745) (lf 1062958374515998790) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 120407194837147) (lf 1135039060579942512) (lf 120407194837147) (lf 120407194837147)) (node (lf 2105533) (lf 7527109338470707314718) (lf 2105533) (lf 2105533)) (node (lf 8389369933) (lf 1080980467258097748) (lf 8389369933) (lf 8389369933)) (node (lf 3195139) (lf 129751499767816) (lf 3195139) (lf 3195139))) (node (node (lf 1409192) (lf 702645113209454616) (lf 1409192) (lf 1409192)) (node (lf 7969930299079227113608) (lf 9150512894450206359592) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136355549880520) (lf 1157533965281181708) (lf 136355549880520) (lf 136355549880520)) (node (lf 3309863) (lf 882783596853903374) (lf 3309863) (lf 3309863)))) (node (node (node (lf 112710479093899) (lf 3228003) (lf 409638) (lf 112710479093899)) (node (lf 2007221) (lf 9298086838244058185752) (lf 2007221) (lf 2007221)) (node (lf 1728595) (lf 1135002772065714222) (lf 1728595) (lf 1728595)) (node (lf 1126035163149394130) (lf 13288128545) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 1237015) (lf 878300893584719896) (lf 129757942218856) (lf 1237015)) (node (lf 8389107765) (lf 8043699236229295472668) (lf 8389107765) (lf 8389107765)) (node (lf 1777753) (lf 1116994970625966138) (lf 1777753) (lf 1777753)) (node (lf 13946306040904549089338) (lf 1157559260223012968) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 10478020867438799962124) (lf 6862891436130552741904) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1459212463857270853) (lf 900806795349000222) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376087583) (lf 1135026961321525338) (lf 6376087583) (lf 6376087583)) (node (lf 3178761) (lf 8781289767206029213708) (lf 3178761) (lf 3178761))) (node (node (lf 10920940896786848227336) (lf 711652312464211992) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 1486246157188972554) (lf 7896107278036934131756) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 137454927315179) (lf 891801246435426318) (lf 137454927315179) (lf 137454927315179)) (node (lf 3277107) (lf 891790796242960398) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 286725) (lf 3359031) (lf 1107963581577969678) (lf 286725)) (node (lf 15637749897) (lf 6862945483724127797272) (lf 15637749897) (lf 15637749897)) (node (lf 7315497029) (lf 9150503889449974857772) (lf 7315497029) (lf 7315497029)) (node (lf 68726792233005) (lf 1157555955648282638) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112711552966797) (lf 3211625) (lf 15838576678) (lf 112711552966797)) (node (lf 65424633258023) (lf 9150548914451132366872) (lf 65424633258023) (lf 65424633258023)) (node (lf 185823505596499) (lf 7822320306140008218676) (lf 185823505596499) (lf 185823505596499)) (node (lf 68727329169461) (lf 14094180434) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1252030385236410391) (lf 878288799225069596) (lf 130857722298476) (lf 1252030385236410391)) (node (lf 12685107373) (lf 8043735265026314502172) (lf 12685107373) (lf 12685107373)) (node (lf 5973385289) (lf 918844283602698312) (lf 5973385289) (lf 5973385289)) (node (lf 138004481663163) (lf 1157559260491448428) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 10537361549) (lf 702640715162943504) (lf 10537361549) (lf 10537361549)) (node (lf 954875284611965122) (lf 918821193858514974) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 6375989279) (lf 88520082333708) (lf 6375989279) (lf 6375989279)) (node (lf 3326217) (lf 693631310979350540) (lf 3326217) (lf 3326217)))) (node (node (node (lf 40134926082057) (lf 3342661) (lf 1107967979624382486) (lf 40134926082057)) (node (lf 34637770711055) (lf 7379481339386699038744) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062970472298815628) (lf 7379517380278345973806) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1080994218401956012) (lf 1157559254720086038) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 87420906365067) (lf 3178869) (lf 1071965570347876390) (lf 87420906365067)) (node (lf 3825655833) (lf 7526983236581629083676) (lf 3825655833) (lf 3825655833)) (node (lf 12544308438262711230546) (lf 7896107283534492270646) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2023543) (lf 16510099574) (lf 2023543) (lf 2023543))) (node (node (lf 10330428900450345598984) (lf 100064014286883) (lf 1062964968028782642) (lf 10330428900450345598984)) (node (lf 8523341871) (lf 7527028273677414498334) (lf 8523341871) (lf 8523341871)) (node (lf 1794139) (lf 8855365009061525962828) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672121417788) (lf 630578717978099720) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 52231030431767) (lf 7896026197850478526480) (lf 52231030431767) (lf 52231030431767)) (node (lf 117661570228418) (lf 1116979577463177246) (lf 117661570228418) (lf 117661570228418)) (node (lf 2105565) (lf 1157532865501102088) (lf 2105565) (lf 2105565)) (node (lf 3277079) (lf 115458116829196) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1138699) (lf 3342667) (lf 9224434968838395494422) (lf 1138699)) (node (lf 3288670225) (lf 7600878297068635340824) (lf 3288670225) (lf 3288670225)) (node (lf 131405666967695) (lf 8043681231726390607918) (lf 131405666967695) (lf 131405666967695)) (node (lf 131957436268750) (lf 1157562553523453978) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 26939175854089) (lf 3187075) (lf 15570108466) (lf 26939175854089)) (node (lf 16711622825) (lf 7600833263271384809500) (lf 16711622825) (lf 16711622825)) (node (lf 1761367) (lf 1080963974583681078) (lf 1761367) (lf 1761367)) (node (lf 135805928128694) (lf 945863684692525124) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 50031738724379) (lf 1135020364117164067) (lf 9224480053213180903534) (lf 50031738724379)) (node (lf 466993) (lf 6862999530218191224862) (lf 466993) (lf 466993)) (node (lf 120960977617050) (lf 8855392031758801862734) (lf 120960977617050) (lf 120960977617050)) (node (lf 115457138711701987074490430) (lf 9127116808) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 270365) (lf 6346382606463792283672) (lf 270365) (lf 270365)) (node (lf 114912455614601) (lf 9297996775047603634216) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642281) (lf 725164211797442572) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473693) (lf 82472901722126) (lf 3473693) (lf 3473693)))) (node (node (node (lf 42334217707533) (lf 3473751) (lf 129752707727386) (lf 42334217707533)) (node (lf 1378133375302656034) (lf 8855337958876459368472) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 7583965201) (lf 9150548926545760272430) (lf 7583965201) (lf 7583965201)) (node (lf 132507192074417) (lf 135250735710246) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7674638256168252833928) (lf 3441023) (lf 129755660517446) (lf 7674638256168252833928)) (node (lf 1126004373065261210) (lf 7600896313666168111132) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 119311441649815) (lf 8043735281518988918842) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445854497302006923448) (lf 1157552661676752978) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 120407194820747) (lf 138551552360572) (lf 120407194820747) (lf 120407194820747)) (node (lf 2105521) (lf 8855274911780210950174) (lf 2105521) (lf 2105521)) (node (lf 16980353243) (lf 9150666042126304673878) (lf 16980353243) (lf 16980353243)) (node (lf 3285391) (lf 882780298319118344) (lf 3285391) (lf 3285391))) (node (node (lf 10846928735012546469922) (lf 6715326495137909162008) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 7181393997) (lf 7600842279266732589100) (lf 7181393997) (lf 7181393997)) (node (lf 1117024664621220008) (lf 1098966829160628236) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3506473) (lf 9529868302) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 1589386) (lf 3375425) (lf 8781532962685419290638) (lf 1589386)) (node (lf 1351112876781576204) (lf 7822176175558769311768) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 59928551661581) (lf 954857687458938924) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788191944845393964) (lf 88520752676886) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 918828892453707914) (lf 3244397) (lf 16778215462) (lf 918828892453707914)) (node (lf 65424633159703) (lf 9150666008041444212760) (lf 65424633159703) (lf 65424633159703)) (node (lf 133605361377491) (lf 8855364995867386429492) (lf 133605361377491) (lf 133605361377491)) (node (lf 1675407238955171892) (lf 17248878696) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1252047979033116695) (lf 878294296917508126) (lf 134156391448686) (lf 1252047979033116695)) (node (lf 16980091061) (lf 9298140883638609985564) (lf 16980091061) (lf 16980091061)) (node (lf 5973286937) (lf 9150539933640156676168) (lf 5973286937) (lf 5973286937)) (node (lf 1135045110511911098) (lf 1157559260625666158) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 121506572230797) (lf 7379409277394614468624) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630279) (lf 927828393113272350) (lf 1630279) (lf 1630279)) (node (lf 778321) (lf 141303619682337) (lf 778321) (lf 778321)) (node (lf 3244303) (lf 9224065668171392303116) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9740205152083657170948) (lf 3260743) (lf 115458787917846) (lf 9740205152083657170948)) (node (lf 131403519221903) (lf 7895990173451506008088) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436465223) (lf 8855256906177794457646) (lf 5436465223) (lf 5436465223)) (node (lf 69826572574827) (lf 10335035418) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 113810124955787) (lf 3162487) (lf 1071972167417741350) (lf 113810124955787)) (node (lf 8120639541) (lf 8043492070646436053020) (lf 8120639541) (lf 8120639541)) (node (lf 14564368595) (lf 9298077847537477845046) (lf 14564368595) (lf 14564368595)) (node (lf 69826975031351) (lf 141300398063666) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10268893321) (lf 963880284506996808) (lf 1126029657402867762) (lf 10268893321)) (node (lf 12819325087) (lf 8043537107742221467678) (lf 12819325087) (lf 12819325087)) (node (lf 67626206978075) (lf 954875279644983372) (lf 67626206978075) (lf 67626206978075)) (node (lf 9445872513900345131228) (lf 9224002615577585745928) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 86441664369572614550765582) (lf 7600977371862391160848) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 40136939708425) (lf 7379481348182792060968) (lf 40136939708425) (lf 40136939708425)) (node (lf 1777825) (lf 1044923633363648520) (lf 1777825) (lf 1777825)) (node (lf 3424537) (lf 134149814779916) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1812062219) (lf 3490125) (lf 891797393312628762) (lf 1812062219)) (node (lf 11879702697) (lf 9150404799263056248856) (lf 11879702697) (lf 11879702697)) (node (lf 130855844044942) (lf 900815591442022446) (lf 130855844044942) (lf 130855844044942)) (node (lf 131407344681134) (lf 10804936742) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 82209907429036952849072140) (lf 3309947) (lf 16509747250) (lf 82209907429036952849072140)) (node (lf 67624059232307) (lf 6862972507520915324956) (lf 67624059232307) (lf 67624059232307)) (node (lf 65427317907539) (lf 7896107285733515526202) (lf 65427317907539) (lf 65427317907539)) (node (lf 66528306077753) (lf 1157555959272161348) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 50031738707979) (lf 981901280086278228) (lf 50031738707979) (lf 50031738707979)) (node (lf 1564857) (lf 7379517371482252951582) (lf 1564857) (lf 1564857)) (node (lf 6241869909) (lf 9150666037728258162766) (lf 6241869909) (lf 6241869909)) (node (lf 1056889) (lf 1098953083654029320) (lf 1056889) (lf 1056889))) (node (node (lf 1319069) (lf 7379400274593406222360) (lf 1319069) (lf 1319069)) (node (lf 128107132035269) (lf 7822320299542938452008) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621361844068098088) (lf 9395511308) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3408159) (lf 8707538820807587446798) (lf 3408159) (lf 3408159)))) (node (node (node (lf 81000834017446539126980612) (lf 3440993) (lf 137449289236506) (lf 81000834017446539126980612)) (node (lf 64325524299827) (lf 7600977376260437671960) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027448465) (lf 9298140893534214635566) (lf 14027448465) (lf 14027448465)) (node (lf 9445818463007429755056) (lf 1318962) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14295670941) (lf 878287698908119056) (lf 137452242026566) (lf 14295670941)) (node (lf 1548349) (lf 9150422815860589019164) (lf 1548349) (lf 1548349)) (node (lf 135804116164759) (lf 8855419042361449857082) (lf 135804116164759) (lf 135804116164759)) (node (lf 69827377979483) (lf 1157559258746617938) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 981871590655615114) (lf 6715299469142098378768) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1630403) (lf 7527172388865490616350) (lf 1630403) (lf 1630403)) (node (lf 14832803997) (lf 1117010363788755030) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 8707754990291166740488) (lf 3350935) (lf 3350935))) (node (node (lf 1384489) (lf 7600770210677578252312) (lf 1384489) (lf 1384489)) (node (lf 6107553803) (lf 810742499382820908) (lf 6107553803) (lf 6107553803)) (node (lf 893035) (lf 1157562552583929868) (lf 893035) (lf 893035)) (node (lf 3457325) (lf 127552879132686) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1122313) (lf 3506497) (lf 8781713106670514438158) (lf 1122313)) (node (lf 15906250925) (lf 9297915701458217795608) (lf 15906250925) (lf 15906250925)) (node (lf 130306155323533) (lf 981879285223211052) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639725) (lf 17248206870) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 43432789811215) (lf 3309935) (lf 134148203626534) (lf 43432789811215)) (node (lf 104465954168982) (lf 1134990677437808664) (lf 104465954168982) (lf 104465954168982)) (node (lf 1089990970954113218) (lf 1080962875072053300) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104933028021) (lf 15972810785) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 118209782210711) (lf 963877533244899358) (lf 137455329034356) (lf 118209782210711)) (node (lf 1564735) (lf 1116978477951549468) (lf 1564735) (lf 1564735)) (node (lf 16711885015) (lf 963880279876485192) (lf 16711885015) (lf 16711885015)) (node (lf 68727732084845) (lf 1157562559563251828) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 17044242358287) (lf 8043492064049366286352) (lf 17044242358287) (lf 17044242358287)) (node (lf 179225630408775) (lf 8855419026968287068190) (lf 179225630408775) (lf 179225630408775)) (node (lf 729169) (lf 137449759055994) (lf 729169) (lf 729169)) (node (lf 3408145) (lf 891789696731234316) (lf 3408145) (lf 3408145)))) (node (node (node (lf 110512261177481) (lf 3457353) (lf 134150485868566) (lf 110512261177481)) (node (lf 130853696299150) (lf 783709906502271000) (lf 130853696299150) (lf 130853696299150)) (node (lf 7449862223) (lf 8043618181331607306286) (lf 7449862223) (lf 7449862223)) (node (lf 69826438094895) (lf 1157532866709061658) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 927828394321764490) (lf 3309943) (lf 1099008059235991590) (lf 927828394321764490)) (node (lf 12416639157) (lf 711654511487467548) (lf 12416639157) (lf 12416639157)) (node (lf 14295916741) (lf 927841587252805686) (lf 14295916741) (lf 14295916741)) (node (lf 136905775538391) (lf 127554154201138) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 119307280507017) (lf 981896874993221667) (lf 1126035154961088562) (lf 119307280507017)) (node (lf 860289795624386718) (lf 7527046288075924013086) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6107586587) (lf 9150566957436944203852) (lf 6107586587) (lf 6107586587)) (node (lf 69827243729007) (lf 639585917232857096) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 105014031999119) (lf 9150666003643397701648) (lf 105014031999119) (lf 105014031999119)) (node (lf 99135754527527676485877828) (lf 8855220874082240544808) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 876579) (lf 1157555955245629448) (lf 876579) (lf 876579)) (node (lf 3195163) (lf 1071933684510507020) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10403029131) (lf 3227987) (lf 1098962979258679322) (lf 10403029131)) (node (lf 11879686289) (lf 7600896311467144855576) (lf 11879686289) (lf 11879686289)) (node (lf 5436465225) (lf 9298077843139431333934) (lf 5436465225) (lf 5436465225)) (node (lf 62129722499121) (lf 115459526115366) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 97316511015053) (lf 3416479) (lf 127556503011396) (lf 97316511015053)) (node (lf 67623924949019) (lf 8043591149838238384156) (lf 67623924949019) (lf 67623924949019)) (node (lf 65426781003799) (lf 900822188511789114) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955257345633878072) (lf 1157562556342026308) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10404369013426501148682) (lf 1135026961187029027) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1548473) (lf 9150404802561591132190) (lf 1548473) (lf 1548473)) (node (lf 6241820749) (lf 9298140914424935563348) (lf 6241820749) (lf 6241820749)) (node (lf 2105585) (lf 108860778528776) (lf 2105585) (lf 2105585))) (node (node (lf 417827) (lf 8043483061248158040088) (lf 417827) (lf 417827)) (node (lf 128106595131529) (lf 900812292907139112) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803241) (lf 882794047046451212) (lf 136905372803241) (lf 136905372803241)) (node (lf 3211559) (lf 693632411296284686) (lf 3211559) (lf 3211559)))) (node (node (node (lf 95117487743115) (lf 3539297) (lf 7748515301152875118618) (lf 95117487743115)) (node (lf 1515701) (lf 8043708241229526974488) (lf 1515701) (lf 1515701)) (node (lf 16174948553) (lf 1080959576537169966) (lf 16174948553) (lf 16174948553)) (node (lf 16846348531) (lf 13154656324) (lf 16846348531) (lf 16846348531))) (node (node (lf 14228553880) (lf 878288798956634136) (lf 134154512400466) (lf 14228553880)) (node (lf 8389107771) (lf 9150485866255372320796) (lf 8389107771) (lf 8389107771)) (node (lf 1108004270019068054) (lf 9298239979323086733370) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 69827243499579) (lf 1157562557281550418) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1286173) (lf 9150269686876188377104) (lf 1286173) (lf 1286173)) (node (lf 42336097181701) (lf 8043681222930297585694) (lf 42336097181701) (lf 42336097181701)) (node (lf 6376087639) (lf 1080983765792981082) (lf 6376087639) (lf 6376087639)) (node (lf 3514795) (lf 78074720927756) (lf 3514795) (lf 3514795))) (node (node (lf 57728185999399) (lf 8855148807692109463576) (lf 57728185999399) (lf 57728185999399)) (node (lf 1486237360290627594) (lf 8043618180232095678508) (lf 1486237360290627594) (lf 1486237360290627594)) (node (lf 16040960235) (lf 17248141326) (lf 16040960235) (lf 16040960235)) (node (lf 3162419) (lf 135249460641806) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 22541666164741) (lf 3195205) (lf 9076491721079005593622) (lf 22541666164741)) (node (lf 1062952877965025420) (lf 774702707247513624) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 130306960629901) (lf 1116987274044571692) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057627309) (lf 1157540563022135318) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9961448981879765196810) (lf 3457393) (lf 1107993268392067110) (lf 9961448981879765196810)) (node (lf 1107989974287310998) (lf 6641539521041959993372) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 51132995625029) (lf 8043618185729653817398) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135043461982863540) (lf 16375881844) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 963870386419859607) (lf 927848737299611694) (lf 1107993268392067122) (lf 963870386419859607)) (node (lf 4228309039) (lf 6641584558137745408030) (lf 4228309039) (lf 4228309039)) (node (lf 14564368537) (lf 1080973870188331080) (lf 14564368537) (lf 14564368537)) (node (lf 68727329366077) (lf 5534653800828964536328) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 52228882915343) (lf 7895981161854204739600) (lf 52228882915343) (lf 52228882915343)) (node (lf 963883583378350274) (lf 9150666011339979096094) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 663585) (lf 9127075848) (lf 663585) (lf 663585)) (node (lf 3522833) (lf 1125976880844161036) (lf 3522833) (lf 3522833)))) (node (node (node (lf 109962438246537) (lf 3195211) (lf 1062931982679687190) (lf 109962438246537)) (node (lf 3288719401) (lf 7896017195049270280216) (lf 3288719401) (lf 3288719401)) (node (lf 61029271330831) (lf 7527172397661583638574) (lf 61029271330831) (lf 61029271330831)) (node (lf 13503584176538449985582) (lf 1157554856941944858) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1187857) (lf 3449251) (lf 1108019656671526950) (lf 1187857)) (node (lf 12416622761) (lf 8043537106642709839900) (lf 12416622761) (lf 12416622761)) (node (lf 14832804037) (lf 963870384271835190) (lf 14832804037) (lf 14832804037)) (node (lf 136356019716310) (lf 135250735710258) (lf 136356019716310) (lf 136356019716310))) (node (node (lf 32437673631771) (lf 1135019264605519907) (lf 9224434995226674561094) (lf 32437673631771)) (node (lf 499769) (lf 6862972508620426952734) (lf 499769) (lf 499769)) (node (lf 121510733439131) (lf 1080976069211586636) (lf 121510733439131) (lf 121510733439131)) (node (lf 115457138711704186634747998) (lf 7231799291609604079624) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 855771900802187406) (lf 1116971880881782800) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 119310502125765) (lf 7379517376979811090472) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990851) (lf 1157560353292206088) (lf 1990851) (lf 1990851)) (node (lf 3326235) (lf 9076680866765797359628) (lf 3326235) (lf 3326235)))) (node (node (node (lf 15944059559941) (lf 3391829) (lf 107762474844186) (lf 15944059559941)) (node (lf 16174686353) (lf 7600959361861928157208) (lf 16174686353) (lf 16174686353)) (node (lf 7583965261) (lf 9150512897748741242926) (lf 7583965261) (lf 7583965261)) (node (lf 111225898279994892218925104) (lf 141303082745894) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 114908697043081) (lf 3539325) (lf 135253084520516) (lf 114908697043081)) (node (lf 138001394393243) (lf 8043600157037493141532) (lf 138001394393243) (lf 138001394393243)) (node (lf 103367511432038939215052822) (lf 9298077849736501100602) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905641238745) (lf 1157554859894734918) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 102814874558603) (lf 131954482593904) (lf 102814874558603) (lf 102814874558603)) (node (lf 1515697) (lf 7600896314765679738910) (lf 1515697) (lf 1515697)) (node (lf 6241755165) (lf 1135023662786642004) (lf 6241755165) (lf 6241755165)) (node (lf 3219847) (lf 130851011411976) (lf 3219847) (lf 3219847))) (node (node (lf 1474728) (lf 6198817661073102192664) (lf 1474728) (lf 1474728)) (node (lf 8560262142083443769480) (lf 9298140890235679752232) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136355549880488) (lf 945844441829752844) (lf 136355549880488) (lf 136355549880488)) (node (lf 3326247) (lf 1062927584633077774) (lf 3326247) (lf 3326247)))) (node (node (node (lf 112711552835723) (lf 3260771) (lf 13153894438) (lf 112711552835723)) (node (lf 1499191) (lf 927825094578389016) (lf 1499191) (lf 1499191)) (node (lf 50033618231379) (lf 7379517383576880857140) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007157) (lf 13288874054) (lf 2007157) (lf 2007157))) (node (node (lf 30238650343447) (lf 878301993096364056) (lf 130857453863016) (lf 30238650343447)) (node (lf 4094009373) (lf 8855355975473992138780) (lf 4094009373) (lf 4094009373)) (node (lf 5973401685) (lf 1135009369135480890) (lf 5973401685) (lf 5973401685)) (node (lf 139105067229403) (lf 1108013062487457896) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 10478164982626875817996) (lf 7379400270195359711248) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1459208065542299652) (lf 7600977379558972555294) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 6376054863) (lf 9298276037806919712880) (lf 6376054863) (lf 6376054863)) (node (lf 3211529) (lf 675616912469835788) (lf 3211529) (lf 3211529))) (node (node (lf 11879653513) (lf 6346436649659320827928) (lf 11879653513) (lf 11879653513)) (node (lf 1679437) (lf 9150485875051465343020) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 1157533965415399438) (lf 1941613) (lf 1941613)) (node (lf 3309875) (lf 945833992576712718) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 286731) (lf 3359035) (lf 1125977980355887118) (lf 286731)) (node (lf 128105521160329) (lf 7379454317788934766616) (lf 128105521160329) (lf 128105521160329)) (node (lf 5167947789) (lf 918828890439909420) (lf 5167947789) (lf 5167947789)) (node (lf 13429788193594314408012) (lf 1157559254183215118) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 774704907479523466) (lf 3309929) (lf 15972810790) (lf 774704907479523466)) (node (lf 65424633258007) (lf 963853891597418520) (lf 65424633258007) (lf 65424633258007)) (node (lf 120410953392339) (lf 7896107282434980642868) (lf 120410953392339) (lf 120410953392339)) (node (lf 1675407239156768852) (lf 17248698450) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1252047977422454807) (lf 878304192388087836) (lf 134156257230956) (lf 1252047977422454807)) (node (lf 12685107357) (lf 954848891365916700) (lf 12685107357) (lf 12685107357)) (node (lf 8120901717) (lf 8855365006862502707272) (lf 8120901717) (lf 8120901717)) (node (lf 1135045111048913114) (lf 1157560360003092588) (lf 1135045111048913114) (lf 1135045111048913114))) (node (node (lf 12684861595) (lf 6346391609265000529936) (lf 12684861595) (lf 12684861595)) (node (lf 112163609419970) (lf 8043708244528061857822) (lf 112163609419970) (lf 112163609419970)) (node (lf 8523603999) (lf 88521021857818) (lf 8523603999) (lf 8523603999)) (node (lf 3178765) (lf 84671790792716) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9740061028098951421956) (lf 3162439) (lf 10066739222) (lf 9740061028098951421956)) (node (lf 61026049777679) (lf 7527055291976643887128) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097415308) (lf 7600878309163263246382) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1135037413930401964) (lf 1157560354231730198) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 113809185431691) (lf 3277173) (lf 1098987168514752550) (lf 113809185431691)) (node (lf 8120639543) (lf 7600770212876601507868) (lf 8120639543) (lf 8120639543)) (node (lf 12544308438262509879364) (lf 8043681236124437119030) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 69827109511255) (lf 17248993398) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10330573028833030774806) (lf 107214598553654) (lf 1108013059601662002) (lf 10330573028833030774806)) (node (lf 8523341855) (lf 7600815249972386922526) (lf 8523341855) (lf 8523341855)) (node (lf 6241869907) (lf 9150512914241415659596) (lf 6241869907) (lf 6241869907)) (node (lf 114852675792886373586534460) (lf 7305541231908302716936) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 86441664234464075638292494) (lf 819734305474789392) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1646665) (lf 1134993975972691998) (lf 1646665) (lf 1646665)) (node (lf 1810593) (lf 891801246032773128) (lf 1810593) (lf 1810593)) (node (lf 3293463) (lf 127552744914956) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1006739467) (lf 3375437) (lf 9224480004834669281302) (lf 1006739467)) (node (lf 7583703081) (lf 7822239225953552613400) (lf 7583703081) (lf 7583703081)) (node (lf 131405532684431) (lf 8855337970971087274030) (lf 131405532684431) (lf 131405532684431)) (node (lf 131957436268718) (lf 311329) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 44531361898505) (lf 3219847) (lf 15838576690) (lf 44531361898505)) (node (lf 16711622809) (lf 8043555121041219354652) (lf 16711622809) (lf 16711622809)) (node (lf 48934106587207) (lf 1116992771602710582) (lf 48934106587207) (lf 48934106587207)) (node (lf 2039929) (lf 1157540566109143108) (lf 2039929) (lf 2039929))) (node (node (lf 32437673615371) (lf 113258154016803) (lf 32437673615371) (lf 32437673615371)) (node (lf 1056825) (lf 7379508364282998194206) (lf 1056825) (lf 1056825)) (node (lf 1126020867820241050) (lf 8855401038958056620110) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2105473) (lf 74770146443272) (lf 2105473) (lf 2105473))) (node (node (lf 270361) (lf 6420169582758764707864) (lf 270361) (lf 270361)) (node (lf 128107668906183) (lf 837761898123837480) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129453998121) (lf 1157509776025010188) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490077) (lf 675618012786769934) (lf 3490077) (lf 3490077)))) (node (node (node (lf 42333143932933) (lf 3318163) (lf 130852219371546) (lf 42333143932933)) (node (lf 1378133375436873762) (lf 9150485864056349065240) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 14027448525) (lf 963865986225324078) (lf 14027448525) (lf 14027448525)) (node (lf 132506789224625) (lf 141303753916454) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12147990681) (lf 3473791) (lf 130855172161606) (lf 12147990681)) (node (lf 1126004373065261210) (lf 7822257242551085383708) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804250415255) (lf 8043744288718243676218) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445854496202495295672) (lf 1157554860700041298) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 120409073901723) (lf 5756068777307456864272) (lf 120409073901723) (lf 120409073901723)) (node (lf 2105505) (lf 9150422816960100646942) (lf 2105505) (lf 2105505)) (node (lf 14832853149) (lf 9298239994716249522262) (lf 14832853149) (lf 14832853149)) (node (lf 3293443) (lf 1125974681821003784) (lf 3293443) (lf 3293443))) (node (node (lf 1324083581899038754) (lf 6862900447727854010392) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 6107537419) (lf 8855220876281263800364) (lf 6107537419) (lf 6107537419)) (node (lf 1925227) (lf 1157559254048997388) (lf 1925227) (lf 1925227)) (node (lf 3522857) (lf 107761669537806) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 872488965) (lf 3408193) (lf 9002893891570336563214) (lf 872488965)) (node (lf 11068532865974057410572) (lf 7895963151853741735960) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 100344827939109294114897932) (lf 963864886713696300) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057873101) (lf 141297310810134) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 918828892453732493) (lf 3211631) (lf 107756703334438) (lf 918828892453732493)) (node (lf 93696104730989123407757334) (lf 1080947481909264408) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 981902380739748034) (lf 9150566944242804670516) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 136905641320629) (lf 15838576673) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 100615985504407) (lf 878304192522305566) (lf 135255903092846) (lf 100615985504407)) (node (lf 12684992669) (lf 981870489130188828) (lf 12684992669) (lf 12684992669)) (node (lf 8120901657) (lf 8043744296414825070664) (lf 8120901657) (lf 8120901657)) (node (lf 9298289549712696230074) (lf 1157560360137310318) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14832345229) (lf 7526983229984559317008) (lf 14832345229) (lf 14832345229)) (node (lf 47834058006599) (lf 8043735266125826129950) (lf 47834058006599) (lf 47834058006599)) (node (lf 761945) (lf 134151224172660) (lf 761945) (lf 761945)) (node (lf 3260687) (lf 9395552268) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9740205152083657228297) (lf 3293511) (lf 127553416003606) (lf 9740205152083657228297)) (node (lf 131404458745999) (lf 8043564126041450856472) (lf 131404458745999) (lf 131404458745999)) (node (lf 6375989319) (lf 9150404811357684154414) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574799) (lf 10805788698) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113811198697611) (lf 3211639) (lf 1108000964973576230) (lf 113811198697611)) (node (lf 3825541145) (lf 8855148809891132719132) (lf 3825541145) (lf 3825541145)) (node (lf 121510330785989) (lf 918834387998048310) (lf 121510330785989) (lf 121510330785989)) (node (lf 1684415537923153974) (lf 108862456250418) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 12416393367) (lf 981894683016511560) (lf 1108016358136594482) (lf 12416393367)) (node (lf 12819292335) (lf 9150341752166807830558) (lf 12819292335) (lf 12819292335)) (node (lf 6376087579) (lf 8855401037858544992332) (lf 6376087579) (lf 6376087579)) (node (lf 9445872513900345000124) (lf 5534662808028219293704) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 87421577519247) (lf 7896125277042280857616) (lf 87421577519247) (lf 87421577519247)) (node (lf 57729259986953) (lf 7600842277067709333544) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105553) (lf 1157552656710696968) (lf 2105553) (lf 2105553)) (node (lf 3473689) (lf 135249326424076) (lf 3473689) (lf 3473689)))) (node (node (node (lf 122891) (lf 3457359) (lf 945840589646381082) (lf 122891)) (node (lf 11879702673) (lf 9297978751853001097240) (lf 11879702673) (lf 11879702673)) (node (lf 1071971074416623758) (lf 7600977388355065577518) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1974385) (lf 17247387686) (lf 1974385) (lf 1974385))) (node (node (lf 82209907429036952849072136) (lf 3342715) (lf 16778215474) (lf 82209907429036952849072136)) (node (lf 67624059232283) (lf 7600842270470639566876) (lf 67624059232283) (lf 67624059232283)) (node (lf 52232641470487) (lf 8043681238323460374586) (lf 52232641470487) (lf 52232641470487)) (node (lf 66528305946681) (lf 1157559257807093828) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10404224882845128286218) (lf 1117009268907638868) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1564849) (lf 7527091324072197799966) (lf 1564849) (lf 1564849)) (node (lf 6241869901) (lf 9298239990318203011150) (lf 6241869901) (lf 6241869901)) (node (lf 1056881) (lf 1125974681820905480) (lf 1056881) (lf 1056881))) (node (node (lf 1319065) (lf 7526974227183351070744) (lf 1319065) (lf 1319065)) (node (lf 114912455598217) (lf 7896107275837910876200) (lf 114912455598217) (lf 114912455598217)) (node (lf 1621357445551554600) (lf 10805673996) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3490079) (lf 8781325797102559870990) (lf 3490079) (lf 3490079)))) (node (node (node (lf 81000834017453136196747268) (lf 3473761) (lf 882790193923768346) (lf 81000834017453136196747268)) (node (lf 1387141674337476658) (lf 918817895323631640) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 14027432137) (lf 981880384734838830) (lf 14027432137) (lf 14027432137)) (node (lf 16577896691) (lf 1056818) (lf 16577896691) (lf 16577896691))) (node (node (lf 12080873624) (lf 927848735286345744) (lf 127557442535506) (lf 12080873624)) (node (lf 4094124085) (lf 9297996768450533867548) (lf 4094124085) (lf 4094124085)) (node (lf 135804116066455) (lf 9150566947541339553850) (lf 135804116066455) (lf 135804116066455)) (node (lf 69827377979451) (lf 1108000967859552338) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 981886983952629915) (lf 7526956208386795044880) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1728707) (lf 7600959365160463040542) (lf 1728707) (lf 1728707)) (node (lf 16980353229) (lf 1135024762298269782) (lf 16980353229) (lf 16980353229)) (node (lf 3416479) (lf 9224263824355973709832) (lf 3416479) (lf 3416479))) (node (node (lf 26940786663433) (lf 7822131139562495524888) (lf 26940786663433) (lf 26940786663433)) (node (lf 7181295627) (lf 819749698637578284) (lf 7181295627) (lf 7181295627)) (node (lf 8255299691) (lf 141296773939214) (lf 8255299691) (lf 8255299691)) (node (lf 3506477) (lf 129751902421006) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 13745036271621) (lf 3522881) (lf 9224443971639603740686) (lf 13745036271621)) (node (lf 12684992653) (lf 756688308737998872) (lf 12684992653) (lf 12684992653)) (node (lf 130306960629957) (lf 9150666019036560490540) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307900154029) (lf 88520752775190) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 43433863553039) (lf 3375473) (lf 135247849472038) (lf 43433863553039)) (node (lf 135252682408119) (lf 6198817663272125448220) (lf 135252682408119) (lf 135252682408119)) (node (lf 1744981) (lf 1116991672091082804) (lf 1744981) (lf 1744981)) (node (lf 136905641074869) (lf 15973228654) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 100066162573463) (lf 981891931754414110) (lf 137455463252086) (lf 100066162573463)) (node (lf 4228341815) (lf 1134992876461064220) (lf 4228341815) (lf 4228341815)) (node (lf 14564384921) (lf 9150566955237920948296) (lf 14564384921) (lf 14564384921)) (node (lf 68727732019293) (lf 1126035157578367094) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 34636696870935) (lf 711647914417700880) (lf 34636696870935) (lf 34636696870935)) (node (lf 179226167279687) (lf 9150566932148176764958) (lf 179226167279687) (lf 179226167279687)) (node (lf 1056857) (lf 725156514947497992) (lf 1056857) (lf 1056857)) (node (lf 3440913) (lf 1044912086343532556) (lf 3440913) (lf 3440913)))) (node (node (node (lf 110512261243017) (lf 3490121) (lf 135249997512726) (lf 110512261243017)) (node (lf 1071961176731410574) (lf 6715425574329711493144) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7449731087) (lf 8855274920576303972398) (lf 7449731087) (lf 7449731087)) (node (lf 13503584177088541573198) (lf 945844442769276954) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 927837190414786698) (lf 3342711) (lf 1108015258624950310) (lf 927837190414786698)) (node (lf 12416639145) (lf 6420223628153316507676) (lf 12416639145) (lf 12416639145)) (node (lf 16443416787) (lf 8855392018564662329398) (lf 16443416787) (lf 16443416787)) (node (lf 136905775538359) (lf 141302814277682) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 14563877001) (lf 981896882039767116) (lf 8781541999571487998020) (lf 14563877001)) (node (lf 516157) (lf 8043555122140730982430) (lf 516157) (lf 516157)) (node (lf 67626072694811) (lf 9298140910026889052236) (lf 67626072694811) (lf 67626072694811)) (node (lf 69827243663455) (lf 7231763262812585050120) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 7010483411371519295630) (lf 9298239956233342550032) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 99135754527527676485877768) (lf 9150368779262130241576) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 23757406242) (lf 1098966828892192776) (lf 23757406242) (lf 23757406242)) (node (lf 3244315) (lf 1107962482066341900) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10403045515) (lf 3277139) (lf 1107970178647638042) (lf 10403045515)) (node (lf 16174686381) (lf 7896044216647034552344) (lf 16174686381) (lf 16174686381)) (node (lf 7583965263) (lf 7896134300734210031662) (lf 7583965263) (lf 7583965263)) (node (lf 111225898279995991999184944) (lf 141301337702438) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 114908697059469) (lf 3441021) (lf 129755526299716) (lf 114908697059469)) (node (lf 11585104751533025091634) (lf 6863008536317934354460) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 65427317907479) (lf 8043699252721969889338) (lf 65427317907479) (lf 65427317907479)) (node (lf 136905775554793) (lf 945864784204152902) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 87421711769739) (lf 1117024657037197347) (lf 87421711769739) (lf 87421711769739)) (node (lf 1548465) (lf 819742002056183838) (lf 1548465) (lf 1548465)) (node (lf 8389369941) (lf 981901275455766612) (lf 8389369941) (lf 8389369941)) (node (lf 3162371) (lf 115457848393736) (lf 3162371) (lf 3162371))) (node (node (lf 12148121769) (lf 9150287705672744402968) (lf 12148121769) (lf 12148121769)) (node (lf 128107132035209) (lf 918826691416653864) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789159081) (lf 1157532865769537548) (lf 132506789159081) (lf 132506789159081)) (node (lf 3227943) (lf 9529769998) (lf 3227943) (lf 3227943)))) (node (node (node (lf 112709673787531) (lf 3162467) (lf 9076680874462378754074) (lf 112709673787531)) (node (lf 16443187381) (lf 8855364980474223640600) (lf 16443187381) (lf 16443187381)) (node (lf 14027399313) (lf 9298276001523035996206) (lf 14027399313) (lf 14027399313)) (node (lf 16577880275) (lf 13154394180) (lf 16577880275) (lf 16577880275))) (node (node (lf 14228553884) (lf 878294296514854936) (lf 135254024044626) (lf 14228553884)) (node (lf 4094074925) (lf 900805695837372444) (lf 4094074925) (lf 4094074925)) (node (lf 1108004270018969750) (lf 1080966173606936634) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 13946306041455445885018) (lf 1157554862176436328) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 33537051025421) (lf 684626316653428752) (lf 33537051025421) (lf 33537051025421)) (node (lf 46734143692805) (lf 9150485867354883948574) (lf 46734143692805) (lf 46734143692805)) (node (lf 6376087631) (lf 9298276025712291807322) (lf 6376087631) (lf 6376087631)) (node (lf 3547567) (lf 639588116256112652) (lf 3547567) (lf 3547567))) (node (node (lf 57727112241161) (lf 9150296712871999160344) (lf 57727112241161) (lf 57727112241161)) (node (lf 1486246156383649802) (lf 7527172396562072010796) (lf 1486246156383649802) (lf 1486246156383649802)) (node (lf 16846266603) (lf 882794047180668942) (lf 16846266603) (lf 16846266603)) (node (lf 3195187) (lf 137448483930126) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 40133852209157) (lf 3227973) (lf 10066640918) (lf 40133852209157)) (node (lf 1433647) (lf 6641611576436974796824) (lf 1433647) (lf 1433647)) (node (lf 1062970472298815684) (lf 1135001672554086444) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 139104127393965) (lf 1044923634303172630) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9961593097067841052682) (lf 3482023) (lf 1126007667169984550) (lf 9961593097067841052682)) (node (lf 135252682399894) (lf 6715326497336932417564) (lf 135252682399894) (lf 135252682399894)) (node (lf 64327672045651) (lf 9297996782744185028662) (lf 64327672045651) (lf 64327672045651)) (node (lf 1117027414004367540) (lf 16375619700) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 117659959279767) (lf 963877534318641198) (lf 1126007667169984562) (lf 117659959279767)) (node (lf 4228309023) (lf 6715371534432717832222) (lf 4228309023) (lf 4228309023)) (node (lf 16711885001) (lf 9298276015816687157320) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792889672658419804) (lf 5682227753418909384712) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 52231030431771) (lf 774698309201002512) (lf 52231030431771) (lf 52231030431771)) (node (lf 963883583378350274) (lf 9298239963929923944478) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 106390194915959185433296928) (lf 10805641224) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3162391) (lf 9395650572) (lf 3162391) (lf 3162391)))) (node (node (node (lf 109962438312073) (lf 3244363) (lf 1071939182068645910) (lf 109962438312073)) (node (lf 3288719377) (lf 6863008534118911098904) (lf 3288719377) (lf 3288719377)) (node (lf 100949364644900102929432590) (lf 7600959373956556062766) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192090799) (lf 1157555956453589018) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9346855575561) (lf 3473785) (lf 13153894450) (lf 9346855575561)) (node (lf 12416622745) (lf 6862963500321660567580) (lf 12416622745) (lf 12416622745)) (node (lf 16443482325) (lf 9150566945342316298294) (lf 16443482325) (lf 16443482325)) (node (lf 136356019716278) (lf 141303753916466) (lf 136356019716278) (lf 136356019716278))) (node (node (lf 50029859676187) (lf 963883583041880142) (lf 9224471024023693590598) (lf 50029859676187)) (node (lf 499761) (lf 7379481342685233922078) (lf 499761) (lf 499761)) (node (lf 138003542139035) (lf 9298276018015710412876) (lf 138003542139035) (lf 138003542139035)) (node (lf 115457138711704186634747966) (lf 84671522357256) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 855771900802154638) (lf 1134986279391297552) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 128106595147973) (lf 819747499614322728) (lf 128106595147973) (lf 128106595147973)) (node (lf 16242262210) (lf 1125988426656464904) (lf 16242262210) (lf 16242262210)) (node (lf 3375389) (lf 9224254819355742208012) (lf 3375389) (lf 3375389)))) (node (node (node (lf 24740152582149) (lf 3424597) (lf 108861986488346) (lf 24740152582149)) (node (lf 32439284441139) (lf 7822320290746845429784) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436448785) (lf 9298086850338686091310) (lf 5436448785) (lf 5436448785)) (node (lf 132507192107241) (lf 141303216980006) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7674566190327676371080) (lf 3359103) (lf 137452107808836) (lf 7674566190327676371080)) (node (lf 138001528610971) (lf 819740902544556060) (lf 138001528610971) (lf 138001528610971)) (node (lf 119311441748167) (lf 8043708259921224646714) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302812360920) (lf 1157555959406379078) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 120407060603019) (lf 1135043453861691427) (lf 120407060603019) (lf 120407060603019)) (node (lf 1515681) (lf 7822257243650597011486) (lf 1515681) (lf 1515681)) (node (lf 8389369885) (lf 8855419057754612645974) (lf 8389369885) (lf 8389369885)) (node (lf 3227907) (lf 134149546344456) (lf 3227907) (lf 3227907))) (node (node (lf 1474732) (lf 6346391613663047041048) (lf 1474732) (lf 1474732)) (node (lf 8560262142083443753096) (lf 981877086199955496) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 131957033337000) (lf 1157540562351046668) (lf 131957033337000) (lf 131957033337000)) (node (lf 3408169) (lf 1098956382188912654) (lf 3408169) (lf 3408169)))) (node (node (node (lf 95118293082253) (lf 3309923) (lf 13288128550) (lf 95118293082253)) (node (lf 31339772796951) (lf 7896161310237346398232) (lf 31339772796951) (lf 31339772796951)) (node (lf 1522266157846528083) (lf 819754096684089396) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 68727597867093) (lf 13288611910) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 47830836387863) (lf 900827138058944536) (lf 134155988795496) (lf 47830836387863)) (node (lf 8389107757) (lf 9298077833243826683932) (lf 8389107757) (lf 8389107757)) (node (lf 5973401673) (lf 8855355999663247949896) (lf 5973401673) (lf 5973401673)) (node (lf 139105067163867) (lf 1157560359734657128) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 10478164998020239958042) (lf 7600761199080276983824) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1459212463588810756) (lf 8043699237328807100446) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 8523604055) (lf 1117024657439916144) (lf 8523604055) (lf 8523604055)) (node (lf 3227913) (lf 82472767504396) (lf 3227913) (lf 3227913))) (node (node (lf 15637815465) (lf 6420223625954293252120) (lf 15637815465) (lf 15637815465)) (node (lf 5436448837) (lf 900814491930394668) (lf 5436448837) (lf 5436448837)) (node (lf 68727060930637) (lf 1157540562485264398) (lf 68727060930637) (lf 68727060930637)) (node (lf 3326259) (lf 1044913185855258638) (lf 3326259) (lf 3326259)))))) (node (node (node (node (node (lf 141839281766404) (lf 3522875) (lf 8560172033800502018062) (lf 141839281766404)) (node (lf 1044936280432255112) (lf 7527028270378879615000) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 7315628109) (lf 8855364991469339918380) (lf 7315628109) (lf 7315628109)) (node (lf 13429788193594314407980) (lf 1157560353694859278) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 918820095555379338) (lf 3342697) (lf 16375513126) (lf 918820095555379338)) (node (lf 34638307581975) (lf 9150566928849641881624) (lf 34638307581975) (lf 34638307581975)) (node (lf 133605092925651) (lf 8043681235024925491252) (lf 133605092925651) (lf 133605092925651)) (node (lf 1675407239156768820) (lf 15570108449) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1252047979033067543) (lf 981891931620196380) (lf 135255768875116) (lf 1252047979033067543)) (node (lf 12685058221) (lf 8855419025868775440412) (lf 12685058221) (lf 12685058221)) (node (lf 5973385241) (lf 9150512912042392404040) (lf 5973385241) (lf 5973385241)) (node (lf 1135045111048913082) (lf 1126029660020228204) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 14832345243) (lf 6715326490739862650896) (lf 14832345243) (lf 14832345243)) (node (lf 116561655931074) (lf 8855364983772758523934) (lf 116561655931074) (lf 116561655931074)) (node (lf 778333) (lf 2105377) (lf 778333) (lf 778333)) (node (lf 3244301) (lf 693631311784656908) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740205143287027277828) (lf 3211591) (lf 107762206408726) (lf 9740205143287027277828)) (node (lf 11142328850567662002190) (lf 7600842268271616311320) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 8707854109071898083468) (lf 7822239238048180518958) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135039063399170220) (lf 1125988427595989014) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 113810124972175) (lf 3309941) (lf 1107994367903711270) (lf 113810124972175)) (node (lf 3825639465) (lf 7822131141761518780444) (lf 3825639465) (lf 3825639465)) (node (lf 12544308438262711230532) (lf 9150485880549023481910) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 69827109511223) (lf 16778215457) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 84628054252200188107210760) (lf 900822184887795747) (lf 1126027458379579442) (lf 84628054252200188107210760)) (node (lf 12819325111) (lf 7822176178857304195102) (lf 12819325111) (lf 12819325111)) (node (lf 51133398278171) (lf 9298086866831360507980) (lf 51133398278171) (lf 51133398278171)) (node (lf 139105067245805) (lf 7748263089678137262088) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 86441664369572614550798358) (lf 8043618164838932889616) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 48933166964805) (lf 6641611585233067819048) (lf 48933166964805) (lf 48933166964805)) (node (lf 1777873) (lf 945844441561317384) (lf 1777873) (lf 1777873)) (node (lf 3375385) (lf 129751768203276) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1812045835) (lf 3391821) (lf 10335076378) (lf 1812045835)) (node (lf 7583703057) (lf 7896026202248525037592) (lf 7583703057) (lf 7583703057)) (node (lf 130855844044998) (lf 9150485876150976970798) (lf 130855844044998) (lf 130855844044998)) (node (lf 1080995317913600174) (lf 1318950) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 44531361882121) (lf 3244411) (lf 15972810802) (lf 44531361882121)) (node (lf 1531963) (lf 9297933718055750565916) (lf 1531963) (lf 1531963)) (node (lf 48934106587159) (lf 1135007170112225334) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528440393833) (lf 1157552660737228868) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 50029859659787) (lf 113262784921678) (lf 50029859659787) (lf 50029859659787)) (node (lf 96718788214909369626001440) (lf 8043591150937750011934) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 137453719216282) (lf 963883578411368526) (lf 137453719216282) (lf 137453719216282)) (node (lf 1056895) (lf 882780298319020040) (lf 1056895) (lf 1056895))) (node (node (lf 270353) (lf 6715317487938654404632) (lf 270353) (lf 270353)) (node (lf 119310502125705) (lf 7527172394363048755240) (lf 119310502125705) (lf 119310502125705)) (node (lf 66527500509225) (lf 88520081588236) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522845) (lf 7231799294908138962958) (lf 3522845) (lf 3522845)))) (node (node (node (lf 42334217805837) (lf 3375457) (lf 134150754304026) (lf 42334217805837)) (node (lf 1482805) (lf 9298059816646293913624) (lf 1482805) (lf 1482805)) (node (lf 14027448521) (lf 8855419035764380090414) (lf 14027448521) (lf 14027448521)) (node (lf 9445818464107209818288) (lf 141304022384678) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14295474329) (lf 3506559) (lf 134153707094086) (lf 14295474329)) (node (lf 137451571470490) (lf 8043618171436002656284) (lf 137451571470490) (lf 137451571470490)) (node (lf 135804116164807) (lf 9298122885732774887482) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 1157555960211685458) (lf 2056315) (lf 2056315))) (node (node (lf 120409073868939) (lf 5829855753602429288464) (lf 120409073868939) (lf 120409073868939)) (node (lf 9445588753034933305504) (lf 9297996769550045495326) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832804045) (lf 1080981566769725526) (lf 14832804045) (lf 14832804045)) (node (lf 3318163) (lf 9076680864566774104072) (lf 3318163) (lf 3318163))) (node (node (lf 1324087979945549858) (lf 7379409281792660979736) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 7181279243) (lf 9297942734051098345516) (lf 7181279243) (lf 7181279243)) (node (lf 7449976939) (lf 1157560353560641548) (lf 7449976939) (lf 7449976939)) (node (lf 3391789) (lf 108861181181966) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 4630585349) (lf 3440961) (lf 9076680867865308987406) (lf 4630585349)) (node (lf 11068532865974057410572) (lf 8043537104443686584344) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 130306155323589) (lf 8855419034664868462636) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057873069) (lf 10066599958) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1171471) (lf 3244399) (lf 127550328553510) (lf 1171471)) (node (lf 135802102669463) (lf 9298275989428408090648) (lf 135802102669463) (lf 135802102669463)) (node (lf 1089988771796639938) (lf 9298140896832749518900) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 134706483601589) (lf 15839010924) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 118208171548823) (lf 900827138461597726) (lf 137454926381166) (lf 118208171548823)) (node (lf 16980091053) (lf 9150666010240467468316) (lf 16980091053) (lf 16980091053)) (node (lf 14564384981) (lf 9150548940839411433544) (lf 14564384981) (lf 14564384981)) (node (lf 1130536563082215610) (lf 1126030759531855982) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 8117414157133615939724) (lf 7600770206279531741200) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1468220762757857351) (lf 954849990877544478) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 761937) (lf 141303753916449) (lf 761937) (lf 761937)) (node (lf 3293455) (lf 76969169698828) (lf 3293455) (lf 3293455)))) (node (node (node (lf 92919001391241) (lf 3342663) (lf 129752439291926) (lf 92919001391241)) (node (lf 104465417232526) (lf 9150368770466037219352) (lf 104465417232526) (lf 104465417232526)) (node (lf 7449731143) (lf 9297978763947629002798) (lf 7449731143) (lf 7449731143)) (node (lf 69826572574767) (lf 17248239642) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 113811198828687) (lf 3252619) (lf 1126015363751493670) (lf 113811198828687)) (node (lf 8120639529) (lf 9150296715071022415900) (lf 8120639529) (lf 8120639529)) (node (lf 14832804051) (lf 7896134305132256542774) (lf 14832804051) (lf 14832804051)) (node (lf 1684412239320891446) (lf 115459526115378) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 14563877015) (lf 1117002666804314147) (lf 1126030756914511922) (lf 14563877015)) (node (lf 12819292319) (lf 6862963501421172195358) (lf 12819292319) (lf 12819292319)) (node (lf 67626341195803) (lf 9298122895628379537484) (lf 67626341195803) (lf 67626341195803)) (node (lf 9445872513899808129212) (lf 639585916427550728) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 105014032031895) (lf 918813497277120528) (lf 105014032031895) (lf 105014032031895)) (node (lf 57729796874309) (lf 7895990182247599030312) (lf 57729796874309) (lf 57729796874309)) (node (lf 1712289) (lf 1157554855733985288) (lf 1712289) (lf 1712289)) (node (lf 3490073) (lf 137448349712396) (lf 3490073) (lf 3490073)))) (node (node (node (lf 221195) (lf 3162451) (lf 1044919782924927002) (lf 221195)) (node (lf 16174686383) (lf 819738703521300504) (lf 16174686383) (lf 16174686383)) (node (lf 130855776862350) (lf 8043699246124900122670) (lf 130855776862350) (lf 130855776862350)) (node (lf 62129856946281) (lf 141300398063654) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 82209907429036952849055752) (lf 3375485) (lf 108864805060676) (lf 82209907429036952849055752)) (node (lf 34638576115739) (lf 8043564128240474112028) (lf 34638576115739) (lf 34638576115739)) (node (lf 65426781003847) (lf 9150485882748046737466) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445950812216) (lf 1157560357318737988) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10404368998033204142090) (lf 981902379597906006) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1564833) (lf 7896026205547059920926) (lf 1564833) (lf 1564833)) (node (lf 8389369947) (lf 1117005965742243918) (lf 8389369947) (lf 8389369947)) (node (lf 2105597) (lf 9127215112) (lf 2105597) (lf 2105597))) (node (node (lf 1319057) (lf 7600761203478323494936) (lf 1319057) (lf 1319057)) (node (lf 128107668906181) (lf 9150485872852442087464) (lf 128107668906181) (lf 128107668906181)) (node (lf 1621361843598065704) (lf 17248124940) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3522847) (lf 9076473702282449567758) (lf 3522847) (lf 3522847)))) (node (node (node (lf 81000834017453136398098436) (lf 3490145) (lf 1107970178647736346) (lf 81000834017453136398098436)) (node (lf 11363716799950966136882) (lf 7822347312344609701912) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16174948557) (lf 9150666020136072118318) (lf 16174948557) (lf 16174948557)) (node (lf 16846332147) (lf 2105394) (lf 16846332147) (lf 16846332147))) (node (node (lf 14228357272) (lf 963877532305375248) (lf 129756465823826) (lf 14228357272)) (node (lf 4094124077) (lf 837755301054070812) (lf 4094124077) (lf 4094124077)) (node (lf 1108004270019068102) (lf 9298140900131284402234) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 68727731871803) (lf 1157560358258262098) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 981886983818403978) (lf 7600743184681767469072) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1613893) (lf 7822320294045380313118) (lf 1613893) (lf 1613893)) (node (lf 14832738461) (lf 9150666044325327929434) (lf 14832738461) (lf 14832738461)) (node (lf 3449251) (lf 5534662810227242549260) (lf 3449251) (lf 3449251))) (node (node (lf 57727649128487) (lf 7895918115857467949080) (lf 57727649128487) (lf 57727649128487)) (node (lf 7181393931) (lf 7379535393577343860780) (lf 7181393931) (lf 7181393931)) (node (lf 909419) (lf 9529729038) (lf 909419) (lf 909419)) (node (lf 3359023) (lf 130851414065166) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 22541129293829) (lf 3547567) (lf 693636808537489430) (lf 22541129293829)) (node (lf 15906349229) (lf 7379472332187444281368) (lf 15906349229) (lf 15906349229)) (node (lf 121509793800333) (lf 1080958477025542188) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091597) (lf 141297310908438) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 43433863536651) (lf 3408241) (lf 137447141163046) (lf 43433863536651)) (node (lf 1107989974287310998) (lf 6346391615862070296604) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 48933972369477) (lf 1135006070600597556) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104664330421) (lf 17248927854) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117658348617879) (lf 878297596123529256) (lf 891820483057057842) (lf 117658348617879)) (node (lf 4228341791) (lf 6346436652957855711262) (lf 4228341791) (lf 4228341791)) (node (lf 14564368585) (lf 9298140907827865796680) (lf 14564368585) (lf 14564368585)) (node (lf 68727732019261) (lf 1157562559697469558) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 52228882915351) (lf 6715371526736136437776) (lf 52228882915351) (lf 52228882915351)) (node (lf 179226167328839) (lf 9298140884738121613342) (lf 179226167328839) (lf 179226167328839)) (node (lf 729121) (lf 1157502079175065608) (lf 729121) (lf 729121)) (node (lf 3457297) (lf 1062926485121449996) (lf 3457297) (lf 3457297)))) (node (node (node (lf 92369178460297) (lf 3539273) (lf 137449020801046) (lf 92369178460297)) (node (lf 1071961176731410574) (lf 7379508360984463310872) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 52232104501263) (lf 9297996778346138517550) (lf 52232104501263) (lf 52232104501263)) (node (lf 13503584177088541573166) (lf 1157540563290570778) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 927837191354318991) (lf 3408249) (lf 1126029657402867750) (lf 927837191354318991)) (node (lf 12416639129) (lf 6862945485923151052828) (lf 12416639129) (lf 12416639129)) (node (lf 14564368581) (lf 954863185017077814) (lf 14564368581) (lf 14564368581)) (node (lf 136905775308983) (lf 141303082745906) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 7969822190145161576584) (lf 1080976068271767587) (lf 9224434994127162933316) (lf 7969822190145161576584)) (node (lf 516153) (lf 774706005782396958) (lf 516153) (lf 516153)) (node (lf 8255135771) (lf 9150666036628746534988) (lf 8255135771) (lf 8255135771)) (node (lf 69827243663423) (lf 675614713446580232) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 720663361889681550) (lf 1080943083862753296) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 99135754527527676485861384) (lf 9297942731852075089960) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1990891) (lf 1157559253780561928) (lf 1990891) (lf 1990891)) (node (lf 3277083) (lf 1125976880844259340) (lf 3277083) (lf 3277083)))) (node (node (node (lf 84671925944459) (lf 3293523) (lf 1125984577425555482) (lf 84671925944459)) (node (lf 11879653521) (lf 8043618169236979400728) (lf 11879653521) (lf 11879653521)) (node (lf 5436465169) (lf 8043708253324154880046) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991998988336) (lf 127554154201126) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 97316511015049) (lf 3473789) (lf 130855037943876) (lf 97316511015049)) (node (lf 94905178124558541550665754) (lf 7379517370382741323804) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 65426780905495) (lf 8855355991966666555450) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775554777) (lf 1157552660871446598) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 102815008792731) (lf 1135039055815114787) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548449) (lf 7379535385880762466334) (lf 1548449) (lf 1548449)) (node (lf 6241820701) (lf 9298239993616737894484) (lf 6241820701) (lf 6241820701)) (node (lf 3187075) (lf 127552476479496) (lf 3187075) (lf 3187075))) (node (node (lf 12081004712) (lf 9297861658262689251352) (lf 12081004712) (lf 12081004712)) (node (lf 8560262142083443769540) (lf 8855364989270316662824) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835670185) (lf 891801246301208588) (lf 136904835670185) (lf 136904835670185)) (node (lf 3260711) (lf 78068681326606) (lf 3260711) (lf 3260711)))) (node (node (node (lf 95118293049483) (lf 3195235) (lf 9224443978236673507354) (lf 95118293049483)) (node (lf 1548469) (lf 9150512885654113337368) (lf 1548469) (lf 1548469)) (node (lf 16174948497) (lf 1116988373556199470) (lf 16174948497) (lf 16174948497)) (node (lf 16846315731) (lf 17248583748) (lf 16846315731) (lf 16846315731))) (node (node (lf 116560313417880) (lf 878297595049787416) (lf 137453047332946) (lf 116560313417880)) (node (lf 4094074909) (lf 7600977378459460927516) (lf 4094074909) (lf 4094074909)) (node (lf 1108003719927611542) (lf 9298276008120105762874) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13946297033705294348346) (lf 1157555961688080488) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 51129237069837) (lf 5829873768000938803216) (lf 51129237069837) (lf 51129237069837)) (node (lf 46734412128261) (lf 9298059819944828796958) (lf 46734412128261) (lf 46734412128261)) (node (lf 8523604059) (lf 1117012562812010586) (lf 8523604059) (lf 8523604059)) (node (lf 3383707) (lf 7231763265011608305676) (lf 3383707) (lf 3383707))) (node (node (lf 89464347826477860678582280) (lf 9297870665461944008728) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1486246157188956170) (lf 7822320301741961707564) (lf 1486246157188956170) (lf 1486246157188956170)) (node (lf 16846282987) (lf 1157532865903755278) (lf 16846282987) (lf 16846282987)) (node (lf 3227955) (lf 882783596854001678) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 22541666230281) (lf 3260741) (lf 891795194289373206) (lf 22541666230281)) (node (lf 26941189316623) (lf 6715398552731947221016) (lf 26941189316623) (lf 26941189316623)) (node (lf 990906280989720716) (lf 7379508373079091216430) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1135039063399416012) (lf 1157552657650221078) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 9961593105863934074890) (lf 3506545) (lf 945864778902454310) (lf 9961593105863934074890)) (node (lf 1515577) (lf 6862900449926877265948) (lf 1515577) (lf 1515577)) (node (lf 64327135158341) (lf 837769594705231926) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135041812513849524) (lf 17248977012) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1253401) (lf 927848737836482614) (lf 1062958370958917682) (lf 1253401)) (node (lf 8523341879) (lf 6862945487022662680606) (lf 8523341879) (lf 8523341879)) (node (lf 14564270233) (lf 1117002667207360584) (lf 14564270233) (lf 14564270233)) (node (lf 114852675792889672658419772) (lf 630578717172793352) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 34636696838159) (lf 7527055287578597376016) (lf 34636696838159) (lf 34636696838159)) (node (lf 113263121064130) (lf 1080950780444147742) (lf 113263121064130) (lf 113263121064130)) (node (lf 1810649) (lf 17248092168) (lf 1810649) (lf 1810649)) (node (lf 3211543) (lf 107761535320076) (lf 3211543) (lf 3211543)))) (node (node (node (lf 900812294652559497) (lf 3260747) (lf 9076680872263355498518) (lf 900812294652559497)) (node (lf 3288702993) (lf 7379517368183718068248) (lf 3288702993) (lf 3288702993)) (node (lf 131405666967751) (lf 7822320302841473335342) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507191861423) (lf 1157559254988521498) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 26939175854093) (lf 3506553) (lf 13288128562) (lf 26939175854093)) (node (lf 16711622837) (lf 7379472334386467536924) (lf 16711622837) (lf 16711622837)) (node (lf 16443416773) (lf 9298140897932261146678) (lf 16443416773) (lf 16443416773)) (node (lf 1117028513516011702) (lf 141304022384690) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 32437539397643) (lf 1080977167783411747) (lf 8781713144053909782610) (lf 32437539397643)) (node (lf 499745) (lf 7600842271570151194654) (lf 499745) (lf 499745)) (node (lf 138003407855771) (lf 1117004866230616140) (lf 138003407855771) (lf 138003407855771)) (node (lf 115457138711704186634616894) (lf 7231817306008113594376) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1318945) (lf 5829873772398985314328) (lf 1318945) (lf 1318945)) (node (lf 110514274869385) (lf 7379535391378320605224) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 1157562552315494408) (lf 1908841) (lf 1908841)) (node (lf 3391773) (lf 9224263826554996965388) (lf 3391773) (lf 3391773)))) (node (node (node (lf 24740957921293) (lf 3539285) (lf 115459056353306) (lf 24740957921293)) (node (lf 11289668611578937106466) (lf 7896107267041817853976) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 7583965257) (lf 927837189206294574) (lf 7583965257) (lf 7583965257)) (node (lf 132507192107185) (lf 134151224066086) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7674638256168252850316) (lf 3383707) (lf 115462009143366) (lf 7674638256168252850316)) (node (lf 104466222637210) (lf 7379535384781250838556) (lf 104466222637210) (lf 104466222637210)) (node (lf 119311441748119) (lf 8855364999165921312826) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445854497302812360888) (lf 1157559257941311558) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 120409073885339) (lf 136347898544163) (lf 120409073885339) (lf 120409073885339)) (node (lf 2105529) (lf 7896044219945569435678) (lf 2105529) (lf 2105529)) (node (lf 14832853205) (lf 9298140915524447191126) (lf 14832853205) (lf 14832853205)) (node (lf 3252619) (lf 135249057988616) (lf 3252619) (lf 3252619))) (node (node (lf 30239724216359) (lf 6420178589958019465240) (lf 30239724216359) (lf 30239724216359)) (node (lf 6107553869) (lf 1080956278002286632) (lf 6107553869) (lf 6107553869)) (node (lf 136355079848104) (lf 1157552656979132428) (lf 136355079848104) (lf 136355079848104)) (node (lf 3424553) (lf 1107963581577871374) (lf 3424553) (lf 3424553)))) (node (node (node (lf 112710479126669) (lf 3342691) (lf 14093533222) (lf 112710479126669)) (node (lf 31339772698647) (lf 9150539907251877609496) (lf 31339772698647) (lf 31339772698647)) (node (lf 185823237144659) (lf 8043618184630142189620) (lf 185823237144659) (lf 185823237144659)) (node (lf 68727597867061) (lf 17248600134) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 47832447000599) (lf 927848735823216664) (lf 135255500439656) (lf 47832447000599)) (node (lf 8389107741) (lf 918820094346887196) (lf 8389107741) (lf 8389107741)) (node (lf 8120901719) (lf 9150503904843137646664) (lf 8120901719) (lf 8120901719)) (node (lf 139105067032763) (lf 1126027460996972648) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 85837127663781805736280076) (lf 7895909104260166680592) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1459212463857246212) (lf 8855355976573503766558) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 6376054815) (lf 1135039055949430896) (lf 6376054815) (lf 6376054815)) (node (lf 3260681) (lf 675616913275142156) (lf 3260681) (lf 3260681))) (node (node (lf 12416524425) (lf 6641584554839210524696) (lf 12416524425) (lf 12416524425)) (node (lf 7315529805) (lf 7600977387255553949740) (lf 7315529805) (lf 7315529805)) (node (lf 68727060930605) (lf 1157552657113350158) (lf 68727060930605) (lf 68727060930605)) (node (lf 3391797) (lf 1062927584633176078) (lf 3391797) (lf 3391797)))))))
set_option maxRecDepth 524288 in
private def p39636 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x482416a81d5241e486a90cc27301da2f4616081da85ab02ec0b9808707f6004c0478017002a006407c8139032608548e2814305e2084410c82090186071c006920904f2075490d831306a248645e882d4a43315b43984bd1a43203e444491eb04fa06dc58e48899426481c5e842d585e2003400090c505aa17ac40283f70eee20e43de8757030222242ae860aa43748640da836713b616a49025219839207344ed52179cde39ac1b352159c8e39241b3520f865e48528e2d1c5241e0d2c1ae8273036a03b41608b1ea38b0b7c8e2834b2412075490acb21240e276a909c32705bd48461b5800aa41f48240ea8a03240e2efa904c0ed241203d2906cb3d240e277a3b1c3690ec5482e16092098a364812903c1cd0a3e04da902c1cd026d480e1b4800aa38b072419581b48f131e24462883a8f470da42de427f8326005400b800d04fe1e8c7ce48cb8e26232a3e9d1c50fa5480641e8852919700040a986f70f72219446551ff8f1620a23d1c0030f4547f617f91eaa3f71f543c5c8af0f1547e626684c70b391bd6001828b0de947c62fb85bc87370dac1cd47438e8e1d0a8f5c7490aba0d1c0c0880d22d3234c3df45918e9a1964143c34711362274408427f8326005400b80c30006164414382250446025413f87a385021bd213fc1730032005400b81c70176003c00191fb04fe0bc417f85eb0ebe148c29986f5001e02ec8fd85eb00020a2c3d1808707f60fd48f888388f47002485e90cb218219d43b1c4b309211d7e00081530f6e1d8c41f83f884ff003c0b991fb1cda000c13f86f582061e8c3b187d703cd1366469889684ff0034145827f101620343bb876d100a218446e87bf0302161c2c685510aae156c2ae874300021d7c1c984d905aa054c3d991eb0f6913662f486f509b247f237ac4810dea231e42988af118d1d7e0008825104e1d5c3ad88890f66054c8fc82d4850f064c2c88173002a005c05d800f000207841408e6d050e0bc417f916902a61d7c8fdd1fb011a42f420c90c4a3f70864862475f802e00540f082810006079405d801500021f443ea87d70eae1d7c3b188890f161e8c050810507d2130c214843123f647fc0435169802e000c8b487b2a3ff0fec30551fb80120e8c85f4287802e00540c981e1050e0a0406181c7001a000c13f880b101a1ddc3b688050f7e06042a8855b23f607928f5c75b0ebe1e7c42991eb020947f630581051112230c3ce51fb80021f4c3ad87b31076054c16a85f107ed47e62f4860a8b2305cc00a80170186071c05d800d0002082417d808d04160fec3f387eb0eda1dc440687c3030216442a8827f020607843cf80950eb620ec1f9427f84fe0a1c1a351f780120e8a8fac8df10c147ce4618888a3e31d5c444860aa3df09e40ee51eda35e079243bc8770b6947ae24084d8a3d31ffc400876d0ede20343e083470b2206020f0c00303c2040c3eb91e791221e8a8f2c7530e9e35443178d4ca3c71d3c5f38c52a3c316b41b283630102037a8cfc675233d20b6432882ca30b46141fc475d8eba001a8efc4d71971474e3a9875123a51d9e00387658ece1d928eed17907251dae3b587daa3b71f6c1cb91d98ed620ba8e1c75b104e0e5a8d6c8c50f114696274811ca33710c48d241e983a2466c0f4487986a221e42fb874f06b246b48e151d783a21d4c3a885d90bb60e940f5839303ca475641688650fb146b61a888790bee1d3c2d18359235a150a8e9c5c50b8e358a8d6c677235947462fb91cf8ea6190a8e6c4cf23970e5c8e4c483238f209c8e2c8c510a146962f5916e907b22bc41e48798e9e0d641a88879234a470e16f870aa3830dfc8dfc8190eae1d563aa8006a32707448c951bda2ea213a8d3c1d1234d46ee14184cf235546e633f867d04c646de8d4848090af219442b487b90f616d28dac5b5090221ee43d91b1912221528d2d1a5236146ce1de85d8a363168c2a151af8b6a1f4c4628876a35b0b7c38351ab890609948d4c85710ca1fea8d3c22503d1469643c874f0cee459c38351a3918a1fd28d0c1d1050646262da918904c9467e3a8835f06a21aec35e84eb05254676217864f1a45466e3e9875b0fea099212fc1d10502097a8cbd1550fe9097e8cb825ea33309848cbc7f50eb61f4c0f35195850238928c9c28304c9464643d85b48f0b230c3c2518f896603d28c6c5eb22f5455e8ab883ca3171d443a784b50d31462643d87f991221fe28c3c3f7230b001c41e88af0eb946061b69180a307034402880b4a30312cc1c4517f8d5631da8b7d16107f12f9e3a9874f22de2f9a420c865108145f620183f6a2f745841fb51698eb61f4c0f25161a2c220f243cc74f0b6e17d48b387091d22168c2a185e50b7245a443c875f107a148c74b8e2f009e0fdc1fc83fb080610a42178e771cfe0e2424283a2a2f3458c41d5177907245d64618818a2e71d4427386baa2e30e0420e516f8ea61d3c300860318e12f9e5f385fd17c945a62f29168a2db16e48b5c051001545a60e885b4a2cf0d641a882dea2cb21dc8b1c8c5104d38f671e85331dcd45863af915f90f216d2610c7510e9e308462d867f18b945762dc85b722b713a424951598c02180c6b85157915e21e28aac8c50fa5454e0e88e48a2a307440f4514f858e45360e9825ea297074c130514986c6451e1a8822ea28b16b42d4839907ad) (ReplayFast.packedGroup 6 0x1c8446a876f10ba14cc2524333832600549208013001a003c0e380c50186005c00c8139036a2cc492d89ed13ce03e48e29259241a02544f5846706a226fc0e58001031a020c4f485530ebe497416389f906661d1c13d81030f3e1d6c3d9814f0aee498c4f785110b61498e27d847b0b3a1284930c86924bf234c42d525d862600044f2814d064e1ecc4f189f90eb60a843a3879f068e041440984fb0afa21be3b9886f0b394966194925913c91d7e2a991c506264904009800d001e071c06280c3002e005400c8139032606d459880f900020d0417689e5029a0c9c19487b313c627e4906875b012a1e7c08284fb0afa1aac2ce88670eee23743a1873f0bda14dc3af525ba38a0d240c980150026003400781c7018a030c00b8019027206d45989241137e072c479856b031e01dc005525986260cb44f189f924971d1c13651c583260054009800d001e071c06280c3002e006409c81b5166249044df924b0612072c4ed88f3011e03ac4f681d513ba1fa41b3825913e6471492a89e924af15bc927818ea4ab154c30087eca49f01e400551c58026005400c80f9002e276c4df830903aa277409c82ef23891fa63a787510ea627dc4fa89f30aaa0bf433e85050bfe129c107885d11761fa2925c193002a004c006800f038e03140618017003204e40da8b31248226fc925884b861a07723f6c20f081a1fb4438884aa497071c0618015032606d4009800d001e031400b801902722cc492089e1249626fc0e589e713b603e41b3825104b2092c4ee89f3241a0bd43a6809513d6493c0c785490ad615bc2b889ed13d227dc3418603041e1c943f5889d11ad493e0e5818d249d494e405925191be2372927c4670b62493628b80f2a49700043a2874f0ea227e44fb89f505f219fc15582710ffe1db4406834706320c7c0a681030f664926462879ea48f1d143a7875113f227dc4fa8323248b0be415592438cfe4882920c13901f2023c91fc1c9036d48f6511809514b548ee35386ab150547a61b4920300f20e22136c2ed054209741a391e904d948e646987fea46f28cc04a8a7a96ef287c04a8a4296d7287404a8a38938b271404a89ce966303e404781cd240a13e42cf85a90a36147c2908515036e2c845b88b6f16ea2a843a580e5168a1a04155827f05aa154c2aa8b6b16ee0c441b3818f0626020c59882f5244309c41a391e98ffe234c40642d58e96129c42d876d10d222dc2ce84d50d9d09fe1288b3105ea09c4400876f0fd2082a0dac193027203e400a80170186071c047800d05aa1b9c0da829f06960d4c912827f13b60aec15a89e113c647a4172921a84ff0d4c1a582c124420b9458f41b584fe06d4917523385a62792917c00d1f19243e0a988530f6b22bc3da41b58026005407c81b503260064006800f038e031400b82d5121e279c4ed9237245e0d241a683510dce05cc09c81d513ba0b9c17d89e501de48cc90c5237802600540da8019002e05cc05d808f001e03b44f389db02e60754046813904ee03bc8e2838124330b4c85e490f82e603e4902859f0b52146c28f8521243203d45ba834916de243c3738279070e1cb45bb867d21b148d628284a6a46712ec1c084bf13d2156c0c087c30ee2212420685fb0e6227dc2fe89f308e6175433542d5801a09fc16a8f8ca46317d4312522f82e603b2916c5d70dc948ae4fb867f13e948a62fa8622a43305cc07c9205243213e428d851f0a4214545988b7116de2dd417d85570e9606043df87c10eda1dbc434885d23f212828f4c2f723d148760e692050b520d9a89cc18104e21f0445d8800a13b19cc2de41b58272023c0e4921d03690b560c9813901f2005400b80c3038e023c00682d5053e0d2c1a9922505be486c178922113b60aec15a89e123d2278a16ac2d504fe05cc0c9813901f2006400a80170186071c05d808f001e00340099139069e48a490e89db13ce03bc076868f0a2e075404685670702130433b909ca43b04e490e52298b7605cc902859f0b4e146c28f81b701ea2c845b783870aae07540468b3105f648a289cc173027203e4912922b13b6279c07780ed0d1e145c0ea808d0ace0e0423684c107ba19d433b84870bae0a5c89c89ef13ea1aa44f1522b8b7605cc90292190b3e169c28d851f011a2cc45b7838705f6155c914c41d030217ec3e2820f0ee61fb2913c2bb01d94886178829f057a0b0415b8b1b163a47a612e831523d209b2309c6130b7948660e692050b52146c28f80f516424266183825106cd0b5613f817300320054007801305aa48640b980bb010a00240468173032604e407c808f241248840a19099243a489c07492050a2a123c2cf851f0a862dca84cc139244a482409c9099244f03bc4f3838120f548960e481b4a44303e49048277032604e404791c5243a03e490482772441488e1c083dca443426407789e513ce159c173846d0702107490fc5f50b79426607492050a2a123c2cf851f0a860e1c5b88b6f16e611ec84c521d869e023c0db4a2194a6025451051c585be47140da89e5240e2d5a90dcb1f05822792907c7c5068e1dcc40951c5839207344f242d5842a09fc0b981930032005400b808f001e004c16a800900f6486407c813902e647140a1920903aa41ec1c484bb01d212cc2a18a0e85ab084410a8173032604e407c8019002a005c04780132432)) (q (ReplayFast.packedGroup 6 0xcb46438a3683c30a040f080931485211612f8bef036a003c00688451f092fe60478056908b03bc05d884520b52fbe12f80ec96ef193c31c4b6d8202290a1cec25f02b2006400a808f073a279c0488a23167b092c117439d84be05640da8015001e0034009839d01d92afe2338bfb0b610e7607c80bb01de0e746e18dc504ee0d9c7c3824b1f060a4c1408a1f93c6024450f439d957e07541ce808c957f38cc422c1d5070202321cec51708da0e041ee8e3104ee07f41b342d7842a0d9a12fc159036a03e400c808f001e003400992050b3e169c28d851f0a42145412f82d7073a2db459e439d957e0ca419681690d820024029839d070e3ec47dd8fb9050a135c2188cae85af023c16b8009070e41b456b9073167a211256bc48d091e19dc2a342d781f202ec16b4845957e0e7419690710d82134483a82851945097e00980f9240a145428f851b0b52169c0e68159036a006400b80bb011e003c006884501ea42645df8ad704962afc5b58169058e097c5b6c36b0891097e133800f001a0e1c7d8825f1f212b5e902851b15ad2116902851f0a3602ec0478b6d01ea211455f42d7a4120b5c0ea808496db481428a851f0a3616a42d381cd01ea426416b808516d7002459ec3a108912b5e90e827701e92afe55f809501262cf255fcb6d012230f2422c24b04ee487216bcf8904fb0da41c3415981f2023c0e48abf02b1082e39f81b7a4a60d1a0acc20b039203e400a8017011e09f40ac88f5036e0554005415984fa2fe4198832f06560d44189820b039203e400c8015018603140e3808f001e003416b81b702aa05645108a6914a2288c51f8a3714c21d1c3798577030e21142d88ad714ca1a9c152873f11ba1ddc405834705de285a56bc5190a2629742b98a5e908b15dc3a3846908ca298c52c862f0a9a1d0446e8777108a10343008a1783aa285a510c4671427484422446f5a3d241d216bc01504162fe419881c701860cac510832f16ee48dc3a3831516d6006491e8013069a09f41a881c901f2023c007800d036e055416b85110a3a48ec36081831f590b5e91b8b7705ae1bd46418a1308da1a9c4e24a1397de1af24e2c0eb03063eec402c36907111bd60c385b085af175c103427d97f20cc4197832b06a20c4c10581c9036a006400a80170186071c00686f5140a270450a8a03140227f43a382f1012a05e450487bd0f7e119c3bb876d100a20341a382a504fa284416b851d0de61bb42d88a0f0ac6284a37acbf9065e0cac1a8834d06920c4c10581c9032206d407c8019002a030c0e3808f001a2b5c64389c50dea06da4e2c331065e0cac1a883131389321e4e58a6914a228fc3a382f102f21ef43df87770eda20144068347054a09f453282d70dce1bcc3768a6114ce1a4c2b1872c8deb1bd428b80ee8deb119c00985b1190e1bd2650c66d0d79321e23382070892175c1cc86c08deb321c2338015002e003c006801300a6081c22483bd1f761bd47c84c8782de157c07749c5838e2ddc91e9237144227143a382f102f21efc3b6880d068e0a94641851d04f248b2641ca77012a28ba51bca3714d12fee1dd844897f3072407c808f03792fde1b583da97df16ec0054bbf80a60212346c5d7245a1b8c34686c2964719cc35d4b178e8e1d2c5484af38eea21ca56bc20b01d928de3a38a3f146e0c54528420b839206d407c8019002e030c06281c7011e003c006801304162afe1a581bc8fdb18a411a479fa3461e7a3afc76f11711bfe0bd83338b3a1efc46988688417072407c920509f2146c28f85210a2a06dc0de831306560cbc105815901ca1bfc3ad83330e8e1d2c68f43338ebe152c1998c8504da328a3afcc8704da32923adcd0b190632843a5826c8dff333c3a58cc9199633342b9c54b0665082e189820b177e2f3c5dd8ab905e21d2c1528341a41e05e2105c0f506260d0456b8af515e62b7c3a382a503aa2afc1778347041620342b8c8d30fcd0d061a081790f7e1f043e1876d0ede1dc4434885d0fd607542b885570942082c5fc8bfb0e9647e22b8c20b17ed0d0617882fb03aa2fba199c57324c506d60e380c50186005c00a8193036a0ccc04780f902720d2c912834113b60b0c4fa82bb13c20ad44f1874b062a486c1a982de862b0c54136434186a60a7c09c800f00020af416082b7058a2a5458e8b1b165a039c59386810a0a0a2417a82ed162e053425287b316461d6c2a9879f05aa0412144c74b04e21ffc3b6880d116e0d1c14486ce86670ccc8e28351069a0d240c980150026003400781c7018a030c00b8019027206d45989241137e072c4f389db01d627b40ea89dd0ebe27a437f82fd068227dc2b8818e8dff154c92a89f308e6175433585fb0fd90d063af8013001a003c00a8019038e031406180170272064c0da8b31248226fc4ed833303aa063407589ed13d2154c4ee800106820bbc17e89e5029a27dc3d989f90eb61e7c082857d24c627c437f85468ebf064c00a8013001a003c0e380c50186005c00c8139036a2cc492089bf238a0d240e588f324ad12960e5856f0106063a199c013001a003c0e380c50186005c00a80190272064c0da8b31248227840ee91c50692064c00a8013001a003c0e380c50186005c00c8139036a2cc492089bf0396496c4f68333031e15242b2856f0ae227c44f489f70ebe1d24341925d0dde) (q (ReplayFast.packedGroup 6 0x154c316859d0e8628d692888668fd323cc0e3808f19461fa42cf85110a3a145c4f789f513da1d2c2b989f1143b002c0ae81e08fd3119c16b89ef143a27d43a580eb13da15cc4f882a10fd228960ea89dc943b119c3a8922d0d2a0a8434989ed13e227dc3a4857293831b0458e42eb93ea1d2c23382a113e215cc07589ec8543072c58d427f88ce072c3a885d7245a1a541ee83890ade16c2105c013001a003c06280c3002e005400c815902f206140da81c7011e09fc0cf81a10126287410584f90b52144428e8517146a23e455f824b039628945238a8314fa0a843a58681062a0a2452a82eb1381289612581cb0202292c522874b05562934340857306ce0b545248553194a290247cca71157e2db2105c24b01f223e451c8467144a28cc55f820a94670e645198b3186da13c2105c1cb0416291c541874b062a2954182832906ce1b0454286a71639082e0808a4b149a082c52786c10d4a2c767208a3d8306379a105c1cb06ce0ca45278a3d0d4a082c5248b1b8aca16c2526c2ab0e960bac1888347149a203433f8a3b8eda1ffc1384a2588ce175c5fb8a249473092c0e58abf14860a8451c8b1b14ee1d2c18a8a53060a0d9c3a78b4514f128e61948a7b2496294a47cc0f911f228e45198a359476040451a8abf865a2cf2519c467073213c427a844d0cea19042de4a2584961d442eb922d16361d6c371866d065a1b0a50ec091039603e40e3808f194628742338a3309f2167c2d485110a3a145c5158a2f14520aac34082d50aa62894509cabf083e01e45094a3388ce02440cf81c7011e28cc517874b05560b5c5158b1d16621d3c5188b4585f2490a598c1cb0b612c762b2856b145a15cc5144ab98c9e1b42105c2ab0e96082a16bc46705ad28ce233809111ee06840cf81cb038e023c3a885d7245a1d6c37183dd0cf628ac3518c83145a28cc3a3857314521a4455c8a3084ff004c006800f018a030c00b8015003205640bc8185038e023c4f0827f24b22cf258dc1cb0ea2212c1b3427f81f2071c651827f24192ae617c854f0dd62ad639f872111ba237c467427fa49a09fa510c4a513d109fe4f0924711e61d6c13f420b85da1bcc105475b88ce072c1cc85b107b215ac2a4c56f071109fe4f081cb248e09fc4fa82ab08ce27bc27f834113da1a0416a85490b610d0623381cb0ad616c213fc4670a3a175c91683dd04db12fc079418581f2071c902920701ca039c27c859f0b4e148428a81850122067c13f824b0eb624641a0826d05420aac6534919865a0a4a136c341123209b43a58d0f0202329a3adc30506524872136c26d0eb60bb465386812441246664c810119950d0663d8101190909fe0e38c3f1882246460f8c470d020aac3a582d50ae6154c6218c3b03c2060c1c3841e83c32b5c2a1418581f2481428a852101ce0394903817316e22dbc5988b4516ea1a040c282ab0e9609fc2b9921d16e60c4c0af8b5705da48820bcc17906b60d2c0ac81b5002a005c061808f001a07841a089db012208bc4fe4a158e8e28521a0c29f011e0af415b82c50682280e1ad834b045d0d060e383410122067c5d38ab514062ed21a0ca9516362cb458e8b1905ee1d2c18d834094070bdc3a583408dff025404989de83c305e4160922682f305640da80f90032005400b80c5038e003400981e102f228145908ab9240a068427c851b0a422f2c5e785570e961bfa0bcc1e102b206d407c8015002e030c06281c70176023c007800d0026481c4ed8091033e068404989fd02f228224e0c32906cd05ee33785bc82f3119c07c92071382276c0bc80ed01de3324503855b02f61f0c3b88849081a17ec13b81d913f7092410d417981f2481c4fd817900a6288407749fb88ce0cb45008101141a0b5e1cc844882f303e490389c101da2fbc50182f102f21efc3e1876d0ee2203443487eb01f2481c4e080ed17de280c178846701de28844fd824905ae01ec64384bf140e1d143a88e3f0ab60d1c50886cd0b3927ee4fd808d041e0e042b385fb0839321e233824905ae0c1c03d83670966281c2248e351b0a156c1cc91f914192fbe18082de9443145c2339211010e097e1c083d883c305640da8019002a030c0e3808f001a097c0f089e70122067c51180ed167a0d241a88329065a321a1cec053001507865f78351069e0e7412f815901f2006400a800f001a004c07785171442014c657832902da157c0f08dc388ce16c20f0c25f073a03bc0ac8bef002600340078015003203e45108053195e0ca40b6832d043a0d441a7834d002e370c7d881e11f21370e2af85170b620f2c1034caf8a2e0d441a780f91946119c657816d0abe16c2657c351069e023c1938a1f1c623ec41408f909443023c0b483291442328e6518bfa99070da46418abe97df2fbc1ce825f02b2006400a808f001e00340098b3d017603bc65780f9011e328c5fd8e3304ee370a719c36306c2119c28b808f03fa0f74718c4bb157d370e6e18dd39ba637541b34dc388ce1124685c3bd040d33261c08567083d32be0ea8bbe994b119c1a8834f0ac216c422483c5040d19ae3a9866a99470254049920c9907157c2b08388942711b45094a3786520cb451b4bfb93d602445134845901a0d1a16bce331f1238c416b439d84be05640da8019002a030c0e3800d073a0c4c1a48351108a279c0488a230652) (ReplayFast.packedGroup 6 0x16a42d184c107ba00d407942d18ea61fac2fd89250e9e187c1fd88f70b7a1d4466287531986170465485c3177a16b42df85a907ba00d4527850d056200cc4d28463048e071c009867b0e9e331c3a285a306ca0d64265868f18fa0be409487a90f561db43b787ff11a21e54407826f0e4a1c7c06783470aba153c02c82d115ba330464f815f031d132e3a88cc50a1a0ac43a98cc308c6091c0e3867b0b821d3c6638745196e155409487a90f561ebc3b6876f0ee6216c3ca886b117e129c25180cf0b3a1b3c008837b09961ac440c88c3115523de3a9874f0fd6187c3108cc30ea233142e08ca90b862ef41c081d50d41222678085311dc51fae2fd8751198a1d3c66387450fd631f40ee867f05f20aac30a8271195a20042ac876f11aa1c923f5c8890fd61d44662875319861d3c66385ad1d3e19f465b88f71992189c0ea8bbd0bb623e62e18e8a91ef1d446628753198632a42ec88f58b823a2a444c5b70ea21d3c13c869a90ab19fc74f47eb80b217ec3a88cc50ea6330c3a78cc704322fb40ee824105fa083c3f587710f863a7c33e8cb701d203ac5278add038a1fa62ae81808fb716d440c88c310e90bd633b82f48ef301341fa475b8ea61d4469985fd1add1bd602a81708d1b1d4c3a785f30c3d154e2418549800e2154448876087471f441a0c8c30ef10bd63a787050a7e21e2175c7db23b20e5216ac4e904150ade02a800a854315940ae818e853f174c372427f84fe0bcc1778ac684ff2af417e8aec84bf13fc3a582a506361aa41a386d10ebe203a105c36b074506d6236825e830b0ccc0c0417986a206ea0acc019002a005c06180c5038e023c007801302b205e40e58185053e0d7c0da827f13b628140498a09142a119c1058a0b05d613e42cf85110a3a2834508810114020acc4ff868105aa154c5098a0684ff09fc0478a028513056c005427f856a06d404786ff143e2fec13f80910202288c16b8a2a84ff06d437f8bfb056a287c16182bb06be0d4c14f81c713ce27844fa874b062a486c13f89ed0a0a1a0414482f513ba0a8428889ef0ae60b544f8855302be2882150c46711e61d6c15089ef0ae627c213fc6ff17f6082e233835f039615ac28b85b0836b0d7c04782c1056e0b1450181b5164202445d541b5836a071c28f80e7041602445d48917020209fc5d7420b88ce0a844858b2d164e2cac13f874b0ae62ca20dac1b50122024c5d641b596320254592418582f2056407c8019002a005c06180c5038e003c0098185036a276c5028091033e068404989fd1412082c1a087450e9e1d444448a1101d61fa4505434191ea28540758a0b05d6167c2888a0d0ae62874507420b81f227fc10587450e9e1d4444492451421082e50280f9142a082c1758511141a040448c8a0085d7282c23388f5054209fc50785731419082e5028517041509fe23381cb073216c42a483d884170d0450241b581f24814903851516422f340488101175624645dd418582f2072c0ac81b50032005400b80c3018a071c047800f001a004c0c2820b11fa279c048819f0342024c5118a5b049609fc18486f506ce1a34194832d09f229a45288a3f0202297c287851314ba29943538a4d14c20bac46ec15d00150bae28782ea8deb1d143a7875114ce299407587e914b91a36184824b03960d9c194832d147e29440e588fd01d6297417581870b6211a42328a6314b2285c177925485d70e1c8368281209109fe51b8b3c8417004c006800f018a030c00b8015003205640bc8185039606d407c81c7011e082c184827f033e068404982eb09f2167c2d485110a3a145c346824b11f20d9c194832d0d82237447b8901148e2a1452a923b149a2a0465286f491ef0cb43608b17049604044e088fb149e292c65286a50deb27140f0468d8122071c47b8a2b145e28a43a58573143a28b2175c0930342067c07c81c7011e0bac34687450e9e1d4407586f5146629dc53c8a6f0fd314143f446f5957e1d4436086f5148e2a1491d8b1c8deb1d442d18101149e292c3528a3d0de92376522810114f91a361258309039603e41b38329065a1a3458b89e3146629ec5298a4314ee1a9c15280eb14de14145268a730aca16c4236847314d629d42a9859d10ce21a443587770eda1dbc46e884711721d0c55c840c93c70c240e5824b06ce03e4194832d0d1a2c5c47c8467054203ac4e08a4715062a1452a8a7d1502141491d8a4c93830404522857314911a362eb922d0d2a1a34371867b0d2628cc3518a7914f6294c537874914710bae0d0809101f2071c0478ca305ae28ac0758a2909f60bac3a2874f0ea228c451787e98cfa15542ce9261094d0bae23382a1145a15cc3a4874b146228bc349922c84ff071c04788f30fd22afc4f1827f0b3e144428e851713de27d44f6874b0d5215cc36089f103c2057490181831f7509fe4798abf13c627a44f58a3313de09fc4fa86a913820bac4f749e9957e278c4f487450e9e1d443a989f913ee27d44f98581063e0a94353862d0e8623743bb880b068e0bf451249e9957e278c125830903960d9c189832913f227942c08a4113ea1a9c07589ed0a0a27a45268b1b13e129363a3854b0de628d62ce8a350e7d29063a385d7245a1a54371867b0d2627b435189f714730bcc376855515691bd618481cb0dea063a4f4c5810e8e11b423989e913e6)))) (q (q (ReplayFast.packedGroup 6 0x16a43f583db0b7e24641b7875319861d5c656845b0e9e331c2fe8559124a1d141b283631246016420688470eda225c32d8247134a45ac07047eb8fd6248e3ab8cad0766004c2d6836506c6248a48cc757195a0ecc00985ad06ca0d8c48c892381c627a44d249198766004c2d485ad07b21fae48c875319861d3c6638757195a17f41d9801305a216b41b2836300a601440bc8e3b01c238045aa89a50326024c7108cb3073204723abc3b300260b443a8874f0b5a16a43f589eb1e061d5c2df83dd0702206613c86a08eaf1fac16889eb1e060fec77a89ed07660e9416889230ea21d3c2d486a10d32099c33686711e0a3b9475b82610fe61d5c40c89ef1d920ef476d84ef099e32ea4f7c00f06f527b616885ad0b4645c24f5c2d10ea233143a78cc70b5a168c33e9171196d2466492800a90631d3c66382ff0aba1d4c6618463048e071c3a88cc50e8a0d9436988b711721db43b787bf0f2a21ac0bf80cb0b3a04e40cd808f02f22d523f5c74f198e1d4c66185ff17da10ce168892506c60d644f1821a87670b443a88cc50ea6330c3a78cc70b5a16a41d985bf0b862ef42198daf07ba17fc2fe8bed195a07541c08c7d0d4219fc6db44338ea6330c3a88cc50766170c5de85bf05a21d3c66387451062246401a8033149e26940e2850d08c61fac65685590bfa27a402c80cf0f261e543cb87990eda1dbc3b88773108e1eac436889f081a049c2ce865706de10cc659914519761b0426a8f0493d31d4c661874f198e17f4168836306b23784031821b17d91fae3a98cc30ea233141d985c3177a00cc4d28035149e246441882d10b5a168c21187531986118c3a88cc50a1a071402c8655819e166e3ca876f0f5604a20d1c0f90e9e331c3a2836506a2157417f859d02fe0d1c0d1813903722d521d9c2d10ea6330c3a78cc70b5a168c32a85ff0bfa2fb465689e90fd6166c21380590102020c4d28add038e091c2ae82ff07661e4c3b687bf030127a63a98cc30e9e331c2ff8bed0ea2331415782ab177a075463e49e380f6002a3f5c751198a32dc3a78cc70cfa1d4c66186550bfe2fb43f58dad1b6e1a844edc1d50bb51fae3a88cc5196e14143a78cc70cfa1d1436988bd0ee21f8445c876f0f2a1d4c66186550bfa32b42ff8bed05a216b42d188310766109c1e98ef903f21a840ea8bbc8767016404089a5038e0eca32ac2d10ea233143a98cc30e9e331c3a28daf1dea0f241e988310caa22643b788b912321fac65b867d0a0a1b4a3f5c751198a0b446d789191dea0f241e98753198620c432a88990ede1f7c3f5850d149e00d40fc8bbc938b45d44124919855e0ac45de8035149d1fae1688daf1dea0f241e98753198620c432a88990ede22e43d58d890ea233143a78cc70e8a1b4c368867f0fd631f409389c48cab0b443a98cc30e8a16b42d1865b0caa116c22a84630c5232b465989a5084e03442264831848a091c5de803313491fae07c86a305a216a477a83c91db613d426b8cba8b370b443a98cc30e9e331c1c08cad0bfa36bc1e98ef48767118c06742d185a21fac2fd8751198a1d4c661874f198e1d142d485a30c42187c2cd83b30b1a164c27f85050a12143465d8cb71952293c1c084c10cf6039c0748add0d360bfc336872509e62344095876d1216225c4d282470cb50ece2cd87530e9e1fac30f82d10bf61d446628cc70e8a16a42d189190cf619f433f8cb718fa130407480eb06de0e045278add195207142ae82ff07661db43df88d102fa1c8c09c85430a6e33021d9c7531986117c3a88cc5056207143a285a90f5220c445b812507661b4407c84d70d4613cc65d491985a217ec3a88cc50ea6330c3a78cc70e8a16b41b2836312322b740e1855d05fe245c3928343055e0ac446888d9177a293c3b68773112e1f1432d818108be118c02c8ca9134a00d407149198ea61d3c3f5861f0c420b442fd8751198a330c3a289190da622dc45c88bf0eda1dbc3b988d111321ebc4ed8a4f038a04a4009890b134a277612384630cb5276e3a78cc70e8a039c0728cb718fa15544e0c2f90e49246615882ab149e039463e491785fe1574369872511fb22dc455c8d311a1166e3a88cc511562ef415784790ea61d3c3f5861f0c420b44663874511fa32dc48b89190da619fc63e859b1382242c4d2801f138b03a4527490b8b5a0d941b1890a93831d4c3a885db1b59166e3a98cc3048a1d4466282af05a217ec3a2801303f21f7c3f0876f0ee222643d6865b0b36117c2318129195226940188a4e92331d143a78cc70ea23314168847911562ef415788fd196e1fac49284ff1976121c2de49178ea6330c1228751198a0abc3a787eb0c3e188416885fb0e8a16b41b28363117222f43b7877111321f8432d81f908c6004c4d2890b8102038a47ec67d0a0a155436984a324be22da47dc7510ea6176a47bc67123152086432882091571d4c3a787eb0c421d446628cc7124a23ec45542d18fd6249416888f711f719c42de48ab83aa22aa47bc751198a1d3c3a98cc30b862ef43f5862103aa1d44662874f198e22ae42a8c7c8d1f22ec46a44cb8eea1ec2168c2d10ea6330c3a88cc50b8232a42e18bbd0fd617ec3a78cc70e8a188430f81d518fa19fc17c84cb06de0e0465b85050aaa1c9446a876f10ba129a265c751198a1d4c66185c11952170c5de85bf0b5a) (q (ReplayFast.packedGroup 6 0x16b42ba85791a9e2e8c22480ab001512862aa87510e8a168c2b98d770a86151c23c86e709421c8c347885c8ae712543a8874506ca0d442b985791ad62e8c0dc8a0f821e03ba22ac45508c6353c4dd8447089202a4506c5f30c8910ae2aa87510e8a168c434876d10b62344250872308f21b9c2a085311aed0bf63a8835905fe0bcc17e8b1319f2306c14484a4867f0da424a8387074a282c20c836f07f615543a8874f0e8a19f428284a710b621743b6876f10d22354392871d067e20643a28edf1bca01242f8842b085b47741fa442b885610b42ce4a0b892a2014418874f0ea6189c10787510b5a1a342238e9f0cfa1a0c6a78c95141a282c760842f1d9528363a9875113b5282e3a885ad0b520dbc1b883d71a3d282609485e3030122b646288ac940f0b4c8c4426183a61d443a7866d0d761af434d84c304f6099c23f91a904c11d863b08006940b014c0bc4a038ea20d7c1a88293052a19b427686ba93ff07448cc49fd82560462418c8310fd30da43f449239db63b942678f0490631d443a7835f06a220c44fe89ff04f21a6c3368ecf052a226472748f98ea61d3c47c89231afd27fe10784031d2127f61078eb708063aaa469ceb71e0a0d7c1a888d293e709e40ed49ed8b8e2f7a418c279106127ae2018ece93d3170c5e949af8ea21d3c07380e50d4126963548d66924b1d443a78d810d5235b2491c601183923e63a988f892331d4c3a885e11afa2a345ef8d1b0b8e008c6d6490b9d7a465473248f98bfa180c60b48978ea61d442d685a907b217623f4c4bf07111f9e1e983848eaf1dd43cd44d9832637fa1c7c38f05a345942da420f8ea234fc3a98d3b041e2f542e18e8b0ea21d4c2ed820f85a201643a88d3f0e9e35043a98d3b0e8a1d5c681850908be17041078c0503aa322433f8918841f09042ff82fd041e196c26c87e68eaf0b4402c874f1a821d4c69d8757002600cc4d781c7048e118c06787930eda1f9c3f48c8903aa30142ff82fd041d1fa63ab803514da00cc4d787511a7e1d3c6a0867f112d1d5e16887511a7e1d3c6a087570cfe19f46448d2b03aa03ac2d6836506c60234045805101c11d5e16880590ea234fc3a78d410b5a0d941b187e9135e0384028875715fe022c2ae82ff03aa32241558833838644e23abc2d110661d3c6a087531a7601f43ab47e990661d3c6a087531a761fa40ea8c050bfe09e478147e98ea634ec2318247038e0b4402c87511a7e1d3c6a0874519120be4155889714da09c43ff88010eda1dbc3c9880d0f82032c1a388f90fd22bfa47cc08f0ea21d3c1b2818301ce05e43508b83033238fa44bc7511a7e1434155874f1a820be43a98d3b08c6091c0e382d100b21d141b2835104e21ffc3b687930f5220340658125068e023c07c819f037a2e0a168c83306c60d6410d82d090eb143409442d185a21d4c69d88330e9e35043abcc050bfe47bc78142d18ea234fc3a98d3b10ea170468185c317aa225c4d788330e9e350433f867d191234ac0ea8c0505a21d5a44bc5ad06ca0d8c01980e290eb20cc3a88d3f0e9e35043a98d3b10ea322447c890b03aa225c6028aff0bfe3c0c075867d1a55242e419836306b2086c0ec48f990ea09e4644489790ea322444b88330e9e35043a98d3b0b5a0d941b181d50406301407182d1135d21d641987511a7e1d3c6a0835f06a2099c33f88751e061a6c75b866d1e0a234e45c8e5a90eb1d3c6a088330ea634ec1b1835910e922e614a88998506068a44bc35910660d8c3a98d3b0e9e350477a88758bfe086c602485590ea16d2423c5b522ae0fd2419c7511a7e1d4c69d874f0c4e20cc0ea85db11f22f52419c74f0ea234fc6a08c8910aa20c63a987510e9e1a6c2db861e8eaf03ac57f45e38f7e234c3d444338432189a1d9c77111350b460b982090bfe017c0468de083471d4c3a8874f0e8a331c6618cc5076632a422f85090b8222e452781c5056210cc5f682410bfe196c44c876f0f5604a40d180591172293c1d98ca90b5a0d941b180130042038c4d241a38ea6330c1d98ca908be1d4466285c10e9e331c2198bed0bfe1d14120865b11361dc4436881111321dbc3d588970eda1efc42382d11e0619fc63e88b9149e0ac40e287570a1203ac09281a315b910ce3a98cc30ea233141d98ca90b820b443a78cc7106219fc63e8433195a17f477a87530ea207542f148318ea2331445c8a4f0562211c3a98cc3076632a42e0850908be0b443a78cc70e8a16b42d18f030da617f445e8cad0ee220cc48583b710620dbc213490b9172293c1d98ca90026008448589a491731d5c3a98cc30ea233141d98ca90b8214243a78cc70e8a22e40748c7d12330be415586d3147622da45cc7570ea233143a78cc70cfe2462423c7530ea20ecc2ec8846906301643a98cc30ea233141d98ca90b82142422f874505621b4c45c876f106207143ca8add00fa269412380ce906301643a98cc30ea233141d98ca90b8214243a78cc70e8a245c41885fd134a020465648478cf61d5c3a98cc30ea233141d98ca90b821424168874f198e16b42d18ef50bfe17f45f68cad108e109c02c80810106269456e883105620aac527891981d231f2423c4bf0eaf0ecc4928387196e168c2d682d10e9e331c3a98cc3076632a43ab841d19591fae3a987510bb11d5e2fe83711d910ece2d683b30026) (ReplayFast.packedGroup 6 0x15743a287210e4a17ec37387530b5a0d8c1b2817901c626dc3a78d7f05fe15740e185a30ae605f40308139041e109c25f84b30a8a3bac29a8d72821b1d4c2d6836306ca05e407189b711a2216c3df874f1afe0bfc2ae81c30ea235f43a285a30cfa141439285fb0ae6129c030836f084e083a062c55d0181030e3a985ad06c60d940bc80e3136e02fc3b687bf0e9e35fc17f855d0386168c0618381041e01840bf8dc9027221e46f5854712c1030e3a985ad06c60d940bc80e3136e02fc3b688d10f7e1d3c6bf82ff0aba1d446be87450b46176c060805f00c2305c10781d5084e324c2fd82408183070c0c040bf8ea6070c3a88d7d0f5202fc546850d0562049205fc753017e324c45b87511afa1d3c1af83510182225c0748e231ab2141406182a503460a5c336869881870d7c44b8e2306a21d443a98d7d0e8a1b3c3518297034623dc4d240c182f21d4c2d6836506c603044db812b01c503063a887531afa14bc6b384ff10d21f2c3a78d7f0aba070c0bc874501860cdc15281a3021a04ac5cf857f0b3a06ac06280c11b2d030e45b8753017e324c3a88d7d0a5e359c27f80c310d220343e5874f1afe0bfc2ae81c302f21d141ac8351068e225c09586cf0d52068c0868b9f0afe0c5c2ce8cf505be04e441981a5018a365a061c753018514be3a980bf192620343a78d7f05fe070c0bc87511afa1d142d6836506c6043c0888b9f03460a9418e83470256038c4db80c3848608fc5ef81d5182d02fe40687cb0f521d3c3a98d7f05fe070c0bc87511afa1d142d6836506c619fc1558a25151a14bc2c484ff0a0a14246b38d591a3628a40878111173e068c18e83470356023c06f89b7017e030a514c1791452388a05fc7530b520d7c19c8243017e2f7c0d58035173e043c90240c38ea61d446be852f0a12346c27f8d670b121ea45128a8d055620343e5874f1afe0bfc0e181790e8a37040878111173e068c18e83470356090c0618bdf006a365a419c8690f961d3c3a98d7f0aba070c0bc87511afa1d142d6836506c61aa40d1810d173e15fc2ce81a5011e030406f89b68a5f1d443a98d7d05561d3c6bf867f0e8a22dc36987a9144a2a3443488330e9e1d4c6bf87511afa19fc13381790a5e388c3508a299062282e25f85028a5f16fc3a887531afa0aac3a78d7f0cfe099c17f855d038605cc0bc87450b5a168c1b283630256038c4db8061041e28a468d84610b3a03d41388503100212cc3b787c111aa05f439081390a5e282a514c5ad0b520f741c080f490671d443a98d7d05561d3c6bf867f05fe15744194a258556070c2868124944707142ae8572944304ec67a47e18f5a22743f04a09838a282250fc751194126963a887531afa16a471284f3134928763a8874f096219c434c4a17868e049c4078a1591761eaa509c95b001528464078346940b0d940288a0482f31d4c4ad81790015282e37385451ae505e63a9874f06ca0d8c1a8805100a6282c117817918e62e7c04889b700ea01cc107862711f23a42505c74f0ea635fc2d1835906a201440298ded10f20b942a38e0919ea27b63778d7293d31d4c2d684490c9119560e2865493831eac45d8794937735640758c9292c314dc6b948978e9e1d4c6bf87511afa19f433f8d5901d2324a401c8df10050cce199817e8f9304a445f87bd90e21eba3bbce771cfe0ea4745468f8be6190a2b9c2ff0301090633f89c0834f1d443a785ad0b5212540d382410cfa1a3c1ec8e9f0d421a6444b85750cda19c40ea84ef0ae63b5c7638dad1dfa3b8c1d584cf1a251a3e120867d034e282c24a85ad0b521a3c1eb8e9f0ea21d3c350857503aa16b42d1803b23c2034420f47718ee607143d781288d1f1d4c3a882030bb515d63a987510e9e1a642db86208ae71d4c2b985c113d915ce3a989e91a35140e2d684a18b46107a215c59d067f1eac45d886a85fb1254077424185fa1d444b081a7141615542d685a306ca0cfc58982ff001609045d1841f00f601d45df805102f109062d685a30856004c20f87510ea635f402c807b00ea060460d89bb0f86090423180cf08ab1dc43cb442b8ea21d4c6be87450b5a16a42d183d91a3e140c22f841f00b201440c284490b06353a19fc75112c216b42d1800b00f2107a17ec751038607145898a91135e03946c586831929069e50584950ea216b41b2836306d210641c3833f034e07140e38a91137600c407141a78ea20cfc1b48495070e282c20c85550b5a16a41b2835f06b20bf42c4859309f6141c6b58a91085604e40d384f509e2481433a80310922002c4dd85750542059c02a8ba3162633e4224831705fe05f46a787bd01261ddc3e481a8834f1d443a98d7d0e8a16b42d4836506c603e40958111021e038c1ed81a3174626ec2df831d034d10ae19f875105fa13ec6b585071522164c2c48369092a0e1c50584190b460d941ac818f162610ac2a185470916487a215c7510b5235dc21584f509e219d4248442b8ea21d4c6be87450b5a16a41b2836301f204ac088810f01c60f6c0d18ba3137616fc18e813d034f091c32d81a7112a237c3e442fd8ea20cfc3a98d7d14160dbc1b485550e8a16b417e842b094211542ce44a194160da41b7833f05fa10642d1836506b2162c2b9818f094115ce3a885ad0ae635dc2ba8ba30b06353c15b84488aeb058c00545738ea2))) (q (ReplayFast.packedGroup 6 0x17823e5c74f12c61f2603a800a8b27004c3a787511b0202fc1b285ad06c6164c2c7846308b626f46a080df006600c4040807f00b22f845498c1d162a0abc2f0c2fb1411091605f874f048a091c5f08033137910de3a785e1086e1f2a3d8c5ad06c60d4444b44378fd61d3c3a88d810e8a0ac469085090026178407c81c5024e02fc22f87b1102e20dc1da88730b5a37fc3e4859d086e11246a847c9817e1d3c690845f00261d446c0850901f2071415881270f62205c41b83b7023e258c1b285ad06c600e400580df00ea10046a045e18e9e3484009836506a206f45d285e115261fac3e48e1e8bc31d3c1a88365037a2e943a9875110b6178401789bd1be61d3c1b1835111a302441178c7890b71d3c2d68dff10b63b5a3e4c1c10e9e1d446c08509017e17043a285a9056203f46b684f50d461f243684897889a08dc04a485d846e31e242dc4490862354204ac74f1aa202fc63c86310e9e35443a98c790c920254701483390e21e62418c24708c6032a40cc7510d75203633686ba89b31d3c502805300a22e9426c8e389003150c71c85331af11ffe15782b117c200d454947cf91ea34823e5c12b1525031e8f780c7106201ec3e2c74f12c6002a3bac55d0ae61dd439240f78ea61d3c07b820e8f7f0dac1df83848eeb23643b9c8710f891dbe33685bc834f069c5868aef02922aca0d3c1a716d204f4678476d8702109a367c36b0ce2456a2a2ce2f1d520b4c73741a58e9e0692297c74f0b46151c2a185f50cee1c1a281c7750f9d13561b585ad0b460d941b18423041e05f447c80e3014a37841cf8405077e3b220bec7530e9e083c31388f902f90a1e143865a870f02fc3a88cf90b862f120d3c14302762e620bec36306b2378410d817d1306019c4ce417d80c2018c56441799cb23bf41418eb4818f1d443a785ad0b4620c420f84bf103102fe3a985ad0b460d941b1835912b605e405f8b11031e031c0be89af1062069c00580550a06037c152c3bf0071069e0bc85a30ea605f4418874f1afe16b40868503084612fc0d38d5882fb0d640bc85a306ca1d4c05f8b1102fa063c3a78d7f12b6002c144810d054233d47818d730dde3c4c0d2c5f50e15031e0be8179018e06946f240c7818e05e43a7875104f2282c35041a58ea616b41b1836502f2038c4db817d1b6e02f4702875306ca05e42d18359017e2c440c780551425031e3a985ad06c60d940bc80e3136e05f42d18359017e2c440c7895b1062031a0bec753017e2c443a78d7f0ea235f433e867f1375031e6db8de5017a0adc70240bf82f21d3c3a98d7f0ea235f42d6836506c60d7c1ac8351017e03e40be80e3243a26dc54680c7041e01846cb801f17be20c46f2867f1926075407bc62711f23782063c7510ea635f41b1835106b20d7c05f80f902fa487454682b10a1a16b41b2817901c626dc3a78d7f05fe1574063867d1ab20a946648d1b00420692063c0c70b5a05e43a9836306a20d641af80bf01f205f490e8a8d06ca038c4db81731b6e3794010801f00be346c5ef8c171992075407b40c78b5a05e42d1841f084617ec3a887531afa0d8c1a8835906be02fc07c817d243a2a34158850d06ca038c4db874f1afe0bfc2ae81c30e8a16a433d8a1d0e4a23443b68869116e1b3c35184f31ace134c26a8ddd1b52031c2ce417d8e9e1d4c6bf82ff0aba1d446be8013070e3564152817d151a14342a24505881237120d2c1c30a5d05f6152874f0ea635fc17f855d03861d446be80e9192605f43e0876f10020692152c0bf01f205e43a985ad0b460d941a8813903722e7c09d813d19ea35cc2a385430e061c041528a8d112e462c2598de51d9a107c202820e870f02fc07c874f0ea635fc17f855d0ea235f43a285a306ca0d4433e85050ee604e40dc8b9f027a35cc2a385430dce11e439088d50ede0e1a3b9c7510ea635f4282874f1afe19f417f855d038605e43a285ad0b4605f43e087c50ede1dcc42e88d9094e1c941b7841f041e20c42058de48a8b070c158852f8252178c0be44a386b20d44170438790ba128a152c75306a202fc07c836503722e7c4ad85a901fa03ec6b381a3090a13cc35c85bc81870bfc2ae872111fa1b3a05fc0bf0eda23443df874f0ea635fc17f855d0e8a030c2fd87230dce1d3c3a98d7f05fe15740e185a306b20d440be82e1027233d42a389ec8187030c05f876d10b61d3c3a98d7f0aba05e43a88d7d0b5a168c152842706de0e046ac867d24690a963a9874f1afe02fc3b6820f0f7e15740e1817906c60d642b980670436305a061c0bf0eda234442d874f0ea635fc17f855d02f2256c3a88d7d0e8a16b42d18d1b0a12030c6ac867d0e4a17ec1c38427041e0dc4253410d8bf616b42d1836306b2086c21188f9041d030e06180bf0eda1ffc3df874f0ea635fc17f855d038605e44ad87511afa16b41b2836306b20d442b9817d02720694649810d136e037c00580a305be28845cf410d8ea602ec02f810d182d069633f82ab04e104360ea804181d20102061c0bf0eda1efc3a787531afe15740e181790ea235f42d6836506c6038c4db810d1ab2069433f8c930ae6017c60b81d5018603a448c40c382f21d4c2d6836306ca038c4db874f1afe15740e180bf0eda1efc2b98061041e04346ac85a90186488a0d2c753017e1db40868d5911a21efc3a78d7f05fe) (q (ReplayFast.packedGroup 6 0x1d6c6ba485b8e9e083c66d86eb19a920de5f2862d17c520665f986ed182120066f584091e1118ce3198631017d1f964cf89ab013226323f0c1d123d91f3e3a98b8b170e18bc59f47cb9a6a34c42ff8c008f8b16d48b283928f5f083c3a9874f1a4618b45ff85ff1a4d01d650287530e9e31645c38d4d012226c403a80731a46180c60347ab987a34243178d048f33070c15681288f2f008411f805f0ca9196612980de8b3717bc31c83f51082224a2c9cc2d22fe318a297c47704b6038226cc4650891135623685610b6112863a6865888bf11d406f44378d2e15a439643898e9e0afc34986e086cb094c10d433f85fe1c8a175c5111b850abe30e83888303071c030855b030106d60e182fb00be060209bc67106da12d424840f7856214342ce833f0249035e06b81fb0075025607b809500a21f1207bc5a30b5a04dc20f80f682fb19cc38340f7812a1d3c4b183650b460d8c1ac8d4102fa086c60e80f700ce2c5415b818e82fb02fc3a78d4108b605f43a88d810bf606d44de82af0066080c3e742af826e1d3c3a88d81017e1d4c5f085db0b860baa0dac17d00260254047874f0ea2360405f8745038e091c06687990f2e21c444e889f0f5a27742e085c310b634820bec1370e9e1d446c080bf06ca16b42d4836306b2038c4de817d1a820abc10d81b507ba34842e082eb9d8e10146ef42af8e9e350460e806301ed06d62df874f02fa35042d6836306ca038c4de81c7026e025404780bf0e8a17ec4ee889f10e21e6441884051ced05f62d684a1026f1d3c2d180950f8a01541ac836500a2063c58a85ad06c61d443a98137055e038c4de80bf0386023c3a285bf02fa17ec4ee889f10e21e64418805f183a01846a080c70b520bac2ed81b503aa03d20bec5ad0b460d8c1ac821b084605f2175c7eb026d0abe1e985d8848b0bac0f34137826e1f120d2c1c7034904de09b8095011e1d3c3a88d81017e0d942d685a90b460d640288055031e2c540e18e8b0b82170c6908be107b600cc0098245006a26f45498463034b0ac4286859b019904de04a874f12c60d942d1836306b20d448b5800b00aa063c16f8cfb0a8a043410d84d4821b14bc0d240c78ea61d448d940958e9e1d446c08963017e0d942d685a306c6043407089bd055e025469087eb0b8237fc05e8ddf09b20e744008ee2812b025408f8137055e10dc063874f0ea236043a983a50b260ef42ed81eb0f5638146fb800f00561e0c404882306f60df41fd8681093e325c6fe81d509d2117c47c862711a51eae3a985930ea210dc2ed83bd074a025408f874f12c6002c15785ad06c60d9408680e1137a0d4405e87ab140a23445d247ab83d6031c3a787511b0237546f2800f00561e0c404882306f60df41fd868101ee075464b4593812a1d3c4b1800b055e16b41b18365021a03844de87511b0202fc2d4835f07ba081c5f081db03b2170c0748dff071202f403d8dde8aff38146ff86c71c0d02563a78a930e9e16b41b18365021a03844de81c7026e03e43a88d810a1a0ac409287af10e2227c157801f17c202fc23182470e8a0d7c1a882070b7e196431482370896025209bc2af0e9e16b41b18365021a03844de81c7086e0e2c2d4835f06a204dc0de8a93174a0084690857f073208bc04a457f8e9e1d446c0850d05620d7c1a88d6d01fa15fc09287a711be218426d86a3124a0a6c663445f8cea2062157cd9f021b1d3c3a88d81017e004c22f8245021a00cc0188be11526170c15787ff038a14343f08128821b117c2c982450026031c3a787511b0202fc3a2836306a226f40e387cb0b862f8401a8a930f563984158850d0252195470287af021a21c444f88370cad1eae3a7845f0ea2360405f87cb0b862f8401a8a93137a071c2c9824500261d141b183510d961b2409486550f5e1eac43888bb113e1e54066810d0cae18a411b8c79044a3922086c05902191f2e3a789bd038e117c2c9824500261d446c080bf0e8a1f2c31486591136228444e88170f5a1f943ff885b97c200d454982b110e91ffe15781f88f9710dc22f83c91dee37fc3a7836306a21ffc72c445f802610dc1c5874f0ea2360405f874506c60d44690845f0b8214241da883510e2227c3f58dff0f9626f412386591cb220de31487ff844a21723e5c7eb0e9e34844b183650b5a0d8c06f84d90ffe1f2a26cc4370e9e258c26c83a08fff1f241c247cb817e1d3c3a88d810b82031c2d485a31d8e13043e58d5a89b310dc3f580bf0e9e1d446c08d210b82258c274800b09b2387a3e5c74f12c60dc43e48d408f6319d48b944378e9e16b41b18365086e03844de83510f621e6e11789e88bc314342318247038e170401080cf076e1e6c40b8836886f1d3c3a88d81017e004c21b85c10b8634845f08245006a00cc54989bd0562143423186550e9e02fc3a88d81086e170469085c317c200cc4de8035048a004c3d8862900b202fc231874f0ea23604549850d056207143a281290f5e21c444f810d0cad10de3a787511b0210dc3ff843710b61d3c2f089bd038e004c3e588710f5e1d446c0889717c200d443a8a92912f07ac47d47cb8e9e17844de84370b26091405f8745113e196431487b08bc310dc009874f0ea236041b285ad06c6037c019803117c22a4c157874f0f9635043a88d810a1a01644b1800b00e201cc58a8c1d0ab6) (ReplayFast.packedGroup 6 0x1f6c4f74bab84fa0e1428785670b612ea628986e0974f148c2414ba583ea1f825d1c3a5092a09f25cfc6af0b8e079a5c5c3a907292e1e068803a970704ac01e4b75875a0e525b8c1eb03b12dbe363868896db29b42da4b6b88620fd48bc839696ab0e1440283a5168b125459ec395165b471c23f4b29801e1d9a593c767164b1fec8a54b21835a02c258dc2db16352c7623880e096370b741b34b198a4203ca58bc27703b92c568a5868910da1fca20bc417100927be20189ee9627099c1314b11874a0e5257fc2670d392bce1d5839494df29bc1cf4aef8a46296256ec42904152b5e299839f074210a42618ac787f2480448b4abf861e1cc255cc47f2352452a55ac429073d2a4e10e864d0c8d2a461fd8495070501ae05e800d0eba1e1c0354a8d80a6480a542c36902f52a0643b8a7d915a1aba53dc5f706d605ea53cc303043529de24f847e94eb04ac0774a7390de239a3f8c7f10ed129c60c1808a94df10a41fa4a6d90ae11fa535d17907e929a61fa83a507f60e12533d20107ed299623f91bd06fd298e341826294b3014c52c4a6186d60e7252fc40907e929763fe8842922f14cc24148c588620e5a461c657115f0ecc43448a58906148c3874185838606123cbc4610f2d030e3a480c281ef071407b477583861dd2451c749122d22761b68ad69123070c8f5488b83a646e2441c1d1237521c602a8b6a8dff1bfc5fd4865838647f23ccc5070f310abe1b482ae867f1d2419f42418e9609022b9c1c30ae50a7e3a8829e906b0ad414948178ea248b2369c74b0da51b463a586d082ff070c0bf473f8e8e1cfa3a0c7470e811cee3a3873a8e7b1d1c39e40c9838e032238fc7490e3d033e0e380ce8197071c065465b8e9a196a094c1c5025104960e28124824707140914127838a049a390c7490e411c963a487248e3b1d2438e47238e921c8a32bc74d0cad201e40b88068f8f205c3e3480990e220d23e6c8710f99001e40480068ffb20243fe47bb90121eea3c1c8090f051ee643287b88f4b21943d2478190ca1e02424c89d10911fc644e87f09103224445247b791221eda43ec8af11151e1e457878690e72314441477b918a1dea436c8c3114521ae46188808b6b21f42da459d90e61672434c86d0b39219e435859c902721a42ce481190ce16721a3c813068d1da64088346800f1da400347598eb2001a52dc36922d506a60e081a8819b071c066426383a6098a0f3c1d103cd078e0e881e283cb07440f241ab838206aa21bc74f086d19660e7865888bf073c22f4831838e20c24eec74d13b90a860e582a0917718cc8f240e3839e038a06ec1cf01b903860e780e0870b0da41c240df839e037a0c7c1cb031d06f60e481bc837307240dc46698ea619a2333c7530ccd123e1b6848e891b0db4246438386d20e0a1d0c36b07410e7e1b5839e89230db4248449386da124a398c74f0e611b963a886e48dc71d4437146e18ea21b8236fc7510dbd1b763a886dc837707240dd472f8e9e1cba396c74f0e591cae3a7872a8a5f073c29747e786d21f9a252c30d0949203e1a3880f0fbf22ec3ef4815868e1674579881494b3060c0b7480b90160d1a52ac347102e2052529c1ad01652946222820a949f01440688088949b06b437a48f580aa23d2520c4cf148108e6112907c846708cc1a682389493013c523c403231929162d185ad083a38046fb84030f5d237e026919a8c7717b431d47ef91be1fba122c1d10489290e0e991aa948314c48e54a3f8ea202fc6a785c11a1128f608a86b9022d05f63a7817c947702fc3a9874f19be1bb46a64a39a2c61fd251bc27b098628123c7c8650f1d26ee4dd8e6685eb0bd472448fb8ea21d3c68e86eb1a29218e36386ae909b213444e88628b8b1d4c47d85c50b8e170c68245c58ea61d446a585c51a0d28c65188c24946719f46304a318ea2317c3538c5a945f0e5c516c6af105622c644888b0919322444644a2b8ea61d445d68c5b0b8631624b1c75112c523ee3a9875111f528865108ea494530d641a8887905c9269621a84311db9258e4b189a5176a17045d54a259c92089474b4a219d0a133c73f426583a60992509c5310a6e38da505c751017e35dc2e18bdc90c3218442e874f034621843768cbe940f1d4c3a780bf1ae21bb46754a05a3b645423d5c7530f5527b63a78d131a1a1bac68848978e9e225c42e8ce90dd6339a447c8af111d27a629991cc912f1d3c44b8ce4937b074c8c449638ea61d444b14765800e1d943ec49bb9d7e0a0471449b783a6281a4d8c6ed03d126be2da80070eca21f248ccd4f18b618bc6a546a98ea61aa462a490b9232383448582851c9922e639988b8934b170c2e28c46933f1d3c5dc8bb70dd62ec24b1cc6f1766171c6224961835a04724adc6330ea6337c3178ce0924b0e5c413c007104e23143ac487b90f6120a48cc90b05060a2c70b48fda35e079a45ccea506c60d441af8359242a22e490b48fb97ae2f642e08bc88c771ccc31d45938ea2164a47cc7530ea2316c62c85c118791aa66a3862f1a89164e2c986a90d4e1a9461446a98ea2164c0d186a918c923d60d680b8911b2314446417986be0d4414a81790345234672a82831d61226e7888eef143a3b3a44bcd5f0dda358243fc87f0b6921d672d8f0505063ada430c74f0346326c3758c9c90bb1bcc37780948eb7))))) (q (q (q (ReplayFast.packedGroup 6 0xd7c10585930d820e847678f171cca0efc0638dbb040e112c77e81f5056e151c4cf490b92c61d3c0b385a3098613b42748d49121620dc2a0853118d5242e7338f1705063afa41bc9631a921d4c2d187330dd63af40e98541090626c463344879842258c3a7875302ce1d442d184870f6219b43608837196a26ec4858c710dd61504633490b9376130c3a987510e9e18b44858c7518ba0e642ec8c490b82396470f82811d69242e3a885a30dd6242c2a08c68996b3ae471182811cc1242e375867d12163ac4726847d03a226c642b8a2492171bac4458e1b0502395241bc7530ea21d3c6168c2b185e18b461283990bb2308c2e08f011dc63be475a86eb1115121e3a987510e9e16a44858c2d185e26c439985931da613cc2438a1d106e309a4d8c90b1e2e3af44d88e64986b17047804c27996a18bc6134c3198621d4c61a8c389bb31ae43b284e90cf101ae022806a9a933bbc3998ef298bf3aa43998ea498af48440b34c2186de1d4c3a785b70c42187c0b3836b0b5a168c6104c358c5a30d2086c2df021930864f1841e944b18ac2da4945a36e452a445c6ed11151d961af8351052d059e50681671d2d17163b281e688672694512416782ce1d4c3a885d9086625141e983a522a6171473f83931b3e373c417800d0092001a542c36306be0d641a891d7242928fe21a842f1bf528ee1b1835f06b20d4473f8df3242a289651291d6928b1d443a985db0bb216b42d488bb84060f62219c7510ea6059c2ed85d9040610ca41bc67d1e2510ce3a9874f0b5a16a41ec841908651f163c1882e8f571d4c41b4167941a059c74b46a9876623920b3c1670b8b10bc73f41678b5a16a450684470f560da40b385f50b7a19dc33984ef14421aa20b3c1670f5616b450684470b8a17bc1b48e7f1d5222ec4a287c4917722ec3a9835906a218bc51d4a2b8f2a23e650a812882cf1eac2d68a0d088e0da47458a2b11f2059c75447718ee20d1a0b3c74f18ba317c1ac83510dda1bac618816718ad23e62d68a0d088e1d4c3a785f50c422a1474f81d5184117162d68a0d088e0e9473f842f0b8a23e474545c59d1616b45068447117639fc21783a50f560da43a9835906a2171451f862f1bb23aa451dc6eb147635240b3c2e502ce002a6ecc7510ea6352c1b4874f0b5217d43108a850b7a19dc33981d509de322c6a2867f0d4a3c42637c6330ea61d44637862d18ed31462fa817a8f57258c2d485ad07ae283422387aa97d318b46284963941a3a5a41bc963106e2fa2622c36306be0d641a88ddf1bb20ea46e949638c661d4c603862f18111eae3bb87aa8b8b258c31985c48f571d4c3d58633188a18b46254ded8b6a208473b877700220dea4e2c9c5072537ae1b1835f06b20d4490a4a0d8ea628326f2c24708c60bfc2ae81c311b2227c39187250cae196c3658737068d377615c86e29bab0e7406f4dc5838e21a44338455142a03341a181289b87063c18480f29b83157c2a34daf861a086a57ecb8102762bf26d6c64f18aa18226cbcdf51bee16c26c5c6770a7e1242413c8270725362636385ca9b0b0e942ee4d818d8a1aba6bfc42f07e935f62678396947328e48a54d79874a0e826b9c7211adb22ac4224d6b88060dfc1fb8d67892a148c2484d618bae1a726afc28303cd356e14581e69ab3130c24a848e9aa308240ee826707f6180c6a7c805092a1a2a6a3c53f1881350613d915096e308245b84d3f850a099269dc36d073934ae8aa81e49a470db415b4d21860e09241b34d1b8e1e1c1c2b18c989a2b37746ed83669a271b1c2e741e38506078a688c49f0d15343e141914a9a1b1b1c3434d0983b207ac0f24d07877e081a681c40908063e4267dc2550ccd33d613381da99e30a0c673c1e703d6339a674c20303b5339e60e81da99c304ac0794cdf83d609ec0f34ccb84120762664c12b00712f7e2698bde998f133c1ca4cc588d20e7a0dbc1b70e81330e1d889ee998320f41fb4cbf8576081a65dc27303b532de23886589967080c1e485dc995f11fc656c3a509860e82654c4c3072d329e27482d50742119c1d08c41078a3162632c75d187620f46324ca58ff21d82651c6770922123c26e8c58994310fc5ea4c9d8a960dfa64cc30b0e61325e15c86e0992b10fc1e0839e992719dc2474a69886229a2537c7bf077e0fec537429d87f60e0a14cc29d06960a62534ca69072532260a480a0990f130c1ca4c85896209f2641c21d0c9531f60fa81e698f70ef41c24c79895e1242639c6770966123c248838309ba0ee462c4c65874a29ba631c52309863102630c4b304f9316e16186e0840b08143704c598a7216c262ad1f310a9311e2b4870c988712c42474c418cee124a61fc0d3010930f61d2839e987746fc1bd4c298862307e4168396831306240b44c1d84ce452a60dc00f0eb9305e2348666980b0fe45fdd20109012fde2fb8a8497a70e1413e83fb17a52fbe32785cc97db0b1c52c418b82d6072c0c585b0958f14cc5634be58dc2176a5f1c3d304f92f8624a848097bf0a2c0854bdda2ee0dea5ecc3bf04f92f561dc839e8e170ef41cf47098e1616dc3844bd387ea125441f91b108fd2f3e2178396979b10bc1c84bcb851645425e4d24902152f163e68346977b45e41fc4a6d94da22ca5ddc3bd07412ede1688394976b0fec5d9c49510092ec62018846975f) (ReplayFast.packedGroup 6 0x130c24145758d1e02b474885c10e2617f444586ed0dd63a7c373835906a20b8437380ad0ea216b42d18cd90aea107450e854091171b9c05685ad0b460d641a8820f083a3a7c50e82e10a8223ea347c5c10dce0e9405687510e9e16b42d1868f0fd6180469e841d04fa222c2a08d75117714c4742488b892a16b42d180ad0e9e1d4469e841d12ba17c450e885510da1a1474f468f8d1e1fae0568e908d1f1d443a7895d0be205f4305cc550c1505f61fd8403070a39da0b3c283140904361ce8e2e815b02b40be8167021a11148a440ad82ce05f408685ad089602b4908429d9cee0ec46cf410d987a04320bec17d021a059c1b18351046208bc34780ad24061dda0bec10d074a1faa086c167043a0d8c1a8817d021a031c118868f08522a1473f410d821a3a2a0bec10d1d161d4c3a885ad0b52176c2ec892711750436086894d13da282c0be829d0ea61d3c5068a131d520e1c8cf862103aa3a7c74287510e9e14c44458ced0cfe33ba509ca0d021a25344f68a0b02fa0a743a987510e9e3a7c50986bd0cea1884754885d10c23a1412e888b03aa0e1a445c7510e9e3234647888b1921284e4f6810d129a282c0be8545141a059c1b18351142620d4526822e942727b4086894d141605f450683871d512836086894d13da282c0be85a3233e1502505c1d30ea21d3c1ac8351058e0b8416f86730e0a1aec35e85230a7e130c13d91ab1d0927b61b1835f06b20d4490b494d82ce0d8c1a885f304610bd62d184850a810a7647b82618ea21d3c3368699092a3a141308e6e821b1d443a782f5053a17d4086866f0e0e1c1434c869b058e148c24a82671cde24be8db8262821b0bd414e85f508f21d442d485a306b20d447528e9f0d8e27b42608e77125e127c4a6839d021927b61b1835f06b20d441b489ed056e21e490a49ed86c6451c0b349bb8ed6221a14ec29d1d510bd614e82f51d511a3e3a9868e85eb0bd4742495f83d633d2346c5f30b790e1e3468386924f059c3a9836306a208c411785f3088a190a1c3c38710ba282a346c7530ea21d3c346885d0dd633cc67b85c317851a363a78a070aea170c5ed86ed178115d63a8874f1aea1bb4676429d853a059c1b183511d4a15d474f868d046123ee3a88d7710ba33e2346c5bf0ea616b42d485f30c8610a434683d71cfe28745208e848d1b1a341fd85f30ea6190c21485f106c60d7c1ac8351088a37cc3bc883d242e074c8af45758be2059c3a985750e663a5c2f9864308520d8c1a8822f22a611142da89191cfd15d636381670ea61d441b1835112be16d441685750be6190c214822f088a0e4c73f457586c60d44118429d8dce1d44493829d0be63a5c7528c5f0d8e347a14ec29d124e15d41b586e70ea2168c752892f0d8e347c47d839d0a8d24be3a9874f0b5a168c20f861e853b249c2ba839f074210a437387510e9e168c75285f10d8e24bc8af8d1d1a3e20f447d86eb07e21504242829c924f3a7c47b86e70b460d641a88541124e0b844d849278dce0d641a882e110ba1d3c49349b18e9e333468c86ed1a2d249e66986eb19a115d62ba86e702ce1d443a7835906a226c475285f10d8e347468f86ed05c2249a4d8c6e70b52168c74f8a1d0a8213bc51089ec8aeb16fc1b1835f06b20d444d88e771d3e17c490b81d310aa45d42ba82191b9e10146f64927843a1d441b1835f06b20d444938ccf19a621dc353915522a248522bac7530e9e189c2ba83fb092a0de24d8cea50dce1d443a7835906a21b1c68e8d1f0dda0b8466746a98d52195a4cfcb2d072d258e0c980a0923320b41c9490b91921be245cc22503c90bd62fa82f482f31d3c503862f02f230ca360c36b0b5a0d8c6ea45939156204a0bcc62f0d81059e5068e970b26059c35188b882cf059c1b581790b7a17d4754459382ce0dac0bc85bd0bea164c754489983a616d22c9cea502ce0dac0bc85bd0bca1d441b1835f06b20d443d886bb0986485c74281d30b25222634c849504c121ee0638e8a906f32b42e7476598de1d4c3a889188d7314c424145938a6221ea0bcc96302f21d3c3a985b70c3e0fec62b8e6f008617bc31981d3108d121e35c876485c707448af41799842059c3a885a90b460b8c04a8c77090e05e43d8866d106e059c2d180c70a8231b444480c70ea231dc05f836306be22620bcc75105c631dc05f8c2102ce0d8c1af81791d9e031c44c8efc82f31d441718c77017e30840b3836306be164c06381791133170c2e08bb91a0e312a41bcecd098228ca2c9ce4f06be0d4414a88991d55121e1718c2106be0d443398487052a393c75588991d9d0b8e61089630ea61d443a785a90b460d7c1a882e30cde19dc3398295090e393c7558ecf09823b341418c27185a19f461744878e9e1d4c2db861f0832059c06386730cde258c1fd836b141a3a7c1af8351052a164c7268dc91cca39640e984868b2721e42d68ea5056e112c5188c6f086a15fa243c5ef0d8e0124637884685c730844b1816706be0d442438a031bb20a543d8820b0742164c3a7816706d628342d685a306b20d442258541056e0b8c5098c330d831bb463545939da6399c06383bf1e0236fc2f78ba4890f30844b181670ea61d443a784870b26130c27684e9121630b46158c2f0c5a20dc6128ed30732031c61a8c228b27059c610836b141a1d442d685a306c6)) (q (ReplayFast.packedGroup 6 0x1b2a4acc75312aa10a43248e9692ab10cc43c89570ea61d442ec83a5015a39fc7488ea91c5e0e4c2f5804f0a6e2ef243cc7530b5a0d8c1a88449045e19244aa8959147510ce43c8deb0b5a11248e889551cfe10cc6f94959947e269470148799bd621e40f18e8b12af01543a987510b5a16a42ed85d90406480c1ec495583c63a2a4a6c05514a5250e2768294927f33bc09d8b0a926f012c4b1492789d2124a491d1ad013d0cce05683331e11216e3a7820f1a6a1bb442d47cb8ea61d3c3e548fb86c60d7c1ac835111f610246e9840311f702b476484051bc1237e3a8874f1a7a17fc601489b8a66120244bc04f07f1222e8c887f9229521d60298a7090bb060c07a480d817e17f404a47af8e263a7a3cdc78f014103fe5af8b4901fe27923bbc6eb16d11b2e4ad8c308d9318042ff8cda8aeb12d4247438f8b5a0fec2f5844b0ea601341c7864f0ae90e3e2d685a3015a10741fd85eb0ea61d4474580c70bb239fc1d285c285eb17ac42342d1815a16b42d1836306b2086c2118dcf08121ebc74b429d886a3a5a130cf0d0f623b9a0f1c0050ea61fac0f18261053a0bd473f838f0c8617dc52d8ea90bd61d3c3898df308620e4c4a182d08b8710c48ee8778871f0bd40f185ad14b6112217ac29d04c21fac00280ad0b5a168c21182f5085239fc2f5838f1b9e012421642f58ea61924321821d0bee0bd41c7c4091b9d0bd62f582f50e263aa217ac36306b21d4c3a8874f06be0d4469e8d390b861f8490a429d8b5a111c13081e30fd6001414e8e7f1d2e101c1ff85eb0ea61d443a787450c9e10bc05f893f1a96353436586c90c0619fc38d8c071916457c43b81d5111e458c5eb8b77179a08ec191857d1b0e205214ec753053a39fc8ce8e96853b39fc3a987510e9e3a5c327842f1a963534682867d0702350a130c2611d3d078e00287eb0b5a168c056841d0b5216fc1eb82611d3e0bd43a987510e9e33f46808cff053a19fc2e18bf503c63202130c0ad1d2200142df80ad0ea61d443a785ad0b52168c1c78261083a39dc1eb840319fa33fc5fa85c3178e075434d86710eed098673f87510e9e2874742877704c21a645108b44871f16fc3a8874f0b5a16a41c783d7143a1ddc34c838104c213bc510879b0bfe1804697479b8ea61d443a786bb144235943018d2c8eef16a42d1835906a219b433784ef14423aa42a082e1112d0e3e002838f0a1312fc13e438f815a16b42d1841d1cee100c14ec7530e9e33f42ff8d0083c707545e3415f8d4a0e3a002c753000a057c284829d0bee191410e85bf015a1d442d4835f06a21ddc33b867303c613bc491829510ea32e23bbc7a30eed078e2f591530b520d8c1af835906a219dc339887709de455451092171d4a48548e981e2853b057c1b18351000a16b42238e9704621d920afc15f1d520e9440685f70742130c8e7844508521e6c3f5836306be0d641a88e85242e37cc2f581d3009a457c14e8bb1107a29bc73b429d809a0e945e9829c901b0e942d6839f089637ac1b582b710f11e6e3f585eb02fa1fac00283a50f363a5c3a9875106c60d7c1ac83510c9e2ad44aa915f10ee223c43988ad07422ddc2e584c30d5e077c90a479b8f623a9238bc285150105f63a985f70e2e190a002c17d000a057c1d28ea90a461d3c384835906a20b7c1b585ad073e1c5c15b844a8e2f1d4c1b18351088a17dc11786448e2b1a8c39f46c18ce613ca302c2df0e1117e62d1835900a201540c7417d800a148c2df874f06b20d440be85090e1219cc38285b905be02b42d685a30bf20e7421145f9874a0e143bb457f8086002a2bac93f108d14260af8ea882fb057c75480050a46170405f874f0e120b1c284866f02fa17ac75286c70d4e26f475c45098e9e001429187051cfe170405f85f71d4a1a9436385ad088e16fc3a985a90eee3a5c74f842f143a13bc6a24005800a1faa0bec0ad0cde19cc78186c71e0900162f583a502fa0012199c4031da50bd62018e76800b17041d285bf000a46442da91b110820fc421482f5073e1dda17ac27d092a12042598e84800b02b43a985ad0b46074c002893707ee107413e883f092a46c424084b31d61057e1d280ad0ea61d142d685a30dce15d405f87eb0bd20bd437686eb0e2a1c5c389857f0bf21424302841d1a6224dc66b85470b6a057c0b2813910822bec5bf8585038645ec1f8804908a60cca302c27d0c0a3a7c3a98951232246c424a836f143a1b04261847d1d091b0605f87530ea23574352880d0902226a302c6e70b46150450e8e9e8bf302b43a987510b5a168c6b78d370a82318420e457f874a0fec1c28e7708061faa17ac5750dce1d4c3a785a306b20d4417a85411ae221742bf45038a06167217ac74f0ea21d4c2ba8d7b12b2255c1d287eb0bd216fc44582f50b7a19c442a91f30c0a0fec1c289eb0d8e100c76642f58b6e1d3c3a985750dce0d641a882f50aff0b8467942f5815a1d3c3a9857512b216f437385f90b7e1fac1d287511af6222c4ab85e90b460d4442e88551ae247cc2a386050c0e0fec104879b07420e7c17a84e9088a190434c81bd0d82478c2bf8b9d012226d23cdcd2306c60d443cd488b8e9e1d4c4ac89570bd21b9c1d287510b5a16a42d187b10cea1aec2de84a319e6217442a8d7123e60bd4302827d1aae0dc4760840911be31148b68d968d1f) (q (ReplayFast.packedGroup 6 0x5fc03a8a4482ff18cc5f3817e82b71d3c1ac83510e12056c16f417f8ea618cc5f440758e9e064c03a85ff171105e62a18604818703e41a881bd037201540d440bf815a16b42d1842314b6107204ac0051d5101ee07c8351012a01ec0dc80ad0b5a168c3f5820f084629840f140958b5a168c05687eb041e10742118059017e02542ff800503c60dac1b1835f06b20d4490e83bf04fa039c07480c305fe1574060877311b21c8433f89e317d5030e4f18ac880f702b42d685a30fd6083c2118059017e02542ff80050e8a030c0bc807b13f2276450d81c105fe15740bf80810f861dcc8b4897508aa2364123846310621c840cf81a1068e1b34409407b82f2030c05685ad0b461fac107842300b2107405f80950bfe00143a281c50562143403d81a3033e0684130838705fe15740bf877322d20d1c3298812870f2b24040898284c306840cf804d0a1a0ac40e285ad0b4602b43f5820f083a0dbc2118059101a025405f85eb0e8a091c23185e101260fd4421826110d2205422a82ff019e24240ac800684c315742aa8af507022c120d1c36f00b22cdc559808105fe15744ca817f0bc21dcc5bc88d907021c8433e8b8e80f705e406185ad0b4602b43f5820f0846068c03d81a9a422078a0d1c5ad0b4602b43f5820f0846016405f80950bfe078c1b58ac905fe15740bf87c308aa20c43e4899c82f316b42d180ad0fd6083c20e836f0846016405f80950bfe03e40f187510e9e01e4041807f166e286c4ce80fb01fa17840d18c0d17fa121c1cc83810d3230240598c0b012619f470240c38b5a168c05687eb041e108c0f1836b249e16b42d180ad0fd6083c20e80bf000a078c0618a1d02f206a4363864f1e2605f478541a983c616b42d180ad0fd6083c43d841c82f3078c3d884790b5a168c05687eb041e107406380bf000a3c5c77e864f02fa0982061c139012a168c2a181a7058e06a4061867d02f2013c2d685a3015a1fac107841d0bd6078c56b8533070235520d4c04f0fd6203407c85eb03c616a435184f3041610a41fa883f0ff234fc75884d3158d030e2d181390a86025400280c30a6605e2061cb0d15120ac428680c282f3078c2d685a3015a1fac107841d018e02fc0028ef31dc605f43278ee6800b02b4002843302f23c1439988d282f300140f180ad0f623b941c388891d6d001621986290b5a168c05681e3000a031c20e83630dce0d441078733035227ac47d87b10a821b2c29882310d1e05e20d4c4330b5a168c05681e3000a031c20e820f0e661d4c3a885d9074a176c0f585f10dce06a435585470a821ec47678e650a8a206c40e9155107a079431983f0835310cc2d685a3015a078c00280c7083a083c39b87350c521d4c3a885d90e9e1d141b183510a5214dc3758d391a7a18bc328862d18a6349c11b80af0732023c5c08d2f038206a427f85028d57083c314875306c60d44698862f0462313a107c80d041d128e3a9874f0946300460885fd181d128e10487530e9e45643e544338fd6078c00280c70ea61d442ec83a5079217c425188bd0f5e10cc35587131b6e21e473046ab8b5a168c05681e3000a031c20e8403041e1a8c3a987510bb20e941e485f10e9e0d7c1a8893b1a7a1a9c35285b5195634bc410829b13de0de42748db7093e36a2219c7510ea600142ed81eb0bb2078c06385f10e9e3b34727871303a2025443b87e122aa08740f386490d561a9c21947af894600143f585ad0b4602b40f180c7083a1d4c3a885db0dce1d3c2d487af1d9e3b343d887130a82130476285311a6a35c46ba8d530c021a0460881d5191d1ebe00285bf03c6031c3a987510bb2176c0f583a50b5a168c056841d0fd6128c20187af0b5a168c05681e3000a031c20e87530ea217641e486e70e9e36ec6db87b10e2615046d485311a691ebe201800f13de206c3bd802b00521ebc3a987510e9e34e44308d3c917b17c47658db31cba21e60e88bae90c30ac42868463048e1b4425083b31179128e25187ea90b7074447e44a391ee078c0028a03143e16b42d180ad018e1074373874f0a82128c29886cb1dde083c46886eb1955128e0f180051406287c2d685a3015a031c20e84a310b6218420189eb1c9e0a0c75544a38dce128a1c3c0ad1dca14c42d186e70a82078c00280c71d9216b420e874f0b523c0c260849f1a5235546a988fb0dda1a3c6714005815a3a440028879070d22ee0fa81e490f323dc74f400583c60e1c3d88e8b000a17c43a8874f0e263a94363895d10ee464443988810b9e257c6864433873235a21c3ce8b015a3a4400288790b461b9c2a085f1015a1d443a785ad1d0a14c43478387140e26c421987130bfa17fc74f885b083a0e0435081d51032304a219c1e30e9e254c8da849508660fec20188051ced10ce8af883d232246c421983f091131d443a7866d111121e62d186e70a8202b42d68423117621e474880ad0b5a168c21185f10ea61d3c49988fb176646d44a985fd12a124ce056836306b2086c3e548798be202b41b1835f06b20d447728d15009210241fb893322c11b2e0568ee508063b12347c1e306d60d641a8839d05c915160f187b106f6004469d8de6886710a4347820a83c7078c7458deb0ea61d441b183510bb607ac219821d0462255421486430bca1f82219c43310f2255c6f58a290b5a256431484470a8a) (ReplayFast.packedGroup 6 0x21e60c181688f371e6c449486187ba0e823f5c7eb086a10c48904817892a03ca406c5630e5d200613981d68fd740042178ff88f9f074c0e890788f970ea41bd47c9893e18ca3e3c7090e1e19bc39847b18c86192c127866a8f5f10141bd47ab8a6230123c4c5930e411e0e3bd881b06f91d960ee82bb03b11d6e1398752815b12040568b6e8ea707fc0ed475187620dea3a7c0bd00511d1623986688e6f076418381da884b13b408c4421884a168421047358d7a1b0c28986e48e071e0c41146cd87560dea365c6c70bc317842e746c98a621a3a360c3a906f905fe288817e8d5710d41fc468f87f219f690084828ca7377435a85bc8ca30ad418140a187f21e24050430384a20c0c0ae463d83a639aa319c37f237a1202307c4d12395182617081688c0b072c0e680ee8c07073c0e680368c030c2c30b8437100917e63108623061615b439645e388d218fc12786688bc320b444245b38b6600343ac45c58be214dc1fc45b183a20a042e245ad992e1ad490f45a98d6e325a2d1c5130dc5165e2fb817a8ae716342ca85970dda0c646b9457189d619d424745458586205a106c571041914a6187861d0e5d141612d80e28a0707d42e789bb03cd1356288851f0231128e307863d0ccd10ce33384078e5e17dc0bd873087ff13b4105438f8bc604921b3c5210dc90d8e20c838486bf197432143598cba191a1a8c08b010e094c0704333895e0bae07a80ef057a4812174c5f308360b9e32e8622800b0014690429d800a31ca130c005194d083e0028baa831700140c541e3800a328a0d4c00518b106860028b1a82ff001426a417d800a0baa0bcc0050b610576002836682b70b9c1a482e8824324fc5cb410d827a2bb2063c0450ecd030e61b8c390dd630ca05fc68b090202b642b88a681531ff413140958b9a2dc4304407583d6076a002c09500ea1fac0f1836b015a168c1b1835f06b20d4400580a900a2015410d80050812141447d88050966150c68a8533094500160f1836b001602a402a80bf0b7a0d8c1ac80ad00a2086c2fc87eb00ea001406182d522ba02ac38182611c5d030e0f1836b001602a402a836306b202b4028821b0fd601d42d181a0817f1d3c2d1835906a20572054c17f0152078c530829c8153078c00285ad08960b541a8874f0b460d640bc407582fe02fc6f987eb02b63a5a002ce13035201d400287510e9e030c5d081e306660d8c1ac80ad0fd604343a98d7b0c02306410d817d06a20144039820f046a26e4701809118e9001619980a90fd6043420183fb00ea03e40f1836b015a1d4c3a8836306b217f43018d63182a0e3c10d817d0b7a00143df8ecb22da083a002c1e301f20ccc3a880750ea604343f585fd06c60d640568603182a086c0be84030b520d7c90280c7000a368c2198db2800b07140f1836b0ea201d43a9810d0fd617f4203840907fe203400287450242030c5cd8585064a21bc2ce88e70f8e1d042b9800b041e17e458744878b0a0c9451a4333821a0fec03a87eb000a078c1b580ad0ea21d3c2d18333100220141ce84b31c86151c77985330eb5031e3a987510e9e121a054c10d07f6001405484d3018e0ccc8c08ef2890f2a2c2fe8a8e818f02a426980c71d0912161928740818f1fac08681e30986082c03a80ad0ea21d3c2d6836306b219dc0be844b018e17f43008c19043601440d440c78fd604340f1807506d602b43a987510e9e0d8c1ac8d7b0b7a180c60a916d043502a6261810d07f601d407c87eb000a078c3a987510b520d7c0548501098e121c3d889eb1e2e031c3df84851dfa48143278a8a890f3bcc2438eee81530014261850303c6082c3f5810d101a15f4203840907fe01d43a8874f0e8a16b4437886911ce115439d873f0c520ce419283230896023c06585290bfa31d405489b88a531d4c3a88b9b014e26ca281cd911b1e121e3a88b22890b078c0be8e96821b043474b817f012904362d685a3015a043420e84230867296c107438f8b5219dc360420f8c5201d42d6836306a2112c11a876482b710d41c7410d80ea1fac3a98751041e34dc2198d250c5a025421991d103c6082c3a88075021a1fac3a98d3711be0d8c1ac80ad043620141b5839d0966056c71e8d3288671d4403a810d0fd61d4c69b88df06c60d6405680950866086a086c075090a1fac3a987511a6e237c1b18359015a086c0f1836b009e0432242ce770fd601d43a987511a6e025449c820f090a17ac3168bb0890b1fac3a889390bd612142148bb0890b474474b44338b5a296c0bf844a80eb01d40d44387955203ec4e842d1953a03f44e341a395f22df409d8cd48343150c0d084a280f714fc0b5407583c6030c03a807b012a068c02a817d053b16b42258df30fd60a7416841a386c60d64056821b0b5a168c21187eb0e9e459c38485431c5e098447d81a3100909863a9874f04c20e1c3648cd6870f1d4c3a78afd0bfe2dfc09d8afa84c32fc4560813b1665068e25988fa83433a142998e2e80f7001403d817f1d51067e54b8b3502862cba0bfc17d03c5057633b817880f701ec74b415b8b4612142a1407b80a20d8c1a882350b5a112c02980c300f61f3c6f981931c5d01ee21a8df280eb030c03d87eb03c602b42d685a306c60d641a88095035217e40ad82a102ba01e403b854302fa112c11a8e2f041612144028e970f56)))) (q (q (ReplayFast.packedGroup 6 0x24540e781c91326030c0df81cb06ae16bc2d28361027e08fc11e8247033e2d045c984a30cce276c314863f16e62e140d387c708c21604397874109f629ca09fc597027624540e781c913260bc40af80c30b5606fc52a8a1111b628544ba8b730e322d1c09f8b950a8a19ec34984fb10bf1c845cb413f8b2e04ec0e48719168e057c0e78993037e24541788a11142a0d1c4ba8b7313b62e4c3b98a5510be236c09f863d06ae169458487310cf61a5c5c6855716151c660df8597027624541788a11142a057c38c8128961704a40c084a7002a30ea584c59705e204ec06181c9039613ec5cb833f0e4219fc2ff8b4703aa067a4edc5af06c217543354975804204a248ac1c90e9a1d2c5c98b1b17291c660e48597027624541ab85af0b4a0d8438c874d0e922e4c2198b968e33165c0e4813b02be073c4c9802116e6099c17881bf039616bc2d283470ee606040d1871922e22e3238cc1cb039a25d22cbc1cb06ae16940e6871916161cc42cb80f18d261a440784771803e090c3b8459783960d842d787191616057c58482b10a1a165c3358b070b4a0d5c39787310cde1c3c2fb873d9d2a3a243278e8e8b2f072c584874b0b4a0d5c39787310cf607245558317039e260448381bf0b5e0d842df85970da6199c4608b07048e295417782ed158a276c56947198392072c555831702be1c44179873d16120ac428687090e312da60cb81248e331d240e581cf1302072455580c3037e16bc1b08f07034e161438c85bf0cd62c1c123864f036d1c660e481cb155616143a481cf130206fc5b48b07048e118c52a881511821c643694b698392072c55585850e92073c4c081bf0b5e0d8433386290e82238c47388e90ebe2954369823d0e322b3c437863f08ae2c0259bc1d515a51cf617987490e2207240e58aab062e073c4c0815f018616ac1ae81bf0b5e0d8438481a71e0e2cdc33586e30dca3bfc58386a30cf6193c123873d11c223a44558a550e420aa42aa8ad3168b1a545814b378186072c0e78981140e36f4010801f15e2175c55d4a07839e073450385d7006d2cd601f801f1b792cbe07d8e10961f073c0e48989048e2d8a40cc1c903962d9409e8aea821b07240e5810c8e8707240e581cd139204f44f246e9961204ec5ca44fb827615745cb415f8392072c0e689f10276274a061c5a506ae1b9c39781cf0392072c2d78361039a069c3a38afd15f62d844d38cef15ce295c2c2855d161e057c11f8247048608f440c8ceb1782030c67d866b0ba6175431f8ced199a3374286802108c2024c6e2415f83962b9c2d283570dce1cbc677855d05fe07245b08585064a073452b81cf134e1d1c0df85af06c213ec1a38a5511d223043a186a3165e33ac33585bf02be33b42e88ccd08c2142c40a415f83962b9c2d283570dce1cbc677855d0dd207245b08585039a295c0e789a70e8e18f40df86a50a1a339443786d308c2115c3898ccd02be33741cc8ed8965f06fc52a88a1039a295c0e789a70b560d742318951102a16fc28686e319d913ee0e48b610b0a0c940e68a57039e269c3a385ab06ba06fc15682a305620aa45e08c9b19da31fc58d8ceb08c62cbc3718ab50d461adc671874319ca13ec5394b2f8b7e175c2508ccd113e142c4374b1b8b5e0d842e9866a961f16941ab86e70e5e07240e581a715fa2bec2d783610c52199c675862f01860d841a78230961b11543b44b0581f60a8c5e281aa95fb07240e586f30dda048257dc1c903961bac086c10d16cd2bd6544882f072529ae217827d100a0e941fd8a6b17992186538886095db1ed40a74ac987522eda563c565031d2b0608981b8956b0afc34a86e49567094c0714a8f8a361302545c04b000d2a260e88006950b013c5634a818bde013421a83f9148220ec0ac8922814310d411280a094e30e84233820a8cb3064c08146498cb211ac23b864894df19cc2fa870e8e1b17d433787270e19294e2b084228c0308644b884190c4618043124a45877e0e82366c00f0d99290621a9184947f125407a4a3b893e2dba328c32703ba19440ed4a35877609f2519c37b07c20e4a518c4a904f928a62f38854918f120446386f6943b457c4478b76936716944d984790a8627044d28a1f143928861de85dc943f0da415b4a1d839e072c021808500860864509c5af0b4a10745094a1ba3862142509c1cf0396021a4a1c35d03920d3c0e681151286045a506c26714170b1c1314a07839e073401c4a038bce36b24fcc4c3022d27b600087c893d713441408a4293b3073c0e480b293a347541c949c7874a00e24e0c04d1be126d613380ec936707240e58357069e010c4d98e830c1301ec30449b3809e38b24d8c6d50d3526960248dcc8c171c4c305499d824a2854508438f866a0cdc1c780c0932b0bfc3904983994a09924bac49501e125c610c81dc92c714d4241495d87920e7a4adc037007a11d432c4959932203ec4b84957886224924aac2b303b5254e2f78d7e92a3091c23184a092770ac428681271382033249cc36d06d611242d384ee92671444277490986d6119c22448fd87fa100443348fb856a092c10348f78a6a120228bc5170a1e0e8246fc5a10895234e10b821302b92346108821502b910de8de837c86170c2c21b46a18e4e1c1a157c2af0d4122f62028f9c9127144c36e4889868200a243dc4d108fd) (q (ReplayFast.packedGroup 6 0x6da062c13f0186073c0e481bf03960d5c2d785a506c21d0c243890d153e26243ef80c510320ac419a858b08c6115c5b18b5b0cce18fc2198629034e2cec0868323047a0bfc0db4335827e1d0c06288190a1a0ac43ef81c90396121c54f8551039e26240df81a70aee1674265833512ea14b45ab801f13b62c7a19ac13f0e86031440c850d037e07240e58487153e15443ef81a70aee21bc44f88d911ce16741588141039e2624061863d06ae16945b1852d002a1d9c38d866b0c5226743a0873b0e5e0cd4363872102191c6e51289508cd707240e78487131204fc3a181cb153e031440c82b10a1a1f7c2a881bf034e15dc2ce852d002a2d8c4378141018618f41ab85a50cd61cbc3e385e5135d19ae0e481cb034e04343848de50c9e3c3a2ffc013040d14b62658128863f14b409f40c58fbe0724243813f039617fc18f80c50a0315dc0d3431f8392121c0e58a9f027e1d0c2d5835d0a0e14042858b5d16be2d5c0d38427161e19ac38d86e30dca2ad435b869116862d2408682f905520c7c448471b884e2c3c0e48b630bfe073c4c48361069e16fc2eb8b1f003e033c419889f094218a43178231167519ae0e481cf1312072c54f85af0b4a0164030876d16b1109e2d78361084d17fe0e481cf131216bc1b0846308c22d8c5ab84278ba219aa062c13f0392072c2438a9f0aa2073c4c48743037e16bc1b0886f1026167446c87e322d2497c26580c516c619ac58d85d1163e2d5c1568974818b04fc0e481cb090e2a7c0a08551039e26243a180c30b560d741ab85af0b4a1934123871b0cf61cc4372810d0b7e0cfc2fe85ff16b2067c4718b5d018a2d0c1548a2312ea01643b68b56818b07240e58a9f05fe109c02c80c4884f16bc2d2842703aa0e042ee48e38392073c4c486831686075458f801f055a07e238dc1c9039e26240e58a9f0c7a0d5c2d2899516ce1cc4348869316ba2d0c15482f712ea2c2a243c13f03960d5c2d281cd090e1cc438d80f110311c6e0e5813f027a238c57485790392069c3a385a506ae121c398867b0e860ac4286871b127e1cf238dc6c5039e072c4bc8ae908c606fc2d785a50b7e176436988bf10de15342a58ae122e22b92243c93f039e072c09f813d12f2238c5748463048e07240d38747090e15e43a180c3037e0434384854f1e0e3c3c3278eff140e2064158850d102a21bc38d88bf0da5281e0e781cb12f2281c6de8021003e2b7c2eb8ab6927f073c0e5813f027a25e44718ae908c6091c0e481a70e8e121c2bc8743018616ac1ae81bf06ae1694314874111ca239c1d984a10b7e2674397810d0a9e21bc2868819127e1b924cec3570b4a17dc3e3493f8cf6238445588e7037e072c2a7872110de0be42838ad10d2a2b92471c1c90396069c3a38487039e04fc09e8979120a15e43a180c30b5e0d840e686670cd618a42df84070e82043438488e311ce23a42a78f070ebe24fc40c8b1b0ba22cd455b493f839e072c4bc81bf05621434369886f0e36115c52a8ae3047a18fc565491585f21e260ea8ad0890f072c0e48b40827f07240e5813f16c22d040e5813f15ce07245b089290b5e0d843c48ceb0cce101c49f82ff0aba18a40e68a57090e33b428682b10fbe073c4d380c3037e069c2c2874111ce23a44378a5508ae08f466e863f186512162c28484880f0d5c2d284068f13073409f8a57090e33b428682b10fbe072c57381cf134e07245b081bf048e118c5b4819d05ee0bec0ba8c7f17e6195439cc01f03aa2f020cec19d08c6091c40a834702ee20cc3de8831032604920cec2470339165e123850d05620bfc2cb819d833a065c4ce459785fe157423182470a1a0ac440a819501ed121e3ef813f039a295c0e58ae7039e269c0e48b61018616ac1ae81bf06ae169439c8597055a0aa45e08c7f163633ac0d384630b0a1e2439886e10a8a24fc3518ccd0aba142c2434789839a295c0e58ae703922d840df867b0d2a1a4c671893f0aae141c3c447df8392072c3ccc747034d165e09f8b690e72165c0e68a5703962b9c0e789a703922d8406185ab06ba06fc1a3884514221ef445587df16122f0400f879919c6245437285bf03f12c2609f8b690e72165c0e789a701862c6c584846319d52da60e48b6103962d0619281a68e73072c09f8ae703922d841ab85a505ee0bfc63f8739127d2c260e68a5703962b9c0e789a703922d842d581bf068e21143de88ab14e633342a2891519c6155c2838b69102929ce3de850b12e9245633d8691127e15743904597839e269c121824717822c6c675413f8186073c0e481bf0396057c2cb813b05e2264c09f85890b2a1634283850b0a1a2e345b98b950946069c3b8885f14aa090c1238b2b13b62e4a42fc5ab03920ab41548b2b168e1a542a247718b560d740e488e911b61cfc35186e10cf61a4442f44a38392072c251413f8392165c09d81cb027e2cac0d3815f055a073c0e4813b13260bc40df874706321dc209fc1c90b2e04ec0e7899302be030c0df81cb06ae169448a813f066e0a8c15882a916a22e545a38b1b1726118c0d387190d461adc5c8857d0e7e239c43784fb0e731a4c39847198392072c09d81a7039e264c23182f10b560d740df83890dc6325c27d8b970e1216fc33d8f150e42235c46c83b310de1ce44a8413f8392072c09f84a38632069a09fc5970276) (ReplayFast.packedGroup 6 0x2da41a280c102ea073c4d381cd14ae07245b080c30bf606fc0e581a70e8e0e3c6758247033a29542c6850711b6338c392869119dd0e3e0e481cb0ae6030c494870d0e36069a1a2c0c102ea073c4d381cd14ae07245b08573018617ec0df81cb068a0ac4154862f18fe069c2c2838f0d261a540908ce30aba141c392877511b2017c030886f17e6068c231861b19d50e3e0e68a57056218bc151860b055a2f041a18929018616ac1ae83570b4a0a7c2d68ceb0e5a165c09040c1839a295c49480c30b560d5c2d2867b071e33bc39680c105460ac430585ad0c5d03060e789a701822fcc11f81750ae606fc39085950b1a06d43b98b69068d1c8606183570b4a19ec1c78cef0e5a17d40e789a701822fcc0e68a57125215cc2d581c903961e5c66687210ab6155c0d18ce30702130439cc6770b791c860e789a7039a295c0608bf30f2e333402f823f0cf605d40e48b610ae616ac0df81b514121f043b9801f142a2f040928545032a18bc3a58346871f073c4d380c117e6017c11f81cd14ae07245b085730aba1c84317850d056221940ca838e8e4319ec0e789a701822fcc11f859719d61d240ba81cd14ae15cc2d5835d037e1b945b4829f0ba22f0466682ad14e60d1a060c67b02ea073c4d381cd14ae07245b08573018616ac1ae82f702421d242ae86550686090c1238bc119d60a7c30d862f19aa143422e8061018206143e08197142a049232ac2f70242073c4d381c916c2030c2d7859719d6186c66a845d00c2195422a80cb011e02440498c3319ba18fc2254655839e269c06182f70242165c675861b19aa05d43e181808b2f15743a481cf134e073452b81c916c215cc06185fb0b560d740df81cb0b2e118c31786e516d216fc4ee889f11420ecc41987211782151466681a70a16161443442f782ea073c4d380c30c3218746758cd500c2156c17b87c301810bde0e789a708c6091c06185fb0b5e11541d988310cae023c21a8629089633720bac57301860cec19e82fb02ea0bdc17f8bf318fe33bc30c8ceb0e72073c4d38463039a295c06185fb0b56033c32a88330a0e143444f8ce30c5e196c2df8ab48e732fcc63f81cf134e073439c8a56900f1c9422e8592850f091c23182868fbf072c0e7898115ce15cc061823f048e2b1430c873a8f8f185c57d477788c622bc4ee46e98ae61db4061870d0cf617ec0e481cb039a069c07881c903962a7c1928579039e25e43a185ab06ba07340868afb0a9e1c7446788d724a20ecc39f87410d4618a437185bf13ba2ba42e985d10dd22ada3b6c0c30e1a19ec2b985fb0b560d740e781c9039607340a1814912ee26fc0d386f30aee0c6439e8ab105e61c7c46788d724a20ecc39f87410d4618a437185bf13ba2ab42e985d10dd22a5239ec1cd039603c2137c1c9039615cc0d38aab062e057c33d81bf059a2bf4169869315a60aa4422923904dd1cee0e481cb160e04ec5c946978392072c2b981a70b560d74371815f0186073c0e6865d0ba6174401f873b0d2e007c01189a88e7707240e58abb02762caa38dc67d0e351c8600f82ad019e05d452a471b8b560d7437181cf134e073452b80c30cba174c2e88bc10dd300fc00f86979b7a36e43998db08cfb16bc1b0866d0daa1a34334466b8be61dba317c5730c5e33b2090c5730392072c090463786321cfa317c1c903961ba2305c5730392072c64d8b49027a2b522c5c80711b515ce0e481cb02da38b2296c42922dd12862f9865d0c89121e1238463118510ce39986b0818707240e5816d018638b2203c20303b10cd64468636863f19f41fb41678bd2182a09fc4cf02cd031606286ef0dda2e62062c77716c1030e2d5835d039e07240df81cb06ae16940e680c3027e03140a48143137e25dc19a8aad0e9a091c231831f080e18a40d3899d06321cbc3a08ab111c22394928854f05e622ac1d988110e421284286867b0b7e1b94557442791f2219a203c31f039604fc0628149039e07240a18977066a2ab423182470e9a07344df80c306ae16bc2d284070e622ac42a782f3034e1c2418c8f070bfa2a8c21385070a162a9c8b88aa0884f07240e681cb137e16ac0df8811102a494415182b10e7e2a7455786a3192d101e18f81cb027e03140a481cf0392050c4bb8335155a118c123874d039a26fc06181bf0cf6101c558854f05e61c8446c886f0a0e14345538aaf0d2a2a6c0d382a90ae5101e33d831f039604fc0628149039e07240a18977066a2ab4231874d039a26fc0df84070d261a5c5578aa7056214342a588670ebe1b4c2df873c880f16941ab831f039604fc0628149039e07240a18977066a2ab4123874d039a26fc06181bf0b5e0d841a78a9b05da0aa40d38319068e295441988e90e8218bc54c8235011e20c402c842304362a8c031819e866b04fc0e481cb0a0204fc0628149028610cc19a81c90396240c2d783610cce101c558854f0e92073c4bb81cd137e030c0df859d0996109c5508021090e2abc58d803f0e1236f2243c1c9039a072c4df82b10251109e21981c90396073c4bb81cd137e109c4ed8aaf152a0ac400f8128886707240e681cb137e142c2868aa1084e2aba19ac0c5039204fc0a481430396240c2d783610cce101c55882f30e9218a40e78977039a26fc06181bf0b16115c2308aa5154218fc21381a715322abc18c823d0562))) (q (ReplayFast.packedGroup 6 0x1e9c92881a281e307240e585730182032c0af8aab034e1d1c0bb819b03262b9c18b81cd13a616ac1ae81bf01e206ac317819d101628449288a150e7e049c35185070dc21a4458141ab8a1a0ac450b40f182ee072c06081c91556073c4c0815f01222b3c2b9819b011e032c5738317039a274c0df801f00422aec57880f10c5e1d2c158880b24a2069c0d1c361069e1fb43a041778396073c060898103922aac0af85730326032c5738145062e07344e9863d037e0d5c2d286e7059a1cb40d387470de209bc317850d0562284450a8197024d057e065815f03960304573857303922aac0a28317039a274c0e789810c7a06fc1ab85a502ee1b9c166872d034e1d1c378826f0c5e0ac43b48455019a065e00a89ae82ef072c0608ae7039a274c0e7898102ee007c55d819705de0bb459b8ac4832f07340e580c113a6032c0e7898102ee007c55d802115e203c431782b10e962b9c2b981c9155618f40a280150ece0c5c0df8347101628443e692510ebe068c06181cb01822b9c0e48aab062e07344e9857306ba06fc1a781a714de16140d58b0501f2065a0d1c1cd039603044e98abb15e203c431782b10a1a221457381c915560c5c2b9863d06ae1694396867b0da6069c2c28741144a1732078c1cd039616ac078854482ef032c0af81cb01822b9c0e48aab062e073c4c080c30b560d740df80cd106605dc0d1862f0dc206741c4870d15a6364c17683468347072c0e780c11302057c0e48aab039a274c1ae834f127603e407d8197852e2b6a0bbc1cb039e03044c0815f019a1e44928883315ce07245558317039a274c2b986a302ee18bc49d81970e7e069a0bbc0cb0396030457381c915560c5c0df819d03460d1c17681768347072c2b981c90f3106760e681cb0182274c154817782ea2b4a065c15f03960304573857303922aac0a28317039e260409080cb0b0e15642aa81a3160606040d3870902ee08340668791033a494438a420d839a072c4e981cf130218f4010801515e230ec0dac3811da106760c081cb01822b9c09082f30e9207245558317039a274c06185fb0b560d740df8793106622ac1a3871f056219ec370862e82ef07240e580c11556073c4c08361069e023c0488acf046a03040e581c91556073c4c08093160202445678573034e06040af8ae7018617ec314863f090a1aa439d40cb839603045738121039215cc0658176830307240e58573024203040658ae682ef072c0608ae705e61d240af81c915560c5c0e689d30ae6030c2fd85ab06ba06fc39188cf11b2236c9288a5505620aa43178ad3034e161439f886f0d46141c5a286e082bf072c0608ae703922aac18b81cd13a6073c4c089070ae6030c2fd85ab037e16642c7845d08c6068c39d861b0c1a185c090827f02be1c8c46d8a55055a0a8c1588abb15b618bc2e9865282bf15cc0e481cb01971bb40d340c18ae603040af81770946032a0bbc1cf039215cc060813b1326030c0e5874d0e921cec5cb86170c322df404680611b05057e0e781c90ae6030409d8993048e1cec06181cb047e067c30d8b7d0c3213ec09082f10bf6031419f88d90ee60602065c1c90ae6030409d82f102be06fc0e583570b4a032c2c4858d0a0e14342858b8d0c5e2dcc42f81a714aa1dc43738afd0d221cb2065c1c90ae6030409d815f018617ec0e580cb05460ac41548b510c5e2d1c0d38175024213ec3848afd067e2364467925102ee15f45c886b70d2e1c6439d4177839e07242b980c10276264c0df886f08c61cfc39d86a30d2d05d606185ab06ae16941c4869314de1cb2065c1cf039215cc060813b13260bc40af80c30bf616ac0df81cb0b5e1da452a8845068e0ecc46d91690f7a29cc5b98175019605dc40a84fb0ab6155c0d18129171a185c00983810e760f742df828682ef15cc060813b03920bc406185fb0b0e05dc32b873b033a073c0e48573018204ec4c980c3039618640da819e82ef023c0e48573018204ec2d786290876112c5c240cb837e0304178884502ea295446d876908aa073c0e485730276264c06185fb039605dc065858700be01840cf81a30c3a067609080c50e4505d60e781c90ae6030409d899305e2030c2fd81cb08ba118c0d1873b0c36067c02f820c818315cc061835d039e07240df81cb0b5e0d841a781cd12522d8452b89a702ea03041a2838f0c5e1d2c28682f7034e0c942c2819d19d616542df86690be616b466e85e318661dbc11e8091160a0a5430545ad837e15cc0e48b61039e269c0e68a57071e18bc3a5850d068a05d40e580c3034e0c940ce8ceb0b0a03042fd8457012605dc11f8bf30c3204842ae886f11b21c920bbc769102a11540bb80ca85ef073452b838f0c5e14343a5834502ea073c4d381c916c215cc0df81cb05ee33ac5a0819c85ef07245b0857303962d0417b45978ce6487a17bc38f0c5e1d2c1a280c102ea073c4d380c30bf606fc0e582f714aa195446d8bf300be378c04686170242157439242f7839a295c1c7862f0a1a1d2c0608175039e269c0e48b610ae6030c2fd81bf039608fc5f982f70c36048466a81a70aba1c9422e85850b2516563a585fb11461b4c67788c10c32295411f8bf2871f0d140608175039e269c0e68a570ae6030c2fd85ab06ba06fc5b4838f1b1a1b942df828719d60a7c2e88bc1007e007c6da438f8ae6) (q (ReplayFast.packedGroup 6 0x6fc0ba87770b3a2adc2df8757032a0494066419586ba0d842ff4177818a15cc06087430a1a073c0e580f7027a25e40908ae908c61d2c2bc81bf0b3a1d5c06185fb0eee16fc1588175156e091c0cc8321063a0334565860b002623ea090c1cb018215cc07b813d0af203143a1850d0e96030c2fd81c9037e05dc0ca8ab702421674434886f0eae212446c81ab157a068c5708617033a066c08641ab82ee072c2fd8619021a09043c441a3839e072c4bc85ab0b5e08fc03180cf081a004c010836f15be17541ee419d82ee17ec0e5861b0c2e09fc391810c824303042b980f7027a072c0e78979018a1d0c158874b0186072422e8ae10c362af411f81a7064a048407f4195818615cc060813d02ee073c0e589790af203143a182b10a1a1d2c0e481bf02ea11745708617021a06540cdc6eb034d065609e81cb039e25e40df87430af205dc0ba845d15c2185c086861b04fe007c12185fb01fe1c8c0ca88d5142a049a0bbc1cb0a9e1534086861715c105d600f824302bf04942ce8757019903fe0e781cb12f217ec0df858f08ba2b8430d861704fe043452a88db0e4503de062857301821d0c158850d0186073c0e481cb13122a7c2a880ff163e007c07b845d08c62d645b181238c36067c17d805f141103fe0e481cf131215cc06181cb01fe2c3c11f819f0c362d6422e80f681ff03040e481cb153e15440e78989018a15cc3a182b10a1a1d2c06185fb037e069c2bb80f116ae032c09080f708ba118c22b8b5916c62d6c30d86170bc6067c0868b3b05f61c8c1918d6c81ef15cc06081c90396069c0908577153e154406287430a1a1d2c06185fb0b560d740df83570b4a0d3c0e6886f11b20cfc086872d0bea29bc387867701ee03e414b84f301fd04861ab85a50dce1cb457d40cb8392073c4c481bf0b7e175406540f18042118421340cb8eee2d8a062c0c10ae6030c2fd85ab06ba073c0e481bf03960734065813d0aa2050c4c489e516ca031409085450dca0a7c5ab85bf01e22d8c285874d13ba227c280886e824303140608573019604f40e4814316ca154406185fb039616bc1b0867b0e7a069c086857715f60bfc39288cf24a2048419c8b0f0e82174c3148668824319ec06585730182050c09e81c916ca1cf408682ff0aa2030c2fd872511ae0ecc46792510396069c57d8577018a073c4c485ab06ba048419b873f0d461b8c2df85d301e2196c5b141218cf6032c2b980c1028604f40e48b650e7a043417f8551018617ec39288db11b2072c0d380c50e8e072448681cd13ca073c4c485ab06ba06fc1b0834f14e629545ab83230bae2cec371866d0d1a08c2062c0c10ae6032c09e81c902862d940e689e5039e262406181cb163e007c062870d0e7a069c57d86031b7903162b980c10196050c0e681c9027a27940e78989003e090c5b2890d018617ec2d5835d03961b8437280f10242033c02f8061033e2d6430e86150b7a043435a86b30ce6031407f811b1c4d04860e481cf13120d742d586e501e216fc0e689e5003e090c15687951066285444f865b16c617440ba8b5681e3118c2308b630ba22d5a065c0c10ae6030c2fd85ab06ba073c0e581210dd203c437280cb02be1d0c4bc812302ee118c2308ae90ba22b7a0bbc1cf039625e455b801f048605dc0664123839e072c4bc8ab7003e0ab40e48a9f06ba16ac37285bf0bf6023c0c9809315c6066c57489dd113e1ef4091419b839e16bc0e685d10cba00fc2268d99030313b41d04177839e072c4bc8ab7003e090c156835d0b561b942df87951066285444f865b15d2174456f81758a1604a20afc35d0b56030437486e50b7e03c435185730186073c0e481cb039a05244bb89bf02be2a541568243003e05d455685d10cba00fc5508db10a1611840bb87e303ee060451580cc830307240e58361069e023c1128237153105de0e581cf039225dc23081cd137e142c2d78833101203341da808f071610e42268aa482eb07240e58573018205240e78977018617ec4ee889524a2069c3798636819715cc060812106ba16ac37486e50b7e030c2fd80cb0a8a05d431e81cf039206fc0e5874312f22a7c5748adf028e15e43a6824708c627742858021113e20cc404886f019e0edc2a6854b002247020bac35d0b56030437486e50b7e15cc06185fb0c7a073c0e481bf039607340a5814912ee26fc5568aa10e9a091c23189dd0a16008444f83b31066202406783b70022001c411815f10d2153464e415f818215cc0e481cb0a0104860e481cb1032052455740f1818216ac1ae86e90dc1032e06085ab06ba072c0658aeb0dd20a7a065c0c10ae616ac1ae81c903960524557876d053d03062b980c30b560d740e781cb0182241c57389810196090c1238abb0e7603c4317829f0ba619f437140f18182032c2b981cb15ce073c4c082470e7603c41218abb0686072455581cd13a60d3c2868121024e03e407d883515b5048606080cb0fbe04840e581cf130208fc56280c30ae62b9c123873b0c362be42ac833d0bf61ea445581810e4504960c9819b0856049a078c1cb039e26041218abb039a274c1ae83610026008457885d5040d032e0e481cb01822aac0e689d315ce15cc065815f032603c419d82ed15a605d4317850d024a072c060815f011e072455581cf130202445678ae70ae6069c0bb819b062e) (ReplayFast.packedGroup 6 0x13c2998a670c17127c44d4603945a03da2ffc4291951178e1d2803c8ba3127c43d45c5808e001a2e0c505238e21ea2d9c4d1093e2cb428245ad893e1b022d4c0470ecd16768d6809c8b33054c3dc87fa8b2b1b1c26b8285145d163e3fd82628b1b179c4d745898fb61f2a2a9c3ab0aa5161e83585e920c516162f489b68aa3154486a457997921fd22bbc0d1010907fe0ff88008ae707ac6af455b850609122abc4d1239214122aad0c50bce431a2a9c9c50d9915462f390d68a9b21445219249028a042a2a5c7fd119915261d583928a8b127c143c533009e0a1a295c5a1088d14a6126815c8a4f13441cb450d89a2286c43d450ba37e0482283ccc11039141626883948a0305742d584f089f7106c0bc44cb88c203ba253c04f1fa1128e27483a0890f060c07744858bd61f6a231c085163a022a230c2bd0a2a481222ec1cb039e021222bc5eb1fd9115638986f6831b0634077444da35211fa21dc82f072910ae1e18038881b1b1c12043e5839a072c07643c589ba0f141d043b78a660fda1dac3c3073d0ece2f78fee871f3fbc2f68ff4871313741d04367899e2db21afc3c509c60e821acc40307e10d1e0278006868b46c444d434389be12ac247433f823e03ca19ec6c516450b36166914a86730f241d04337a492041a192c533009e461a191c3e509010c865fd83f6863b1a042e742ff951221fa17dc5f11fe90bde1f183e7050d0bc6261817685df14c42f891b4859b09ec35f42b184f61b0a156c2d30a6a290a14fc2d30a6a24ba146cff50bd23fb2143c549090109fe0268a6884df17bc53542498bde2902123c1d31115090e2f38a1c8483074c38b423f809e2b5a11bc1c7090d08d60e98552814317bc050420d809a255a0fbc5eb1761062e029818a836b074c54541ab809a2daa0d3c6711885069615a8954834701142d9419f8bee42720cec5f70c85066e1e78a30833317cc1ac41978be60d7a0cac04f0b8905de33986c282eb0cbc560415f8a322ad20a1c51d0a8905061628366827b144c2d4412788ee1412092c56d0a51048e29184c30925048600783b106f9043618785690e5d03fe32e85da81ef135c1ca40f1911e1f52066c5630e59032e124822e818b08640ec40c3824e0a3440187a681831cc490f872c80bb07240e58573034e03142b980c100ba050c0e481cd039605244df82b10a1a073c4bb874b018617ec0df86f30aee0c640658ab10a9e0bcc39188d911b621bc52a845d08c608fc5518aad0c36067a065c05d063203042bb86f3018a15cc0a181c9039a072c0a489bf0562073c4bb874b018617ec2d581bf0b5e032c2a6854b15462a9c30b861d155a067c12382ef050e29542df85c111d22a843a0873f070218b435283d7154a0e6455440cb818615cc060805d0286052406583190aee1bcc06281c9039a072c4df82b10a1a073c4bb814b0e9618f41ae81bf069e20442ce925109961d0439f86a30d4e2a742f78197024e03e414b40cb8396073c0e4897708ba118c551861715590176062874b018215cc0e781c9037e072c3a1850d0562033409e85511312069c2bb80f1018207240e585730186017438680cd027a24340d38577039e26242a8867b018a1d0c286874b0bf606fc06583fb08ba018443785370a6623646f48ef10e3a023433886130219032e0608573019a04f40e481cb018601740d38577039e26240a085510cf603143a182b10a1a1d2c2fd8b590196048c0e481cf131206fc5b18463084d032e0e48b5916ae073c4c4850d0e9618f42d585af0026007c00a8b1f0ece30ec06580ff07ba22dc1c0925f094e2d72066c0c300ba1c342b980c10e8618f40e781c9039625e454f8147019a008400a8adf01ee15342a5852b15c230ec0da8ae481ef03042b981c903962a7c31e81cf12f21d0c0668015028e1d9c010801f018601740d383250af219ec06282b10a1a1d2c2fd81bf01ee03fc45f88c110de295422e846315c22ba430d861704fd03fe44282b10a1a1d2c31e81bf0da61734512848681ef072c0e789790ae603043a180cd00422b7c00f8ab7048e2ba42ea8194819b07240e58573018601740d380c1153e15e40e789790cf603143a182b10a1a1d2c2fd81bf019a03dc57480ff067a08fc55e861b0c322b84403810c81ff072c0df8743039e25e40e48a9f0af203dc574832502be117407f87c715c103de123846302bd03362b980c300ba1c34060852b0a4e04dc778405d818a15cc0608743056214343a580c3039e06fc0e580f70af204f44bc812115d2091c231805d157a03340af854f0a9a043430e8ae0819b072c060857301ee04f402e8abd039e25e40a38743018618f400a80cd021a187457083e3135d0336060857301ee04f40e58743039e25e400f8ab700ba2af40908ae908c6091c2bc80c5056214343a581bf0a9e16740bb891514a901760e580c10ae603dc09e81470e86030c1ab85a5019a153c2a6854b0a4e04345708ae50e5a18440ba80c30ae6030407b813d0396073c4bc812115d2118c1238147018a1d0c158850d0bf618f40e481250326049c3d684550766069c06786570c5601744d7417583962b8448281cf12f218f4010801515be30ec2de83810cee3b0a092c1cf039625e42318247034903360e781cb018215cc07b813d12f204845748463048e15e40628743056214343a580c30bf6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x487c841429f8502003c33983b70c1a182c42c87fd2296099c14f8ce91eb10ede0e9829f0d26441214fc36b243d08fe0c2800f002208fc8528f931e92183410180c5214108fe140801121ce183430588590ffa452c1338fa112e2438a0c2c151030a1b5446b84c3164506160a881d3030a15141b5867303a60d1c421862b243e44120c2c1d30a8a439a0a8c459047e003c14f8151030a131c1db854d1e99131e33685330a9612021dbc28110a221648aa87fd19cd06162998184853f116411f800f00221834305885110b245543fe84c70e823e6c85b88c31e99054688980110a66013c16985f102a20ddc1db883f0f6e1fe48d88153119a09920a8c5f102a20a7c3e582ad04ce100c14088e0847f1f7c11f866d0fb6152e24a82790ee908fe8898533009e0b4c2f884fb0f863d2c1e4823e898f14cc2f8800288b314cc2a5800f08b223640c2c5f1098e12540c244598022439c24f860d0c1621643fe845904ca452c1698267227625c47df445981f20a0435b84592151152e02781d30cae15142a5418585a6061232bc66d0a66013c3ed84950eea099c2ae90a905a617c40c2455d83a61c622a5d13d10be4292266c26701e902fe38880be898f1b5433682d311ee21643fe826504f61af222cc2d303a623dc14f885904ce1ff44b88265050217147c941858cda1dd446782670e22098c2a586f682a3133426381d30a6a0b4c47b829f118e214c42788590e920be43da91750ffa099408085c50cae0544000855d06fe0df422c8184927719b44d846398c72222a497c7272461245632e85d8921f0ea4861490d823e046a483c82b105e1fe4482c76b19e10976267825c9117458c8aa839311160792481c49f167920c613c869e866f19bc418412982520cda47dc4d111f60fb41f7860e91f7074c49283e9046923e62da8323135d23a62f790a28007000c00091b506ee45ea473c69321c5153613c8ce88293479c0a4810a889b13442a6848284bb113423f885110b245543fe825d1a1d1d061408ce684bb099c12e8740889b133c226919291cb143c35f48e38382071408148e19f3225c485946678bbe096433348db899e11fa46cc27919d23db2282c82d10ae14141ba887a91af013c299823491ab441c4b88fac8b8b00442e248cf8cda1b5434c44558bd2115235bc6b720811c863fc88c90e42098a466c10112c51c8639086f69187080c06248c18be243aa45fc4d10a6210bc8e548078a66013c8da880722f522de393861e8c5f18bc3b348af8bde17c483b48a38bde17c489748978a66225a450c25701c1227e2f790c6912b17c481b48918cba177240ac54b0df11d4e34d87531029222e0f58d8490df25c4062886984ce07ac4ff48678bde43c2317c4d30c5d219615a82948c5f1e9442b862e90bf0b4c27d48498be214b2422c4d3050a074c3b0823523ce1fe408581491a7d10ce2f684328c73193431c424189a60a140e98240906b17bc29643af83a616c427d91c1187608d40f781f3059e0b241d78497899a125a419c7270e0920c6393869e903b0a0c8d34819801e3d0a40ac5190dc5202e269847f0f370a043cd4809880a3e5a296c5b510ae14b2403c377135d200e2a1805c8a5b245c299804f0a59200684585ed21091fce2f890f68fdf064c0a947ed85a643da3efc49f0fb7074c14347d58be2444a3e6c5f122111f2e2998bfb076d13ee0e984fa8f8f0b4c88447c383a6306c3b082350d231ed43fc8690894f013425347c1893e1952329c49f0ca51eb60f580c48f5347d426d452d898614b410547998432293a397c49f23690b362618267059910de24f84370c150926026824882432084090463f850a1cba317c62f17bd090631f8247048212543cc47a789a60a140e99191137a479c8d88bdf0292120a3cdc85110b245543fe81e712be343a2d4c0110b5102562f38094892f126c24b88148f331b1457f4433a32222c42194797a10e42243cac49f0cf91e4e269844d1a7d1e260268fd4812b193c04a47778cda1dd636a869c8ee710a41ff477183d634aa3b6c6d50d751da620183b68eaf14dc1fb410d8daa077434e810d0d351d0e222895c8e8301d40f3473f83a61cee8d7873a8e7b01347f4473b8502091c4af81e68b471a7c34c82bf0b451cbe80d828120a91c8638887208e4b360434e472184ce1a7a38fc6c50d351c763f9886d16dd1c6e16382648e330a045934695809e064c21a869489f70a044c14413882613ea38bc5ef10fd1c5622081788e1b3f5422290848b33166413243238002208442b832306fd1bc602790628a0f141c1bf46e98bde10d48b746d38bde440a366c49f22091b062f785b48d6f0a0485046b58fb2079a359c30f0e0d1aa624f90c88d2b089434a459b886a166a34ac5e70d291a5e06880868d2b1e6c5bb46938a662922348c1530202099233ec4d3050a29b4431467b90ae22ca1e3c3c7074119a6196822e8cb71b1c26982408caf243c240465590b2208c329ccaf06f918fe2698b6c8c7b0a048d3463785a643aa317c147090518362f5860c8c57013c29985eb22f90ede02783b68c3b0d1c42c86128c1b100c30642b985721b9230cc32b0371185e2188bbd11890fae26889af0b6a20b442b852707d6120a30ad03702ee40d22bcc57904c9184e268891684531fbc1144611893e2db22c5c3a90a090b662c582d88c1b) (ReplayFast.packedGroup 6 0x534740812b1c8a452c3fd885708fe1204261811704f639a48a587f5235a07140e181c70382055c47889650016028c0218def013a10a410584311cf1055e291827b1cd2452c3fc81d102ae0c14526818302aa37bc6e580450ec200449018e70860b14cc715415782ae0c1490942899c56000c734417584f6238c92487f502ea099c8a58e6882eb09ec144414d84f605340ba8e0f0513076c0f58e4511c6479c3eb81e682eb05343e7836d025603cc07684b3095e12d47388e99001605d40f0832f1096063c8b581ba83c303b407981c5038e07044b3811700e204f438283110cfd05d60c18d2302aa372c6f781170022130c274820d1cf105361338e6906da07140e181c104f605340ba828901d626fc0f08e0f0016044c0b081631a8e27244e98ea706161bbc4eb428984f639a40a681751b1603bc753830901de362c0c1818706da07140e0800b0512055415089e513e204dc377872d13ed07860e281c10e1905d613381c5038204ac3868e0e829b099c734836d0386070413d8e2b029a03a407281750a4607843ca814e83c31ed43fb914a82eb38ac73481c303821244246867702ea056c75382d3153d05367348e2b04ce0db40e281c3038209ec0f089bf0f2a05d48a587fb0f7205340a782d30a46310475341e19cd20db4075830924261e7c2b28ac70f3605d40f0479b838a071c0e0879a8f3f38ac0e281c10922123433b817524663a9a3cdc9670f2f01c4005467f838607043cb80e715362ac433f8aae8f2f07140e0922b13c11e56023804b1b9645ac6f7479380aa03b43bac30d0e091da6456915522c6133c1418b9f198d1cee3c08821005604a41be47198256256a386d14b0f3e040a382c0ed01e615ac0c7455b899e156a374c3cb0bb91b4e1408b148d6f012c3f746b18d6242bc29b904c8d6314c4299905685530aa408541b9837202c2357c12b022d096e12d80de8d4319c42484691a2961fd48b180f68cb3147436e46578792080c5c1462f8cba15a6311861f061e15a4396462b8bee1c1230ec3ad104d185e235839e82ff05fc13e4579900a0f5a2a5cb190d391516024840507ed125e2019082890b0b84195816a88e717ac841417f900a05fc248445985a6422a045c0eb0115113613d89fc875f12144f743a7878233142ec433fa1ae089483d42cd844a431a156c18308c50a7e02686e884e3013430b42378e9a08da050c04d014108fe2f586d283f317ac6b541d3820e08fc8a54149830603b2094c11f102d000e0018129075214cc2ab4129800605240949080828b0dac8b5400380060ab414f81f906d6051400081d322d63f5429986e9210a1a4c4249083211631440cf879680070a7c0a5828103f20dac0a281d30016014416680030a661a4c424910914f61b34138400383a614cc34986d300050b360e986931fd90ab60a49081053e07e41b5800b00a20a040fc8145000205247f5853303260284138859921f6127c16990fd14f6440214fc145002205247d28f8d027207e41b5800b00ae0a0414f8a5109860ab40fc836b028a00447d785f702f63eac3ca819f1f590a7e0a280111f5214cc2f7800284e3064c000848110a2214c42c92490f6a1ff432c814f2296047c0b989b48483077443481d883f341f40a281d3030a052c473418580223e820a2c271009e0a7c0fc829f04820b4c0e98145068e061488a871714f6443214fc24105a60b1c299804f03a60a7c84586730fb6127c84382cd036a1ba442190850c5617dc3509082859b19cc72381d31faa20d4842870d0bee29441cf819d09c21c3c38384730ac605e214fc04f02a109c60a481d3009e14cc12082cf059241f48708e7d1cf215742d883af050e235c15381ef07fa125a120c533009e074c46b875d0d221d820fcc845211105462ae895f0b61052e140886e828f003c79841298252051a0a4c1510b7e052400781291e86080c0ed827900223e3484380c50c1a420a094c00f09a20a0428287d90ff645440f38265229608ec16482a703f21f8c3ee87bd247209c42e885b310a20e9c094414982a2074c30e414789a20a040a4844d0296051c2bc4149850213440e98761046a052427d423f84ce0cfa0c2c1d30a8a44420a8c151047e0a7c00782cd06d611642698285055a0614845866f02f617941204459801e00442a542cd81f20a6423c84f721d2134c1428921055a236483e87a70bca05ea14fc23f02a20a7c26988d6828b134c0e9862f108a1fec69f814502960aa6924885109050a7e84481d30fb6013c1a384950aba13ec421826705a618ac88a8337220d08fe0a885bf047e127c14f82cd0022003c2a584d3050a1e4c23f82cf0592214442c924922aa22b43fe810711c6452c154826708b233a47a1454b9ebe3eb4263c3c9040648440ec80730075116635886af1796079c3a3823b101e1ffa166c7df047d0a7e11f849f02a243a4405907c828b2f7c0a28844847f05448889087030b134c3cd891682a305443398185001e08fc36a8459053e131c20185eb0ed21f2c41f84950ff246c43ba82cd122d131e1b58673076d0a7e3398281098e14cc140829f0e4e074c53d86d30e75116622c82810a9a3d2222cc6730a660a7c3938459098f100c2f587690f9620fc24a87f9183a1dd222cc54d1ed50a7e467893b092a099c4a2423f830a054411f829f06d619cc843860d076f)) (q (ReplayFast.packedGroup 6 0x182416385231d0627ac73540238726001c4174021803e16bc224834f01962704244835d039e07240e5835706c2073490a8e7b1be210c4010898f12de019410c80871d1e0fec2f585c303561de41d284c301fa20ec7089155023609ec0f381eb004600fc6ce40659cf610c40e581cf12fa07241ab83610436373436987e5080a01947398385074a2bd2369c5f30da500863ca84310392072c1ab8361039a1bfc0488aa50042086c6e685f300c21b4c5bd4021839e072c0e680208f2b10c40e781cb039a289c4d08795004308640438e8f07f617ac2e183a5004200e46ce4795839e26840e58acd06ae0d8410d8dcd0be6018462686d38c36191a244c01f06ba073c0e583570b5e0d841a781cd088e08c44ec848904323a5490a8e7b1be237342f7886f044a2b344d080bd00c236744e385c289130d841ab821b2406284a00fc48905360dac172867723e2007c74a429b86ae16941a7829a8913007c74a834f06d6072c1ab8361039a1b4c3048053043617cc2de867705c2122402e46d386d6231c0cf88c714f60d3c43b808f01960d5c1b092110f26086c25085ab128613cc1d08795074a0d844a1835d039e072c0e682a508be076c13380ef092a1b4c7258e631ca6397c705867d1cad1b4e369880b1d7638546d08eb31ba20a2c00681f5037d202e40588cd1d35202e77d880b1c392336751880b05061b1c2818d988da73ba47708eed1c323abc36386d2918f0d5c2d2834f05c2150402e4877918e48423e7c52310691c060e781c9088a02ca172c3570b4a0d3c3e7401f803e0b9438088c70c111c0643b835706c2086c172801f06d61c04463c0551be11c060e481cb0b4a05ac2a08701243d21de53082e48c1307240e58357069e1822172c01f06c20d3c314823106d6073c0e483570b4a0b7c02e85470a8619dc90f821b1be20144058429b85ca151c02e401f8b5e18a4047844b05360ffc1ae83570b4a0d3c149801f05c221dc361805d09ce150200fc5af0c52023c225829b06d60d5c1b086730416139c00f879310ff487c10d47938b4a014c3c9401f8b5e18a4047844b05360dac339835d073e073c1ab8361039a16f42fa821b1426117c152801e8537250c14d48778392072c1ab85a5069e0b8402e85410a8e122c8fb816885370d3c31488770b5e023c225836104620d740e481cd053610d45138b3f165e309243bc35d06ae0d841a78876803f16bc314808f08960d841a7823106ba0d5c6ce9215086a089400f4877844a485200fc1cf039a289c4d0801f175921be21784351bf121a638685a50cee1e4e2a18792900710c41c9470d8b4a151c38647cf85be200a0dfc7cf037d031e3e780c68c3b1f3c30e48658f9e291a1d7c7cf075d0d9e3e783668c231f3c308485f8f9e23e22e2c7cf0b8910ce3e784328b531f3c2d442ff8f9e0bfa296c7cf0a590bbe3e782ee900f1f3c40346938f9e1a4a38bc7cf0e2d1cbe3e7872e853f1f3c14f458d8f9e1632360c7cf0d810fae3e783ea8b131f3c2c448558f9e2a2a285c7cf0a150c963e78324850f1f3c14343478f9e0d1a429c7cf1591059e3e7816685ef1f3c17b484b8f9e2a02424c7cf135d08363e7820c84931f3c12448478f9e46d2422c7cf1451090e3e78242906b1f3c8b742f58f9e0bd2413c7cf16d9205e3e7917a901f1f3c50147ff8f9e31923fbc7cf108d07de3e781f68eb31f3c3ac47558f9e1d523aec7cf0eb91d863e787608fdf1f3c43f47e38f9e46423efc7cf10a91f763e7915e8b6b1f3c2da47db8f9e21da3b3c7cf0ecd001e3e780068f971f3c49247c38f9e46323dec7cf16511e9e1d5879a8c5719cc315406b8f9e01aa244c48901dd1e7e02e816b05bd1e6e3e78c3a8e1b01742d581c906ae16bc1a7870c8f2f1f3c8e047958b56072c2d281cd07ca03bc13c84c08e0307240e585a50a86150438081688f2716ac0e483570b5e0d3c02e818b05bd1c360c582e48d6b16942d7836f083e086420e467f8c92105c51a81788c9312dc25d81788a530b0c248c251040d117e1df8d0a887b146c08d430383b60c0c0ee442184ae038a188c1d50d3d0c161978119247d0ace232841f084215b4310425b871a10f20f0c32d0a51075e2d080de80ff11c403f856f08450746299814e82eb11dc12d413d83f60762038c1751c1e04ac038813d092a09e407941bf818e1ad20a6c1ad13f104f60388279029a3a0473481a5027a3a840ee8e45052a0974196832f1cf20dac0058e4503a204f40ba8e0f038a07040958793037e277c6f78649044a3a4a0e8c1751c1e04ac09e81bf00e20744197829504ea0ad40ed41d1838a070c0e088f30f2e26fa0dfc1c5038e07044b38037065e219209ec07102ea383c0df828f052204ac13c91ef03b603b446988d1022709446d740719d3205d4707814d1d0206fc09e8495093e39c409580f301de0da4159830917c63a1c0388ea1052205740fd803704a60762038c12b038a071c0e086a30dbe1b1c4fa89730226002c5418071054211ec543415795da214a09ece9902ea383c0a681c5038e0704095815704ce03cc076856b03ae045c4798967027a143c00581d10cfe13040f0805500e20c44398845f01be103c1c241d782ea383c095815704ce03b40d281bf065e0c1401b81fb03ad0c1607681bf03a2075e425815c83a3094c12b81d682af05d4707827b1cd2) (q (ReplayFast.packedGroup 6 0x2ae2181c431133d0bf61d4837885a3013421886c8802b0054247417fa3b6079200ac01502fd078600a81e0853b00543244297802a19fa130c015060508d600a8412841f005438a41e3802a23420e7c01511a5073600a8650800b005400241cb802a0a720e4c01504c106a600a820e834300540f1417d802a06a20bcc0150341057e00a817c82bb00540bc40fd802a057203dc9ed093e0c82033c5f10a620c7a031c081156501860ec83850c36177202fc21304b2076202ec37f007f45d43ef401d8bde20d200bc3bf094500560e581cf002a00fc02980170109005614b801511e6072c0e680ef092a001c42c801d10f6019a00ec01d00be00fc14b80150ece1fec0e681cb01da099c0e4807b0a4605b416382631d59007600a803f00ba0a5c17e8739000e216400e81cd039603bc1c084950b5e21c4261815e80bf0bf400e81cd039603bc1c0839e80bb01741638297002a23cc73584fb1c8d017601f81c9039605a200fc4310ef100760308df100ba0054479801f1bae00746ed84d10419007e02e806105fa19042d585af002e112449d801f012621a4479893b00be03f40e781cb10dd017617e81cf039a0a9403180671b9a005c49d8297002a23cc6ce80bd00be03f407d805d1cd5019e17e87391d05017e0e781cd00be019c3c940639be2018601f80550392072c0b58297002a23cc291807b003a3a0c26882351cd5007e0e58925003e018c0308ac280f701ec14bc9b3007e07240e5895680f70054003807b052e216417e81cb039a1ce43698ed4852f130c1688017052d0b465dd82fc852f073417e81cf054a0d741b0820703b10a4e467802480f70b4401f8015039e07240e58297052601544d2807b000e210c1a78701016610a41ab823510ce0fe21abc89f07f10d3e00a8ed5046a3ab214bc01d13820a5a172c7fb1a7d0b4600e85ab0b4a150401f81c90b5e062c4d282978c0a1254741801508f90a4e028801708b9057e23f8e828203202c293405b885e065201fc2e5003b1ce417e401585fa1ce40e581cf002a005c5df82e4803308fc1fa4015802a373400c82fd0e7223cc32085ab001a369c02d803f077a057c6d284f107ca134400e810080b700346d38da111e619042d5835d069e0a5c2798db909a60a14080403f85fa0e1439c870c80330bf40e781cd07a6080c01f4015802a373417e88f30c8216ac1ae81cf0392072c1a781cd0e72006414b84f300b500660af801880b7007408080fd05a2016c4b5415f8c820d741a78292803307340e580ed01de057c00c4101839e072c56c805b1345007647981cf0392072c0e68101070e016c4ac401985fa1ce4320835d06ae0d841a788c711e2256c00b8501070a117c0ec401591ee005417e827d092a0e144798019003a36ac39c84bf1b4e36846da867d1b721c364ad88c687cb23cc32085ab07161344278870c803b0bf439c81cd05fa073c15286410b5613c438681cd05fa073c152803f128a0f9200cc2fd039e07346ca8739054a1f9200ac1c9039a007400a801913cd1f961a7835d06ae0d8468a88f30c8216ac2788dd709a21f924adc67305fa0da42d785a5243e108a4a2c1d511e6256c2688e53128a3aba4adc8f31ca2251475648f79b9a0bf40e581cd01de0e0400b893a90d31ce427847e591e619041ae81c9069e37441498dc705022d3a386c1cf0392072c4c8805b155104ee09d8ad88d6b0ea43cd42fd85fa39cc35a85a50b5e107c47b841d0fca014c434921f0e19255e021816a92ab179c2da49518bd216d2033c06712d11e4e0e781cb039a017c4e1806312c90bf673982fd00221e4a4a2c2810481250e26887ca85fb1e4c20280490396073417e87969277250c49d405f839607344e681cf039a286402f896c9287073c0e481cb12862a8c02f898c9287073c0e481cb00ce018c4bb4793839e072c3c98dcc927f00443cb43f787ee210c00880068f3f134c3cf493b839e07240e58b33152e01844c24925839e072c4d58bff00be2bda47ccaed0eb91b262f886c88a0f004420284950a0d23de004845c80d301a43c3875c91e7190470848f18ce61afa00ec1cf039207344c5801d12cd239e8aa87da91c3100c3ff48d9809217ac52f48cf86821d52466c87703c921fe2f7889690ef45543ac486f92fe266c03389ac9017458c3ed46418c8239aa23ec48908f91f960e781cb08ba1ad4043479f8912120a3cac76716491e4e00b808c8c83072432081cd06ba04541a7811709d60a5239cc1cb039a12cc077471b813e47ec0f246ff89862c4202ec2350ece148c3fd871b00b91b4e17e84808c833a0c0e581cd01de0f9424a82670392073408a811704f6130c55c4609877a09f2281c00d0ecd122600388588877001c21d429b88121f0a00fc1cf03962664033897c803720f43ae40178036005c723401b803e00241ae81c906ae0d841a781cd022a045c14a84eb147a1e4c43f88c6802f38441f2835d069e0a4c735801f03aa099c14081cd039e00dc021855d1b3a073c0e68017132e00545004017839e073400d801712d506ae363850280cb218c010c8b10fc5007e0e781c90042019405889d90852087400f835d06ae0d841a781cd022a045c13d84c3242a281473d40659c8e007c73d80210912073c0e481cb06ae0d3c05880b30c821e7c2d280650536150c1b6873880cb07240e581691c22) (ReplayFast.packedGroup 6 0x366c04b8e71038a071c0e081df0746009c3d9c001001a026c3c1cdcb0eff296c6f7458b9b360e940888e79038a071c0168341104a07461c981111cf2134470784c3038607042188def12c238ac02781d08747044473c84cf1d42025c73887810ef6366c1b483a30b6e19cc75389511d1a18046e5800d137d0e8e26181111cf2133c3618ea08223025c73881c50382044470783a3077e366c0d4877f23ce26ca190c32114890e8e04b8e7107420c861e4839e835307140e383a5077a00b474381f51c89044604b8e71022206a45dd81191d0e09ec0388d9b07420e9472281c5038e07d463e8293874600b20d4c111012e39c40d4829282af055c71541a9864206a2149c111012e39c41498e2b0f060da40e281c3038e002c49d8155053a162c4b2478386d207140e381c112ce298415b80dd0b170ee423883848527130c0abc04f02ad04460888e2b0256366c04b8e7106d2002c02182930986055e0e181c10a66055c48b4293812e39c41b4800b0086070c0e082931b9614cc0a787b70e290a4e02181c3038e07040288def0a66053c3d991ad15ba0272088c12b1b36044404b8e7117763a1c1b481c5038e39140fa8a8d0016372c0218292822304ac04b8e711cd20da40e181c7038213b4088810f1d4239141418a9d130e2a3415b80e701ba0ee423883828527003414942898be210c41ab40979c8a162c6cd82891c1e1e0c74c800f038a071c4f981eb004a1dec3ac8043012e484473c4097838a003c0e38025068220943c087d903ca152410e8097085237bc47a804f1c551e0e2c58d9b001e07140e3849f0f8239e41d58783004d1f062c58d9b001e0dac00580430caf001c3e0458b8512383c095858b092a127c07982791d31162e1448e0f00e227f409584c30b1639e423f885122c6195c588803c8caf080c5c58e868ba301c44fe458b8512383c1b5800b00e2195c4fe812b09c613b408a858b04f247bc076815509e5162e7508e8706de11e40e281c31d321b7424f86c714fe27542a6c56b09810a2647580111b96153473c836b073a0a222a6c8eb001e366c0e281c109a204148f39249105621442c585d11d0e153474c476186d6002c021876091d723e46cd88eb1cf20dac4da89bf8afe1d624dac1c5038249244d9c1031cd20a0472248f98386070404289b51cf20dac4d98e2b0a6623e24dac1c5038213443ac9249020923ae0e281c7038213441d58105004e0d043ce48e38efe479c47140858386071c021804d009e01246f78e2b1b9603440c1808511d6278c04349b38386071c1ce8dcb1363101403449af893e0bba4d6c1c50382040c4d5c2811cd126a621881c70382269e026809c849f133c5178397133e1a0451c419d8bee0674325824f0cd11f160e281c7001e009c3e28548861b17ac7ac42a1861a0a8203bd1ef04f212d403b80f484e3148c13849a5990e12324d1c701066205a2320c3a90c81267613b80fc8d230a1434846038d8e135c14286028fcb100c3f2499b8752331a4ccc377108d265e0288c3e932b23d42ff8960932707f40ec49918cee0db48f8498f8bca16d24c6d0e321be4174873860d219d262e218804d0c2e20124c4c5a7089109fe416884104fd1aae02685ef0d55167602280bd0b3a1d624c2c191098604720c4c051035a261407e817903112616028822b01a602c24c1c4e71303124c4bfc48f14e2157c28b815c92f311940ae49778a3a1b824bac33917c61efc4ae850f0ace104c0ae4973877a139c1d041d3a3ce1fe40e948e58a3223924b7c48908fd25b620c87e6817f07743128267017d0d561a48355045d25ae2f487e3119211524b4cbbb0e160ef41e4495b8a2e09f24acc24b045e0d2c1034779886a17bc202877892af17c429b8816928b0a0c63e493b82aa283a492c39f12170eec0ae48f78582081a152c12b054a11c414e48f3823e009a478c12b11e10f761d086af022e04bc1ee48f1860a1aba469c12b007a00dc23a83d6837b0ec4463416f82d606f40b748d180aa115a463c283035516262f584030b1121c621789190d8121be21781f68283050435f43c789c60f1a434c0d5010d1f9621882f48f9b1a2443687de8f2712cc6c54775896a362a3a2cdc301dd1ce60c180848e2b011c00687608e1b16842a046fb84b20ad407e46ed8bee1912018c031240d096e229825a8dc746cc51082c317522eea0d4c3bf0352291234fc2c301f915d633885748bab09642ea8744879f0f3c13e462d809a20d20dec32b0379018e2388062858b148416286e084b715ec12d45818e9a0c6431686ed0b0206da0a1d0e121c6193c87240cd8bae050c371866d0d3d030606086fb01991b96372820704a247ba380c301065203f2369c531102d1a0e3fc91b11192098c24086830ded1b2648587e28cff06b408a465185a63d82324d01f2046133c810464190160e4a30bc3fb0fed1816236815c887f10fc0ae45af87a20f340ae45ab883220122d2c46501110c1618281ba8a03045409580e289f712cc00a407382561c64039803689e704ac07680770ee911f600491f088bf06b408b43358c9e0cd43ed445d8ce617dc387442b9e620144790441388ca0f961e5838487930e1423281a8870f0db433b921e87030f2401d436186a60aec382435d8a1e13ba1abc53110690d3e2f587cc86430f0c30b842a863f03b40778267092a)))) (q (q (ReplayFast.packedGroup 6 0x20e034808304151b6e1d482fd1ab20e522c0c34d13450c0e24f830285470bcc2c040c18ac60302061c2a30185152e25c854a8c4f189c36d403392da00ca3b0c04f12ad1d5e02687e48e9b003c3d3459d801a1672372c3bb12b51b4e16186e48c7f17c4369462f8be618ba313c0f90c7d0efe2f887aa86430efc1904625809e1d5a1acc5eb06b11756336876c8a1711141cf44778ac225e2016c02d1d0101c60388d9a80d301a473c4097812e39c21b1c00f0a150c2e1b18419043203144b885d52452076440283850616189c31285f30ba9110e142909a87af1b0c1eb86bc866f110c23b83368e8f11a432544138b4e104c14884ee8d33039408a4337866e02ca270c4e102b917f6195870e8b2715ec34c45598ab21d342fe85930e4519263248747214e1344856474789a6135c84f46dd850640fa36dd0170506406a23bc4770c851a863b388988d3b05f462042df86520d5416f469989fa0e3422987a910210cde221815c857f092c376423586521c1a002c3290009059619b816503aa27ca0b2c92f18a20db411a85f50e4e19bc38383470ac205942a14235866e19bc3938699057e24bc2fa862118a208d41b6836b08de17d4393866f068e1c1c12686a1088e197c0bc424d801202e4059824d0e0114be1b6836b07af144c2784235925e17d4393862108de19bc34c82350db61a74419423598a21c9c3378699066e0afc36e866f0e4e1a6449785f50c4211bc628836b06d20f5c11a852e8dbb0db449785f50e4e188433782590d6b1c1c1a381790d410f5e28e83d6846b00ec01e81750a4208d2297cc5106da0da449785f50e4e1884237852f068e158420f837f0a851a862b085428d3b15840ae462b80221ad2020c3d317c633a410180408c0714ec257848c8997132c24745d1902a34fa2bcc43519121aaa1e8c82110ae194a075c67509250236402838508ce0a72019c363083225c410c80c5079a0f442bc803301d602322e1c3ab085e008a03dc40300f5162e13c80f48373014406881b88a530ea45f744e5880a1fda030c20307a601821bfc183177d05ce1b686750d1901b63c2917500da0dfc0b98a3e814f0dac053844881ef202c07b41b78e8e06da209c5a709e10e8e201881686af196451886dc8487089412143478cde17d441942938cea260a0e3c4b30919071625886a0838709e48f789f30a521a720e0c4ad02b906a633884fa829f12d433888308223119c23a80b2821313940ae410592aa10e460f41038e2246c43fc85f70ce618ac3838523058e298c240409d868e210a038c08300e227f47078e45013a37bc734808300d239e40e281c703820a0408187a10f16082c21489a6813b01a473c808314a23a4c2f789ab038a070408191e70fc5025e04180691cf22914722808300d239e404b8e0f17763a1c0168e81034e3a646cd84b3005a3a0404180691cf215c47348ea11af2231a04bcd9b010601a473c802d1d0212cc24786751cd209f4750828511c606a2041c0691cf200b474080831ce2025c6cd809d0f3a0d040d48c60813b01a473c802d1d0213a470784c3038a07040824097810639c40348e79005a3a042748e0f09ce3a8426181c503820efc4ba8e871c8a0a2c08487a51166218c6428e98810b19dc27d408380d239e40168e8109d2383c261836d038a070c0e381c10106000400881051b961e848f3839d0f161ed48b58e2b1bde053c04e83e90fc5020e0348e79005a3a042748e0f098607140e0810523ce1d82034c1c5010602146cd8001038e01a473883ab004e1e042da83ed0f89021604280839c8a07040888dcb012e366c0168e8106da45ac6f781c7086202743c691e700e2020c4d684c313fa383a147c1eb119907461b6916a812f01a473881c5038e003c1d5809682af04ac08a411180d239c400881c3038e26c204bc8cf004d01a60168e81038a01a4038809717c63a1c13e83a507a213ec33a86711d421b747348e991c8a1b1c30182831c1e04ac5254097805a12cc74040699b3600b474084b3005a3a0403484c3091e19dc75380971b9609f440283a507f617c42e1877e812f07140e3800d04fa0e94013877b00921d62034c805005a3a041fd80691b96106413e80151d1a0e9433b83951d4e20b44a840698386071c006804900d100b604b8e7106d2002c0168157008600b40888e79012e39c41b482b71bde10c4041c1c7038202748ff839680df17c41ab402d822239e42688e0f0986174401680971ce209f41c283fb022239e472284d11c1e130c6cd806f010607640ee80e9023603ac0e281c3038e25944e5847104ae0e3407080a7139d020e6cd80971ce209f41c28567022239e42688e0f098607140e181c700c6020c4b2897b075a0e34743897d0826146c0ae408384120fec252808312c2372c0358dee80df025c73881111cf2133c75084d11c1e0da40e181c704f60a441478e69048208240f18dcb001a01ac0378def0f0e0adc3ae80471c5500b672283a5005a09ec0388d9b1cd20a4c2c581eb0f1a076c3fc8c1c805b044473c84d11c1e130c4fe83a5022239e4016878d0f161edc41481d0805b366c1d28e45012e39c40e281c70382162c1d1877d005a009c0ef87b28b17044473c80971ce207140e3829303d6076c1338e6922961fd43bd8027001a26a43c14293838a071c14981e687471ed41d28e450b16) (q (ReplayFast.packedGroup 6 0x1c1c2b187308f3b1e748624a5586d6067a527c79d21a925d687290d712ea3d6a525c6ed0c9611a6234844884ff09fc2da4a49874a200a4e7c5eb139d22364468b22930b09ec4c246398872089431c4a4786d61a32522c0570015290e33989d49483102452043f98bde0fe22a6c0ed0a9a03ca0ebc1d713f90b8e3bc85ef107a0b8a520c5eb064928fe1b58c5094730044424461d801a1872518c00d017a0eb40fa888991121d52293c4d10502074e29381d30a1928b6141824e940b0a042688a0494570eb443c433d867a173a08dc191023528a61418794944f289c7d544c7905a215c26348db8872090a263c4c711b5138e27181331345289e0b28fa6944b011c0258f72891312242404a239abe43a2510c00320512876177906a93cb17bc4f2495792ae1f6a493c523124d286e2588bd894330874502463b844a18ea50bcf3d0a93202c2a44a1580923e123e7c7cf09f9284e61485b4884310842734a118cee177a507c007105e1d548ba83a9146621224e9c5f100dd106e20d89f080df01bc2da842910ae274c10547ff880a1ffa124c531049123862f588e094131d9c3fd4a078f96318c00d4a0390162f3a500c04d109126c602689b093ef09ec4de49f58852065a4f8c43f0c0927b653e87da878305741e0839e93b70fec4ed880493cf10bc32045ff84f6091a0f2d15522c617dc0f381e504f608740bb85ff0c950fe611287e08037006c1fc458f8ece163a4f2c42f0201278e2f88848851301341444721a3622f8439047b3800e1eca4f0c6390fb521c61d4887093bf17bc83249dd892a127c0b29066821304244fe488d8d8a1a1231cc88d0c71276e24a8846896f09f448a8891096e316a4ecc4cf0ed2214435c45a38506151e0fa885a838b0da434641a78962069c0e285a30a8d275e1d28c60840b22441028914923324640d044e789ce069a4eac369243d274e26186b893a3101400f49cf8806007a4e6c3ab075d272e2f8906a8d9f13a4367462b880a0124315485f893e0bda1cfc39f07410bde42f82f70f2e0fbc31949c98bd6418a4e2c4c313f924fe202893e9387010c90849c18506216a0e9c49503a526fe24a816483a7074c4154933839e17e40ee4601861617cc30042af84f247bc25f82ae8a1f27f427789330a1d26d620c8b5492ff127c1b3495d899e2bca01ac2790a1200d413647bf82ce1c4c1fd8d4e8d97134414082448d7f13441408ab8854b1efc1528bd88ae71b2c6634521920e14822b6c4cf075a1b2c5ba452184ba131e5d18cc68703130c4da417585061e543b382670fb215cc0ed40a5840625742638cb3070202940ba442589da109443085210d7d107e1a99208881715b420f405d881601720ffc9fd0d5e0cbc14a827309e607fa2b2c5650a8d139e27384dd0962168c426c91902b91b3e338897f0d9d0e7e426839e8bbf13a44bf8926858b0ef4630403d807a0b142ef477f892a148c27e40ab89da0ffc3bf80ab0d5d26d64fe86af065e1db410549b389d227f4357832f0eb60a521dac15d087e0ed24d8c43503ed26b621488ce935717ac3f144fd89d2123212dc4fd04b5213626e820e89b70a044d4425b8af60e3412d884d09b526a68ed81e6934f3f0c218902893470c1408b48bb875a274445d41bb865e058c0dd47c7a18a1f1c83149838d061f8a3e6c49f0f9925f613384f292f7086417342b98d760ae4361496d85a6098a4b3d07f044a3fa20d5c28b035525961d0890b92b611b4485495b8ac2159c24645d18e66174231bc637217d0c1e183821a92af45545e546378c6e417227dc5b709f524de1288a788a1f143c13e492f89662f622d1c6710b46158c0e244ad88220e1220bc4ad082d24661dc838308ca2f5229cc3bd0bb110861de8c84824f19dc29c8c7881c7038c210812706b62f921e6c40f079a0e1247ec5eb10911ece42187b291f3255421c891891eb19d427d41d7a42204ac0ab8b8314ea00e449d8dc30146095c0eb48f18022003c78d48eb8022003c78c464783b21cdc32348e3a1ee1c4c87948cf91762a4c43c48cd80223df2462d0dd2432416a455c03f06f5226643986c70b921934321478580221e1243cc1f50b9920de86c90db118e434a302c605073d191e4fd821b04aa191a419c3bd0a1520c637082c50a26046221ec50f0879156622d85588e5319bc394869a8d3f094434f4815899e231219ac7330669171e42885c714f91d7e095875e902717c43f74811893e134c4b747e594ee19ee33d88628f8b01343b347c1809a10c4011475f81e603b428b854c8e930e942854723830e03b2368c4c312c109c626182708c7b089431e83fda3f624da19dc35513f50be63a483fd11fa204c3af88ab05f21b4419d82ab0e461a2a17cc6890d0a0be439147498e921d2c34247b588f60fca1bcc5eb080616d441083788f67208c0fc47ab86d62cc2380c2bb0e011ea60408cb685cf17cc173474f80a621e21ddc3b10e9d008636380210d590e261dd8388866b179c19a40a985a602a23d3c76b0e2d1e8686b85ef0a591e762f5852c8f1b17ac3f744438502110a3c3c0e904e6481c13e466783ea22e22ecc6670bb10cfe19f8fe48997132c07a4785881601143cd478386d619bc34647818d8e20dc431477f89da23c22cdc04d044a166a3bec6630bb51db605581ba8ddf3e147ce82d31f5d0b6637782d90e45) (ReplayFast.packedGroup 6 0x904465c4b323020ccc252918f0f0e03ba3e1c7c31ed2004479547c3801a003c7de46f38c3e0722251c4a30bbd1b3e33884b503851aae79f80111e3919963328f6700223ca2332c00d001e3eea30fc5f10e7d177e79080111ea107262ef892f2116177c03a861f12d218042f881c9216a0c1482a81a703260b4c29b88cb2175072600082850392198630085f1060a413c82881a72302414c4de802107f61bcc3e1461f80ea3e340068f428bbf177c8454569801e15a22efd08900ea000414281c90bbe34ec82345dfa0f6168e0088f8c8ad3004478f44a3801e11860068f9e876f0b4c8d043058966460442e848708c225920e4c19305a614dc2cc4075938601d433a85df0b4501d61db8075018313a46a386771346123c0e4830480eb0edc251807501820e1c7e540c180ea03042518fcd0bde19dc2da8821108207e40428fc6876f128c03a83b70ad215f47e281751f9d15a62d180750ad23f922d1c07509463f0a2b4c07501820e3c3bf40c1894601d41b580c10cea1a342ef88fd1f9503062518075076e187c52389910ce2030433083210afa3f247968fc51f9e0bec2d140c180ea128c30f8991148e19c42f982fb1f8613a416a83a1018210a41d280750fbe1dfc41a87f710d6403c80690070a460fec36384fd0b9219342b4461f9322128c03a861f0d9e3f0a30fc075051a128c1db861f1f861dfc7f2461f8cc20c842be8fc51f9e3f242d18f2c89470edc03a861f0cee128c5238fe30cca2462251c6ab00ea128c4248a351a76129a355c9910c3f01d417d861e8ccb052c51a437d9ffa0a2c2a3407580ea0e1c1be4305860a04b40748490814340e4050911885c70b8c1fc87ad1efd0df61be89728143249c050449183b612440ee437d932201d2050c2250d56028441d819122aa35048d2407580ea278a0c6c81d206100fe01f837c80eb0a4c0c68075009a40942be85c70efe42f20c6c07506d60634338868d08421b3c33290269463044c07a4665809a1992500c7db22aa409c19086611e722514816418d80ea0edc0c68a01112a15f455546e38cba1b8a0c6c04d000e208c55185f3140217c444a80c1222a444c88081bd0319278e026855d954e212203ac29300e9044e0ed811303b90bb614590c318fa3d3a03ac07514610a9e86286710d1901d61db804d00ea278c88a4075809a157413387c50fb201d46ad422785da0a9c1134aab8be24372554c5ef0be2450a553c5ef0be2443a552c5f122292a8e1a78a008867130c219461f93862122090c1210b690c3e38b87ef0be24052060c2d506be13a41b5865d087e256c173862f0c3e0c3c06084fc954317ac2f890428cc31b8c304866103812a7e81b8433206128d6024804d1ee526760268fe4909b26740ee4333864212cc1998a3510992a762f8908a95371ef42da44a38bd617bc80943b58e6600820c6c5ef206e3d8488784a3078e0e941da837b06fa101424a8faf0256063254cc5c710912a5e46a8fad04ce098c69d82d320d129c62f89100946328042e3c5f121990ede7ea85c7009a23f433b836b076d1dfe2da882109460b541d2842906fa1dfc41a4a1580e6076223ec47d24211cb632e85f305ce187c10b872c8a9f101431240a586d6029400543bb80220eea16cc54f05b10f7653883dc821b19b408643338b3e0cca3a8c04514610176008805c896f142425b42ad80a60ab22c0c34b0b010d861608360838312a40e0473b809e285201ac03513e51c0600787508c4b17c4312424b84961c02053c46b014d01b6008806c866f003c39d42c38b4e0cda066c2c3019915e602685788b87003c2e143c189ba0f022bec4e90afa0e8229cc6e30a72305c1ad86e08ba317c429b85d092170a142c246138a6e006a2e3d08b009a278a2bec4e912164602199c187066509a629b8834836f0a0c12389bd00ca008442d826b04d20c642be81ef036d143621a8242888311045ea426f84de125428645578a6613441458613122e171c2ab49bfa1be02ac7aa48cf8fb2221446747c98a66276a319c633137e1f2254ad16b1f490c961928bb5050d1fc626790ca815702ac90842278fe2089a549c5ef21ad27862f7842f13c1280e2f78a0287db427488843e787da0f9c2a94a8b86d60ada544c05503061a5a543c12b08bd2a0e85f81451f392a067d1814521bd0f5609386770686057406c83d5199129fe2618af28f6729fc3d98fa694ff001c42184050a8a359c3cb4a7d86e20fca46bca510986235a3e4d0e5221605143e484051f511956003865494f345ac7be4a77880a1f22539c865220929be11f852c8d67130c1d286b294db067c7d443ef87de0fb48e64a6b810a43b23dac2c30d790836218804d05ee001c3e0820d10860dc43da46b39706337c4fe44018bee19cc359873085f3100417c4a698bea19bc393823494cf133c1814a07901620524b9c23f1401239e2f788e7234d05fe44881eb02fd0076217801c87fb10d411283fd117121fe217887e92330ecc42447a3885e17bc50341cb8966072c20881a08ccb1ecc81744b1870e19dc3d189730bee246425884a90dc607043328c170e151d1e2fb87470dd918f621a863c88fb19dc23e4a6389861aba3e9c4b312310c16274812b060a13a435746138c261f4c6ad49db93b6205a51bc6d50baa28dc35e4a5f8bde1fda52bc4310c1d1cc633985f708ba))) (q (ReplayFast.packedGroup 6 0x1e948aa810b22a20c5c11d8226819f422c80e90472112242c841407580ea409483c90cb0516430c86380cf113e021486684e70e6600848644075819e01c450f8147019e01d48869065010a443c55383b680eb051c03a85ef0622072c2214311877240620e5c5ef0cc101d603a80ce828f421480e8147019d01d619081cb00e9051e844828503521f4c18840cf819e431c1e180cf00e20e2c85e90590d8216a454140cf828e40c41e18147206a407406782832032409c8169033077201c41b586770bde1b0403288410986124c53c85230a89051e0a3807121ae42148868d230e7e4194140823f009e052c1208fa9041200442028a290eaa099c03641478786033c2288147211241a488a85ed0855051e0678451050a051c18843338666416a188c311211511462288147211111460a3845088c705142ef4451a10e420483d90470cee01c42f7804f081a130c0a2849319263e342918506888741a488a842b850226da067c071028a033a172c7bd05c9105e20a85388817130c1058603041d0ff609383c08787348c03843b98bde409481a903705a61ccc29b86c8876b15142e28842873700443ff4357880a2f742a24353880a1d82199c139118a43742e890bc862317b48409089076a421a176c4af09f9031e00680c685c701147c242cf801a05420d3c2d3034d0b262058620855705ec8f789f3096a04dc37e83108543004406341ab916a218a0d3ca092325063611285ed0fc1056616982630ff21f8a060c6750b7902861dc84ac80ff095c231407782b2187a038c29300fe1f4c03840758cee049c3c984b30ec6324c265874509ba2b1c1a9920480e3030403f807508fa26cc038807706660bb40d3828b099a028400888e71f650286473911880ef01c403a80c11366029403f847d0cee34ec7f1800100ee4074050903d086a0b8c0fb903a80ef227c83c82cd12ae4494896906f0d2a0ff43d6912880e301d406089b300fe11f40388077031a3f1c0088f6e831b01d40c680111ee2051c7bc418da0163f640a3c5ef0e7d01de03f80c1136601c403b40cf854247ba03bd21108fa015c6a387750986033c052807500ee00447d28fa91f5617bc2068fac80ef2a4c2be4071818226cc14c807f08fa01c41d98fc30e7e3f52038cd3b247e11f403a8233028e01c480c89df0e7e411a038c077014a11f403880cfa03a40d481887a7031901c60c9847d002601c406790890c7a4432067c127050a2ce40678c93095605741e1839b169611941b98b4c819f0a1402c801309861374449810b02ba2d4c924845101b61d2c3fa89871a7e452c11e80cf05920b3c1558b0c828f08cc19f902720b6110c0c98b38818301fc03a80c1082e06ac03a83571422051c7e3814b12324022060c07f1422030485e80c1094610aa2ccc5eb21a915f686990d9081a436a251c4a30bd6409c83d814b21a9128e813873f20f510ae060846100e90306215807f00ea0304251800f1e9d128e00788191e72003c79e863d13223d6a215c0751a76128a0e4c00f0bbd01fe149807f136601fc2be81c906d601d40058fe506ae0164007842a839301fc2be89b3039107fe1b5800b09d2168c53081fe839301d42cc86f314c21eec46290bd0002416c86d90dd050607223ddc0750b321bcc530800f1e9e003c79e86511ebe3d84141872b8be226f2379c6650f8617c4379846188c2177a379c1590cc30a0c313c85b12be091a2ccc0751e86003c83d437d8ad23d1c0068f9080ff01fc7e185990642166403f866105f625a4313900306fa3cca330c0750b321bcc300896900fe00047f08fdf1fae3f6c14285850cc11bce03f80751e5e00347b8459980fe01d40008fd505f6166469d862720063fdc8028fd3051614dc432885b0f5a3ffa313c2fb0e7d166639f84cd9eea00447fb42a18542484220bcff7001e3cca1abc8eb1eee003479a41ab9e5e003c7ec407f80fe06ac81243339efe00444979038835701fc03a81ab0666407420b836f0c02286c5508356882f34ec02c8001082e411481f901b0be214dc3f188650ff22a5a20bc895206e0edc80c4333835601fc03a892f119a409a0e4c537232607a42cc87fb013221040ca41ab80fe01d40d581c906660dbc3008aa108420d5e81a87ef0ed6207450090308667409c0078f38839301fc80e41ab80fe01d40e481ab23020ccc46583fb04820a0c313876120890b1616281c8860b0a0c12041c991e23e040068f3a83573cdc0068f7a80ff01d40e4807f035641e449790cd219642f469d8001051617c4409885b20b21eec0f585370d6e031443287c6835701fc0e48075125e06aa176d11b00223ed20d5d0bd00223e720d3cf8f002224bc846407f839201d403f91331eca00340078fb7223a12cc182860904fa069c84b9127074a06ac898407f839201fc1ab89692196204c3b582ec86af07247a78075001e42f20acc00f00223c8a03fc1c900ea1bcc47e8601082e25a4210872b06ae423c84a8f452122424c0ac871313561b1c44089b90d0e12cc8c0807f099923f603a8f45001e4232379c0751e8a00347c7461f9ec600347d841c983921bcc47e861e80ef01dc90848fd8296259230fc61f125e01d439f8aab00223eba150c4b5026e09e415080f48de7072403a86f311fa249c3008965869e1cfa493cf61001e052c89b89198bd61cfa47ec2810f86) (q (ReplayFast.packedGroup 6 0x20841bd801115010a4e51c8fc0841f000c00b801505aa013c87784030b6a07dc41084290152004461e837a815300541c58a80800704e41b5800301520a4c153800b05da0c3c2cb820e861f099c05282792192127c305884f10da432c5b790c2854f000c85e42938152000c3ce40bf8bd64312054c20b000704e40548293054e000c05f852d06d6165c0558894817f04e4149836b054e002c17680a9014a14b42f28311061e0ccc09c836b0016015c10c80030a6604e41208283222240d424f84e3083602fa199c13906d6002c13c82ec861f17bc133853304f24434885830f21f50c461338533014a09e4843908921020c3e24f80ac854f0a4c153836b0b2e2aac29680a8854f41ec1b590db02720a0c120821914890a7e3fe8904852702a41498a6f0a5a29541a742938152293c1498a6f000614cc02781390d2614b41a78a7b220e029487c828306d6002c539902f07021f92149c69321050656327859a81530dac00a8017001604e418880a90b2e0bb41338195202217c40ac419582720dac00a800b05da099c2cb81950fe6005409c801307161cfc4df829e832b04e400a90af0d620b4c4b687fb0f72210435b81950ee64082054c0a9002a0684113801502722954149828101560a7e00a902a85271fb44de40a986d600540058139054e165c176826705264044054830e85270054199813905260a7a199c5f10bde4502149c5b50fc61e3c42087f90526098c1128578853f42ac358829e854f00541538fe8862304e41b5801500160ccc18881a10482086402b431186220682199c015044e00540d083178c4e0c4614190f485db25c402b42e584ce1d7a16ac5ef0bd644fa153c01521de26c48784293802a43c2113c5eb21dd083e2e3852c8417005486041ff8be2266431f41cb892a29d20e0c01114ed068600a907e80e307ac3c04017a1a200560d08071002a13a4528836b002e0dbc10783c30382228c0ff81cb22d6082c7c341cb802e0dbc10781c103fe0684038801509d2294445181ca83ff01c40a28076838301c400a81a1002e0dbc10783c309d229441b581c1115e45ac113857f0efd0706038801506d645ac02782930342005c1b7820f09d229440e08aa90cca1dfa0e0c071002a0dac8b581a1041e07041e184e914a207fa107c015052626ca0ffcaa703fe4684328800d0ddd07fe027855c838301c41b5916b002e07fc2b481a100e200542748a5110020702105c0490efd07fe038801509d229441498017028a068440081ff0383056c3bf4017802e01c400a84e914a20a4c0e0835f002a0b542148071041e06842748a51154e0dac8b584af028e1f3a00bc01704160a9a162c27b12c1082e038801509d2082c1c4820f12b64602153c01509d201c41d088610b3e145c28f845f1139005e00a84e9041601c41e3820f0852005c0a281470342294455388350a460bb2113c00f0d55072e027877e8343284400a418b9a06202200ac293002905f60248fac82b701247c6414780923e7a067c5f11f5d020e008835680eb101445540158106432c0419025010600540388075088a142c4198743074a065c85e8f4f075e431203ac01501060704863808300ea013c02490591a763e7203ac083217a0054067828b00ea43340a382271531051e2198338819f41e4041c083206a020c0ad801500e2033c52883c10986142c1d287431066325422283c50502065c86d8f5f220e089c20189ef0f36206c0278049249241a47d6810b0a7606440c54083802a01c406788330e86142c1d28083088a065c79c9027075e40ba041c15b00e2033c00a8445032e05f41a7807114a2130c2228629011e020c0a3417d80e229441e08c95088a0f1433b85f702fa072c0d082c7188d056e844901d002a033c038874310660dac83d8f431322422c0ad823b856e411a0adc04f05a60b92067c0cf206a033c0ad801500e244342f7823b1a46445488685ef038241a486d8537009e0ed44328fad0296441a11dc07106d619dc1c384b121b602948b582271f5a01243d940cf8476056c141801500e20f1414c90310bde0a9c81b8733019e102c54f40cfa06e033c80c42a780e20dac33b8387096240bc81380a522d60b142da8f7d1042210402481f88477056c00a83c3047607041538aa7014a089c038836b109245ac39d42a78666435a11dc387047e1cfa113c071001e118a0adc15b2111070621081c082b7056c80e41c180e20f1422083bd0e1607041c18417073d056e14280150532421403a908b0e660f0c8459047019f056c1698c9e80eb01c433b83fd1301005606780152049019644c881a802b01c469180cf00e201d452884c306d641e486190cb20b20a2c027847d219a00542e38537217a019443282a7219100560388a5109ba111465081c102ba005440285b7082a1ec2067c3c3019d072e1408c8303d1033e038807514a2130c4c880cf0396089c8199035205a22541418064844f01d40388a5109860a644c880cf0396142c32c844506d60a041139069222a0b4c39542278106130c314808f028e29c41408083098618a40478147069e1f543638cb10d1a122c1f48cbc8397421c80e908121122a7420640cf80e211140418a51098618a4047836b0ce21a341a780cf0396406481a83b7206d072e140814720d244542c29106828f0a048d089ed10b616d412387db0e96) (ReplayFast.packedGroup 6 0x9b613c826c8a2f080465d450b8ac21502283c89d0a850b0e2d082c2819b147406644fda1d60c847b044e9801e0bda1e8c415097620121bac80b10050ce633786d5146e1af4214819c82371da43fa885107a2464a04dc5b5105a0e541ba882680531f8c41388810206130c4464027898609ec3aa83410eba1e2c05e8339071a00a401381df023e046c04d433984f601140068755068202f419c859d03be0644486802489cf1d6432e888b043a12821e7c29d079e0572271c3ad118d0fbe0268431013e1c6c3c581eb105229242ee4071802e01c21f5c015219d0ba61f583ef0f3e0fa44a1401785d20d7c00b445b88b6164226ec22704fd10fe417843e899b2a9c4ea823e8997441c2f3910c896310c4320439b88620e6a257c5ef1f5112b621889e8895743542f490dc89533fbc4f38fea87a30b1c1e844a392ee1772249c43111b1122e1fd918088ff28947e8447d86d2291223bc6a92181118e2b990ca88a310bc1c44123886201345098123106909c62ba8271026d110e5018123003911060368838887f27d46be42ad855a095c1bf401b8a6217c400d402387c2008a219c951223d054e3db87f902a510ae28f83da82a746c4169853512c609944c281528837011420d4421887e249220fc85d0a36052220dc0bd11110366093815d01b2332220bcf6104d63eba206c1ad02d1102e21788d887fb133c4b78ba308750fb681788d91ef90d9e2678367048e1a044f643d1899e22921e3c04f0f910f1629889da878710bc30943c184d63d3a180c2e10602107a01bc0d1006d0ac63f187f905a60ac413242a989a20aa21dec1cf0c45027640e91971a1d016e04e805a877323cc08a43b7809e14dc00e43b593ae23e21d7c22513c1017624f805c874310bc4aa884106b10e7e375872087370efc24a898a87130124006801a8673011419c4383801a163218cc00f07561f6c8b183951ab200fa078c81d01e20c621c0c3d90bb10d5e2388477129903ae27580ea8673003405e89230eb10cce299883484df134413741ff801a07fa18cc4390c750c460fa856c861f12a434e42d9875a0b62176c5b5105a208436d42d9935a0e4a164c4390096008a135c00d109106360fa818c841710e411288ba83ff0eb421d41d7800e216442183bd17761c2c261842908fe2a441fa40ad892a02b20e0c495064506562f88f608157012451c40a580923c82038c65d05920b9a00bc9f105cd000e190801704160dac0058043217a000c1ce8f9d080a004431f90cd1472227c53d885f2191000e00b800320b101be02680491ee901960268064802f0c8400b406786d6165a00bc01700ce0dac038806f073a02ac005804300aa029406782fb002210143cd80a90f2e0e9413d8281092a075c44a417b8eba20f42a240a5808616d40bd87c5002202947d7417b808601547fa82ed1ee502ae1b58015002e01bc1ce80710016010c7d187f3073501be0388067000601ba052c53103fd01be4e5806e80e3005c001836b00e202ac1ce817b014a002c02180551fd63e94008800710b2210c411877921f629ec32990fc82f7005405290ec815702948304071802e019c001836b001602ac1ce8055061e06542f285ef0bd601c47b983b3002229ec0cf8ff11fe6127c1e886c703820a0c3fd88a711661a2434286ad04ca09ac18c82d880e30dac005839d008601c417b8495093e289c054828302f60fb2038c36b001601541ce80111f5229ec0cf8fab1f5a127c33e8283053e3df41208887116a01c4039419586d6002c021819514723dca0cac7ef0b6a0dac3e28011053e3eb42cb8fa708060654536430f86d600540058055073a010c7f48fa300220e6c113859721ea06fe14180a88157005c0338003037e02ac188830f06720ccc7e843399f0a277c4e4840514a227742618a6486670dac5fc800a8623000c033801701560dac005804310920c3e0088f8481570dac03789c90b2e0864182906880df1fbc39f901901560a7c8344017861e0dac005801700862aac03790dc861f0c3c0338311014a434a188c01706d60e747cf81470622067c2cb855121aa1cfc20490270ee61fda188d21121b60a0c02a8241053e22d4443871721ae29ec86c88630f02134c0f58073204d0c3e001905a85cb102431f40839fba1de485c4067a0f60dac1728083073a06840ad8f8d00ce2a2c7ea4067880a0dac0329085033e2a74033908a85cb41ec04182e5014a4202172c2e503410bb6202863e85cb0dac1ce9211008642247c68011080a18fc845836b002a23848418c51210e0f4440888a7203a0b9451d40838006411a033c531080a020c6568066854f01241cd429380220bda0dfc01520bd02a60df895f0f2901d613d89c480cb10d452f40038642000c1b58065014a01d4222850b14a20e94261891710a2213c8ba80a9028a14b42f2820f019e2a5453d819f1f5622647d6420f80221eba054c91710a202941b5852d0bca2aac8698a7b033e436444c90da80eb01942998003071601d40a2852d0bde08fc5538fa90022101431940758f420196001801506d60e2c10780a50152111428585f3074a005c03a87f3150243b42cb87830022101487a90f300ca0dea03ac50b074a00541c58a81002201d2054c003002e0054433804f073602a2107c003041e005c00a8145044e142c1d2804f0526100c00a838b0b6a))))) (q (q (q (ReplayFast.packedGroup 6 0x18747ad41c78a660a6a0cdc1eb083505b62f582270a42441a0acc8670bde148488640f59fd214847f940ef869209dc130409785aa132c290855480f3121c3c3885c80370da403c916b0036460403c860107f6005454680e3012e099c07740978036460403c8601069e12cc13e83a507f6129c04b40e3a3020774252918e80f3006c259827d230211b400a836900f20c9407183db054a167c1e240e381c6006c8c084b304fa11b403c8a1f079e00542b780f504ce0f441fd80efa0ba0e2487540e380364604259827d11ea11b403c8325033606a40718a1f079e256c00a84f50ade03bc08780f504ee0f441a784c30e760e941fd8395085a20bc214876b016e08744fd8d08812f1f6c40b91630a46269203cc01b0966005413e8325230211b403c83db054a14440e3859f0e8a03bc1b488dc80f3006c259918104fa11b40ac84230ade03d413b831100f203bc0878a532406015c0b682e109f600541948097058e010c133834f07f61f8c3fb87f904c61faa1c4c6250712210421943898c4a29744b64325803612cc13e918108da23d41c4832487370e6c39f9028864b12cc00a832506210f1615b8744862331848c0846d06210e261e885ae864b108c2cf856f14ea13d2188d18114a6071a152c0150856318203ccc61079612cc5f188050336480c175856f00f2108a0accc6107960e2204bc6450c9611bc224408d8ee2214200dc0970bf6056400d8601011a2a9c15284fc811b025c2fd8159003602343f984fc811b025c2fd815902a6006c3008325054a29c4460889509a20a045aa82410c36180406785f30be2012418881950eb602347fa843114321912152c3250e7e3df41529036864b171c7ce804906490f0e1e8842087370b3c85f438987a20f3a157c96921bd025e04b857484933ea41128f72811b073c2f9822d0c96191430d808c82a70f4409283ce803718041e88369003615fc15785e511822a9c2e387f314e2033c2908aa50d1a092415b80cd04ee063c0a9819506230eb430e85350852233a157c60100360abc1b4831121ee430413f87e31fd21fe415b80cd20be099c4b640dd87a20372188c2af06d20c4400582b700860f1429d4325878a4332188ca35078a09fc7fa42cf84fe3f8a157d0eb1f42437c152c0490789054e1e6815284930da417d8751032a0f34005812b00ae28f40aa8153853a29d2084c1b302ad03761e6810880cb43940328fe6819b07741b4800b056e13cc2a3401b819a145c00d80dd00c218042f28aa7032a033c32e800d1266065c21484a109ce08b451a40dd824a006c0308517019a18041e883690492037400582b70086054c87b8f551f4643c482f800d0785054e15282af0a620c441928f3d1eb6054c1674325801a0e24192842f20c90c462988fa90dde3eac7c28683059f20fc43f42af9f5e3d842be906a854b3e747a7857d20b1037622780dd04660a947f48f551f4643c421880bd12ce2682152c2a5073614c47b98fef08a23cc2152d0cd1fea3ebc2ae8f60849318042f9865d0e5a24cc1fd81970852128410e822d111628d441d83f4824b103c1f2401b80c218041b490eb1f42437c7a988c100920034192905d056e3f9c124801b13ea4392066c4bf23de14244f987e904f20abc09280cc851f0034147415982b225a415283d10c020c44001821f082e138455386010622000c20b8369056e1cec2b6902b21823d541678fa28adb1cec1e244178be2000c51a8579146a0f121e0c3c11f390c4630083d106d2000c10f8417056e0c4455384e194a2291c65084e10cf10c4600190f70e760c4220bcfaf219a40dc51a82cf1ec10a960ac8369069e0a9420b82b70de215b439f902e8adb274c89144178ada01347f642a5a0861cfc895418d801a02a20acc36912d2480c15280430aea0f443008421082e063415b8601154e05642bccf5504d63e8a0acc54704ce15e40ac85859f0a09ac79e457d801a0c922bcc52d20b106365538043078a3fa47aa90ed031a43c220bcaa7054a480c02184168843328437284208aeb480c021834f221215b61e290ee8ad311146508924862b1a0c38a4097812e0c522a3c1db06c2124229ac0490a050c5629a8369062914d62fd834f0a8e0da429a454786d23fd400582b70bf60d3c021853b8f9241aa29ac00b00860f1227ec53921810c567f482b722d643dc82f8fa308121d82188c52d1f1609ac7a04097812e0c52136d0c121963d3c8648311217d025e29a85fb06420d3c04b821fa3de27cc136825111ed025e0268535043e1f6c3f7915509fa147c04b83c521ea25147aa4097812e430228fd0ff053e430a27ed115219a44044a28f60843f087c18a40c79eae031c7d24315862a17ac026827f078a437a18ac5eb0a3d087e02685eb09fa14ec860853907fe10a430b808c812f4324298836f012e01342f58f4f1cda430c5d28547043e1f7c31f896b10da354418a87be89fb17ac1c590f709fa21244ed800d0a663ebc530906a8abb011400686a08aa33d4c0638fa08a6b14d42f4896904fe15421cdc04d0735154686f853b809a17a41e245398e7e40aa020c7e7080e1ea402045358bd625a428fc27f21d50a6e024829a88ff0124172418b86de062a0d3c04b034d01ee2f5807a85c70b8c23f441b801a106a1abc5a706ad147602886968a3717d445b42618a2e0982171c04b05c5) (q (ReplayFast.packedGroup 6 0x1940458369056e010487a9069027614b2045c0650142022a04bca3508ae0c340c685eb1f4d022e020808b00ca000c51a80ad02760a0c9018057146a006c0018097053e033444388b502a60f4421084af076606342f78f5a82a70a0c468830d031a07d43c08faa827717ac2f7910707864432056c661015903367f58f57031a3e92056cf5f04d63eb2045c96900cb05b401980ad00a2022c03240ad82a605b410880410036025c01980ad07a243a4141875b0dbe437c87390e10d8e033427b82992052134c65c40cd86d20adc066813b04ee063a108c153008200cc87490e11f423d4c02481ff928a003443b416d82da02b402081530036025c01990e921be07ee141875b21ce438414f8241116a073c43184c309a640a44fe832f0d5d05b60b680ac80bf106410c80c50eca48a402f820683af03d404f415382a602b20b6c041006605b20e3c389061505b68748fe71ea60a0c0268241043206347d040ad806603d4056406580ca03d62f590e2815b0104019809f8cc243a2032c36900ca437a020c3690036067c020809f015a02860508296815b0c2c0198a5b21c643947f3850d21c1027e00d804106d2067c185823f12d200cc54690df078e4172020c01b0066010404f806721bd027e1b4801b033e0104433803321be000c05690ef21e214e48768f55108a193c0c0886b013d02b601982af00830da400d819f0066010403380ad06d243942f78065878e0192056c01b06d2067c0338fe721ca17bc2da839b07f20a6c2a8404180820da400d819f047e00cc1e380650006484415b80430b09019615b905c808328d41b4801b033e08fc01980410fb616d44ed915500ca000c1928849018e02b407a8fa8815b10d433382431eb101968708fe721c6019487283df0485010651a83690036067c11f803306de010419280ad03ae182463d84bb084611bc37481eb07f23ea40068974815b3d4c8718fa10706439204fc3a510f100ce019836922d6027c8608033038e05b404f80ad02a6287c86190cb204a155c82c40ad8066071c1e8816d0036025c04f838b06d20adc0fd80cd04ce09dc0c790c92186432c11b905914ea14cc05641fb82a6071e04f90c1013e00cc05f8369056e05620b6c09f21820da400d819f013e00cc1b482b7113e05661e39058811716ac20c8219011625c204fc03314b6027a092c051082221a204fc01b012e027a08bd02b10ce1cfa07ac00d1eb5027e1b48033056e027a06fd031085e0fb204fc0f501be0f4404f80330716006c0ac811721ea43cc1418241042e063c092826d0d8e138c7aa875b0dbe04ec27b829923be40aa09dc0cd14ea099c24a871d2295049628b84a1045a073a08bc0f5013e05642f780df07a217ec39d80330716006c29090691f5a4444299811704da07fc7af812504f60a042879034824b1d6c834838b0482085c0e7818f024a13dc14c903509a227ac09d82a8824b04ac0d989f9063d045e28b8061094212dc32e81171ebd03d604f80f4822f08744bb828f0bb503d639d83170a421f2483440df813e05b404f83170a4241a47d681c7220d027e00d8369033e027c521801a813f1cec11f85b51082027c3e490ef1f46102c878409f9f0a418c2059064806700cc546809e81bb08440f18179035e1d3a04fc01b012e03747f1801b012e037407a838b013e10c486190c12196432411b82cf099e1b1c05f8a2f079a0a2c812812b04de07ac0fd857301be271a04fc01b012e037402680f50716010421890c11f3a3d3c86580bd102a20a43c5883d013e124c10e82cd218a0664092844881eb0da400d819f113e0b3a04bc66f078a025a06ec0dd022e03d214dc1eb04df1c640ec4117806609bc06e82d5003609b421882a50eb60a6c87a90f305061b1c2ca8a2f2056130c095811713fa06bc14a429b8a420a6c2939034853700cc1c5836900160a6c13d89fd02ae0d7449d429b82561d6c12081cf0e3206bc0f58117098626a2137c34501bb0b5417a829b06d2006c0cf8a351fd63dcc7f78fe9085e09bc7e1861d01ba3cc214dc2f506d2006c0cf82d5146a0a6c199886704fd0cce21883690036067c19980dd0a4e40c20e9c4d103a50cce2f7827e853710c413f85ef053503763ad80dd04f60a440e7824085eb0da400d819f079628d47b98fef1fda102421782f485ab0b5419980f4879f10a40f586468667054c1a282d5803601041b48673033e487c16a8325946a3cc47b98fef07063fb204bc4bf006a070a019c47d0716025c0198325066602fc2da83cf1ff6131c8014325871611f400d809700660c9407a838b00660d160b6827e864b0da40cf8324812f025c7f18345012e0f3e8609059095a432a1a2c01b08fa025c1b4819f06163f8c2aa827e812f006c23e8345079e03d404b85f704fe05b420c8219018a1d943118259040d0f3e1b4819f06160c9611f8325079708fc13f43c5897e14244f982791ac10d1623e833301ea025c1c484dd0a4241a40b68344871310644bd43458862262c44b8495068a20fa04bc30b012e09fa199c01b06d219cc0cf84cd05aa0c967f483119fde3f44253842f06650b561b4801b033e19cc266827e84db43fc2908a6a846f09b486141ff83ea07fc0068503075a18742bd84c5050e2224442849d046e28aa152c2a50a4243b47aa87511f450a967af8fad0ea243fa14dd0fb095e) (ReplayFast.packedGroup 6 0x16d40f580c704de037a063c23f064a12c40634065807a08fc339806510b5045e192823f0fba20f402689cf14723e9a05ac01b0b321fbc3fe804103d6076c08b82730169045e0f581db04ce0cfc0ef914f020502d63ed91550ce64544032c27b0e6901063ed87e103ca0cfa01ec517007a19bc8f789f304f2080c02080650bea1c9c0b281cf0d3612e425e82350ba6314428d800900c625e405a4065807a01940eb89f3040607ac13c866f0036045a0acc22d036602c208bc033011a436c045c28304ba133c14f8495116a1c92020c03d13e607f413c866f0a2e01042fa87270d36174c35a851a808300f4032804103ad01964f981fd04f219bc28b87770daa12e4591872901fa1af414884f0808300f44f9820303d6006c02080650066022c046c08d0ab60a7c1d5830d0fdd023688389cd1ebd022e7f290db08620a0c26789a880cb19bc36a83390d7a087408b819c808300f44f9820303fa07ac13c85170036010411f89c10115010633787770daa12e439480fd0baa1af42098380807b006c020803d00ca054c0eb851702060014376866302f22632022cfe7219e43a47d08283008a02a2032c03d21be010428b801b00ca128410e80050176065c196898902b211740bb852309860b5c241808d1121019601e804100ca075a0acc6e101fe2454101846707b104fe28b819f00ca065c2508429043a02ec19681771212130c0bf40bb839e264c11740658bee040c0028a4a807b0104032803d0176006c09f90f50506189c0a98226827f054c113810300661fbc1638ce90ffa2c4a05dc04100ca00f405d90f505063fa4026843103ee43bc120821901523e8a05dcfe9009a10c40fb90ef0cba12840cb821d000a222c22e883b0a4613641f982e7080a08647d1403d817600f409f9111053e1e340a99104827f054c28b910502061a4c00290670dda198c0bc403d893e097409f82f7001e00447af8fad080e080c01e8219074a0de4883413f827e040c0a9c0e5094104fe2fb851701de0014376864b0cc610a40bc899f24260bc2081c6730bee346c20081dc8153004405440bb81763fc4218804d03ee441432e810322220a7c21f41038dda087400281031116117441d87590a460ddc1f940bb80d216fc24f825d017604fc7f9820d0bd6003c00891071ebe230c7d6413f8bee040c52541178e8e1122081c21d06aa0014398845d0cba065c29184290902222c42840058a2e0ca4130824b000a076205dc49f0dce18443ee87df00521324262883d10da3fcc4e782f9003d019600d90d121b2019408185990175040e32e86ed01cb145c116822b039e213205dc6270fb61f7c3f1827b050621b486d867303ca040c35e81eb0d8a076c133868680cb006c7f290d9009a10c451690db00ca166432e84a1043a222c1f788510eb202ec0728a05204d0396250819f0012039408b82190e71045e230840704061c62072c6730bee416c16f889b122e117438384950986158c28340658c4e284c503827b098605dc86d404180ca010486f90e721ca006c86785ef0c221cfc39784c32052148c299905d00aa039422f406580ca0102066c055081a06b434c40658036033403290f50506219c3134065822e01942f78627100e09ec1408283222241a481a86d10c21045e86890db21ae4364141842f049d033609f8153019a43c4433842f0fb6152408b91631eaa04ac1c982030bc5033609f8153019a442c24f82f7001e00447ad88c31f5103362f786730bea16f4004862704f60a040669033100e10bc8338961035a130c08a91cb0a4603920a9c6730bea16f4004801b21a2435c549842f02a609ec140902702ee130c5428bcf20b620ac0d691b1022a2e9c072c1ad149a05ac16e80e504c1054e21785170036090410c81cf028e054c0e9902682a706cc148811d02ae130c23087ca827f1a8c047801b047e16d439f80a1027e442c8789103093e100c413832306f2096c3fb413f803608fc05087dd107a04fc8778033022e10bc46c8203025600dc7d1413f8fb6458c2da862704f60334882813b979e21bc1d0847b06450336339861109861b0a050c7dd107a1cfc86890d7204e280c43f862709860b1482d4065a21602b48864041889e01042fa806504663f9c87285ef044a10d404f891b2139019600d804100d202840328ff11fd20ecc7f2897f1fe5019621880cd00ca17bc433910b14ce4432032c7db0fba16d441e8064819b434486d833f027d02862fd86e70d46033454983b30bde219c106800f002202847ad40cd8b7e1f6c3ee87df0b6a20f443680651fe23fa47f28fef093e184426484c506460be44a940ad893e0972050c8c3095d022e7f9910d21b6441c026886e808308fc00d804100df3f9c87290e31362433a020c04122160ebc7f840418fb61f742da883d008201947f28fef1fda127c191886e80cb458c02686391006007c3b3837321ad01068688fe9139e43ba019d0d121de27347aa401b80360214020803300ca02fc44f83d1084242fa032c06500820da415b815921810196020801b00ca000c04580a107a2017c0378421113d01be001806e814301940018041017e0284037c06f0781022e4b48065808200cc85f404180ca0284032808b12d20da415b80030e76010405680cd07a215a425785ef21f607fc7ad40cd8bca25a411f844519421ec2056c6610083))) (q (ReplayFast.packedGroup 6 0xf4339808b004247bc4f982790e4e059410c821703d61a6c24a84b90d3e1b4c1a387070a460b1c0e682dd0656055c066905f1f4640ac02380110b61033624089eb10b23df42e290188043022c0108019007a03d41338273019a43b41d4810320560a040a5914b1f461fd43fd801122c620845194103a1da006c05081eb03ea07647aa81cf1706234c14884d4819b099c06681030502452c3fd850511f5040e819849f020e07ac06282931ef9028633980a0819b09cc06681eb03b2073c1488116819b09cc13380cc81eb022c339803d03b607ac07a80a121d903d600c81db03d6022c01e810301ea041e33980a12059040e0ed86730036017424881a50582153447280f2811719cc00c85f5007a022c8f789f304f21c9c0b282170d3612e434f86d30e0e0734195815709e205da07ac28103ce1f643d2885709a2041c094887a8117008400c803d003601a48688e7521a64364045826704e603d414084d10d7e452c4ff849d09321fd40fa81f322c649241ca83970216041c2298583084d03d600d90d3204e03340f581f5018a07647a881cf02561c6414881b3022903364ff827b022d022e00d90d103b607ac032828109a2079c26d87d910ae0fa4241406592e2076c00d902700ba12440b681a506c20b0433f405d83ba085c4b8875b0256073c07680f30e0a06bc148856b087a1302014c27b058e0332010c03d003200a402085fb0dce006c034802100c9010633789f304f21c9c0b2869b09721d4c36940218fb61fbc3ef873f22c6455443987fd0a3e45d44368b8b0c820ea42bd804104ce01740f981ef03ea022c87a90f305061b1c0108d0d229a0a8c2e4408b8986133c8a59035089a3d7a02ec3a91abe173c2e690f5222213fc131849f1a220bf417985588083076c0f58d5f21ea444446a80110b5900de13d8626805319cc00c85f5007a01a4014803704ce09e413987ef0fbe1cfc3fe886d008207ac0ec81cf14161c1c388805d10a607d4261808b20563d5405ac29113f9022e8a58d1104f640cc4fe8f5c80bb43f468890ec80831f6c43986a30dce216c3f081e504f6010432083a910a6173426186310c2a27f488590f11eb6127c09040418fbe21b43f787fd21fa43b487d849f1a221f341318221104e0bcc12f40378052076c0f586a30dce1f6c39f885b0fc2079413d804100ba43b2014c01b21a600dc139873f0c4e00a4813827b03d607d406281d91ea21c6408481ce806f076c0f58029803600dc3ed4019805203d40148019007a27cc0f591ef041209e433790e121c61f6c3ee887310fa022c32681430dda08743f0408b8c0e172c388871e8053006c00c866f04f200f4014859913e607ac05a808b044e1794337811b0bd6441a045d0ed011643fa05ac66f033a02861d480a104f605dc35e84c30d8a17845c540a183ce09143e884c310d60cf2014c9f303d609e401486e710b61f6c3f785b50e7e09ec14180a103ca147c81a83a910a60cdc26189fd1ebd02863ed8873008243c4877852921d901063f0821d10b609ec02e90fb044a01047f5405d8fb621cc2da86410752214c19b85cd098618c430a89fd1eb501063ed9163205a201c4ca9060805327cc0f5801b0fb600a401bc1e50142010200cc03701ea00dc01e80190fb61f7c8aa886d016a006c87090e721be017487489450cb628ec7a9902904ce04ac0a4898c816b006c8674037807a006401b80b5044e067409a8907133502d601b801b0b3100de01e8019006e02d431487db22c61b9c081413b86f211ec432410380d2040c87a90ed036e43ca081c103026b43fc88891070752063a081c28313360d9c87e40c7a1fe12c47f940b58036019601487da806f00f409d80b48053436c868876921a5006601b80f5006e006c00c90e721be433c24f8028803300dc351801b0fba20f42da806921ce438c86f8e7d219e127c03d8403104e0c8c1bc852500321cfc2c9403780ca00f4063823f03be067401b87f50ce6040c1638140806f006c2cc85e50ce6458c8aa887303ca2e2c16c81eb09860c3415c8135006d077e00d85990bca06741d4867302060b1c0a087f522c607941e78392818f019401e813b018e040a09dc01b014204ec87889e721d904ee3ef9175027643ec88591030806127c17e413b827621c487c413b8fb6458c09d85b483a73ea44f38fa480cb019407a81d280bb3e8487390e321be017486741d79f423f9c15090ce83a719cc01e81d30bee292c1aa8731058e0ca4117835b13ee1cd20e9c065003601ba0cec5eb21f102d601e87dd107a05fc05a418f893e0de20bfc4a90862273c32090f8816b006c05a416da1a63f947cf87511ea102d68698fe521aa236c86b40658ce600f403280b502060b1c0a087f503ca07ac0ed81d904e6078c19387348283098c132826704f6076c3da8734818f1f6c3f781e50ffa07ac50681da816b19cc01e823f016a07ac0ed826704e617fc39a40b5807a08fc03280b50ce6216c13d80c70eb6045e3398734818f08fc00d885b04f61fbc3fe8033018e060c08b82c704c6099c0ed849110ba03b4096920a822f1f8c8d88a590a46211c24184950986050424340c7847e1f6c8aa83111172201c832406580ca040c16380c703d624dc0f281dd0fea2c4a063c1db03b20c1c19d82550dd9019601e80b5018e01943ad8116818f08fc3ee883d0e7e) (q (ReplayFast.packedGroup 6 0x3eb200cc0371322006201bc0190cee0db490f80190cee005400d823f006e1f6c2da87dd10e6208443e80a9217e438487290e3219e01bc39f8cc3080640a47a9809506860e9406c40a9847e006c2da88410fb6458c33b80a91a8e130c1cb80bb1a4605fa05dc42f21ad02a600d823f06da02ec08b916b0e76074c00882fe806f08fc00c8677002a0db400d85b51042210401b90bf21c6433c037873f205245ac2bf83d5039207e201bc23f00321f6c8b18517006e03bc0548d4702f2130c0fe839503b20e9412a85dc806f006401b8127003603fc13b8c99017e02a611f801b00321fbc3fe85b5108220843ed91550cee0db405d80a9080e045c8b583d50436037c06b8741074a083c7ce4117847e045c0918fec822f046c00d81170175046e0918fee822f129c43740ff806e08fc093867703ba33a455f80a9017f14fc38440a981760c647ad80a91e7902ee82d90d70153013c22140378cee0db41554019806e0064860406d80ee2122020c06d0fbd00de0208037003202a48628a3f08ee000c2748f4e81531a4c82c8a8b1fc6000c7a785eb0b6a003c3e240418032010485f40a181fa05e404ec1b10e9d010602080370032027486180a10c563e72050c3a912e2031413c81eb21920284231409d813a054c44f90c7100e10bc4f28a0320b2152481284c3150e3d3a04ec5171fc6013404b889f094202ec53490c9027e1fc41814097886221243fb837306e9010600c90bf003200dc02090c5007a430a020c037003202fc2da90c5139a3d3c6748279219211dc02040719fc6273c8624067912225dc07f40378032006c85e40198032000c01b8067012e01c40a2873d013a25c41338f5521ea003c514409d828a089c39e8003013901c600c8067006e025c054836b056e045c51f800300e2270c7aa90f521e606f442490ed02a6219a08bcfa321de417c2e2878c8153006404b89c300ce00dc7d18fe9015243d2033c019000600dc0338227012e045c0a2873d0139045e00c8097006e019c1138003138601c44244097806e025a04eca9b1ea9025e00d90d080e300440078f26806f00640388037028a000c04b809d043228fc1828ff31ebe4444007849f009a195204ec145013a025c001810b001e001c3f7878d05ee08fc24f8a7b2209042e1868f591ebe46843498865058e2bbc79e4097828a025c04eca61094d025e033800306d6025c007809d0bca17ac17b876f0d9902760018a9b012f019c1868f59074614cc5308f3c806f0064038803706d60adc4e180030036072404b85fb000e212441185ef05ee125424f8165144e442c3a4820e812f270c424823f11ae272201bc037003201c400d80030392025c2fd89c305ee125424f8165144e44440548ff0812f000c4e1810b0bd6441c1418096806f006403380711386000c1b580370139042e51c8106813b067c11f873f025100de00c867306d613b484e85e5006e1b0a038c01906d601c48b580190006006c0a3809d0207006c230817521b5027600d801906d601c415b800300ce0272038c019003601c4081810b022e08640a586dd0481045e00d85990e7e409a085c00306d6067c00d833f1ea23f9486b9027109618f4140852320b62fb40f44103803626740018103003626740018067026902762308f9f21aa290482d407180360064001836b001601c4530809d022e046c10c813b04810276530801b0a2e042c08d89710432099c00b809c8237006c2cc852d20b501c600c836b0016000c00d805700e2046c00d899d020504d62cc8120823719cc1ff818109da109423383dd0376058422e844a80e300641b5800b00ae000c00d851706be04d42fa806718a21b841d3811b0cba01c448a8643039e0e64250832d035e047208dc99d023504ee14190da826b006c00c8003133a04d4081c1031f3d04d61af836b0ce60ffc276819f11be175426086c3146209ec13384610f2904a6478884882431184424411b867e436c14191510fb211843b341178ce60ffc276842507ba0a443b6410b8ce6060427686c30d760a442eb810983c6076204ecfe521ae027486d410795363c82081c46121b606fc7f2405d880a012402e40ad84f233840e1405d802201b43aa40418c220de4191838d03ed00f61d485eb0b12214c000813a80431f6c8aa85b5105a284c35988028033008486f803d0032017402080210036438486790e921ce06f40fd8f5281170034003405d8ce6008400c85f5007a006c86f90cf00ba47bc4f982790e4e152c10982170d361b6434f86d30e0e0734195817902ae288482e405d8036008486790df0032439c24f805d2052052c0c282f680bb006c01090df007a438400c805d21ce17bc872808b1f4225c4062827304ee045c14886fb057e03f2045c01b019a433a02ed0cf21be439c24f86110242130c7a9805d13fa099c2ff4021803200f401080410036022c87a90d121da43cc1d480ad018a07ac07acd5f1376344a056d0d11f4618ac876408b8082006c023808b075203d41338103015a1a442d99110815b40d405690328207006c023808b0752040c10c824104f60a0c888849f1206130c4fe82f7001e3d7a081c01b008e022c315810281530a0c05441039f5a02b47d540f5875217ec0ed81eb0ab6444446a80cd893e0a4a045d0fd015a43fa023d0db21a6436414184cf053e06aa010c0190bea) (ReplayFast.packedGroup 6 0x42fc2188548804f001401386cf0052005400c804521c2417431b8fe721ce3d4c025800f036a0ec40fa83630b1e221c18e40458032001401386cf00520114036806f009629c40ca800f141d01be798838f051a3fc47f581bd02e63fca036cf3d0b0e418483389df037a05cc8344045803200a402240278052001400c802700cb04dc2b28094804f00a42538005002a00640138065008a2a6c7a94065800a00642f285f1069e01d40379114808b129c0228a9b1e6101162188a1706ea0eac1348f60804f00a400280150036009c02281d7131e01d2013c01b03920b8c002801900ca179403a80271fa23dcc7fa8ff30b520b4c3fd9192804f00142f280750036072400c806d004e3e147d781a71f5901b679e8f61034e3d7a013c0050bca01d428b83ab00da009c0cd8066804f277c0c6843b05920a04013903080eb0db4060406d8bca00141b6818d0f0a16f41418675220d01961718848805300141b6839d0051011e218862c805328d400280150032011c4608005002a00a2023c019008e0bec0ca8431019e10142a94047946a019479880471e41019651a800f05fd01761b6813711ba0252020c2790226025201ec431086a44d2019c0110ecd00b6139836103b500a64248011001e3c92002c02d0036434401491ef000a086487784032182006487b834f04f21cfc3b0902b20be0524530812b0066437a016c019005247bc0028219069e09e400d85b5007a42f486690c50a621a4c432802d20b100f600c802923de001410c834f00821f8c8d889f304a209e439f805d00ca0b041038003025640bc816803d205101960a480f3092a226c50e405d803200a48f78219069e1f8c464801b21ba01b429891a10dee1be486d866d073d010601491ef000a086413c8ce90036010485e90c51e9e1a4c4e6905914c242fa020c019005247bc002821904f20434674834f13e607ac020808d013e051402e804d1fda3fcc14f878c80bb2a6c0854041803247bc10c8279021a27cc0f5801b21ba436c298828303ce0a7c3eb88590ff21204132849510ba2312002c019000a1fcc01491ef041209e400d8fa300824342002c02923de082413c801b00ba14c42f88005217a01d47ce40058052001402e85f10a6227cc8f78251041209e403282ef092a03cc1608207025601dc03ac04900e901de39f8f7c80cb00a4002805d0a6209e44f991ef0032006c8698065028e085c03b875b0006073c86789d921b619b404590d70be619ac004854b00f602947f281b1045a02c4161802f0e460572052c53105a2295c26180b5204d022e45f842f204e0efc24a80ac80f7006400d88c50e0a27ac095902680ef006c7cf8f510206022c336885917c2070a03ac545080a1102002c02904f233a400d805d0a6217c400290bd1f3a01dc024817a800b00a413c8ce900ba14c44f981eb003201d403d80490e76270c51a80a51f420eac36580051ef901ee00d827919d214c403a81c90be2041c2f8853102f501d613c8ce900363e7c7a881470116040c42c8be10eed01768f7820904f2006400d90dd00ba3eba016c1c110b900a601480bf003201d401687f3218201ec10c8765018a07ac4b882670432052c3ee85b50fde40ac41e882d0ed61ff44b6905f0306014c43a837f14c20fec12b90df01fa079c00f858104f626547f4407b817200b487990c100ea00a400c90ef11c6100c87780190fe6006c39f87df02ce1d84815886d0412417c0ee818314c2099c86f868b039600ca016c075017200a401685310be201ec39790c880f725c413380c5043214c42f8814b0e5e40cc2da87ef048e215c3fe827b0d7225b4261906713fa2584156402d8a6217c4016807b08ee211a03dc5f10b6a215c3ee883d0fbe45d43f78531108e1cfc39786b909363a74882840310ca0d64000837b053e164a03ac029017e02e400c90f72226127c03d9109018a07ac4b8826704320064866814b206e13a47b08003080e43ac88083a913fe01d459e407b80f61834291906b019b060c029848514b102fe13b821503b902e600d90d10032437429890d9155600a43f1806d0d0642f2036c01b21a2006486e853115560b1c00d90d1003242f4462873f108e060c0298a59204e12542858541081a29d42d0835080cb43548688f9f08fe4372020c40500920102014c029003201b400c80650fe602ac7d1406d8faa444c8798fab080a012429883f680cb006406689af1f5d011e21884e48053006400d8029008e171c88b8003138601b2023c0290036011c86c8019003643448678f9f21ba2aac298800315163d44462831520b5011e0148a350032006c8678aab00060482014c01b21b2006c01490bc800b011c0d6805501de001417080b901620d34193846b0a01011e07f8a4c805302fc00c801b21a24374555853105123f9406f80d7008e1f8c39f86270d060194014902681af006c868801921ba14c455580d701ca409c07f82c701de0014341888305c220ac06c90da81cb14c445f860f21ae10a4072819881ff015420681870a81037e86e8531155623144c140d78032006c86e80d7058e03bc0028683110627ac170882b21b6409c06cc2911329035e52686f5204e064414082a8817f006c7cf801b0032434486a90dd028e0b9205dc3b107761c0c1074045808a42fa054c01b1fc9025625a858a80df08641824037a2d6)))) (q (q (ReplayFast.packedGroup 6 0x1460ae84df00a100de00d806900521054210806e805320140128085003612540348035002600a40ad8007208e41fc7c68533001a1222012c36f00ce2a7200fc06b1fa9001e0039203000a2a74034838720fe00d483d806d09d1001e0388069000a00d40098009008601540298a9d006e0e1c2cb907f000e0f4400f842100c241f200fc035000a3f540348a9d20f20e1c83f80130922099c7c6800d0f2a09ec1e8801f07fa23a4372802500ea0762012c069006a004c2f281eb040e09640ea80250836188c08f83a50c0a0f2408c4007800a01a454e838720fe179401a801300e200dc248827904ce0154029804306fa001c41188a900ee0764103825912b2188431180830e220fec5498d110e0242c2041c5e50c8901de0218035000a01547ea9079002601c401b849104ce014c1be879504f601d61048074806f001454e800900d231440348005153a00242cb803500aa014c0218071006e12bc00f8077001a02144b4907f07fa23a201bc069000a2a742cb85e5032e197401b8645045e19a41988831023a0b5c48a4077806a004c1be84af1526007c01a8a9d000e20bc03b907f002a351c53f88e880ef001c421882f006a257447486570105009601a84af0766003405e80250ef6068a038c07700e101ee15e8bd080eb01d47c64077834a09cc09680ed02aa045203ac035017a00343ac806b0ef60fec20283e120f616741c28191074a0ee2038c00500d200d465d81eb05760ad410082c112e219fc7ea8f8d210202ec901907a80d3001423940238756008c3a64065886201342998855050e1f044218a7c806b001401a40518cee0c3c247403580de3d0c01a907b153a17ac841806520fe01b4028815b127e3e32028cf4300a2000c83e40518bd6420c0378f4300ca41fc02888c32101014654e85eb210600d483d806d0752170480e80691faa014406880711036207c8b191b11136411c590894d045a10a40c4839102620532038c2fd07f61e62034c3a9100620944159175236212041f182fc80cb01bc1b685eb210601a454e4035806a41fc0428a9c806b0c8483e8a9d08f22fdc843838b0bd6420c0e28673211241e4038908100ca00d47ea4065a112133c1c5836900ca245c11d4065a11211e442888ad00c901c65f183d3122a1464102406f8bde4212036c495093e059484340698cee1a32033c01b155500d62678815105622c401a908700cb218c13d82850a1e4072030c029245e017e1fe9088806b00d410f405d9092133c04d40578b760d2c19680450e6a1b0c36b87aa809713042434045865a1af2020c1e3027a08c201dc0510aed00de0fe877d0cc6128a014c601038e017a013c329004303f40f1813c8033018400c401f8bde443200cc203080e0f4c39b83650075001600f801900360fac00240198036007c85e801b0032007c55580270eb6001439f80210152409c1b680370015008600d801915560084813401f8052001400a90bf005200640028027003e171c1b6916b0fb6458c02080c504063f8c4878802808300a400c8005003e171c2da884106da45ac038401f803e00640148040806f00dc3ed9163008a09ec14a885b036607ac35786ff170501164fe81570986028c1ca83a5199101068668f9d06a6416200fc029000a005485f80051a4600a400c85c71fc616d442088bd003d00de1b6800b01d613ac02e81630d5d00a60138037005200141b6916b002a006446087ef0e7e1dac814800b073a285402e81eb144500a601b8027000a00643ad8045005217941a78aa70faa03144b8821902e601040f585f9154a29c43268d5f13763622022c0bf04f204dc0a78971101900a600c8045004e1d6c002836d006e45ac00a85b50e7e21047e189a7139e048c320902f0cea40b40208028808b009c002836d006e45ac0058a1503d6080c0224037800a005400c8037118202ac7d04037806e00141b680190096002c691804300ae00642da873f108240dc7be854f2031012e00c8037146a012c02bc0cf112a00440a8404b806e16d439f88411f8627447be4037800a0db42bf80270032015c691805d006e033c5528011050600141b6800b048225f4514403780320014691805d0fde1ff43b5800506da012c6788011006d01760758dc10ae1015e013800506da002c00c805704de01740f58203008a29c41a78aa70faa0ea40b980f51549011642d827b050627f427580c68083080c03340299f8640dc81880f12069009e01480270032171a014c027003600a485e4027808a009c002801506da00648b582b7069e06544608aa702e6010455287d509c6054c53840458052009c002836d0032006c15b8044805300141b6802722d600a2020d1ef026e02540208217158d00a6014801b0e76072417f404b8fde1ff43b5884919e205f2014c0271a460012013c027003642f401380050032006c01486cf002a3f9486990cf1ea20eb4105883721ae19d40b984ab024500a600c80050096009c00d8aab0051012e02e8064808b416c462801900364374002873f2342409c86d84eb0cea0ac2014c01b004e3d447f2801b21b2006486e8005002a01a428b85bf0fde1f743b587fd10fa00a486d8283103a357c8a890d703d607c40f6822303b607640338267041243548a6871302ce0b2c22d86068053005486786750245009e01380191e9e171c7f18005002a) (q (ReplayFast.packedGroup 6 0x142c066400980d601bc034856108e22a3420e80c500122282035c06f1a7621d40358215019a002438680e080eb098c03a406f80122a340c1805300de167c2d38351083a0864062807f06fd01be03c807d01ba0dfc03788a103b101f60968273029101e65468d3b0306014c175816f0abe130413c89f302920b04904407780a6060c03b829d02ba121c097807880ef10440438475070901d68488455212d01c62cf856705d5012e03580091a76060c029874f081a06bc1a880fd0b42169c0968275009501be1bf847110e901b642e8a8f029101ae0c18053010e094c43a4069817e0332033c01d00a23f52032d08b00ca411c22c853712d606a48434065802a41f41b482b7008d015e09c896d04ce038a023c0571fa9001e003804680c3001c153405f800e025a02ec007078d0166003827080af001c13f4055800e284a028c0070245011600380f68083001c176403f800e0c6201ec007007d00ee00386408073001c2964037800e205a01ac0070fed00c600387dc805f001c1f84027800e18d2004c0090739008600387ee803b00248b54013801600263ad800506da0dac2dc801d00e2008427b864900263f54004833100ba0dac2dc893d0c96017a004c00506da004c7ea836b003a008432484f700e240741b480091226064c01a893d0132024c48e88ef004e0cb449080fb120200c4017892b03b60764074807d010225240b4893106e2412201ac36d000a007480e80131faa0dac01084f70c92244c0c983690012112406d84650112021c10c818320a241243ab904a80270dac00e836d000a008432484f7203a034403880371242004c198891301f6240411680690a560ca400484470222119428e8a8901ce150c01d401381a201c401b808f06d600741b680050042192427b80590026460c48e806b0c5201942d38446804301c400e80090042034401a80b10362015201ac02101a201c401b801d0b760dac116805700d21b0c101852b02be2e1a010c071003a16ec0108045065a14bc3614021800e00140108fd5003a40741b5803900be00d40808060807316e41b5806d0c9500867ea836b0b7201741b585b90c96017c48d401d80e2007400280130626008401c8331065e27f47ea80f906da0dac2dc8939021e13bc32584f90a26017c4a08947123e23fc35380c28073010401c8005003a008401e815680770db41b485bb001216e4387803b1252252c49a892d06e2231201ecfd50f120d241b585b903c2192c01e805f006a246c03080512111010600e802112721aba01cc005003a00847ea836b0b7200e408e832d00820176036844e80830dac2dc864b008100e600e805d0266144401c405d86da0dac277404180be246c4768091122100ee38781710d61008606881b3006e047402e851502290076004801d01a201040ac81e3004200ec0ee4041803a03440048041016206cc0384041803a01a40688067008200dc0ab406981a200248c180b3066201c200ec00506d63f5400e8069089e08cc02f803512360184144908a80d301a4037807183c62c5c010406f8b7616e414886c300de192a034c35500420cc4038401d8b7616e400e802700d21c3a00ec077000e00147ea85b90b760dac2278233007a017c00e891b0a46018432090810406042414885fd02ad009e1aa802680d3148c034801d00ee0d541988020803b00147ea878906d6113c119805f1236018400e908480d3001c29180051faa1e241b5807500ee017c034803480ef0dac2dc8a4a80eb0d5401080718522055a037c36b05ae11242358cc880db11a4322406b86da0dac27b864911de248411e80c9063608a43c8406994c61a3a033c36b00120cc405380af01961694224406581a20db42dd836b001216e48c180b10a56111c27884651512015430c85430c921c3c358894e80c308e4851405f886210d4851403d84660dac2278fd506d20cfc01e891a80bb0db41b584ef023901561b685bb06d603440dc803707ad0146003805c80770c2401d403780120cb419780b0806b0db483f402d800e013404b4029800e2a6a012c043001d008e00387de802f001c2da400f9092001e00b8005000e01a454e806f203a41f400a878320fe421c007907b14861b8c01190892102411c83c84d30a660a1433d8482801f00d4007885e80470014003901d002e41f400a907f00d22a740378783210e00d452186e32112420483c84d30cfa0a1424a88630b562a2c4568f8d03463f5200bc0350046003c00b4023800a2a7483d8023010a41fa011c005000e407454e836900de01a40cf908909ae00d4174800d136a3e3200bc01707ce00d200fc00520f9005e0118034800f001c002806e800f001c00f8209002e009403485e50cba0b9c1598196803f007c003c005002e001c39d8025006a004c1be802d092209e4840907b208e3e34843840507621d3421b81a120f9007e0028069002e009401a907b1f1a054c202801e802f00140348971043247bc3b2806f153a03140128007006a41ec8439047001e00a48408153002e26447ea907d00ca41fa014c04f006a003c002806f00d2004c2f285bf076232fc21b834d0cbe41fc1de801507f61d3483e4025803601bc0288055003601a40148025006e10641b48007033e1cec02f907c80a3006c0348029082a103c012805120fd015601a800d003601a401484191f19) (ReplayFast.packedGroup 5 0x14023800506d2017411d40098016480c02180050012000c7a14009801e00340048f8c8017001402e9046800f001400b907b002a41f40088fd5000e002a00bc01b000a420c042806520f1004600281d100220db415b904720f200843fe805700690046008907a8017005c005803e802f00fc01288f5002e0094011800500323f52011c0050036420c84290890062223c011886b087223e4082864f004e0e9435283850b960fec0f58ccb101d0096002802520f5005e01290d321f600b400b884114b6006c87c840b1f4900b601290d321f63fac00d83b521f100960168033004a0db48b587571fd500ce01680531f4900b60128053005a00cc33a86771f523e347d68faf0032092419a4033804a100c020402d804a074400283a91faa23e4842402580360014841401b802a007c00d8005004a41ec0e88005002100960028fd5005a00ba00dc015004a006c83e40258036011c1c392030086422c69190470a6e122c01b401986da45ac0028017108200648428f8d0816420a00cc00506da0e1c8459085056e0edc8234011802e00cc7c6400b800a0064842800b1e86170c0ad81d10f11002e01d836d001600447c681d10091002e1b680250015006601d836d000a0114005804b22d6006483d404b880e080c0394045800a41ec7a19085008e00141b6916b056e3e34823800d009d00ee01d803f802a007a01dc005009600fc01d8f43003a3f5403386752112135c02a403f800a3e340ad800f000a012c008803e8077012c002803b007f41ec00284b311ea09f484483a5008900ee0258005075601148448675007d00d6042908a800f10c4026805103ee0164218804d0cee00d400380550076422c1fd84050a46130c29b848d00b618bc82880090315016e7ca8009209d013e027805b0f46422a029c033002d01261018a15001500ce02480328097001480e402f800a41ea004c18300a60024017816b0362012c0f1827300f60522025c02f14b2060c004805302d606c400e81ad06020b6c52d8d3b10ea265c8f7807101fa09cc036402f8a46002400e80050306018c43a8219042a01a42cf853d0abe121c42e880505d60af41338279056e012c0d682c7049a10a4843802f107e1fe44648074805f00bc24b907a80d3018c43a800900d6034c0348d3b0a82057420f827302f202740f14063801201ac069801d1a7615840318541017e1d94050406b80d2002400e818300a62efc04382190ac201dc20e40698012007469d818300a616842d3812501aa021c1ab846505d601a42608149241627ca034c183177e0024029827303c606c42c080b6801334ec0c1805300de00245df8087042a))) (q (ReplayFast.packedGroup 2 0xeac7a1400f800a421a006c49f0079002e002800110320022000c0050002010c009815a8003003c005801d000a0024001801f0002017c7ea400b800a168c0044003801200140018f4300163f5402680288017051454580070012018401c8f84800f001c0054009800e0024005c00520fd00260178009003e) (q (ReplayFast.packedGroup 1 0x3c24a80f3023e01ec015849106821ddc412895d2111003e0028003003e00047a180090756002c01e400d801600140008003003e001c004800f001a) (ReplayFast.packedGroup 0 0x12001c001801f00020014005800d1e860eac4f9827903d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39636 : (runProg 6 (evenMask 217) (s39636,get4 s39636 0) p39636).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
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
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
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
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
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
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h57 h66 h67 h73 h74 h82 h83 h85 h89 h101 h111 h114 h115 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s39636 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3566,(R Z7124 u89 89),(R u1 Z4 1)⟩,⟨(R u82 Z1030 82),Z4940,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u37 Z1929 37),Z5476,(R u37 Z1929 37),(R u37 Z1929 37)⟩,⟨Z2750,Z6152,Z2750,Z2750⟩⟩,⟨⟨Z289,Z3793,(R (R (R Z7572 u21 21) u83 83) u85 85),Z289⟩,⟨Z1374,Z5042,Z1374,Z1374⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5608,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2962,(R (R Z6465 u21 21) u85 85),Z2962,Z2962⟩⟩,⟨⟨Z531,Z4100,(R (R Z7677 u21 21) u85 85),Z531⟩,⟨(R u96 Z1546 96),Z5167,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2249 48),Z5759,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3150,Z6672,Z3150,Z3150⟩⟩,⟨⟨(R Z697 u10 10),Z4763,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1749,Z5283,Z1749,Z1749⟩,⟨(R u48 Z2409 48),(R Z5872 u127 127),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3357,Z6922,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z159,Z3639,(R Z7325 u83 83),Z159⟩,⟨Z1155,Z4968,Z1155,Z1155⟩,⟨(R Z1973 u101 101),Z5513,(R Z1973 u101 101),(R Z1973 u101 101)⟩,⟨(R Z2782 u114 114),Z6276,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨(R Z326 u3 3),Z3832,(R Z7600 u83 83),(R Z326 u3 3)⟩,⟨(R u32 Z1414 32),Z5063,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2158 u10 10),Z5665,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R Z2998 u114 114),(R (R Z6485 u21 21) u85 85),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z574,Z4492,(R Z7701 u89 89),Z574⟩,⟨(R u32 Z1580 32),Z5198,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2287 112),(R Z5788 u127 127),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3181,(R (R Z6719 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨Z742,Z4818,Z742,Z742⟩,⟨(R (R Z1815 u67 67) u115 115),Z5310,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2478 112),(R Z5986 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3425,(R (R Z6973 u21 21) u85 85),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3668,Z7365,(R Z193 u66 66)⟩,⟨(R u32 Z1216 32),Z4993,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2010,Z5545,Z2010,Z2010⟩,⟨Z2829,Z6344,Z2829,Z2829⟩⟩,⟨⟨Z357,Z3864,(R (R (R Z7636 u21 21) u85 85) u89 89),Z357⟩,⟨(R u96 Z1456 96),Z5093,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2183,(R Z5701 u127 127),Z2183,Z2183⟩,⟨(R (R Z3050 u115 115) u127 127),Z6536,(R (R Z3050 u115 115) u127 127),(R (R Z3050 u115 115) u127 127)⟩⟩,⟨⟨Z627,Z4640,Z7829,Z627⟩,⟨(R u32 Z1635 32),Z5230,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R (R Z2342 u101 101) u111 111),(R Z5816 u127 127),(R (R Z2342 u101 101) u111 111),(R (R Z2342 u101 101) u111 111)⟩,⟨Z3235,Z6792,Z3235,Z3235⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4905,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1850,Z5368,Z1850,Z1850⟩,⟨Z2645,Z6040,Z2645,Z2645⟩,⟨Z3454,Z7017,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z262,Z3716,(R (R Z7428 u21 21) u85 85),Z262⟩,⟨(R (R Z1278 u9 9) u57 57),Z5016,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u48 Z2048 48),(R Z5571 u127 127),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2872,(R Z6440 u83 83),Z2872,Z2872⟩⟩,⟨⟨Z404,Z3882,(R (R Z7654 u21 21) u85 85),Z404⟩,⟨(R (R Z1514 u85 85) u89 89),Z5139,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2223,(R Z5731 u127 127),Z2223,Z2223⟩,⟨Z3101,Z6630,Z3101,Z3101⟩⟩,⟨⟨Z658,(R Z4728 u127 127),Z658,Z658⟩,⟨(R u96 Z1655 96),Z5263,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2376 112),(R Z5856 u127 127),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3323,(R (R Z6828 u21 21) u85 85),Z3323,Z3323⟩⟩,⟨⟨(R Z957 u3 3),Z4924,(R Z957 u3 3),(R Z957 u3 3)⟩,⟨(R u37 Z1874 37),(R Z5417 u127 127),(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨(R Z2679 u115 115),Z6084,(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3512,(R Z7106 u83 83),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3613,Z7132,(R u65 Z30 65)⟩,⟨Z1095,Z4944,Z1095,Z1095⟩,⟨(R u37 Z1934 37),(R Z5487 u127 127),(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨(R Z2757 u50 50),Z6168,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R Z296 u66 66),Z3810,(R (R (R Z7576 u21 21) u83 83) u85 85),(R Z296 u66 66)⟩,⟨Z1379,(R Z5050 u127 127),Z1379,Z1379⟩,⟨Z2115,(R Z5624 u127 127),Z2115,Z2115⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6470 u21 21) u85 85),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z537 u3 3),(R Z4185 u127 127),(R (R Z7681 u21 21) u85 85),(R Z537 u3 3)⟩,⟨(R u96 Z1557 96),Z5184,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2259 48),(R Z5767 u127 127),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3154 u127 127),Z6688,(R Z3154 u127 127),(R Z3154 u127 127)⟩⟩,⟨⟨Z705,Z4773,Z705,Z705⟩,⟨(R (R Z1763 u66 66) u114 114),Z5290,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u48 Z2457 48),Z5934,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3384,Z6936,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3645,(R (R Z7334 u21 21) u85 85),(R Z164 u3 3)⟩,⟨Z1173,Z4972,Z1173,Z1173⟩,⟨Z1977,Z5526,Z1977,Z1977⟩,⟨Z2787,Z6292,Z2787,Z2787⟩⟩,⟨⟨Z336,Z3849,(R Z7604 u83 83),Z336⟩,⟨(R u32 Z1425 32),Z5067,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2164,(R Z5671 u127 127),Z2164,Z2164⟩,⟨Z3009,(R (R Z6492 u21 21) u85 85),Z3009,Z3009⟩⟩,⟨⟨(R Z591 u10 10),Z4536,(R Z7725 u89 89),(R Z591 u10 10)⟩,⟨(R u96 Z1600 96),Z5202,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u37 Z2303 37),Z5797,(R u37 Z2303 37),(R u37 Z2303 37)⟩,⟨Z3191,Z6729,Z3191,Z3191⟩⟩,⟨⟨Z748,Z4863,Z748,Z748⟩,⟨Z1821,Z5328,Z1821,Z1821⟩,⟨(R u112 Z2482 112),Z6004,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3433,(R (R Z6978 u21 21) u85 85),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3675,(R Z7413 u83 83),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u96 Z1229 96),Z4997,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2025 u101 101) u111 111),Z5549,(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,⟨(R (R Z2838 u115 115) u127 127),(R (R (R Z6404 u21 21) u83 83) u85 85),(R (R Z2838 u115 115) u127 127),(R (R Z2838 u115 115) u127 127)⟩⟩,⟨⟨Z374,Z3870,(R (R (R Z7640 u21 21) u85 85) u89 89),Z374⟩,⟨Z1472,(R Z5101 u127 127),Z1472,Z1472⟩,⟨Z2200,Z5710,Z2200,Z2200⟩,⟨Z3066,Z6552,Z3066,Z3066⟩⟩,⟨⟨Z634,Z4652,Z634,Z634⟩,⟨(R u96 Z1643 96),Z5247,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2348,Z5828,Z2348,Z2348⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6809 u83 83),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4910,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1854,Z5374,Z1854,Z1854⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6052 u83 83),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3460,Z7062,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z269,Z3759,(R (R Z7432 u21 21) u85 85),Z269⟩,⟨Z1311,(R Z5020 u127 127),Z1311,Z1311⟩,⟨(R u112 Z2064 112),Z5578,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2891,(R (R (R Z6449 u21 21) u85 85) u89 89),Z2891,Z2891⟩⟩,⟨⟨(R u74 Z501 74),Z3886,(R (R Z7658 u21 21) u85 85),(R u74 Z501 74)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5144,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2230,(R Z5742 u127 127),Z2230,Z2230⟩,⟨Z3107,Z6642,Z3107,Z3107⟩⟩,⟨⟨(R Z665 u73 73),Z4736,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5267 u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2386 112),Z5860,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3327,Z6847,Z3327,Z3327⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4928,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u37 Z1885 37),(R Z5430 u127 127),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u49 Z2686 49),Z6098,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3530,(R (R Z7111 u21 21) u85 85),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3617,Z7157,(R u1 Z42 1)⟩,⟨(R u82 Z1133 82),Z4949,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1963,Z5501,Z1963,Z1963⟩,⟨Z2768,(R (R Z6246 u21 21) u85 85),Z2768,Z2768⟩⟩,⟨⟨Z308,Z3823,(R (R Z7583 u83 83) u89 89),Z308⟩,⟨Z1405,(R Z5055 u127 127),Z1405,Z1405⟩,⟨(R Z2134 u73 73),(R Z5646 u127 127),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z2984,(R (R Z6476 u21 21) u85 85),Z2984,Z2984⟩⟩,⟨⟨Z548,Z4224,(R (R Z7685 u21 21) u85 85),Z548⟩,⟨(R u96 Z1561 96),(R Z5189 u127 127),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2273 112),Z5777,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3158,Z6704,Z3158,Z3158⟩⟩,⟨⟨Z724,Z4778,Z724,Z724⟩,⟨(R (R Z1787 u3 3) u33 33),Z5298,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2463 48),Z5950,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3392,(R Z6961 u83 83),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z185,Z3653,(R (R Z7339 u21 21) u85 85),Z185⟩,⟨(R (R Z1196 u83 83) u85 85),Z4977,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u37 Z1990 37),Z5534,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨Z2797,Z6310,Z2797,Z2797⟩⟩,⟨⟨(R Z347 u67 67),Z3855,(R Z7620 u83 83),(R Z347 u67 67)⟩,⟨(R u32 Z1432 32),Z5071,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2170,Z5684,Z2170,Z2170⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6508 u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z599,Z4600,(R Z7731 u89 89),Z599⟩,⟨(R u96 Z1606 96),Z5212,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u37 Z2312 37),Z5807,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3210,(R (R Z6736 u21 21) u85 85),Z3210,Z3210⟩⟩,⟨⟨Z764,Z4879,Z764,Z764⟩,⟨Z1834,Z5335,Z1834,Z1834⟩,⟨(R u112 (R Z2487 u111 111) 112),Z6014,(R u112 (R Z2487 u111 111) 112),(R u112 (R Z2487 u111 111) 112)⟩,⟨Z3439,(R Z6982 u89 89),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3699,(R Z7418 u83 83),(R u65 Z221 65)⟩,⟨(R u96 Z1238 96),Z5002,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2030,Z5555,Z2030,Z2030⟩,⟨Z2843,(R Z6414 u83 83),Z2843,Z2843⟩⟩,⟨⟨Z380,Z3874,(R (R Z7645 u21 21) u85 85),Z380⟩,⟨Z1479,Z5116,Z1479,Z1479⟩,⟨Z2204,Z5715,Z2204,Z2204⟩,⟨Z3077,Z6566,Z3077,Z3077⟩⟩,⟨⟨(R Z641 u9 9),Z4693,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u96 Z1647 96),Z5253,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2352 48),(R Z5837 u127 127),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z6819 u21 21) u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4915,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1859,Z5380,Z1859,Z1859⟩,⟨Z2671,(R Z6058 u89 89),Z2671,Z2671⟩,⟨Z3498,(R (R Z7070 u21 21) u85 85),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z275,Z3763,Z7444,Z275⟩,⟨(R (R Z1333 u10 10) u18 18),Z5030,(R (R Z1333 u10 10) u18 18),(R (R Z1333 u10 10) u18 18)⟩,⟨(R u112 Z2071 112),Z5582,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2927 113),(R (R Z6453 u21 21) u85 85),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4052,(R (R Z7669 u21 21) u85 85),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1522 32),Z5152,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2237 u111 111),(R Z5746 u127 127),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3120,Z6650,Z3120,Z3120⟩⟩,⟨⟨(R Z670 u73 73),Z4745,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1723,Z5271,Z1723,Z1723⟩,⟨(R u112 Z2390 112),Z5864,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3335,(R Z6888 u83 83),Z3335,Z3335⟩⟩,⟨⟨Z997,Z4932,Z997,Z997⟩,⟨(R u37 (R Z1892 u33 33) 37),Z5455,(R u37 (R Z1892 u33 33) 37),(R u37 (R Z1892 u33 33) 37)⟩,⟨(R u49 (R u37 Z2698 37) 49),(R (R Z6122 u21 21) u85 85),(R u49 (R u37 Z2698 37) 49),(R u49 (R u37 Z2698 37) 49)⟩,⟨Z3540,(R (R Z7115 u21 21) u85 85),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨Z154,Z3632,(R (R Z7295 u21 21) u85 85),Z154⟩,⟨(R u82 Z1140 82),Z4957,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z1969,Z5506,Z1969,Z1969⟩,⟨Z2775,Z6266,Z2775,Z2775⟩⟩,⟨⟨Z320,Z3828,(R Z7590 u83 83),Z320⟩,⟨(R (R Z1410 u83 83) u89 89),Z5059,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2139,Z5653,Z2139,Z2139⟩,⟨(R Z2993 u114 114),(R (R Z6481 u21 21) u85 85),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4384,(R Z7693 u89 89),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1576 32),Z5194,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2280 112),(R Z5782 u127 127),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3175,Z6713,Z3175,Z3175⟩⟩,⟨⟨Z738,Z4805,Z738,Z738⟩,⟨Z1796,(R Z5306 u127 127),Z1796,Z1796⟩,⟨(R u48 Z2468 48),Z5966,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3397,(R Z6968 u83 83),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3661,(R Z7343 u89 89),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R Z1200 u83 83) u85 85),Z4983,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z1996,(R Z5541 u127 127),Z1996,Z1996⟩,⟨(R Z2810 u51 51),Z6328,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R Z352 u67 67),Z3860,(R Z7627 u83 83),(R Z352 u67 67)⟩,⟨(R u96 Z1446 96),Z5078,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u74 Z2178 74),Z5695,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3041,(R Z6524 u89 89),Z3041,Z3041⟩⟩,⟨⟨Z618,Z4609,Z7768,Z618⟩,⟨(R u32 Z1629 32),Z5223,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2327,Z5812,Z2327,Z2327⟩,⟨Z3228,(R (R Z6767 u21 21) u85 85),Z3228,Z3228⟩⟩,⟨⟨(R Z773 u111 111),Z4901,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1845,(R Z5339 u127 127),Z1845,Z1845⟩,⟨(R u113 Z2516 113),Z6022,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3447,Z6992,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z247,Z3706,(R (R (R Z7423 u21 21) u85 85) u89 89),Z247⟩,⟨(R u96 Z1245 96),Z5012,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2041 48),Z5562,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2865,(R Z6428 u83 83),Z2865,Z2865⟩⟩,⟨⟨Z386,Z3878,(R (R Z7649 u21 21) u85 85),Z386⟩,⟨(R Z1490 u21 21),Z5132,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2210,Z5722,Z2210,Z2210⟩,⟨Z3082,Z6582,Z3082,Z3082⟩⟩,⟨⟨Z648,Z4716,Z648,Z648⟩,⟨(R u96 Z1651 96),Z5259,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2362 48),(R Z5849 u127 127),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3319,(R (R Z6824 u21 21) u85 85),Z3319,Z3319⟩⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R Z4920 u127 127),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨Z1866,Z5394,Z1866,Z1866⟩,⟨(R (R Z2675 u114 114) u115 115),Z6068,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3505,(R Z7097 u83 83),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z282,Z3769,(R (R (R (R Z7567 u21 21) u83 83) u85 85) u89 89),Z282⟩,⟨(R u82 (R u74 Z1353 74) 82),Z5034,(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨Z2083,(R Z5586 u127 127),Z2083,Z2083⟩,⟨(R Z2942 u89 89),(R (R Z6457 u21 21) u85 85),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z512,Z4072,(R (R Z7673 u21 21) u85 85),Z512⟩,⟨(R u32 Z1532 32),Z5160,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2242,(R Z5751 u127 127),Z2242,Z2242⟩,⟨(R Z3131 u57 57),Z6664,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z692 u10 10),Z4757,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z5276 u127 127),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2405 48),(R Z5868 u127 127),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3351,Z6897,Z3351,Z3351⟩⟩,⟨⟨(R Z1015 u18 18),(R Z4936 u127 127),(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R u37 (R Z1897 u33 33) 37),Z5467,(R u37 (R Z1897 u33 33) 37),(R u37 (R Z1897 u33 33) 37)⟩,⟨(R (R Z2731 u85 85) u101 101),Z6134,(R (R Z2731 u85 85) u101 101),(R (R Z2731 u85 85) u101 101)⟩,⟨Z3559,(R Z7119 u89 89),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3572,(R Z7126 u89 89),(R u1 Z6 1)⟩,⟨(R u82 Z1031 82),Z4941,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u37 Z1930 37),Z5478,(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨Z2754,Z6156,Z2754,Z2754⟩⟩,⟨⟨Z293,Z3794,(R (R (R Z7573 u21 21) u83 83) u85 85),Z293⟩,⟨Z1375,Z5044,Z1375,Z1375⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5610,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2965,(R (R Z6466 u21 21) u85 85),Z2965,Z2965⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4124,(R (R Z7678 u21 21) u85 85),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1547 96),Z5173,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2253 48),(R Z5760 u127 127),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3151,Z6680,Z3151,Z3151⟩⟩,⟨⟨(R u74 Z702 74),(R Z4767 u127 127),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R Z1759 u114 114),(R Z5284 u127 127),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2410 48),Z5879,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3359,(R Z6933 u83 83),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z161,Z3641,(R Z7330 u83 83),Z161⟩,⟨Z1165,Z4969,Z1165,Z1165⟩,⟨(R Z1974 u101 101),Z5522,(R Z1974 u101 101),(R Z1974 u101 101)⟩,⟨(R Z2783 u114 114),Z6284,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z328,Z3842,(R Z7601 u83 83),Z328⟩,⟨(R u32 Z1419 32),Z5064,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2159 u10 10),Z5666,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2999,(R (R Z6486 u21 21) u85 85),Z2999,Z2999⟩⟩,⟨⟨(R Z586 u10 10),(R Z4509 u127 127),(R Z7713 u89 89),(R Z586 u10 10)⟩,⟨(R u32 Z1581 32),Z5199,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2295,Z5792,Z2295,Z2295⟩,⟨Z3182,(R Z6720 u89 89),Z3182,Z3182⟩⟩,⟨⟨Z743,Z4843,Z743,Z743⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z5311 u127 127),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2479 112),Z5992,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3427,(R (R Z6975 u21 21) u85 85),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z194,Z3670,Z7391,Z194⟩,⟨(R u32 Z1218 32),Z4994,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2013,Z5546,Z2013,Z2013⟩,⟨(R (R Z2834 u115 115) u127 127),Z6348,(R (R Z2834 u115 115) u127 127),(R (R Z2834 u115 115) u127 127)⟩⟩,⟨⟨Z359,Z3866,(R (R (R Z7637 u21 21) u85 85) u89 89),Z359⟩,⟨(R u96 Z1457 96),Z5094,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2189,(R Z5704 u127 127),Z2189,Z2189⟩,⟨(R (R Z3051 u115 115) u127 127),Z6542,(R (R Z3051 u115 115) u127 127),(R (R Z3051 u115 115) u127 127)⟩⟩,⟨⟨Z628,Z4641,Z7851,Z628⟩,⟨(R u32 Z1636 32),Z5236,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R (R Z2343 u101 101) u111 111),Z5819,(R (R Z2343 u101 101) u111 111),(R (R Z2343 u101 101) u111 111)⟩,⟨Z3236,(R (R (R Z6806 u21 21) u83 83) u85 85),Z3236,Z3236⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4906,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1851,Z5371,Z1851,Z1851⟩,⟨Z2646,Z6042,Z2646,Z2646⟩,⟨Z3455,(R (R Z7056 u21 21) u85 85),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z263,Z3721,(R (R Z7429 u21 21) u85 85),Z263⟩,⟨(R (R Z1279 u9 9) u57 57),Z5017,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u48 Z2050 48),Z5574,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2873,(R Z6442 u83 83),Z2873,Z2873⟩⟩,⟨⟨Z405,Z3883,(R (R Z7655 u21 21) u85 85),Z405⟩,⟨(R Z1515 u89 89),Z5140,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2224,Z5733,Z2224,Z2224⟩,⟨Z3103,Z6632,Z3103,Z3103⟩⟩,⟨⟨Z659,(R Z4732 u127 127),Z659,Z659⟩,⟨(R u96 Z1656 96),Z5264,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2377 112),Z5857,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3324,(R Z6829 u89 89),Z3324,Z3324⟩⟩,⟨⟨(R Z958 u51 51),Z4925,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u37 Z1879 37),Z5423,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2680 u114 114),Z6090,(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3514,(R (R (R Z7107 u21 21) u85 85) u89 89),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z3614,Z7133,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨(R (R Z1116 u18 18) u21 21),Z4945,(R (R Z1116 u18 18) u21 21),(R (R Z1116 u18 18) u21 21)⟩,⟨Z1943,(R Z5493 u127 127),Z1943,Z1943⟩,⟨(R Z2759 u50 50),(R Z6242 u83 83),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R Z298 u66 66),Z3813,(R (R (R Z7577 u21 21) u83 83) u85 85),(R Z298 u66 66)⟩,⟨Z1380,Z5051,Z1380,Z1380⟩,⟨Z2121,Z5628,Z2121,Z2121⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6472 u21 21) u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4192,(R (R Z7682 u21 21) u85 85),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1558 96),Z5185,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2260 48),Z5771,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3155 u127 127),Z6692,(R Z3155 u127 127),(R Z3155 u127 127)⟩⟩,⟨⟨Z706,Z4774,Z706,Z706⟩,⟨Z1765,(R Z5291 u127 127),Z1765,Z1765⟩,⟨(R u48 Z2458 48),Z5942,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3385,Z6945,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3647,(R (R Z7336 u21 21) u85 85),(R Z165 u3 3)⟩,⟨Z1184,Z4973,Z1184,Z1184⟩,⟨(R u37 Z1978 37),Z5528,(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨Z2789,(R (R Z6301 u21 21) u85 85),Z2789,Z2789⟩⟩,⟨⟨Z341,Z3850,(R Z7614 u83 83),Z341⟩,⟨(R u32 Z1426 32),Z5068,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2166 74),Z5678,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3018,(R Z6496 u89 89),Z3018,Z3018⟩⟩,⟨⟨(R u74 Z593 74),Z4568,(R Z7726 u89 89),(R u74 Z593 74)⟩,⟨(R u96 Z1601 96),Z5203,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2305,(R Z5801 u127 127),Z2305,Z2305⟩,⟨Z3205,Z6730,Z3205,Z3205⟩⟩,⟨⟨Z749,Z4868,Z749,Z749⟩,⟨Z1822,Z5330,Z1822,Z1822⟩,⟨(R u112 Z2483 112),Z6006,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3434,(R (R Z6979 u21 21) u85 85),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3677,(R Z7414 u83 83),(R u1 Z205 1)⟩,⟨(R u96 Z1232 96),Z4999,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2027 u101 101) u111 111),(R Z5550 u127 127),(R (R Z2027 u101 101) u111 111),(R (R Z2027 u101 101) u111 111)⟩,⟨(R (R Z2839 u115 115) u127 127),(R (R Z6406 u83 83) u89 89),(R (R Z2839 u115 115) u127 127),(R (R Z2839 u115 115) u127 127)⟩⟩,⟨⟨Z377,Z3871,(R (R (R Z7641 u21 21) u85 85) u89 89),Z377⟩,⟨Z1473,Z5104,Z1473,Z1473⟩,⟨Z2201,Z5711,Z2201,Z2201⟩,⟨Z3067,Z6556,Z3067,Z3067⟩⟩,⟨⟨Z638,Z4656,Z638,Z638⟩,⟨(R u96 Z1644 96),Z5248,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2349 48),Z5832,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6815 u83 83),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4911,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1856,Z5375,Z1856,Z1856⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6053 u21 21) u85 85),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3462,Z7063,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z270,Z3760,(R (R Z7433 u21 21) u85 85),Z270⟩,⟨Z1314,Z5021,Z1314,Z1314⟩,⟨(R u112 Z2065 112),Z5579,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2892,(R (R (R Z6450 u21 21) u85 85) u89 89),Z2892,Z2892⟩⟩,⟨⟨(R u74 Z504 74),Z3980,(R (R Z7659 u21 21) u85 85),(R u74 Z504 74)⟩,⟨Z1519,Z5145,Z1519,Z1519⟩,⟨Z2231,Z5743,Z2231,Z2231⟩,⟨Z3108,Z6644,Z3108,Z3108⟩⟩,⟨⟨(R Z666 u73 73),Z4739,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5268,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2387 112),(R Z5861 u127 127),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3328,Z6851,Z3328,Z3328⟩⟩,⟨⟨Z989,Z4929,Z989,Z989⟩,⟨(R u37 Z1886 37),(R Z5442 u127 127),(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨(R u49 (R u37 Z2687 37) 49),Z6100,(R u49 (R u37 Z2687 37) 49),(R u49 (R u37 Z2687 37) 49)⟩,⟨Z3531,(R (R Z7112 u21 21) u85 85),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3618,Z7163,Z141⟩,⟨(R u82 Z1134 82),Z4950,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1966,(R Z5502 u127 127),Z1966,Z1966⟩,⟨Z2769,(R (R Z6248 u21 21) u85 85),Z2769,Z2769⟩⟩,⟨⟨Z309,Z3824,(R (R Z7585 u83 83) u89 89),Z309⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z5056 u127 127),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R Z2135 u73 73),(R Z5649 u127 127),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2985,(R (R Z6477 u21 21) u85 85),Z2985,Z2985⟩⟩,⟨⟨Z557,Z4232,(R (R Z7686 u21 21) u85 85),Z557⟩,⟨Z1572,(R Z5191 u127 127),Z1572,Z1572⟩,⟨(R u112 Z2274 112),(R Z5778 u127 127),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3163,Z6708,Z3163,Z3163⟩⟩,⟨⟨Z735,Z4779,Z735,Z735⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5303,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2465 48),Z5951,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3393,(R Z6962 u83 83),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z186,Z3656,(R (R Z7340 u21 21) u85 85),Z186⟩,⟨(R (R Z1197 u83 83) u85 85),(R Z4978 u127 127),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u37 Z1991 37),Z5537,(R u37 Z1991 37),(R u37 Z1991 37)⟩,⟨Z2807,Z6312,Z2807,Z2807⟩⟩,⟨⟨(R Z348 u67 67),Z3856,(R Z7624 u83 83),(R Z348 u67 67)⟩,⟨(R u96 Z1440 96),(R Z5072 u127 127),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u74 Z2171 74),(R Z5686 u127 127),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3028,(R Z6510 u89 89),Z3028,Z3028⟩⟩,⟨⟨Z600,Z4601,(R Z7732 u89 89),Z600⟩,⟨(R Z1624 u127 127),Z5213,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u37 Z2313 37),Z5808,(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3222,(R Z6737 u89 89),Z3222,Z3222⟩⟩,⟨⟨Z767,Z4898,Z767,Z767⟩,⟨Z1839,Z5336,Z1839,Z1839⟩,⟨(R u49 Z2501 49),Z6016,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3443,(R Z6988 u89 89),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3701,(R Z7420 u83 83),(R u65 Z225 65)⟩,⟨(R u96 Z1241 96),Z5004,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2035 48),Z5557,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2856,(R Z6422 u83 83),Z2856,Z2856⟩⟩,⟨⟨Z382,Z3875,(R (R Z7646 u21 21) u85 85),Z382⟩,⟨Z1485,Z5122,Z1485,Z1485⟩,⟨Z2205,(R Z5716 u127 127),Z2205,Z2205⟩,⟨Z3078,Z6568,Z3078,Z3078⟩⟩,⟨⟨(R Z644 u9 9),Z4701,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1648 96),Z5255,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2359 48),Z5845,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z6820 u21 21) u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4916,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1860,(R Z5381 u127 127),Z1860,Z1860⟩,⟨Z2672,Z6062,Z2672,Z2672⟩,⟨Z3500,(R Z7071 u89 89),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z276,Z3764,Z7446,Z276⟩,⟨(R u82 (R u74 Z1347 74) 82),Z5031,(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨(R u112 Z2073 112),(R Z5583 u127 127),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2930 113),(R (R Z6454 u21 21) u85 85),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4056,(R (R Z7670 u21 21) u85 85),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1523 32),Z5154,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2238 u111 111),Z5748,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3121,Z6652,Z3121,Z3121⟩⟩,⟨⟨Z671,Z4748,Z671,Z671⟩,⟨Z1725,Z5272,Z1725,Z1725⟩,⟨(R u48 Z2402 48),(R Z5865 u127 127),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3337,(R (R Z6889 u21 21) u85 85),Z3337,Z3337⟩⟩,⟨⟨Z998,Z4933,Z998,Z998⟩,⟨(R u37 (R Z1893 u33 33) 37),Z5459,(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,⟨(R u113 Z2708 113),(R (R Z6124 u21 21) u85 85),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3553,(R (R Z7116 u21 21) u85 85),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨Z155,Z3633,Z7305,Z155⟩,⟨(R Z1145 u85 85),(R Z4965 u127 127),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1970,(R Z5507 u127 127),Z1970,Z1970⟩,⟨Z2776,Z6268,Z2776,Z2776⟩⟩,⟨⟨(R Z321 u3 3),Z3829,(R Z7595 u83 83),(R Z321 u3 3)⟩,⟨(R Z1411 u83 83),Z5060,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2141,Z5658,Z2141,Z2141⟩,⟨(R Z2994 u114 114),(R (R Z6482 u21 21) u85 85),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z563 u67 67),Z4392,(R Z7695 u89 89),(R Z563 u67 67)⟩,⟨(R u32 Z1577 32),Z5195,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2281 112),(R Z5785 u127 127),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3176,Z6715,Z3176,Z3176⟩⟩,⟨⟨Z739,Z4807,Z739,Z739⟩,⟨(R Z1812 u115 115),Z5307,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2469 48),(R (R Z5981 u21 21) u85 85),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3399,(R Z6970 u83 83),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3663,(R Z7348 u89 89),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1206 32),Z4985,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1997,Z5542,Z1997,Z1997⟩,⟨(R Z2813 u51 51),Z6332,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z353,Z3861,(R Z7630 u83 83),Z353⟩,⟨(R u96 Z1450 96),Z5083,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u74 Z2180 74),(R Z5697 u127 127),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R (R Z3046 u115 115) u127 127),(R Z6526 u89 89),(R (R Z3046 u115 115) u127 127),(R (R Z3046 u115 115) u127 127)⟩⟩,⟨⟨Z621,Z4613,Z7790,Z621⟩,⟨(R u32 Z1632 32),Z5224,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2328,(R Z5813 u127 127),Z2328,Z2328⟩,⟨Z3232,Z6769,Z3232,Z3232⟩⟩,⟨⟨(R Z774 u111 111),(R Z4902 u127 127),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1846,Z5353,Z1846,Z1846⟩,⟨(R u113 Z2518 113),Z6024,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3449,Z6999,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z258,Z3708,(R (R Z7424 u21 21) u85 85),Z258⟩,⟨(R u96 Z1247 96),Z5013,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2044 48),Z5563,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2866,(R Z6432 u83 83),Z2866,Z2866⟩⟩,⟨⟨Z392,Z3879,(R (R Z7650 u21 21) u85 85),Z392⟩,⟨Z1502,Z5133,Z1502,Z1502⟩,⟨Z2214,Z5723,Z2214,Z2214⟩,⟨Z3092,Z6584,Z3092,Z3092⟩⟩,⟨⟨Z652,(R Z4720 u127 127),Z652,Z652⟩,⟨(R u96 Z1652 96),Z5260,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2363 48),(R Z5852 u127 127),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3320,(R (R Z6825 u21 21) u85 85),Z3320,Z3320⟩⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z4921,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨Z1869,Z5410,Z1869,Z1869⟩,⟨(R (R Z2676 u114 114) u115 115),Z6074,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3506,(R Z7102 u83 83),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z283,Z3771,(R (R (R Z7568 u21 21) u83 83) u85 85),Z283⟩,⟨Z1360,(R Z5035 u127 127),Z1360,Z1360⟩,⟨Z2084,Z5588,Z2084,Z2084⟩,⟨Z2946,(R (R Z6458 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨Z518,Z4076,(R (R Z7674 u21 21) u85 85),Z518⟩,⟨(R u32 Z1533 32),Z5161,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2243 48),(R Z5752 u127 127),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3137,Z6666,Z3137,Z3137⟩⟩,⟨⟨(R Z693 u10 10),Z4758,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5277,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2406 48),Z5869,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3352,(R Z6919 u83 83),Z3352,Z3352⟩⟩,⟨⟨(R u82 Z1027 82),Z4937,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1924,Z5470,Z1924,Z1924⟩,⟨Z2734,Z6136,Z2734,Z2734⟩,⟨Z3560,(R Z7121 u89 89),Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3589,(R Z7127 u89 89),(R u1 Z13 1)⟩,⟨Z1035,Z4942,Z1035,Z1035⟩,⟨(R u37 Z1931 37),(R Z5480 u127 127),(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨(R Z2755 u50 50),Z6160,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨(R Z294 u66 66),Z3799,(R (R (R Z7574 u21 21) u83 83) u85 85),(R Z294 u66 66)⟩,⟨Z1376,(R Z5046 u127 127),Z1376,Z1376⟩,⟨Z2110,Z5611,Z2110,Z2110⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z6468 u21 21) u85 85),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4148,(R (R Z7679 u21 21) u85 85),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1548 96),(R Z5177 u127 127),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2254 48),Z5764,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3152 u127 127),Z6684,(R Z3152 u127 127),(R Z3152 u127 127)⟩⟩,⟨⟨(R u74 Z703 74),Z4769,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R (R Z1761 u66 66) u114 114),Z5287,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u48 Z2411 48),Z5895,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3372,(R (R Z6934 u21 21) u85 85),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3642,(R (R (R Z7332 u21 21) u85 85) u89 89),(R Z162 u3 3)⟩,⟨Z1167,Z4970,Z1167,Z1167⟩,⟨(R Z1975 u101 101),Z5524,(R Z1975 u101 101),(R Z1975 u101 101)⟩,⟨(R Z2785 u114 114),Z6288,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z330,Z3847,(R Z7602 u83 83),Z330⟩,⟨(R u32 Z1420 32),Z5065,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2161 u10 10),Z5667,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z3005,(R (R Z6488 u21 21) u85 85),Z3005,Z3005⟩⟩,⟨⟨(R Z588 u10 10),(R Z4512 u127 127),(R Z7721 u89 89),(R Z588 u10 10)⟩,⟨(R u32 Z1582 32),Z5200,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u37 Z2300 37),Z5793,(R u37 Z2300 37),(R u37 Z2300 37)⟩,⟨Z3184,Z6722,Z3184,Z3184⟩⟩,⟨⟨Z746,(R Z4848 u127 127),Z746,Z746⟩,⟨Z1818,(R Z5312 u127 127),Z1818,Z1818⟩,⟨(R u112 Z2480 112),Z5994,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3428,(R (R Z6976 u21 21) u85 85),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3671,Z7397,(R u1 Z195 1)⟩,⟨(R u32 Z1219 32),Z4995,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2022,Z5547,Z2022,Z2022⟩,⟨(R (R Z2835 u115 115) u127 127),(R (R (R Z6401 u21 21) u83 83) u85 85),(R (R Z2835 u115 115) u127 127),(R (R Z2835 u115 115) u127 127)⟩⟩,⟨⟨Z360,Z3868,(R (R (R Z7638 u21 21) u85 85) u89 89),Z360⟩,⟨(R u96 Z1458 96),Z5097,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2191,(R Z5706 u127 127),Z2191,Z2191⟩,⟨Z3052,Z6544,Z3052,Z3052⟩⟩,⟨⟨Z632,(R Z4645 u127 127),Z632,Z632⟩,⟨(R u32 Z1638 32),Z5237,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R Z2344 u111 111),Z5824,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3264,(R (R Z6807 u83 83) u89 89),Z3264,Z3264⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4907,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1852,(R Z5372 u127 127),Z1852,Z1852⟩,⟨Z2647,Z6044,Z2647,Z2647⟩,⟨Z3456,(R Z7057 u89 89),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z265,Z3756,(R (R Z7430 u21 21) u85 85),Z265⟩,⟨(R (R Z1280 u9 9) u57 57),Z5018,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u112 Z2058 112),(R Z5576 u127 127),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2885,(R Z6444 u83 83),Z2885,Z2885⟩⟩,⟨⟨(R u74 Z497 74),Z3884,(R (R Z7656 u21 21) u85 85),(R u74 Z497 74)⟩,⟨(R Z1516 u85 85),Z5141,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2225,Z5738,Z2225,Z2225⟩,⟨Z3104,Z6636,Z3104,Z3104⟩⟩,⟨⟨Z660,Z4733,Z660,Z660⟩,⟨(R u96 Z1657 96),Z5265,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2378 112),Z5858,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3325,(R Z6838 u89 89),Z3325,Z3325⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4926,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u37 Z1880 37),Z5427,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2681,Z6092,Z2681,Z2681⟩,⟨Z3515,(R (R Z7108 u21 21) u85 85),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3615,Z7134,(R u1 Z36 1)⟩,⟨(R Z1119 u21 21),Z4946,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1950,(R Z5498 u127 127),Z1950,Z1950⟩,⟨Z2763,(R Z6244 u83 83),Z2763,Z2763⟩⟩,⟨⟨(R Z299 u66 66),Z3820,(R (R Z7578 u83 83) u89 89),(R Z299 u66 66)⟩,⟨Z1385,(R Z5053 u127 127),Z1385,Z1385⟩,⟨(R Z2131 u73 73),Z5644,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2976,(R (R Z6473 u21 21) u85 85),Z2976,Z2976⟩⟩,⟨⟨Z544,Z4212,(R (R Z7683 u21 21) u85 85),Z544⟩,⟨(R u96 Z1559 96),(R Z5186 u127 127),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2261 48),Z5774,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3156,Z6696,Z3156,Z3156⟩⟩,⟨⟨(R u74 Z715 74),Z4775,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1770,Z5293,Z1770,Z1770⟩,⟨(R u48 Z2461 48),Z5943,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3386,(R (R (R Z6959 u21 21) u83 83) u85 85),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R Z166 u3 3),Z3649,(R (R Z7337 u21 21) u85 85),(R Z166 u3 3)⟩,⟨Z1194,Z4974,Z1194,Z1194⟩,⟨(R u37 Z1988 37),Z5529,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨Z2795,(R (R Z6302 u21 21) u85 85),Z2795,Z2795⟩⟩,⟨⟨Z342,Z3852,(R Z7616 u83 83),Z342⟩,⟨(R u32 Z1430 32),Z5069,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2167,(R Z5679 u127 127),Z2167,Z2167⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6498 u89 89),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z594 74),Z4572,(R Z7728 u89 89),(R u74 Z594 74)⟩,⟨(R u96 Z1603 96),Z5205,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u37 Z2310 37),Z5803,(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨Z3207,Z6732,Z3207,Z3207⟩⟩,⟨⟨Z761,Z4870,Z761,Z761⟩,⟨Z1828,Z5332,Z1828,Z1828⟩,⟨(R u112 Z2484 112),Z6008,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3436,(R (R Z6980 u21 21) u85 85),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3684,(R Z7416 u83 83),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u96 Z1235 96),Z5000,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2028 u111 111),Z5551,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2840,(R (R Z6408 u83 83) u89 89),Z2840,Z2840⟩⟩,⟨⟨Z378,Z3872,(R (R (R Z7642 u21 21) u85 85) u89 89),Z378⟩,⟨Z1476,Z5107,Z1476,Z1476⟩,⟨Z2202,Z5712,Z2202,Z2202⟩,⟨Z3068,Z6560,Z3068,Z3068⟩⟩,⟨⟨(R Z639 u9 9),Z4664,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1645 96),Z5249,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2350 48),Z5833,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6817 u83 83),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4912,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1857,Z5376,Z1857,Z1857⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6054 u21 21) u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3465,Z7064,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z272,Z3761,(R Z7434 u89 89),Z272⟩,⟨(R (R Z1328 u10 10) u18 18),(R Z5028 u127 127),(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,⟨(R u112 Z2067 112),(R Z5580 u127 127),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2921 113),(R (R (R Z6451 u21 21) u85 85) u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4020,(R (R Z7667 u21 21) u85 85),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1520 32),Z5146,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2235,Z5744,Z2235,Z2235⟩,⟨Z3109,Z6646,Z3109,Z3109⟩⟩,⟨⟨(R Z667 u73 73),Z4742,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5269,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2388 112),(R Z5862 u127 127),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3331,Z6855,Z3331,Z3331⟩⟩,⟨⟨Z995,Z4930,Z995,Z995⟩,⟨(R u37 Z1887 37),(R Z5453 u127 127),(R u37 Z1887 37),(R u37 Z1887 37)⟩,⟨(R u49 Z2692 49),(R Z6120 u83 83),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3533,(R (R Z7113 u21 21) u85 85),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z3619,Z7169,Z152⟩,⟨(R u82 Z1138 82),(R Z4951 u127 127),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1967,Z5503,Z1967,Z1967⟩,⟨Z2770,(R Z6250 u89 89),Z2770,Z2770⟩⟩,⟨⟨Z310,Z3826,(R (R Z7586 u83 83) u89 89),Z310⟩,⟨(R (R Z1408 u83 83) u89 89),Z5057,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2136,(R Z5651 u127 127),Z2136,Z2136⟩,⟨Z2988,(R (R Z6478 u21 21) u85 85),Z2988,Z2988⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4236,(R (R Z7687 u21 21) u85 85),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1573 32),(R Z5192 u127 127),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2275 112),Z5780,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3166,Z6710,Z3166,Z3166⟩⟩,⟨⟨Z736,(R Z4783 u127 127),Z736,Z736⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5304,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2466 48),Z5954,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3394,(R Z6965 u83 83),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z187,Z3658,(R (R Z7341 u21 21) u85 85),Z187⟩,⟨(R Z1198 u85 85),Z4979,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1993 37),Z5538,(R u37 Z1993 37),(R u37 Z1993 37)⟩,⟨(R Z2808 u51 51),Z6322,(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨(R Z349 u67 67),Z3857,(R Z7625 u83 83),(R Z349 u67 67)⟩,⟨(R u96 Z1444 96),Z5074,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2172 74),Z5689,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3029,(R Z6512 u89 89),Z3029,Z3029⟩⟩,⟨⟨(R u74 Z606 74),Z4604,Z7737,(R u74 Z606 74)⟩,⟨(R u32 Z1627 32),Z5217,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2314,Z5809,Z2314,Z2314⟩,⟨Z3225,Z6738,Z3225,Z3225⟩⟩,⟨⟨Z771,Z4899,Z771,Z771⟩,⟨Z1843,Z5337,Z1843,Z1843⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z6018,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3445,(R Z6990 u89 89),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3703,(R Z7421 u83 83),(R u65 Z231 65)⟩,⟨(R u96 Z1242 96),Z5006,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2038 48),Z5560,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2862,(R Z6424 u83 83),Z2862,Z2862⟩⟩,⟨⟨Z383,Z3876,(R (R Z7647 u21 21) u85 85),Z383⟩,⟨(R Z1488 u21 21),Z5127,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2208,Z5720,Z2208,Z2208⟩,⟨Z3080,Z6574,Z3080,Z3080⟩⟩,⟨⟨Z646,Z4709,Z646,Z646⟩,⟨(R u96 Z1649 96),(R Z5257 u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2360 48),(R Z5846 u127 127),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3317,(R (R Z6822 u21 21) u85 85),Z3317,Z3317⟩⟩,⟨⟨(R u82 Z920 82),Z4918,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1863,(R Z5389 u127 127),Z1863,Z1863⟩,⟨Z2673,Z6064,Z2673,Z2673⟩,⟨Z3501,(R (R (R Z7095 u21 21) u83 83) u85 85),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z277,Z3765,Z7451,Z277⟩,⟨(R u74 Z1349 74),Z5032,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u112 Z2074 112),Z5584,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2933 113),(R (R Z6455 u21 21) u85 85),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4060,(R (R Z7671 u21 21) u85 85),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1530 32),(R Z5156 u127 127),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2240 u111 111),(R Z5749 u127 127),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3126 u57 57),Z6656,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z679,(R Z4750 u127 127),Z679,Z679⟩,⟨Z1727,Z5274,Z1727,Z1727⟩,⟨(R u48 Z2403 48),Z5866,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3339,(R Z6890 u89 89),Z3339,Z3339⟩⟩,⟨⟨Z999,Z4934,Z999,Z999⟩,⟨(R u37 (R Z1894 u33 33) 37),Z5464,(R u37 (R Z1894 u33 33) 37),(R u37 (R Z1894 u33 33) 37)⟩,⟨(R u113 Z2712 113),Z6130,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3555,(R (R Z7117 u21 21) u85 85),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨Z156,Z3635,(R (R (R Z7320 u21 21) u83 83) u85 85),Z156⟩,⟨Z1148,Z4966,Z1148,Z1148⟩,⟨(R Z1971 u101 101),(R Z5508 u127 127),(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨Z2780,Z6270,Z2780,Z2780⟩⟩,⟨⟨(R Z322 u3 3),Z3830,(R Z7596 u83 83),(R Z322 u3 3)⟩,⟨(R (R Z1412 u83 83) u89 89),Z5061,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2142,Z5661,Z2142,Z2142⟩,⟨(R Z2996 u114 114),(R (R Z6483 u21 21) u85 85),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4400,(R Z7696 u89 89),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1578 32),Z5196,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2285 112),Z5786,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3179,Z6716,Z3179,Z3179⟩⟩,⟨⟨Z740,(R Z4812 u127 127),Z740,Z740⟩,⟨(R Z1813 u67 67),Z5308,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u48 Z2471 48),(R (R Z5982 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3422,(R (R (R Z6971 u21 21) u85 85) u89 89),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3665,(R Z7349 u89 89),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1209 32),Z4991,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2002,Z5543,Z2002,Z2002⟩,⟨Z2817,Z6336,Z2817,Z2817⟩⟩,⟨⟨Z354,Z3862,(R (R (R Z7633 u21 21) u85 85) u89 89),Z354⟩,⟨(R u96 Z1451 96),Z5091,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u74 Z2181 74),Z5699,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R (R Z3047 u115 115) u127 127),(R Z6528 u89 89),(R (R Z3047 u115 115) u127 127),(R (R Z3047 u115 115) u127 127)⟩⟩,⟨⟨Z622,Z4628,Z7795,Z622⟩,⟨(R u32 Z1633 32),Z5225,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2331,Z5814,Z2331,Z2331⟩,⟨Z3233,(R (R Z6781 u21 21) u85 85),Z3233,Z3233⟩⟩,⟨⟨(R Z775 u111 111),(R Z4903 u127 127),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1847,(R Z5362 u127 127),Z1847,Z1847⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z6026,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩,⟨Z3451,Z7000,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z259,Z3710,(R (R Z7425 u21 21) u85 85),Z259⟩,⟨Z1255,Z5014,Z1255,Z1255⟩,⟨(R u48 Z2045 48),Z5564,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2867,(R Z6436 u83 83),Z2867,Z2867⟩⟩,⟨⟨Z401,Z3880,(R (R Z7651 u21 21) u85 85),Z401⟩,⟨Z1508,(R Z5137 u127 127),Z1508,Z1508⟩,⟨Z2217,Z5727,Z2217,Z2217⟩,⟨Z3099,Z6588,Z3099,Z3099⟩⟩,⟨⟨Z653,Z4721,Z653,Z653⟩,⟨(R u96 Z1653 96),Z5261,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2364 48),Z5853,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3321,(R (R Z6826 u21 21) u85 85),Z3321,Z3321⟩⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z4922,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨Z1870,(R Z5411 u127 127),Z1870,Z1870⟩,⟨(R (R Z2677 u114 114) u115 115),Z6076,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3509,(R Z7104 u83 83),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z287,Z3773,(R (R (R Z7569 u21 21) u83 83) u85 85),Z287⟩,⟨Z1363,Z5036,Z1363,Z1363⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z5597 u127 127),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2958,(R (R Z6459 u21 21) u85 85),Z2958,Z2958⟩⟩,⟨⟨Z519,Z4084,(R (R Z7675 u21 21) u85 85),Z519⟩,⟨(R u32 Z1534 32),Z5163,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2247 48),Z5757,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3139,Z6668,Z3139,Z3139⟩⟩,⟨⟨(R Z694 u10 10),Z4760,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5280,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2407 48),(R Z5870 u127 127),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3353,(R (R Z6920 u21 21) u85 85),Z3353,Z3353⟩⟩,⟨⟨(R u82 Z1028 82),Z4938,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u37 Z1925 37),(R Z5472 u127 127),(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨Z2748,Z6144,Z2748,Z2748⟩,⟨Z3561,(R Z7122 u89 89),Z3561,Z3561⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),Z3596,Z7131,(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33)⟩,⟨(R Z1040 u83 83),Z4943,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨(R u37 Z1932 37),Z5484,(R u37 Z1932 37),(R u37 Z1932 37)⟩,⟨(R Z2756 u50 50),Z6164,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨(R Z295 u66 66),Z3800,(R (R (R Z7575 u21 21) u83 83) u85 85),(R Z295 u66 66)⟩,⟨Z1377,Z5048,Z1377,Z1377⟩,⟨Z2112,Z5612,Z2112,Z2112⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z6469 u21 21) u85 85),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4172,(R (R Z7680 u21 21) u85 85),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1556 96),Z5183,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2255 48),Z5765,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3153 u127 127),Z6686,(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R u74 Z704 74),Z4772,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R (R Z1762 u66 66) u114 114),Z5288,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u48 Z2456 48),(R (R Z5906 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3375,(R Z6935 u89 89),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3644,(R (R Z7333 u21 21) u85 85),(R Z163 u3 3)⟩,⟨(R Z1172 u21 21),Z4971,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1976,Z5525,Z1976,Z1976⟩,⟨(R Z2786 u114 114),Z6290,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z335,Z3848,(R Z7603 u83 83),Z335⟩,⟨(R u32 Z1424 32),Z5066,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2162 u10 10),Z5669,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3006,(R (R Z6489 u21 21) u85 85),Z3006,Z3006⟩⟩,⟨⟨Z590,Z4513,(R Z7722 u89 89),Z590⟩,⟨(R u96 Z1599 96),Z5201,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2302,Z5794,Z2302,Z2302⟩,⟨Z3189,Z6724,Z3189,Z3189⟩⟩,⟨⟨Z747,Z4854,Z747,Z747⟩,⟨Z1820,Z5327,Z1820,Z1820⟩,⟨(R u112 Z2481 112),Z6002,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3432,(R (R Z6977 u21 21) u85 85),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3672,(R (R (R Z7411 u21 21) u83 83) u85 85),(R u1 Z199 1)⟩,⟨(R u32 Z1221 32),Z4996,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2024 u101 101) u111 111),Z5548,(R (R Z2024 u101 101) u111 111),(R (R Z2024 u101 101) u111 111)⟩,⟨(R Z2836 u115 115),(R (R (R Z6402 u21 21) u83 83) u85 85),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z366,Z3869,(R (R (R Z7639 u21 21) u85 85) u89 89),Z366⟩,⟨Z1466,Z5100,Z1466,Z1466⟩,⟨Z2193,(R Z5707 u127 127),Z2193,Z2193⟩,⟨Z3054,Z6548,Z3054,Z3054⟩⟩,⟨⟨Z633,(R Z4648 u127 127),Z633,Z633⟩,⟨(R u32 Z1642 32),Z5242,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R Z2345 u101 101) u111 111),(R Z5827 u127 127),(R (R Z2345 u101 101) u111 111),(R (R Z2345 u101 101) u111 111)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6808 u83 83),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4909,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1853,Z5373,Z1853,Z1853⟩,⟨Z2648,(R Z6050 u83 83),Z2648,Z2648⟩,⟨Z3458,Z7058,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z267,Z3758,(R (R Z7431 u21 21) u85 85),Z267⟩,⟨Z1307,Z5019,Z1307,Z1307⟩,⟨(R u112 Z2061 112),Z5577,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2890,(R Z6448 u83 83),Z2890,Z2890⟩⟩,⟨⟨(R u74 Z498 74),Z3885,(R (R Z7657 u21 21) u85 85),(R u74 Z498 74)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5143,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2229,Z5741,Z2229,Z2229⟩,⟨Z3105,Z6640,Z3105,Z3105⟩⟩,⟨⟨Z664,Z4734,Z664,Z664⟩,⟨(R u96 Z1658 96),Z5266,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2385 112),(R Z5859 u127 127),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3326,Z6846,Z3326,Z3326⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4927,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u37 Z1881 37),Z5429,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u49 Z2682 49),Z6096,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3528,(R (R Z7109 u21 21) u85 85),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3616,Z7135,(R u1 Z39 1)⟩,⟨(R Z1121 u18 18),Z4947,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z1962,Z5499,Z1962,Z1962⟩,⟨Z2764,(R (R Z6245 u21 21) u85 85),Z2764,Z2764⟩⟩,⟨⟨Z300,Z3821,(R (R Z7582 u83 83) u89 89),Z300⟩,⟨Z1396,Z5054,Z1396,Z1396⟩,⟨(R Z2133 u73 73),Z5645,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2982,(R (R Z6474 u21 21) u85 85),Z2982,Z2982⟩⟩,⟨⟨Z545,Z4216,(R (R Z7684 u21 21) u85 85),Z545⟩,⟨(R u96 Z1560 96),Z5187,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2269 112),Z5776,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3157 u127 127),Z6698,(R Z3157 u127 127),(R Z3157 u127 127)⟩⟩,⟨⟨Z721,Z4776,Z721,Z721⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z5297 u127 127),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2462 48),Z5946,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3388,(R (R Z6960 u83 83) u89 89),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z184,Z3651,(R (R Z7338 u21 21) u85 85),Z184⟩,⟨(R (R Z1195 u83 83) u85 85),Z4976,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u37 Z1989 37),Z5530,(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨Z2796,(R (R Z6304 u21 21) u85 85),Z2796,Z2796⟩⟩,⟨⟨Z346,Z3854,(R Z7617 u83 83),Z346⟩,⟨(R u32 Z1431 32),Z5070,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2169 74),Z5681,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6506 u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z595 74),Z4577,(R Z7729 u89 89),(R u74 Z595 74)⟩,⟨(R u96 Z1604 96),Z5211,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2311,Z5805,Z2311,Z2311⟩,⟨Z3208,(R Z6735 u83 83),Z3208,Z3208⟩⟩,⟨⟨Z762,(R Z4875 u127 127),Z762,Z762⟩,⟨Z1830,Z5334,Z1830,Z1830⟩,⟨(R u112 Z2485 112),Z6012,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3437,(R (R Z6981 u21 21) u85 85),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3697,(R Z7417 u83 83),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u96 Z1236 96),(R Z5001 u127 127),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2029 u101 101) u111 111),Z5554,(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,⟨Z2841,(R Z6412 u83 83),Z2841,Z2841⟩⟩,⟨⟨Z379,Z3873,(R (R Z7643 u21 21) u85 85),Z379⟩,⟨Z1478,Z5110,Z1478,Z1478⟩,⟨Z2203,Z5714,Z2203,Z2203⟩,⟨Z3075,Z6564,Z3075,Z3075⟩⟩,⟨⟨(R Z640 u9 9),Z4676,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1646 96),Z5252,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2351 48),(R Z5836 u127 127),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z6818 u21 21) u85 85) u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4913,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1858,Z5379,Z1858,Z1858⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6056 u21 21) u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3467,Z7066,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z273,Z3762,(R Z7442 u89 89),Z273⟩,⟨(R Z1330 u10 10),Z5029,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2070 112),Z5581,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2924 113),(R (R (R Z6452 u21 21) u85 85) u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4028,(R (R Z7668 u21 21) u85 85),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1521 32),(R Z5147 u127 127),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2236 u111 111),Z5745,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3115,Z6648,Z3115,Z3115⟩⟩,⟨⟨(R Z669 u73 73),Z4743,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1712,Z5270,Z1712,Z1712⟩,⟨(R u112 Z2389 112),Z5863,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3333,Z6885,Z3333,Z3333⟩⟩,⟨⟨Z996,Z4931,Z996,Z996⟩,⟨(R u37 Z1891 37),Z5454,(R u37 Z1891 37),(R u37 Z1891 37)⟩,⟨(R u49 (R u37 Z2693 37) 49),(R (R Z6121 u21 21) u85 85),(R u49 (R u37 Z2693 37) 49),(R u49 (R u37 Z2693 37) 49)⟩,⟨Z3536,(R (R Z7114 u21 21) u85 85),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨Z153,Z3620,(R Z7294 u83 83),Z153⟩,⟨(R u82 Z1139 82),Z4956,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1968,(R Z5505 u127 127),Z1968,Z1968⟩,⟨Z2774,(R Z6252 u89 89),Z2774,Z2774⟩⟩,⟨⟨Z316,Z3827,(R (R Z7587 u83 83) u89 89),Z316⟩,⟨(R Z1409 u89 89),Z5058,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2138,(R Z5652 u127 127),Z2138,Z2138⟩,⟨Z2991,(R (R Z6480 u21 21) u85 85),Z2991,Z2991⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4260,(R Z7688 u89 89),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1575 32),Z5193,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2279 112),Z5781,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3167,Z6712,Z3167,Z3167⟩⟩,⟨⟨Z737,Z4787,Z737,Z737⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5305,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2467 48),Z5956,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3395,(R Z6966 u83 83),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3660,(R (R Z7342 u21 21) u85 85),(R (R Z188 u66 66) u67 67)⟩,⟨(R Z1199 u83 83),Z4981,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z1995,Z5540,Z1995,Z1995⟩,⟨(R Z2809 u51 51),Z6324,(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨(R Z351 u67 67),Z3859,(R Z7626 u83 83),(R Z351 u67 67)⟩,⟨(R u96 Z1445 96),Z5077,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u74 Z2177 74),(R Z5692 u127 127),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3035,(R Z6516 u89 89),Z3035,Z3035⟩⟩,⟨⟨Z616,Z4605,Z7762,Z616⟩,⟨(R u32 Z1628 32),(R Z5221 u127 127),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u37 Z2315 37),Z5811,(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3226,(R Z6766 u83 83),Z3226,Z3226⟩⟩,⟨⟨(R Z772 u111 111),(R Z4900 u127 127),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1844,Z5338,Z1844,Z1844⟩,⟨(R u113 Z2515 113),Z6020,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3446,(R Z6991 u89 89),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z3704,(R Z7422 u83 83),(R (R Z244 u85 85) u101 101)⟩,⟨(R u96 Z1244 96),Z5007,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2039 48),Z5561,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2864,(R Z6426 u83 83),Z2864,Z2864⟩⟩,⟨⟨Z385,Z3877,(R (R Z7648 u21 21) u85 85),Z385⟩,⟨Z1489,Z5128,Z1489,Z1489⟩,⟨Z2209,Z5721,Z2209,Z2209⟩,⟨Z3081,Z6580,Z3081,Z3081⟩⟩,⟨⟨Z647,Z4713,Z647,Z647⟩,⟨(R u96 Z1650 96),Z5258,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2361 48),Z5848,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3318,(R (R Z6823 u21 21) u85 85),Z3318,Z3318⟩⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z4919,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨Z1865,Z5393,Z1865,Z1865⟩,⟨Z2674,Z6066,Z2674,Z2674⟩,⟨Z3503,(R (R Z7096 u83 83) u89 89),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z281,Z3767,Z7485,Z281⟩,⟨(R u82 (R u74 Z1350 74) 82),Z5033,(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨(R u112 Z2076 112),(R Z5585 u127 127),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2936 113),(R (R Z6456 u21 21) u85 85),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4068,(R (R Z7672 u21 21) u85 85),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1531 32),Z5157,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2241 u111 111),Z5750,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3130 u57 57),Z6660,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z680,Z4751,Z680,Z680⟩,⟨Z1730,Z5275,Z1730,Z1730⟩,⟨(R u48 Z2404 48),(R Z5867 u127 127),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3341,Z6891,Z3341,Z3341⟩⟩,⟨⟨Z1014,Z4935,Z1014,Z1014⟩,⟨(R u37 (R Z1896 u33 33) 37),Z5466,(R u37 (R Z1896 u33 33) 37),(R u37 (R Z1896 u33 33) 37)⟩,⟨(R u113 Z2718 113),Z6132,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3557,(R Z7118 u89 89),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3637,(R Z7323 u83 83),Z158⟩,⟨Z1154,Z4967,Z1154,Z1154⟩,⟨(R Z1972 u101 101),Z5511,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R Z2781 u114 114),Z6272,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R Z323 u3 3),Z3831,(R Z7598 u83 83),(R Z323 u3 3)⟩,⟨Z1413,Z5062,Z1413,Z1413⟩,⟨Z2144,(R Z5662 u127 127),Z2144,Z2144⟩,⟨(R Z2997 u114 114),(R (R Z6484 u21 21) u85 85),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z565,Z4484,(R Z7700 u89 89),Z565⟩,⟨(R u32 Z1579 32),Z5197,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2286 112),(R Z5787 u127 127),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3180,(R Z6718 u83 83),Z3180,Z3180⟩⟩,⟨⟨Z741,Z4817,Z741,Z741⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z5309 u127 127),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2477 112),(R (R Z5984 u21 21) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3424,(R (R Z6972 u21 21) u85 85),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3666,Z7360,(R Z192 u67 67)⟩,⟨(R u32 Z1215 32),Z4992,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2009,Z5544,Z2009,Z2009⟩,⟨Z2823,Z6340,Z2823,Z2823⟩⟩,⟨⟨Z356,Z3863,(R (R (R Z7634 u21 21) u85 85) u89 89),Z356⟩,⟨(R u96 Z1452 96),Z5092,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u74 Z2182 74),Z5700,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R Z3049 u115 115),(R Z6532 u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z626,Z4633,Z7823,Z626⟩,⟨(R u32 Z1634 32),Z5227,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2340,(R Z5815 u127 127),Z2340,Z2340⟩,⟨Z3234,Z6783,Z3234,Z3234⟩⟩,⟨⟨Z777,Z4904,Z777,Z777⟩,⟨Z1848,Z5363,Z1848,Z1848⟩,⟨Z2628,Z6028,Z2628,Z2628⟩,⟨Z3452,Z7008,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z261,Z3715,(R (R Z7427 u21 21) u85 85),Z261⟩,⟨(R Z1275 u9 9),Z5015,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u48 Z2047 48),(R Z5565 u127 127),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2870,(R Z6438 u83 83),Z2870,Z2870⟩⟩,⟨⟨Z403,Z3881,(R (R Z7653 u21 21) u85 85),Z403⟩,⟨(R (R Z1513 u85 85) u89 89),Z5138,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2219,Z5728,Z2219,Z2219⟩,⟨Z3100,Z6592,Z3100,Z3100⟩⟩,⟨⟨Z654,(R Z4725 u127 127),Z654,Z654⟩,⟨(R u96 Z1654 96),Z5262,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2375 112),Z5855,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3322,(R (R Z6827 u21 21) u85 85),Z3322,Z3322⟩⟩,⟨⟨Z941,Z4923,Z941,Z941⟩,⟨(R u37 Z1873 37),(R Z5414 u127 127),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R (R Z2678 u114 114) u115 115),Z6080,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3510,(R Z7105 u83 83),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z288,Z3774,(R (R (R Z7571 u21 21) u83 83) u85 85),Z288⟩,⟨Z1368,Z5039,Z1368,Z1368⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5603,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2959,(R (R Z6460 u21 21) u85 85),Z2959,Z2959⟩⟩,⟨⟨Z522,Z4092,(R (R Z7676 u21 21) u85 85),Z522⟩,⟨(R u32 Z1535 32),(R Z5164 u127 127),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2248 48),Z5758,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3141,Z6670,Z3141,Z3141⟩⟩,⟨⟨Z695,Z4762,Z695,Z695⟩,⟨(R (R Z1737 u33 33) u50 50),Z5281,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2408 48),(R Z5871 u127 127),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3355,(R Z6921 u89 89),Z3355,Z3355⟩⟩,⟨⟨(R u82 Z1029 82),Z4939,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u37 Z1927 37),Z5473,(R u37 Z1927 37),(R u37 Z1927 37)⟩,⟨Z2749,Z6148,Z2749,Z2749⟩,⟨Z3564,(R Z7123 u89 89),Z3564,Z3564⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39636 ok39636)
