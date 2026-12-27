import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s37297 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 878297594512916496) (lf 137455463252086) (lf 286731)) (node (lf 7583703087) (lf 6641539521041959993372) (lf 7583703087) (lf 7583703087)) (node (lf 185823505571906) (lf 141303753916484) (lf 185823505571906) (lf 185823505571906)) (node (lf 13946306041455445885018) (lf 135247849472020) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 25840603750411) (lf 837759151492251678) (lf 25840603750411) (lf 25840603750411)) (node (lf 12416639157) (lf 7527109338470707314718) (lf 12416639157) (lf 12416639157)) (node (lf 138003676356763) (lf 108860778528776) (lf 138003676356763) (lf 138003676356763)) (node (lf 3219847) (lf 1125982378402398230) (lf 3219847) (lf 3219847))) (node (node (lf 972865490711134344) (lf 900818892459933748) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 17114325175) (lf 9298140900131284402234) (lf 17114325175) (lf 17114325175)) (node (lf 16711753897) (lf 1107962482066489356) (lf 16711753897) (lf 16711753897)) (node (lf 3424553) (lf 9076689881661633511450) (lf 3424553) (lf 3424553))) (node (node (lf 8191210140627843104918) (lf 139652205404286) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12175256454401242972170) (lf 10805755926) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 68727597867061) (lf 1107963581578117134) (lf 68727597867061) (lf 68727597867061)) (node (lf 3440993) (lf 108856349179942) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1188989886728896521) (lf 734172511369134104) (lf 134148203888690) (lf 1188989886728896521)) (node (lf 8855234388183685070992) (lf 6862963500321660567580) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 65426781003799) (lf 1157560360539963508) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727732084845) (lf 135247849734164) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 114908697059465) (lf 783718705078321192) (lf 114908697059465) (lf 114908697059465)) (node (lf 94905178124558541550665754) (lf 9371927861033094037534) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6376087583) (lf 639588115316588556) (lf 6376087583) (lf 6376087583)) (node (lf 3457291) (lf 1098960780235784214) (lf 3457291) (lf 3457291))) (node (node (lf 87421711769747) (lf 918834390481076278) (lf 87421711769747) (lf 87421711769747)) (node (lf 1548473) (lf 1144052858045317244) (lf 1548473) (lf 1548473)) (node (lf 68727060930637) (lf 1125977980355641358) (lf 68727060930637) (lf 68727060930637)) (node (lf 3359035) (lf 15838576676) (lf 3359035) (lf 3359035))) (node (node (lf 29140078370853) (lf 1144046257687216240) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912724082829) (lf 134151224066084) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150688575524852891828) (lf 82466727706644) (lf 9150688575524852891828) (lf 9150688575524852891828)) (node (lf 3375473) (lf 137447141425190) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1812062219) (lf 1080953530968047640) (lf 909835981883523142) (lf 1812062219)) (node (lf 134153036562613) (lf 8855274910680699322396) (lf 134153036562613) (lf 134153036562613)) (node (lf 1777753) (lf 9126969352) (lf 1777753) (lf 1777753)) (node (lf 1153060609606910140) (lf 1062931982679572502) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1237015) (lf 837764099630121004) (lf 1237015) (lf 1237015)) (node (lf 8389107765) (lf 9371864818334892130348) (lf 8389107765) (lf 8389107765)) (node (lf 778321) (lf 9076473701182937939980) (lf 778321) (lf 778321)) (node (lf 3211543) (lf 84665751093274) (lf 3211543) (lf 3211543))) (node (node (lf 51129237069837) (lf 981886979388497978) (lf 51129237069837) (lf 51129237069837)) (node (lf 1663171) (lf 1071945231127920648) (lf 1663171) (lf 1663171)) (node (lf 1957999) (lf 78070828793870) (lf 1957999) (lf 1957999)) (node (lf 3227973) (lf 134148203773988) (lf 3227973) (lf 3227973))) (node (node (lf 11879653513) (lf 954858788178214928) (lf 11879653513) (lf 11879653513)) (node (lf 16040845515) (lf 1056836) (lf 16040845515) (lf 16040845515)) (node (lf 140204444672183) (lf 294932) (lf 140204444672183) (lf 140204444672183)) (node (lf 3424633) (lf 15838576708) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9887797121271134789642) (lf 900809546141335580) (lf 1108019656671526994) (lf 9887797121271134789642)) (node (lf 104465954168982) (lf 954855490582806558) (lf 104465954168982) (lf 104465954168982)) (node (lf 16711884953) (lf 9224065665972369047560) (lf 16711884953) (lf 16711884953)) (node (lf 9445881521099734106334) (lf 10066886678) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 819742003801809042) (lf 918829992434565166) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4228341815) (lf 8855355988668131672116) (lf 4228341815) (lf 4228341815)) (node (lf 194620672196642) (lf 9395798028) (lf 194620672196642) (lf 194620672196642)) (node (lf 3408159) (lf 137449289236506) (lf 3408159) (lf 3408159))) (node (node (lf 52228882915343) (lf 1117004868713644108) (lf 52228882915343) (lf 52228882915343)) (node (lf 44535120437257) (lf 88520216051726) (lf 44535120437257) (lf 44535120437257)) (node (lf 13577380161132323012656) (lf 130851414065166) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3391821) (lf 135247849734180) (lf 3391821) (lf 3391821))) (node (node (lf 26941189316623) (lf 954849992621932568) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436448785) (lf 16510099574) (lf 5436448785) (lf 5436448785)) (node (lf 16712130745) (lf 409620) (lf 16712130745) (lf 16712130745)) (node (lf 3539325) (lf 135253487173706) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1597573) (lf 900809545336029200) (lf 130849266237490) (lf 1597573)) (node (lf 7583703081) (lf 7526983236581629083676) (lf 7583703081) (lf 7583703081)) (node (lf 16376332501) (lf 1062958374515998790) (lf 16376332501) (lf 16376332501)) (node (lf 140204713140443) (lf 130849266237460) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 10671497359) (lf 116559172583454) (lf 10671497359) (lf 10671497359)) (node (lf 12416622761) (lf 8855274911780210950174) (lf 12416622761) (lf 12416622761)) (node (lf 137453853434010) (lf 130851011411976) (lf 137453853434010) (lf 137453853434010)) (node (lf 3285391) (lf 1062931982679834646) (lf 3285391) (lf 3285391))) (node (node (lf 1269787) (lf 963869287243235380) (lf 1269787) (lf 1269787)) (node (lf 9371806279240076607646) (lf 9298077857433082495048) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 136354744303784) (lf 1098955282677645324) (lf 136354744303784) (lf 136354744303784)) (node (lf 3391789) (lf 4563714084) (lf 3391789) (lf 3391789))) (node (node (lf 270367) (lf 1117010366271782998) (lf 270367) (lf 270367)) (node (lf 14698520779) (lf 1125988427595989014) (lf 14698520779) (lf 14698520779)) (node (lf 139104664576213) (lf 8707773007988211138574) (lf 139104664576213) (lf 139104664576213)) (node (lf 3539297) (lf 5503483942) (lf 3539297) (lf 3539297)))) (node (node (node (lf 92919001391241) (lf 783715955561054232) (lf 1099009158747635762) (lf 92919001391241)) (node (lf 1378133375436873762) (lf 6862972507520915324956) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 103367511432038939215151126) (lf 630578717038575624) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 114852675792889672658419804) (lf 1126034055449444372) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 114910844559497) (lf 900812295390167080) (lf 114910844559497) (lf 114910844559497)) (node (lf 104466222637210) (lf 954873083440201768) (lf 104466222637210) (lf 104466222637210)) (node (lf 14967070935) (lf 8781289767206029213708) (lf 14967070935) (lf 14967070935)) (node (lf 3211535) (lf 9224480004834669281302) (lf 3211535) (lf 3211535))) (node (node (lf 120409073885339) (lf 963877534855512118) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515697) (lf 9372081028500401651824) (lf 1515697) (lf 1515697)) (node (lf 13429788191944845393964) (lf 7305586271203111387150) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3506491) (lf 16778215460) (lf 3506491) (lf 3506491))) (node (node (lf 1315079681447600162) (lf 7526956208386795044880) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 114362968260748) (lf 141304022384676) (lf 114362968260748) (lf 114362968260748)) (node (lf 69827109511255) (lf 1062931982679457812) (lf 69827109511255) (lf 69827109511255)) (node (lf 3506545) (lf 557106) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1155085) (lf 734173611149213724) (lf 1098987168514850886) (lf 1155085)) (node (lf 1499191) (lf 7527172387765978988572) (lf 1499191) (lf 1499191)) (node (lf 8120901705) (lf 675614713312362504) (lf 8120901705) (lf 8120901705)) (node (lf 69826975227999) (lf 1125982378402283542) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 47832447049751) (lf 116561320181804) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107381) (lf 8043618181331607306286) (lf 12685107381) (lf 12685107381)) (node (lf 729121) (lf 76969169682444) (lf 729121) (lf 729121)) (node (lf 3375385) (lf 1071941381091803162) (lf 3375385) (lf 3375385))) (node (node (lf 85837127663781805736280076) (lf 1135009371618508858) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 178125984538690) (lf 76974471151628) (lf 178125984538690) (lf 178125984538690)) (node (lf 69826438324271) (lf 78069889286158) (lf 69826438324271) (lf 69826438324271)) (node (lf 3162439) (lf 1062958370958917668) (lf 3162439) (lf 3162439))) (node (node (lf 59926672416805) (lf 954873081829589008) (lf 59926672416805) (lf 59926672416805)) (node (lf 14966907023) (lf 13556596769) (lf 14966907023) (lf 14966907023)) (node (lf 1144050661371822294) (lf 111055640756244) (lf 1144050661371822294) (lf 1144050661371822294)) (node (lf 3539321) (lf 16778215492) (lf 3539321) (lf 3539321)))) (node (node (node (lf 112710479093893) (lf 981874339434151964) (lf 112710479093893) (lf 112710479093893)) (node (lf 135252682399894) (lf 8043555122140730982430) (lf 135252682399894) (lf 135252682399894)) (node (lf 51133398212635) (lf 74771354386440) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105473) (lf 129752439291926) (lf 2105473) (lf 2105473))) (node (node (lf 963870386419851410) (lf 963877534318641198) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4228309039) (lf 1135023666410520628) (lf 4228309039) (lf 4228309039)) (node (lf 1990851) (lf 129751768203276) (lf 1990851) (lf 1990851)) (node (lf 3522847) (lf 1098962979258777626) (lf 3522847) (lf 3522847))) (node (node (lf 86441664369572614550798358) (lf 1144026466477916236) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 14564270279) (lf 1062927586042937358) (lf 14564270279) (lf 14564270279)) (node (lf 132507192107185) (lf 78069889384462) (lf 132507192107185) (lf 132507192107185)) (node (lf 3195219) (lf 1126034055449444388) (lf 3195219) (lf 3195219))) (node (node (lf 91277957943850287122137102) (lf 7527046284777389129752) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1712333) (lf 10805084210) (lf 1712333) (lf 1712333)) (node (lf 16711884985) (lf 671764) (lf 16711884985) (lf 16711884985)) (node (lf 3441023) (lf 16375513170) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 9463472261) (lf 963859940119330832) (lf 108857154650162) (lf 9463472261)) (node (lf 11879702673) (lf 8855148809891132719132) (lf 11879702673) (lf 11879702673)) (node (lf 1761367) (lf 1157560357721391178) (lf 1761367) (lf 1761367)) (node (lf 140204578660539) (lf 108857154650132) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 9346855575561) (lf 981874339568369694) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622825) (lf 8043681222930297585694) (lf 16711622825) (lf 16711622825)) (node (lf 8389369947) (lf 891787497708077064) (lf 8389369947) (lf 8389369947)) (node (lf 3350935) (lf 7453376400973216923670) (lf 3350935) (lf 3350935))) (node (node (lf 32437539397643) (lf 1080962877555081268) (lf 32437539397643) (lf 32437539397643)) (node (lf 499761) (lf 9298122895628379537484) (lf 499761) (lf 499761)) (node (lf 7315742795) (lf 9529622542) (lf 7315742795) (lf 7315742795)) (node (lf 3457327) (lf 130849265991716) (lf 3457327) (lf 3457327))) (node (node (lf 1319071) (lf 1080983770423492698) (lf 1319071) (lf 1319071)) (node (lf 42336231399437) (lf 1318948) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104933028021) (lf 1071934784022396942) (lf 139104933028021) (lf 139104933028021)) (node (lf 3260771) (lf 1062958370958917670) (lf 3260771) (lf 3260771)))) (node (node (node (lf 756688309946753156) (lf 837759151089598488) (lf 108857154650180) (lf 756688309946753156)) (node (lf 33538661834773) (lf 8043591149838238384156) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804653068487) (lf 9076428662987640897544) (lf 135804653068487) (lf 135804653068487)) (node (lf 114852675792886373586534460) (lf 9076491721079005593622) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 7674638256168252833928) (lf 963862690173468712) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 137451705688218) (lf 9297942734051098345516) (lf 137451705688218) (lf 137451705688218)) (node (lf 1827031) (lf 76969169551372) (lf 1827031) (lf 1827031)) (node (lf 3440913) (lf 909811792090529818) (lf 3440913) (lf 3440913))) (node (node (lf 981886983952629915) (lf 1116992774085738550) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2105521) (lf 137449759055994) (lf 2105521) (lf 2105521)) (node (lf 139104127590605) (lf 693632410490978318) (lf 139104127590605) (lf 139104127590605)) (node (lf 3408193) (lf 5503336484) (lf 3408193) (lf 3408193))) (node (node (lf 1324087979945549858) (lf 954848892573417488) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 16040730827) (lf 2105382) (lf 16040730827) (lf 16040730827)) (node (lf 1684415537923154006) (lf 84664811470868) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 3309941) (lf 15838576690) (lf 3309941) (lf 3309941)))) (node (node (node (lf 24740957888523) (lf 774708756574732316) (lf 9224480031222948347974) (lf 24740957888523)) (node (lf 34638307680279) (lf 981901277469032476) (lf 34638307680279) (lf 34638307680279)) (node (lf 14564384969) (lf 7305586267904576503816) (lf 14564384969) (lf 14564384969)) (node (lf 115457138711701987074490430) (lf 891795194289373206) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 87421443301523) (lf 1116987276527599660) (lf 87421443301523) (lf 87421443301523)) (node (lf 12685058221) (lf 9298239972726016966702) (lf 12685058221) (lf 12685058221)) (node (lf 2105567) (lf 9395552268) (lf 2105567) (lf 2105567)) (node (lf 3490073) (lf 10335322138) (lf 3490073) (lf 3490073))) (node (node (lf 103364831715482) (lf 981894680869027912) (lf 103364831715482) (lf 103364831715482)) (node (lf 1468220762355195970) (lf 141296639967244) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 17114734831) (lf 1098956382188912654) (lf 17114734831) (lf 17114734831)) (node (lf 3457353) (lf 111056177938468) (lf 3457353) (lf 3457353))) (node (node (lf 130304007577741) (lf 5829873772398985314328) (lf 130304007577741) (lf 130304007577741)) (node (lf 999913480043151502) (lf 671777) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1144050111280234678) (lf 3355754516) (lf 1144050111280234678) (lf 1144050111280234678)) (node (lf 3309947) (lf 130855172161606) (lf 3309947) (lf 3309947)))) (node (node (node (lf 918820095555379332) (lf 1134996726765027356) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3825655833) (lf 8043564129339985739806) (lf 3825655833) (lf 3825655833)) (node (lf 67626341195803) (lf 1107960283042971656) (lf 67626341195803) (lf 67626341195803)) (node (lf 1056881) (lf 137449020801046) (lf 1056881) (lf 1056881))) (node (node (lf 84628054252200188107210772) (lf 1080971124630487086) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8523341871) (lf 963886880704348214) (lf 8523341871) (lf 8523341871)) (node (lf 1941733) (lf 137448349712396) (lf 1941733) (lf 1941733)) (node (lf 3309861) (lf 84667898822682) (lf 3309861) (lf 3309861))) (node (node (lf 105014032031895) (lf 119860996104282) (lf 105014032031895) (lf 105014032031895)) (node (lf 14564270217) (lf 1056788) (lf 14564270217) (lf 14564270217)) (node (lf 16175177905) (lf 1098956382189010958) (lf 16175177905) (lf 16175177905)) (node (lf 3342675) (lf 13288128550) (lf 3342675) (lf 3342675))) (node (node (lf 130854635831471) (lf 7896026202248525037592) (lf 130854635831471) (lf 130854635831471)) (node (lf 14027432137) (lf 141303619682354) (lf 14027432137) (lf 14027432137)) (node (lf 69827377979483) (lf 16509747220) (lf 69827377979483) (lf 69827377979483)) (node (lf 95668450910254) (lf 134156257230956) (lf 95668450910254) (lf 95668450910254))))) (node (node (node (node (lf 40133852274697) (lf 1080953530431176720) (lf 111056177938482) (lf 40133852274697)) (node (lf 16174686381) (lf 6862945485923151052828) (lf 16174686381) (lf 16174686381)) (node (lf 52232641470535) (lf 1157555961956515948) (lf 52232641470535) (lf 52232641470535)) (node (lf 1144052860663316666) (lf 1107996566926999572) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 82209907429036952849072136) (lf 1116982328389730334) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 67624059232307) (lf 8043744273325080887326) (lf 67624059232307) (lf 67624059232307)) (node (lf 8389369885) (lf 1107960283043086344) (lf 8389369885) (lf 8389369885)) (node (lf 3547567) (lf 9224263832052555104278) (lf 3547567) (lf 3547567))) (node (node (lf 50029859659787) (lf 1144013272338382900) (lf 50029859659787) (lf 50029859659787)) (node (lf 1564857) (lf 9372026965513663807564) (lf 1564857) (lf 1564857)) (node (lf 1941613) (lf 78070828662798) (lf 1941613) (lf 1941613)) (node (lf 3277107) (lf 557092) (lf 3277107) (lf 3277107))) (node (node (lf 1335331) (lf 1144034165206794330) (lf 1335331) (lf 1335331)) (node (lf 51132458639373) (lf 141300800765988) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104664330421) (lf 9076861011850404134926) (lf 139104664330421) (lf 139104664330421)) (node (lf 3211631) (lf 1071967769371164710) (lf 3211631) (lf 3211631)))) (node (node (node (lf 900812294652559497) (lf 116559172534296) (lf 1126010965704917060) (lf 900812294652559497)) (node (lf 64324987412501) (lf 7527109337371195686940) (lf 64324987412501) (lf 64324987412501)) (node (lf 999917878962077846) (lf 8707502788712033533960) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 139104664527037) (lf 82467935780886) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1243022086335823893) (lf 1144006675268616232) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 4094124061) (lf 8043618180232095678508) (lf 4094124061) (lf 4094124061)) (node (lf 1826975) (lf 82472767504396) (lf 1826975) (lf 1826975)) (node (lf 3178773) (lf 1098962979258662938) (lf 3178773) (lf 3178773))) (node (node (lf 15944730714125) (lf 918836589504331834) (lf 15944730714125) (lf 15944730714125)) (node (lf 581699) (lf 88519813136392) (lf 581699) (lf 581699)) (node (lf 1135039063399366860) (lf 9529753614) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3522881) (lf 111055641018404) (lf 3522881) (lf 3522881))) (node (node (lf 31338833174565) (lf 7526983229984559317008) (lf 31338833174565) (lf 31338833174565)) (node (lf 16040730767) (lf 1318962) (lf 16040730767) (lf 16040730767)) (node (lf 140204444672243) (lf 1062934181702746132) (lf 140204444672243) (lf 140204444672243)) (node (lf 3277175) (lf 16778215474) (lf 3277175) (lf 3277175)))) (node (node (node (lf 42333143965709) (lf 819744752848519196) (lf 1126010965704982602) (lf 42333143965709)) (node (lf 65424633159703) (lf 9150566931048665137180) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711885013) (lf 84671522357256) (lf 16711885013) (lf 16711885013)) (node (lf 140204578824383) (lf 1098960780235423766) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 118209782161559) (lf 878300895061114926) (lf 118209782161559) (lf 118209782161559)) (node (lf 16980091053) (lf 954865387663999028) (lf 16980091053) (lf 16980091053)) (node (lf 1777825) (lf 76971317182476) (lf 1777825) (lf 1777825)) (node (lf 3391773) (lf 129752707727386) (lf 3391773) (lf 3391773))) (node (node (lf 17044242358287) (lf 116561924350028) (lf 17044242358287) (lf 17044242358287)) (node (lf 1646665) (lf 1157562552583929868) (lf 1646665) (lf 1646665)) (node (lf 139654084812974) (lf 108861181181966) (lf 139654084812974) (lf 139654084812974)) (node (lf 3244363) (lf 1126010965704917028) (lf 3244363) (lf 3244363))) (node (node (lf 129754184654988) (lf 8043483061248158040088) (lf 129754184654988) (lf 129754184654988)) (node (lf 1071978770662473870) (lf 17248911468) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13872528070710125068344) (lf 5503238164) (lf 13872528070710125068344) (lf 13872528070710125068344)) (node (lf 3416479) (lf 13556662346) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1171471) (lf 783715955963707422) (lf 1171471) (lf 1171471)) (node (lf 8120639541) (lf 8043591150937750011934) (lf 8120639541) (lf 8120639541)) (node (lf 67626072629275) (lf 1098953083654029320) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105585) (lf 82468875419670) (lf 2105585) (lf 2105585))) (node (node (lf 119307280507017) (lf 1144009973803499566) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819325087) (lf 981901279482298426) (lf 12819325087) (lf 12819325087)) (node (lf 15369576617) (lf 1107962482066341900) (lf 15369576617) (lf 15369576617)) (node (lf 3227943) (lf 1107970178647883802) (lf 3227943) (lf 3227943))) (node (node (lf 105014031999119) (lf 136353670520952) (lf 105014031999119) (lf 105014031999119)) (node (lf 50032947060747) (lf 10805198868) (lf 50032947060747) (lf 50032947060747)) (node (lf 16577896691) (lf 78070829056014) (lf 16577896691) (lf 16577896691)) (node (lf 3391835) (lf 15972810790) (lf 3391835) (lf 3391835))) (node (node (lf 1450033) (lf 9298077831044803428376) (lf 1450033) (lf 1450033)) (node (lf 14027399313) (lf 141300800766020) (lf 14027399313) (lf 14027399313)) (node (lf 69827243630683) (lf 5503336468) (lf 69827243630683) (lf 69827243630683)) (node (lf 734173610343907344) (lf 135255903092846) (lf 734173610343907344) (lf 734173610343907344)))))) (node (node (node (node (node (lf 141841429446666) (lf 810737552788455440) (lf 111055641018418) (lf 141841429446666)) (node (lf 3288703017) (lf 6715326497336932417564) (lf 3288703017) (lf 3288703017)) (node (lf 1522266157846519874) (lf 137449758998596) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 13946297033705294348346) (lf 137447141163028) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1215997189231337482) (lf 878304192522305566) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 12416639145) (lf 954865386187603998) (lf 12416639145) (lf 12416639145)) (node (lf 138003407790235) (lf 111059801817096) (lf 138003407790235) (lf 138003407790235)) (node (lf 3227907) (lf 891795194289618966) (lf 3227907) (lf 3227907))) (node (node (lf 972878685320454294) (lf 918833290969448500) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12819226783) (lf 9371927876426256826426) (lf 12819226783) (lf 12819226783)) (node (lf 136355549839560) (lf 1125976880844406796) (lf 136355549839560) (lf 136355549839560)) (node (lf 3457321) (lf 9224263834251578359834) (lf 3457321) (lf 3457321))) (node (node (lf 8191210140627843104910) (lf 981902377450422358) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12175328511995280900106) (lf 10067386390) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1675407239156768820) (lf 891790797048430606) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3473761) (lf 111055640870950) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1188989886728962057) (lf 734173610880778264) (lf 135247849734194) (lf 1188989886728962057)) (node (lf 32439284441139) (lf 954857689471877148) (lf 32439284441139) (lf 32439284441139)) (node (lf 65427317907527) (lf 1157562559563251828) (lf 65427317907527) (lf 65427317907527)) (node (lf 68727732019261) (lf 1099008059235991572) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 114910844559503) (lf 810740302842593320) (lf 114910844559503) (lf 114910844559503)) (node (lf 11585104751533025091610) (lf 954858789788827688) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8523604055) (lf 78074720927756) (lf 8523604055) (lf 8523604055)) (node (lf 3244301) (lf 1107967979624742934) (lf 3244301) (lf 3244301))) (node (node (lf 102815008792731) (lf 116560447692854) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548465) (lf 9298239994716249522262) (lf 1548465) (lf 1548465)) (node (lf 68727060930605) (lf 675618011981463566) (lf 68727060930605) (lf 68727060930605)) (node (lf 3391803) (lf 15972810788) (lf 3391803) (lf 3391803))) (node (node (lf 10773132750418941878306) (lf 1135043456478969976) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 130305886871693) (lf 141303619682340) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298262528114529304756) (lf 82467935666196) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 3408241) (lf 1099009158747635750) (lf 3408241) (lf 3408241)))) (node (node (node (lf 5033287691) (lf 1116982327987077144) (lf 9002920943954426413126) (lf 5033287691)) (node (lf 16376070325) (lf 9150422815860589019164) (lf 16376070325) (lf 16376070325)) (node (lf 5973401673) (lf 74770146295816) (lf 5973401673) (lf 5973401673)) (node (lf 1153060609204256956) (lf 1071939182068531222) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 30238650343447) (lf 900814494413422636) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094009373) (lf 1135023665873649708) (lf 4094009373) (lf 4094009373)) (node (lf 761945) (lf 84671790792716) (lf 761945) (lf 761945)) (node (lf 3277079) (lf 84666959052826) (lf 3277079) (lf 3277079))) (node (node (lf 85835946946058649289785356) (lf 981891933633462330) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1459208065542299714) (lf 1098966828892192776) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 69826572574827) (lf 1071934784022020110) (lf 69826572574827) (lf 69826572574827)) (node (lf 3260741) (lf 137447141310500) (lf 3260741) (lf 3260741))) (node (node (lf 12416524425) (lf 954862086713147408) (lf 12416524425) (lf 12416524425)) (node (lf 14966939791) (lf 2105412) (lf 14966939791) (lf 14966939791)) (node (lf 136905775308983) (lf 3355738132) (lf 136905775308983) (lf 136905775308983)) (node (lf 3449251) (lf 15972810820) (lf 3449251) (lf 3449251)))) (node (node (node (lf 95118293082253) (lf 918823944650850332) (lf 95118293082253) (lf 95118293082253)) (node (lf 135252682408119) (lf 8043537107742221467678) (lf 135252682408119) (lf 135252682408119)) (node (lf 9150562459341049888920) (lf 74769341120520) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 9445881521099733975230) (lf 108861718052886) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 963857191877664914) (lf 116559910821934) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4228341807) (lf 9371864822732938641460) (lf 4228341807) (lf 4228341807)) (node (lf 1990885) (lf 108861046964236) (lf 1990885) (lf 1990885)) (node (lf 3440927) (lf 84666959151130) (lf 3440927) (lf 3440927))) (node (node (lf 52231030431771) (lf 1135019264605519907) (lf 52231030431771) (lf 52231030431771)) (node (lf 48933166948361) (lf 141296774184974) (lf 48933166948361) (lf 48933166948361)) (node (lf 13577380161132188794928) (lf 134149948997646) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3457357) (lf 137447141425188) (lf 3457357) (lf 3457357))) (node (node (lf 61026184060967) (lf 8043492068447412797464) (lf 61026184060967) (lf 61026184060967)) (node (lf 7583965257) (lf 17248993398) (lf 7583965257) (lf 7583965257)) (node (lf 16712114393) (lf 557076) (lf 16712114393) (lf 16712114393)) (node (lf 3359103) (lf 137452510462026) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1335443) (lf 918823943845543952) (lf 134148203774002) (lf 1335443)) (node (lf 7583703057) (lf 954849992890368028) (lf 7583703057) (lf 7583703057)) (node (lf 16376332501) (lf 111061479604298) (lf 16376332501) (lf 16376332501)) (node (lf 140204713140411) (lf 135247849619476) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 11745239183) (lf 116561320067102) (lf 11745239183) (lf 11745239183)) (node (lf 12416622745) (lf 9150422816960100646942) (lf 12416622745) (lf 12416622745)) (node (lf 1126021967331803290) (lf 134149546344456) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3293443) (lf 1071939182068793366) (lf 3293443) (lf 3293443))) (node (node (lf 17044376608779) (lf 963877534721294388) (lf 17044376608779) (lf 17044376608779)) (node (lf 516157) (lf 1117009269511618636) (lf 516157) (lf 516157)) (node (lf 136355549610152) (lf 1107962482066604044) (lf 136355549610152) (lf 136355549610152)) (node (lf 3457325) (lf 108856349081636) (lf 3457325) (lf 3457325))) (node (node (lf 270365) (lf 1135024764781297750) (lf 270365) (lf 270365)) (node (lf 119860459299010) (lf 10805788698) (lf 119860459299010) (lf 119860459299010)) (node (lf 139104664576181) (lf 8781559984283183562766) (lf 139104664576181) (lf 139104664576181)) (node (lf 3162467) (lf 135247849619494) (lf 3162467) (lf 3162467)))) (node (node (node (lf 110511187435657) (lf 810737553325326360) (lf 1126030756914511922) (lf 110511187435657)) (node (lf 1482805) (lf 8043564128240474112028) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 630578717172793352) (lf 135804250415303) (lf 135804250415303)) (node (lf 114852675792889672658419772) (lf 693636808537489430) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 7674566190327676371080) (lf 918826693899681832) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 137451705696443) (lf 8855355982071061905448) (lf 137451705696443) (lf 137451705696443)) (node (lf 1827035) (lf 76968230027276) (lf 1827035) (lf 1827035)) (node (lf 3244303) (lf 10335059994) (lf 3244303) (lf 3244303))) (node (node (lf 120409073901723) (lf 981884785264377910) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515681) (lf 88520082333708) (lf 1515681) (lf 1515681)) (node (lf 139104396091597) (lf 7453160223793056235534) (lf 139104396091597) (lf 139104396091597)) (node (lf 3522875) (lf 4563812388) (lf 3522875) (lf 3522875))) (node (node (lf 30239724216359) (lf 5829873768000938803216) (lf 30239724216359) (lf 30239724216359)) (node (lf 1062963875027697804) (lf 311329) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 69827109511223) (lf 1071939182068416532) (lf 69827109511223) (lf 69827109511223)) (node (lf 3539313) (lf 13288128562) (lf 3539313) (lf 3539313)))) (node (node (node (lf 15944059559947) (lf 711654507528044572) (lf 1107994367903809606) (lf 15944059559947)) (node (lf 31339772796967) (lf 8043681221830785957916) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973286937) (lf 675614713446580232) (lf 5973286937) (lf 5973286937)) (node (lf 115457138711704186634747966) (lf 10066640918) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1252030385236410391) (lf 963864889196724268) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12685107373) (lf 9297996778346138517550) (lf 12685107373) (lf 12685107373)) (node (lf 106390194915959185433296928) (lf 76970377641996) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3408153) (lf 1107970178647638042) (lf 3408153) (lf 3408153))) (node (node (lf 85837127663781805736230924) (lf 1144016570873266234) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1630279) (lf 10805673996) (lf 1630279) (lf 1630279)) (node (lf 1648386740367253610) (lf 909805195020779534) (lf 1648386740367253610) (lf 1648386740367253610)) (node (lf 3211591) (lf 1071965570347876388) (lf 3211591) (lf 3211591))) (node (node (lf 59927477723173) (lf 8043681215233716191248) (lf 59927477723173) (lf 59927477723173)) (node (lf 16040648847) (lf 13557309514) (lf 16040648847) (lf 16040648847)) (node (lf 1144050661371822262) (lf 5503221780) (lf 1144050661371822262) (lf 1144050661371822262)) (node (lf 3187075) (lf 111063962566726) (lf 3187075) (lf 3187075)))) (node (node (node (lf 112711552835717) (lf 981891931620196380) (lf 112711552835717) (lf 112711552835717)) (node (lf 1515577) (lf 6715398556030482104350) (lf 1515577) (lf 1515577)) (node (lf 67626206978075) (lf 1062924286098178056) (lf 67626206978075) (lf 67626206978075)) (node (lf 1056895) (lf 130851950936086) (lf 1056895) (lf 1056895))) (node (node (lf 1253401) (lf 981880387217866798) (lf 1253401) (lf 1253401)) (node (lf 4228309023) (lf 9372026952319524274228) (lf 4228309023) (lf 4228309023)) (node (lf 1990819) (lf 130851279847436) (lf 1990819) (lf 1990819)) (node (lf 3178789) (lf 1107970178647736346) (lf 3178789) (lf 3178789))) (node (node (lf 86441664369572614550798350) (lf 117661972586582) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 119310502125705) (lf 10804822036) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175194321) (lf 891790796242960398) (lf 16175194321) (lf 16175194321)) (node (lf 3227987) (lf 1126035154961088548) (lf 3227987) (lf 3227987))) (node (node (lf 131403519221903) (lf 954858788715085848) (lf 131403519221903) (lf 131403519221903)) (node (lf 1712329) (lf 17247535154) (lf 1712329) (lf 1712329)) (node (lf 9445854497302812229816) (lf 15838576660) (lf 9445854497302812229816) (lf 9445854497302812229816)) (node (lf 3473791) (lf 16509747282) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 9396355205) (lf 963877532305375248) (lf 1071965570347876402) (lf 9396355205)) (node (lf 16174686383) (lf 9150296715071022415900) (lf 16174686383) (lf 16174686383)) (node (lf 48934106587207) (lf 135250735710290) (lf 48934106587207) (lf 48934106587207)) (node (lf 138005018534075) (lf 1098987168514752532) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 44533509398537) (lf 981871586225709086) (lf 44533509398537) (lf 44533509398537)) (node (lf 16711622809) (lf 8043699237328807100446) (lf 16711622809) (lf 16711622809)) (node (lf 6241869853) (lf 1062924286098292744) (lf 6241869853) (lf 6241869853)) (node (lf 3449251) (lf 891795195094941718) (lf 3449251) (lf 3449251))) (node (node (lf 50029725442059) (lf 1116991674574110772) (lf 50029725442059) (lf 50029725442059)) (node (lf 1056825) (lf 9298140910026889052236) (lf 1056825) (lf 1056825)) (node (lf 8255299691) (lf 78068681179150) (lf 8255299691) (lf 8255299691)) (node (lf 3506479) (lf 135247849373732) (lf 3506479) (lf 3506479))) (node (node (lf 1319069) (lf 1117012567442522202) (lf 1319069) (lf 1319069)) (node (lf 59928551710733) (lf 1056804) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905641074869) (lf 1098956382189273102) (lf 136905641074869) (lf 136905641074869)) (node (lf 3309923) (lf 1098987168514752550) (lf 3309923) (lf 3309923)))) (node (node (node (lf 900803498022609028) (lf 878304192119652376) (lf 1098987168514752580) (lf 900803498022609028)) (node (lf 64325524299827) (lf 6863008536317934354460) (lf 64325524299827) (lf 64325524299827)) (node (lf 135804653068439) (lf 78074452492296) (lf 135804653068439) (lf 135804653068439)) (node (lf 139105067245805) (lf 82465922514966) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10403111059) (lf 981877088682983464) (lf 10403111059) (lf 10403111059)) (node (lf 1548349) (lf 6862999537914772619308) (lf 1548349) (lf 1548349)) (node (lf 17114587351) (lf 76970377510924) (lf 17114587351) (lf 17114587351)) (node (lf 3457297) (lf 84667898560538) (lf 3457297) (lf 3457297))) (node (node (lf 981886983818403986) (lf 1135007172595253302) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 2105505) (lf 630578723279699976) (lf 2105505) (lf 2105505)) (node (lf 139104127590573) (lf 84671925010446) (lf 139104127590573) (lf 139104127590573)) (node (lf 3440961) (lf 129749620244516) (lf 3440961) (lf 3440961))) (node (node (lf 1324087980348203042) (lf 8043483056850111528976) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 14027415695) (lf 10805084198) (lf 14027415695) (lf 14027415695)) (node (lf 1684415537923153974) (lf 10334978068) (lf 1684415537923153974) (lf 1684415537923153974)) (node (lf 3342709) (lf 15972810802) (lf 3342709) (lf 3342709)))) (node (node (node (lf 42333143932939) (lf 783715955829489692) (lf 1071967769371230282) (lf 42333143932939)) (node (lf 30239992635415) (lf 1135023664799907868) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885015) (lf 8781325793804024987656) (lf 16711885015) (lf 16711885015)) (node (lf 140204578889967) (lf 909809593067290646) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 118207768879251) (lf 1135001675037114412) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685058205) (lf 9372026949020989390894) (lf 12685058205) (lf 12685058205)) (node (lf 1826977) (lf 76969169698828) (lf 1826977) (lf 1826977)) (node (lf 3522841) (lf 108861986488346) (lf 3522841) (lf 3522841))) (node (node (lf 846764701413228684) (lf 1080973872671359048) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 179226167271490) (lf 88520081948684) (lf 179226167271490) (lf 179226167271490)) (node (lf 140203907735727) (lf 1107963581577871374) (lf 140203907735727) (lf 140203907735727)) (node (lf 3490121) (lf 1071967769371164708) (lf 3490121) (lf 3490121))) (node (node (lf 130304812884109) (lf 6862891440528599253016) (lf 130304812884109) (lf 130304812884109)) (node (lf 1071971074081079438) (lf 1318994) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2039929) (lf 4563714068) (lf 2039929) (lf 2039929)) (node (lf 3342715) (lf 134153707094086) (lf 3342715) (lf 3342715)))) (node (node (node (lf 918828891648401540) (lf 1144003926019784732) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8120639543) (lf 6715425577628246376478) (lf 8120639543) (lf 8120639543)) (node (lf 67626072694859) (lf 9127116808) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105599) (lf 82467935895574) (lf 2105599) (lf 2105599))) (node (node (lf 84628054252200188107210760) (lf 1116988376039227438) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8523341855) (lf 8043681238323460374586) (lf 8523341855) (lf 8523341855)) (node (lf 2007269) (lf 76971317280780) (lf 2007269) (lf 2007269)) (node (lf 3326245) (lf 1062934181703090202) (lf 3326245) (lf 3326245))) (node (node (lf 122606218076311) (lf 131955623747696) (lf 122606218076311) (lf 122606218076311)) (node (lf 972891882211819656) (lf 17247535124) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 132507057660081) (lf 1107963581577969678) (lf 132507057660081) (lf 132507057660081)) (node (lf 3359063) (lf 13556596774) (lf 3359063) (lf 3359063))) (node (node (lf 130853696299150) (lf 8043618169236979400728) (lf 130853696299150) (lf 130853696299150)) (node (lf 16174948557) (lf 141304022384690) (lf 16174948557) (lf 16174948557)) (node (lf 69827377979451) (lf 16778215444) (lf 69827377979451) (lf 69827377979451)) (node (lf 131952334995523) (lf 135255768875116) (lf 131952334995523) (lf 131952334995523))))) (node (node (node (node (lf 40134926016521) (lf 1116982327450206224) (lf 1062960569982206002) (lf 40134926016521)) (node (lf 11879653521) (lf 7379454319987958022172) (lf 11879653521) (lf 11879653521)) (node (lf 52232641470487) (lf 1157559260491448428) (lf 52232641470487) (lf 52232641470487)) (node (lf 1135045111048782010) (lf 129749620506644) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 82209907429036952849055752) (lf 1134996726899245086) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 34638576115739) (lf 8855419026968287068190) (lf 34638576115739) (lf 34638576115739)) (node (lf 1826911) (lf 1107960283043233800) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 8781559988681230073878) (lf 3178761) (lf 3178761))) (node (node (lf 50031738740763) (lf 1144021519816441908) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564849) (lf 9298276018015710412876) (lf 1564849) (lf 1564849)) (node (lf 68726792478797) (lf 1062927584632930318) (lf 68726792478797) (lf 68726792478797)) (node (lf 3309875) (lf 13288128548) (lf 3309875) (lf 3309875))) (node (node (lf 303139) (lf 1117024659922944112) (lf 303139) (lf 303139)) (node (lf 59928551661581) (lf 10805198884) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298276040563618513108) (lf 82465788182548) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3244399) (lf 1126010965704917030) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1006739467) (lf 963859940656201752) (lf 135247849734212) (lf 1006739467)) (node (lf 64324987297813) (lf 954865386053386268) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108004270018969750) (lf 675614712372822024) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1153060609606975724) (lf 891795194289356822) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 151734483877909) (lf 783720904101576748) (lf 151734483877909) (lf 151734483877909)) (node (lf 8389107771) (lf 9371783753541599313964) (lf 8389107771) (lf 8389107771)) (node (lf 17114587295) (lf 675616914483101708) (lf 17114587295) (lf 17114587295)) (node (lf 3277077) (lf 1107970178647621658) (lf 3277077) (lf 3277077))) (node (node (lf 33537051025429) (lf 116560716128314) (lf 33537051025429) (lf 33537051025429)) (node (lf 614467) (lf 10805641224) (lf 614467) (lf 614467)) (node (lf 1135039063399366828) (lf 78068681310222) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3547567) (lf 5503483940) (lf 3547567) (lf 3547567))) (node (node (lf 22542605918217) (lf 8043492064049366286352) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966939847) (lf 2105394) (lf 14966939847) (lf 14966939847)) (node (lf 136905775538391) (lf 1071941381091704852) (lf 136905775538391) (lf 136905775538391)) (node (lf 3309943) (lf 13288128580) (lf 3309943) (lf 3309943)))) (node (node (node (lf 42334217707533) (lf 837759151358033948) (lf 9224480033421971603530) (lf 42334217707533)) (node (lf 93696104730989123407757334) (lf 9298140883638609985564) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564368537) (lf 693629113969360904) (lf 14564368537) (lf 14564368537)) (node (lf 140204310388959) (lf 1107967979624382486) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 100615985488019) (lf 819750800632234030) (lf 100615985488019) (lf 100615985488019)) (node (lf 16980091037) (lf 8043618184630142189620) (lf 16980091037) (lf 16980091037)) (node (lf 2105553) (lf 1062926485121449996) (lf 2105553) (lf 2105553)) (node (lf 3473693) (lf 130852219371546) (lf 3473693) (lf 3473693))) (node (node (lf 34636696870935) (lf 963882481382768716) (lf 34636696870935) (lf 34636696870935)) (node (lf 44535120453701) (lf 88520215658510) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856946225) (lf 111060204470286) (lf 62129856946225) (lf 62129856946225)) (node (lf 3260747) (lf 129749620506660) (lf 3260747) (lf 3260747))) (node (node (lf 129754989961356) (lf 6641539518842936737816) (lf 129754989961356) (lf 129754989961356)) (node (lf 1712209) (lf 17248927854) (lf 1712209) (lf 1712209)) (node (lf 16712130805) (lf 130849265991700) (lf 16712130805) (lf 16712130805)) (node (lf 3441021) (lf 129755928952906) (lf 3441021) (lf 3441021)))) (node (node (node (lf 17043571204107) (lf 810737553727979550) (lf 17043571204107) (lf 17043571204107)) (node (lf 3825541145) (lf 6863008537417445982238) (lf 3825541145) (lf 3825541145)) (node (lf 104576584825608357357895706) (lf 1107960283042988040) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162371) (lf 1062931982679687190) (lf 3162371) (lf 3162371))) (node (node (lf 119309428007063) (lf 819754099167117364) (lf 119309428007063) (lf 119309428007063)) (node (lf 17114325179) (lf 8043744288718243676218) (lf 17114325179) (lf 17114325179)) (node (lf 16712081609) (lf 1125976880844259340) (lf 16712081609) (lf 16712081609)) (node (lf 3260711) (lf 1125984577425801242) (lf 3260711) (lf 3260711))) (node (node (lf 122606218043535) (lf 138552693514364) (lf 122606218043535) (lf 122606218043535)) (node (lf 58829040082955) (lf 141303082745876) (lf 58829040082955) (lf 58829040082955)) (node (lf 16846332147) (lf 1062927584633323534) (lf 16846332147) (lf 16846332147)) (node (lf 3318163) (lf 16375513126) (lf 3318163) (lf 3318163))) (node (node (lf 3288719405) (lf 6198817663272125448220) (lf 3288719405) (lf 3288719405)) (node (lf 16174948497) (lf 141303082745924) (lf 16174948497) (lf 16174948497)) (node (lf 69827243630651) (lf 129749620244500) (lf 69827243630651) (lf 69827243630651)) (node (lf 756694357259911184) (lf 137454926381166) (lf 756694357259911184) (lf 756694357259911184)))))) (node (node (node (node (node (lf 1204357) (lf 819744752043212816) (lf 5503483954) (lf 1204357)) (node (lf 3288702993) (lf 6862900449926877265948) (lf 3288702993) (lf 3288702993)) (node (lf 16376332501) (lf 141304022384708) (lf 16376332501) (lf 16376332501)) (node (lf 13946306040904549089338) (lf 108856349327380) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1215997190170861578) (lf 900809546275553310) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 12416639129) (lf 7896044219945569435678) (lf 12416639129) (lf 12416639129)) (node (lf 137453853434058) (lf 9127477256) (lf 137453853434058) (lf 137453853434058)) (node (lf 3252619) (lf 909809593067536406) (lf 3252619) (lf 3252619))) (node (node (lf 7969822190145161576584) (lf 116560313475124) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 17114325167) (lf 9298239979323086733370) (lf 17114325167) (lf 17114325167)) (node (lf 136355549839528) (lf 7453376395475658784780) (lf 136355549839528) (lf 136355549839528)) (node (lf 3506473) (lf 9076707896060143026202) (lf 3506473) (lf 3506473))) (node (node (lf 8191210140627843072142) (lf 981902379597906006) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99740291233316286277107722) (lf 1062938032812687382) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 204517216788532) (lf 9076689875064563744782) (lf 204517216788532) (lf 204517216788532)) (node (lf 3490145) (lf 130849266090022) (lf 3490145) (lf 3490145)))) (node (node (node (lf 92918464454789) (lf 756694357796782104) (lf 137447141425202) (lf 92918464454789)) (node (lf 1378131176279400482) (lf 8043555121041219354652) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 52232641372183) (lf 1126035157578367094) (lf 52232641372183) (lf 52232641372183)) (node (lf 68727329366109) (lf 1099009158747635732) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 97316510998665) (lf 819747502097350696) (lf 97316510998665) (lf 97316510998665)) (node (lf 138001394393243) (lf 7379508369780556333096) (lf 138001394393243) (lf 138001394393243)) (node (lf 6376054815) (lf 639588118403596300) (lf 6376054815) (lf 6376054815)) (node (lf 3293453) (lf 9224443976037650251798) (lf 3293453) (lf 3293453))) (node (node (lf 120407194837147) (lf 116561320263734) (lf 120407194837147) (lf 120407194837147)) (node (lf 1548449) (lf 9298276037806919712880) (lf 1548449) (lf 1548449)) (node (lf 62129722466349) (lf 82472901722126) (lf 62129722466349) (lf 62129722466349)) (node (lf 3440955) (lf 16375513124) (lf 3440955) (lf 3440955))) (node (node (lf 1315075283132653602) (lf 1144050655733727352) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 130306155323533) (lf 141303753916452) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298276040562678857908) (lf 891795194289242132) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 3457393) (lf 1126030756914511910) (lf 3457393) (lf 3457393)))) (node (node (node (lf 5033385995) (lf 1134996726496591896) (lf 9076707920249398837318) (lf 5033385995)) (node (lf 16376103093) (lf 9297996768450533867548) (lf 16376103093) (lf 16376103093)) (node (lf 8120901719) (lf 1062924286098046984) (lf 8120901719) (lf 8120901719)) (node (lf 2089087) (lf 1098960780235407382) (lf 2089087) (lf 2089087))) (node (node (lf 47830836387863) (lf 918828892922937388) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107757) (lf 9298140892434703007788) (lf 8389107757) (lf 8389107757)) (node (lf 761937) (lf 693631312992616460) (lf 761937) (lf 761937)) (node (lf 3293463) (lf 909811792090546202) (lf 3293463) (lf 3293463))) (node (node (lf 85837127537679366701088780) (lf 1080966176089964602) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1459208065542299714) (lf 1107974028146950152) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 62129856929839) (lf 9529769998) (lf 62129856929839) (lf 62129856929839)) (node (lf 3293509) (lf 909835981346619428) (lf 3293509) (lf 3293509))) (node (node (lf 101166882300040) (lf 8043618164838932889616) (lf 101166882300040) (lf 101166882300040)) (node (lf 16040681615) (lf 13288874054) (lf 16040681615) (lf 16040681615)) (node (lf 140204310421719) (lf 4563697684) (lf 140204310421719) (lf 140204310421719)) (node (lf 3473785) (lf 16375513156) (lf 3473785) (lf 3473785)))) (node (node (node (lf 112710479126669) (lf 116559172567068) (lf 112710479126669) (lf 112710479126669)) (node (lf 1107989974287310998) (lf 6862963501421172195358) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1794139) (lf 9127100424) (lf 1794139) (lf 1794139)) (node (lf 9445881521099197104318) (lf 111060741341206) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 963870386017198226) (lf 116561320198190) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4228341791) (lf 963886880570130484) (lf 4228341791) (lf 4228341791)) (node (lf 1876163) (lf 111060070252556) (lf 1876163) (lf 1876163)) (node (lf 3473695) (lf 891797393312727066) (lf 3473695) (lf 3473695))) (node (node (lf 86440483642843358226989070) (lf 1135019267223158860) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12101460473106039095304) (lf 88520216166414) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16175194349) (lf 135249460641806) (lf 16175194349) (lf 16175194349)) (node (lf 3490125) (lf 1099008059235991588) (lf 3490125) (lf 3490125))) (node (node (lf 61026049777679) (lf 954855490180153368) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436416017) (lf 16778535034) (lf 5436416017) (lf 5436416017)) (node (lf 16712114361) (lf 13288128532) (lf 16712114361) (lf 16712114361)) (node (lf 3383707) (lf 15838576722) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597587) (lf 116559172468752) (lf 137447141310514) (lf 1597587)) (node (lf 11879702701) (lf 7895918118056491204636) (lf 11879702701) (lf 11879702701)) (node (lf 1999061) (lf 1157554860163170378) (lf 1999061) (lf 1999061)) (node (lf 139105067229403) (lf 137447141310484) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 11745353871) (lf 963859941058854942) (lf 11745353871) (lf 11745353871)) (node (lf 16711622837) (lf 9297996769550045495326) (lf 16711622837) (lf 16711622837)) (node (lf 137453651968154) (lf 135249057988616) (lf 137453651968154) (lf 137453651968154)) (node (lf 3318163) (lf 1098960780235669526) (lf 3318163) (lf 3318163))) (node (node (lf 32437673631771) (lf 981883685752750132) (lf 32437673631771) (lf 32437673631771)) (node (lf 516153) (lf 1135023668021133388) (lf 516153) (lf 516153)) (node (lf 7449976939) (lf 9076861010750892507148) (lf 7449976939) (lf 7449976939)) (node (lf 3522861) (lf 111055640772644) (lf 3522861) (lf 3522861))) (node (node (lf 270361) (lf 1144031964036055126) (lf 270361) (lf 270361)) (node (lf 1679437) (lf 17248239642) (lf 1679437) (lf 1679437)) (node (lf 134706483601589) (lf 9076707889463073259534) (lf 134706483601589) (lf 134706483601589)) (node (lf 3195235) (lf 909835981346619430) (lf 3195235) (lf 3195235)))) (node (node (node (lf 110512261177481) (lf 878300893584719896) (lf 1108019656671526962) (lf 110512261177481)) (node (lf 31339638579237) (lf 6862999529118679597084) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441649815) (lf 76974940848136) (lf 119311441649815) (lf 119311441649815)) (node (lf 114852675792889672658288700) (lf 84672461881366) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 7674638256168252850316) (lf 116559508168744) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1126004373065261210) (lf 9298077839840896450600) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 17114587355) (lf 76968364245004) (lf 17114587355) (lf 17114587355)) (node (lf 3375377) (lf 84665751076890) (lf 3375377) (lf 3375377))) (node (node (lf 837756402579759250) (lf 981891933365026870) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2105529) (lf 111061479989322) (lf 2105529) (lf 2105529)) (node (lf 139104396091565) (lf 675618014934253582) (lf 139104396091565) (lf 139104396091565)) (node (lf 3350935) (lf 108856349179940) (lf 3350935) (lf 3350935))) (node (node (lf 10846928735012546469922) (lf 6862891436130552741904) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 129756332400780) (lf 1318950) (lf 129756332400780) (lf 129756332400780)) (node (lf 66528440148023) (lf 1098960780235292692) (lf 66528440148023) (lf 66528440148023)) (node (lf 3178869) (lf 13556596786) (lf 3178869) (lf 3178869)))) (node (node (node (lf 24740152582155) (lf 878288799225069596) (lf 1126008766681727046) (lf 24740152582155)) (node (lf 31339772796951) (lf 954875281658183708) (lf 31339772796951) (lf 31339772796951)) (node (lf 8120901657) (lf 82472499068936) (lf 8120901657) (lf 8120901657)) (node (lf 115457138711704186634616894) (lf 82466727837718) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1252047979033067543) (lf 981879287706239020) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12685107357) (lf 9371783754641110941742) (lf 12685107357) (lf 12685107357)) (node (lf 1827033) (lf 1098955282677268492) (lf 1827033) (lf 1827033)) (node (lf 3424537) (lf 1125984577425555482) (lf 3424537) (lf 3424537))) (node (node (lf 103914386186381) (lf 116561655652424) (lf 103914386186381) (lf 103914386186381)) (node (lf 1468220762355195970) (lf 17248124940) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1648379043718709294) (lf 78070828810254) (lf 1648379043718709294) (lf 1648379043718709294)) (node (lf 3293511) (lf 1098987168514752548) (lf 3293511) (lf 3293511))) (node (node (lf 59926403915789) (lf 8855355968876922372112) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040845455) (lf 13557047370) (lf 16040845455) (lf 16040845455)) (node (lf 1117028513516011702) (lf 129749620129812) (lf 1117028513516011702) (lf 1117028513516011702)) (node (lf 3219847) (lf 13288226886) (lf 3219847) (lf 3219847)))) (node (node (node (lf 112711552966797) (lf 1080953531236483100) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825655861) (lf 6862972508620426952734) (lf 3825655861) (lf 3825655861)) (node (lf 52232909905995) (lf 1071931485487136776) (lf 52232909905995) (lf 52232909905995)) (node (lf 1056893) (lf 134150485868566) (lf 1056893) (lf 1056893))) (node (node (lf 13745439023113) (lf 981891932828155950) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523341879) (lf 9372080995515052818484) (lf 8523341879) (lf 8523341879)) (node (lf 1597603) (lf 134149814779916) (lf 1597603) (lf 1597603)) (node (lf 3195173) (lf 891797393312874522) (lf 3195173) (lf 3195173))) (node (node (lf 86441664369572614550765582) (lf 117661972848726) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 13490512009) (lf 270356) (lf 13490512009) (lf 13490512009)) (node (lf 16175194289) (lf 909805195020877838) (lf 16175194289) (lf 16175194289)) (node (lf 3277139) (lf 409638) (lf 3277139) (lf 3277139))) (node (node (lf 131404458745999) (lf 6715425574329711493144) (lf 131404458745999) (lf 131404458745999)) (node (lf 1974481) (lf 10805198898) (lf 1974481) (lf 1974481)) (node (lf 2056315) (lf 15972810772) (lf 2056315) (lf 2056315)) (node (lf 3506559) (lf 16778215506) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1122313) (lf 981874338628845584) (lf 1098987168514752562) (lf 1122313)) (node (lf 11879686313) (lf 9297870667660967264284) (lf 11879686313) (lf 11879686313)) (node (lf 48934106587159) (lf 137449758998610) (lf 48934106587159) (lf 48934106587159)) (node (lf 1144052860663513306) (lf 1107994367903711252) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 82208726765350394861289480) (lf 981891931754414110) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 9150418326558640242840) (lf 9298077834343338311710) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8389369933) (lf 1071931485487251464) (lf 8389369933) (lf 8389369933)) (node (lf 3482023) (lf 8707754997987748134934) (lf 3482023) (lf 3482023))) (node (node (lf 50031738724379) (lf 1135006073083625524) (lf 50031738724379) (lf 50031738724379)) (node (lf 96718788214909369626001440) (lf 9150666036628746534988) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 7449960523) (lf 78069889138702) (lf 7449960523) (lf 7449960523)) (node (lf 3162419) (lf 137447141064740) (lf 3162419) (lf 3162419))) (node (node (lf 1319065) (lf 1135026963804553306) (lf 1319065) (lf 1319065)) (node (lf 44535388872717) (lf 2105380) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104664461525) (lf 1107963581578231822) (lf 139104664461525) (lf 139104664461525)) (node (lf 3342691) (lf 1107994367903711270) (lf 3342691) (lf 3342691)))) (node (node (node (lf 900812294115631236) (lf 900809545872900120) (lf 1107994367903711300) (lf 900812294115631236)) (node (lf 29140480991253) (lf 8043600157037493141532) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116066455) (lf 7453124191697502322696) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067245757) (lf 10066624534) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10335994003) (lf 1116985077504344104) (lf 10335994003) (lf 10335994003)) (node (lf 4094124085) (lf 954862088592195628) (lf 4094124085) (lf 4094124085)) (node (lf 14967038111) (lf 1098955282677137420) (lf 14967038111) (lf 14967038111)) (node (lf 3490065) (lf 1062934181702828058) (lf 3490065) (lf 3490065))) (node (node (lf 981886983952621714) (lf 1144014371850010678) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9445588753034933305504) (lf 725157614459142152) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 130307497500845) (lf 693632412504244238) (lf 130307497500845) (lf 130307497500845)) (node (lf 3473729) (lf 137447141163044) (lf 3473729) (lf 3473729))) (node (node (lf 1384489) (lf 6346391609265000529936) (lf 1384489) (lf 1384489)) (node (lf 16040730823) (lf 137449758998566) (lf 16040730823) (lf 16040730823)) (node (lf 1684412239320891446) (lf 84665750994964) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 3211639) (lf 16375513138) (lf 3211639) (lf 3211639)))) (node (node (node (lf 42334217674763) (lf 878297595318222876) (lf 1098989367538106442) (lf 42334217674763)) (node (lf 65424633258023) (lf 8043744272225569259548) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564384921) (lf 9002686722688942260232) (lf 14564384921) (lf 14564384921)) (node (lf 140204578889951) (lf 82468875321366) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 100615985504407) (lf 1144008874291871788) (lf 100615985504407) (lf 100615985504407)) (node (lf 16980091061) (lf 954863188640710708) (lf 16980091061) (lf 16980091061)) (node (lf 1777873) (lf 76970377658380) (lf 1777873) (lf 1777873)) (node (lf 3244315) (lf 111061009776666) (lf 3244315) (lf 3244315))) (node (node (lf 103364831715468) (lf 1117002669690388552) (lf 103364831715468) (lf 103364831715468)) (node (lf 14430052551) (lf 1157554856002420748) (lf 14430052551) (lf 14430052551)) (node (lf 16175194287) (lf 9529868302) (lf 16175194287) (lf 16175194287)) (node (lf 3539273) (lf 1098989367538040868) (lf 3539273) (lf 3539273))) (node (node (lf 103365905588364) (lf 7379400274593406222360) (lf 103365905588364) (lf 103365905588364)) (node (lf 1071978771065159822) (lf 2105426) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 113643749955258445950812216) (lf 108856349081620) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 3375485) (lf 135253218738246) (lf 3375485) (lf 3375485)))) (node (node (node (lf 918828892453732493) (lf 756694358199435294) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3825639465) (lf 6862999530218191224862) (lf 3825639465) (lf 3825639465)) (node (lf 50033349713947) (lf 74770146443272) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105597) (lf 891795194289471510) (lf 2105597) (lf 2105597))) (node (node (lf 84628054252200188107194376) (lf 1135002774548742190) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325111) (lf 8043699252721969889338) (lf 12819325111) (lf 12819325111)) (node (lf 16443613413) (lf 1062926485121548300) (lf 16443613413) (lf 16443613413)) (node (lf 3162407) (lf 1071941381092048922) (lf 3162407) (lf 3162407))) (node (node (lf 105014032031887) (lf 131955624009840) (lf 105014032031887) (lf 105014032031887)) (node (lf 1663051) (lf 111061479538708) (lf 1663051) (lf 1663051)) (node (lf 16174948529) (lf 891790796243107854) (lf 16174948529) (lf 16174948529)) (node (lf 3424599) (lf 671782) (lf 3424599) (lf 3424599))) (node (node (lf 1071961176731410574) (lf 7527172385566955733016) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027432081) (lf 141300532297796) (lf 14027432081) (lf 14027432081)) (node (lf 68727732002907) (lf 4563812372) (lf 68727732002907) (lf 68727732002907)) (node (lf 734170311808974864) (lf 137454792163436) (lf 734170311808974864) (lf 734170311808974864))))) (node (node (node (node (lf 40134926082057) (lf 1134996725959720976) (lf 1107996566926999602) (lf 40134926082057)) (node (lf 16174686377) (lf 954855490448588828) (lf 16174686377) (lf 16174686377)) (node (lf 65426781003847) (lf 1126029660020228204) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144052310303523002) (lf 130849266352148) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 79724190736521) (lf 1144003926154002462) (lf 79724190736521) (lf 79724190736521)) (node (lf 67624193450011) (lf 9150566932148176764958) (lf 67624193450011) (lf 67624193450011)) (node (lf 6376087639) (lf 1098953083654389768) (lf 6376087639) (lf 6376087639)) (node (lf 3211529) (lf 9076707893861119770646) (lf 3211529) (lf 3211529))) (node (node (lf 50031738707979) (lf 837769597188259894) (lf 50031738707979) (lf 50031738707979)) (node (lf 1564833) (lf 9372062994310682837068) (lf 1564833) (lf 1564833)) (node (lf 68726792478765) (lf 1098956382188765198) (lf 68726792478765) (lf 68726792478765)) (node (lf 3326259) (lf 13556596772) (lf 3326259) (lf 3326259))) (node (node (lf 319523) (lf 1135039055815114787) (lf 319523) (lf 319523)) (node (lf 100344827939109294114947084) (lf 141303082745892) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298276040563618513076) (lf 82465922400276) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3285391) (lf 134148203888678) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1812045835) (lf 981874339165716504) (lf 137447141425220) (lf 1812045835)) (node (lf 12617973941) (lf 7896044218846057807900) (lf 12617973941) (lf 12617973941)) (node (lf 9076798002144061472918) (lf 74769206771720) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445872513900345131196) (lf 909809593067274262) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 151736094490645) (lf 810742501865848876) (lf 151736094490645) (lf 151736094490645)) (node (lf 4094074925) (lf 9150503889449974857772) (lf 4094074925) (lf 4094074925)) (node (lf 778333) (lf 7305586270103599759372) (lf 778333) (lf 778333)) (node (lf 3293461) (lf 1125984577425539098) (lf 3293461) (lf 3293461))) (node (node (lf 51129237069845) (lf 963872585778118714) (lf 51129237069845) (lf 51129237069845)) (node (lf 680003) (lf 17248092168) (lf 680003) (lf 680003)) (node (lf 1080994217999302828) (lf 78069889269774) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3178821) (lf 129749620391972) (lf 3178821) (lf 3178821))) (node (node (lf 10920724719606218145800) (lf 954855489643282448) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 16040681671) (lf 557089) (lf 16040681671) (lf 16040681671)) (node (lf 136905775538359) (lf 1098962979258581012) (lf 136905775538359) (lf 136905775538359)) (node (lf 3375481) (lf 13556596804) (lf 3375481) (lf 3375481)))) (node (node (node (lf 42334217805837) (lf 837755297094647836) (lf 1099008059235991634) (lf 42334217805837)) (node (lf 135802102669463) (lf 9371927859933582409756) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711885001) (lf 7453178234893030866952) (lf 16711885001) (lf 16711885001)) (node (lf 140204310388927) (lf 1125982378402299926) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 118208171532435) (lf 837765199141748782) (lf 118208171532435) (lf 118208171532435)) (node (lf 9298010295745849426076) (lf 9297996781644673400884) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1712289) (lf 1107962482066243596) (lf 1712289) (lf 1712289)) (node (lf 3490077) (lf 134150754304026) (lf 3490077) (lf 3490077))) (node (node (lf 52228882915351) (lf 981896879892283468) (lf 52228882915351) (lf 52228882915351)) (node (lf 48933166964805) (lf 88520215789582) (lf 48933166964805) (lf 48933166964805)) (node (lf 13577380161132323242032) (lf 9530130446) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3293515) (lf 130849266352164) (lf 3293515) (lf 3293515))) (node (node (lf 1062952877965025420) (lf 6862900447727854010392) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5436448841) (lf 16375881844) (lf 5436448841) (lf 5436448841)) (node (lf 136905775554777) (lf 134148203528212) (lf 136905775554777) (lf 136905775554777)) (node (lf 3473789) (lf 130855440597066) (lf 3473789) (lf 3473789)))) (node (node (node (lf 25839664226315) (lf 878300893987373086) (lf 25839664226315) (lf 25839664226315)) (node (lf 8120639529) (lf 8043600158137004769310) (lf 8120639529) (lf 8120639529)) (node (lf 138003676356811) (lf 9127215112) (lf 138003676356811) (lf 138003676356811)) (node (lf 3187075) (lf 1098960780235522070) (lf 3187075) (lf 3187075))) (node (node (lf 119309428007049) (lf 878301994975412276) (lf 119309428007049) (lf 119309428007049)) (node (lf 12819292335) (lf 8855419042361449857082) (lf 12819292335) (lf 12819292335)) (node (lf 16712081577) (lf 891789696731480076) (lf 16712081577) (lf 16712081577)) (node (lf 3309863) (lf 7453376403172240179226) (lf 3309863) (lf 3309863))) (node (node (lf 7010483411371519295630) (lf 138552693776508) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 58829979607051) (lf 141303619682324) (lf 58829979607051) (lf 58829979607051)) (node (lf 16846348531) (lf 1071934784022282254) (lf 16846348531) (lf 16846348531)) (node (lf 3375457) (lf 16509747238) (lf 3375457) (lf 3375457))) (node (node (lf 3288719401) (lf 6346391615862070296604) (lf 3288719401) (lf 3288719401)) (node (lf 1522266157846519874) (lf 130852689133636) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 69827243499579) (lf 130849266090004) (lf 69827243499579) (lf 69827243499579)) (node (lf 774708755769425936) (lf 135256305746036) (lf 774708755769425936) (lf 774708755769425936)))))) (node (node (node (node (node (lf 1335429) (lf 837759150552727568) (lf 129749620391986) (lf 1335429)) (node (lf 3288670225) (lf 7379409283991684235292) (lf 3288670225) (lf 3288670225)) (node (lf 1769685) (lf 108862456348742) (lf 1769685) (lf 1769685)) (node (lf 140204713140467) (lf 5503483924) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 96217938927759) (lf 918823944785068062) (lf 96217938927759) (lf 96217938927759)) (node (lf 16711622839) (lf 8043618172535514284062) (lf 16711622839) (lf 16711622839)) (node (lf 122060489179290) (lf 129751499767816) (lf 122060489179290) (lf 122060489179290)) (node (lf 3260675) (lf 82468875567126) (lf 3260675) (lf 3260675))) (node (node (lf 972878685320454280) (lf 116561320247348) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 17114325151) (lf 8855355999663247949896) (lf 17114325151) (lf 17114325151)) (node (lf 131956697792680) (lf 1062926485121810444) (lf 131956697792680) (lf 131956697792680)) (node (lf 3522857) (lf 311332) (lf 3522857) (lf 3522857))) (node (node (lf 1318945) (lf 1080981569252753494) (lf 1318945) (lf 1318945)) (node (lf 12175328519691862294538) (lf 1098966829831716886) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 204517485223988) (lf 909805195557945358) (lf 204517485223988) (lf 204517485223988)) (node (lf 3514795) (lf 134148203626534) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110512261111941) (lf 774708756306296856) (lf 1099008059235991602) (lf 110512261111941)) (node (lf 1378133375302656034) (lf 9297933718055750565916) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 65426780905495) (lf 630578715964833800) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329366077) (lf 1126030756914511892) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 114908697043081) (lf 837761900606865448) (lf 114908697043081) (lf 114908697043081)) (node (lf 138001528610971) (lf 8043618178033072422952) (lf 138001528610971) (lf 138001528610971)) (node (lf 8523603999) (lf 8707502790911056789516) (lf 8523603999) (lf 8523603999)) (node (lf 3326221) (lf 9076897045045469675542) (lf 3326221) (lf 3326221))) (node (node (lf 120407060603027) (lf 963870386754863158) (lf 120407060603027) (lf 120407060603027)) (node (lf 2105533) (lf 9372063014101892137072) (lf 2105533) (lf 2105533)) (node (lf 68726792233005) (lf 675618013994729486) (lf 68726792233005) (lf 68726792233005)) (node (lf 3473723) (lf 16509747236) (lf 3473723) (lf 3473723))) (node (node (lf 1315079681179164706) (lf 1144052854756982908) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 129756332400842) (lf 137449758998564) (lf 129756332400842) (lf 129756332400842)) (node (lf 2023543) (lf 82468875190292) (lf 2023543) (lf 2023543)) (node (lf 3482023) (lf 1126035154961088550) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9814001127880497659915) (lf 1144003925751349272) (lf 9224281872839343685702) (lf 9814001127880497659915)) (node (lf 134153036562613) (lf 9371783744745506291740) (lf 134153036562613) (lf 134153036562613)) (node (lf 5973401625) (lf 1098953083653881864) (lf 5973401625) (lf 5973401625)) (node (lf 69827243729007) (lf 1107967979624366102) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 47832447000599) (lf 116559776604204) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107741) (lf 9371927868729675431980) (lf 8389107741) (lf 8389107741)) (node (lf 1056857) (lf 9395535884) (lf 1056857) (lf 1056857)) (node (lf 3326231) (lf 84667898576922) (lf 3326231) (lf 3326231))) (node (node (lf 85837127663781805736280084) (lf 1116994973108994106) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 178125716103234) (lf 1125988426656464904) (lf 178125716103234) (lf 178125716103234)) (node (lf 69826572574767) (lf 78068681326606) (lf 69826572574767) (lf 69826572574767)) (node (lf 3342661) (lf 108857154650148) (lf 3342661) (lf 3342661))) (node (node (lf 1417261) (lf 7527172381168909221904) (lf 1417261) (lf 1417261)) (node (lf 16040845511) (lf 17248600134) (lf 16040845511) (lf 16040845511)) (node (lf 140204310192311) (lf 108856349065236) (lf 140204310192311) (lf 140204310192311)) (node (lf 3506553) (lf 16509747268) (lf 3506553) (lf 3506553)))) (node (node (node (lf 112711552868493) (lf 963859940924637212) (lf 112711552868493) (lf 112711552868493)) (node (lf 135252279746710) (lf 7527046288075924013086) (lf 135252279746710) (lf 135252279746710)) (node (lf 67626206978131) (lf 74770146426888) (lf 67626206978131) (lf 67626206978131)) (node (lf 9445881518900173848766) (lf 10067001366) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 963870386419859607) (lf 963865988708352046) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8523341883) (lf 1080980470881976372) (lf 8523341883) (lf 8523341883)) (node (lf 1876131) (lf 9395912716) (lf 1876131) (lf 1876131)) (node (lf 3490079) (lf 1062934181702942746) (lf 3490079) (lf 3490079))) (node (node (lf 86441664234464075638292494) (lf 1135019264605519939) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12101460473106039078920) (lf 1062927584633036814) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 132507192107217) (lf 137448483930126) (lf 132507192107217) (lf 132507192107217)) (node (lf 3162451) (lf 1099009158747635748) (lf 3162451) (lf 3162451))) (node (node (lf 11142328850567662002190) (lf 7379472332187444281368) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 7583965201) (lf 17249026170) (lf 7583965201) (lf 7583965201)) (node (lf 136905641107641) (lf 13556596756) (lf 136905641107641) (lf 136905641107641)) (node (lf 3408255) (lf 15972810834) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 106663500726404) (lf 116561319952400) (lf 909835981346619442) (lf 106663500726404)) (node (lf 11879702697) (lf 8043492070646436053020) (lf 11879702697) (lf 11879702697)) (node (lf 16376332501) (lf 1157559258209747018) (lf 16376332501) (lf 16376332501)) (node (lf 139105067032763) (lf 909835981346619412) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 95668115996815) (lf 963877533244899358) (lf 95668115996815) (lf 95668115996815)) (node (lf 12416524441) (lf 9371783745845017919518) (lf 12416524441) (lf 12416524441)) (node (lf 6241869901) (lf 137448081276936) (lf 6241869901) (lf 6241869901)) (node (lf 3326211) (lf 1125982378402545686) (lf 3326211) (lf 3326211))) (node (node (lf 50029859676187) (lf 981891933230809140) (lf 50029859676187) (lf 50029859676187)) (node (lf 516145) (lf 8855401037858544992332) (lf 516145) (lf 516145)) (node (lf 8255283307) (lf 9076870017950147264524) (lf 8255283307) (lf 8255283307)) (node (lf 3359023) (lf 5503238180) (lf 3359023) (lf 3359023))) (node (node (lf 270353) (lf 1080983768276009050) (lf 270353) (lf 270353)) (node (lf 59928551710789) (lf 294945) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104933028053) (lf 1062927584633438222) (lf 139104933028053) (lf 139104933028053)) (node (lf 3228003) (lf 108857154650150) (lf 3228003) (lf 3228003)))) (node (node (node (lf 110512261243017) (lf 819744752580083736) (lf 1126035154961088562) (lf 110512261243017)) (node (lf 33538661834789) (lf 954862087518453788) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804250415255) (lf 630578717978099720) (lf 135804250415255) (lf 135804250415255)) (node (lf 114852675792889672121417788) (lf 693636809342795798) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 7674638256168252850312) (lf 116561320149032) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 137451571470490) (lf 8855220876281263800364) (lf 137451571470490) (lf 137451571470490)) (node (lf 14967070879) (lf 9395404812) (lf 14967070879) (lf 14967070879)) (node (lf 3408145) (lf 84666959036442) (lf 3408145) (lf 3408145))) (node (node (lf 981871590655615122) (lf 1080963977066709046) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1450145) (lf 134151224172660) (lf 1450145) (lf 1450145)) (node (lf 132507057627309) (lf 9076473702282449567758) (lf 132507057627309) (lf 132507057627309)) (node (lf 3375425) (lf 111055640870948) (lf 3375425) (lf 3375425))) (node (node (lf 1324083581899038754) (lf 7379400270195359711248) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 14027415751) (lf 1056806) (lf 14027415751) (lf 14027415751)) (node (lf 69826975031351) (lf 1107967979624251412) (lf 69826975031351) (lf 69826975031351)) (node (lf 3277173) (lf 671794) (lf 3277173) (lf 3277173)))) (node (node (node (lf 42332338626571) (lf 756694358065217564) (lf 9224471024023693590598) (lf 42332338626571)) (node (lf 34638307680295) (lf 8043699236229295472668) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564384981) (lf 675614714251886600) (lf 14564384981) (lf 14564384981)) (node (lf 115457138711704186097745982) (lf 82467935797270) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1252047979033116695) (lf 1080958479508570156) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16980091067) (lf 9298077843139431333934) (lf 16980091067) (lf 16980091067)) (node (lf 1827025) (lf 1107962482066227212) (lf 1827025) (lf 1827025)) (node (lf 3473689) (lf 10335174682) (lf 3473689) (lf 3473689))) (node (node (lf 87971467575436) (lf 963880282359513160) (lf 87971467575436) (lf 87971467575436)) (node (lf 179225227747394) (lf 88520081833996) (lf 179225227747394) (lf 179225227747394)) (node (lf 1648386740300103726) (lf 1062927584633077774) (lf 1648386740300103726) (lf 1648386740300103726)) (node (lf 3342663) (lf 1107994367903711268) (lf 3342663) (lf 3342663))) (node (node (lf 11068532865974057410572) (lf 9298077826646756917264) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1071978771065159878) (lf 17248632906) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1144050661371592886) (lf 311316) (lf 1144050661371592886) (lf 1144050661371592886)) (node (lf 3244411) (lf 129755660517446) (lf 3244411) (lf 3244411)))) (node (node (node (lf 774704907479523460) (lf 1116982328255512604) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3825655849) (lf 954858789117739038) (lf 3825655849) (lf 3825655849)) (node (lf 52232909905947) (lf 1098953083654012936) (lf 52232909905947) (lf 52232909905947)) (node (lf 1056889) (lf 135249997512726) (lf 1056889) (lf 1056889))) (node (node (lf 31337759301653) (lf 1080959579020197934) (lf 31337759301653) (lf 31337759301653)) (node (lf 4228243487) (lf 8043618185729653817398) (lf 4228243487) (lf 4228243487)) (node (lf 133056209371298) (lf 135249326424076) (lf 133056209371298) (lf 133056209371298)) (node (lf 3260709) (lf 909811792090791962) (lf 3260709) (lf 3260709))) (node (node (lf 87421577519247) (lf 119860995842138) (lf 87421577519247) (lf 87421577519247)) (node (lf 14027399305) (lf 1318932) (lf 14027399305) (lf 14027399305)) (node (lf 16175177937) (lf 78070828908558) (lf 16175177937) (lf 16175177937)) (node (lf 3293523) (lf 557094) (lf 3293523) (lf 3293523))) (node (node (lf 104465417232526) (lf 7896017195049270280216) (lf 104465417232526) (lf 104465417232526)) (node (lf 1712273) (lf 141303082745906) (lf 1712273) (lf 1712273)) (node (lf 69827377979499) (lf 16375513108) (lf 69827377979499) (lf 69827377979499)) (node (lf 3539327) (lf 130857722298476) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 22541666230281) (lf 981891930814890000) (lf 1107994367903711282) (lf 22541666230281)) (node (lf 11879686289) (lf 9371657643955939688476) (lf 11879686289) (lf 11879686289)) (node (lf 65426915254343) (lf 141304022384722) (lf 65426915254343) (lf 65426915254343)) (node (lf 1144052860663513274) (lf 111056177938452) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 82209907429036952849072140) (lf 1080953531370700830) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1531963) (lf 981901277603250206) (lf 1531963) (lf 1531963)) (node (lf 6241755165) (lf 1098953083654127624) (lf 6241755165) (lf 6241755165)) (node (lf 3514795) (lf 8781541974282720559126) (lf 3514795) (lf 3514795))) (node (node (lf 32437673615371) (lf 1135014320561684532) (lf 32437673615371) (lf 32437673615371)) (node (lf 1564861) (lf 9298239989218691383372) (lf 1564861) (lf 1564861)) (node (lf 8255266891) (lf 909805195020632078) (lf 8255266891) (lf 8255266891)) (node (lf 3195187) (lf 409636) (lf 3195187) (lf 3195187))) (node (node (lf 1319057) (lf 1144034163059310682) (lf 1319057) (lf 1319057)) (node (lf 59929625468997) (lf 10805084196) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104664461493) (lf 8781713106670514438158) (lf 139104664461493) (lf 139104664461493)) (node (lf 3178861) (lf 111056177938470) (lf 3178861) (lf 3178861)))) (node (node (node (lf 900812294652502148) (lf 900803493190197272) (lf 111056177938500) (lf 900812294652502148)) (node (lf 64324987412517) (lf 7379535384781250838556) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108007568621101254) (lf 639585919380340744) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 139105067180221) (lf 82466727821334) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 29139004497941) (lf 1134999476013858856) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094124077) (lf 9297969755648862617644) (lf 4094124077) (lf 4094124077)) (node (lf 2089183) (lf 1107962482066096140) (lf 2089183) (lf 2089183)) (node (lf 3522833) (lf 1071941381091786778) (lf 3522833) (lf 3522833))) (node (node (lf 1286173) (lf 900822190994817082) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 88519813005320) (lf 565315) (lf 565315)) (node (lf 139104127393965) (lf 78067876003854) (lf 139104127393965) (lf 139104127393965)) (node (lf 3506497) (lf 108856349327396) (lf 3506497) (lf 3506497))) (node (node (lf 26940786663461) (lf 6862900443329807499280) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027382927) (lf 409633) (lf 14027382927) (lf 14027382927)) (node (lf 1684415537855774774) (lf 84666958954516) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 3252619) (lf 16509747250) (lf 3252619) (lf 3252619)))) (node (node (node (lf 24740957921293) (lf 810737553593761820) (lf 1107996566927065162) (lf 24740957921293)) (node (lf 65424633258007) (lf 8855419025868775440412) (lf 65424633258007) (lf 65424633258007)) (node (lf 14564368585) (lf 9076473698983914684424) (lf 14564368585) (lf 14564368585)) (node (lf 140204578889919) (lf 1071939182068547606) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 118208171548823) (lf 810743601377476654) (lf 118208171548823) (lf 118208171548823)) (node (lf 12684992669) (lf 7896026217641687826484) (lf 12684992669) (lf 12684992669)) (node (lf 2105561) (lf 909804095509151756) (lf 2105561) (lf 2105561)) (node (lf 3277083) (lf 10335436826) (lf 3277083) (lf 3277083))) (node (node (lf 1302559) (lf 116561924087884) (lf 1302559) (lf 1302559)) (node (lf 117661167575234) (lf 1157559254048997388) (lf 117661167575234) (lf 117661167575234)) (node (lf 17114718383) (lf 9530015758) (lf 17114718383) (lf 17114718383)) (node (lf 3162443) (lf 1107996566926999588) (lf 3162443) (lf 3162443))) (node (node (lf 129754989985965) (lf 7526974227183351070744) (lf 129754989985965) (lf 129754989985965)) (node (lf 1071978771065127054) (lf 15839010924) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 13872528070710259286072) (lf 111055640772628) (lf 13872528070710259286072) (lf 13872528070710259286072)) (node (lf 3391869) (lf 137452242026566) (lf 3391869) (lf 3391869)))) (node (node (node (lf 918828892453707908) (lf 774708756708950046) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3825639449) (lf 7896017198347805163550) (lf 3825639449) (lf 3825639449)) (node (lf 67626072694811) (lf 74771354402824) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105593) (lf 909809593067388950) (lf 2105593) (lf 2105593))) (node (node (lf 101715094462601) (lf 1135014320159031342) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819325103) (lf 9298077849736501100602) (lf 12819325103) (lf 12819325103)) (node (lf 16711983305) (lf 1098955282677383180) (lf 16711983305) (lf 16711983305)) (node (lf 3211559) (lf 1098962979258925082) (lf 3211559) (lf 3211559))) (node (node (lf 122606218076303) (lf 136353670258808) (lf 122606218076303) (lf 122606218076303)) (node (lf 58829979623499) (lf 141300800765972) (lf 58829979623499) (lf 58829979623499)) (node (lf 9445818464107209818288) (lf 909805195021025294) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3539287) (lf 15838576678) (lf 3539287) (lf 3539287))) (node (node (lf 130854635823246) (lf 8855355973274968883224) (lf 130854635823246) (lf 130854635823246)) (node (lf 16174948553) (lf 111061479538756) (lf 16174948553) (lf 16174948553)) (node (lf 68727731871803) (lf 108856349179924) (lf 68727731871803) (lf 68727731871803)) (node (lf 734172510832263184) (lf 134156391448686) (lf 734172510832263184) (lf 734172510832263184))))) (node (node (node (node (lf 1188972293469110281) (lf 1144003925214478352) (lf 129749620506674) (lf 1188972293469110281)) (node (lf 16174686353) (lf 8043537106642709839900) (lf 16174686353) (lf 16174686353)) (node (lf 47834326425623) (lf 1157562559026380908) (lf 47834326425623) (lf 47834326425623)) (node (lf 2072701) (lf 134148203888660) (lf 2072701) (lf 2072701))) (node (node (lf 114908697059469) (lf 774711505823563816) (lf 114908697059469) (lf 114908697059469)) (node (lf 67623924949019) (lf 9298140884738121613342) (lf 67623924949019) (lf 67623924949019)) (node (lf 8523604059) (lf 9003083039456151584776) (lf 8523604059) (lf 8523604059)) (node (lf 3326217) (lf 1071939182068908054) (lf 3326217) (lf 3326217))) (node (node (lf 10404369013426501148682) (lf 900819991971561526) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 2105535) (lf 9372081008709192351820) (lf 2105535) (lf 2105535)) (node (lf 59930564993069) (lf 1107963581577723918) (lf 59930564993069) (lf 59930564993069)) (node (lf 3359031) (lf 671780) (lf 3359031) (lf 3359031))) (node (node (lf 417827) (lf 1135039058432458864) (lf 417827) (lf 417827)) (node (lf 130306155323595) (lf 130852689133604) (lf 130306155323595) (lf 130306155323595)) (node (lf 9298276040563618382004) (lf 10066509844) (lf 9298276040563618382004) (lf 9298276040563618382004)) (node (lf 3342703) (lf 135247849734182) (lf 3342703) (lf 3342703)))) (node (node (node (lf 5033271307) (lf 981891931351760920) (lf 1126035154961088580) (lf 5033271307)) (node (lf 134153036562613) (lf 8043618171436002656284) (lf 134153036562613) (lf 134153036562613)) (node (lf 1108007568553853078) (lf 74769340989448) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153060609606975676) (lf 82468875304982) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 151736094523413) (lf 819749701120606252) (lf 151736094523413) (lf 151736094523413)) (node (lf 4094074909) (lf 9298077842039919706156) (lf 4094074909) (lf 4094074909)) (node (lf 778329) (lf 675616915422625804) (lf 778329) (lf 778329)) (node (lf 3326229) (lf 10335076378) (lf 3326229) (lf 3326229))) (node (node (lf 33537051025421) (lf 981886984287633466) (lf 33537051025421) (lf 33537051025421)) (node (lf 1630403) (lf 88519813398536) (lf 1630403) (lf 1630403)) (node (lf 1135037413527748780) (lf 909805195020763150) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3195205) (lf 130849266237476) (lf 3195205) (lf 3195205))) (node (node (lf 10920724719606218129416) (lf 7527046280379342618640) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 13624729743) (lf 1318980) (lf 13624729743) (lf 13624729743)) (node (lf 140204444672215) (lf 2550431764) (lf 140204444672215) (lf 140204444672215)) (node (lf 3408249) (lf 671812) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9887797121270329483274) (lf 878304192388087836) (lf 1099009158747635794) (lf 9887797121270329483274)) (node (lf 135802505322647) (lf 6862945487022662680606) (lf 135802505322647) (lf 135802505322647)) (node (lf 14564270233) (lf 9076491713382424199176) (lf 14564270233) (lf 14564270233)) (node (lf 140204310257855) (lf 10066739222) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 118209782210711) (lf 900815593925050414) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564735) (lf 954875283268796468) (lf 1564735) (lf 1564735)) (node (lf 1153043564894748832) (lf 9395650572) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3359007) (lf 135250265948186) (lf 3359007) (lf 3359007))) (node (node (lf 34636696870927) (lf 1080976071694614604) (lf 34636696870927) (lf 34636696870927)) (node (lf 40136939708425) (lf 10805690382) (lf 40136939708425) (lf 40136939708425)) (node (lf 111225898279995991998988336) (lf 129751902421006) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3342667) (lf 134148203888676) (lf 3342667) (lf 3342667))) (node (node (lf 1433647) (lf 7379409281792660979736) (lf 1433647) (lf 1433647)) (node (lf 7583965261) (lf 17248977012) (lf 7583965261) (lf 7583965261)) (node (lf 16712130777) (lf 135247849373716) (lf 16712130777) (lf 16712130777)) (node (lf 3506557) (lf 134153975529546) (lf 3506557) (lf 3506557)))) (node (node (node (lf 25840603766799) (lf 819744752982736926) (lf 25840603766799) (lf 25840603766799)) (node (lf 8120639513) (lf 7379535385880762466334) (lf 8120639513) (lf 8120639513)) (node (lf 122610245001371) (lf 9127362568) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195139) (lf 1107967979624480790) (lf 3195139) (lf 3195139))) (node (node (lf 828750302635278472) (lf 837768497676632116) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12819292319) (lf 9150566947541339553850) (lf 12819292319) (lf 12819292319)) (node (lf 16174882985) (lf 76971317428236) (lf 16174882985) (lf 16174882985)) (node (lf 3326247) (lf 891797394118197274) (lf 3326247) (lf 3326247))) (node (node (lf 8191075032088930599054) (lf 139652205142142) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12175328519691929477186) (lf 137449758998548) (lf 12175328519691929477186) (lf 12175328519691929477186)) (node (lf 2007157) (lf 1098956382189158414) (lf 2007157) (lf 2007157)) (node (lf 3408225) (lf 16778215462) (lf 3408225) (lf 3408225))) (node (node (lf 3288719377) (lf 6420178592157042720796) (lf 3288719377) (lf 3288719377)) (node (lf 185823237136450) (lf 141303619682372) (lf 185823237136450) (lf 185823237136450)) (node (lf 67627146502203) (lf 134148203626516) (lf 67627146502203) (lf 67627146502203)) (node (lf 783715955024183312) (lf 137455329034356) (lf 783715955024183312) (lf 783715955024183312)))))))
set_option maxRecDepth 524288 in
private def p37297 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aaa369c0f506ca1d5436951638032081402b913a8b1316242ca84eea2c319c41048562a2bf085c056515d895a199a8adc4b3086d45661fd821f015d455e16d8640a1eb0fa487a45618ce215828aac3f90159454e33a828d0b2217aa0aac19302a94546163862ea29f03641429148a29b114425883eb09bd452e27d84fd00692e762658b9d02d9052e0c78059092e052a6fbc237047637da359c27f089a132c35980f0a29311540814b218afa185a37fc6ff03611ade35b87558e761d52576c6750ce62bb426b840f1641451e3d486b58f0e1ad28a2c20b07ce025a576c6750ce645148968aeca28b08ac2cf511d838e01da5fdc579177713cc2774b8d8932447452e86309607063413f844d01e244d42ec4a5d8fbe1b763c386dc948f15e42774a1796062974523811b142d2c0e8a28a8f021e2c0a1a1c19b06851ba65c68be7053e2eea34cc6990dd12d565aa839117f543468688562a28b04540868aa0a287062c07a86d9028d4506193831f055544fe16384990c5a44642ea4b7d84f2062c22680b701e12ca60c68499016e4472381c7a70e052c7e0c68b1e964f0c5407987330d9b1f0c366433389b60ccc198808b015d2bae33c86730cea2ca433b8b27065a0c9c11e8aeb0b02167c5be513d8e660c523c2c785062944068808314a277063407a809b22731b343e186b08e3f1f9438f513789ae0ccc1968011020d44d63e386d18f0e1b42894c0d921b94476163814a9823160488e4c018cf219dc0da850a97df132c04b86950f052e7636f877c96f7132c359c6cd0f861e0234ac6950d651b7e3f286de963f03d436c814a963b16dc38b87b58f9a1ed258cc29f211d2b8e600838f18212b0658e86730cf22c6433a8b1f15c6148c8948ac095c72c745f78b9d0ce644b4571823516f544ce1a49117034d44c634c86b6869b0d34839d07309c1167e33b867509ae101c2cf512f8e7a0d223c5c78b09c141ae270906b07052c7658e8bdf0cf219d427a8538a25b0cb4193823c963b19dc3398b1d0cea2c7c19683270afe16041238ae28db31b643ec86ca8f4b1a543d2512b80220772894c331064e075a3a8c7c50b4b1e9c3a8459f8b4a138c2cf512789e2140a892c011001d1c1e34c8706a24702cc0075121a1021d2288fc20b07ce158a88ec2c10c61446e16384990bb218c488cc7bf0faf1f643eb434386861d1c37981a8a22f1bc43a2c77b0e89445634c86d2804f009c00751138b022df65d18b7d046a2fc2888c3450e7b138439e910f8f961e2a886c33b00860e0a885c6750a711db6201868780061db43ce86868e9705bc097469b8f961a6a37fc6ff0e960d42884c23b0351441e33984b709bd441610a81c4944f441415d82b7144d441651082c51489440e18a85d722031a4c39950ff87e20dca0a8c19302a143ee26590fb0c9943f6265865121f71f8c3be50f983260b3417a8334a1ef0ca418c81ee99a715ec2774b5184ae09646694b4f969e2d4419a50f587120f42398c731062943b68768314a1e70cfc00750f184a6377a871c57d0b911f0634c87888d271a4c3e04143a1c6050a3c2c7310e131f6438446978d2e1e1426550ef899a0f423b2c7870ec943b639787e38fca1f8a875c389090d1b063e686c09eb33d8c23a8f588dab047c3b587b70da92e9e5d38ba9066943a62be84eea1cf0b4411f50e589e213ba07fc19501fd05f60c8817ca1c71b7418a86970e6d43865dd8bb906692ec65d68bb10669437e17a82a8820b065422f8104a1bb065408250db8eb21daa37cc6f921b31edc35550d78ca61742390c7e50e4119463358650a1ab1f6436c50d38ce21584868c3150f4a1e9c39a50cf8f6e1f3a3b9c7e50ee51a363b785870d1a1ec23cbc7cb0f2d433637b81ae8f1b1e3427046fb8df61b0e3ce86c2955f19d45578acea19700441d647198e320d3a3a6c77b0e991bd684d86f48d231a4437f50c98dfe0d4c3a5c6910e9d1a0634083390e960d4a853c33d21851aa63e686a88367067485381b28e331d343bd86fc8d131c6434490c78d0e000a862c33d083a430e1a9840321831d2c3e687688eb31edc3ac50bf869219f639e867d0cf719ec00150bd8e7a1f2c38a50a1833a4282379c6910de5100619e8400a17742043b3507b800641ec0d446b98f961ae2855c19d215542e612a841d215d42de3bd876e8f231e4427050b589c210043c8c79121671e743b646f789c21bdc3e6878ca1630aa430b50af867a100c11490ad8ede1dec38d50ab83ca06ca845d08b0c2d42a60ce8255211f13848478228a14f1bdc34087170451429609c80bea14741a438b50a184aa08a284fc79109c1427638a909b8f961baa84cd095211e138284bc23d0b39425611b8226a0d741ac3ac5093847242462708227211f1e44846c79d0e311a0e3db868295a342141c34aaf8cf219d45688aaea1170c9c18f82a88ebb1dec3ae508986760e3c1c24685870a1d6434290878d06000a842d06f0eb1420e3ab90818f961cf283fc33b09c12b4633c86750a4a149c568507583662ac683a86f6955f2ac42908aaea0fb13843c9868b8d1a1a2c001507b8dd61f2c33d50798272018283bc3530e9641d6340867f8cfe000a839c78d20e31f343a5506f8d0a41b63c784e0a0d71edc3c750698f9a1bda833c19d176141962868bd8a0c706740d94225833e08921fec33d07f9) (ReplayFast.packedGroup 6 0x483e8568400a41b0694905c6ed20d206c2904c7a50fd5481e20f87cca40b42041a28bc2a24344841a75203869e46ec3a452018aae199a5b1c30303052d865b08b6309bd152e322854aa3ff0d6428351fd85fa47ee14282628b6b174c2da51f9a16e0ff28fbc41d06a547d625b83cea3e718b48f8c7d70e6147be12a81b0a3db0be415451eb849243328f4c2590361479e16482a8a3cb095c11451e38af6166430d51e184aa08928efc45b0205477610c8576a3b7189c2488738a35f10848d750eda1da193a8ecc7590709475e19d867d160547562328400a32310848c851d387fe47461ac841106ad473e2088352a17b42f411351cd8c3a18541678642a397004401b51c9850e17aa8e2d1c500e1471e1a28269a22e0692133c2690632099a20bc35d082e0d428e2c2d703ad470e08d8084a383095c86651bf84aa313a8dec5070a060a442f551bba1020d128dcc3ff0ed61d641c151b78cfa0d123aac3830eb21d528dac3ed0aed46ce097819309bd2eee2bd8bbaa363095c8cf51af84b2033a353c6a70e8d1f2e1ab83590f9546b60dd81a4a0e741cc1a951ab84b2418a8d4c6e70629469e36180cca34b1a4c3f451a38dce1ca2835c33b071e41aa8d0c4530bd51ede85987b6a33f08dc112519d84c6466e14280e2a33306ec3555197813a00d28cad183230d1f663ec84e0a32743041ff519184ae45d28c7c68b231b1c6c112518b82de023a8c4c7a50ac1460e1529182a30f15ec30e861b0cb218d419a5185847208928c1c2a70669460630384eea2ff0b6c0aa47bf8f7e1f5c316405f8122017a8bec22b044d45ee23a835708220e1c86d87b6a2f342dc3785177846a446a8bac23922c70ffc8a8d0ad044944fe11b911b844a42e684e81a8a1271ed42da50838d2e1fb2608c7110d1d2e3619e800296070e3c1a447d9a16e0ffa3e6c3ff21760d223e5c3830f87420c1a247b788ea0ff23d7c55f0f5b1e943be46d388961b4a0a1c18b02851e9e0cf90928f3b0f948b147938cda44fa359c18d0d651e260c58b8c8f0f19b488d4783833a42e23bdc66f16051d4e33691508e7719bc6084349866e0d222ecc66f0bb1175e33785d68293062c0a441478316051a0a2c18b02891936335864c8c9f19ac327464b8cd6192a04ac18f01290d1e19b8346868b0cdc1a245d58cde1752315c66d0c5506960cd81a486a30ce41a841a78336069a0d1c19b0345026e0c7809a812f063c04b455d8ce215722b1c6710ac503d60c680f481e3063407840f3831a03ca316c66d0c5918c633686308c5319b4314462f8cda18ba1c1c33b07050e1619d838487030cec1c0437f86760dfa1c3c33b070d157e338855e8e571cec395470d8e761c32396c7870ea51b9e3c386e680071cb4001471d8e5a1c72363c72d0d8d1afe39686be8d4f1cb4353469f8e5a1a7a362c77b0d891af63bd86bc8d4b1dec35240478f4e011a3b1c7a70ec51c463d387108e171e9c38547758f861dd23bcc7d90ef11d863ec87608e471f6439147818f3a1eba36bc79d0dad1aee3ce86ba8d471edc351469d8f9a1a723bfc7cb0f5913863c984e089971e24265477d8f06132a39bc78109951cd63bf84ca8d431df426543158e6e0c52347c7350629011e350804680071a3c00143ff867a0ffa0b3c18902cd05a60c4816882d706240b541658312059204cc18f013142560cf9094844f067c11341b1833a06c20d6c19d035906be0ce81ae86a70ce41a9416d831205b2606c513181945861f19160a1eb12ac87a515d8ce645728abc67522ad457e0cb915ea2ab065c8aa5149832a45228a2c18f2289447e338911ea213066c88450ff88ae43fa8acc2892209439e14490e68163065c05840ab832e02aa057c197015d02b60cb80ac829f064c0a741538326054a0c2c191030906060c881808aef19e42bb4357867e0d5a083c195020d04060ca810082070654081438b86820e2a321c6750c85199e33986668bd719dc2f5417f832205fa0c1c1910305199633986648cc719cc33146618ce61982320c6750c8118fe33a863e8c7b19d431e463b8cea18ea8a7c19722b11cce0ca914e8e0306f418a87330f861c023e0c61f0c351ce618a84cb0f821ce2397c72f062945ce18a873b0e7145c604e8072a18702cc0b78134a11f145c2878fda981b14347fa43d98672107484743d383ca3dc20fbc3d9099e0f4a0f9c1f3063607da3f2c5150a1a303237fc3390dfd1c3e3f2870e8dff067437f50af833e42ba847c47321851dbe0cf86770ce6172c12484e10f26423c3bd8af70edd181628986470c092c8633a8673164130662878513183145ae0cf916aa2df0044891516d8cea19cc241857d0c2945ae11b81a2a2d319dc33985cb0b92092420887ce8dd7066c375468380821a0a3dcc79d0f7106a60cd81a8a2cb45945f15167890618528b2cbd5083a2f1a887c62115d908a60cf8228869f0ce41a74bf586720cdc5fa46eb8352138488786eaa267066c89950c989a21212837c50d213d1f3e19c90c920c51c6619c871920c51e6e3db879a8c0b181483787cea19b067c8474b19833e2c6283fc0b302de03a283bc33920ed100e3c884028edf1dbc20146f78dee06c23ccc7cd0f311e563ca84e095ef17f42fb8aec958b19d45608af70be22bd23c7cab90be62b123aac78f20fd1aae0ce90cc8d07056404280030d06)) (q (ReplayFast.packedGroup 6 0x2912567c03b0d150d0e885834317b12b365658acd0be22b22563c67315ee17cc5634ac586922b063a287b0957f161c2008abda16e1ec23cbc1a922f210021a1c34309ae19e4339925486872f9c55e8abf0c4217c457587970a460ccc33c86770cea2f7c2ce850304560d645e1833706862e5255fcbe7157a2bdc33c8675064e0c7c5768abf0a8e492a55fc54115da485419986790cee140c33986770b920cc41968327063e2ec48b48355178d2af62a08be70cee19cc198832d064e0c7c55e862115da485487085c9157e10440cf8be70a1e138485b83fd17a92afe19e8bd4957b0c9c19986770cea0cb484b8bde955f0d1c556d117034d2aae1de84d68b3f0cdc83e44d7a49e135c2039249179e19e433a912d0b3e2aac1c78b7317fe2fac11c8ae70a422ba2555c6770cea2c34585911315bd2a5625382f321f529a6179864e8e7b1cf41a44a65867e13ba527c7e30c9d27e65278a93021a2bd24fbc9fd14d2045453249cf89d618540958616939b027401949bf86f241f24b3c149228a1b6e34a86da8e7b066c39e496384fe11342eb85610f4a1f1237bc19d0ded1f9619d90b48f870e3c3e183848edf094c112466982a201c226dc3370f291346580810d14b50cce3b78333179d0eae020923486670eac5e184db0ede442c1d387e517b219e433984d10ab20cc419381d70cd2004489b8333167a258c4b3852313ee273400c8017160e13e455549678ce619e426885590666136c3b7910b074e19d44fc89cf0032005c58384f91559258e59e83270662442c0eb89bf13d2006400b92408cd3136c3b7910b07560e9c3f2866917aa2f9c8a090c908e619d45608b130be62b123f2d10b248e2f62334c4e30cea19cc30a86170cd204a403b43aba4922d341c9831f0ce6138c1d58327065a0cc433a90e10c2a067c924851108ca0cec84246698ce619d4271908a875719a48858327066207743b784db075619dc33a832d063e258c3f28c1f174e2d64288803f039a0e0c55f8abd17e61d5a3f2d10b064e0cc40ee92510ede442c26d83ab0cea1f9455f49639846145c88584f318362e8c5ff8b57007e07341c18757213642040d2834506b230023f2c62117b119a6198832d064e0c7c3348393169e0e3c334d10b16a913463b784d1179d156e008917089a32f6c92484f317862f7c1c783270662442c0eb84db0ede0e9c19d84d1036a19dc33a855b157e2af43348b948ab7136c3b7910b074e2b04193833103ae0c7c2ad85470a4607c455746b78d6e0d922adc4db0ede442c1d384f3065a0c9c123855a8cd31604899455b8cf219dc33a8b17162a1604570452988ea1002268d24909a2491c9248ae309a214945ed910b0ede1f945cc819b09e62fe460783370f2a1bcc8848b7689a32f6c587910b0ede1f9433c86770cea136c2688b990336142c1d38bf906b2259c88844d197b62c3c5768ae30a8e49242ad916d0ede138c33b86750ce619a426d84d106762c8c5d48acf155a2c6c4b183d506aa023413e85c916222a542d48445094606241798ba50bae1ef43e487e322e619340e58528964719e433b850a95c745b427186790cee19cc57185c906aa142a571cb0f22da492433c867517522c5c33a86770cf22c94576876f15c6142c2d4835516452ea63b7924e961f45b49248bdb0ede138c88586790cee136c1d38c210a162ea45758c05248e2c541aa8b0f0b522f8a602c6770ce630125d4c35909c619dc3398ba9180b0d542e44ba98a42136c3b7910b074e2b043f2925f240a301491b8ba8a40b138c33a86730c2a11941bf92050ead497e19d910b0ede1f9432385f1174a2b8c0cd90848eb31d640228386a10b42141bf525d8d261cda91bc337246d45b63b784db09a20f3a8b3c359068d443e84f90b1a11a0892610cbcf0edf19e4339876f22da15623b7c76f17b5305e19e84010ece42cc840909f0a3e0d225f9c58124b509a613483468edf2f545f992490a1a138c33b867306620cb4193831f067a1dbc5f985ed0a82443a3b7c5c908221dbc870479795d6148457645298a1a1e2c3cb852909e618846104bf389c619cc33a8bf30c2a2f9a5f9c4e30cea19cc2688327063e2fcc858848897e71194924850d22ce305c5f9833d033e42d2611c4f31845459e27186750ce6459a92dd09b03514966032808ea4af18845ef5255a2da15645ed5253950a29ec06389dc951f17c4547510fa2162f642798be7242a443c5ef4b09806213e40194b078cf219d4583852316110d362d4834ca4a32f645ca81cd1699493e88584db074d49360aa812ca4970aac582524583fe4912924d10b17b1491e1c78bc2a48b05ac04c86950dc9449e0818032a217442c1ac86790cee449a921c23b034d442e885838d09e219e433b8505036a19d429d81c7178649068e38b94a21719e4278910aa47f483c113523d8dea06ba91dc4f509dd48e61a78bc6a42b48545ed5237833648828c9d19306a545b6198831f03e20f140f74b21864e0c7c590916d055148d60ac8084a467445c0d452318e9a0d3a917c1b5038e0692916c38d068948ae20883fea45307940d7522780821a2a912d0b70e8a0ff4911d1d1068d488639e8346a43f1f5c39a521da23e451c8a2521b833e138290cc47307f9485e1c4848480bf00ec02f521597ce191c5f152138de21d141a45211811e0f522a1c54309c1) (q (ReplayFast.packedGroup 6 0x14742c34b3585a208f258bc57924752c4e16c820d03a92aa62be861c954b0fa41c54aa38af618cc30d4a6fa18e1aec84680bf14c3045411343878ebe0e1a50ec1d911891d2e002874a94372c5c1a349eb8976198a4f2c59b051a168a4e4c6bb0ddd1cf619b873c8f2f12ac1c546f5867a42d20b5c2e50546468c0b5402388ca134c5e98023090e27240cb819103261e5c0378005025a0a5c5c88bb90dea2dba3cbc1c716262e443cb8b6e9383001403849bd839a0692011c19703220cbc18e80230db70f14134c1f1011d008e134834b071213640cb819309ba2ecc038801100450dce86083fc80470dcc01186db177d1e5e11a879684d30cac192832f063a2f141348bb08deb08d491f426987120efc1de8bb3065e0c740fa84d90656065c0c9807500e2071c00881c5080e09a44de8b5b16d62cdc0dd91ad0dea48a24dec197032a26f45ae8b3903ca2a8c4f58017138126f60cb89e5137a27040dd81e5166927960c88193032a29bc0dd8a1d13ca29845518b9f1552286a537c191166a2a9403d8a6e973f06544f28aa300322a92134c4d9080e065c0ca8bfd173e2d040dd89bd13ca0064134404b852e089a011c04b004541b620385a297672d2c01d8b5e972f107c12991749493144c84f49c786b2013e0da85088097065c0c9804f138e012c5244b618376471a59fd0b9044d27d611a909093cf08d411349df979601145c549d58bb616724e4cb4b106f00fc5e546db86be2cea011c197004626bc4e4469b8d9a44f218fc4a705e605aa011c02316dd014e163862c80472efc5c88b4b00222cec0ca819100a6277c0c989d516960c7c085807b068e1cfc3a3869d0d7e008c05e8207057e06844f3806b13ea125c1f081490db6025a18fc0110d36065441b8b25063d1a6e0ca8837164a2cfc5cb867b0d36008c0dd8bb2943713642698197032213740ef807f16c1014e50d8b4b0022014a5b0c08f16c12a960cb819103be01f40478b3494372d2c0088a1b002e2cea50dcaa50656064c1978aa91435419e0618b80954b0cac0c9832f1672005c5528a1b838a286a552cb39002e0cac19780b720ce0714552506786560c9411e50658d1208a2554c0b7155d26be26c840680a71364195832f17662cfc5cb81c50376101c554404f832e064c0278053135d2f1e1f78bc683b711dc1fe41d983b20c8c0ed4c23806e00c422883f90561308610583e70ac1307e19f83410aa20fb41e74c1b89d213942cd85a105aa0a24157443f84fe11340799139013110ee21f84cd0875306619f834109620f4426a8436981f0cfc2288436980b0cfc1a083eb07a130060cd81a70de2426c3a2868b0f160dec1a24bff84fe17525fcc4bb03092fd623b840097e7115c227835697e30ffc5f5d0bb068d2f9e18084b30b8e199a5f1c41f07fd2f7e35f874697b70c1c25d818297b30d7c9014bd58b0239f25e7c6410b452f1e108808b01592f0e1828b76975318742bd8642974f0c043314ba5896a2d8a34fc6bf017d008634f80208e4f10d4072470b8e161c9a5d1c3e907a92e660cd819f1e2d2e5625b86648d3f1a7c3a34b77896e48025b9c47316b30e1c86d83fc96af0b34094815096ab0bfc06f8b4f896a06125a6c21505960aba59ec6bf0ee12c960cf8bb896470d541e84b21962e0d2258dc38d06912c5e85d8400962b107c8534b1386560c94197831d21c12c46155812c961f12d40bf4b0b819e0d4c363874e960f12c41584b058ca6172257bc0eb04920392568c33b15a12bd604e80110ab62bb60388aeb85ae0542573c08b0ab116f68e485bd21c92b8e2e191c88993130c26384c90be60b9c8f94acb816e111c0784ac785c209b43984abb8e12073a555c49900ba149c0a48a5d0c5d267625983010b8e198a3cdc2d90a6e19023c8c4610526041a374c21f016119f6228845f01c919e6230810289f313e427746778c8219d65dd86428ce7162c277454d89ce14122a1c07700e2085c05744df8aca14f2013c0272329100e0139186866b009c8d94333804e460a198c02722990cb601390f88563009c26f42af804e0cd2122c2af062e0ac2121c2450642090a193c01101f2273218fc67d068d009e013910b0cea19cc198832d064e0c7c5ea833d06662f8c870840308ca186414b8543178e2aac5ed906521522ec22a1cbd506662f8c26bc41d2325100e5ea8333080645948538bc68807442c5ea9067067a2aac5ed906521690cce26b8b21004f442c5ec90670666135c01383bd17e90cce5f3850f066619e433b850306b21e3483884d7004e0ef491c4027a0ce2f5419e8be72216306427090b72492009c5758aed0a460c9c18f82ab17aa2f9c88586730662075c2008abb08ca2b1a1a1c6f3034d009e8858bd920ce2f5419e8be7221630643c88bd5068648542bc8be7004e100c3108bf10be217cc19e910b183219dc33983fd082247ac2e74027a0ce2f6c5ea833d17ce1ba4565802715ee15342a146e9868648542bc925717cd153620891f88807100c5ed8bd5067a2f9c8858c190cf219d44ce906d0f361532201c02708222b2c5f38af717b62f5419e910b183219e433a8547133a100a013d2150ce619dc2e784d706862b2c374831f09d60d04199867906620cb4282850304c202cc01381c495972f6c193831f055619e433a8331160a151c0f88aca95c3134454f4adf821e) (ReplayFast.packedGroup 6 0x45cc103820b14c613fc54d5067832209ec2808a62946b136419581910fde1f8432685a70bd615fc2c78a34984b1364269832b063a16fc4d9d0850bd521ae0c88891112a064c17082e714fa295450b414b83220d340868891032e26ec44a82b913b2024c195818703260c940a58a63002e081c13d886b142e2ea454d867107ce1a6c1708a7d14aa2a744d9913b013602dc3588a790d2617642bf8246936706440c98325065e012402b81dd13ed1a6e13d8207002e0c5434d86b513652ea626e832f15f715442bb486b93b209ec0cb8191021a26ec10380170572061c26e832f0cd60b9c34d9173062a04e43f786b5013613041f3864f153615042bb414b83220d340868891032e26ec44a89d90126061c0c9832510d6052c186827104fe09dc53e8a9d14f213f454d83e714aa285c32485a70b862a64251864d0fda1a5c4f18a5b8b22190a324c1910326043444a889114aa285c0cb89bb07ce0ae426c818722a647244f18a9f0c3215fc612862d0fba1f7c3d286970c92308252ac4d909a60c742e090852391052e1a6810d0322024c0c9814b05c60b841738a7114fa285c8708a5514b30cac18e826294ab194c5f24a4b89ba0cbc2a9857682970d340868197032226ec26e832f029607fc1058a71153615542bb4a358c5a2a7a0a5c34d021a06440a58a7913b2065c4dd818710d60ae489e86cd062a1ad45128a9109fe2a6c8b987e1064a28d43218599152d052e0c3834d021a21ac15c913d0d9a276405b814b01e928d61a6810d012606440c98325065e278c54f87531457148c0eb89f6944b00641f28a0f81ea26ce09c809a90d70644338866f153613f454e414b83220d340868891112a0c940a5866d0cee2a7a0a5c34d032204344498b2513b2065c4dd811100061d1c00c80b71122225415c809309b2061c18a86dd02962a5c1a28c03177610123bbc04907591a6e00b82070d3603d21a6c193069a1ddc52d47bd975219023bbc193064a1904321886b10d22eea2f7c4d3063a2fec842434d8322064c50782e5032e26cc4ec84dd0c3e0aec1a68a5904fe11342f786190eee08140ff820b144a28ac52b855323b91dde226827f0cda064c1958187064a45cc3e485d90afe16041208a308c4b15f430d45ef8326064404984d3063a30742f78663142e06440c98a0f094e19b40cb89b3030e1ddc52b820b07ce45cc39c87c90c4a17623bbc1910326283c253866d032e26cc0c384dd065e15dc2a0864f0fde45cc0ff8555145517be3368193032e26cc0498191030e13742d385d70f7a1f243f19173040a07fc1058a251456295c8ee85530a82192c50b434d8c3e27641a68619012630740c98197136606442f78a570a42148c4fc8a250c462d1c00c80171496140450f4623832e13740ca86230a02432c0184623832e0c941978195225600ca2f7c193032e26cc0ca84fd09f6287c238c039002e2d1a1a6c61f09b2134c195831d069a198c2f5857b0c350d360c88193141e27640ca85c10b7e28d407390668127134c0c88193063a06542f6834d0cc617bc2e085bf01ce024c23889d90c46043452a8a3501922e02311c191032a039c53e8a99018e2e02238c191032a039c19285ed0c822a1c5808afb15de03245c286210bb62e1a049c5ed09a60c7433185a70cca0c943208191030e0654235847708e230244e98adf0cda024c08790f924a62a1422387370eea10a2049c66d032206540738197030e064c50289ad146628f4061827105d6111c2148b850eee1dcc31191150e5e1a8404980f2981306440c991108bdf0d3419285ed0c8206440c985ef1812444608d81150bee2852604c5ed09a60c7433185a70cca065c0c990fb181243e408789ad07ce15445204c099812274a885c197032226dc1058a88a1f706440c98a8b021e290a56fc19103262b7a87cc197032226dc1f385511511274e0c88193032a274c08789dc981311c423581870f1d1f168a2813901e117be2f684d3063a0d3433185a70cca06440c985ef0f8a2b3652c810d15391f164ec85a704fe11342eb87c50f4a15040cb8191159a04344dd8c210aa22a6a566c541032e064c4d98c210aa2295a4f1c10d09322a7a4ecc191032606544f1810d13b11e3e337827f089a49742eb45ef8a82065c0ca89c513e62bfc13f844d0bae1f143d28c210aa22bf21a6c3250bda19040cb81910326137450b90c92182271487c834d040a082c0ff878f15fa2b342aa91dc869b064c51f83250bda19045808499058e064454384a705e606544f98197138a19ac0c390fb062a45cc3f787c90ca2442c57e834d15fe13ec57983e508961ce21a6c193147e0c942f68641160212642f78191150e129c0ca89f3032e27144a0866b164a061c2d4844d15f61a5c2ec83e50c422bcc1a683551811442e0c391730f56065c61089c4a1f7064454384a7032a27cc0cb89c50cd6061c13d827f154e2bfc27e8afd07ce14042b08af30f52112c34b50f9864a17b432081910326285c86490c109ba0cbc2a0857715fa151c56690e1865e0c740f850db8d2a1a3a864c191032617f42f98ae0a18306440c985f115bf2b7c54650bb883a0ffa85ccb5d0e9e0d3a85ac6870801422e2548438a10b2eec3314bfd81be12d40c04bb3815a472c0574b9f80da05525b5c04100052d760ce800296b70fac1ab4b398336442411d84e1166f)))) (q (q (ReplayFast.packedGroup 6 0x1ce43f1827104fe19345018a130b4e47222b0c1930296039c08d8191022a0c943218a1505761244238819713560d3450883e70ce2024c0c3832f09a21cd43eb8a2b0c5d13460c98191109a06544e88849088e11345068c251425132623881930296039c08d8197032204544d5834d14220f9c1058671109a06544e888490126061c2bf84d1142a124415d862d0fbe1a5c223844d141628345098593184a280450b8277099113460a580e7023604540c98191109a21242c48a0a88e3052c073811b0326064408a884d1092134c192831d093a127c5068a1708e2199c33285c509de186c3218595141511c60c9814b01ce045408d8191109a2124192847105760ad450a8a010c86165c339447181ce052c08d81150322064c24f8a170aae27fc1718541032a27444268849093a28346128a1304fe065c4d5834d14220f9c105818721a50d360a58191032613741978577069a127c2a88a16869b052c073811b022a11c41a68191032621344248675142a0aec248866d0126061c34b87df0c5a15fc0c8819309b2103c5054247848e2802238c191032a064c4e8844b089a281c27d8a12869b039c0c8814b023604540c9884d1092137419785770cea285415d866d0a82065c4d5819513a2024c0c384c107ca281c5d4855509f6285c4ff8a1305ce07fc13f90ec83bb144483e41ada22a44c450740e781ce06440a589d3035a43ec226827f0326281424988811106024c33a8adf058e19dc2bf858103ba29d20d6c4d10322039c44088830296064c1a68471035a127424f8a85184a285a268c19101ce22044418193064a19ac3368a17151a17bc32144718322039c44081931106052c4e9844708962a1453f8c25142e11c427d910b03222a241a68197136e0cbc18e850114be005c04d86b50f5215842a0854703e229b2238c191032e26dc0c98a0509ba012402c83ad15010d360c88197136e0f9c1f28a8909f629fa0d6c14b0322064c0738a050926065c4db89d3030e1a5c39a84cb0fbe43548989115035a2a2427e84fb14be29fc103827b144906b60a581910326039c502849313a6024c19284dd035a15fc3218adf0ea6148454081dd14ea1ddc59441dd86560c9412341ad8322064c502832500a62a34321815d8b1e2a0a073c32501ce1ef40cb81930296043c4d681ad14820f9c105819101ce285c335815d0942274c049818715be18642488c1d0a4614845108a3903ba43ec13f844d0e721a5c31387c70bb107760cb8193135a188c5a38019002e28dc2808a18835b06440c980e7142e19ac0ae81970296043c4d6885f10b612844e9809309ba0cbc0ca85770a8219d43278adf0c321fa43f78c1d0d2606b487d84fd09f611c450c41ad832e064c4d6818704fe11342ec862722e607fc2aa8a2881cf064c0a5810f09ba0cbc0738afb1481039e0c9814b021e217c42d89d301261364269832b03220c740ca81dd035a43ec52a8c251466039c0618b890ca626ca0d6c541032e064c08789ad07ce082c33884a113a6061c22681ad0d2e1ea42b041dd8296043c0ae84d3063a199c2d381dd21f606b40a589d3089a09fc0cb8193021e26b41f3820b0ce205742508187064a0cbc39c86970f8e17542bf864303ae289a0eec4d3063a199c0cb8193021e26b41f3820b0ce2217c42d84a113a606440c38325032a29546128a3301ce28f40618271170a111c2ed8643170e476c56f41ad8326217c42d83250922291451d85890c8505760cb81930296043c4d6885f10ba216c08c89d301262c940c8830f05e6057c0ad82ef05d6285c5148a331496295452090fb07ce10fc00b868b0dfa06b48708bb50ca629620a5c1910326052c543815d15fa077417982ef142e292c56441dd8326052c51f8191150e250c49f84dd065e057457e85770cea13441638541032a27cc0ee8aff04fe0d340cb89c50126061c5d48a17094e193c3f7917303fe155456446b3894e29a233bc7bf0bb119d6192867682bb06540a589f303ba2bfc226827f069a064c51f8197138a06445438187064a0cbc0b184d10c86057409e82c303ae2ae20aec93f12860644543819305e617bc50b413d82ba0f9c1058739062a04f40a086b50da245140ac80f082bb082c0ae41638416113413f82c70cea05760b1816102ba0c5435a86d10f8919d6163849907ce082c226827f0e72132c0af815b2262451409c86b283bb0d340a5893f128606544f98193147e065c4e28191150e024c26c832b030e0c940ee827b04e209dc5538aef15b613f452a8afd142e0f9c26386430bd6140426885a715e612642258a94898f164c57c434d829624fc4a18191150e024c0c983250cda2cc433a84d083bb052c8658a5b069a06544f98193147e065c4e28191150e024c0c38325065e0c5439886b5153a1f5c5799085154e005c57c84c70c86134427d84990ea62bf41f3852301362ae402481dca10b052c8658a5b069a4212865c93f12860644543819305e60bac50b8a5515dd296e0c9814b147e06445438325057e0b1c56d8a5b09a142160ca89f3032628fc0cb89c5030e0c5454e850115e52a7636886b508962892263c57f0b1e134424c862c869b065c4e2820704162a9c27e8afc8297024c0cb8191030e064c4ec834d021a0ae444a89bb1122052c25f84c70986111c225844d152e2a645488a9d10d6309450b8a3520ce) (ReplayFast.packedGroup 6 0x300a085c193021626bc528410b81ce024c28c8b25032e064408589d9021a26ec449813102b604f4186829d05c621ac346844d02be1efc4f187530fb61f74366869502c603d407981390d0602520b1c0e7021604340c8819713762764098815b027a0c340498519053a057c4f187bf0ea61f7c54e8a910fba1e9400b8a6309fe447c4e5415f81ce042c086813102b604f40c8819305ce285c1718a71032e26ec15c80930a32134c26e815f13960f9c0b189f70a6e2a4c02c8497087e1ea435a8765012e0e7403c83750aae0f5221fc197032226ec1f3832f063a165c0d1c54103e1058e1f38057039e1c243d1856282bf06440cb89bb032614ac2968a9300ea01645a5415b832e0644073810b021a26ec04981930ce219b44e58a9f0a5614b4549807500b22caa098c1970322039c085810d1376024c2698193063a08140ff820b13ee29c44e5852d026205062a9813f8cca18943334131832e0644073810b021a26ec10589cb0126064c10289f70a5a1efc30c813117c904f60c880e7021604344488895057227640c38193064a04f425f84c3088e11342258a99152e1a345488c2520ce285c8b98a350bda43242c7863e827b0644073810b021a224444a89d9012614640c9813d04e209fc13b8a7d0d1a29e452a8a17027e1efc4f1861921921d4c3ef87d50fc605042518a990b8626cc32489ca8283065c0c880e7021604344dd81870d2e0f9c32689cb0b4e26ca09fc4d9064a454c2c88aa90c7d04f60cb819101ce042c08689bb057227640498519030e064c3478731062a1d8c3d28a9d027a1a6c09f81410e72278c24b89f90a5628a44e5414181ce042c086819114c62a4404985190282157c27f89ca828312f403c819101ce042c0868891112a065c4dd80930a32134c0c984dd063a15041ea83d706ea0d5454c84a3142e1994333857d0c3614c45498059073904fe0c3810b05721cc409e91730fc21a3c3d28695032e0644073810d1376024c28c84d303260c740a08097097a015c02c89f713f214dc29787bf139618bc2cb85ed02621504332413d832e0644073810b021a26ec15c80930a32064c1f083e713f2272c29789f700ae2aea085c0e70126065c0c88187032606544a1893f150e27cc4e2810b027e068c263868d0cde11340ad84f51546287c50b82f3027a16f457e41418d1e1ce434a8141012d056e0ca89f3098e1a34226866f0346042c0cb89c503222a1c49f894301ce061c0c983250cea2bf40b1820b07ce04f458082f302be056c31f8a17087e181c00b8019154e13e4579467583222a1c49f894301ce024c2698193063a19d417982ef142e2b242a986650cce15f48724675832a27cc263868d089a068c09f810b032e271404981870b7b19bc28c87870bb22c043e4852d22e6081455c44c7834604fc0858197138a06544f980e7012614640c390cb098e2cbc5148afd09fa13ec5538039002e2d0a263c0e72196068c09f810b032e27140ca89f303222a1c49f8943012614640c3819309ea2a8c50f8a170cd6131c57e820b027a45cc26187e115f218c42c78b00898f06440c980e7012613d449f89431546287c5128a16834706544f9827f04ee1a3456d84c7032a27cc13f868d04e219d449f8943012613642de413f8afe13642078af88217039c0c88a870216065c4e2819513e6024c18882c3027e0afc1638ab915b62c042968afd1282005c0d18aa70afe439a4a0c197138a0f9c04985190b17026c35a87a90ac5068e56d8197138a06544f9893f12862504592801700322a9c579868b0de2068c27c858b174128ae31883e1243d28a610583e721a1287e269831d148e198a507c52b21811eb61f387ad223d1d861f080590c571cd43b0839c82bb0644073862b0c52043c0ae462981ce18ac0498aa30afe14640c8819310b6217c3e28a170c52163c51d46298322064c50282f30942065c4d689d3032a2b7c86084910c521f543ee87e30f4a193432785a70a82447c52084fd09f6283c50c462b81262a8c2bf80e70a32065c0c88193032a045408d89ab109221344e887c5142e17f424f82e7143e285415d862b0faa1f743f187a50c9a193c2d38541223e284427e84fb141e27ea50fc1910326163c50549cb8322064c52b810d153526ce0c8819301ce134c18e8663142e27640498197032a159427e84fb0072287c4d98017003a272a50fc1910326287c0868a62944b291c0cb89c5032a27cc049856509fa13ec5538a0f8072005c4d9cb47168a191c5a047c589a60c7458b86628d1b039c3468afe8f7f039c0c8819315c11ef6173864c8f5f428c0d84777a14a1ae433d472b821a28c2346c19103262b3233ac0e70322064c5778a7b021e28ca339c2551239189e11b868d07fd14c629891808c47186c30c857d16ed17be278856521ca16ec30385388b8b1cac3f045bb8aca15622cbc20b0abd165652e81488ac3082c1f387ae89ef191c2db44c987460e2a238c4f30bb6140a1a6c4f30bb614120a5c27f089a440a098c1310bee17cc5504131951e2a1a073c191032604c45c540938322064c0988b8b08e2064c0a580e70236065c0c8811513560d3450883e7041619c4426819513a2212404984d906560c942648643142a124415d8561142e0b9c2ca8447089611345068a07142617ac27b85bb09dd16560c881950326274426c81870d42)) (q (ReplayFast.packedGroup 6 0x5063e2863e807306440c980e702b6285c01c810b026204540ca811b13a211340cb89ab0cde024c28c84d3030e0c740af830b05c627fc0d6815d142a18bc3ef869707ce0504508415d812600e433780e7021604c408a811b032206540c989d1089a057c185815b142e0b8c4ff81ad02c61c341878197135614640c3832f063a05743be87a502c2282412389f70a5a28440d18560848f016c0e7416182ba14640c881930a56058450841ad8322064c424884d064a12442478a151412282c29885890c7d0586197831d0346157a0afc1910326039c0ad8a170072042c0988115032a046c4e8844d1092065c4d5884d0cde024c28c84d3063a057c3d5816113ee0adc1028163098a12442478a15141214ac508855f0a8214c433241638fc214640c881870326132c317815d142905860c98197032226ac0c3816109960f841f38a090a5e28420b0c1910326058a0afc03901ce042c0988115032206540c9811b13a209fc0cb89ab0cde024c0c3816113ee057c0b1c491091e285429b8a0882bf039c0c98191021604c408d8187007219bc08a8197135606544e8827f02c227dc0ad8a17089a212442680930a32134c18e815f142a14b42998a110ac215048c0866482c30adc102917282bf00e4073810b026204540c881950326046c4e8827f089a065c4d5866f012614640c382bb0c5e45cc3ef820b040a1a5c50889f707c214bc504415b8072039c0858131022a06440ca81930236274413f844d032e26ac33780930a32061c2fe849f05ce056c50a8491057618bc3ef87e10d2e45cc1f083e7040a2824508852f13ed056e09882e7021600e40738115032206540c9811b13a209fc0cb89ab0cde024c28c818702b6123c504852b0a6e28444fb82b71451056e04980e7021604c408a811b02ba0b9c24f85fd007206440ca819313a21134337818702b6281c35087e30c9a169c2d48a0d09b2134c1aa843682bb064c0cb819113560f841f38a090a5628420adc13105ce042c24f85fd0072039c08a8191032a064c08d89d104fe11340cb89ab0cde0cac0c3831d00320f9435084cb0fc6445432680f30b4e16ac0608265140504c601c866f0216039c0498519032e06440c3819313a6113413f815f0afe13d45518131021e124c4db88811106287c50b849f02b600641f281ad02ba1a5c18882050fbe18c44fb852d15bd056e08581910326039c049815f09ea2a8c098810f1102220c50f8a17093e065c4db84930072274c226866f0a32061c0ad876108f211d460a415b8216039c098810f0322064c049815f09ea2a8c4408883143e285c24f8197136e124c01c89d304fe113433785191502056c0ae852f13ee0b0c02b8b1f016e29d4277858d150505760c88197136e061c544910b07ce058a0adc19114fe065c4db844d0cde005c0ae8a5e8263024c0af8aa301ce042c4e98b25032e06440c989ad10ba281408c815b00320584247846b0261058608580e70322064c5028197135a274c049815f09ea2a8c42d885f143e285c17984a10afe00e413f844d0cde061c0b082470f8e1f2434b917307c20f9c51c8a410a5e14ac513424784fe11342ec41618326065c4d680e70216274c0ad8019146e005c50c820b09fe29020adc1910326039c049815f09ea2a8c42d885f143e285c0858a050942065c4d6857f0072274c13f844d0cde14640c38161061a29040ad8311040a2884297852d147228ac56f415b8326061c4e98197135a064450284a1061a2904179815b07c2091c5078a38861b082c1f3815a82c3039c049815f1546042c2358be482bf039c085815f021e058214ec6cd01e5056e0ad84cb22620262123c197032626b428c8187098a0f8451c852f0a56289c56f91730fc218ba0aec191032e26dc0c384ff02b906b600c83e502c706b4265415d8f5a2a2201cc10b01ce00e40878191022a2a2c441819513ba2204049819302c613d45518a1f02ba285c8608a830b2629d405b8b7e82c7039c0858039022a043c0afc19109b2103c54140398216039c0b1862902be00e40b041f5886a0d5a0b0c19309b2103c51d40398656042c31481610b4e039c04981970322064c1928195023626ac424884d13a20a744fd827b040e005c1868a1109f6159401c8a0716822d0c22583e5073a1c140df81bd03ea026435886cd01ea08ec12341f58322064c197831d00f207940fa89fe873b064c0cb819113560f940ca89d10896134c26e86b50e5a02641b2807906960f5a186c191032a064c073810b023627440cb89ab002e081c13d884b023a024c28c8b25030e19c41f3911f0f421ea43d587e30d6a1c1c04d81bf218e421c35d86a3061a134450b85fd0f790c36368827b0d2e03d424790a5034201820afc0e70216058c04985190322064c0af8501073a046c424884d06190e7659281970322061c0c989d3135a21745028a41146e0464250867107ce447c22580190f521cb434b8367091e42fa186c10b01ce024c28c8b25032e06440c38193032a047408d89ab109627445088a070ce20f9c88f844b00321ea43d2872d06ce000c3a3829d0efa123c1a4429d8216039c0c88193093e127450b8c251419058e0c8819321f6046c50941618216136419586290bd5057e0c9815f09fa290a0afc10b01ce06440c9811b09fa284a0adc15902c22dec079413d889a09fc5934131a36e) (q (ReplayFast.packedGroup 6 0xe2c23284010ece1ae484d872d800a08ec39647d5883e1f52089c113017d1f161a990a70e92119484087c48d0f1a1c5f14741a3b21d02548c41f06a12a3e10b81d6951b012420b8d56951703fc081845f00692a262278406950f05440374a85808a34ca541c745216e2a068e9834694ff0ebc1584a7d87d20e9a53dcac10b0929e610c821f00e529de254848894eb0eec5004a73800a0db401b49ad935a356a538c193032e01ba536c44f081d29a6255848894c70b2411f4a5f836a069a52dcbe306be2faa52ccd5b0a22357a52bc6210c0529562718a0c94a342b41ff4a4b86be2aba522d2330691290e1d28a41814e01ca51fc74f06a128f618285ca94770e9c03b4a2d85ea0aba500c3a105611cae516872b1402045453c472b82361caa516ca2d15b6043c53a436b86d60d5a51cc2cd02a128de5528b06946b089406380bc946713542074a318ca618524f7c747068d27b656b8a73018a27b2344c689044d276e4ed8a77018627ba4edc0c9018e276a515c303030928a628684e0944b084405749b39366347411a8d709443069c50fd0b10ddd28661828664942f190c86f861683a704dc03b41d183a607441574a15844a284e38d8a118e8a42dc507c3490e621002506c6530b950e1623a8384941708dc1ff86270ece426c84081a90a4e0d22503c2e10e01276684089d9069128165cc884c8ec70cdc27087450ec61bd24dfc6530f7d26be11a89cc8fcb2bb403947c786be0d1a20bc4171a8a26bc3f289bf1b22364c6c385150f8d27de1ac89f706ad27fe0ce89f3866e13843868745244526fe4ff89f3137e356a501c41d0e1927fe0ce8d8b109a13c46cb49f38a2a356a3f2c19d066e350c6a08d3f0a2a0de627087950e8a1f941a48379171927761b4842d06ad26ee37881a6935f351469c89dd1ab91f1e3e389bb135d27760ce84170ea6358428684f11abd1f1e11d8d188ec711943e244179a721d8c20b87c71ab1274602280028f8f1f1c4e88d63082227744e984f1066e27ac61c83571a3606ec1ac823b180127761ab8d17047627724e8cd4b09e2274c6a747c79ac61f1c6c389d3135f13c46c747c789e2066c38689af0f8e27ca3b1c4170ec521ae11b91e08f8f21ac3e644179a721f1c20b49af93a2345a3eac465214d105e2788416884744841a344179ac61f544d78d95082e108c6c7462b89ce139489244238c561d141a4842310d708ec435462b866e1bc43d88b391a31108e1a4886b046e344a20bc37503360cdc84f84e10e7a1e043a6874513f6105c1a3842306b626cc4dd858716d22d9c24a862a8fab1f544ff841d140628144f9cd8903360cdc4f983fe940b274c6ad4a03883a066c19b907293ff36344e98d988fab135c19b8d990faa27fc3a2834910d608ec68f49ff8de21ec459c8d1e93f71d341a947c789e21f1a4fcc74522cd26fe0cd83370e7a26fc37a49f788221c324f9c7672102224c1a447c78f8e26bc69c49eb86da0d5a342c475008a1a124f1c34906f210023b7c2370edd27761ac836d155e06ec61a49d98476426c3bf91090a4e161a4e9c511071e1cf24e8c5111a352736129871e939708dc4e2c9bb10d60d243a387430de61e0459b81a89377066c19b909f0f2a1cf43c086f30b0e149c0d449b78b7a1e524d9c23b1a2126be0cd8d5b109a357a4d6c5171acd25061be8b2091270ddc1bd90b490d7147c28d81a910bf161c42ec7810ddd213619b884b8a220e3c89747e188e6145c37a47c78f8e35723edc4110492174c2e647d98bbe17223e3c7c70ec51f565cc87528f8f1f1c32987bf08ca34e46aa9193080210443b885310e3a09240d682248f7f13243df47c7973234e43a984f10ec91f1658d838a8f7f138c8e647bd86be06ec55747ad853e11dc857479d891200e23c7c2370ed91e2655e85848f0f107c8c9476d853e11dc91f47659ace143c6af4763877a35623b0c77117e91d4e37a873d0e6311941c6838a8e5b02fc884813722391c7e0cf910e8e1b0cf43ec4709866e46da382c04522f504f60c6813c8dd3063c514414b831a052a369c19f0ed91b2602190768d43066c84c440b88b6102a34dc18915291a360c686d282bb0b840ae413184de04c233cc18d0f1d19d60cf8b6a8c930ad45634631833641ba314c19b0d15100e01c84028c4b112c3ce4619858e1e22303c3372265058610581608b7b0ce45ae459784ee2b2a2c6c2c51555162600889cc81cf1134073456187ce165a029c49900a514ce2268bfe8a6315f486b44f98afa2c12268c4990ea5131e17f8bfc89870b5c5cf44c1896e307a25fc30713d511ae1838bf8887f114c571439d87f61ba21aac2930cf10c36147810286170fbc056425b85b21902123c5650a0906b611b82351a39068e0f287ce82c70c6c194826082c30f9c04b91470b2d057e10681ee82bb0ad4136868e82b7083c0a0c2fd03dd04fe1948323047904c61788447018e16bc0d5810b81e6096c38f86c881cf09fc2eb409380f20f5a01cc4d30322064c18e80930a32039c0858131022a046c0ad8a1702ba00e425e84c10282285415d862f0fba1e9409f8193032e06444d585410aa2165c50841418322064c073815b142e042c098811b022a024c4248197135621340a086070a6213bc504853313ee01d402d8b4a82830c940a0415d8322064c08a811b1092213419285ed1812) (ReplayFast.packedGroup 6 0x2cc11a8cc303b22e1c76c4b2f81262cba5bbca9f16ed2cbe11a878703b232e45c38e68965713cc5958dbd165e36da595cde301661e1c5958dac970f073455a4b8588ae116c2c44b7f8e36089a5bbcf190e362dfa049cb7701263efa5bfc76f1edd2dde0498b771f5d2dee2788ed896ef024c78f809309e62d1e7f48de9047227145a1c4f11fc92c7e241861a9633482c3e04b0184762712549c5df15211f0611a81a68f7f08d43d3c2530f3306ec350d20b034d152e140823c86b7143c58c41278c36173481f409386b60d2c093854b0d42024c79e46a18a9613cc58f8b47173202cc1ad834b15262c045bd454b89e6049c58f8b9906b60ce42718b770a963cfc7958f41167a143483782390f4e1bd47a18781052e11943e085868a972ddc2798519024e2c7c5cc835b0672152c11a8b5d1f8a2d0c35086f50d7a045405f454b97324024805850d0c6208ec37a87950f1a1e0459e84650de61e642c3900d0f7e4424291854a96ef2d1c059835b1da1049e1ad8f19024e13cc58f835b16ee2dee803851d20152dde5a38b1f024e0d6c05984f315262e641a58b0196ee2c041d18fc096ef08d419c804114dd2bb619c922695273bcc77b851d87462a4a093c35b1e3213cc58f8b47173202cc1ad83391682049c5a1823b216e147485d8465137e3f1a093cb991f5208d47e48acd1da1024e1d184c915da049c1f784ab01252cde20e8b3696d3107412a8b6793f606c25aecaff1f812d1e1ad8e61163e0d6c54f833916862d162788fc096871ec43788f1916722d062798fc493f727ec37e4b37a3c21a063408716963f0d6c6f149af813a00c23eac33916d51f1604e806e86b71f541a589af06b60e2c58f84650f8a0ce45cc84f109e610043b3877121021dfc001834900822c1c37a8b371d723ad411c851b0b0d2cde05984831c82143c7244b29a0e22a5258fcdc10f8b1f141a589af06b62c7c279833903360e2c232840115261dc40018e6d008202cc76e4b1f86b60d2c4d7819b067213cc3ea8b1f0082000c592c77123aa0e2a58fc4f116512b860598db28fab0d6c3ea838a86b713cc1c6834b135e0ce45cc8b1f164a1f341a490bf083a107c20c87470e86010435f90b30f022c1c200842306b62b840598eb9047202fc59b80bc95c30d243a190b308021e043a386bf0f9a106420f841d1c8a2b8411c80bf166f16142498678964b0d2c4d784f317322c7c3c38339071a2c9459b4b3d88ee143c37a4b379b3602cc6d84b3188ca42ba58fcb9907460e3419c8b1f16620d243a387430e8a1bcc001878100822cdc0598edd16723b6259bce6d167239a2598cb1f17320e8c1c68339164a2ca65948b2b016636d4597c9cb1b712cae6d489cb1b412ca66d680b31b792c9e3a78352964b010485f4b1f871a481a583cb071d592c2612a86fe952310bc27c4373883e0dcc5484b059b5602cc6dd49af89e626ba579cf770a1a3de2546c50d1f6526be5828b01151a26bc1e283a3071a2f645798c8713962c2464f4af395e6324c584c50d0e792c162798b04960f02cc71b4b0596020e8c1c68a8d173226bc1e28bd918d631b42868762960313cc57689af1f7e2bf65778c8495f742043e34aed89e62a344d7838b08ca0f145768afd15f52bfe2868fc295fb3f145498de295f72e6437a8afb09e23cf257dc50d1e7d2bb61c5846514360e2c23283c515da2bec1af8afd1526322a57ec4f118892bee5cc8afd15fe2bec5728c9e95ff08dc28e4afd97322bcc57dc50d0ea52bce64a8aef86be108a576cb9915da100437a87670a1a42041a3835f09e231aa576cc6d15cb0d7c50d4ae3806600c41ac81b5238d2b6e3b490af0d82045c0674a8d89e62a32566c29f0a1e4242565c401046a2cf405f4127800a049c3f24a9f8e9a2a524d7c005159a02cc56d809d024e0e341d18acb01d606541e183c514020dc422a8035036a26bc5718f471c22412454f903095c72b8c57290331c264054303c2350c0d2b966fb8abd0c0e3812571c33d1e5a3d346e38e3b1e923d2c5728f0a935f10345718aed06722bbc70f8ea12042417482f89af1f392bbe19c8aef1b4e37e470d8e1d15e63762577ca9f248640147c48e870dde42343b74aed86723cc46e58e3f1ebe3d6c7878f5d15cb08e45774ae384862b8c19c8aed15ca36b47118e251bba37fc20f863104a6469a4d7c50d135d2b9657d8e8d2016107c11a8ae495f71f34303841f046a39f2576cabd15d92bce11b8aef8a1a2732576caed1b4637d420f823715c92bb61a486070e8608dc8598be31b412af611d8abc9393272405e4ae384862bb45718e45240e3d02576c7871b352b8e5708f2b1c7208e420f8ae495c31f341a4841f0e8e38dc35f8adf847202f2093c0050716049c0384adb80922b6c56680b300922b5c20b8d691afe3454693841f22ea094c6a44acd959a2a3256dc4171ae92b3656680b495af012420b8d788a3b100437a8abf0ece147492d4a6f800629bc3b88400959b027457a8acb032a03e41e18a00959700145844ac9871e1d045814ac78c5226ea560d17924852af605e89c924852a8604e800515412aee1af834e957301145684aab88ea011485a4aa783ae2a1a550c589061b0c3401a4a9f847602f45ef834895172a2c0184a9d8a1a3f9254dc211055d2a6623b8a978a261bd254ac41f06a51f1620f87c49527))))) (q (q (q (ReplayFast.packedGroup 6 0x147419b8e1b13c636d42704e1b9732147419b8e1b217d38760cd8da3866e368a4f1c745216e278a70dc00311261e52702c31b03ad1d063a083489bbb14547f74db5912625023acced91abe11d41e584011fde14543ac876a9b23066c2cf4d8f9732000a6c6c3371732368a61cc51509c11d4e241838a878f0f1c1da82b08a3b363c28e87531e3a363c28e8c390ea713c41df87531abd14766c7851d1e3a30e63a98b291f5a30e438e872d8ede3dca28ecd8f0a3a2e643968337165236d475583bd00063c8c01d8cc70ec6132428984831e511cb63a98f208a3b363c0cd833716520ef435f800300761d4c5088d9100f213d45088d8d0e5a337c28e8de08e5b284438d86f10ede373c66883a30e59363637e8ff71b1a3ed26c8c6fd1fde3ec46b48f769b1f024c7e580931f561d4c6ee84f51b1e024c78d809314221c6c6c84ddd81263f3a4ecc2531f211d4e4ec85110ea6377468a8e050796356a4ecca0513b138465398c5893b327643a98093201e383e5cc89f280c307340304e0593b21d4c6ffcb991bea3eb26eec9d91bb937d602191d680c300f403047538ea627646ee83bd151937760498faa8ea72e643a94417882e328a030c39b027201841a4475393e6024c3a98f1a9b931bf40d84dbd866e0e6c01d90be9b730cdc5b58b289b6f0d649164db580820cdc5b58b25964a42fa6d8c09d00e136b653a847d14fd36a633285ca9b47000c594470184ea1c024ecc19f109a27626ccc337217d35d636b811e8e0b46e420887ca8227044c382875706b246ea6b8c0430ea928d63e683490e8e1afc38e8a3494eb29d41c54a2988560daa36ac1590daa10024ecca291aea08e44ec8a830e36089412b82531e0e282c2088d7093b3024c78d809313b21c546c8c76f1ee1363e0498fd29b1b358c6b48f7a96531dc43a38a8094532ca40ee8a291b1a0ef465a8f229b1b28a40498f1a996b14344fbc19f066e27dc65a4a29833e0cdc049823514221c6c11282531ee20ef45148f789aeb35d46e04d7f88421c326bac093141610442108d710e8a28441a3835906ae383a6b8c23709c61c6c3d8876f044a161412485d30b9a3df26b4c2532155353e1df8d609a970a7c7eb4d4382320ff26a0c4f31fa534fe1808b949a4f0ef46f64b2989e637ba564c36908560d5a425c4d5074e2bd21c2c04508ea14448444113808a0e12049c0930226212c2788f328127044c5648b290226024a601d0b30a51024e0cd84f1109639ec0598ee71096024c80d833915552ca63c38d269593212c601473f890e1872089c1131096024c79785110e7e2c1c0228f3108ea2b247954387808a1f541c3468585f20602089c09310961cfc3429003022639cc0598ee28d0b2ca41c785111a7e212c3428fae9a7f212c5f2468583360ce4342473f8e7e212c7d4473f96521cfc693c84b1f5d2ca642580931f59044e0cd81128e7f2c0c594873e9a3f13cc7da4d1d9d6602cc71f4a3b89aa28ea54fc339153e138268bc0b31d71342671c80b31d5d212e68b819f06723424555884a96ef39940598ed495c32b846cf484b96ee212c68dce6101663b42689c109016930e661c8fda96ef344c5bb8d1790963efa5bbc84b16ed34562868fdc9a27212c5a04d099096024c7de4cf59c7a02cc7584cb5833e488264fc70f03d132560c5818d0171324e073913501e52e5e79084f51e49212e2788b9710963f92622c6bf0e3a300605f8111044d2e5e2788c451802212c0cf833919262e5c73480b315562dea5cbcb971eed324e4258c6d89e63fc2635c5c505453116425809313a530762788c1c987313d47ef4c01909613c46f549d389e23f6a3dbc41f0f6d212e0cf884b13a6044e022811297ff0ce433a875f2219274e4e9809313963c724e9c09303b9212e0cf80930672274c5ff884b1d612ffe4e9819f01260ce40598bff1802212c7a88e3d172e3c32600c093109a37225ffc9d3033e024c42684f31ea9274e4e589d297fb13cc82a49d38126274c0ee46a7846a379a0eec4f31fbd044e19c81dc8127044c0498f1e80c31a9c0304b8789e64082049cbff1802044c0498bfd0afe08dc2788fe503b210341218b86986b12e40c04c258e3608d460fc22504a63dd260ec4f320b930562798e1e981313cc6844c0389e2407a600c1130126339a5ffc1131f5d2ff627981131fd12fe6329861c96731ec43788b38938b378411d8fb4822727140898fa8976b08ec81349c582260ce427884f317f21e1c4e28bb48eef00f40cd823b0eed27165cc89c5007a19ec85f86b907364294813823b1e6527165838bfd0476271477380b31cf52ff673e80b31dd12ed619c8b991bf636841cd80b3176a42fa5fcc0931962332467a8b0119ed2f9672f80b31d9d2f7e01e8002976b00f46da4ba980a202fa5d0c1cd22111a1e0cf83390d0d2e2635c8714822713c4089819f01260ce46638f211e320e6c1a48b890e8a34e427083c50a1a3c8a185c21b06152e2619c803b033e42fc0018b25871a2c92595d09d044d2b2e11a8cb48f5706f438387aa82272cac56590b70d7a067c0498339171208d4345811308012e260cf8339171232ba5cfc237046a37ba565c71b06722e7c11a8227046a067c5378111023a2b2a5cfcde309e213cc6f58b8d939637ba5c4c03d0d152cbe7bb81cd19a12cae278809309e6090c2068b2b165e) (ReplayFast.packedGroup 6 0x2e366b88fd91ae22e346ba4c1f846a1c7460f4d75879635726b8c84d1ae235d41e58a8d8002066c54689f29aeb35d46ff8d6c9aeb2e346aa4d7186b6000411a8a35071a0e6c1c78b2919af08d400286bf0de61c7405f81a9044a04dc0e3825300ee335a426c001033621345bb435b86b637826a1cfed21d23faa5c6c38f0a2200040cd8d7086b70d6c6f447b99a8646ba3abc46523f1181602081591d6a431a27bcfe30af63f7a1adc4f71d96000420b800d00160cdc302825513960d6c27787b91bdd181627b8ecb0002066c20b800d00160cdc3ab860509de2e343dcc57b1be51d5e27b81131bce0ef46ed416b884209540cd90a90f2a138484f871f20fa1b1c34890b70f7208bc8d791ab07fa16dc25080810bfa05aa27bcecb000213dc5708421141637ba27bc00b082e00342778ecb0002066c19b857b15c2095c21087570a1a427c3dc84f71be51d5e0058417001a13bc2bd87571d962b8421082570002066c19b8c151c4e143c8e084e1213e42dc3dc83fd0bfa16da60ac3bd1bcd1d5e7658ae1084200040cd83370a221d5c6ba846d09c23054021819b0f2a1c74363825723ca1c7c067822f02d53b2e6f8800b082e00342778579171b2e340004d7588e61d5e1c785110ead1d6e02081591aea431a3abc37f0eae1d6c84090b3068a47441fe4ebb8bb611c4284821d23693ae62cd82d504793ade77580b31cfd3ad636180ce8c0b11dc3024e41a13e1ee427b40019e3e00041de8e411e453abe2ed85ca9d4b392c0598ebe8e8310d43a04705884229448f2400180023c7c78e8511071e1c140218f23079634e2750ceab016638d2000c50d1e3e0cdc78e838f16061d14382800118713a6e2bc8da29c8314347074e3d877a387676d80b31cd538462878ffa9bbb19440b686998d321fba6dcc57d1be5368e2ed85a09a9f00340058bfa9a83094c594871d230927fe28689fe9a7f176c2e44d3b847228d268bc36d1a2e29ca12dc25b0b39347620385a09a2f0d542844d158b9a34fc2e44cb59dae02cc7334c1d80863572600c0450b3d2e5e2888fd88f9714443e54b1f8a223f8a3e5c38f008a1f2a583ce3104a63b2a3acc29f1e51181614f86048d3f094c83a441781261a7c20b8faa8d3f105c049869f09e23f3a34fc41701261a7c4e58d408ea314a47e546dd84723d3234fc093082e3c6a28dc3371555105e34f851b082e01046ee4417882e146c7d744179c3a146c20b8b070a363cc45cc83370dba2aac79746dd8a363cc45cc83bf1b7234ea34fc51b082e2f92310cb9916d5146e20b869f15c21a7c28d82350c422ca435f86f3017a03ac36e80b30f8206d475f81bb1c211b7628d82350c422ca437987c10d7e02f40758417036a392c53981bb1899188634f8621082e399a310c0b31dad146e28d869f082e18840598b7a8c4313c4720451b8ea22ca438e8759230a08e411382e115061ec42c386bf017e126415d869f0c42146c288838f0e0a0a8c01f87290dba052228dc51b0ea22a0c3d88759047216142e98b290e3a4614124869f163e02cc5a18eba8a371d4454187b10eb208e42c2858716521c748c285ad13ee146c3e64b4389c610d42e64b1f8eb21d4411c8a830f62161c3108b290e3a089c14b861f0d3e105c27180b519ea0ef465a8e9b163e3a923c2c3050aae2e523acc7510d3e105c60087851686105c3ac8511071e1c140218b9701663aaa5cbce6b079634923c2c751196a2e5a3acc75901661e12600c4f51a2e39125a1ce4101663ad23c2ceb1077a3ada3accea11c791d4634f84171a391a7e0cf8785008a368c34f8de8822714441c781128e832f6c2e8469f89e21e1434f878502120cdc5a18c1d165219d43ac469f8d3e30047f2469f84720114288838f0ea22c0c3a08747022a1a7a5a1c785008a067c8eb478589e21e1468a8dea8d13067c11c83370d111e1668a8b43180231b214dc1cf05362ebc3c24c01833e0cdc11c8c0096872d0c68acd151d5e0ef459483370cea27dc2868d4e982f06a411380bf022a305a757cd15077e067c19b83bd1fce14343ca86751ab934567ec8b29066e19d44fb85191a2a0f2c52c4ead852e08a2600ca6f15062ca438d86bf18013a861de8e429c37094c8c74e0184b2380270bc25320c91d4611c90bd16050d962eb875106c9147611c871e882f105c28e8f1e9beb0e941584ddd9bba392220bc51d1f5e105c28e8b4295af14543ca441795ae15fc70b8df51c36094c3b7913f0e3607343a28417077e14745818fd89beb385c28e8df51c361dbc38b90691ad23f6473dc3bd1fcd39ce07680bc9c9301147d64ddd877e3552636c4f118d936d60228fde993b37747ed4c258a22345260ac38f1c913026022906a83a70e340e94bfd87920edc1584b87871e1444022875495af14747d7851d1c36307456b838f012639cc60a823504a614740028225184a1c54362874521360d143e08359036a06ec1ab8411019a03ac01b84f319392b5e28e8093170e2b5c8089019077e35ba56bcb870a3a024c7398db51c36094c28e9177039a2ff460483bf09e62b5a5c3ce1b0a3a2e1c28e809304a639cc73d8235044a1c5c8348d6917fa0ef4279905e9cf714746f44e7389e64122724c75d070538fe1df8fd89c4b120c2644df5833637d270bc51d1c2d386e28e8f749c2f024c7e64db59c2e0efc68c451d9732)) (q (ReplayFast.packedGroup 6 0x2a5e23b8a971fed394e3b1878f1bdd39062bc85db0b35295e2878a5693b3276474a4e278a1e3f3a592c477080242cc5cc8003066e39040018477080242cc5cc83371c4e000c1e28fab164a3562720cd17213d389e64a909e9c2f000c6f24dff88ea3f8a68bcfd71a27145c7e54c959fae144c7e84ab988ee411a524c6fd24512136319853889ef13dc345416b866e1dc43a3879508020ddc1a4400382d6034c55c8fad109a030468980011f620efc6aa8fb317320cdc7678b29000600ec66f84c908ca120c2008fb92166292260ac4b30cc12ae6069884d1572383a426c0d3109a0ef47d6484d81a62e6419b8b29079621346aa416b81a605ac5948c1517320cdc7d683bf16d6355260ac0d317c92ae628a8fb28d13145c738416b81a62e6419b8aab17c904462b2850681a72ae4344811101a635c4060816b082e3c7c11a82250e2e41a40d881b50376345c64240d3957205ac08886891fd6399c12a8f1f046a089438a909b0f8206d40dd80d319090d6e319835a957304447ba431f836a47fa118c5151fcd05ae0888de882773a740598f04822305ac09d8689066e04440608253016a04240778d751e4d03be129819f08420ffc3b487710d8241a43da871d000646bc06691ab036216dc8f091e503120b94077808103fa19ac18f8231235104460cf8337157208d459486bf0e3a02fc8f082270006044473780b31dbd2ae620b800d00163c9c12a84ef1d422ca438e90a1230a3c942bd87588f7308f4146859a89ef108427b47ad8506098a362c3070ccd13de36290b70f7105ae6e0813b033e105c19b800d001630541298ab90842389c0b58e1d0f5a181402284ef09ee0efc70b8d6682d730546e08ab91c4e108409d8253033e105c19b816b1bde379c14d83bd1be632546f6416b9bde05ac14d85171be530566e0813b033e0cdc55c825515c2390460a8ded1bce0efc6ff8d109c832b840cf841708ea273428b8df3053637bc11b92250e36478271ecb1b0a7d389e2108a5123610d6e2d1835b0b3938762108257033e431c36986c3211a033c08d91e482771a2409d8dcf01823c1c5668d749c2f0a6c6b14c958a26390214dc00d0016334a069c0d313d504ee6e780011d4a3c1c11a8b290d7e1bcc38e90a5192a02fc05e87c10352089c112813b04e2080c14d4b25833e0cdc0208675164937fe0208ab09a8318cc2d14a6b82b207945354cd7877605fa57cc25521552ac655890aa95731a246f84a7381da03324ffcec50166394a069c0d314e527de08e907c939b11d455c46898016105c00689cd0d1227fc87483bd1a4127364e686898016003420b89ff21d22be434489f7165213bc1de871d0af2335c11a822504a6376a66bccd70a263c446a08f669bb73dfc2898f78946b144c64749ff93fe105c006800b146a27fc4e6c68915f20cdc78f8235139a3dd26dcc579171928d6277857d182d27fe57c8689082e003400589f709de15f42bc89ff146a36e478649ff96521c7428b8cd7046a27fc1124cd79ed2350478a4a35846a2ca451a86bf0de60e3405f81a900ba335a6dccd411ea935d611a82250e3a2ca26a1cb89044934867f685131fcd32d67a885171ec5307e02280411b0d305e7ec85171fd92be657c8de88a37067c28d4c099fc6144c7ee4beba11e3fd259ec19f1c2d2c1614790dc95f327dc57c85130a2e349c6f34af98016105c0068db909dd27be1d783bb05611e761df8b290cea359a3b1c2350ed91a2620b800d00161d8c059879d09de15f42bc840d1dae3fb414f89ef077e37a47f48d5d00821a224f7c48d053e09147ec847915f11e763b181f506b2105c006800b09de15f42bc879d077e2c1459e89ef1ffe08e459483470d7e1c743a180bf044e42cc08a840093df0cdc690867513dd2c16059819f13e62c1476e823916520d1c38e8743044e42cc3c084010bee161a4f9c0b31dc11e7620680b3091a27cc3ce8477053e091457c479d8f3a3f8a4f9c0b31dc23b542398a1a8ec7399c6898b8713e639c45f5819f0ec52fae2898e3c960b1d8c1de8513160927ce0cf8e7113e6145c5bb4b87882e003400590e8967b11dc50d479d97d614a2156c31d064a0ab43ce4b3988ea3e6a4e4c5131ce12136021800286b71164203419ba2021752089c9c9034d00065c383bd02263ebc5c38113109a0d6c000819b082e0cdc006800b13e62cf4286902b09de28442bd8b3920512e1e0898001033621345c38fac972f12cc3324acd9c96095c7be49ff84a63dfa089c11306b6213400082350336105c19b800d00160ef44ff8f751fce143438f8acd04aa350a4ffc001109a0d6c11a819b16521afc379871d182d044e4ff884d0002066c0898fd9172e3022089c001109a0d6c11a811316523f847b9871d23c127fe000884d06b6042405a84350f9608d420b800d00163f643b690e91fc5213642689ff1f5d2c1e34881b0951b095c583484d80020d6c4ff884d066e0ef40cd8fe70a1a307c65a49ff909a27fc1de8a8c93ff0d6c594871d0de61afc1de8001000a08d411281a9017e071c0e6813713fe28d4129838d00ee33424ffce1d13fe3a926b8c25304ae3e7a426cd71109a3eba5c6c4071b4521366b8884d06b6000419b8235171a35d4829850d139a3e5a6bacd711aea21324d7c005135d287e50f87c09aeb14441ad800103360cdc60fcc1f0f29) (q (ReplayFast.packedGroup 6 0x106c0b583370f060d6c21084f70d822c947b946c189ee067c21082570c0a146e1df8d4489ef10840cf84f71c3a1c6c8f28757023a1b043b483fc86b703041338f7d066e0d6c129833f0212030428d900117760efc66b8d6502b221fa28dc19f08ee0a7c3ad83bf1ac9106e3c1872d02d60cdc28d841b06b6108412b91751bcd106e0cf83370836108412b870507fe18143b486c1077e1d5c6a2435b833e0d6a20dcf7d04a6106c6f8478382d60cdc7ea84210e0a0ffc3b48f710d821d5e8d781171c391cb60b58fd3066e3ff43968db51c391cb60cf842104ae18141df8d628dab0a04130416b8a3605aa0e9c19f1c3505ae0b581d30daa3c743ab84f31fbe08dc396871b0e2a1d1484d877f069206a42c3852713a51d5e2be8b290e3a1d5c3968fde8eaf1c745648f7304a608941158b8c8dab05ac0e98fca880708dc2c283ff0fb608920e9c1d3077e2b240cf833716522dac5af8dad17be328a0e9c57d0212030436a85db03a6194c27c85cb02c6100c22783c10871100e2be85db0ca6172c12484f9082213cc6d18e4104560b54140822521be100c3ab871a83a73c6c36a80c1066e1e0c7e88f711f9e094c28681d28f07176c279857d0c66390409d822b0f0609242e585cd0caa113c21c4783844a446c38d81c70e8a38f23b5c4b10ba11b567e98f711e3613be509876e82d713bc0b58fe3077a3f5a277c16b09de13cc36a84f109e61e3c14f84770ed62fd2277c29f08ee05ac0848783091a1b542bc879d067e13bc122893e93ab056444a479d853e27547c646d58f3a0f2c36a4783853e11dc08487830682291c122893f078212223c1c3bd0f051e3e1df86d5853e2fd436a87710e3a08a41298d370f1e35423b5c0c10ed61dc4867871d0452094c4ec8a571f251e0e14f878313ab094c114871b216e2fd23cecf450f1e410a3c1cf0b0f1e3e4a0b5c16b1ff605ac14f8bf50ee21c7411482531ef11b5614f847700821b5237ac341001d05ae0b58fe3066e1e747eb41d3833e1bd44fb90cc82d7067c54c413b8af22752001c1d31e922f94530819f1e92074c0018a6f142204ec0b58ea4827704ec4ff841d07fe1dc438e91e1046a33d20b5c16b06f21e0c2de45f98c6614fa001c5f903a63d245088eb70006135c75a47258aca140a2fcc5f903a63d2475245f994de074c7a48ea114c217e40e98f490bda08d450787bd0d7e1bcc38e80bf017a1f04112822723260ae413d824f08260a8c07986cd0e4929be0e98f491e2929860e98ae094170dc419341d38bf2282c0e98417001a002c87484d71f6d282e0e98d3a86b72aac7f0429b8af60d6a0e9c5f90536074c20b800d001643a4313d193083a3c9a14dcf0503a7074c14d8235141617e420b800d0016189c530841d0f9a0ffc5f8876706b20d7c35c8c2c94c343a47be4627853608d450581a9038e189c0cf85f9082e003400583370f7a2aac5378041007a320c6ad8ce521d2156c7f0838d083a1f320e9c5f90006105c006800b1ee2074c5c34a0b8de21bbc35e90b7211a02fc530840083a7189c14d8235033e000c002825523c245dc38d871d038e1af43a2816b214a02fc1a481d31a09189e14d819f18890a6e70b8f55083a0a6c19b8b251bcd0a6e14d8dc0863f41c4834834f063e06ba14dc5f9082e0034005829b19a637ba14dce171eaa107414d8a0b1bd50a6e2fc84170536385c7aa841d082e283c3e686f3071a37bc11b86270352187c7a64f558bf2105c006800b21d237c27a6c1c70a7d3d2e20f8f4b06fa2c527a5c19f20ed3d263c380031e923eaa1bcc33706f13d262fc8003082e00340058a111c2e3f54210825722ea334c7e94f3d83860a52361c6c30236033a56dc41f15b60ff2797c22b21492e1e8748fd494232e1c2fc49f38e420a8a3c1c37d06f62c822fcc7830bf227cc2fc8e710f0e284254bc5d30a11284654b85f98f0617e45088be49d6b3b940598e748177062c0c680ba96ef107452890a0942328442fc878317321f845bb4a1194221e0c2fc8ea094233cbc75a8b99066e08d45078a110d7e1bcc38e822709c217fc200876721020d241a3835906be30b2797c5f90f063c560018ed30166398a786c44f0b99032e0c4818d01953b8e5cc870c8bf317e43c38d3a9aff145c7d64d3b80063eaa616c38d000a08d43e081a9017a02fc0da81c700ba03ac09b8077006e30b22fcc7871732000c69d8fd504ae10842fc8d7e9a773ad469d8ee29e0b000c78d4ee380063dc269dc2530b4e000c006800b083619e65fd8fd2883708e48ba8d3b230a106c38d87150d7a1d143bf80bf017a0d1c2c2849707ba19e275ac78315c32b843c38e168bf317e43b487710f6a1c742db85fb04513a562848b1d843a15da2fcc42107fa17fc2fc8b1d04511e0e3c18df31f722e6419b8aab1fc63ca4622c337046a283c6228a6e941f1d1c3b88a0e964b011423a86d2952f000c7eb47839d2a144c28b8783164a11dc5cc8fad1f6610043b883c50faa35523c1c7831e0e1e0c3b18dce8f072c9423b829f0f062a5c20b800d00163ad45238f269d971b7c0b64eb5964a11dc14f8783152e003400587631d2a143c6f88b171bd53a5623b8e5397321bd254bcb251732394c54b8e950eda08e46e04bdf866e2f7a74ac477066e100455587711fbe1f541e28d62952f11dc5cc8a970dea1db428982391bd9) (ReplayFast.packedGroup 6 0x16c607d85831eda3c1c2c985b110ba240a2d8c5830b26163c6e780fb07163dcc7b68f07046a243448a86c71eea11cc23a82270e361c5435e909b017e16340d4437f9eea0dfc20883ff01f60e2c7b9861908e63dfc3238f7d06fe10442e9833b0b0613ac0cc876921661ed484f85b10a22191434f8f768c333db41bf84111e0e001c07d84e71ede0e2c7b985830afe0ff44ae89510ece0e441c7909b12de33447bb858f0b2614fc4ca890d038e08d40d28619036a21a40318035102a006c63946478bb6160a1bfc0fb07163dcc2c183571eea3dc41bf85db1ef90dfe0cc841d1306256c1bb870c81f72eb41c687831eea0dfc4fa80fb0c8e12e453046478c8e3dcc3c184eb00163dd41bf89f51eda03a4071828504c60c0417a81350c3a3afc7bf8475053e24fa07dc5830016179c07d46478f063dd41bf89f5071a160c32385e301f7002c273875d01ca19f407c80fb14df14243e8c503043a0712323caa50f0613ac0058f7506fe27d47be8bad0e0a0ac425c83bb078203a40718f711ef20a1420e8263131a0bd4323861d1efd1d7653f8f6d049229bc11245e78bce118407280e30cf30bfc131437f89d61e0c2c1837f1a7d180642e890c86ff19e47ba838d175a191453a87051ee62a147bf860108e6145c3e8875d06fd2a165d6865514c1180623985170c0129d63c184eb0b0617742e68f6d049229fc53a822494ff3db442e8f0694eb1c6c3a2838d14fd29be38d874514fd152e164854a8e0b2a9488346798f06160c5d68f6d09d6002c273861f0cf20a5c363861b1efe290c14f85f31d7e265c09a84bf097629bc36ac59d0b9a0b4c2a546798c3e13ac0058f750b062eb433c861b127e3dfc23984770be224ec7b98ebf12962a9409a84bf060e441c5ca855108ae11c233cc61f09d61c147bf861505f61b5430f87051efe29d4275861505f61e0c7ba858309ce2a1433c826305020a1c2ce467985f6160c275800b09ce03a407284bb0cf21674164828b047919e67be8bad000e139c230829305620fc41f983f516b6141c7b88b4d083a14ec0378678950b187c3828f7f09d618543c18583175a19545428a6f0b992a162c184eb09ce09742e08a150b3929fe1a48f6e94eb13ac30a82fb0f06160c00584e7059a0aa409186d501c603a4142832d04c6170409f859c8dab13ac30a87831eea160c27389f50caa29d42ce86d50b9929d62c18bad14df1774530c3e9056127d67258f6d1efa099c56689f48e0b13ac00587831eea3db42f682450e0a04bc16682ab05f60bd42e880e91efa2b3472589f58842249a382c5ed048a3db427587831eea160c5d684e705f20aac19082c90596168c2ce845913ea3ddc29d83f3056205cc25d8e4b04c217443828f7c93eb3db47ba833d1e0e066428789f51b9d295e12282ab05f204ba521cf6d00160a5c14f8a2182663afa50ac2c90479217611a8dce8f073dbc1c68f7508221f32381c4b30c391b1e14b84eb0c3e17dc30d8f7e8d1b0a7c7bf467999a23c1c7bb81d9039a232a2c1c2431eda3c1c7bd8237081a241227bc1a9223a3342277c4e705120a34284437389ce46f214dc85d0b0509ee5568344837f3f0c0f28f6e836723bc45d852311e906760ce803b156103be0f28fb2819f00ec6aa40cd89ea0a6a065c787019603341de8f1a819b032c78d83bf09ee2ca2065c2530366032c1de8de48197094c06580cd0376033c0d840cd84a606cc277800702320d0434680cd084219e41df80ee836708d450a40ef84a6344485580cf8d22283a066c007066e3fdc5fd8ff901de37b2065c1b30f06107c129811900062c9c36386910e3a033406780cb20c606c4112822904f6055c17781fd052e0ad45c98eab0d1e04d43818465037e0d7c1b944f78d2213da3c1c41f04a604640018b270d8e1c7406782250452055c11a8297162a11943c146ff86be06ec37f4a13846a3442508c225046a31024ffc33b15ad27de19d8c3893b30ce434549d186762742369c33d0da51ba633886e88fb70ce485c469b8cd61a6a3cec34121d11e3e0088a428c3319b430c413b89e604ea3adc4f31c811cb60218a84848f13c4123447f8022465a0d9c1b31e360464001833704a60d040608eab17220ef40078f23077e34e40f981e511b6067c133803b1592331c53f847f14e906ce0d9872d0376094c5838b288eaf00ec6b1472d8366094c0dd872d144119e633c8fd483671d5c78387570eb60d04001800f02323c6c1298eab18ca34e44f583bd082207cc27b8f230dfa079485b81b311b60ff414b8b5508ca04d23abc75b0eae1e3c1a08003001e03045d683bb14fe2b245f98267159a248a3c7c2530d1a10441de878f0f3a42ac3488b288f3b27ac644478f93d630ca3c1c1351b651d5e7b882530eae283a346c2530d191d6e1df8f1b077e3dc45078253077e1d5e38e82250e5b08d46f2468d941e2fc43e686c70e3a0f74066822504ee08d434646c385960aa234fc6330c29067e0cf869e8d8308d470a468789ea334a27bcd391ad23c8a20dc0411a8905ae1df83371a8a19d45074119866e05ac08c841b14b631ca20dc33702d61a1c08c803d19a201046a28f07013a004420f8be30f9a2fc43b3838d06b2426c2ad922f0069046620f82530232094c20f819f218e1b4c3618b3c86b7107c129835b02332b6c08c8b0a86b716f43a78a9482d7)))) (q (q (ReplayFast.packedGroup 6 0x184a09cc4d9081e00f40cb819316ea2edc09c8a23136117e627a85f894cf065c0c98bf7169527f619b8d8e936b065c0c8819314ce27f402c89b496e708d45cd4b318a2e2dca156cb3105592fa65f68be896bf0efc5af4cf5801629c266bc6f30f292abe1ac8aae94e306440c98a71025d288e02d8a2297032c1c5c04cd38afa1732622d0690f1930e60dd81a697db000c5f64c358d161bf2616c33d185930ce8598b2a960f2c1c5dc4a7189060ab2035c197032629c40358070985b2c441fe4c018d1646325fbc53500e9287e11a8a1e947f0ce451f408381061be40d74bf183762b1a5f2c6d30d16119438d8ead00712cc65988bd297c306ec0d74bdd8aaa07c2583cbd3160e2cc60018bbe960f2f4c0c8819501c2038c208824916622c1c5ee4b318322064c096812f052e2cc25efc41122c52f7601c846500461b4a588cd8f0ee10ab6156819103260c9418e8b10855b134c1564a3f9b1e28fa5dbc61317ed2eb620f842718252dbe5dc8be117a62f748c88b6e95c30d3c6c7874e93832efc0018ae08a6b0c9419781d5175a14d40cb8193138114d65d6832f064a07540cb81930a6a01c25d8c1c50a0d14d629a832f064a075c003800921c92eb65718bbe9733484c8844a439732290a567cb99159d27d65cc89f494072e64501437997320de25c8cb9917bd26de5cc89b68b3f2e642cf44db9732136a4e6cb9913991f865cc87e0971f2e6460049ff973227fa302cb990c092e365cc8dbc93ef2e644fb438797320e1a54fcb99153d2e1e5cc907a95db2e6457647d597321f525b5cb99217d27665cc89d893a32e644e848939732224a5b0cb9920f91b265cc86c895a32e64568475597321d5259ecb9923ad19fe5cc867e8cf72e6433d4b3b9732421a59ccb99218d1e565cc879496572e6484f478b97321e2a270cb9909c11e365cc878c8d072e643414b25973241da584c35f0e1128c62be8a30960f0c9418e82a88e132e643844ae380d60cbc19281d495c3034c5f6468b97321a2a309cb991b3101ae0358325065e075c1d18bca8a6b14d426981910326121c2428613025914d626c84d303220c9426e831d00720cd4154406b89ba0dd41d4806b074e14bc29a838d1722071c1958325065e0c7457081c517622cec8ff8b6095c3071c0cb819515c52b6e0018f6e95af0a3c8a44acd8006378a058c21b01612b2622782b095730c5c11e4ab185fe03940bf4aad81ca0602555c5cd0cc51de630584be8d6f112400d86b701311cd639a8efd1572410239ac735209a11e477f473588ea11cc781447b8e6a1de423d4707a412193a0dec1bd0e0e1f22419c8311066003a54dc2d703a92a6610a81d4952b0bf454d4a8587ea0ea2445c88b1112003a441c8811106003a53fc06322bd29d688c85d894c30b4c11e4a43959e3722516c2d7055e085410b8030817302e45db8b6d046a2e3a05cc249176e2db40c6818b1a8602e2510c2d302a9276e14289da940f0a0451649f5867a1a2a4f6c6331546185c256848693cf107458449db88aa44a2434c9db13d91e0e0dd923d034d1d763ae87698ed211d423b90388ed340f423c90368ebb3bec77884731ddd1d6e3ad8ebd1d6611cc758475b9eb211e423b8f508e4b3e9476484791f311c363868fa11d8e11e47cb470d8e1a11dc2398ec48e1b2ce476646c78a5e477234fcc35011d191e15a861984ea1cba300c4b9011205fa27bc10701c10ae62788724833314f429c82d90c7d03ee07d84d5033103ee27b80fa8333101c0cc40fb81f6066453f846517562ebc5d68f6d1e0e0ac47b78bf31b9e3dd47b88401247e1d9c3b886b92136420438e80bd017e06a40d38347044a09c415c820306be281a2c1c44f09520ac20ccc0fb175a06642c184a9056203ec232858308223dd41fe8767213629fc78384e707d6069c0da85b187da141a2c1c199175a13dc2c18f7116b60ac22c1c4f709d63dd40cc80fb08ca160c5d685b1218a3df22d8c5db0eb6172430482b1090a0ec468a44f7895603ea1bfc965143a148c4af41998b0613ac00584e70332166c2d082d5047a0a041458f7506fe173407289f486ff13ac2738583033216842cd82d5047a114427741998b06002c22985dd0bce27d47ba40fb9b9e06647bf8f071eda08d42d880fb07163dcc2c1837f052e478c55189031eee0e3c7b7437f86fe1af438d8f0713ce3db21bfcf071eda08d405f86011656160c2d88f071eda08d409b80fb06fe16640d48f07000e139c0e380770a7e2cba1bfc1991efe3c1c7b6823506fe03ec1c58f730b0613ac00384e70b3a240c3198f77072613da300c1370c02002c14b8115144106667838f6d046a066435d908d017e1864113419981f60e2c7b985170676066484f46019ede18047bf85830b623c1c7b68dcf046a24342cc80fb12ba0e2c7b984e7071e3ddc29f81c705a22cd40d483190de20aac35e893f017e186609b8a428c03160c2d88f071eda373c11a890d23c60a5c91f8f748b630dfc07d838b1ee6160c27584e70b363dbc7ba8619071e3ddc3198f7f08e625ba1bfc0fb0b063db41bf83591ede16c411585910c0225744b283450d8e42f2300c5b1051a160c2c880fb09ce3dbc1c58f73071e3ddc59a853e8b6313ac2d88f7501f6139c7b7838b1ee6160c7b68f070b46191c1c78f770c663dfc23986008c8f16c430cc0fb12ad) (ReplayFast.packedGroup 6 0x20bc47d8c0b1891313e22e83eb032517a627382910bd2313c0c94c6f98de33d43fa4dc984ae43c26e1cfa3046e3e126dec70511f5326664c91bf18ad04c6202883912fe238c098896a9b6b002c07084b501c9326663d825919312fce5f9882e9b5b0ad416089489b47154c0f84d3784aa38da63cc4e70ad6141a631c92f243a2012609cc1318e931560b780e0982731e411b8c628ed7304c14682911146179427382870526313c3b54c139a6e0a3414888a30bca001c143829308a6117401b8c12989f0fac2d84c13904a002c0728c1318933124627823718a934de1488293104a34dc2f4828d0522228c14982870bca1daa6ccc2551aa339d420e8e788ed7064c27581970ed62094452800b0326065c25c84b11172038460588b11a8716bc69dce7f1c8e08dc7534d3787de0fac3fd8d05803222a263dc25704a631ea67ac01b106929c64628a7112c93276495890d044624fa64bc29f191d31be00b801d1011319e2598614988f04347174c3b84463782612c25304aa36ba611c8a5003a247a60dc4b5086d304e45280c71161302e605892701862232605c0c5018e21fa603c1bb18752ff605b886497f3022c87b4bf79ca2396c20e8e5497e720940d5882897db11542b581928d3305a434c864c97d71294253898c97d3002c12282f713510cae7f5832b06f23f1a5e9c357085a0cba07fcc8d1e4e3edc6f8823501f6099c737825301da23ec07f882e979708d46f84709850a0c04131437b841e07ba195c709065614447f985151ff2145c800837509562fa41a58bcb17a613541e88fc7000e139c1af8c8d0aca0ae423080330b122b9c542837a97a7139c0c9856707d22f4a5f4c5111fe61c2428a8ff91faa0d5c5eb8be588a60ae2384c32b06b22f2c7ea84ab07d60df61b4819286f7182429c432b9fd60cac1bd8fd486570df428a8ff90e120caa5ebc35709620ed40c9470997e625ba1becfeb06ee0df41bd8fd517ae0d5c1ac87091f8d2f5e20887cd1f8d2f4e29c863306e50dee7db800b1e9639bc5e9837b007e010c022837d12ba33bc6b28edf214e05bc2088bc524b204ba5e9cbcb06721a2c59c86f10d763edc7938359000e37c411a87c1017a06d400e80eb006e32325e5c34f0e9242045e5837b068a3f1a5e5c7db01f52f1600580e323fa03a2357c33b16c10f861f08495012e18bc3eb86ae977f0fa40394bb989d6139c121828b1d712ede27383f107e6140a5dacdc31b7e37146cd80cb1b952eb6273845f051e1f42558cab103052e6e7998f65047237325c5cf350eb23af2547c00703b20b2c5474b818aa22e525bcc23b19612dd628c81cd07262872547ca8f00e12dce7d48fc9053e3b425b7c2cb03a92dae01481c496cb14bc0ec4a7584f21cec2c08a748a5b0b642968b5f8432075a5a9c3df0ac52d365a6823517692d366fd82371c452d2e70182371c51295e0058a56965b08340f84b1f86da07d2583c2cb0265299e5338eaa95e337fc7f64ae39daa11cc76b4ac994ba014a54ac00b0592295a1c7cce1071e3392538c93912d217cc7fa8cf1039a3ca2533ccc3039a3b6251bc02f038928be463805d12ad28b602b80591189288e27381d90a7208640ea4a09802a03ca503c0890aa20f52500c297026527ee02e8ce893df21c4293886293d30be48f349df97e6231a4ebc27d0bad2706105809881ff0a2c07f49b996b626d62558192935705bc07149a9825e0b34155483785b60542382c70518ce31bc11c8c3c8e0b1c1464b823b18851c1611b8235188d1b6e2be8bf88b0711cc5684535a11e2c7c5f544dd80862cc226cc9fb035d134e1d88192800b001454a4415800a2b221e3c0050e090e660028a36872b00142c14383800a281a19ac00514590cce0028df4866300144f7432f800a2ff2195c005078d0c960028dac863b001450041d1800a0742158c00518350abe0028c22855b00145a64027800a009a132c005066509060028330832f00148834193800a0ac20c8c005055d061e0218d8e80eb105c78c406b866e0d2401cd0810f15008e6128c9c800b001401c8cf5004500160c88b0709a613640c38439177e2e04195831d00062fa46038407000a09945d68c1304ae2bc2002c023177e000c002806b16a613642038b7917d20d0403a8ae3071a0cac0c9832517f62dcc1208ab50c2601445174191804629c401c4187804600e403a8191032627041c4812e807301d40118325063a0aa41c480388047065c011818713bd065e5df8075032b0cdc1c68b6a830f01d426c84d3032e06440c984dd075214d419a800500dd04e628684e080eb2efc5c08325065e01d40248187027205640ea838282730ab409c87531715061e15681390ea62e2c09c819703220cbc18e81870db62d920c3c13916be2e040c3841f1789061e09c838b08ca01d401e8c2c80eb2d2c0cb8193064a0cbc03a806b000e075c156813906822e04278879d17762dba09cca67027220dc19b82ad0bda2e040c3819507220e541cc8b2d0a6a0e0c6c7877118160ffc20084a5082a11ea0cacb810a6a06541c180c501860cdc5e98be517710e0e1c189b4832b064c0ca89d7032e06544f4805713510e0e0cb819103260e0c504805713710e0e0cb81910326017402d89aa8273299c1568535027217e401e8b910ebe2f2c5eb83910a220e0a09cc53514ce00f409c89b18722)) (q (ReplayFast.packedGroup 6 0x12ac24344818a0225321b3c4610262139c154819109020d9c0c9850706de1e42101cfa50405103e43b889b0b1a2122101d0e3026213ac30b85d105ea002c13080e308c2103c871800b09d61744098861705ea098407184610406139c1ac86151f4614fc2d385ed06ba141c5a78367038a00a47e1895714a625fc17888e286cf07043c8435da36a0c8c2ba82a90902064a101c00709ce0d64871813109d6185c30a85d105ea3e8c29f800b04c2038c23085a70bda0d9c2ed8fd103220cb41c19003056601dc27e835d04060f746ce840511121a6c4bf436786b2438c09884eb0c2e18542e882f51f46002c13080e308c217b47d28fd103220e0c159900309fa15ac101819309361014803832d08c210141ee8d9d0f22005405c83670b4a25fc335877ca00f110c4b55003898a07bc2558ff58772064a7e8c4e70ada141c10784c49f4b13ac69f4fa38d860b2c0948a2303a22a3a7d0c2cd05510d761ac835706ba110c2f488ca9b3b125424b88708407221c4b488ab120623140c48beb05e609d41018dca94a70f744b5880d111225cc4bf8443031e12947a68a530fd60e5c3d28560933719c4337899a8f2f0f5c3cb81f69a9b0c1417b861695472a8c6a64d9b895e0be4095818295a70ba41768ad2980f36746038d9a9f3b186c25686169a8f0bd41314d4182ae104460580c9105d1ee624384cf07510a3631984f50af6166c6a0828d166a1ee2698c2f504c1348e2108259124d2a8e6988d471a4604646a447b995463504319857b0c2e0b2427a87b8954717e427a86330a760fcc2bd859b1a822a8c25685e303252a8e27a86330a760a3455182fb059215c40c84f9b895643aa7ccc4271f993e4e25583af03253e46073844d226a03c27b2c01121e532ae5658239046e32aa722cc4f06ad1b1e1f986c69c6f0a2c8ef4daf813a1a7a6d2c7c7222e490a5a7c20f05fa07c2586c5db1a7e334c32b826095d30c0c5a74add9b4a2c346d74ac39c8a38dc11c8d9a956f02240c24ab395662adc15b8adc95670b1416082bb15652ad655a8ac3057a2ba255ac2c505822ad26d3c4cd242d2c3620e8da694a7128c7b24a4d94a6293424c8b0c94a7125424b8a5293c306240c689e09f1b0a9430b4ba5867e0d0404483d0810f021c5d248c9915e23240d089069ed312e409a4f67846a08ec73e4f658cd643f22c8c2d50b213d8e29583a69ebf1c144824f5d88a63d627adc0b712093d6625881929b4330946d04e1f864605526e5c66b21d933de0f28d24999b372c70f82371bf12b2e6668acb19ed293e1118cde85cf19ac1738a4f0c8d3d5630786408b230a342c8823e9e9b0bcc3264ac9959205227a4c47d189d2f962288be49e6b133c26a84389e670fcc0c94f15807e1aba6a0c57b09ea3502786c33909c132263a689f6946b28d46444bd18b9a172c17d8b96809702fc09b804b02652ef61b68c7e96db02ec5e84a2589ce024c00740bb81762ef22c1c35716b619f40c944db8a2e160a1bbc3ef144902ee5b680bb0d761d0c1a4838d01761ae43b386bf09b610041bb846507162f22785c2f505fe04b21fad14f015e0fd429e4f05a39e41fa781c47708f23f6277fc4d521dd19260ab841101d10a8615a82230c921c8c150431584060af418a4e5984e2031c07846d985ee0ab22cbcb9722ba0f5c72c842b06490e0e1648382828f02dc15f85970db2051a77ec4ab07d2064a77dc4591e192c4658883fe9de311d42008045067a2c425c4c225171239ca766c317064607ba764c6db0e193b1e09a812f059a0552512c08b14493b161408263062e08fa75ec12f189204ca75cc5171ffd3ade1918329047d09ee1af81bb04f50dae216836a8eff16143bf878a9d6b2d6c0cb4eb3895612125fcc30717f137fe2518dfe8abf128c2af4eb181aa0612756c21d05060642262c6530ab112f603f82ef097a13149224ea787ca37aa752c02b0209275e044846a837b06f44eb47aba2c2006c3d54ea1893e0bb42d5864d234a175a0a4c499058e052272cc4ab07a937266128dc91b392c4e29c8b130a79394612a8b189c9b11440c94e41868238f625684849c670f94225801904ee02dc89d4e299842451c3b54e23801a12e425880e286271ac434a86cd0efa0c4c0794e1d852206424bcc9070b0225e270dc18b0932487c2684e178b1e28ca70ac6090cc611c431d4e038bbe064a6ffc5a90c9937ee2c785ea9beb163c2044deb80fe07fc04c4dcd818609c40794d43820e064c14284b101d133d6149846121b9312617c8184982703545fcc4bb03011d2e3a5912295cf00442ad82d700e1270623082930bd5157e2d7864c87bf0f7c2af48698b7e46823b5c3e7138117a678d8fcf039a338a2f2c45503250a1e0f28d6681630fbc058411189e20442098c291051a0a1c14985e50ed617a426784cd097212dc2588db502622b9c4178c2309f621a2573c4eb0ba22b9c6058823019220ea573cae717f2005c41588471a8620ea5fcc81f1022350c4014ae7802a0ca45fc80af065e2b9c0dd81ab1c8e23e42d788e695cf2fdc7198e4d1cb208dc4844869802a13ac2e88329105e24d4493892f1816005c4028bf9015e2b9c46d832f0a8e2fdc0dd8e42826317a426685e5050e12dc27584b10ba20a4c6da84b90ed6001c148828d10d200c45fc84050262248a434cc491932304c4348c4a9893) (q (ReplayFast.packedGroup 6 0x54443945a98016038c10180c117d6298c2d4823d136a0ad4202810902a116a6531800b025a27cc08688730b5221ba531c94b0b52251a4f9ced3083a3b5a4dcc9f30e5d2276391811701f609542cc816709d6002c0748a15134a04c449184591bf6185444e89b914a710742108e629373399c2138d41036706cc7e646dd8dba08d411b8e128dbb1b746e349b5923216a44894723822e1c8c4da841d1f5d26d639181170b32059c4dc8267136a28544d281b31a82397a50ac5a90b5a24d24d2c9a50b5e24c24dac2671cea26d46a089350b520d5449849b982ce13ac0058a148e47045c0b384eb00161c8c4dc8a1581d2038c1428d470c3a080c7d549b9931a13ac13389270b5626d44c48357113a04c422e86151bf625aa4dace7504b23e0244ec35708ba26e2391c599131a045c0b384eb001626d439180e901c60a146a3861d08ca43147d74723931a099c49385ab131204c444e8722936b269c13389270b56262422c896a934f002c071845b12d522760618e5e903f010c7d64723820620ea0b4c28914c5045e0b38fb702ce002c0b481170e4615b43f3c26712451c8e00581670e451dd619e89f524351c8e12480e90baa39ba370c32b1d39175612980fa822f059c00581690b32045c12480e90baa207c49e45d5844639bc06180c9107624241aa8bb884070d5c22f89b8822f13ac30e81690b32059c7f5833d12760cac7f084831dbe045c7938bcb180105a62cc8beb02ce002c2f685d5134e05a40748935124e24741798f4d0fce1c8c7378d411c6e23ec15a889d02b20a8a0b4c4eb134e187423286170baa16640b3800b0bda099c06080e3050a116c1318dfb13720b7c0b48fd506723fac20087710e3a08a408b8d8e82d32fac1018169131a252c4d286e10dc611143918775085210043b8871d044a0ad415149a782ce002c4d3856d8ada03a24d3c5d50b32059c13389271cde350471b88fb17963c9a44ec32b1aca3f841df887b9fd6107c7ea4849845a08bc6e545d58b32059c005824901d2175240fc0c91cdd175673780c30192094c41d8f131c6e2124484459982ce17b4446889d0baa099c43f82ed0b5e157c3f486cd0b32207c4d388231816111c1388e5901e6396c72381bb046a21d443d82891429269e0b3889d1112175440f888d04ce21fc2d78e3710f639bc446826710fe16bc1298f13109308d46e4481f911a099c43f85af1f6d1666446889d02ce1754133887f0b5e2224275800b000e185c44185991816208c71b887b04463eda2ccc00b000e220c133887f1cfe088c43d859904851756444889d111a128c0b384eb001617b40608bc501d2038c43c8249050a116c1788d470c2e18746fd8465113216a42228dff0fd21a4c3ba84290baa3eda3f5c52d0ab1175620087710e3a089413c85d5046e3c9a2b6d19b1a8d102e11a8de8836727ac67a416782ce22240d990e30b1e116420441678366438c09884eb0ba2169c00585ed02ce0bf413080c101c611842b684ab03261694205897f090e0424101440b8016038c2c7840a8adb169c27585d121c604c40d9816700160bf413080e308c203042f6861d059e15b22d2c3b1076607ca0b3d0e3036604c427585d10b4e002c2f68167062e0b6c16782610182038c23084070b49059e5f581b321c604c427585d10b4e002c2f681670fd6183c17a82a904c20644084812f018207e410188f911720bbc756821b02d2268440f86e500fe0f9c34a8097009245fa3f5c16721c606cc5f581310b4e13ac27385ed0c3a12ac2ef81931dfa0f6c1f683ef1bea22b42ed86430a7a441400a897f1e9a1fac34a88e31bd620322d2c97f040624ec086886482cf438c09884eb0ba2059c060826105ea187425585a507da380a2d2d0e309d6174409881670182098417a861d0956313c0da840f89ce141a0b3c5a521c606cc34c840f011e01e40da8591026213ac2e885a709ce17b44248167155212ac627850682cf2fac0c482f50552064408482170406059c48c88f913422354373827505de19c418a484987de087c2ef819103260bd42558aa88d3313142ed85650c8516960d990e309d617442d385ed06ae117462784ab0c3a0bd42b6c2a90212080c6fa897e881f438c0d9840f036a139c0fb856d07163d24283456d97d6062487181b30b2213ac2e885a7001617b41c4861d05ea0aa4084812f0406246447c89a104ea0bbc33881690dce0c5446a853700da0762207c3ed0bb613ec32183570a561e5a202c1690dc21c8c15141b3a1c604c427585d10016185c30a82f504c2038c2308efd036504a60948fa0836713ac2e890e30262185c17a8261018218542d385ed1f4606cc19182a9021204a4202840f04062354439858d134d1016443896904072fac17986988367080c2a084e721c604c427586170c2a174417a8fa30a7e002c13080e308c20e0c0f891b50bb610144bf89570366126c48241b38366149c2a388ce8a4f1494293899e89372d345cd448187de00d21b3c56b20050d766cb8ca9073635f2101d0e309d6185c2e882f50262098400580e3040613ac30b861508c20d7419190030ad626d21aec131032215b41b34203a1c613ac30b85d105ea04c4130800b01c6118427382030a9641b2101d0e309d6185c2e882f50262098430a8fa30406139c29f800b01c61184202835d06ce0a9424085071e92) (ReplayFast.packedGroup 6 0xbc4e049f389ce140a4e0c4e7080b0fb428140a9800e19640c880a9080921d645280c910e926d6439829d1cde21cc0f0811709d6269e32b85cd04c20a0c0de489d81f633dc735487b87de023a439c1e1022e002c07480e306020a1413188498b82208e27383ed0fcf0fac28147098926123c431429d822e002c2d3829d01d21c2407147c989ce0fa41f685388dab01fc692429d8b4e099c0f08b5b00361c8414e8a531ccd195610881ee853b07845ad87c90035078600d84eb00160784074829d0caa0d5c36a84610b9a1ca6394810c8f93348c7cc47298e421adc22d89228e4706d458c410d89d611842e6835708b621ec73f8e4715ba2ee4086472197ee1c847ca841f1f3d1c8621084271f1d1b560cb81168d6f095412c8d508cab0a7408b845f032d17665fb8d991cdd0a7608b829d09230d5c1b48eb4853b0a7408b81e104fa006c13c800b01d215d408b81e104fa006c13c800b01d2354473f429d83c220bc248893104fe006c223887f094a176427385090a06087408b827d04f2065c2668bc30aa2236c33383d705de0c6403c81c502da005414e86e28bb3006c0f08279022e09f400580e917ee39bc6a88255032e115c3f345c5843607122a5cea304aa39e2248c11703c209f400d8279001603a40cb82c188ba11642f1835715ba090c4828f67158509f627586551c06173213ccd411816208a0f0c01b022e002c0f0813105060a0414280e304ce19540c984eb09ce142422b83710b4209e448288ad15863d9c60342799112031441c420990f2031441441e1822e0c0400584e704c2098c07186550b82064c0b2c45f021f03e45d68508821b08d4482401b822e002c08780e901c60c0414282630caa006c4d381928037045c005810f01d20c04071828504c617044c486530b4e043400d81bd02ca07120dec4e70a120fdc2a641658646239c446800709ce3ab410d8215130e204404788cb176e01fc4ad853d00e6149402d8ca680370f6c12481df03e62d3c0f8821100f20fac45881f91022253c13e86b70892006c3e781bc821b045c005810f01d20c04071828504c6194c10188e7021a16a4077c0ef01f5043608b800b021e03a418080e3050a098c329820311ce17044c480c1111a13ac27385ed058224f40b28109021a219c41b898b14c21b54104416581f60bbc0b28909047a0b4c12182b305aa219c2bf82a313161714029416585de19bc0c48279056a0a8c39487210dce1cbc0f081648583262427584e70c16152c4c5859d041324242c08b9f1e49080e24881f0821f223408b84eb04120b0432b8261124e1734101810e8b53028404740ef81de3552248c0a9000e083c202c3eb0069043e72f82c10412045c32b8261124e043c49e888d04462424202810d14c2219a202c2c10412045c32b8261021e24f449382231212002c7168a6102590b0613389270582262420284910aeb03ec12a8e6e89230b044c48e5f080b099c20242038186080a160c267124e043c49e888d022e002c2ba84910c12260c09a82c102362a32248c5d304ce249c49e84eb09ce262c2d489090b3a088c2c084908b5322341338927018620ec71b896a8aeb0824087893d111a045c00585750c1217642d48a61025a311c43345a99316174c27584e70b5224222ecc267124e24f4446800b04462424530812d10ce0434172457584ce249c49e888d0016260c09a82c102360b9671582551c610826446810f127a0b940c4811709ce0c64194826b026226242ba883b0e46242414488b10412176415b82bb1196262c2968504841307f410488e71b46261a2ecc44d0cde45cc3e482430afe1762391c575107604c44c4866f06520c64446810f127a0b9408b82b50e46099c14185a70ca622c40f888e703fa052a391c22b0aea20ec0988989021e24f408b84eb09ce249c60585cd04460b04304898b0b5316745ea457582622624087893d022e13ac27382850516249c2e6890904460b04304898b0b3a160473e84919f0e096481642c1927a22340058983026a046c7758e2f04b23b020b3d1df12d5043e0b3811705f618444c1860b131612442f6810f0aea26242cc892702c609841c1826b050a242441d82c1089a19da2ccc0fb09d6092412982590b9a3eda2bac13104c21016605820386aa20ea087c0fb02ce223408b82fb0c22260c087860b131613ac2738203124e302c129825910763b3c7db82a50b9a1954098846119ea06440c9836f038215d4283420384ce058c2e08383131216044844167911a045c17d86111306043c305800b052e399c72f8e351c5a04bc0b384eb09ce39b4101892704ce170436a42039cda397c07d84eb0492095473785db0b99043e084810f05520b34433416794a2425208bc5990406263417981170e462fac0b3800b0bda03ec12a892704ce030407182851a8e098c49e83170b52242415a8405021204340a888668b530a1455c82628407045c391859917d6059c275800b0bda227413380c1178a038c1428d4704c6185c30e82df062e0c6c10185a91382164431981d710e626d442488dd11ae0ad42028109021a054442948498182212447f88bd056e1014084810d02a2215a424c0c101f6212411788c1080a0424086815110a12126116866b03120af40fd88490e5e079476549b59e36107478f487381822fac4a588d512320af42028109021a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1682257c4eb095e12ec30e4677826209ac432897b12ee12642c0867690db2ff441c486389d612ec0b985c904cd18be00d84b9084a009c0c98131052a13ac27382430c5e166c426c4570a1118be2128131000e002c0728319003606140448031155a13ac2e6862f0c1203fa212c3190036002c14180e5084a12e455b4849921223ec35b8720884b001c00582890506039427581310b9a06d4190832903ae009c00d806f075a062c212860919f2333c66e8cc1196e094c50f442589d6139c2f68bf9021218bc212859d19562b2c5bc8cc8804f0fb401347e786420c6427586170c2a04ac154402787de009a2afc7f9106d149e19181f0804f0fa4013449789d60ab410a861705b2064208bc3171c09009e00d8027022e1f7c09884d509d617b43f385d10bd6202c42481d9109a062c67581d90316149c1ed87dd07d633a442889a1130e20644a9895f125e2b4c436866b0946063c221855f092e420a428c52512d2151c470452789d6174446a88cb117e16bc68787dd0ef1062e293818b1189213627587f902a618d416686169093001c273807300e20b5c0eb821507d6141a3f3c1170262006c00384e705fe098406a87e707d600cc40ed1050a0d202e273884c8ff313ac09281230c391f9e00d82ff004e1f7c5ad84cf0fce07dc3a981828fcf001c00d811702620bfc13080d507d600cc273853d04c6009c275816f1a7e141c0e28323142d1f7e273855907720c0c1f581ef041e141a3eec08d03e51de646a88cf0a8e22ea308c2ff23f5182630489a51311182650a898d0b56249a2d4c2ff0f5915fe13f8f90813f45fc2c64027804e212404f441380161824305813287a7214445e80b7104d0a86188849a8317149c2bf8850822b36246bd8391194d028e1f7800707d201c204fc02700360c1c26a84cf09d6002c2e68131013e182430580a302662f6c556841300360c1c267800b013e182430580a302662ab427580270b9a164409883ed09aa001c2f6811505b206441f583d2822b2a9408a83e90b51045646788bf10a223043fe88bd119a19c410582e10316045415045a989ce14f4003806f001604cc533852719ca337c67384751939149e2d480570a4d16a63fb805b10c5028e04f8609154a009c3298b5b014607da162c8050446201a051c4eb004e1734098801b060e027c16d8191014620dc0b78155058a2c3432142c5800e0e940e88072813f006c162858d17b616a4308809f029d184600383e900e6053a2d4c01b15d6163627581250b51149e2bf880a8623149c188457f945a01743fe44138142041a162c7c90ef2184401383ed0ca617b41f482c487a708541e942c596b60f6c0038a8f00ee0fbc162880b12be256c4b2886312ba28743388523145a12742f48d070826386a162c00700ee0fbc5528b5b0b1a07dc03c857f10a221c4102852700b60b141f0458d903220743fb88150ffa148402e8ce50b1a11d4683477989d6186c1f680270ca62d6c00d80070bda0fa41f787c900e207643bc80790fba202c4af896510c628742918a2d19d11f76003807103b21f743f38851144e21c402d87de8fcf07642bfca2d0fce15fc46947e783b228b416387df119e148467447df840a149c1f047dd83b2206440e87f70ffa14844fd47a3945a259a3bec7fd0032209a3bccbdb090607da36ac21b16d51a5e04d820b03fe23ba316c21303e1009e1f680270262045a2d4c1230c3515fe2938ce88623233c29088d285bb0fa429e42bb818e1762013c4cf00361b1401383b917b5009e1f484cf00361b1406483070ad60fbc00384e7004e014c0c8863505ae14e403881d880a708541f58c78804f133c00d86c501920fbc003807300a6049470f802680a7133c00d86c5019215fc183862f00a50a762b5811789ce1f9a064c56b09aa0fac1b94053800e01dc273856b0a7a04241f7854116b60f6c2f681170576032402988630fee21444f7829c80a72b240298a2d0fba462440c40c9821213542f681f9061e0c440c8826501920b742d485eb0b262934635862c8c5f002c3bc860902650aee273853d133e20744b282bb11a50a762f4805b053916a64a4893910b616344604425922a240c45e858d10ad0f7e17082a087a700d408342bb80b614942f4829d9a1a107468341e1849e436a0ded017083e408a08bc9871022262c61088670f461f5c02940c98ad6139c282850306de071200dc01b053a21cc0de80c904ce39bc1aa8278819321cc0f08b5b0036045c32b865301920fb41e982bb041e07c215dc3ef07d60fa41ed84e70bda21ec0fb8aa50c12184429c82bb112e221c44d85211cd10aee21285a905761b5446e42bb894a0624692807f11be238447a844305760f7a2d4c6d511dd109625281891016202440e880708860aec40c83df892a19c4290921f0c5d0f4e0f083ed07d6103a101ce571c8606ec62940c9822e06f42e086530cae21cc0f08b5b003609e467a8015040616a44d3802f005213f40648879110a1fe444b84430ce207fc0c783db0016001c2f683e903ee221c55286090c22226c44184950a420aec31787dd0fbe1a543d2869701320f7c21283d281930f6c0c484a50192236c497891f100a19c42218ea70d2a1df41f481f712422a9424a86091265269e00383eb090106f643981e1022e13ac4d389b510e6078426a801b04ce09e40de828f21ba) (ReplayFast.packedGroup 6 0x9842cc80f111a60f2c3338608854b006c1ab80c7004e10940c982a508b20aec4568089028e00142738007006615768828508857710940a380270036002c0b8816f01ca0f5c27c8262854b0d5c0638005004e10940c98147003613ac0058463054a05c40b780e502be0f5c1e882630ea6120c32985dd098a14bc8e642a5828e001400380c7166a009c212819308c60d5c00d88ad011200cc88282a50bba1b6a152c005028e031c003801b06ae22b40448033220a05d421284e70a0e218c2a88666818f009c212819308be0d5c230855d09ce0a92002c027084a064c27380c7000a0a962308164800b0aec00584250036031c0b780270da20f442418133054a0f5c0b88193028e001c072826309f228c434c845d08b217742c8815b000a00cc36dc79312091b460638027084a27740c940c7804e10940c980c70c5f0da41ab427d89d6139c13e40c78576009c2128193018e117c22e845701e109f6121823d0c6a166a078c147003622b40ba82610c5d031e0a3801b057622b40ba8261004e13ac063827d0ba1031e36d80070576006c456808900de009c21281930882051c00586790e7611644908133054a099411e81f9109a062c43883ad12461464146894d0ae2031c1f185630f521b44078889b10ce232c02b881081e309c4424886d199a37240788d231ba12136003803300de2134491884910da37246584921800e009c212819300360aec45680890e7611640a386790db600cc037846509060ea40c5884d12422d444914921997e431465e48ad884a009c00583d109063af239dc01b0e76051c33c86090db6001c01980fe90e3208441380570fe921364268cc1186203b465b473b884a006c273830711591b6e0138425032611842aec55d0b33051c27590e30cae09842e6455d804e10940c9845b028e006c33c85988577009c2128193028e006c27584e70ff2163443882bb08c2117c22d823d06ae1684321855d0db51ca6086896a8db713ac01384250326118400d8307028e09842e6845f08b60d5c2ccc72912d515760b783d11c4a055215dc01b0ff2048c0928027084a064c15d846b13ba1b6a15dc027084a064c2ae845708ba006c3fc8307028e21c40c881f90246042427585ed02de022413085cd0cce0f2c2a8873b13360b0415d859910750aee13f89230576232c49e82b705c226e22ccc4eb0b9a1664417484d907620bc42687208583063c160455d80361fe4183814710e216340918125004e10940c983570db605bc130892108c616442ae4921860e13ac27384591df622b633387a58aa2140a2aec01b060e051c1308027084a064c2318155009215742a8827d0ccd157600d8307028e09840448079032207e40138425032609f42f186670c86150428c8c63018e48742ae82c1831a1fd2063c9871082031c160455d8ce2157490e87a51006057440346db884a051c013801b00160f5c23586db110f19e4072487185b61632431c4eb0a5a08641328616909b1adc660825319f11f9e12981bc8e7713ac2e689891262166639086b70b3239ba317c4eb0b9a2132308c1e501f5150e4368f5b105512be2d384610c221822212c4b90035051e013801b028e12bc22f84248977062c67744af828e04c4273828f0a11109625c819287eb31bc3fd8d051049051e09884e7028e006c18c800b064247b42578aad050614240988425028e006c18c800b064247b42578aad050223541418183004e064c0038457011200c43c9873a828f1094013801b110e051c319828d0fce115c25d8192828f090c443862f0262009c00d829510c6064c22b8905084a051c71280270c5e221c00d8131052a218c0c98543000e139c1fa87f910e201cc503853c90e3001c22b806500621e4e3828499907222b400b880c87eb051c01384250c5e221c00d8131052a218c0c98543000e042403780770112115c4368441026209ac19484e707ea153400a852b156a25ec41c88650932450a0a3c027084a18bc443801b02620a5443181930a86115c190832909d6139c0aa890510da051c1d4853f08261724133816f22aa062c6558cb0828f115c0848483115a115c436896b1072231c432896f0342124c5da80c1028d150e4438027003604c4317829510c6064c22b844104d617b42a182670b4e1cec4bb87d70b1a25ec43285810f251f5e296854c8e77115c4824543826218bc2a6801b02de0304190832903aa221c01381310c5e0a54431819308ae110408484250a32001c296852f0b1a29342a18015107225ac098826b01e61b2c3eb8905028e21bc39d887091ab13ac27386330b39221e443862f884a04c400d8283051218bc3f387f90c1218cc20688d38016039427585cd12d620e4491889b818e396c6d08d3b1eb6215a317c00b0506039427581310b9a0c64013801b0976199c2358193079618bc22b884d907225ac15d89228c5f006c25d831909d604c414185cd0cce0ae4212c329004e109431785770aa2006c2af87e68c5f1094190801b0c5e190c2c681508c5f109419083190036002c44d82830c5e1fe48f684af155918be27384eb02620a242d08027003612ec0c984570a0510961908131004e006c27584e7084a18bc14084b90326234c3f3884d0c85234e2128329113615448da489b82621532291c841104e148c422488782622216273850890e702245d9484d909a)) (q (ReplayFast.packedGroup 6 0x51c01685a1195e114c799818a805b025c0e381471bc213ac016831705f20c1c30b86430a56062c6558904805b051c04b81c7000a12d4016819307e6015e0c58cae805b016400284b50302030402b802d054a248c2738453085a013c0a38977000e378401986250ef630fc6df8dd51ba60f4e11b8a4a85870a9400284b509ce0b0c10e83ed05c3064c22985088587016419191ed000a12d418d81830652001c04b81c7054a00cc20884eb0586299c4f9845303260edc1dc85e901be185c321858f028e32bc01e8c411bc60d7c51f42c389ce031c29e800509d609b42298869032618741cf87b884db001c019815d89ce1a6204bc2a509ce057404b82150432141a0aec2a5000e00cc461877d02ba02dc2738243118e164c284415d87a63102063c00509ce18cc14685f90a76113c7994097854a001c0198005096a13ac0ec809703aa2dbc18b83210c6e071430b861b018e050e4348884818f001446a828d01be31e41ca405780b20a940038033058200b400284b50bda20bc41a87f51042015c41381d90a32025c415826d057e031c0ea8b6f064218dc41881c5108a0b84412866d09a2081c8f840c783f208541068219104a2fcc3d58840812f0b4409f81d480af20d43fa83e51042001c01982c100ae025c05b882518de09bc06340b7851204fc0e240978fea208402b8205106a0f940038033058220ac1618c6f104a02dc0e28319064204c40c191ed108601e4418866f012e1a540ae40b7864647b4527883080b30a940038033005a001425a810900b204c4229819303c202dc41787f5104220ac13682bf07be071c1028057058631bc41284fd038a083c42088290ce20ba40a186e9028e385c29143df816e0a9402c81e1104e0f7c0ec89cf0c66150a05bc2a500b20784002802d016e0f7c4e784130bb6150e09880070066139c212852d103910960038033118622f43be87048827001422981310bd637ec31981d9118d0f7e00284b508a60a942df830701be0aee5eb8c1a83c300142298131096a164411e89cf062e16fc06f8bd7086d02de25a845303260f6c098800700660b0405b890111f6215c401859904e2015c063cb3303c102de0988109016e12d42298193038e0fa40c540b7857a09dc003803305761804161801d00321fec3fb81c5016e07e406342c398fa30a411a8c2685770af413b891f10c2202405b8205018f2d246f08cad049e050a02cc109054a001c019802d0bda0aec2a180590abe0874190828903aa0b0c0638955106a247c43088091202015c05b8de10c4a32b2063c02d054a17b408482bb0a86016400380330abe0a2410e832103aa0b0c0638843103621bc2128913040a38ca063c02d054a001c01985ed02120aec2a180590abe09ac144821d064207541618601058219bc22485c50d9e1fd4438882b040a0f7c418812b107a3a844238413018e160442246cf80321fdc40180b71bc203ec312c25304aa15fa300c82f100a216447d80b70c49171607d8c7d089219bc16085950fea20841f281e08b2b094c12a8c928587001c01988bf11a2230c1e988bd104e1df461e8c3f188608dc129877a80b3001c01982c1116a229445488250ff6213c337827f00320f940f0889f00b207620f0c2c3040a015c04d8c2b03c230ba02cc5190a5a14bc45b88ab092a0b1c26880590b29150e15284e7009d109640d886f00b2015c4b08b6511a10aee4f982a58482001204fc09f029d09f6100820b0ffd051e436854310ad037e2df8666818f21145648820805b0014120800501be099c17f82610506009e2e1888480371b7480a8df71e59001600d82bb060e00142758147084a009c0c980c7054a002c25785cd18262f6c273827d005a171430086998abe1422300c0070975171622b8838805b006c183800509d6051c21280270326031c152800b095e173460985c508c60dc40a38027084a064c00280c70182006c15285a717b601e400584af060e13ac2e68c130b8a118c016822b09ce16843828089093100b627f802d038a0c8c0a8886d0afe25da016c2770882005401680f30d9e1a544b9876b1019171618384eb03260a9400584af0b9a304c5ed800708ae221425d855f89ce1f4213ec01b05760c1c00284eb028e10940138193018e0a9400584af0b9a304c2d380c1088209f422b855f122620ac480827f1926166600a801d0032228c2e288028abf009c212819308ae006c183800509d6051c06382a5001612bc2e68c1317b6139c09f8509000e071425dc089006509f613e8904895f0c1c23085c115590aee00d8147084a009c0c980c7054a177c87142a58016139c33c80e50cfa118408740c78036009c2128193000a1a142758bf90c2e060418b831b05fe187406386011f360a942e8855f000e01c40ea84ba854b2fe427585d1000e12bc304845d08b216440a887e503aa062c42640f18d0a1cfa063c4eb003600145fc84250d0a18740bf83bf090d001600d80c70ff20c1c0a3800505ae064410a858d0a5a009c212819309ce03c422e850681e3006c06387f9060e051c00282d7032208543eb858c818f001401384250326051c00d84eb0016139c06382a508ba115c59a85a101e20aec27c867901ca234c2358608857703c4013842503260a941b483d681e3009c2128193054a115c27384eb08ba051c00280c7166a168400d817502de) (q (ReplayFast.packedGroup 6 0x190c6a642bf8962064c21583ce84d300b400583e9058a09a40a783a907123b1a134c2c5000a12c41f4819308aa114c120800709ce01940198699005a0c641948269057d0b1600284b107d2064c22a844f048614aa15fc005096213ac5d1841307120e8c33391cc854f114c44241ad835a03ba14dc33d1ab9085e12188d6828711441fc819280cf001427584a90e05014e00282410286014c10b80a709ce001403381179eba140a033c14300a6085c04e80a700ce139c031800509d614b41618193089e114c22a80590b42051c14d8117120a1e5c1ea842d0ea62ed466689b30a46184447141178286014c10b84e7000a029c29682c30326114c28481c317ca045c2a88496853715540f9421780a60ddc02982170286014c031802d000a139c2f6887b0962064c2298509089e1104882915903c214b44828865057e19da10bc21707de02ba0f0c4e7220a04c42814053828600b4002800709ce014c26a84cd08a6115422880330536077c04781e10a12140c10a91050d8e15dc190807102a238941ea41e1800a0784029429b800a014c228845509aa114c22081e1000e00cc2738885042a44148ac8503063214b436385770c5a23d428c88e111ae23cc24a8a7483c3114400384550066114c27385090153114422984e7220a2f94281832116bd014e0e380050822139c054861f0a5a0b640f0805303be08340eb863304822f5c2838503036a174c15380fb09b23eac14d8fd280a700142ac84c50482065c1b983e900a6202c0eb41e1805a14bc0f082c503be18440478d38858b078400280a90a5a139c120850305b2141c10a81d70262441400a85190962064c1f483db036a050c02484110aa607cc19782a79e3608b626c80fa83c314bc00280a90a5a139c120850305b2141c10a81d70c6610fc09888690286074416f8007220a005428c84b103260fa403883db0b22174c0da861f0092071c01682a70536150c2a986d903e601e40f08c63045a088c11782c50dd225122a9c8ef0ffe238413e8b53228e1a5a2a1c1df0c22023c6b142a789d6150c153861c8a87001401684110c1e0c240ef81f3065e03ec26c8faa8a5f0014054852d09ce090428182d90a0e08540eb8633087e04c443480070a32050c258819307d201c40e88591036a012401684110a5e01e443d832f03c2077c7918dc30a8613648094543846e3fda297c02d03e60c24153c2a714710a6e11b829b22d513de1f48668851b0f347fa40df8d66192c44c85ab10fd02a6161819307da0b0c0c983e902860b0c1468117000a001c03882d703ae0854054812901be1532094c4eb0c2a04a430b40a9805a050c161828d000e01c416b81d7041a08541948117032600140058559098a0ed4054826309ee10f2146c4e7066614e20a1c1d9028614dc161828d0f92064a209c3e907ae0f7e21581928587001427584a918cd0a360ec81430a5e0b0c002414383b2001427581430a5a08645118b6f15360c5c1688f9d0c36185c20983df07f6064c1ca8455051a14ae0a382a5854a3782291cdbb1c1237f408c8daa8827154c59643df89d6185c7ce802d000a023c3e4855103260f5c21586668587114c22889f2828b2204403807f11b9050e0ec84e70a720b640ea8215000a090420740878d9643540a28864805b0b0c1ef8d9b005a001425a84eb000e0fbc0c980ab02862c3c043818317b610b418b861702a23e6c1eb87eb00ed050e0038005096a00b416183ef0156064c1ef8483024a0f5477f842d13ae050c57485590a5a3d8c03b43df858600b400284b509ce0fbc120819308a60f7c209914f0a050f7e0038005096a00b416183ef0156064c1ef87f900ca275c1c5842d1dfd104e0038005096a00b416183ef01560294209819308aa0abc229844f07be13ac00584e71d7a04cc21682cf04ca0f4414484c90b42190a209c007000a12d401682c307de02ac0c9844f07be13ac22984410bda273c30d858d13ae099402c842d07a20e2c0338ab50cee2412055c19308aa02b4055821b055d0f7e1618005096a13ac0c18bdb05f21872161c08900590aee0a382a59b822e7c482402d800a0a9401680d715ae001422a8007006a04020f0c803243a24420a1c9cf000a12d42758bf90d0a185a016c2a5000a12d4275802d0286114c0f08591032627a41614143800e0a94019802d016f139c2778a6e813f001c296852b00e500b601682a5000a12d427584e7016e0b6c0a187f907be027c15d85a10c863894291819317ca104a291c4e70ade140a209c4b50d8a135421591f485770c1c25a845301be16fc15d43df800a12d420a8a33000a00b425a80b7082a0b6c152858f02aa001c5df84e70a5a140a0a1c02d106e02de01682a5000a12d427584e70b1a02dc22781930286167451c82c38c2e0c1c5ed83b901bd050e5368004816f001c019800509d6139c2d1815114720c8c1908617038a050a016c2a5000e00cc00284b509ce00b4038806f016e086429783f303ae064c19084530ab902de1ef8215081d016627584e70b36090a016c02d048600b41528007006602dc27380590b22142202cc005096a016401689e9054a001c01980b709d6139c30b861b060e2f6c20782c30b360fb41ca42c388a63fd406f402d854a0b0c01683df800e00cc2738503012f139c0988bb0805b00145448097038e001425a84eb09ce) (ReplayFast.packedGroup 6 0x7cc107837303e20c6418282f71a9a019c30e863303260fac1db80a1236a3aec77e850300e6025a02ec1b5000a13ac02e84b106f6064c30b83b907de0fb41f4855903be43dc120800700a601cc02b80c7000a10442738bd70a0611c404bcdfb045a17a4463405d800a12cc0c98653076a456a02bc05700ba032202bc005012e0174153805680bb001402b805d08a2114c27387a480bb01741218005089e11540a384530882015c2a08053005a002c2f6826d02aa2784056816901c2241421d83cb04d20c6413590f702521564321809f229e00544ef82bd12fe037c17882f310f1037e33580df0fd21fbc366917303f621e446d8dcd105109a6002802d089e01741218455028e09b40a8816902aa1144229809700ae001c273855f00660294281819104ca09a20b4c0ad012e015c00284eb0506351c2958616815b01741218005089e11540a3826d08a6025c02b84eb15220a540b18283065a0fec30b405d80ba02b4136809700ae00140b482a7854e12c41bd426d862e0e920b4c00500ae0fec056805d09d618545ab8616815b015c00284b30585017602b800509ce0174064845308a21e9202ec0ad000a00b40298057012e0d9c0b4843f07520dec02e82f701161952056c005005a015c04b836707520dec229843f09d6002c05683cb04da0a0c07085cb087509b602b80ad078a00140168053012e0d9c0b4843f07520dec228805d08a609b422781c50b122a1416240ad80ae00140168053012e0d9c0b4843f07520dec228800709aa0174229826d09d602b403b852f062e2f9432184248a5f001c0298097000a00b402b836707520dec228843f08a609b426a816900ba02b403b8559229e13ac0e18191059e2f94212c61507130e241d3405d88a2114c22784d509d6002c003806f006610942af828317ca03842e583ad00ba255a1bdc19307720dec204443f86ce025c02b800508aa032414683a917da15641bdc2f706f50ea625880048193015c00284b30ca603240c94367800a0ea4153845108aa114c275861d0c2e002c016812d00ce025c02b8a6d04da0d9c29580e1087d14ae3d6831707f50d9e002845108aa114c26a809700ae014c0038295090e0a0c1e28389038a01dc0558032854f13ac30e806700ae064c153831706460d9c064443f84ce090c21f893a80bb099c1218de11b9223ec42c805d195510fe4828c3b12450b16003807705890fee5f286428753019c02b80050587194c0648193089e0a9612182a484db0ca410d826c812f090c04b42178cda19bc4d14097800a090402b8005000e025c1918217075215a410f8643006a0b0c0c9844f08aa0fd47af43a9842e0014258819308a6153210bc4cf09aa0fea04bc005012e115410b83210752064c0838437800e120210bc005012e115410b81911eb2015c32c82a705ee10261f68558842f085c04b8057000a11545eb8131052a0b762588436854f015c02984eb09ce185c321856705b90a562758a0c812f085c14a8005012e06441d482a707f7015c63c819287530b0c1678066874b0b6c094429582620a5204bc3a5000e00dc04b854c874b015c32c8317042e001427583a50b96114c2b581110326190c16143a5863200148d0888484d315541844217800a139c21f850882872f5c215842d04cd015e0a180570506001421f83a88287001402b8be7042e0924029841109d6050c18d832302c6098c21980d9085e064c1d2829704d2190c094861508ca10240a38de9215e3782134c4e704d10e9602b800517ce050c18d826302c610cc21781930646014c27584e70c2e190c134c57305b9050e13484eb00ae064417a86170c86187403382fd042e001421f8053005a001c273852b02a2055424183a50a7a01cc1fd81430a12071404e83d4874b01941d292108a5729b4399852a857f129c0b64269862e015c131800504c210cc217819301b210fc12083ef04d9085e00284eb1d6e0a047628383047e171c16a861680af014c0028007096209a402b807300ee0fbc10b83d50ea60e2c00284b102a220dc18b85970251085e00284b1000e014c134805700e60fbc0c9845508a609042c482170642057210bc2170486001c029826900ae01cc058802d000a12c41f7819308aa114c227807702a21d4c15f866705d7241446388e31112248c41c897712fe0af40fd82eb0b5619bc0a5421780ae001412084b1000e014c134807307de064c22a858908a6139c18c86988163022c0f94057800a014c13480b1042e2f1c0c5824300ae29b44828cab159608ec66442178162001413484b100a600b410b8193089e11541218147058b32bc5178864842f139c1f783ed10f6062c29e8ceb02a622ec47788e10a4a126c10b41538c22328a058c269000a0904029802d09ce0fe416280b106e6023c0a9855f038a21a427e831b064604a429e864282a70014258824109ce0c8409881530a061d4c1f683d486e7083c0e2831903e10b161fc826900a60014275800709ce14bc1f6853d03820dcc16281f086e700141fc80070482139c02982690a5e0fbc019828f07da13541b9802d011e4524002843503ee1d4c0a74553839a3fba2a1c87700fe1ff2297c4b10482064c22984550066086c281857722fe14fa291c035055e0fbc2f243f9800a12c412084e707f2125e22984958b62064a1fcc0050753090444242c5862e)))) (q (q (ReplayFast.packedGroup 6 0x17442fd85f3049226543cd8591119a24340d086f68d671a5400282450db61b1436886dd0db2260c7d7841f1cbe002c27383c7096e1ba435980e30aa21be6230845f0a051ba61838bdb078a2e5236dc6950db63b3a359c6d1000a13ac3308b951a2a0c5c18c84590bba08fc35989048dbb001427583bf077a0eec1ab80ef03e6313c47588dd1a2a17f433088f88da31b145528695000a091436e86d9077e0ef41ef86d08dbb104434a8ecf0db6429c7d746db88ee3eba36cc695000a0914772864320221b4e23b893e8da3305407781f30d9f23e447585fd11b91b2e00284ab09151b1e6c88b728d8b0cdc7d486951afe3b3c72489fd0f291ace4e28f168d5f090c00282450c86006c47f46979562038a34ac0051f710006001800101a6407a342c33716c119de19b877e8ce308340f8831703ad0cf621a80e8866f0cf419b8fbe8cdb0a7c113466987d6065a297c3b30a5d199e6ad81e51ee519567ba81e51ab9192e22b84068c873eac6a58ed28c6b0c640e2443185ee0aaa1efc43107bd18b60028bba8c4b10b40c9461b8a221aba30bc46b01410df65ad837d06ad183e0e68ce68c033f942878fec873f0e7c0c940619f7e3f9478f8ed700c237a22fcc5f70082106c6aa8d5d019634922fbcecf1c5a3b5c0658ebe8bd739b47da80cb1ef502b665180ad1a71134604e8ae68293134452e81488bd309fc07945e5842a38722e3c69301cd171622b81928b6308ec53d83468b3b145c3ca45698ad215621fdc0450a2e364219dc33b07f5166602183388b2713c4674458d883a2c9a1d5c1e51ad21be41d54585800a43a22b9c0110de9060625a80d70301157619f8438804b0094014882b001d154e228843889bf13c426f408196162c9c34885bd0102418a2a1c4bf1c7a04d2297c3c3032514ae0018f1e8a4b12e40bf44e3808218a2256c51716c11256921917907fd10fe22a8588830f061c4ff4417807a1252049c0c9006901d620b8fbf012601d420b84ad0aba0ef47788fbc812714ac20b852f0a4a13c42718593087e13cc2a180b31d1a16c40494543887e105c297852509e2138c2c984f300ea3bd477b83bd0b623bba292ce4f01663b0a271cef301663a2223ec2550a49049e2988a550822174c3c483fe812701d420b80931d063a2c1de8e8480eb154c2a1852b00ea105c5a0407580ea15cc20b8127230a1c5c83490ab1edd049e20b84e3024e150420b84f116b9049e1248239067a394c3ca8b2b1dc6119438e87810822089c2c38585052e187c2fb85d30b5a049a03ac47d0aa601d4256456199ae1f0203ac59900ea16342b0859d0a5616c619d85110f2a1bcc20b92431dc606ec2088bbd06ad167627984171dee02cc2978e8c8ac316342b08599882e2d122cbcac10801164e20b80931d0602cc776458d895a0efc20b8fbc8ae7105c6ab4567808a1aba2b0c5111399157620b8fc2887f105c684843f1e55154e20b8fbe8a87105c7d4452f882e10fc7d4452b882e378a292c7af233d134e12a879889670cec2888794895b105c0498fba892b07345c3443f887e094c23ec4171edd10fe20b8fbf087e105c04984f308fa3f148cf871b0d7a378c11b8e7318fd11f62798b9f1f762f7c4f5443f89e6105c79d843f18d23d046e28239171110fe20b84f31e82024c79b89eb082245d46e2442596721aec73943fb80861a2a1fcce950a0506fe0df8d5687e712e455843e180823572102c20500b60f821d4c4b116450e963838560842308341088a86862712b470a418d831a0c4a19cc33915c1042e138810a872713cc6dc42a5881a0a920d6c1ad1a710b961c982e4873314443e1431584ea0c521c9c0c1151904e619c8138871f11f4269437b8682291a15fc2f3057d0d9e6d38efc86bb12e45d2430589ca2892162c3f31ec50b0e2bc8d3e857b0bfc75842a784262f7214dc0b313550a562798e9a84db0b3c7aa42698af63472116c33b112505a619c89b68253176c2bc84f30b360b5474d41158b9a12cc2e540df8166038a064c1d9042a4712063c33d162102862e885cb1e6a12d42298192812f000c7de406786060bf40704057800e139c01980b10aaa140a016c015003200741bb855f0ff5001602b84eb000a00b422984e7089e166c31a85a107f20a2411e405d84e209fc498405389ce16c2016c02d000a139c12084b1092900b600284b100ce077c02e802d000a10440c9887b012e014c1cc8465090602846b085450536357461983fc814303bc00284110c223b6c7f380410da5014e016806703be064c43d805700a6031c02e800707de0fa403980a10a86184467585531e45028669c80a102a602b4462811507260e6c6bb40ad839a357a050cd971b162dd4675409f86be38a204bc02d00ce064c02b8053018e017404f80a107da077c43d81b5000e225c46787f312be0fbc0398097103102860ef887b1745027e02b8053018e064c033805d005a00141cc8efd03be21ec00383ef07da01cc44b88cf1032257c03f805b02a60d72033c05700a60014033809f073211f40c980c701420fb447740a183260e6445d80071dfa0fbc47087ff00e6149402d8ce8813f0014258805300ce017402b802d0326031c1f7887b10f22e8c3ff87f1117606d4003807311c2025e02d8ceb00b60e3c6538cdb00f630d4914406780ba06d402b8053000a1044275800709ce) (ReplayFast.packedGroup 6 0xb400580eb023603846da8179172e252c0a181930766122c36e418386563f820a1c0c10bf600141228441085a10bc22984510912251c49b893f0b56050c0d181831df240fc23b903a83473c0482884772095060e138835f0b29050e0858f8b06be3e5208dc005048a24742fd85d500f5045e0028245129600b41d9848b127e1c942a383ed128901ee0028e711c5a0914733847714ee24fa016c005048a002c003807b0286046c58781831066220c0d1891d018600b40f98208805b01ec0028245000e002c0c188330286046c5878883034624740618241126e12c408b84eb0762064c22983af11ba43dc3c28057005a172c64c8c4a875f00141228183023612c408b83b10326114c1208007077a01ec00588330286068c49b843b128e150427585a70b9615444a2820107c5068e00282450306046c258811703460ec40c982bd889e24ea0d1c0050286099c08d84b1022e104c244838a8307050c399811b0822045c2fd800501f6094c0c182bd03e61c1c0f281a311b6190c13383af07bd0af60c181430e6617ec07d82530236104408b8005077a020432141838bf6001438b411b8286045c08d84b907820ed40c182bd1a650ed608b811b078207cc25c814300f6001412284910413227446e411b866e0824005807b156200141228489076a12443218583083e260c446811b06a63b8483885ff0f19160e2fd80051dae0a7c7f644918016001c2fb8832876b050c03d8209022e1dfc0c983b5078e1c1400283d7048a1ccc46e8007001620cc2d3854109d60fcc2e489470aa2251410083e3126e171449d43e387c6258a1f9c45912750f1e27585df0b990ed600284890412002c03d8ab1028617ec1228267050e1ccc49f891d127a0b94390854b04aa11dc7544287981609e441d4209801601ec5588143022e001412284eb000e0ef41ab8c4f1a2a198413386090d3e060c4198c0b1cdd060e0f9814300f61ccc38386110411050e03d800b07e6045c3bf83b5096201ec005828701c2060c18d83190482064c439845302850ed6258807b00160a1c070818306360c6418b82410bf613ac00384e7038a00cc1f78193047a054422784530b420aea143c1170efe12c41208193085a10bc229828705062212143c4b10326114c22784e704820924208807b09d6098c18b831b02862ecc0da823d0b421abc5b380fa828701ec00384e700660714284411780f6002c0a18117099e2d8c14383b501c50a1e03d811707d60fbc0a180fb099e2d8c2fd8705078e0a1c20886c4876b43dc005806701c2098c2e18822850f050c0f98117076a0fac1f781df00f617ec00282450e0a0f1c129891d0f9e190a08bc14303e6155427382870482045a1eac19308a6140a143c0fb000a050c3c2807b0bf60914275800b050e12e407187050d8a174439986730dc10a1e07d800502861e1403d85fb00160f442d28ab106ae2f141338c4f0d8a1b420a1c07b00160a1c07d814307aa0fce1f980e287ab12c431283d082870a1c36585fb0b06094c248824109620f441ea81430811124603d82870922160c2fd82530d961b6c41e892b1306099c06285a5097222422fbc93d018a220a2d2c4eb07a20f7c72285c8892301ec3bd84910b071ccc38144918d960a1c0cb8eff01f617ec002825309222674204c6db12550f1e0038033000a09140058733189a0eae41989370032201a15ec0fb0bf6001414f87070e660eac6b34287850e01ec1f7800707d600cc36585fb000a091436d8789127e20f44a888150032325a143c07b07de001c1f5803307da133c273818306320c6c5d8407b801601ec25c8bdb16c605fc15e80d70b060a1c39f840903ed0a1e03d8bdb09d612e40bf80d7057a17445b182870bf603ec6998edf078e09541d8873b11b501ee19b8287000a1e042d280fb1a663b841e383ef07620ebc76d8ed30a26079443c87ff09c201ec4ec43c7800a3b8407d82450d2a17dc1e3819307823b6c0f286ce8bef0e2c1c6845508be0d5c7698ed10bee03e45ec8c588b4b1e0427381f30b4a15541e086f903251e0600282450d961b7414387808f131b2c69986db112223ac03f88148f0300145b980051daa3aac77085170e5a364236cc6db11d50a1e2fd8005048a0a1c36586d9127e0a7c7f18ef11fd91cfe0c983d108aa117c1ab428781f617ec002877f0d2a0e2c1c68287053e359c7f680410e7e064c22a845f06ae190c5b980cb16121ccc07c8c968e7f00146b384b9078207cc38386110e7e21e2143c77f0d2a03ec0028245127e1e040c983c103e623743c48477050e3fea3c4c6551fcd1e06002824508b624ea3bfc005099e122455247178e2e359a3bec5fb09d6002c2e880e90e661df42ea89268efb107c2138fea8ef700140058bdb01c62674070473f81f600147708287023623aa39dc6111db51cce2fd80051c5a0a7c7384717853e34ca383c5fb000a3b6c14f8ffa84130824473470582c60502381c005048a123436ec93f0db7001436c8ae31dc11b66781800515e11b463048e6e8d8b302c129827913e11a7e2fd8aa31b2a36040658d2e8c6b001c34f80330c691ace18d821f0d3d17ee2fd8695800a29a2058c00709ce140c284855506e602c401945c587d617122fdc6c50d2a0014122838b0da21b7436c86db127e260c78b8faf1eda10747db86b3066e001427589970b92)) (q (ReplayFast.packedGroup 6 0x5c06a870709fa00b403c85fb000a21ec06c81970286064c297832f095603ec32185830efa09243c386d905c6078c5b686db132e224445984010cd60afc3b886df0e3a191c11240d9802e001400584cd08a611842ef866106fa038c32182670ef9035627e8017005a001400583b901aa0f2c1e685510c86064c22984610efa038c2ef826681ab00b41dc80170bf6001400384b90326118422e803701120fd403dcc9718b1018e2298005001612bc25f4017800a091400b84eb00c601ec06a865b005a0ee40c98efb1275035603184eb002e172c2e8845300f60a340164063802e169c03d8541005a01e400282450016001c06c830f01aa251c073899d098e252c4418063094e237432881ed0fd21fb437382bf0182098414285c71065035600b8005048a170406a894a81cf036400b807b000a091427585d30b921e142a888dd0402251206cc005048a03644a5801700f6196c0168005048a12241e286dc81b3005c2d3807b0a8200b403c85fb000a0914275800b000e1914335806311ba07b406a89470b92131c4418189094e0bcc32887e90fda1f8c34986e7057e0304130826b050a0a04397883311fe08cc29940d580f600b4002824500c623740f680170b4e150403c800b000e04c42e18261127a030425180d502f6220c1798ddc81ab00b403d8ff5000a09141f940638c8a005c2d3807b0a8200b4002824505e20ee41e283cd0d96064c49f849f0ca21fa434983f3000a091403d802d079a064c00b85a709d6002c00389470b9211540738832802f01ec01685fb000a091400b84bf1296018c46e84b907720bc40c983c5011211043658807127e063c0ff80d5123a131c33c893d04d604c4140875b128e298c0c088fe81ab00141228017097e252c03d8063005a0f14365893f093e237425c83b90326110417885590a8217ec07d8255049606ac32888a70fd213f434985d7128d018e00b808d0059005e03d8005048a005c4a58557000a091400b894b0016001c441807b005a17ec46e808f10f60f141e68551032e1b2c5d38663128a110449f891d06320c6c10084a10baa0014122891d11ba0bbc03d8541005a01e42fd800b000e05b437186e50d9a1c440f4824b0356229c36a81c5141220ca00bc00b000a0914003888300f6150401680790c8a129c17980d5022e247413380c1057e1b8c37286e70d9a1c443f6864f002e237443d8559078a0f343658193127e17c44a4852d118207ec0f48063127a038c2308a6280c701ec01683cd032611040028245078a1b2c49f83cb018224740058007082203642298833128e1d6c39a827f01e61bfc3ae4017801600141228007110600b403c80d5022e247413380c1057e1b8c36686e705e619ac0c4807b05fa2f140f582630f5a036419081310502229c419894711fe11342f4831516fa005c460885b100e018c0ea4117800a091403d802d0b5e16ac49e894708a60a3206ac00b000a0914003888305e6129c03d8541005a01e42fd86510fda1b9c15f80c104ce175448e407b80f600b400284eb01aa045c2e88785096e2e54183887b078e064a08bc005048a035448e811700f624f4016800b031a252c2d7811b078612e407486e082370014122807b127a035448e818d129616bc09e811b005a066c297818283370014122891d022e01ec2fd800b08c203941728ea91d461224369418d896e198209ec00505be0bb45ca894a8237001412280d5128e046c418807b127a24742d68273088a00b42fd800b027a03a4046808911ba201c0c78f27030607fc0c0852f11fe116c5dc41818cde08dc117819a827b001412280d5123a045c2ba85fa82370014122807b123a045c2fd800b01d603942ba40d5822e0014122807b127a00b42fd800b000e0604046808905fe046c46e8807172a03540ff894b106619ac178818d04c61eb40988281114e00c44a38a6311fe005c09e822f18e10636002824500f624f4003800b0302046c06a8833088e00b404688dd05fe2e544a582f10946022440381ff0972045c03c84eb0b4e3454627893707ca006404c86ad031a1f8c3b9864d0852119c244893e83030014122807b005a13ac00581a304123454098826101c6118429781808413002c8ce826683470014122807b127a002c0038883094a045c016807909ce0b7c18b831906020bf40b688dd011e1b7c37387ed0346099c07186950daa24fc104845f08c21422104c02d0a5e1b6a0d1c94b0cd624f42528189000a13ac2d38d150ca2151c4a284fd0586229c11f863f03fa23fc6d68618822f0014122811703031b2c36e411b84ce13ac5fc82ff0b9204c413041178182001412285fb01f6094c48e826700f600b4275852f1a2a04c4230826105fe124203dc4b1022e064c1ed8005048a01ec46e8a19129619ac01680790016001c297824107de0fb41f487dd091624dc40389451272220c49f818f0416123c253811b106206045f7914508921ab44a386df02620afc0609148830324e4273804900b62c4c33888c08237063c2258019099644c43b54117800a091403d88dd08aa114c22880b080f700b4002824503be01ec26382bd028501ee0ef802d000a091408d883108aa01ec0a184b50302064c1838116828721ec7ac407b800a091408d8831123a077c01685fb04a606ac03d88a701ae0a3c36a808e82370014122891d05d2) (q (ReplayFast.packedGroup 6 0x64c22a84bb0133121409a402d82620c6400284eb09ce00b42e58b810a0500b601680990962039c0c9844f1071026609884e701321422073c4b109aa0edc21e40b1993231ec6254099816e04c419083190962001427584e70512140c1f68b810326172c22785a10c7e03ec4918c99016202640768e5e816330947008da08133001449d809911f6246448a825304aa17cc75440998446248a015c02b01f5018e05b8d30805700ac2588411000e13640da8523082200ac26c81b50f9e018c46f84b109ce00b4414809907de0b8204cc01d089609bc03c87ff07ca081c04c86b10d9a03cc1298c7c80c700ac2588411000a13ac00384e70f0a022c07d87cf09b209240da8035005a31bc64c84970b95016610780b102620712016c9db09620014275845519ea43740c9832f087a0c641dc8da8805703ec0158063000e00b446e80590976050c22788e2816f001409e405980f212c400b8109000a001c22a819302860fb41f483ef02ea04ac09188ef006a1ffc15588eb10a61c2414782ad05661e8a016c007011600cc56b80348057018c258800509d6039c01584d507720fb41db83ef087a01643c283730b9633d405b83f50059016600284eb11ba237c46d87ff17a200b467a8019105100ae07384b1000a064c22a811700b20efc01584850236237c41488db1932007400c88a10ffe086c0e2813d86320c84155411b800a02345f440598962064c227845508a613ac2738058822f12c40c9845309ce039c031800509d6172c3c288dd0f4a2f42031c06301cf099c2e1882304ce170c07184b10326110422780e70162099c2d388df11e620a43ff827f07ca00641b240e78116238a071c4b109ce115406ac4050325018e14b802b0962018c22a843880c70a5c0158e630962018c0c983b907da0fbc05b82531f5502de003803309ce236c1b9850680c70a5c0158e6308a6113c03180b111b5018e031808b011220a4061887880c713ac00384e70066016605b80b111ae168400d402d9922094c628402b8962005c002800b000e0efc19783b707be121422a8267026a023404484bb11be20a446d87ff0032326200bc005000e17ec016801701f600ac0ef808b00b21ccc12980d501c610443e78643065e0edc1ef845504ce00cc402891f105e006403140e381aa03ec2fd801700b21ccc129802b03be00141ab864302361f3a06ac0fb0bf6005c02c873304a600ac016808d03be0014275835904821c6432183c9065e0f2c627845f1a2a039a02cc02b005a02340ef80fb002e0014005805906b2090407480e30492117c38c832f0c850166016802b011601640ef80fb002e00140038bd30c86035420884d9036a06ec01a806281ab0354016802b011a00143c284eb001603a40718bc50b9211840c9828d169e014a06ac02d0056023400584e7079a12c407482fd169e0a9c283407b851e28da031c0170bf6001403d402b805a018c00280d5091223ac36d852f0056139c471845708b2140a06ac063005a12ac1e186d880c7005c2c18063005a01e400282e3040203542a083cb079a0f14321848903ce1b6c389870f162a429c37387a1083205b444880891842205206ac01700c61c1c2a38545022e01640028489002e2dcc06a838d0e79016600b85fb000a016208bc02d095612dc1e186db132d035600b858307161b6c7294063805600b4031802b11de005c06a8707005a00142758489131e1b6c297811713422e5433083011df625ca08bc017000a15242fe8b8b1dc20474363406389560f0c03140d5805a00141e683c50912018e36d898e80b31d64755404f85aa0162015c0d5002e045c399802d07da00ac0c9806301f617ec0028007011205e45c0813d078a0f2c321816508221154228842f06a600cc2c18749029e013c853909b044630e43ad4165802e0014321802d011213ac27385c90b060594005800701ca16a4018814f07ea115c24c414f802e17ec0028c9718ba31841ec8c5e827b005c08b873307da00ac031813d0326139c0b28005091213ac68a81930bf6002c27380e50cf216a419482810aee0df428483cf08ae13242d0814f057504f600b81170e660fb40158193000a104421686432326160a08bc02d07da00ac0c98063002e001427380c10d66045c321836906fa142422a86350112035208bc017022e046e20f8582822f03ec2fd82531616055c06ac02d07da018c015808f01aa005c002819316e6045c22a85fb0016160c244811b01c21ccc21d8119077e0b94204411b805a0fb4031802b011e035400b8005032611445b98117082209241338bd30c86013e27380fb009e2d9a08bc1930822005c2fd800507be10bc32187330b0603ec06586db214d035600284eb01aa154468a866081cf099c14340d589d617240c98017005a001400584e701aa0f2c321877d0412099c18c80e308be1b5428440d5800a122410f8193002e002c2bb837d0c860f3c3be84c904ce0e7407c80e28057018c01683ed002e0014275800b09ce133425c808f02860f3425b83c91a2a190c3be820904ce0c6407186d50a1200ac6a1406381aa12e406a801709fa00b41f68005000e064c229846108ba018c1ab803716e6160c2448643022e107c0738732822f005c00283570c8617ec4c1898d129e17f41af8c9718c1039e098800b02f60fb40c9845308c203662ef888681ab) (ReplayFast.packedGroup 6 0x6400e8053000e00d41f78057832600ac05b810280a713ac230845b0b92099c3048728803b006401284b7003a014c180805708c212dc00284eb0b9a04f42a64057804a006425b801d00a60c64003819309024372029c00509d6014c555828504c1014e2308cf5086e064a00ec4b70032009400284eb051e00740cb846100a609845554053896e001427584e70602173409e8502803b006414784d502050066012808700320fbc029801d096e0bec02e401d80a6007404380190436071400b800b00ae12ac25c812f059a022c2c481548117014c031802500ae12e4143800509562fa400b800b025e13ac2e8801907de00741ab830b00ca0e2c3cb855909fa1824370405780a6018c27580250ba200641f781930116312402b408b80a6018c27580250ba2021c00e80190436071400384bb00af0a1c05586d080a7021c00e8019043607141f78025002e0014005800709ce00ac0c980990116099c02b8191015212ec09a812d06ce0cd416d80ab00a614fc1fc40ab8116099c14384590bc6090c05740a98056086c0c2830b03de02a2045c4eb0fb1015e18b809900320fbc0158193010e007410d81c5004a0d5c00b800509d6139c133808b00ae140c231830902ea0f5c2b28641212e1032045c267062e026400c83ef0056064c043801d004a0d5c27e84590bc608fc055808b14560a1c057c9051a7625ac49185af12fd02ae0158017061215640ba83d6813300641f7802b0326021c0128357000a139c4eb805d062e0c041e38287027a140c22c85e3047e03ec482896b12461adc69d405d800a13ac1308aab00ba198a00cc087003a009400b800509d6002c0038033038a157c18d832302c60aac01580190ba2017433283b90762061402cceb302690066043801d000e00cc0e2831b000a0c8c155802b02c608740fc8059004a198c04c813f0031026600380330016026405883ab044603ec7d78fb71a46397a04cc2c111b6247c417891d126a201449783e504ee0b8c15a854721a50066003803311f624044158803003202c2043c01d004a04c41418005063202dc01584eb0b9a198c30481c301fd014e0158017000a002c00384bb078a0262016c1311381007600e8063005a005c00584e700a604d40ba826102621422029c025005a007413380630056001427584850a5e0f142ef8d14803b0094016805301120a1c1f78007006e0d5c273850900ba02ac0b285d9116220ec00e894e80bb13ac2e885df032d014e0168007006e009427383f50a12141c05583ed002e0014275817502ee2e0402e402d800e00dc01683f5004a139c20783ed00a6142404380ab850e3132043c4eb097211ac02ec1930ba2178c05882431b79014e20783ed004a0d5c275826700c600ac0c983d70aa21f62016c02506ae00141f78377015e453c18d832302c60aac015819307ae15641e386628057005c00584ab1ed1009627384b1004a0b84029802595ae0092013c4e70a7a0c441bf4025804e139c00384b1002e0014005802503260fb41f483ef0066078428180730262071418d8323030a0aac92640258056113c229844109aa009401384e7000e12c400b8109000a13ac005802d0abe005401980570a0602ac024813d010e061416f8317047a168431f80e300ba3af2071c21714fe231c471897f12ee20e44918ab503f616ac0a54087800a12c401584e708a600b42af8503027a001c01384d5006602ac02481c100ae0054227802509d602a40718317047a168431f808714fe0baa043c44f08a6110400b8109000a002c097805d828e0d9c5268839010e017407a40e3802e0014005800703220ab4166812f06ce01da054c017001604b4184811a805b00ac227845309aa009401384e7000e12c400b800b06320ca419090f7016e0a240c28135025a05540e180af0a06248c05880e3005a1594054838900e500b622784e708a613ac2d0802d1209038e46f882900321ffa016c1ad01de088c0a2402b88a61354012802709ce12c4275842b0b961e941eb4025836a009c27380070962104400b800509da13ac005824916aa099c0b185c300c60a0c09a812d0b4e071400a850307da064c1ef83950882115487a83d700660ae48ab859b14c203ec5b3801b12020094489890307ba09fc1b24027802e002c003802b04ce058c2e1806301c6009c14181c504c212ec2c48116804f00ac0138266805712c4003802b0a4600ac07384b1002e0014275800b000e00b41f684fd0326172c22a8551170212ec2c48bd1022f0c5c926402d8962139c1ea802b005a001c26a83ef224d00ae073802d0056077c03c84e7000e12c400b8005022e114c2df819302860fb41f483ef02ea103c0e291050bb60c8c29e8073047e18fc1558a710542200c5598915062223fc48c88bd0be6081208bc02d02b9039e01684e70962039c0c98453022e1a620b2cc23105d02c664c80b118e9053e027823c823705340c841178962039c0c98455000e12ec08b811a827b15443304117862e064c22a8589002e002c0aa8116823712c4073819308aa001c01b802d038212ec00b800b0322046c1668117822e04ba08dc4b101ce064c22a80070976005c0058135022f001421d83bf090900b625880170016001c18c8321026202dc016811701ce064c22a84bb0b12493208bc4b1002e0014275800b000e172c5ca83b9078a))))) (q (q (q (ReplayFast.packedGroup 6 0xb43e4853d059e014a016c0190056035c00b800b004e04bc096801d08c212c40c983e907de2a3c136818b000e12c40c983e907de01c41f6805c804f0074230802b0962064c1f783e907da005c27584e7005a053416b82db05a6009c203853d0b4633a424d805a805b0074230802b0962064c1f783e90262001c016815500e6024c083402d82aa0074230802b0962064c1f6802d0a320fbc1ed81310092041c00a880d12e6082c2c5402b803a118402b8193004b00ac01282cd009d015e02b801d08c20014275800709ce0fb41f483ef006a021c03f9157019201cc510802719d2016c836849a80b7200c45e805b120501fe043800700ae0fbc01a84e707d20fb41ed8019002a007423080c1002e0424002800b0a321f2429e802d05b645fc2c8863f0bca01241c982df02e22f1407483010172022c4c389a112a6225c4778819088619ac251807f097a2e72045c27d0ac61ea435a809b1019021e003805707de00d41f483ed09ce01c404387c90a7a0b6454c40878032001c1f483ef00e20fb400b8005001607640c5805d0c820c5c167812d026605bc1898ecd0ab233ac67481530ef22144477405d83b20172031c18b00bb009c67440578f220072027c019002e002c0b984ab025d00b61f483ed003a001427387c90b1e0662012c019002e00140058173005603a417a82aa803b0174012800700c600dc0e1802d0032018c0038025006e015c00e821f002e0014275800b09ce021c0b8816f17020644185814d01160394227804f028e1684152408b89d62d542e485a8810f0064003802500c600dc0da802d06d6005c275800b09ce037c0708411089e10bc12487ad062e08f42d080fb120a2d9c00d4063803a015c01280190016453c04480e1110a0a0c2af401d805a009400284eb000e139c0318455089e00cc043855f09de0c842d0801c810f0094442406380ae00b426684d5004a006400b84eb00160d5c02e829b01be03941eb85510b9216a4442405d805a009400c84e7021d015e01289f2805f26a409a402d8032139c0128017005a05cc06a402d804a00bc05b802b005a064a017c02509ce00bc01580d4805f0094273802f09620352029cb6f06360aaa017c019000a13ac00580e91a8e172468a829d032d009600c801709d6002c12083eb004a065c0c985c902e615b4015402588ae25dc00b80190482117c14d80250c5e3bfc06080df001619f414181710f5a169c00284eb0b922e04017805306e2115c22f81c5027e20e40a3857e80a7266c22b845f002e048c092838b098625cc49d88e31072231c10082e3056e052a012c019001619f422b80250502053a017c00509d61e1487b85c904c50096273845709d6168400c80170482117c06f8171001619f4002854d1702172433c8321003b18fc482801d12f616044bb401d89d6139c2d08def1f6a08d47924019803a099c27580190482018c0158c4f0b920c0413080051a2a1544141854c803b006412084eb003a17442e684b7189d007600c8241000a139c01781b5003a0094266845d0c1204f42824025803a009400c83eb0482065c0c986090972014c2138421036609e2029c01907d6065c120801d0c1213ec0c9802b097200142558be90ab200bc0128053125e24d446d854704063a7c4f5841d1d2d014e01584b9000a12ac5f485af11f2265c0d587211cba395472b83bb079211cc333401d805e009400c824100a60074266809906e2022a00ec01907d609040c984b9003a00641f5805680a700641f580530152064c015805d016e021a054c3710031014e00c83eb00a601740c984571245022e72d8e470376315a02ec019048212e400e405380320fac22f8105032602dc015402f80320fac120805d114a140404586091cde014c0c984b900560a1c05b802f0209014e00c824100ba2294280808b0c1239bc49a80251262133422f8053105e09e40c28089011a201446d81ff09fe24bc2a383e712c5022e1f58005096e065c029866280bb009400c8241000a017425c84bf011639bc04cc37d0fce1c8203dc3370d55017601280190482005c002800b00ba12ac25b802b025e0b34155831b00f639bc045c6090b5e140445c407b850e01ec43a405d804a00641f58241000a313c0c9845f04f239bc30485ad0cc622d4029c31906360172012c01907d6090400284eb004a263425b8197189e1734555813d06320c6c02988b100bb0dc40e2405389ce06d428240258032090449380050c8a009402988b100ba182462784fb097200ac4c38be911ce15640d585471cae095c7c2405d8032090402988b1004a13ac32285d1124e0fac002808b00ba117c0c9802b097202dc5f4888d1d4a239c408808f035601fc6a9408b9306005c002800b02662a5452b890905960b3c465898b034217c47b54053804a0064120864500a61404304805d08be00bc582405d930613ac32285d1124e001402e893d0bfa40bc7d382531d51017627586450ba2005c091801c80a70fac00b8005001604cc52b812f016e0c8c25c81c506e2064a012c01904820fac255819308ae25aa00ec2871cdd006600c8053051e007401291df12fd009602e801900a60a3c0128087a3be248a012c087004a017400c8053051e16bc0868102810f009400c8053051e059a02ec019003a0094275826706aa1722029c01d004a00640298101004a) (ReplayFast.packedGroup 6 0xd0431681831f8a08047e0417798fe33840dd817703061bc44de8fc082ff05fc16b83410b0a04f45a38fae85af05fc03082c90682276438d82cf8c5a0b367d78feb10d63fa20d1cfaf1fd62be47f3417f80c20b242de877113ea1ec438d834102fe18b40d1857d1aaa100c6b141a3859218b40c6c9f50e3635946aa886b1ac5036612a80d882ff018416485bd0ee227d43d8871b068218b40c6817f0afa16140d1840319be2e347d8417f8b7a1dc485d817f1fe60e6c677418d868218b40c1857d00c20d04166819503190b360b386a90b7a1dc44fa871b0dfa0b3485d84011f6e3fe484a81e523850b367fb8ffd15f23ed20d1cc6d171a33b207dc42d01f21a5a030c0fb077e0b3419283bd00c2068c1678d5700820b5a167c06101f60b3419283bf13ba04242fc82bc8347277401689eb1452000c2088d571f8e068c73042cd81f60efc16483bd059a0b3c16bcc7f1f86086c6ab42cf80c203ec1df82c91b190b3603080fb13d60efc164815d216648aa164c03d0082328a160c23701fd03ee07d83410c5a018416081ad00ea06247e98c8103763eac7dd82370686283a160c0fb068218b403082c11fa63eac7e789cb1f750b061a0862d030613241d184f10c1a14fc0e38fd31f5608dc89f81a904aa1bcc5079034831b15942788b13031903ee07d8061057a3eea111c22308010af60a28a0e8413004c00740a99fd602a4642417f8082184a07dc03d19c5018615e80611f9a0d040d6862d02120efc07d817f064a277405a417f8582034c6bc8cff207609540ce40fb877e0d040d6862d0212082419284cd13ba05fc7d7802d0592364c6ca80fb186d0b26133854103e63fac733825514d5082616082091b263654652823704aa467c38d86bd214a3462104c04101be1bf457c8d0b20c2063c7104061857a3f341df8061054e3574642820903762922030c10900c1080e2868202840308dc10042c199e640840c78df880c313c40308ce6843706ec10d9228857f1d0419e42bd9cf63f320d1c25903450aee15b89b8855b0a5c08b42a780ea18aa152d1f91e190a862b2853a850f0a1c768429d87221d52143ced701aa3b5213fc0430d0909f60218d9084f3424c0a34277836a038a12bc25703a906c68349071036209c612491cf0a6109be06f8b7e84db08d403f426b846e48fa120c1bb013508ce02184da844742cc0ae421fa102053a10dc0df0df9085e0a2874684170cdc2ce4209866e138a103c337158d081619b856084070cdc8cc4201866e105a0fcc337188907a619b8424830f0cdc0c34005800a3d920f1c00514c90786002874a83b300141bd41d5866e30020e9c3371485071619b8ace833f0cdc0cf41c3866e074a0d9c0050de9067619b819c835b00143ce41a3866e18120d0c3370a39066e19b862083330cdc5c3418f866e1dda0c6c0050bdd062e19b8674831300148924185800a45ba0c1c00521c9060619b863082ef0cdc314416d800a448a0b3c3370cfd059619b867a82c70cdc59d415d866e2ce20aac3370f29054e19b8b2a829f0cdc3c5414b866e13820a3c3370f19051619b8d8e82870cdc341413f866e1baa09ec00517f504c600290f2801f0014007411b866e433208bc3372151043e115813a80bb092402e410d889a1652082c1b5152d040620e8c2c81ff0cdc5f840fb846e134a06bc7b501ad03d64f58411166103be4f584112431039e0e380e3822236dc26f40df866e1a2a06cd0630362077c0da85bb048e19142e985b281af16d402e40d586f208b44a08612816f15ec4f6829716ed02c61ac847e815f001434340ab800a0cfc5dd40a98376095404540a38376022a04dc237150626ea04cc42104b229cc37d91e88127174c02e408b866e1bda01cc33700721f1a043c3370376158203fc3370e3d018e094823d05290176838906906a2271c0d8405b86de15ac2854057800a0d045fd4053800a13c43ce857d0c66176c23889ed027614242b8838305920a242e586570321013e19b84ac805b00142b9402b800a2c5a013c5df06e2140a012c30d0065007612a82531d39006611b8de0802f2d54005c46b0b91001e2548e4c800b005c002800b003200740988025004e00ac0278053000e064c229805706ae0a6c06f80e50c7e18ec1eb8ecd0cf217042dd4007805a009401380070056007402985910262001427383ed07d20fbc02d853d0066062c31d86410b1e0c8c0a381c507ea309a016c025004e001c0158053009e0014273852d05b218fc02b819307de00cc0164057803a006400584530bba179a029c02b009e0094013801d0262006400b800b00a601743e4805680bb00ac0278025004e00740988019002e002c0ec805700b700ac051405380b61f24029405b8056013c0128027003a04c400c80170016015e0c9845301b2037a029c02b000e0fb41f483ef00e6018a015c053004a009c003802b09620074229819307de00cc1f6813109ce0c8c5d84053804a009c003802b09620074229819307de00cc1f483ed09ce0554039802d83c2141a015c025004e00740988019002e002c06f80e502e6049433c802b154a380a015c01d026200940138019002e037c00580e50cf217040b9829b06ae0f440fb83ed0fbd009600e8241004a313a013c01d08c2006400b80050016001c273802b0962035c0c983ed07d20fbc0138071025a)) (q (ReplayFast.packedGroup 6 0x144054834102fe3fa411b804d00ea02cc2c28e6704861034133825315a901367f4823719ce0e347638de9048610340448613173201344e140a980a23eba030c0511aba01447df805100c203ec76b8faf0ea60e841c684831c4a0d040548fcd17b232140c28e6704a602042138feb0afa161409e89bf015902a61a083bd01a600b47f38c850caa2a743c180a9046e04f47f440fb80a23efc02880cb0ea60e346ae830d19cd03364ee8330819701440308ed680a303340288f18815b0f5c25b91cc80a3000c02880ad019603343a9838d17b20b5a065c0cd1e32033407d8f17019638d207dc051019a0afc78d40cd80a202b43a984831c4a0d040668131078a01a407d8e611f82033c7e140fb86821d4c2418069071a000c5ec818901f504c63a9838d1c4a04c40b68d571cc23ea40b9c41f04a602020b6c34102da032c73489cb0c5a17aa0b6d2071cbd04c67128341030a04c463f8fa9037605b41a082eb0c5a3f1c23e8fc482db06fc5ae807a82631d4c1c68bd9068231f464389cb0c5a322a066c051015a03341df8fbb06821d4c2418069077e05ca034c16d00d20782066c051015a033471281311f76355c7d483bd060a2d740fc4131819a02b43a9848300a2000c0b983bb1d7a01a409840fb98fa032c62640cd80a202b41a08753071a0afc0c28fbb19023eac0dd86071bc902b60668eab019a014407d80ad019a01440ce80fb9da203ec767821b13963b6210dc341061d03ee1a085190992119486280fa84073b4c1de8eda833b067476983bd1a663b6c76881e5000600b462c82031db106762648ed31a663b447c983bd00063b6c0168c59043627742fc405180a206741768f1709063c6400180cb062638d2176c0cd00a23aaa0cec0511a72055e66382ed1e31033e2868a9e810706ec90640518106033c0ce848300a2378c7d4823502ae3b1c0598e6104a6107c340822482af055c0b78e6104a6107c5854051833a033c3a984830106000c763816f071a05fc1a492070e8e367c7b386f3035232e43098a0f240e014435f8d9f1ece02fa0cec083077e06747dd431382de3b1a0cec0cf01060efc24180031d8e05bc0b9417f868218b20b9ce6301963eaa067c0cd198603340678ed1019a0d040b98585027a13c46d98a0f0de605fc11a8a67035105fe7748ba11dcd05ce26b8ede819f020c056c0cd077e3b4a041c0ad010605fc67040ad833a1d4c1c683e90906033c041834b062600ec6ab80cb000634947638d1102e6108c11a860707ae0d6452281b5022202b2189cb25083a0e341f483ad028a1d1c1a084f10b0a0d247e3419d810603340ce8ed0861f18b476e419d9a6600ec0a28771033a0c4a067c0cf028a283c7d4419d8682146485d80fb9dbe2dec2c2408381060c3c07d8fbb077a39847e18d5719c2094c0ce43059cc235a47e140fb81f60c12187c305061e3ea2182c0cd1da203347698cc3019a34cc0b1c03b1b19020e066830501060c9424180b31aae33847dd803b077a058c0df90d9010a055c76343259a6a3bb4662803b077a037c77a86fd04362be462d8b1f1df1020e04180fb8ea60e340018341041203ec18ac7cd082227aa07dcd59061a338a041c0cd0106000c76980fb071a34cc1868cc2810734cc7698cc318b20ef401d81bb01223b6c0f28082860b0c147d440fb871612ac07d8f9286273b646998b8d19850c160668305061f1d4c1c68d5519be0c361a4803b042d0c166998cc305db283c167c03b028903361678061019a3c640018aef05ad0b3e03083051e31049e79b81191c75033609380cd05da0b3a175c3410b0a04f417542ed80c234e4030804105da3c62167c0cd00c20c3c2de877106823c6469c82cf0afa42ec79340cd861a018406683131a7a3cdc1de83251e7e0794020819f13ba38e2189c0cd061a04640308f1b1c6a0afe4ee8324819b03341868119000601841888109057d0c4678d83bd1e450c3e01e804119410afe69c8f1b198e38d40ce824904aa3c9c2be82be861b018478b430b8e9a47da183c35f24610c166638b91141d049e1df812685db000c17682d7805a3192167ccc703062e34790412780c23c6a066cf1900c30b5c06682cf0a5e049c0308fbf060e0d040848189016a0c9c07c8359135e48c40da8304860f32140dd835f24620c1637887c11bd10bb61af87da859f049c066806106820f8406f81670e3641c4167858500ea3efc55d802d19090b5e7d7812780c203341768341060a0c1c16b8de318fe3f1c11a81bb0b0a04f458c84f11f8a09240438fc1024e2bfa16bc341061606ec1af82d6861732342c2813d09e2322c4e58c86860f16345b482550e3a06ec5084305868200440c48305000616146f18fc705e708d459b42d7a4621bc43e081a7046e0b5a178c00303650bb66f08fa9019a01841a0800309ae06241a08fb70b0a347c63e81bb1b490bae4df8a93071d0b9611a82d984aa0752066c0cd19ce0334670806102ff32bc1a084d719de04f42c28ced1602164a066c17f019a3efa0bfc17f00c20b9401e85bd0b1a0d047e3857d05b10b9601e82e18b7a283a066c03d02ba1aec0b186a31bd20b847f280cd031e3fa2170c03d0736183c83c40cd9e5e033216cc18302d20f145ae42d79be204f46f742018b0a3f1a0bfc17f1aae05fc7d48ce1038a1c6c100857d0af63f1c4358fc48403) (q (ReplayFast.packedGroup 6 0x8e044802300a202ac0898c7f0376378c58c824904a609547308fc702de41fc0708411085e041c24a828b07263f12089c0ab1f5103ee21a907e816312c42ae4089816201440118089012603ec08485ed16da378c7df8ce11f522f040658f4b0a2a39847e18a0b051903ee01180b10112024c02880ab19ce37a47d78235016d032e11a814f02a601fc84d908d049e092c3e081a9044e06dc15d40b79bd202dc1ac8422815703540584093812602b47df4093807e014404985bd02ba1dc435d80ad03c208d41ff8be3017a104473080eb0535024e0568fa8811302c40288093011202aa049c0b100a2008c065809281cf33f465d8b1f1a01024e06a8092819700fc0568fa91f76378c11a83cb06da27ac0e18fc30822398428a8b5902de07d42328135055a3f1a058c023021201342f680b0816f162423f80eb036a044a058cb6d1f7a3eb47ec8bcd02ee379a056c03f136102ae67380051f99024e67080051f7502267df803f07223f341e582310ea9008e0118fbf009a0a1c0118fd900bb0114065804509e23ebc04480610aca08dc02e8fe8811308c46c84061828a1d1c0cc80e7040d017631981950a71008e02682871de2008a029c3cb1f75008e0268fbd004602ac030804d00a602b42bd8c8303760d7c4f38fe10ca6176c16185cb0822092437f4053804601840268287015601440298fdf016e272c2de89f51fb61dc43d9871b0111014e0298fdb00ba00f467286a701260474907857b23c208940b68fe08127089c59f871b0e2a42343a2909b02a6069c28f81b501620d1202ec4f30af6059c0548fe10ca6176c02e40238156018402680931f7a008c056cfdf190608dc3de402380a6320c011835f246d024e0268fbd00c2013414380ab00a202b404980b7807a33947ef8011013a02dc08e818d164102de11b9095167e1c6c0e38745163601ca049c04d050e014403080ab015a00f41ad857b01260a5c08e89ed0046394a049c4f31cca3f746728a0b00a63f6c0118181012642347f082270bb608ac1344053816e03ec7f0871b13f2014a056c5bd13ea36443b887b30e36022401140ab80c201340568fbd1f9602ac7ef8241190502b60268287037e339401e804d015906fe0028fca815b02b47e5418d871a2bd2034c22b155d018602682871de20632028c061009a01441438069016606fc6b78d191b0e34b411a8c1d038506fe03480031aae01860268069037e01840218fd880c301d40068060837f01340348003037e010c7de41bf809a0144143806902ca000c0598de3010a39820b2c0031f51024e20e8255028e024c13c406982ca01a46ab80d51ab905960b28069809a068c03481c51f7a378c19d871b008608d416c8fc7028a08940e182491cc207347dd81bf0d9107362be800503c61c9c3c88b42838b013402880690346071402180490bda0cec38d81cd046a07820e6c1450332081c0ea8227096606dc12782b7039e1c2c15141c5839a17b45e48bcd1fb205de11a81c50de21c6c3e081a9037206dc0bb41cd809a379a0e2c745216e0d241a383ff038a10020bbc225044e093c15d4069809a086c0fc81a3046a01a4021833b136205143a7871b05b2089412481771f760d4c0dfc4b308223f1c7e0857d19a614c40c185db03e606fc12188d882ef08d40e182d9067e3f1c730857d03ea0db40bb4069834607e402680690435071624e848f08860f7423d40699f7a00ec0a28747038a1bc411a81a9034e071c0e681b51fb6274c07180690afa078c0fb422d8afa060a10dcce119ca035467341f9809a379c0f0cde301aa37a20d1cfaf031a03547d4419d8af618cc6a6418d809a3eb20b6c2490ca63aba0b2c04d1ab503661f684c4810b08d40e140699bce0b947f0405180a2357406c8069009a01447ec8c1f0d9210440ae908d0b4e17b47d780850ca614c41618249233e3fa2042c5990d92110c0b386a90b7a1e7c1188fe7070e2ffc0f2808481b301340288fd9183e0362042c0850a9e0f74234869a81b3037c0b28faf1fd63efc06c8b3d1fc905960b390690345039e0da80e680a301340288ef11ab504c60228168815310745924051809a01a402087d50ebe014423a80a9045a0e0202ec4f90b96104402e40d98f761bf406c405b84921922028c1310082059c3ea874f15da17b45b68fad1fb604e47ee80511fc206c40da805b1fbe272c7de405b89e63ef455d8c830bb613e4284805b0751014657687bb0e361bf4020841d020211bc02841318faa1dc457687b10e360424044cfad01f63f7c044857d080503ee05b857b13da18cc7f0829722fa04ea054c475070d01a60268069183e02a40268fd90197186c7f240a9809a01a460f84f11f9a0cfc030c62d0b0a0182034c04d00d202a46ad804d14b2159a054c04d00d2356c6ac833f0c5a13c42c281090e5a0632034c069009a02a4065804118060572065c04d008202b60ae90b302ca42045408fbc81533f2c02081450ebe3f3c1c28fba80d3013403484f1067e1614316804102ba42cc294804113ea1c6c044cfad1fc221ac7ef406980820574859875080c3037c38d82cc80a3095457c91ef214247842db81b705cd013602680511e3d013606584830ea60e3403083bf015201441a08fcd009a14bc0348fbf1cce2f641298c85013a00441b88de90e4600d2026c0511f7e018406584830ea6) (ReplayFast.packedGroup 6 0x18fc29d42c98bba168215ccd25008238b213acce10076355a103c0031ccd036606c83d084033eb41de8fb283c70b240208200838b01140e2417182e20642065cd391e3e3c1c065804d03c63c720abcb0f040d032e065818d05721a12065c30f02ae09d478381e30196055e78f8f071e2e055c15c818d0ee9055e78b8157068205cc19b8f191c6a06145778c648573010c78e416782ce159419c8359063e0ae40ef85b90b7504461e08247189e04421a1cfc30a263f2214dc29b1db50cf63448e64832b06547f040ff81fe320a19bcf2903363aaa19ac3351e3905960b28f28866b1444790432f9f82143c7e4432b99d2143c67841e783ce3582193c0411dad0b261648d32864b3f840158fde862b3ee42878fb0862740042878ff2845333c42878592842f33c42898cea84130d0410441db842e0d1a08fcd2b023235da02dc6d7211a42cc14f847703b608a402d811e861f061c188430d8076339a182c9c91cd50bb615b8fb285d740042898ff885cf3ffc2898ff6853b303414e42e5830e3d4a16cc5b70f6a051a080c1011bcd0b5e01f8cde859b18dc7c641c382de070a15fc35f0671025e5b98045012e378a15dc1891e8d05b60b68fac856f144c7dc41998332302215acfaf01ce38fa156c09d002200c2153c34100550a767088fee8537144c77041dd826a0cb409741878a82061a0cdc19b0ec1061e14e81dd030e34e20eec29b03ba3c7214ecf1704da0efc14e8f1d1e322a0c4fb429d81ce3d4214dc189021e3c6c78f8e0f1e3109b60c48f1a84d703e4217829a843f00f40a2421b8a563c620c4cf1f0312078e06a8f1883bb0134783418983123c7478b80150c4e3c1c026810f1e3a3c646e080571e4a068411c8a0f0cee1afc0838ade8387120c76341899e463c64632818919122aea0c4cf1d18ca3c64783804d021e00e20c0c753071a2f620b2c50f1e41043e79485131e45040601f8cae810b039c06a808481ff145c647408581fe008c080903f0a2e0dd40428c9b03760814705410181fe0dd404282550046069c0518c7e81ff039c07ac0d51edd039e78f80e701ea3dd207dc03f1b2103d61ba8085190a06ec07a8c1d1bd208d47288a1f0f4e3fac12480fb1ccd03d620580fe81cf3c7c1ba8287010a01141ba8f75190a0b040118fe91fda305c0a2815d08f20a7c3e9908d0c064284336861f021e3faa027c0e7009e3eb2077cfa900063eba027c0e7009e0594077404f81ce03d408080ad020200fc7958023009e4032080c101067e062466480230fc233ea0bbc4731ca50406802833f03123cc401190250a2e087c67940f581ce3db2077cfaf01cf021478e808501ce3f6407782bb1fc20adc4f58253086a3992077c0851f79039e7b9808581ce035404240e7810a0cfc069818919ce09e478a4085853a060413580ef020207742d3834b01ea021401f8d031966039c4f58473046a094c208915107f902164f58411086a2cc470680851d1d04060ee833f030a06240808dc51c7227ac129841122ea353c7a04101867e06240c281dd145204041b68aa102ed040619f8189030a27ac2088b311a9e3a3c08081c283bb28a419f8f3b1c0e27ac1b68235086a3a1c0e18043007e35e40f18cfe81df0a740d380ef03b903d67a1821b01e903be0c0829d04d60cfc0c282a701de3cec70382a304d9041611a91e081df054c85989eb06da03bc208903f020a3a3a14ec0bb04d506060c08ed084d73dbc069833f03123dd466883910629078e5508188826f089c09b8465140107761208684830306047d682b5053a06040ee82ad1f7a078c0118fe3053e11dc1358fdf0af23f8415dc255056f35d46f341dd856a0ab40c0829d0046077411b876d1fc50ad60c08f1c855b06047b942a5822e0a7c82c429d83023f6213cc273182d06060c0827901aa0114084829d0eb632d456842a39ae2152c72a429d87f63fb20c0c2790302069c4e64181830240f214bc5111eed09e6778827384e609d605b8f0e84e7008c7ba426f83fa0b9a134c5151ef1090601f8ce084630ca40f8421f807e0a72082c1550d2209648f4810504f1086e665803f1e7106360c68f1c84233ae47ef420b83e20044089420797b605f417f85d0840300ec66141f98c26079601d8cd080f70794289807a83cf144c6b341e1846a19b20e7d08d02a5073611a8dd6838b01046ad41bf836a022a0dbc21f068d02260fe82e3056a09d404441a78a2e3f220ccc5150a2e3fea0cac5172001063628b8f288303274410541778086355a0b6c5171f71047628b8f7e82270c8c108410d87de0d72083c2730219040611a8b4a8197013478e40bb80463c6205bc0231e3d02ae670818918fd025e11a826e812739446f3405d8f6e0572029c011013a2a2a028c41d0549008e0268051012e032c029802300ba0a1c0498de91f7e339c11a80b7020d017602e8fbe811330440f3402380a6032c04b802300ea0034026800301120a1c05980ab1cc10226022847502020802029c0230196044c011811d0196025c028800300a6000c2f680bb1f862f040448de2823b008c04b80cb1de2044e7e680d31f7d032e7d781650045025e04b804d1fb1025e0268097004502ae7a58a9e8113145406540238112008c0558fbf020f2bf40268c8503763f646f482350f82134c37887451f9a3fac19f857d03062c0c7f240ab9f5e)))) (q (q (ReplayFast.packedGroup 6 0x4dc1a1403b80420f14065816b00d205dc1c683a3077a00ec1a0806902f63efc13a84f10306059c0548fc682f72f6400c403b803206ec6ac8ce303a600ec12a82c106ae3f520bbc4df00d105ae1de8f71026e3dba09cc04d023900860b1813900420bb207ac069012303d47e4402182c60f141ba854104023db400c80cb037605ac66f8d5501223ea41af80210f8d05ae03483a309bd05961348f7282c705b40a2cf1700463db209bcaef0031047600c8f6f03023dc208dc3bf03f23512082c0b318a9038e08e8f7280d3038c09b83bd020a01a47b8410582360414197411b826e038c1e2811b01c60c5409cc04d1ed9046e00c835f01c60d0409c8601023605940dd89e706260f4c19b413980320d7c02681811d7e106c0ed413781c60a740268af282373dfc2878f76820b038c0268f6f01c601347bb850d1ef200640c08ebf078a006420d82be81c7038c14b8f7301c714d40118334817715e42ed829508e204542e6836f0829018621d802b8e4225b200cc0bb0032068c05d8019004f008c02680511e39006609b80bb0032321460b8d210c0200ac03082a7004e3ebc78f8fe9046e3fb473380b3081a090c76b8245053e2b62030cd210c023fac6f48f1f1f5e08d4728825522ee08940da81c70e361d1407140559bd21f047d7402b982e1804690802b1fd637a478f8faf02363942015cde91e3e0a9c7f4823b00c200b418683c51ab9009e1538fe91e3e3ebc3b78253046e44fc38d86a1038e1d1413b4019804e006408783c5019500660138341026e02ec00c8055146a323c6458c7d077a143c6408c870056323412a841d0342044202ac055053a000c01683c50656283c167876480d3389c05f40558682000c02a8a0f0e3a01a41de83c5020a3f4c016835d0b7904162a08a0f0de60dd41a0802b020a3edc26b8200820b046c3e0406985ce00ac175810505d901566f780ff068200ac1de8003005a37946578df1015200ec1e28d108033009c09b80bb0032015411b8c7c80ab323c2878c87146a04dc50786f314be044200cc0690272000c1e2802d05c20d9402a823b0031015650786f30352071c0a28b21157e0e3402a861f065608a429f414588ca17d41c58587071a2b1209cc1390536000c0168217007a063c11184771be504e60018a0f23261c742de8411083e0c1401682ed042e467c01d824920fe079a034c00300d2325401683bf042e058c0f340ff9bda144c6f94069877a000c1e28d59141e051401d802d19c5009e09b80ff004e013c68b4027831a03547f184d7032a379c0cc853509e215940138139036a045c108839300d211c209cc1990a6a159427882470a0e0d342e983590b62084209bc33901760cbc7e4834301eb3efc78c8de301ea3f1408b811b836a044208bc23b0b2e490c2fa885e81eb0ef47dd8f19068200ac7e382f31f5102ee05d8c731ede034c07a80031ee903d67ba83c51a8a3dbc01681e50579034e7b980f51ee902ee6398f6f1eea3de405d851505e23dca05dcf790a2a3dcc0088a0f19a202ec1678d4481773de428a8f73002233446ed8a0f00060efc7b887871722392c0e18ebe8113014405b8f2902ee3c7a028c0b70176008c78f818917262db42a080cb00f217b40a3907100a23c9c0d88271028e41a408d808900fd01460a9908d028e41a412a8051083a045c8f791e120c611b413782d88113022483140bb8046032c2f680bf030e0f2c79140b7817602dc06940bb81aa02ec069c1a70a2e03547f640cf853208bc11340bf9e36008c7eb4039830e3c42000c0391eea3ddc7b780d3019e00040fa8dcf16520d6411a86bf0e3a286c09b80be800300e40008c731c963ddc7ba8f6f175e2eac6e78235171239cc12682510d761ae437787430ece06a41a3834908020ffc0e481cb06c20d8c1cb849d0e71033e7b78f751d7e048421a87cb02d63dca000c00500023dba01cc0cf1ee23de46398f771ede143401c40cf80ea033c6a28f71002204e41ad81f682733de47bb813915da3afa067cf751ee23de472580cf1eed048675f8e4b02323dba064ca69071502d6064807280eb027403a80b501a2462c06dc08f02f60f3c1f48af481a3034406d855b08fe0fac1d340b5813a004405a808f09720f3c06ec4d507d6009205ac37f0169036e10780b481a3083405ac1f1062e075c53e855a80eb02740088341036601d405a818506fa023c06e80d101b60ab42c48501035a1ba42e740b5802206cc03a809d016a0d4404783c3076604843e28db123ba0c721a8c011036601d41bf81f1062e0c640eb80530ab60d4458e83c3063b009c18e4381842a014a1bfc329041e014a1bec11303e20c5c55340e781ce3e5a1bdccd5007635221bcc3cd09090d3e0a3808b20e206d423f8359069d0dae239836a862704f4316831286ef35bc5018d6a86e70bf451e41a1836a2d9a025c23900060d24590874708ca1afc38e804a820f08e40a781a10cee00e435c810701790db6729873100d50dae23b8ed486d302740f6808f02ea2a1a1b3cfbf1de23b42103c2071cc106ae4578925035623921b2ccf10076359a1aec75719d909061208fbc86b702cc0d9405780ae3fa21abc0571fa50d566938de486a737cc28b8de680b7016c0ae43518742290219cc1a71f790c2618481350cbe1212100c2011f550cde7ff850f1fe10c7e32e8542861f) (q (ReplayFast.packedGroup 6 0x13a41a081ed079a1964078808e80a701a404e8023067e014c0ba808f03da09b2029c069013a004406e80690046014c0e8806502330d041d384d080cb01a4011805307020642029c09d00f20cfc1a080110092156c3e2814d00a609b41b48187032208741e683b903260e9c5c28519101e05844ba405989d20cfc1a0805902360194065809d011e05d413080a10206194c03a91f503a21e3a081c261001a004409b810280cb046c02c800d09d20cfc008802300ca0274047817504c204dc050810382322e541dc8b8109d213941a0819100a608f410a81970ab62e141d3853b059218fa032c0190046046c00684e906820044097824904c23c2c180831705ea0bfc09a8485047a133c26684a902061724090806514fe06fc203802309ca00dc2ed84fb026104be011811b001a13a419f8617025e00bc09bc4e90682121472084a90ba104be274833f0c2e008c08d8059001a0d04008831706120bec2e585d108a63cd4845812f080e04840328a7f035608f401184e509fa176c098c53d0c7e04b6483895912fa25d42908b4c824300942808a8a8237016408f80cb00d2046a08fc4e9067e02746d7808f01ae2fe4050411b82360d0424682870082091408bc11f022e250a08fc019053e1dd47f6411b868201741434041868201040228c1f023e35b208bc019068236443b4405983be01640348ecd086200ec0f98011022e07bc052820f1515045e00684e9067e0bf432e830306e6174409a8453211501660ef800d068200ec08b811b023a04840ba805882430dfc0f8411d85ee149c155411b801a0d0400881eb03da0de40c88119829a2c1c3e2411783be00ec00684e9067e008c08b81890ca607ac0f6819104ca09840a680a10259045e19f8f1a80770d04143805d004e00ec0228111033e399a088c2450682123423a894301c62dca02ec33f0682392401d8faf1cbe01747d5410f80323642082c019026103d607a80ff850a0a0c15640f585ea0044196819105961f12076c28b05120ab2071c019171d035e17e82ff011d032620e80d6817f006470740b78032167a054c019028d026e84d80998032053a049c019029501f600c813e80d3008c065401f8d0a006600c8f751ede035400f405f86d63f8a01ec29f1fc500ee7328fad1f7a04647ec401f803e017c00c8f75057a3dba00fc0191ee6006400f8069007a3db401d8e2502423dd201dc03d003200ea01ec0191bb60ef400f8e4b1ee200f40f283c51a8900f600c80690992119458a8f74807707946688d45007a00ec75f405f9ee6006602f801900460d4c03e80190046017c68883c501fd01f602f801f1b3e017c03e8de51bd205cc6f0407d8032008c02f83bd01fd017e02f801980fa00640c68091804e3c5a00cc18700320c4478c8a5b1e3d01f600f8e3480bf007c03e802300be00640dd80691cce39c408b8e6d09ea07647378e511cbd01f603e801900be0dd401182b704023ebc52d8fa880fb1efc00c405f8046305c02f833901aa3f8a02fc02300be345c19f8c17003206ec00f80690a2e0cf404c80ed157a0c9202fc023182e006400f833d14b60ce2010cf9700463d4200fc02100fa3dcc00f802100fa3b546f38fbd0032017c78e80231fc602446898fd906d60f2c0e2822281233c740118fe315f61c540f08fac810702fc7b8407d803e0d9c06a802104f1017e02f802102c9017e05b802105ca008c0cc402180fa3dbc010805f01ea01f602f807d0716007c23283c5077a150400c8083012201041938ae50405024600c8d5d15ca3562041c019057a2bbc7e6407d80be0f1402f83bd00fa3f3403483a3003e078c1c68b09003101f6010805f071a007c00c8bd9077a3564769819b1fad017e010806900fa32541dd805f13ba0e7a03ec0210686008400f80c900320d7c010801f00d20e341d183450e8e0a6c5c8821680bf008400f80c88043007c0268f751eda3afc7b78a0f026e062c28d8f70803f006400a801f004201a471280b30411008600f8093004206d40888068804300840e3801900fa0694378801f01260ef4041805f1ab20c1c6ab405f8042071c00c807d034a1bc400f8093077a017c7b883071edd017e01081c700fa0694049801f00d2017c04884c880bf007c0498021038e01f400c81a50dda1bc43529071077a026c1c6805f19c62aec670409b803e024c01081c700fa06941c5809188ca0ef403480910de242dc376907100322aec2008fcc812701f400c8021038e376c8d686ed20e2024c64a8abb0685024e066801e810701f400f8021038e0f146ed80830492041483f809308aa0cc464a4093803201f401081c7235a1bb4838808304923c12041c083003101f600f80cb078a043c01dc04d077e047200fc01f0152058a00fc0d3004605b40698019037600840e391ad0dda41a434e9071241a09243788023033202cc12a819501be007c4d68f050796345a00fc019037606bc011807d003e03ac3938d1715760ce2010c019004200ec03480a90236038c19c80b70376305c09c8d17067e026c0498324827300640dd8339033201a400a834b06be279c0ca83d3042204e42b284df21fe11c209cc195067200640cc80690422137c14a838d045609ea08dc021004e00ec06940a9831a009c783403b80d200ec02687531c4a0e3409c811b1edd00ee01d80a9019a3252054c34b0272) (ReplayFast.packedGroup 6 0x13941a0853703a21b0c31189e50e1a009a01ccecd09ee0f4200ec1df001a0f342588d450282050c00e4031800e0034274833f068200440fb809d007a02340188af502260fa40f883cf23ea035c26684b101d21744203803680630cfc1a081f7007a02340688031013a001c01c800d00220104037878f029a0f3c11e84cd0956101c09a811d04ca083c4644041867e0d040fb803d01a214640468031013a01e4006804903a20bdc09a84ab1d660f3c0ce83ed081a203c90e8974807b0cfc1a081f7013a004404784b9079e13541f483eb15ea462c012403b839a3e0a01bc33f00c1009e206897080433514725817d13a900760748e4a803713a412e85e11419002e390888e800f001c1a08fad1f5e3c5c01187e11f71001e005809d000e0cfc1a0801b004e0074010807501b6004401d825f006d00ee006820b02f2019c07480f908660ccc57a4037822607c2018c3190461008604e834123163acc08e90c2803b009c00d800b000e0d041bc801d050e09140108111007a017c4a14021800e002c00d801d06820a1c01081051fb1008619f8fcc803b09ac146401b80160274003833f0682005c07b80f9003600740b78c1b006200dc01180211e8a3d5c20e8255125100de00c8341050e00dc1529056806f0d0414380371c32416c3b18f56806f0d04246833f04aa24a4496841d0e6900c60b78341050e0034022803100a212fc246875d130a266449685af2076016c81f403180320d045c78286803b003419f82dd01d1005e04e800d055a16247118c0f01ca005c00dc0d704c5002e005801b003200740a5833b1ae6006419f8376803b0064065801d04aa1a1403f80431425007600c814b0676359200dc0190682051c00d8fe1067e13941a082551f9603247ec401b80320cfc1a0901d201e280c80c4017801a03dc14180e48017002c18b8319047a001c005825f062e01a4274801b0bb604ec14a80bb0b9a045420a856f0c81002e034800709d21394008800b003a005c0c8801b0bb604ec018863904b5006e00c80cb067e0d04206890700362e7c4d9881f02d10076005806909ca0d04008803703220b4416982d500ee01bc12180a7003a04a201bc007001a13a4008825d01ee178414480e5022a0aba00bc25d01ee005a018c34102760e4c31c82db147500765448407074e0b0c26682a10cc9005e2f08f3c801701a427484e500220c8c19480a5003a002c0e88215006a08f43258bce8017029400580110382005c01a401d814a0c8c03484e50682004400e8215043a01cc31f853b14f900760528011006a0fac19180110016029401a80170652074410c823f068200741d38070803b01a431e840d019601b409640178682088403983f70ae20e9a005c06909ca0d0400881ef06460294106820f042600d403983f1069a0c3c1d3400789d2007418c83210076019403485e1000e002c00b80310b92390403480cb001a0d0401782ab050e0ae40294031803a004401d806500160a1414184b1055d002e19f85e109d20d042e681151e6a0f42003c0190022007401d85e100ca01a40658319001a13a419f8341000e185c2e68115090a157407e82af036a022c129802f00ba207c6aa4007802200741428283006e0dc401d801d00ca00442f08017050a0a0c01b83590062029c0058069063200341a080810822001c0178287008228fa040c01d050a00441418037007601942f0801706b20a04124800b018a032c1a083931366020420f8ccd0b3208d480c401789d2005a005c011003a00ec2f0806500d20c8427480c305020a141418031006e029c07880dd001603b2078c4e9067e139422b85a10036241a076c01100ca030c14282830062029c01b82810bc20c8419f80dd0726006c062c90b10fa031441640dd933a001c19f8a89072618fc00d8917121e246c4bc85f1209d030e2f084e9067e185c194831909d20cfc2e681150872115422782af05620a2400d88fd10fa030c416406589d20cfc02c80ff0b9a045421c8553087d01661488293055900ee19f843b04ce00ec06e803b04ce399c00c833f0876016473a8e3b04aa24a403f823515b9016620e80f11252008c69b403b8076391c011811a8077099c19f843b003a00ec09090171e9e094c011892900ca03b436088fc8077006419f83412096415c811903b1ec2094c6c8834f0086365200ec019067e016421d82670076007408b811b024e412c8118253069d049e19f8fd50243107c49482531f6d046e1a08ea91d461f8474e411780b200ec133833f08760d0406e811701e23a643f08e9081e30d0420e892904aa03c473b41178032007402c833f1d26152c1a740dd867e0964494842708423f3200ec0590076099c19f843b019600744948019067e0d0403280dd1cce10743428e91008634a206ec019067e0d042138421208209fc6c1406580320d0403280dd1b2a415c13e903a81bb006419f8341083e40d46c2827d208901961a08d2f1d523a8c1198e9c803b0d0403280dd04aa007412982a31a5e137475440dd867e0d0406e82590a9639dc73a80f187b23a0206ec341204640bc6b982332039019619f83410d6e019400e8253054634bc1198ea880cb0cfc0de8e7e80bb0d04143848d048a014e08b805c807701a402980651b5e077c01d40658682014c143802300d20cfc02e80650312049c15d4065813a))) (q (ReplayFast.packedGroup 6 0xd60248519006a3db2020c0411f9a1f8404140419f963eec0188fcc807f038c7b7401999ce00647ec403b801631fa01cc255004d000e00180aa800b000c002402d800600b2010c0030365002e001800a80230394001c01115b6000c5668010800703bc0018253004e086a008cfaf1bd2000c0088253004e3c7a008cf0f1bb23ebc7ba82350006094c01040038006081c0598ed7000637a40018faf00063c7c008801b211a000c01181e11fd900467ba800395b6000c7d4803b007a008c01c803f1bce00447f1403f840e00ec01e80230072000c0598096807b3c740448f168077000c78c804d0072000c6f18fa900223f2201cc0031a35009e11a8020802300440f0400d804e05140698273001a13c41a0858500723dec01d84d71f1500ee3a9838d0096135c6ef4039804e05fc069400d804e00347b6402780460242006cf71067e08b401c8f71067e02bc7bd80271ee6013c01d8cd51f12374c63b803f047207a472780b3018e1044006403b8072009c7b980ad00763362013c753071a009c7b883bf067e02bc7bd80391ba63e2c1bd823904ae0334727403b8126007c01f89e319a900e67b88e251ee600e404280e7017e3c2201ccf71067e08b201bc2d71f5900d6597809b10ba06a200cc01901f500ce00c8106806300641b6402f8032021a015c019014500a600c8204804f0064035402580321cf2010c01900fd007600c8ee2803700640a94017803206da008c019039d003e00c8154801b057435d81d515ee02f2005c011001e001e00c8007001a13a419f8341004a0a1c005801b003a005c0658d451832008425c84ab096e03a4131831705ea054411e861d0e561c3401d8943070e190a00bc01b004a007400b80f9051a00c200ec01b004a007401880070092009c03c809d079a0ee40158029085e064a015c341050e150419f84c10ca61234122870d1286205c4c88b730d1a190c0b0809f1f0639241cc4029813a13a4008855922961722013c01b00160d04012801d0062001c00684e9067e004400a8eff004e008425c84b71c4603a42ac85c90172097c203914b014a00a40c882b30252090c472888b120e260445782ef0cd607f43804021867e0d040088020804f0cfc1a08011086600861e883ef07d21f9200dc00b06820094143801d0062001c19f8e4b0036047c6a28eff02b2009c0588020804f13a40ab833f0682098418082f50ab20fb41e884ab1d922252010c4e9068214c42e8848d0e1a1974010401b86820094143801d00621504003833f0092005421d82670e4223a400d8079013a00d200dc33f0e4210ec7258d4502b21494447400b86820094143801d0062001c19f831906420aa400d8e4b1b5e35140be8159004e10ec0054027867e0d0401384ab01b21232013c3411d92008200dc319004a0c84154801d0062001c1a08015018203dc00b85a704ba178400d848d0e1a264c4768943125a20fc22682e30215005e711800d002e306434b4025800e0cfc1a08025014e029404e810d07a23bfc25884ab096e101c013802f005603dc711402f89d217842e4402b867e00aa013c00d09d200ba012c025003a00c42a0800709d20cfc0248015004e01e4047918b02ea00cc13080350142194c0814035867e10ec3908813125207fc04a82e9193e1ab2019c043170a101a013c01d0062001c0068341004e0c6418d803305f6196418f4033867e0d0477f800d09d215641f683d1097212c4255802f880e077407485d1006d009e19f83411dfe0074018801100720ca4190802703ae00bc33485ba805f00d41478032804f0cfc1a08eff001a01cc1f490f5032e0f442ac84b9004e00ba01cc33f06823bfc00e8031002200e40e8807300de0ccc0a684b70ad2064201cc01d0062003419f8341002200e41e884b9095612dc1d3802f026a156453c8264807300441f483eb016a00d2012c00d067e0d040088039008200f409a8133097205340288eff07a230141f4803500660094039828f042a05c2028c00d007200f4018801d026a12e41dc8193170a2392021c065006d00f601c80410212007401883410022012401e83b9011e0de409285ed10aa01bc03883a70a3214dc0a488f6807b007419f834100790106006833f0682029c04e810d07a212ac09a4039803a0cfc1a08039013a00f201cc01d002200c401c833f0682023c01eceff080e239201cc109067e0d04024810d09720be40958123100201bc03888ed10aa0b2c1f4849305560f4403c80270ab223c43058967058e23da013c4e9068213041628614803b004400e833f06820c0c086808d0972057c5df83d0803b001c018800d067e0d0401380a7014a02740f783d105ee12ac00e8135050d009e018800d004e00e426683cd0956101c0658ecd026a0bdc0f7815f0652083c11e88c8807300c42aa85570a82003419f84e50682004401c8eff180a3b341e88035006600941f4828f041e056c0748407016a064460c85190a720b7c031863f1116203c4ba89810bda129c1d24039804e00c42ab800706820ee40f581ed051a00f41bc804100720642020c4e9059a046201ccb85001a13a407e805901fe00e201ecb85000e00342748135005e03d413280fd00b200e607085cb006d009e018801106820cfc00382870226007401c81ed0aaa1394146848715ea212c5c2802700de20dc29d402789d2) (q (ReplayFast.packedGroup 4 0x110c00786bf16da2e0c72f8737005208d4366802f037203cc05e400b9bc6001400380490002008c5b6800f01521bcc348871d20e237cc5b88d9f1bc2033c0058375005a043c01f8c41037600ac8d68be10496093c0fd868f008e2aec03d8354801700040118df3003642cc0498de70676486468884110016310405b802b008a092483f8286800b005400380010f0e01040028c411bc2094c0154015802a004e00080130075005600387870085001e00a800f0de600040dd80548007000c7f58007002b002c64240078002003c34881bb23de3eba001c0010046000c7e480152001000e0018015000e00b464680bf15de010200ac09309ae2a0c020400780021f847f08fad0072379a001c049006a00540038002806b00d40004043817e010201fc01b21662fd2006c00f00020034768821f19c200b401acc7f0026378a006c001001a01046f1809301be004c63f802d077e09d2006c001003e378c0068013005a31fa009c02f1f51003613a80930f0e0c2c7308fc70042004c135852e800300d47b98001007e0a1a000c0351ee63dd40008f77001a010a01ac0351ee9010e3f08f7e806b00c47b740019ede00045028f7280033dd40008f7d006a135c0204035817e3dd2000c03519a214640218041077a00047b64043806a33440168aef18e5) (ReplayFast.packedGroup 3 0x11e0e000c010803c800700140018043000200240028dc100063c1c26b8f27027a3c5c0198f24800b000478f40039e32000600f80050002000c0068005000600c40004003800600da002c0010006007c0028241001e1afc08080d5046a33945d4807c800b0004018800c800300146ae8001056a0102000cfaf00023efc0038de9007200cc02b8fea800f3efc0018018800b000c186801e8007002c0098007001e1afc04c800b000a000c00b801d06b2104400a81f50082035457d801b004e08d412480bd01d6004200dcfad005a31f200ac001003642cc2008025091e005c1ee801d093a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37297 : (runProg 6 (evenMask 217) (s37297,get4 s37297 0) p37297).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h42 h50 h51 h57 h67 h69 h74 h82 h83 h85 h89 h98 h103 h105 h110 h115 h116 h117
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u39 := (R u103 Z1977 103)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s37297 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3996,(R (R Z7687 u21 21) u85 85),(R u1 Z13 1)⟩,⟨(R u32 Z1210 32),Z5060,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R (R Z2108 u9 9) u42 42) u57 57),(R Z6564 u98 98),(R (R (R Z2108 u9 9) u42 42) u57 57),(R (R (R Z2108 u9 9) u42 42) u57 57)⟩,⟨(R Z3126 u57 57),(R (R Z7246 u74 74) u89 89),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z314,Z4210,Z314,Z314⟩,⟨(R u96 Z1440 96),Z5259,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2337,(R (R Z6820 u21 21) u85 85),Z2337,Z2337⟩,⟨Z3320,(R Z7352 u89 89),Z3320,Z3320⟩⟩,⟨⟨(R Z613 u74 74),Z4430,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1605 96),Z5745,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u116 Z2674 116),(R Z6999 u98 98),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3510,Z7459,Z3510,Z3510⟩⟩,⟨⟨Z773,(R Z4672 u42 42),Z773,Z773⟩,⟨(R Z1893 u39 39),(R (R Z6246 u21 21) u85 85),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2959,(R Z7135 u98 98),Z2959,Z2959⟩,⟨Z3760,(R (R Z7579 u83 83) u89 89),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4050,(R (R Z7715 u89 89) u105 105),(R (R Z164 u2 2) u3 3)⟩,⟨Z1250,Z5091,Z1250,Z1250⟩,⟨Z2205,Z6704,Z2205,Z2205⟩,⟨Z3163,(R (R Z7276 u74 74) u105 105),Z3163,Z3163⟩⟩,⟨⟨Z386,Z4258,Z386,Z386⟩,⟨Z1489,Z5306,Z1489,Z1489⟩,⟨(R u48 Z2405 48),(R Z6887 u82 82),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3366,(R Z7380 u105 105),Z3366,Z3366⟩⟩,⟨⟨Z645,Z4478,Z645,Z645⟩,⟨(R u96 Z1648 96),(R Z5852 u42 42),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2748,(R Z7052 u74 74),Z2748,Z2748⟩,⟨Z3589,(R (R (R Z7507 u21 21) u82 82) u85 85),Z3589,Z3589⟩⟩,⟨⟨Z894,Z4718,Z894,Z894⟩,⟨Z1954,(R Z6390 u82 82),Z1954,Z1954⟩,⟨Z2996,(R (R Z7177 u74 74) u89 89),Z2996,Z2996⟩,⟨Z3826,(R (R Z7617 u83 83) u105 105),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4106,(R Z7769 u105 105),(R u1 Z205 1)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5144,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2242,(R (R (R Z6752 u21 21) u74 74) u85 85),Z2242,Z2242⟩,⟨(R Z3208 u110 110),(R Z7315 u82 82),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z512,Z4326,Z512,Z512⟩,⟨(R u32 Z1532 32),Z5480,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2458 48),Z6930,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3424,(R (R Z7412 u83 83) u89 89),Z3424,Z3424⟩⟩,⟨⟨Z680,Z4535,Z680,Z680⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6014,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2787,(R (R Z7088 u82 82) u105 105),Z2787,Z2787⟩,⟨Z3635,(R (R Z7528 u82 82) u98 98),Z3635,Z3635⟩⟩,⟨⟨(R u116 Z1034 116),(R Z4819 u42 42),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u103 Z2017 103),(R (R (R Z6455 u21 21) u85 85) u98 98),(R u103 Z2017 103),(R u103 Z2017 103)⟩,⟨Z3032,(R (R (R (R Z7203 u21 21) u74 74) u82 82) u85 85),Z3032,Z3032⟩,⟨Z3860,(R (R (R Z7647 u21 21) u85 85) u98 98),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4150,(R Z7830 u105 105),(R Z272 u2 2)⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z5201 u42 42),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u112 Z2287 112),Z6792,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3258,(R (R (R Z7333 u21 21) u85 85) u98 98),Z3258,Z3258⟩⟩,⟨⟨(R Z559 u67 67),Z4386,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1573 32),Z5621,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R Z6972 u21 21) u85 85) u98 98),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3462,(R (R Z7433 u21 21) u85 85),Z3462,Z3462⟩⟩,⟨⟨Z739,Z4610,Z739,Z739⟩,⟨Z1831,(R Z6130 u98 98),Z1831,Z1831⟩,⟨(R Z2865 u52 52),(R (R Z7114 u21 21) u85 85),(R Z2865 u52 52),(R Z2865 u52 52)⟩,⟨Z3672,(R (R Z7550 u82 82) u105 105),Z3672,Z3672⟩⟩,⟨⟨Z1154,(R Z4930 u42 42),Z1154,Z1154⟩,⟨(R u48 Z2045 48),(R (R Z6486 u21 21) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u116 Z3087 116),(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),(R u116 Z3087 116),(R u116 Z3087 116)⟩,⟨Z3879,(R (R Z7665 u21 21) u85 85),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4010,(R (R Z7693 u89 89) u98 98),(R u65 Z23 65)⟩,⟨(R u32 Z1219 32),Z5064,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2185 u74 74) u105 105) u110 110),Z6582,(R (R (R Z2185 u74 74) u105 105) u110 110),(R (R (R Z2185 u74 74) u105 105) u110 110)⟩,⟨Z3134,(R (R Z7253 u74 74) u98 98),Z3134,Z3134⟩⟩,⟨⟨(R u103 Z335 103),(R Z4226 u42 42),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u96 Z1450 96),Z5264,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R Z2344 u105 105) u110 110),(R (R Z6825 u21 21) u85 85),(R (R Z2344 u105 105) u110 110),(R (R Z2344 u105 105) u110 110)⟩,⟨Z3324,(R Z7357 u98 98),Z3324,Z3324⟩⟩,⟨⟨Z618,Z4446,Z618,Z618⟩,⟨Z1624,Z5759,Z1624,Z1624⟩,⟨(R u116 (R Z2678 u115 115) 116),(R Z7019 u105 105),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,⟨Z3528,(R (R (R Z7491 u82 82) u83 83) u98 98),Z3528,Z3528⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4682,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u103 Z1899 103),Z6290,(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨Z2978,Z7147,Z2978,Z2978⟩,⟨Z3764,(R (R (R Z7590 u83 83) u98 98) u105 105),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z184,Z4066,(R Z7727 u89 89),Z184⟩,⟨(R (R Z1280 u9 9) u57 57),Z5104,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2212,(R Z6717 u82 82),Z2212,Z2212⟩,⟨Z3179,(R Z7291 u74 74),Z3179,Z3179⟩⟩,⟨⟨Z398,Z4274,Z398,Z398⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z5375 u42 42),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2428 112),Z6897,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3384,Z7397,Z3384,Z3384⟩⟩,⟨⟨Z654,Z4492,Z654,Z654⟩,⟨(R u96 Z1652 96),Z5871,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2759 u50 50),Z7059,(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3595,(R (R (R Z7511 u21 21) u82 82) u85 85),Z3595,Z3595⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4742,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R (R Z1972 u98 98) u110 110),(R Z6400 u82 82),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨Z3005,(R Z7183 u74 74),Z3005,Z3005⟩,⟨Z3831,(R (R (R (R Z7633 u21 21) u85 85) u89 89) u98 98),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z247,Z4122,(R Z7779 u105 105),Z247⟩,⟨Z1360,Z5148,Z1360,Z1360⟩,⟨(R u48 Z2259 48),(R Z6765 u82 82),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3228,(R Z7319 u82 82),Z3228,Z3228⟩⟩,⟨⟨Z531,(R Z4344 u42 42),Z531,Z531⟩,⟨(R u96 Z1546 96),Z5537,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2467 48),(R (R Z6948 u82 82) u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3432,(R Z7419 u83 83),Z3432,Z3432⟩⟩,⟨⟨Z695,Z4546,Z695,Z695⟩,⟨(R (R (R Z1737 u2 2) u42 42) u50 50),(R Z6035 u74 74),(R (R (R Z1737 u2 2) u42 42) u50 50),(R (R (R Z1737 u2 2) u42 42) u50 50)⟩,⟨Z2802,(R (R Z7097 u83 83) u98 98),Z2802,Z2802⟩,⟨Z3642,(R Z7534 u82 82),Z3642,Z3642⟩⟩,⟨⟨Z1108,(R Z4861 u42 42),Z1108,Z1108⟩,⟨(R u103 Z2021 103),(R (R Z6461 u21 21) u85 85),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z3046 u115 115),(R (R Z7207 u74 74) u82 82),(R Z3046 u115 115),(R Z3046 u115 115)⟩,⟨Z3864,(R (R (R Z7651 u21 21) u85 85) u98 98),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z291,Z4170,Z291,Z291⟩,⟨(R (R Z1412 u83 83) u89 89),Z5217,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2304,(R (R Z6796 u82 82) u98 98),Z2304,Z2304⟩,⟨Z3264,(R (R Z7338 u21 21) u85 85),Z3264,Z3264⟩⟩,⟨⟨(R Z564 u67 67),Z4400,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1577 32),(R Z5636 u42 42),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u113 Z2518 113),(R (R Z6977 u21 21) u85 85),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3467,(R Z7441 u89 89),Z3467,Z3467⟩⟩,⟨⟨Z747,Z4618,Z747,Z747⟩,⟨(R u116 Z1852 116),Z6151,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2870,(R (R Z7118 u89 89) u98 98),Z2870,Z2870⟩,⟨Z3699,(R Z7565 u82 82),Z3699,Z3699⟩⟩,⟨⟨Z1173,Z4957,Z1173,Z1173⟩,⟨(R u112 (R u103 Z2058 103) 112),(R (R Z6494 u89 89) u98 98),(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,⟨(R u116 Z3098 116),(R (R (R (R Z7231 u21 21) u74 74) u85 85) u105 105),(R u116 Z3098 116),(R u116 Z3098 116)⟩,⟨Z3883,(R (R (R Z7670 u21 21) u85 85) u105 105),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4026,(R (R Z7698 u89 89) u105 105),(R u65 Z62 65)⟩,⟨(R u96 Z1235 96),Z5069,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2189,Z6624,Z2189,Z2189⟩,⟨Z3147,(R (R Z7258 u74 74) u105 105),Z3147,Z3147⟩⟩,⟨⟨Z354,Z4234,Z354,Z354⟩,⟨(R u96 Z1457 96),Z5272,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2351 48),(R Z6830 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3328,Z7362,Z3328,Z3328⟩⟩,⟨⟨Z626,Z4454,Z626,Z626⟩,⟨(R u32 Z1633 32),Z5805,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u49 Z2687 49),(R (R (R Z7041 u21 21) u74 74) u85 85),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3540,(R (R Z7497 u82 82) u83 83),Z3540,Z3540⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4696,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1931,(R (R (R Z6354 u21 21) u82 82) u85 85),Z1931,Z1931⟩,⟨Z2985,(R Z7154 u105 105),Z2985,Z2985⟩,⟨Z3771,(R Z7600 u83 83),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4078,(R (R Z7734 u98 98) u105 105),(R Z188 u67 67)⟩,⟨Z1313,Z5122,Z1313,Z1313⟩,⟨Z2232,Z6729,Z2232,Z2232⟩,⟨Z3184,Z7305,Z3184,Z3184⟩⟩,⟨⟨Z405,Z4290,Z405,Z405⟩,⟨(R (R Z1518 u85 85) u89 89),Z5429,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 (R u103 Z2432 103) 112),(R (R Z6906 u74 74) u89 89),(R u112 (R u103 Z2432 103) 112),(R u112 (R u103 Z2432 103) 112)⟩,⟨Z3394,(R Z7403 u82 82),Z3394,Z3394⟩⟩,⟨⟨(R Z668 u69 69),Z4502,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1656 96),Z5951,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2777,(R Z7069 u83 83),Z2777,Z2777⟩,⟨Z3615,(R (R (R Z7515 u82 82) u89 89) u105 105),Z3615,Z3615⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),(R Z4761 u42 42),(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u103 Z2006 103),(R (R (R Z6404 u21 21) u83 83) u85 85),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7188 u74 74) u82 82),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z3848,(R (R (R Z7638 u21 21) u85 85) u89 89),Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z255,Z4130,Z7796,Z255⟩,⟨Z1372,(R Z5173 u42 42),Z1372,Z1372⟩,⟨(R u112 Z2273 112),Z6770,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3236,(R Z7323 u83 83),Z3236,Z3236⟩⟩,⟨⟨Z539,Z4358,Z539,Z539⟩,⟨(R u96 Z1556 96),Z5582,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2475 112),(R (R (R Z6959 u21 21) u83 83) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3437,(R (R (R Z7424 u21 21) u85 85) u98 98),Z3437,Z3437⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4570,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z6064 u98 98),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u103 Z2821 103),(R Z7104 u83 83),(R u103 Z2821 103),(R u103 Z2821 103)⟩,⟨Z3656,(R (R Z7539 u82 82) u105 105),Z3656,Z3656⟩⟩,⟨⟨Z1137,Z4904,Z1137,Z1137⟩,⟨(R u103 Z2025 103),(R (R (R Z6465 u21 21) u85 85) u105 105),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R Z3051 u115 115),(R (R (R Z7216 u74 74) u83 83) u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩,⟨Z3871,(R (R Z7656 u21 21) u85 85),Z3871,Z3871⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4182,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u32 Z1419 32),Z5230,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2311,(R Z6804 u82 82),Z2311,Z2311⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7342 u21 21) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z588,Z4408,Z588,Z588⟩,⟨(R u32 Z1581 32),(R Z5687 u42 42),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R (R Z6981 u21 21) u85 85),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,⟨Z3495,(R (R Z7446 u98 98) u105 105),Z3495,Z3495⟩⟩,⟨⟨Z762,(R Z4656 u42 42),Z762,Z762⟩,⟨(R u116 Z1864 116),(R (R (R Z6187 u21 21) u74 74) u85 85),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2879 116),(R Z7125 u89 89),(R u116 Z2879 116),(R u116 Z2879 116)⟩,⟨Z3706,(R (R (R Z7569 u21 21) u83 83) u85 85),Z3706,Z3706⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z4996,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u112 Z2067 112),(R Z6524 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3108,(R (R (R Z7236 u21 21) u74 74) u85 85),Z3108,Z3108⟩,⟨Z3919,(R (R Z7679 u21 21) u85 85),Z3919,Z3919⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z4034,(R (R Z7705 u89 89) u105 105),Z159⟩,⟨(R u96 Z1242 96),Z5077,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2200,Z6676,Z2200,Z2200⟩,⟨(R Z3155 u117 117),(R Z7270 u74 74),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z378,Z4242,Z378,Z378⟩,⟨Z1473,Z5298,Z1473,Z1473⟩,⟨(R u48 Z2364 48),(R Z6837 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3339,Z7369,Z3339,Z3339⟩⟩,⟨⟨Z633,Z4466,Z633,Z633⟩,⟨(R u96 Z1644 96),Z5813,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2734,(R (R Z7046 u74 74) u105 105),Z2734,Z2734⟩,⟨Z3559,(R (R (R (R Z7502 u21 21) u82 82) u85 85) u98 98),Z3559,Z3559⟩⟩,⟨⟨Z830,Z4708,Z830,Z830⟩,⟨Z1942,(R Z6372 u82 82),Z1942,Z1942⟩,⟨Z2991,Z7165,Z2991,Z2991⟩,⟨Z3820,(R Z7608 u83 83),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z4094 u42 42),(R Z7747 u98 98),(R Z192 u67 67)⟩,⟨Z1317,Z5139,Z1317,Z1317⟩,⟨(R Z2237 u105 105),Z6743,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3202,(R (R Z7310 u82 82) u98 98),Z3202,Z3202⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4310,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1522 32),Z5459,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 (R u103 Z2436 103) 112),(R (R Z6920 u21 21) u85 85),(R u112 (R u103 Z2436 103) 112),(R u112 (R u103 Z2436 103) 112)⟩,⟨Z3412,(R Z7408 u82 82),Z3412,Z3412⟩⟩,⟨⟨Z676,Z4518,Z676,Z676⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5974 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2781 u117 117),(R (R (R Z7083 u21 21) u82 82) u85 85),(R Z2781 u117 117),(R Z2781 u117 117)⟩,⟨Z3619,(R (R Z7523 u82 82) u98 98),Z3619,Z3619⟩⟩,⟨⟨Z991,Z4775,Z991,Z991⟩,⟨(R u103 Z2013 103),(R (R (R Z6450 u21 21) u85 85) u89 89),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z3026,(R Z7197 u74 74),Z3026,Z3026⟩,⟨Z3855,(R (R (R Z7642 u21 21) u85 85) u89 89),Z3855,Z3855⟩⟩⟩,⟨⟨⟨Z262,Z4142,(R Z7802 u105 105),Z262⟩,⟨Z1380,Z5184,Z1380,Z1380⟩,⟨(R u112 Z2280 112),(R (R Z6781 u21 21) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3252,(R Z7329 u83 83),Z3252,Z3252⟩⟩,⟨⟨Z548,Z4372,Z548,Z548⟩,⟨(R u96 Z1560 96),(R Z5601 u42 42),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2483 112),(R (R Z6964 u83 83) u105 105),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3452,(R (R Z7429 u21 21) u85 85),Z3452,Z3452⟩⟩,⟨⟨Z735,(R Z4596 u42 42),Z735,Z735⟩,⟨Z1818,Z6100,Z1818,Z1818⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R Z7109 u21 21) u85 85),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z3665,(R Z7545 u82 82),Z3665,Z3665⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z4916,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u103 Z2029 103),(R (R Z6476 u21 21) u85 85),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z3078 u52 52),(R (R (R Z7220 u74 74) u83 83) u105 105),(R Z3078 u52 52),(R Z3078 u52 52)⟩,⟨Z3875,(R (R (R Z7660 u21 21) u85 85) u105 105),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z300,Z4198,Z300,Z300⟩,⟨(R u32 Z1426 32),Z5242,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2315,(R Z6815 u83 83),Z2315,Z2315⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7346 u89 89) u105 105),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z600,Z4418,Z600,Z600⟩,⟨(R u96 Z1601 96),(R Z5733 u42 42),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u116 Z2670 116),(R Z6990 u89 89),(R u116 Z2670 116),(R u116 Z2670 116)⟩,⟨Z3501,(R Z7451 u98 98),Z3501,Z3501⟩⟩,⟨⟨Z767,(R Z4664 u42 42),Z767,Z767⟩,⟨Z1880,(R (R Z6206 u74 74) u105 105),Z1880,Z1880⟩,⟨(R u113 Z2921 113),(R (R Z7130 u98 98) u105 105),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3735,(R (R (R Z7574 u21 21) u83 83) u85 85),Z3735,Z3735⟩⟩,⟨⟨Z1201,Z5027,Z1201,Z1201⟩,⟨(R u112 Z2074 112),(R Z6540 u98 98),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3119,(R (R (R Z7241 u74 74) u89 89) u105 105),Z3119,Z3119⟩,⟨Z3982,(R (R Z7683 u21 21) u85 85),Z3982,Z3982⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3998,(R (R Z7689 u89 89) u98 98),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R u32 Z1212 32),Z5061,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z6566 u98 98),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R Z3130 u57 57),(R (R Z7247 u74 74) u89 89),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R (R Z323 u3 3) u39 39),Z4212,(R (R Z323 u3 3) u39 39),(R (R Z323 u3 3) u39 39)⟩,⟨(R u96 Z1444 96),(R Z5261 u42 42),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2341,(R (R Z6821 u21 21) u85 85),Z2341,Z2341⟩,⟨Z3321,(R Z7353 u98 98),Z3321,Z3321⟩⟩,⟨⟨(R Z614 u74 74),Z4434,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1606 96),Z5746,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u116 (R Z2675 u115 115) 116),(R Z7000 u98 98),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,⟨Z3512,Z7460,Z3512,Z3512⟩⟩,⟨⟨Z774,Z4674,Z774,Z774⟩,⟨(R Z1894 u39 39),(R (R Z6247 u21 21) u85 85),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7138 u105 105),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3761,(R (R Z7580 u83 83) u89 89),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4054,(R (R Z7716 u89 89) u105 105),(R (R Z165 u2 2) u3 3)⟩,⟨Z1255,(R Z5095 u42 42),Z1255,Z1255⟩,⟨Z2206,Z6708,Z2206,Z2206⟩,⟨Z3167,(R Z7284 u74 74),Z3167,Z3167⟩⟩,⟨⟨Z389,Z4262,Z389,Z389⟩,⟨(R Z1490 u21 21),(R Z5333 u42 42),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2407 48),(R (R Z6889 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3375,(R Z7381 u105 105),Z3375,Z3375⟩⟩,⟨⟨Z647,(R Z4486 u42 42),Z647,Z647⟩,⟨(R u96 Z1649 96),Z5858,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2749,(R Z7055 u83 83),Z2749,Z2749⟩,⟨Z3591,(R (R (R Z7508 u21 21) u82 82) u85 85),Z3591,Z3591⟩⟩,⟨⟨(R Z905 u50 50),Z4722,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1960,(R Z6392 u82 82),Z1960,Z1960⟩,⟨Z2997,(R (R Z7178 u74 74) u98 98),Z2997,Z2997⟩,⟨Z3827,(R Z7627 u83 83),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4110,Z7773,(R u1 Z207 1)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z5145,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2247 48),(R (R Z6753 u74 74) u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3210 u110 110),(R Z7316 u82 82),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z518,Z4330,Z518,Z518⟩,⟨(R u32 Z1533 32),(R Z5492 u42 42),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2461 48),(R (R Z6934 u21 21) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3427,(R (R Z7413 u83 83) u98 98),Z3427,Z3427⟩⟩,⟨⟨Z692,Z4536,Z692,Z692⟩,⟨(R (R Z1733 u42 42) u50 50),Z6018,(R (R Z1733 u42 42) u50 50),(R (R Z1733 u42 42) u50 50)⟩,⟨Z2789,(R Z7091 u82 82),Z2789,Z2789⟩,⟨Z3637,(R (R Z7530 u82 82) u98 98),Z3637,Z3637⟩⟩,⟨⟨(R u116 Z1035 116),(R Z4831 u42 42),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u103 Z2018 103),(R (R (R Z6456 u21 21) u85 85) u98 98),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z3035,(R (R (R Z7204 u74 74) u82 82) u89 89),Z3035,Z3035⟩,⟨Z3861,(R (R (R Z7648 u21 21) u85 85) u98 98),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z287,Z4154,Z287,Z287⟩,⟨(R (R Z1408 u83 83) u89 89),Z5203,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2292,(R (R Z6793 u82 82) u83 83),Z2292,Z2292⟩,⟨Z3260,(R (R Z7334 u21 21) u85 85),Z3260,Z3260⟩⟩,⟨⟨(R Z560 u67 67),(R Z4394 u42 42),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1574 32),Z5624,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u113 Z2508 113),(R (R Z6973 u21 21) u85 85),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3463,(R (R Z7434 u89 89) u98 98),Z3463,Z3463⟩⟩,⟨⟨Z740,Z4613,Z740,Z740⟩,⟨Z1833,(R Z6132 u98 98),Z1833,Z1833⟩,⟨(R Z2866 u52 52),(R (R Z7115 u21 21) u85 85),(R Z2866 u52 52),(R Z2866 u52 52)⟩,⟨Z3675,(R (R Z7551 u82 82) u105 105),Z3675,Z3675⟩⟩,⟨⟨Z1155,Z4932,Z1155,Z1155⟩,⟨(R u48 Z2047 48),(R (R Z6488 u21 21) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u116 Z3092 116),(R (R (R (R Z7228 u21 21) u74 74) u85 85) u98 98),(R u116 Z3092 116),(R u116 Z3092 116)⟩,⟨Z3880,(R (R Z7666 u21 21) u85 85),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4014,(R (R Z7694 u89 89) u98 98),(R u65 Z31 65)⟩,⟨(R u32 Z1221 32),(R Z5066 u42 42),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2186 u74 74) u98 98) u105 105),(R Z6602 u105 105),(R (R (R Z2186 u74 74) u98 98) u105 105),(R (R (R Z2186 u74 74) u98 98) u105 105)⟩,⟨Z3135,(R (R Z7255 u74 74) u98 98),Z3135,Z3135⟩⟩,⟨⟨(R u103 Z336 103),(R Z4228 u42 42),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u96 Z1451 96),Z5265,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2345 u110 110),(R (R Z6826 u21 21) u85 85),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3325,(R Z7358 u98 98),Z3325,Z3325⟩⟩,⟨⟨Z620,Z4448,Z620,Z620⟩,⟨(R u32 Z1627 32),(R Z5799 u42 42),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u116 (R Z2679 u115 115) 116),(R Z7020 u105 105),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,⟨Z3531,(R (R Z7492 u82 82) u83 83),Z3531,Z3531⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4686,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1922 u69 69) u117 117),(R (R Z6302 u21 21) u85 85),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2979,Z7148,Z2979,Z2979⟩,⟨Z3765,(R (R Z7595 u83 83) u98 98),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z185,Z4070,(R Z7729 u89 89),Z185⟩,⟨Z1307,Z5110,Z1307,Z1307⟩,⟨Z2223,(R Z6718 u83 83),Z2223,Z2223⟩,⟨Z3180,(R Z7294 u83 83),Z3180,Z3180⟩⟩,⟨⟨Z401,Z4278,Z401,Z401⟩,⟨(R (R Z1514 u85 85) u89 89),Z5386,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 (R u103 Z2429 103) 112),(R (R Z6903 u74 74) u82 82),(R u112 (R u103 Z2429 103) 112),(R u112 (R u103 Z2429 103) 112)⟩,⟨Z3385,(R (R (R Z7399 u21 21) u82 82) u85 85),Z3385,Z3385⟩⟩,⟨⟨Z660,Z4494,Z660,Z660⟩,⟨(R u96 Z1653 96),Z5879,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2774,Z7060,Z2774,Z2774⟩,⟨Z3596,(R (R (R Z7512 u82 82) u89 89) u98 98),Z3596,Z3596⟩⟩,⟨⟨Z941,Z4751,Z941,Z941⟩,⟨(R Z1974 u110 110),(R (R (R Z6401 u21 21) u83 83) u85 85),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3006,(R Z7184 u74 74),Z3006,Z3006⟩,⟨Z3832,(R (R (R Z7634 u21 21) u85 85) u89 89),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z249,Z4123,(R Z7780 u105 105),Z249⟩,⟨Z1362,Z5152,Z1362,Z1362⟩,⟨(R u48 Z2260 48),(R Z6766 u83 83),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3233,(R (R (R Z7320 u21 21) u83 83) u85 85),Z3233,Z3233⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4346,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1547 96),Z5540,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2471 48),(R (R Z6949 u82 82) u98 98),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3433,(R Z7421 u83 83),Z3433,Z3433⟩⟩,⟨⟨Z697,Z4550,Z697,Z697⟩,⟨Z1765,(R (R Z6054 u21 21) u85 85),Z1765,Z1765⟩,⟨(R (R Z2808 u39 39) u51 51),(R Z7099 u83 83),(R (R Z2808 u39 39) u51 51),(R (R Z2808 u39 39) u51 51)⟩,⟨Z3644,(R Z7535 u82 82),Z3644,Z3644⟩⟩,⟨⟨Z1113,Z4863,Z1113,Z1113⟩,⟨(R u103 Z2022 103),(R (R Z6462 u21 21) u85 85),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z3047 u115 115),(R (R (R Z7208 u74 74) u82 82) u105 105),(R Z3047 u115 115),(R Z3047 u115 115)⟩,⟨Z3866,(R (R Z7652 u21 21) u85 85),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z292,Z4172,Z292,Z292⟩,⟨Z1413,Z5223,Z1413,Z1413⟩,⟨Z2305,(R Z6801 u82 82),Z2305,Z2305⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7339 u21 21) u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z565,Z4402,Z565,Z565⟩,⟨(R u32 Z1578 32),Z5649,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u113 Z2519 113),(R (R Z6978 u21 21) u85 85),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3488,(R Z7442 u89 89),Z3488,Z3488⟩⟩,⟨⟨Z748,(R Z4650 u42 42),Z748,Z748⟩,⟨Z1853,(R (R Z6178 u74 74) u82 82),Z1853,Z1853⟩,⟨(R u116 Z2872 116),(R Z7119 u89 89),(R u116 Z2872 116),(R u116 Z2872 116)⟩,⟨Z3701,(R Z7566 u82 82),Z3701,Z3701⟩⟩,⟨⟨Z1184,(R Z4972 u42 42),Z1184,Z1184⟩,⟨(R u112 (R u103 Z2061 103) 112),(R (R Z6496 u89 89) u98 98),(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,⟨Z3101,(R (R (R Z7233 u21 21) u74 74) u85 85),Z3101,Z3101⟩,⟨Z3884,(R (R (R Z7671 u21 21) u85 85) u105 105),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),Z4028,(R Z7701 u89 89),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨(R u96 Z1236 96),Z5070,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2191,(R Z6646 u105 105),Z2191,Z2191⟩,⟨Z3150,(R Z7262 u74 74),Z3150,Z3150⟩⟩,⟨⟨Z372,Z4235,Z372,Z372⟩,⟨(R u96 Z1458 96),Z5280,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2352 48),(R Z6834 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3333,(R Z7363 u105 105),Z3333,Z3333⟩⟩,⟨⟨Z627,Z4458,Z627,Z627⟩,⟨(R u32 Z1638 32),Z5809,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u49 Z2692 49),(R (R Z7042 u74 74) u89 89),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3542,(R (R Z7499 u82 82) u83 83),Z3542,Z3542⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4700,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1934,(R (R (R Z6355 u21 21) u82 82) u85 85),Z1934,Z1934⟩,⟨Z2988,(R Z7155 u105 105),Z2988,Z2988⟩,⟨Z3773,(R Z7602 u83 83),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4080,(R Z7738 u98 98),(R Z189 u67 67)⟩,⟨Z1314,Z5127,Z1314,Z1314⟩,⟨Z2234,(R (R Z6736 u21 21) u85 85),Z2234,Z2234⟩,⟨Z3189,(R (R Z7307 u82 82) u83 83),Z3189,Z3189⟩⟩,⟨⟨(R u65 Z443 65),Z4294,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1519,Z5432,Z1519,Z1519⟩,⟨(R u112 Z2433 112),(R (R Z6907 u74 74) u98 98),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3395,(R (R Z7404 u82 82) u105 105),Z3395,Z3395⟩⟩,⟨⟨(R Z669 u69 69),Z4506,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1657 96),Z5955,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2778,(R (R Z7070 u21 21) u85 85),Z2778,Z2778⟩,⟨Z3616,(R (R Z7517 u82 82) u89 89),Z3616,Z3616⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4763,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u103 Z2007 103),(R (R Z6410 u83 83) u98 98),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R (R Z7190 u21 21) u74 74) u85 85),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,⟨Z3849,(R (R (R Z7639 u21 21) u85 85) u89 89),Z3849,Z3849⟩⟩⟩,⟨⟨⟨Z256,Z4134,(R Z7799 u105 105),Z256⟩,⟨Z1374,(R Z5176 u42 42),Z1374,Z1374⟩,⟨(R u112 Z2274 112),Z6775,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3248,(R Z7324 u83 83),Z3248,Z3248⟩⟩,⟨⟨Z542,Z4362,Z542,Z542⟩,⟨(R u96 Z1557 96),Z5583,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2476 112),(R (R Z6960 u83 83) u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3439,(R (R Z7425 u21 21) u85 85),Z3439,Z3439⟩⟩,⟨⟨(R Z721 u110 110),Z4574,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R (R (R Z1791 u3 3) u39 39) u51 51),(R Z6074 u105 105),(R (R (R Z1791 u3 3) u39 39) u51 51),(R (R (R Z1791 u3 3) u39 39) u51 51)⟩,⟨Z2822,(R Z7105 u83 83),Z2822,Z2822⟩,⟨Z3658,(R Z7542 u82 82),Z3658,Z3658⟩⟩,⟨⟨Z1141,Z4910,Z1141,Z1141⟩,⟨(R u103 Z2026 103),(R (R (R Z6466 u21 21) u85 85) u105 105),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z3052,(R (R (R Z7217 u74 74) u83 83) u98 98),Z3052,Z3052⟩,⟨Z3872,(R (R Z7657 u21 21) u85 85),Z3872,Z3872⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4186,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u32 Z1420 32),Z5235,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2312,(R (R (R Z6806 u21 21) u83 83) u85 85),Z2312,Z2312⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7343 u89 89) u98 98),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z590,Z4410,Z590,Z590⟩,⟨(R u32 Z1582 32),Z5712,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R (R Z6985 u89 89) u105 105),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,⟨Z3496,(R Z7448 u98 98),Z3496,Z3496⟩⟩,⟨⟨Z763,(R Z4658 u42 42),Z763,Z763⟩,⟨(R Z1866 u98 98),(R (R Z6196 u74 74) u98 98),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2882,(R Z7126 u89 89),Z2882,Z2882⟩,⟨Z3716,(R (R (R Z7570 u21 21) u83 83) u85 85),Z3716,Z3716⟩⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z5007,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u112 Z2070 112),(R Z6532 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3109,(R (R (R Z7237 u21 21) u74 74) u85 85),Z3109,Z3109⟩,⟨Z3959,(R (R Z7680 u21 21) u85 85),Z3959,Z3959⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z4038,(R Z7707 u89 89),Z160⟩,⟨(R u96 Z1244 96),Z5078,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2202,Z6680,Z2202,Z2202⟩,⟨(R Z3156 u117 117),(R (R Z7273 u74 74) u105 105),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z379,Z4246,Z379,Z379⟩,⟨Z1478,Z5303,Z1478,Z1478⟩,⟨Z2401,(R Z6846 u98 98),Z2401,Z2401⟩,⟨Z3351,Z7373,Z3351,Z3351⟩⟩,⟨⟨Z634,Z4468,Z634,Z634⟩,⟨(R u96 Z1645 96),Z5814,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2742,(R Z7048 u74 74),Z2742,Z2742⟩,⟨Z3560,(R (R (R Z7503 u21 21) u82 82) u85 85),Z3560,Z3560⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4710,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1943,(R (R Z6374 u82 82) u105 105),Z1943,Z1943⟩,⟨Z2993,(R (R Z7174 u74 74) u82 82),Z2993,Z2993⟩,⟨Z3821,(R Z7611 u83 83),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4098,(R (R Z7752 u98 98) u105 105),(R u1 Z195 1)⟩,⟨Z1327,(R Z5141 u42 42),Z1327,Z1327⟩,⟨(R Z2239 u105 105),(R Z6748 u74 74),(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨(R Z3205 u110 110),(R Z7311 u82 82),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u42 42),Z4314,(R (R (R Z481 u2 2) u9 9) u42 42),(R (R (R Z481 u2 2) u9 9) u42 42)⟩,⟨(R u32 Z1523 32),Z5463,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2437 112),(R Z6922 u98 98),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3417,(R Z7409 u82 82),Z3417,Z3417⟩⟩,⟨⟨Z677,(R Z4526 u42 42),Z677,Z677⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5982 u21 21) u85 85),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2782 u117 117),(R (R Z7084 u82 82) u89 89),(R Z2782 u117 117),(R Z2782 u117 117)⟩,⟨Z3620,(R (R (R Z7524 u82 82) u98 98) u105 105),Z3620,Z3620⟩⟩,⟨⟨Z992,Z4779,Z992,Z992⟩,⟨(R u103 Z2014 103),(R (R (R Z6452 u21 21) u85 85) u89 89),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z3028,(R Z7198 u74 74),Z3028,Z3028⟩,⟨Z3856,(R (R (R Z7643 u21 21) u85 85) u98 98),Z3856,Z3856⟩⟩⟩,⟨⟨⟨Z263,Z4146,Z7817,Z263⟩,⟨Z1385,Z5185,Z1385,Z1385⟩,⟨(R u112 Z2281 112),(R Z6783 u98 98),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3254,(R Z7330 u83 83),Z3254,Z3254⟩⟩,⟨⟨Z550,Z4374,Z550,Z550⟩,⟨(R u96 Z1561 96),Z5603,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2484 112),(R Z6966 u83 83),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3455,(R (R Z7430 u21 21) u85 85),Z3455,Z3455⟩⟩,⟨⟨Z736,Z4598,Z736,Z736⟩,⟨Z1819,(R Z6102 u74 74),Z1819,Z1819⟩,⟨Z2844,(R (R Z7110 u21 21) u85 85),Z2844,Z2844⟩,⟨Z3666,(R (R Z7547 u82 82) u105 105),Z3666,Z3666⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z4924,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z2030,(R (R Z6480 u21 21) u85 85),Z2030,Z2030⟩,⟨(R u116 Z3080 116),(R (R Z7223 u74 74) u83 83),(R u116 Z3080 116),(R u116 Z3080 116)⟩,⟨Z3876,(R (R Z7662 u21 21) u85 85),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z302,Z4202,Z302,Z302⟩,⟨(R u32 Z1430 32),Z5247,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2319,(R Z6816 u83 83),Z2319,Z2319⟩,⟨Z3317,(R Z7348 u89 89),Z3317,Z3317⟩⟩,⟨⟨Z601,Z4422,Z601,Z601⟩,⟨(R u96 Z1602 96),Z5738,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u116 Z2671 116),(R Z6991 u89 89),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3503,(R Z7452 u98 98),Z3503,Z3503⟩⟩,⟨⟨Z768,(R Z4666 u42 42),Z768,Z768⟩,⟨Z1881,(R Z6216 u74 74),Z1881,Z1881⟩,⟨(R u113 Z2924 113),(R Z7132 u98 98),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3756,(R (R (R Z7575 u21 21) u83 83) u85 85),Z3756,Z3756⟩⟩,⟨⟨(R u32 Z1203 32),Z5057,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2076 112),(R Z6552 u98 98),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3120,(R (R Z7243 u74 74) u89 89),Z3120,Z3120⟩,⟨Z3986,(R (R Z7684 u21 21) u85 85),Z3986,Z3986⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4002,(R (R (R Z7690 u89 89) u98 98) u105 105),(R u65 Z21 65)⟩,⟨(R u32 Z1215 32),Z5062,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R (R Z2183 u98 98) u105 105) u110 110),(R Z6568 u98 98),(R (R (R Z2183 u98 98) u105 105) u110 110),(R (R (R Z2183 u98 98) u105 105) u110 110)⟩,⟨(R Z3131 u57 57),(R (R Z7248 u74 74) u98 98),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R (R Z326 u3 3) u39 39),Z4214,(R (R Z326 u3 3) u39 39),(R (R Z326 u3 3) u39 39)⟩,⟨(R u96 Z1445 96),Z5262,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R Z2342 u105 105) u110 110),(R (R (R Z6822 u21 21) u85 85) u105 105),(R (R Z2342 u105 105) u110 110),(R (R Z2342 u105 105) u110 110)⟩,⟨Z3322,(R Z7354 u98 98),Z3322,Z3322⟩⟩,⟨⟨Z616,(R Z4442 u42 42),Z616,Z616⟩,⟨(R u96 Z1607 96),Z5748,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u116 (R Z2676 u115 115) 116),Z7001,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,⟨Z3514,Z7466,Z3514,Z3514⟩⟩,⟨⟨Z775,Z4676,Z775,Z775⟩,⟨Z1896,Z6274,Z1896,Z1896⟩,⟨(R (R (R Z2970 u42 42) u50 50) u57 57),Z7143,(R (R (R Z2970 u42 42) u50 50) u57 57),(R (R (R Z2970 u42 42) u50 50) u57 57)⟩,⟨Z3762,(R (R Z7584 u83 83) u89 89),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z179,Z4058,(R (R Z7717 u89 89) u105 105),Z179⟩,⟨(R (R Z1278 u9 9) u57 57),Z5097,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2207,Z6710,Z2207,Z2207⟩,⟨Z3175,(R Z7287 u74 74),Z3175,Z3175⟩⟩,⟨⟨Z391,Z4266,Z391,Z391⟩,⟨Z1502,Z5342,Z1502,Z1502⟩,⟨(R u48 Z2408 48),(R Z6894 u105 105),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3378,Z7394,Z3378,Z3378⟩⟩,⟨⟨Z648,(R Z4488 u42 42),Z648,Z648⟩,⟨(R u96 Z1650 96),Z5869,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2750,(R (R Z7056 u21 21) u85 85),Z2750,Z2750⟩,⟨Z3593,(R (R (R Z7509 u21 21) u82 82) u85 85),Z3593,Z3593⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4726,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1966,(R Z6396 u82 82),Z1966,Z1966⟩,⟨Z2998,(R Z7179 u74 74),Z2998,Z2998⟩,⟨Z3829,(R Z7629 u83 83),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4114,Z7774,(R u1 Z212 1)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z5146,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2248 48),(R Z6759 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3211,(R Z7317 u82 82),Z3211,Z3211⟩⟩,⟨⟨Z519,Z4334,Z519,Z519⟩,⟨(R u32 Z1534 32),Z5501,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2462 48),(R Z6936 u98 98),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3428,(R Z7415 u83 83),Z3428,Z3428⟩⟩,⟨⟨Z693,Z4538,Z693,Z693⟩,⟨(R (R Z1735 u2 2) u50 50),Z6022,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨Z2791,(R (R (R Z7095 u21 21) u83 83) u85 85),Z2791,Z2791⟩,⟨Z3639,(R Z7531 u82 82),Z3639,Z3639⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4854,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R u103 Z2019 103),(R (R Z6458 u21 21) u85 85),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z3037,(R (R (R Z7205 u74 74) u82 82) u98 98),Z3037,Z3037⟩,⟨Z3862,(R (R (R Z7649 u21 21) u85 85) u98 98),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z288,(R Z4162 u42 42),Z288,Z288⟩,⟨(R Z1409 u89 89),Z5211,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2295,(R (R (R Z6794 u21 21) u82 82) u85 85),Z2295,Z2295⟩,⟨Z3261,(R (R Z7335 u21 21) u85 85),Z3261,Z3261⟩⟩,⟨⟨(R Z562 u67 67),(R Z4396 u42 42),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1575 32),(R Z5632 u42 42),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u113 Z2509 113),(R (R Z6974 u21 21) u85 85),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3464,(R Z7435 u89 89),Z3464,Z3464⟩⟩,⟨⟨Z745,Z4614,Z745,Z745⟩,⟨(R Z1843 u52 52),(R Z6142 u105 105),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 Z2867 116),(R (R Z7116 u21 21) u85 85),(R u116 Z2867 116),(R u116 Z2867 116)⟩,⟨Z3677,(R Z7558 u82 82),Z3677,Z3677⟩⟩,⟨⟨Z1167,(R Z4945 u42 42),Z1167,Z1167⟩,⟨(R u48 Z2048 48),(R (R Z6490 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u116 Z3093 116),(R (R (R Z7229 u21 21) u74 74) u85 85),(R u116 Z3093 116),(R u116 Z3093 116)⟩,⟨Z3881,(R (R (R Z7668 u21 21) u85 85) u105 105),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4022 u42 42),(R (R Z7696 u89 89) u98 98),(R u65 Z32 65)⟩,⟨(R u96 Z1229 96),Z5067,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R (R Z2187 u74 74) u98 98) u105 105) u110 110),Z6612,(R (R (R (R Z2187 u74 74) u98 98) u105 105) u110 110),(R (R (R (R Z2187 u74 74) u98 98) u105 105) u110 110)⟩,⟨Z3137,(R (R Z7256 u74 74) u98 98),Z3137,Z3137⟩⟩,⟨⟨(R u103 Z346 103),Z4230,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u96 Z1452 96),Z5266,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R Z2346 u105 105) u110 110),(R (R Z6827 u21 21) u85 85),(R (R Z2346 u105 105) u110 110),(R (R Z2346 u105 105) u110 110)⟩,⟨Z3326,(R Z7359 u98 98),Z3326,Z3326⟩⟩,⟨⟨Z621,Z4450,Z621,Z621⟩,⟨(R u32 Z1628 32),(R Z5800 u42 42),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u49 Z2682 49),Z7029,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3534,(R (R Z7493 u82 82) u83 83),Z3534,Z3534⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4690,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1924,(R (R Z6304 u21 21) u85 85),Z1924,Z1924⟩,⟨Z2982,Z7150,Z2982,Z2982⟩,⟨Z3767,(R Z7597 u83 83),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z186,Z4072,(R Z7730 u89 89),Z186⟩,⟨Z1309,Z5116,Z1309,Z1309⟩,⟨Z2224,(R (R Z6719 u21 21) u85 85),Z2224,Z2224⟩,⟨Z3181,(R (R Z7295 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨Z403,(R Z4286 u42 42),Z403,Z403⟩,⟨(R Z1515 u89 89),Z5388,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2430 112),(R (R Z6904 u74 74) u83 83),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3392,(R (R Z7400 u82 82) u89 89),Z3392,Z3392⟩⟩,⟨⟨(R Z665 u69 69),Z4496,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1654 96),Z5923,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2775,(R Z7061 u105 105),Z2775,Z2775⟩,⟨Z3613,(R (R Z7513 u82 82) u89 89),Z3613,Z3613⟩⟩,⟨⟨(R Z958 u51 51),Z4757,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R (R Z1976 u98 98) u110 110),(R (R (R Z6402 u21 21) u83 83) u85 85),(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨Z3009,(R Z7185 u74 74),Z3009,Z3009⟩,⟨Z3842,(R (R (R Z7635 u21 21) u85 85) u89 89),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z250,Z4124,(R Z7781 u105 105),Z250⟩,⟨Z1363,(R Z5158 u42 42),Z1363,Z1363⟩,⟨(R u48 Z2261 48),(R (R Z6767 u21 21) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3234,(R (R Z7321 u83 83) u89 89),Z3234,Z3234⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4350,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1548 96),Z5541,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2473 112),(R Z6956 u82 82),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3434,(R Z7422 u83 83),Z3434,Z3434⟩⟩,⟨⟨Z705,(R Z4562 u42 42),Z705,Z705⟩,⟨(R (R Z1786 u39 39) u51 51),(R (R Z6056 u21 21) u85 85),(R (R Z1786 u39 39) u51 51),(R (R Z1786 u39 39) u51 51)⟩,⟨(R (R Z2810 u39 39) u51 51),(R (R Z7100 u83 83) u105 105),(R (R Z2810 u39 39) u51 51),(R (R Z2810 u39 39) u51 51)⟩,⟨Z3649,(R Z7536 u82 82),Z3649,Z3649⟩⟩,⟨⟨Z1114,Z4872,Z1114,Z1114⟩,⟨(R u103 Z2023 103),(R (R Z6463 u21 21) u85 85),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z3049 u115 115),(R (R Z7210 u74 74) u82 82),(R Z3049 u115 115),(R Z3049 u115 115)⟩,⟨Z3868,(R (R (R Z7653 u21 21) u85 85) u105 105),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z293,Z4174,Z293,Z293⟩,⟨(R u32 Z1414 32),Z5224,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2306,(R Z6802 u82 82),Z2306,Z2306⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7340 u21 21) u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z567,Z4404,Z567,Z567⟩,⟨(R u32 Z1579 32),Z5652,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u113 Z2520 113),(R (R Z6979 u21 21) u85 85),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3489,(R Z7444 u98 98),Z3489,Z3489⟩⟩,⟨⟨Z749,(R Z4652 u42 42),Z749,Z749⟩,⟨(R u116 Z1854 116),(R (R (R Z6185 u21 21) u74 74) u85 85),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2873 116),(R Z7120 u89 89),(R u116 Z2873 116),(R u116 Z2873 116)⟩,⟨Z3703,(R (R (R (R Z7567 u21 21) u83 83) u85 85) u89 89),Z3703,Z3703⟩⟩,⟨⟨Z1194,Z4979,Z1194,Z1194⟩,⟨(R u112 (R u103 Z2064 103) 112),(R (R Z6506 u89 89) u105 105),(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,⟨Z3105,(R (R (R Z7234 u21 21) u74 74) u85 85),Z3105,Z3105⟩,⟨Z3885,(R (R (R Z7672 u21 21) u85 85) u105 105),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z4030,(R Z7702 u89 89),Z141⟩,⟨(R u96 Z1238 96),Z5071,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2193,(R Z6650 u105 105),Z2193,Z2193⟩,⟨(R Z3152 u117 117),(R Z7263 u74 74),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z374,Z4236,Z374,Z374⟩,⟨Z1463,Z5283,Z1463,Z1463⟩,⟨(R u48 Z2362 48),(R Z6835 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3335,Z7365,Z3335,Z3335⟩⟩,⟨⟨Z628,Z4462,Z628,Z628⟩,⟨(R u32 Z1642 32),Z5811,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u49 Z2693 49),(R (R Z7043 u74 74) u98 98),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3553,(R (R Z7500 u82 82) u83 83),Z3553,Z3553⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4702,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1937,(R (R (R Z6356 u21 21) u82 82) u85 85),Z1937,Z1937⟩,⟨Z2989,(R Z7156 u105 105),Z2989,Z2989⟩,⟨Z3774,(R Z7603 u83 83),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4082,(R Z7739 u98 98),(R Z190 u67 67)⟩,⟨Z1315,Z5133,Z1315,Z1315⟩,⟨Z2235,Z6740,Z2235,Z2235⟩,⟨Z3191,(R (R (R Z7308 u21 21) u82 82) u85 85),Z3191,Z3191⟩⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z4302,(R (R (R Z455 u74 74) u89 89) u105 105),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,⟨(R u32 Z1520 32),(R Z5436 u42 42),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2434 112),(R Z6914 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3397,(R Z7406 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R Z670 u69 69),Z4510,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1658 96),Z5958,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2779,(R Z7072 u98 98),Z2779,Z2779⟩,⟨Z3617,(R (R Z7521 u82 82) u89 89),Z3617,Z3617⟩⟩,⟨⟨Z989,Z4769,Z989,Z989⟩,⟨(R u103 Z2009 103),(R Z6446 u83 83),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7191 u74 74) u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z3852,(R (R (R Z7640 u21 21) u85 85) u89 89),Z3852,Z3852⟩⟩⟩,⟨⟨⟨Z257,Z4136,(R Z7800 u105 105),Z257⟩,⟨Z1375,Z5178,Z1375,Z1375⟩,⟨(R u112 Z2275 112),Z6776,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3249,(R (R Z7325 u83 83) u105 105),Z3249,Z3249⟩⟩,⟨⟨Z544,Z4366,Z544,Z544⟩,⟨(R u96 Z1558 96),(R Z5591 u42 42),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2481 112),(R (R Z6961 u83 83) u98 98),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3445,(R (R Z7426 u21 21) u85 85),Z3445,Z3445⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4578,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u103 Z1796 103),Z6084,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u103 Z2823 103),(R (R (R Z7107 u21 21) u85 85) u89 89),(R u103 Z2823 103),(R u103 Z2823 103)⟩,⟨Z3660,(R Z7543 u82 82),Z3660,Z3660⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4911,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u103 Z2027 103),(R (R (R Z6468 u21 21) u85 85) u105 105),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z3075,(R (R Z7218 u74 74) u83 83),Z3075,Z3075⟩,⟨Z3873,(R (R Z7658 u21 21) u85 85),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4190,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u32 Z1424 32),Z5236,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2313,(R (R Z6807 u83 83) u89 89),Z2313,Z2313⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7344 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z591,Z4414,Z591,Z591⟩,⟨(R u96 Z1599 96),Z5720,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 Z2553 113),(R Z6987 u89 89),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3498,(R Z7449 u98 98),Z3498,Z3498⟩⟩,⟨⟨Z764,(R Z4660 u42 42),Z764,Z764⟩,⟨Z1871,(R Z6202 u74 74),Z1871,Z1871⟩,⟨(R u116 Z2885 116),(R Z7128 u98 98),(R u116 Z2885 116),(R u116 Z2885 116)⟩,⟨Z3719,(R (R (R (R Z7571 u21 21) u83 83) u85 85) u105 105),Z3719,Z3719⟩⟩,⟨⟨(R Z1199 u83 83),Z5012,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨(R u112 Z2071 112),(R Z6536 u98 98),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3113,(R (R (R Z7238 u74 74) u89 89) u98 98),Z3113,Z3113⟩,⟨Z3974,(R (R Z7681 u21 21) u85 85),Z3974,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z4042,(R Z7710 u89 89),Z161⟩,⟨(R u96 Z1245 96),(R Z5081 u42 42),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2203,Z6686,Z2203,Z2203⟩,⟨(R Z3157 u117 117),(R (R Z7274 u74 74) u105 105),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z380,Z4250,Z380,Z380⟩,⟨Z1482,Z5304,Z1482,Z1482⟩,⟨(R u48 Z2402 48),(R Z6866 u105 105),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3352,Z7375,Z3352,Z3352⟩⟩,⟨⟨Z638,Z4470,Z638,Z638⟩,⟨(R u96 Z1646 96),Z5815,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2743,(R Z7050 u74 74),Z2743,Z2743⟩,⟨Z3561,(R (R (R Z7504 u21 21) u82 82) u85 85),Z3561,Z3561⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4713,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1948,(R Z6384 u82 82),Z1948,Z1948⟩,⟨Z2994,(R (R Z7175 u74 74) u83 83),Z2994,Z2994⟩,⟨Z3823,(R (R Z7615 u83 83) u105 105),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4102,(R (R Z7753 u98 98) u105 105),(R u1 Z199 1)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z5142,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2240,(R (R Z6750 u74 74) u82 82),Z2240,Z2240⟩,⟨Z3206,(R Z7312 u82 82),Z3206,Z3206⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u42 42),Z4318,(R (R (R Z483 u2 2) u9 9) u42 42),(R (R (R Z483 u2 2) u9 9) u42 42)⟩,⟨(R u32 Z1530 32),Z5478,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2456 48),Z6923,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3418,(R Z7410 u82 82),Z3418,Z3418⟩⟩,⟨⟨Z678,Z4530,Z678,Z678⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5984 u21 21) u85 85),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2783 u117 117),(R (R Z7085 u82 82) u98 98),(R Z2783 u117 117),(R Z2783 u117 117)⟩,⟨Z3632,(R (R Z7526 u82 82) u98 98),Z3632,Z3632⟩⟩,⟨⟨(R Z1014 u52 52),(R Z4792 u42 42),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u103 Z2015 103),(R (R (R Z6453 u21 21) u85 85) u98 98),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z3029,(R Z7199 u74 74),Z3029,Z3029⟩,⟨Z3858,(R (R (R Z7644 u21 21) u85 85) u98 98),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z267,Z4147,(R Z7824 u105 105),Z267⟩,⟨Z1396,Z5186,Z1396,Z1396⟩,⟨(R u112 Z2285 112),Z6785,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3255,(R Z7331 u83 83),Z3255,Z3255⟩⟩,⟨⟨Z551,Z4378,Z551,Z551⟩,⟨Z1570,Z5606,Z1570,Z1570⟩,⟨(R u112 Z2485 112),(R Z6969 u83 83),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3456,(R (R Z7431 u21 21) u85 85),Z3456,Z3456⟩⟩,⟨⟨Z737,Z4602,Z737,Z737⟩,⟨Z1820,(R Z6114 u82 82),Z1820,Z1820⟩,⟨(R Z2862 u52 52),(R (R (R Z7111 u21 21) u85 85) u105 105),(R Z2862 u52 52),(R Z2862 u52 52)⟩,⟨Z3668,(R (R Z7548 u82 82) u105 105),Z3668,Z3668⟩⟩,⟨⟨(R Z1147 u82 82),Z4926,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u48 Z2041 48),(R (R Z6482 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3081,(R (R Z7224 u74 74) u83 83),Z3081,Z3081⟩,⟨Z3877,(R (R Z7663 u21 21) u85 85),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z303,Z4204,Z303,Z303⟩,⟨(R u32 Z1431 32),Z5253,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2335,(R (R (R Z6818 u21 21) u85 85) u89 89),Z2335,Z2335⟩,⟨Z3318,(R Z7350 u89 89),Z3318,Z3318⟩⟩,⟨⟨Z611,Z4424,Z611,Z611⟩,⟨(R u96 Z1603 96),Z5743,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u116 Z2672 116),(R Z6992 u98 98),(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3505,Z7453,Z3505,Z3505⟩⟩,⟨⟨Z771,(R Z4668 u42 42),Z771,Z771⟩,⟨Z1891,(R Z6224 u74 74),Z1891,Z1891⟩,⟨(R u113 Z2930 113),(R Z7133 u98 98),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3758,(R (R (R Z7576 u21 21) u83 83) u85 85),Z3758,Z3758⟩⟩,⟨⟨(R u32 Z1206 32),Z5058,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2105 u9 9) u42 42),(R Z6554 u98 98),(R (R Z2105 u9 9) u42 42),(R (R Z2105 u9 9) u42 42)⟩,⟨Z3121,(R (R Z7244 u74 74) u89 89),Z3121,Z3121⟩,⟨Z3990,(R (R Z7685 u21 21) u85 85),Z3990,Z3990⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4006,(R (R Z7692 u89 89) u98 98),(R u65 Z22 65)⟩,⟨(R u32 Z1218 32),Z5063,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R (R Z2184 u74 74) u98 98) u105 105) u110 110),(R Z6574 u105 105),(R (R (R (R Z2184 u74 74) u98 98) u105 105) u110 110),(R (R (R (R Z2184 u74 74) u98 98) u105 105) u110 110)⟩,⟨Z3132,(R (R (R Z7250 u74 74) u98 98) u105 105),Z3132,Z3132⟩⟩,⟨⟨Z334,Z4218,Z334,Z334⟩,⟨(R u96 Z1446 96),Z5263,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R Z2343 u105 105) u110 110),(R (R Z6824 u21 21) u85 85),(R (R Z2343 u105 105) u110 110),(R (R Z2343 u105 105) u110 110)⟩,⟨Z3323,(R (R Z7355 u98 98) u105 105),Z3323,Z3323⟩⟩,⟨⟨(R Z617 u74 74),(R Z4444 u42 42),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1608 96),Z5757,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u116 (R Z2677 u115 115) 116),(R Z7017 u105 105),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,⟨Z3515,(R (R (R (R Z7489 u21 21) u82 82) u83 83) u85 85),Z3515,Z3515⟩⟩,⟨⟨Z777,Z4678,Z777,Z777⟩,⟨(R Z1897 u39 39),Z6282,(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R (R (R Z2971 u42 42) u50 50) u57 57),(R Z7145 u105 105),(R (R (R Z2971 u42 42) u50 50) u57 57),(R (R (R Z2971 u42 42) u50 50) u57 57)⟩,⟨Z3763,(R (R Z7585 u83 83) u89 89),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z183,Z4062,(R Z7724 u89 89),Z183⟩,⟨(R (R Z1279 u9 9) u57 57),Z5100,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2209,(R Z6714 u74 74),Z2209,Z2209⟩,⟨Z3176,(R Z7289 u74 74),Z3176,Z3176⟩⟩,⟨⟨Z392,Z4270,Z392,Z392⟩,⟨Z1508,Z5368,Z1508,Z1508⟩,⟨(R u48 Z2411 48),Z6896,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3380,Z7395,Z3380,Z3380⟩⟩,⟨⟨Z651,Z4490,Z651,Z651⟩,⟨(R u96 Z1651 96),Z5870,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2754,(R Z7058 u98 98),Z2754,Z2754⟩,⟨Z3594,(R (R (R Z7510 u21 21) u82 82) u85 85),Z3594,Z3594⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4730,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R (R Z1971 u98 98) u110 110),(R Z6398 u82 82),(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨Z2999,(R (R Z7181 u74 74) u105 105),Z2999,Z2999⟩,⟨Z3830,(R Z7632 u83 83),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z218 u21 21),Z4118,Z7775,(R Z218 u21 21)⟩,⟨(R (R Z1359 u74 74) u82 82),Z5147,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R u48 Z2249 48),(R Z6761 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3222,(R Z7318 u82 82),Z3222,Z3222⟩⟩,⟨⟨Z522,(R Z4342 u42 42),Z522,Z522⟩,⟨(R u32 Z1535 32),Z5502,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2466 48),(R (R (R Z6947 u21 21) u82 82) u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3430,(R (R Z7416 u83 83) u105 105),Z3430,Z3430⟩⟩,⟨⟨Z694,Z4542,Z694,Z694⟩,⟨(R (R (R Z1736 u2 2) u42 42) u50 50),Z6026,(R (R (R Z1736 u2 2) u42 42) u50 50),(R (R (R Z1736 u2 2) u42 42) u50 50)⟩,⟨Z2796,(R (R Z7096 u83 83) u89 89),Z2796,Z2796⟩,⟨Z3641,(R (R Z7532 u82 82) u105 105),Z3641,Z3641⟩⟩,⟨⟨Z1095,Z4859,Z1095,Z1095⟩,⟨(R u103 Z2020 103),(R (R Z6460 u21 21) u85 85),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z3044,(R (R Z7206 u74 74) u82 82),Z3044,Z3044⟩,⟨Z3863,(R (R (R Z7650 u21 21) u85 85) u98 98),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z289,Z4166,Z289,Z289⟩,⟨(R (R Z1410 u83 83) u89 89),Z5213,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2301,(R (R Z6795 u82 82) u89 89),Z2301,Z2301⟩,⟨Z3262,(R (R (R Z7336 u21 21) u85 85) u105 105),Z3262,Z3262⟩⟩,⟨⟨(R Z563 u67 67),Z4398,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1576 32),(R Z5634 u42 42),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u113 Z2510 113),(R (R (R Z6975 u21 21) u85 85) u105 105),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3465,(R Z7439 u89 89),Z3465,Z3465⟩⟩,⟨⟨Z746,Z4615,Z746,Z746⟩,⟨(R Z1844 u52 52),Z6149,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2869,(R (R Z7117 u21 21) u85 85),Z2869,Z2869⟩,⟨Z3697,(R Z7561 u82 82),Z3697,Z3697⟩⟩,⟨⟨(R Z1172 u21 21),Z4956,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u48 Z2050 48),(R (R Z6492 u21 21) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3094,(R (R (R Z7230 u21 21) u74 74) u85 85),Z3094,Z3094⟩,⟨Z3882,(R (R (R Z7669 u21 21) u85 85) u105 105),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4024 u42 42),(R Z7697 u89 89),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u96 Z1232 96),Z5068,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R Z2188 u74 74) u98 98) u110 110),Z6620,(R (R (R Z2188 u74 74) u98 98) u110 110),(R (R (R Z2188 u74 74) u98 98) u110 110)⟩,⟨Z3141,(R Z7257 u74 74),Z3141,Z3141⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4232,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1456 96),Z5267,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2350 48),(R (R Z6828 u21 21) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3327,(R Z7361 u98 98),Z3327,Z3327⟩⟩,⟨⟨Z622,Z4452,Z622,Z622⟩,⟨(R u32 Z1629 32),Z5803,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u49 Z2686 49),Z7032,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3536,(R (R (R Z7494 u82 82) u83 83) u105 105),Z3536,Z3536⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4694,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1930,(R (R (R Z6353 u21 21) u82 82) u85 85),Z1930,Z1930⟩,⟨Z2984,(R Z7153 u105 105),Z2984,Z2984⟩,⟨Z3769,(R (R Z7598 u83 83) u105 105),Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z187,Z4074,(R Z7732 u89 89),Z187⟩,⟨Z1312,(R Z5120 u42 42),Z1312,Z1312⟩,⟨Z2225,(R Z6720 u89 89),Z2225,Z2225⟩,⟨Z3182,(R Z7296 u89 89),Z3182,Z3182⟩⟩,⟨⟨Z404,(R Z4288 u42 42),Z404,Z404⟩,⟨(R (R Z1517 u85 85) u89 89),Z5427,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2431 112),(R (R (R Z6905 u21 21) u74 74) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3393,(R (R Z7401 u82 82) u98 98),Z3393,Z3393⟩⟩,⟨⟨(R Z666 u69 69),Z4498,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1655 96),Z5943,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2776,Z7066,Z2776,Z2776⟩,⟨Z3614,(R (R Z7514 u82 82) u89 89),Z3614,Z3614⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4758,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u103 Z2004 103),(R (R (R Z6403 u21 21) u83 83) u85 85),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z3018,(R Z7186 u74 74),Z3018,Z3018⟩,⟨Z3847,(R (R (R (R Z7636 u21 21) u85 85) u89 89) u105 105),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z251,Z4126,Z7795,Z251⟩,⟨Z1371,Z5160,Z1371,Z1371⟩,⟨(R u112 Z2269 112),(R Z6768 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3235,(R (R Z7322 u83 83) u98 98),Z3235,Z3235⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4354,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1549 96),Z5557,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2474 112),(R Z6957 u82 82),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3436,(R (R (R Z7423 u21 21) u85 85) u89 89),Z3436,Z3436⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4566,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R (R (R Z1788 u3 3) u39 39) u51 51),(R Z6062 u98 98),(R (R (R Z1788 u3 3) u39 39) u51 51),(R (R (R Z1788 u3 3) u39 39) u51 51)⟩,⟨(R (R Z2813 u39 39) u51 51),(R Z7102 u83 83),(R (R Z2813 u39 39) u51 51),(R (R Z2813 u39 39) u51 51)⟩,⟨Z3651,(R Z7537 u82 82),Z3651,Z3651⟩⟩,⟨⟨(R Z1119 u21 21),Z4874,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u103 Z2024 103),(R (R Z6464 u21 21) u85 85),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z3050 u115 115),(R (R (R (R Z7215 u21 21) u74 74) u83 83) u85 85),(R Z3050 u115 115),(R Z3050 u115 115)⟩,⟨Z3869,(R (R Z7655 u21 21) u85 85),Z3869,Z3869⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4178,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u32 Z1418 32),(R Z5228 u42 42),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2308,(R Z6803 u82 82),Z2308,Z2308⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7341 u21 21) u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z568,Z4406,Z568,Z568⟩,⟨(R u32 Z1580 32),Z5658,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R (R (R u113 Z2521 113) u115 115) u117 117),(R (R Z6980 u21 21) u85 85),(R (R (R u113 Z2521 113) u115 115) u117 117),(R (R (R u113 Z2521 113) u115 115) u117 117)⟩,⟨Z3493,(R Z7445 u98 98),Z3493,Z3493⟩⟩,⟨⟨Z761,(R Z4654 u42 42),Z761,Z761⟩,⟨(R u116 Z1863 116),(R (R (R Z6186 u21 21) u74 74) u85 85),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2878 116),(R (R Z7121 u89 89) u105 105),(R u116 Z2878 116),(R u116 Z2878 116)⟩,⟨Z3704,(R (R (R (R Z7568 u21 21) u83 83) u85 85) u98 98),Z3704,Z3704⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z4985,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u112 (R u103 Z2065 103) 112),(R Z6516 u89 89),(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,⟨Z3107,(R (R (R Z7235 u21 21) u74 74) u85 85),Z3107,Z3107⟩,⟨Z3886,(R (R Z7678 u21 21) u85 85),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z4032,(R Z7703 u89 89),Z158⟩,⟨(R u96 Z1241 96),Z5072,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2197,(R Z6652 u105 105),Z2197,Z2197⟩,⟨(R Z3153 u117 117),(R (R Z7265 u74 74) u105 105),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z377,Z4238,Z377,Z377⟩,⟨Z1466,(R Z5293 u42 42),Z1466,Z1466⟩,⟨(R u48 Z2363 48),(R Z6836 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3337,Z7366,Z3337,Z3337⟩⟩,⟨⟨Z632,Z4464,Z632,Z632⟩,⟨(R u96 Z1643 96),Z5812,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u49 Z2698 49),(R Z7045 u74 74),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3555,(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),Z3555,Z3555⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4706,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1941,(R (R Z6362 u82 82) u98 98),Z1941,Z1941⟩,⟨Z2990,Z7163,Z2990,Z2990⟩,⟨Z3810,(R (R Z7605 u83 83) u105 105),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4083,(R (R Z7741 u98 98) u105 105),(R Z191 u67 67)⟩,⟨Z1316,Z5138,Z1316,Z1316⟩,⟨(R Z2236 u105 105),(R Z6741 u105 105),(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3193,(R (R Z7309 u82 82) u89 89),Z3193,Z3193⟩⟩,⟨⟨Z471,Z4306,Z471,Z471⟩,⟨(R u32 Z1521 32),Z5441,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 (R u103 Z2435 103) 112),(R Z6915 u74 74),(R u112 (R u103 Z2435 103) 112),(R u112 (R u103 Z2435 103) 112)⟩,⟨Z3399,(R Z7407 u82 82),Z3399,Z3399⟩⟩,⟨⟨Z671,Z4514,Z671,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5962 u74 74),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2780,(R (R Z7082 u82 82) u83 83),Z2780,Z2780⟩,⟨Z3618,(R (R Z7522 u82 82) u98 98),Z3618,Z3618⟩⟩,⟨⟨Z990,Z4773,Z990,Z990⟩,⟨(R u103 Z2010 103),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7192 u74 74) u98 98),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z3854,(R (R (R Z7641 u21 21) u85 85) u89 89),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z261,Z4138,(R Z7801 u105 105),Z261⟩,⟨Z1376,Z5183,Z1376,Z1376⟩,⟨(R u112 Z2279 112),Z6777,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3250,(R Z7328 u83 83),Z3250,Z3250⟩⟩,⟨⟨Z545,Z4370,Z545,Z545⟩,⟨(R u96 Z1559 96),Z5592,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2482 112),(R Z6963 u83 83),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3446,(R (R (R Z7427 u21 21) u85 85) u105 105),Z3446,Z3446⟩⟩,⟨⟨Z724,(R Z4594 u42 42),Z724,Z724⟩,⟨(R (R Z1815 u67 67) u115 115),Z6092,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u103 Z2833 103),(R (R (R Z7108 u21 21) u85 85) u98 98),(R u103 Z2833 103),(R u103 Z2833 103)⟩,⟨Z3661,(R Z7544 u82 82),Z3661,Z3661⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4912,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u103 Z2028 103),(R (R Z6474 u21 21) u85 85),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R Z3077 u52 52),(R (R Z7219 u74 74) u83 83),(R Z3077 u52 52),(R Z3077 u52 52)⟩,⟨Z3874,(R (R Z7659 u21 21) u85 85),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4194,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1425 32),Z5241,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2314,(R (R Z6808 u83 83) u98 98),Z2314,Z2314⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7345 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z599,Z4416,Z599,Z599⟩,⟨(R u96 Z1600 96),Z5723,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u116 Z2668 116),(R Z6989 u89 89),(R u116 Z2668 116),(R u116 Z2668 116)⟩,⟨Z3500,(R Z7450 u98 98),Z3500,Z3500⟩⟩,⟨⟨Z765,(R Z4662 u42 42),Z765,Z765⟩,⟨Z1879,(R Z6204 u74 74),Z1879,Z1879⟩,⟨Z2890,(R Z7129 u98 98),Z2890,Z2890⟩,⟨Z3724,(R (R (R Z7573 u21 21) u83 83) u85 85),Z3724,Z3724⟩⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z5025,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u112 Z2073 112),(R Z6538 u98 98),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3115,(R (R Z7239 u74 74) u89 89),Z3115,Z3115⟩,⟨Z3978,(R (R Z7682 u21 21) u85 85),Z3978,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4046,(R (R Z7713 u89 89) u105 105),(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1247 96),Z5083,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2204,Z6688,Z2204,Z2204⟩,⟨Z3158,(R (R Z7275 u74 74) u105 105),Z3158,Z3158⟩⟩,⟨⟨Z383,Z4254,Z383,Z383⟩,⟨Z1485,Z5305,Z1485,Z1485⟩,⟨(R u48 Z2404 48),Z6878,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3359,(R Z7379 u105 105),Z3359,Z3359⟩⟩,⟨⟨(R Z644 u9 9),Z4474,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1647 96),Z5816,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2744,(R Z7051 u74 74),Z2744,Z2744⟩,⟨Z3572,(R (R (R (R Z7505 u21 21) u82 82) u85 85) u105 105),Z3572,Z3572⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4714,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1953,(R Z6386 u82 82),Z1953,Z1953⟩,⟨Z2995,(R (R (R Z7176 u21 21) u74 74) u85 85),Z2995,Z2995⟩,⟨Z3825,(R (R Z7616 u83 83) u105 105),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4104,(R Z7768 u98 98),(R u1 Z201 1)⟩,⟨(R (R Z1355 u82 82) u89 89),Z5143,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R Z2241 u105 105),(R (R Z6751 u74 74) u83 83),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R Z3207 u110 110),(R (R Z7313 u82 82) u105 105),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u42 42),Z4322,(R (R (R Z484 u2 2) u9 9) u42 42),(R (R (R Z484 u2 2) u9 9) u42 42)⟩,⟨(R u32 Z1531 32),Z5479,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2457 48),(R Z6925 u105 105),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3420,(R (R (R Z7411 u21 21) u83 83) u85 85),Z3420,Z3420⟩⟩,⟨⟨Z679,Z4534,Z679,Z679⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5990 u98 98),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2785 u117 117),(R Z7087 u82 82),(R Z2785 u117 117),(R Z2785 u117 117)⟩,⟨Z3633,(R (R Z7527 u82 82) u98 98),Z3633,Z3633⟩⟩,⟨⟨(R Z1015 u52 52),Z4804,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u103 Z2016 103),(R (R (R Z6454 u21 21) u85 85) u98 98),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z3031,(R (R (R Z7202 u74 74) u82 82) u83 83),Z3031,Z3031⟩,⟨Z3859,(R (R (R (R Z7645 u21 21) u85 85) u98 98) u105 105),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4148,(R Z7827 u105 105),(R Z270 u2 2)⟩,⟨Z1405,Z5197,Z1405,Z1405⟩,⟨(R u112 Z2286 112),Z6791,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3256,(R (R (R Z7332 u21 21) u85 85) u89 89),Z3256,Z3256⟩⟩,⟨⟨Z557,Z4382,Z557,Z557⟩,⟨Z1572,(R Z5618 u42 42),Z1572,Z1572⟩,⟨(R u112 (R Z2487 u110 110) 112),(R (R (R Z6971 u21 21) u85 85) u89 89),(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3460,(R (R Z7432 u21 21) u85 85),Z3460,Z3460⟩⟩,⟨⟨Z738,Z4606,Z738,Z738⟩,⟨Z1822,(R (R Z6122 u21 21) u85 85),Z1822,Z1822⟩,⟨Z2864,(R (R Z7113 u21 21) u85 85),Z2864,Z2864⟩,⟨Z3670,(R (R Z7549 u82 82) u105 105),Z3670,Z3670⟩⟩,⟨⟨Z1148,Z4927,Z1148,Z1148⟩,⟨(R u48 Z2044 48),(R (R Z6484 u21 21) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u116 Z3086 116),(R (R Z7225 u74 74) u83 83),(R u116 Z3086 116),(R u116 Z3086 116)⟩,⟨Z3878,(R (R Z7664 u21 21) u85 85),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z308,Z4206,Z308,Z308⟩,⟨(R u32 Z1432 32),Z5258,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2336,(R (R (R Z6819 u21 21) u85 85) u98 98),Z2336,Z2336⟩,⟨Z3319,(R Z7351 u89 89),Z3319,Z3319⟩⟩,⟨⟨(R Z612 u74 74),Z4426,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1604 96),Z5744,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u116 Z2673 116),(R (R Z6994 u98 98) u105 105),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3506,(R Z7454 u105 105),Z3506,Z3506⟩⟩,⟨⟨Z772,(R Z4670 u42 42),Z772,Z772⟩,⟨(R Z1892 u39 39),(R Z6230 u74 74),(R Z1892 u39 39),(R Z1892 u39 39)⟩,⟨Z2946,(R Z7134 u98 98),Z2946,Z2946⟩,⟨Z3759,(R (R (R Z7577 u21 21) u83 83) u85 85),Z3759,Z3759⟩⟩,⟨⟨(R u32 Z1209 32),Z5059,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z2107 u9 9) u42 42) u57 57),(R Z6560 u98 98),(R (R (R Z2107 u9 9) u42 42) u57 57),(R (R (R Z2107 u9 9) u42 42) u57 57)⟩,⟨Z3125,(R (R Z7245 u74 74) u89 89),Z3125,Z3125⟩,⟨Z3994,(R (R Z7686 u21 21) u85 85),Z3994,Z3994⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37297 ok37297)
