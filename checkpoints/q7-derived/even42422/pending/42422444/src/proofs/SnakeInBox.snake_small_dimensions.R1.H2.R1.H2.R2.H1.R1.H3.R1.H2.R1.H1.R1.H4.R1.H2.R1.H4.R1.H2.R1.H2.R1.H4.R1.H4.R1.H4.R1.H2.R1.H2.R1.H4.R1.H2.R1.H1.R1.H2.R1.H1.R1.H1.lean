import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s41960 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3309863) (lf 7748380185467472363532) (lf 1138821)) (node (lf 10920724719606218129416) (lf 981879287706239020) (lf 8707773021182350671910) (lf 10920724719606218129416)) (node (lf 1468220762757857351) (lf 9371783744745506291740) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 778333) (lf 88520215658510) (lf 778333) (lf 778333))) (node (node (lf 6346382602072256233604) (lf 3359055) (lf 9076689875064563744782) (lf 6346382602072256233604)) (node (lf 3288703017) (lf 1135017068199903304) (lf 9002956971651933814852) (lf 3288703017)) (node (lf 936861435992506508) (lf 9298086841542593069086) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17047339182) (lf 747687708901818404) (lf 17047339182) (lf 17047339182))) (node (node (lf 3557007381) (lf 3408255) (lf 1107996566926999572) (lf 3557007381)) (node (lf 12416639157) (lf 7526974222785304559632) (lf 12416639157) (lf 12416639157)) (node (lf 1744981) (lf 9298276000423524368428) (lf 1744981) (lf 1744981)) (node (lf 1117028513516011702) (lf 141303082745906) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 103914386186381) (lf 837759151358033948) (lf 9224434971037418749978) (lf 103914386186381)) (node (lf 12819325111) (lf 6420178589958019465240) (lf 12819325111) (lf 12819325111)) (node (lf 14564270233) (lf 9372081009808703979598) (lf 14564270233) (lf 14564270233)) (node (lf 17114783935) (lf 1107960283042840584) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 40134926016521) (lf 3359023) (lf 1125976880844259340) (lf 40134926016521)) (node (lf 32438747504683) (lf 1116988376039227438) (lf 1062957271447273514) (lf 32438747504683)) (node (lf 13490512069) (lf 9372080982320913285148) (lf 13490512069) (lf 13490512069)) (node (lf 1777873) (lf 90162369667092) (lf 1777873) (lf 1777873))) (node (node (lf 113809185431691) (lf 3490139) (lf 90163309215764) (lf 113809185431691)) (node (lf 32439284441139) (lf 981897979403911246) (lf 9224480033421971603530) (lf 32439284441139)) (node (lf 14027448519) (lf 9371765736944066543656) (lf 14027448519) (lf 14027448519)) (node (lf 16443662547) (lf 1062939679260966945) (lf 16443662547) (lf 16443662547))) (node (node (lf 1253401) (lf 837759150552727568) (lf 7748371185964799000602) (lf 1253401)) (node (lf 67624193450011) (lf 9150296708473952649232) (lf 67624193450011) (lf 67624193450011)) (node (lf 1098997070630109380) (lf 9371864822732938641460) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2056315) (lf 909835987185123398) (lf 2056315) (lf 2056315))) (node (node (lf 105014032031887) (lf 783715955963707422) (lf 1098968476816850980) (lf 105014032031887)) (node (lf 499761) (lf 7600833261072361553944) (lf 499761) (lf 499761)) (node (lf 104575551798932480008470554) (lf 141303082745889) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3482023) (lf 945830694041829384) (lf 3482023) (lf 3482023)))) (node (node (node (lf 900812294652502148) (lf 3375425) (lf 1098956382188765198) (lf 900812294652502148)) (node (lf 97318390243469) (lf 1144013272338382900) (lf 891820483057057842) (lf 97318390243469)) (node (lf 181425459003467) (lf 8855211861385427648542) (lf 181425459003467) (lf 181425459003467)) (node (lf 16711753897) (lf 115459526115348) (lf 16711753897) (lf 16711753897))) (node (node (lf 44531361898509) (lf 3408241) (lf 3355787284) (lf 44531361898509)) (node (lf 103366442524836) (lf 1080981569252753494) (lf 103366442524836) (lf 103366442524836)) (node (lf 5436465225) (lf 9150395803058917769260) (lf 5436465225) (lf 5436465225)) (node (lf 139104933028053) (lf 891803994342080550) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3959660571) (lf 878288798956634136) (lf 891797393312661530) (lf 3959660571)) (node (lf 4094124085) (lf 7600842263873569800208) (lf 4094124085) (lf 4094124085)) (node (lf 14564384967) (lf 9372062982216054931510) (lf 14564384967) (lf 14564384967)) (node (lf 9372081034555501002938) (lf 1098993765584617505) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1351843) (lf 1080971123556745246) (lf 9002902910864219226148) (lf 1351843)) (node (lf 2105533) (lf 6198817663272125448220) (lf 2105533) (lf 2105533)) (node (lf 1126020317460381850) (lf 1157554855733985288) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3375377) (lf 738667307118788620) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1207006484530167821) (lf 3342663) (lf 78068681359374) (lf 1207006484530167821)) (node (lf 25841409253391) (lf 954865386523361338) (lf 1107996566926999602) (lf 25841409253391)) (node (lf 59928551661581) (lf 9297978755151535980574) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091565) (lf 882790198017556506) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 114910844559501) (lf 3473785) (lf 137447141163028) (lf 114910844559501)) (node (lf 12819292327) (lf 1144052856904466556) (lf 12819292327) (lf 12819292327)) (node (lf 16174948553) (lf 9150485875051465343020) (lf 16174948553) (lf 16174948553)) (node (lf 8523800631) (lf 141300532297770) (lf 8523800631) (lf 8523800631))) (node (node (lf 120409073868939) (lf 954870333587488792) (lf 9076680874462378754074) (lf 120409073868939)) (node (lf 16980091061) (lf 8043699229632225706000) (lf 16980091061) (lf 16980091061)) (node (lf 8120901719) (lf 9371900862525073948744) (lf 8120901719) (lf 8120901719)) (node (lf 139104664527037) (lf 630578717978099720) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 810742502000967812) (lf 981891932425502760) (lf 909818389160411174) (lf 810742502000967812)) (node (lf 178126521434181) (lf 7527046286976412385308) (lf 178126521434181) (lf 178126521434181)) (node (lf 6376054863) (lf 141296639754252) (lf 6376054863) (lf 6376054863)) (node (lf 3490077) (lf 7748326142271943819276) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597579) (lf 3506473) (lf 891789696731267084) (lf 1597579)) (node (lf 11342766245) (lf 1135001675037114412) (lf 9224317884044176670758) (lf 11342766245)) (node (lf 117661167575234) (lf 9298077833243826683932) (lf 117661167575234) (lf 117661167575234)) (node (lf 778273) (lf 1157509776159227918) (lf 778273) (lf 778273))) (node (node (lf 7527046286980775231620) (lf 3391829) (lf 9224317870850037137422) (lf 7527046286980775231620)) (node (lf 7583703081) (lf 954875284275494988) (lf 9224471022924181962820) (lf 7583703081)) (node (lf 1062963875027648652) (lf 9150566932148176764958) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 13577380161132188794928) (lf 90163309215777) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 46731190542357) (lf 3539327) (lf 1126015363751493652) (lf 46731190542357)) (node (lf 12416622761) (lf 9371648630159615164432) (lf 12416622761) (lf 12416622761)) (node (lf 46734814781461) (lf 8043618181331607306286) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710259515480) (lf 137449758998578) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 103364831715468) (lf 954852741669879836) (lf 747687700915863588) (lf 103364831715468)) (node (lf 12819292335) (lf 7526983234382605828120) (lf 12819292335) (lf 12819292335)) (node (lf 51133398278219) (lf 9372026971011221946454) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056893) (lf 9224065665972369047560) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1188989886728962057) (lf 3227955) (lf 8707773006888699510796) (lf 1188989886728962057)) (node (lf 163831125229611) (lf 837768497676632116) (lf 1062958370958917674) (lf 163831125229611)) (node (lf 119310502125705) (lf 7600815249972386922526) (lf 119310502125705) (lf 119310502125705)) (node (lf 1712289) (lf 141298384551956) (lf 1712289) (lf 1712289))) (node (node (lf 96217938911371) (lf 3408225) (lf 1062939679260966932) (lf 96217938911371)) (node (lf 33538661834789) (lf 1135020366734786638) (lf 9076897078030818508882) (lf 33538661834789)) (node (lf 13893198023) (lf 9372080988917983051816) (lf 13893198023) (lf 13893198023)) (node (lf 1126035163149394130) (lf 1157560355171254308) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 10330573028833030774804) (lf 954852740864573456) (lf 747682203357724698) (lf 10330573028833030774804)) (node (lf 67623924883483) (lf 6862963493724590800912) (lf 67623924883483) (lf 67623924883483)) (node (lf 134154714497220) (lf 9372026952319524274228) (lf 134154714497220) (lf 134154714497220)) (node (lf 69827243499579) (lf 945864782056669254) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 14966579343) (lf 837759151492251678) (lf 909817289648783396) (lf 14966579343)) (node (lf 1056825) (lf 9150359763266782461976) (lf 1056825) (lf 1056825)) (node (lf 138003676356819) (lf 1157502079175065608) (lf 138003676356819) (lf 138003676356819)) (node (lf 3178761) (lf 7748515291257270468616) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13624254603) (lf 3506497) (lf 693632411296284686) (lf 13624254603)) (node (lf 130304812884133) (lf 927841589735833654) (lf 1098986069003108402) (lf 130304812884133)) (node (lf 120410282221707) (lf 7379481342685233922078) (lf 120410282221707) (lf 120410282221707)) (node (lf 16644636840) (lf 134151224066068) (lf 16644636840) (lf 16644636840))) (node (node (lf 44531361882121) (lf 3506545) (lf 115454224187412) (lf 44531361882121)) (node (lf 134153036538020) (lf 1080983768276009050) (lf 134153036538020) (lf 134153036538020)) (node (lf 7583965261) (lf 9150404810258172526636) (lf 7583965261) (lf 7583965261)) (node (lf 1135043461982863572) (lf 945847186716147745) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 6107160603) (lf 783715955561054232) (lf 1107970178647670810) (lf 6107160603)) (node (lf 4094074925) (lf 7527109330774125920272) (lf 4094074925) (lf 4094074925)) (node (lf 14967038163) (lf 8855355991966666555450) (lf 14967038163) (lf 14967038163)) (node (lf 2072701) (lf 1108000965712068690) (lf 2072701) (lf 2072701))) (node (node (lf 1315079681447624741) (lf 1144003926154002462) (lf 8707809048879858073636) (lf 1315079681447624741)) (node (lf 1450145) (lf 6862900449926877265948) (lf 1450145) (lf 1450145)) (node (lf 6241869853) (lf 725157614727577612) (lf 6241869853) (lf 6241869853)) (node (lf 3490065) (lf 882782497342128140) (lf 3490065) (lf 3490065)))) (node (node (node (lf 95118293049483) (lf 3539273) (lf 1062927584633110542) (lf 95118293049483)) (node (lf 11879702695) (lf 1080966176089964602) (lf 1108000964973576242) (lf 11879702695)) (node (lf 100344827939109294114897932) (lf 9150422816960100646942) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 138554573168812) (lf 1157533966220705818) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 7674638256168252850316) (lf 3219847) (lf 1062957271447273492) (lf 7674638256168252850316)) (node (lf 1515577) (lf 6346364587667236257808) (lf 1515577) (lf 1515577)) (node (lf 1728595) (lf 9150503889449974857772) (lf 1728595) (lf 1728595)) (node (lf 140204444672243) (lf 141303082745898) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 981886983818403978) (lf 1080953530968047640) (lf 8707755000186771390490) (lf 981886983818403978)) (node (lf 9298010295745849426076) (lf 9372080975723843518480) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 5973385241) (lf 8855392030659290234956) (lf 5973385241) (lf 5973385241)) (node (lf 1153060609606910140) (lf 9076428662987640897544) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 3691323431) (lf 1144006675268616232) (lf 1107976775717503014) (lf 3691323431)) (node (lf 117111478853765) (lf 7600842270470639566876) (lf 117111478853765) (lf 117111478853765)) (node (lf 6375989279) (lf 882782501436162060) (lf 6375989279) (lf 6375989279)) (node (lf 3440927) (lf 6125057699778824273932) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 13221568645) (lf 3244331) (lf 1125976880844193804) (lf 13221568645)) (node (lf 12416524455) (lf 900815593925050414) (lf 111055640870954) (lf 12416524455)) (node (lf 48933166964805) (lf 9298113862040845713436) (lf 48933166964805) (lf 48933166964805)) (node (lf 729169) (lf 88520215904270) (lf 729169) (lf 729169))) (node (node (lf 43432789811215) (lf 3539285) (lf 84665214124052) (lf 43432789811215)) (node (lf 11879702673) (lf 1080976071694614604) (lf 9076707920249398837318) (lf 11879702673)) (node (lf 43435743043599) (lf 9298239963929923944478) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175177937) (lf 891802890870751265) (lf 16175177937) (lf 16175177937))) (node (node (lf 14429708441) (lf 734173610343907344) (lf 1108019656671526932) (lf 14429708441)) (node (lf 16711622825) (lf 6641539514444890226704) (lf 16711622825) (lf 16711622825)) (node (lf 64327135043605) (lf 9372026949020989390894) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130805) (lf 945863679390810145) (lf 16712130805) (lf 16712130805))) (node (node (lf 52231030431771) (lf 1080953531236483100) (lf 7453232293481722200100) (lf 52231030431771)) (node (lf 17114325167) (lf 8043492068447412797464) (lf 17114325167) (lf 17114325167)) (node (lf 52232909905995) (lf 9372081016405773746266) (lf 52232909905995) (lf 52232909905995)) (node (lf 2105597) (lf 9076536749378697986056) (lf 2105597) (lf 2105597)))) (node (node (node (lf 92919001325701) (lf 3424565) (lf 9224317869750525509644) (lf 92919001325701)) (node (lf 24741897609229) (lf 954862087988478004) (lf 1062960569982205994) (lf 24741897609229)) (node (lf 14564270277) (lf 6420241643651337650206) (lf 14564270277) (lf 14564270277)) (node (lf 1597603) (lf 10804936724) (lf 1597603) (lf 1597603))) (node (node (lf 783713206245908618) (lf 3514795) (lf 91262820859924) (lf 783713206245908618)) (node (lf 64324987412501) (lf 1080980469741125716) (lf 9224480056511715786868) (lf 64324987412501)) (node (lf 13893197967) (lf 6862999537914772619308) (lf 13893197967) (lf 13893197967)) (node (lf 66528305913909) (lf 91270269976614) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14563877001) (lf 981891930814890000) (lf 7453232287984164061210) (lf 14563877001)) (node (lf 138001394393243) (lf 7822194185559232315408) (lf 138001394393243) (lf 138001394393243)) (node (lf 103367511432038939215151174) (lf 9371783759039157452854) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204713140443) (lf 1157559257941311558) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 270367) (lf 927831144039825438) (lf 1107975676205875236) (lf 270367)) (node (lf 1564861) (lf 8043618169236979400728) (lf 1564861) (lf 1564861)) (node (lf 138003407855819) (lf 725164211529007112) (lf 138003407855819) (lf 138003407855819)) (node (lf 3178765) (lf 9224317867551502254088) (lf 3178765) (lf 3178765)))) (node (node (node (lf 909811796654784651) (lf 3195205) (lf 9076491716680959082510) (lf 909811796654784651)) (node (lf 1062952877965025444) (lf 981884785264377910) (lf 945864778902454322) (lf 1062952877965025444)) (node (lf 981896882577490058) (lf 6862999530218191224862) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 68727060930605) (lf 738675003700289562) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 82209907429036952849055752) (lf 3211639) (lf 137447141097492) (lf 82209907429036952849055752)) (node (lf 34638307680295) (lf 1144034163059310682) (lf 34638307680295) (lf 34638307680295)) (node (lf 7583965201) (lf 7527109346167288709164) (lf 7583965201) (lf 7583965201)) (node (lf 1135043461982617780) (lf 1157559255793827878) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 102815008792731) (lf 837759151089598488) (lf 909811792090644506) (lf 102815008792731)) (node (lf 8389107757) (lf 9371783738148436525072) (lf 8389107757) (lf 8389107757)) (node (lf 135804653068487) (lf 8043735281518988918842) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727329366077) (lf 1157560360003092588) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 99517413531813) (lf 819747502097350696) (lf 9003074047650059616292) (lf 99517413531813)) (node (lf 1614019) (lf 7895918118056491204636) (lf 1614019) (lf 1614019)) (node (lf 8389369933) (lf 725164211797442572) (lf 8389369933) (lf 8389369933)) (node (lf 3424537) (lf 1062926485121302540) (lf 3424537) (lf 3424537)))) (node (node (node (lf 112709673787525) (lf 3260747) (lf 891790796242960398) (lf 112709673787525)) (node (lf 11745419407) (lf 918844286085726280) (lf 1126029657402867762) (lf 11745419407)) (node (lf 130305886871749) (lf 8043681222930297585694) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114734799) (lf 945844442769276954) (lf 17114734799) (lf 17114734799))) (node (node (lf 417813) (lf 3391869) (lf 909835981346619412) (lf 417813)) (node (lf 8120639543) (lf 7379382255796850196496) (lf 8120639543) (lf 8120639543)) (node (lf 120410953392339) (lf 9150539918246993887276) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204444672183) (lf 141304022384682) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 33537051025429) (lf 1144003925751349272) (lf 7748542322750639390746) (lf 33537051025429)) (node (lf 4228341791) (lf 6862891440528599253016) (lf 4228341791) (lf 4228341791)) (node (lf 14564384981) (lf 9298140910026889052236) (lf 14564384981) (lf 14564384981)) (node (lf 115457138711704186634616894) (lf 738665108095533064) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 100066833784994) (lf 819749701120606252) (lf 7748515307749944885286) (lf 100066833784994)) (node (lf 918844288368394372) (lf 8043591149838238384156) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 17114587355) (lf 945844441829752844) (lf 17114587355) (lf 17114587355)) (node (lf 3178789) (lf 7453223273088327909388) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 882795696314450053) (lf 3375405) (lf 945832893065084940) (lf 882795696314450053)) (node (lf 11342749833) (lf 963865988708352046) (lf 135247849472042) (lf 11342749833)) (node (lf 99135164195684672269221896) (lf 9150566931048665137180) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1827033) (lf 1157554856136638478) (lf 1827033) (lf 1827033))) (node (node (lf 1216014783430656015) (lf 3539287) (lf 1107970178647539732) (lf 1216014783430656015)) (node (lf 16174686381) (lf 1144026468625399884) (lf 9224317901636362715206) (lf 16174686381)) (node (lf 12322848423588720590862) (lf 6641602578033813061672) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16175177937) (lf 1157536165915082788) (lf 16175177937) (lf 16175177937))) (node (node (lf 14362591384) (lf 783715955024183312) (lf 738675004102967322) (lf 14362591384)) (node (lf 67624059232283) (lf 7600770206279531741200) (lf 67624059232283) (lf 67624059232283)) (node (lf 119311307530437) (lf 8043618184630142189620) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712114393) (lf 1157559257807093828) (lf 16712114393) (lf 16712114393))) (node (node (lf 10551960982613844549646) (lf 756694358199435294) (lf 90163309264932) (lf 10551960982613844549646)) (node (lf 516145) (lf 6641602569237720039448) (lf 516145) (lf 516145)) (node (lf 67626072694859) (lf 88520082333708) (lf 67626072694859) (lf 67626072694859)) (node (lf 3252619) (lf 1125974681820938248) (lf 3252619) (lf 3252619)))) (node (node (node (lf 110512261243017) (lf 3359035) (lf 78068681179150) (lf 110512261243017)) (node (lf 59926403915789) (lf 981891933230809140) (lf 1108000964973576234) (lf 59926403915789)) (node (lf 7969930299079227113608) (lf 7527046288075924013086) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 581671) (lf 108856349040660) (lf 581671) (lf 581671))) (node (node (lf 927837191354310794) (lf 3309933) (lf 945847186716147732) (lf 927837191354310794)) (node (lf 93091568025198314593337380) (lf 1135023665269669972) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14966972559) (lf 7822230229749414133804) (lf 14966972559) (lf 14966972559)) (node (lf 1675407238955171892) (lf 882796797234806822) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1269787) (lf 1144003925214478352) (lf 9076545766473557393434) (lf 1269787)) (node (lf 1126004373065261210) (lf 9150359758868735950864) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 119311441748167) (lf 9371864823832450269238) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204578660539) (lf 1157554860163170378) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1319071) (lf 963859941058854942) (lf 9002893903664964468772) (lf 1319071)) (node (lf 2105535) (lf 9298059816646293913624) (lf 2105535) (lf 2105535)) (node (lf 1126021967331868874) (lf 88519813251080) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3293453) (lf 639588115719241740) (lf 3293453) (lf 3293453)))) (node (node (node (lf 42334217707533) (lf 3342661) (lf 8707601871202370748430) (lf 42334217707533)) (node (lf 8707709976289488437388) (lf 1144021519950659638) (lf 1126008766681628722) (lf 8707709976289488437388)) (node (lf 51132458688581) (lf 8043591150937750011934) (lf 51132458688581) (lf 51132458688581)) (node (lf 1639378441600868396) (lf 141297579278362) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 114908697059465) (lf 3375481) (lf 115454224252948) (lf 114908697059465)) (node (lf 11437512784544503578662) (lf 1144046259834699888) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14027448465) (lf 9371783753541599313964) (lf 14027448465) (lf 14027448465)) (node (lf 69827109511223) (lf 10804936746) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 120409073885339) (lf 918841536568459288) (lf 1107970178647736346) (lf 120409073885339)) (node (lf 12685107357) (lf 9298059812248247402512) (lf 12685107357) (lf 12685107357)) (node (lf 9076798002144061571270) (lf 9298140900131284402234) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792886373586534460) (lf 630578715964833800) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6641602578041397330052) (lf 927833893154439208) (lf 1062940778772643878) (lf 6641602578041397330052)) (node (lf 1613893) (lf 9297870667660967264284) (lf 1613893) (lf 1613893)) (node (lf 6376087639) (lf 1157515273583230988) (lf 6376087639) (lf 6376087639)) (node (lf 3375389) (lf 6051225687487578062860) (lf 3375389) (lf 3375389)))) (node (node (node (lf 95118293049477) (lf 3440973) (lf 1107963581577969678) (lf 95118293049477)) (node (lf 3288719405) (lf 963880282359513160) (lf 9002902928456405270596) (lf 3288719405)) (node (lf 114912724033677) (lf 8043699237328807100446) (lf 114912724033677) (lf 114912724033677)) (node (lf 17047617742) (lf 1098966830100152346) (lf 17047617742) (lf 17047617742))) (node (node (lf 679987) (lf 3506557) (lf 1107994367903711252) (lf 679987)) (node (lf 3825541145) (lf 6346382602065745772560) (lf 3825541145) (lf 3825541145)) (node (lf 981902380739748034) (lf 9298140892434703007788) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 135805995245751) (lf 111055640870945) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 85837127537679366701088780) (lf 774708756574732316) (lf 9002956948562189631514) (lf 85837127537679366701088780)) (node (lf 8523341879) (lf 7895909108658213191704) (lf 8523341879) (lf 8523341879)) (node (lf 14564368585) (lf 9298276018015710412876) (lf 14564368585) (lf 14564368585)) (node (lf 17114816735) (lf 891787497707831304) (lf 17114816735) (lf 17114816735))) (node (node (lf 89462576903014139050622984) (lf 927836092177694764) (lf 8707755006783841157158) (lf 89462576903014139050622984)) (node (lf 47834058006599) (lf 8043618171436002656284) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967038111) (lf 1157559254048997388) (lf 14967038111) (lf 14967038111)) (node (lf 3309861) (lf 747674506776330252) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 1335429) (lf 3408169) (lf 8707610877302113878028) (lf 1335429)) (node (lf 97318121824421) (lf 981891932693938220) (lf 9002920926362240368678) (lf 97318121824421)) (node (lf 118211393167559) (lf 8043681221830785957916) (lf 118211393167559) (lf 118211393167559)) (node (lf 778329) (lf 141296773791758) (lf 778329) (lf 778329))) (node (node (lf 7526974222789667537028) (lf 3408207) (lf 7748542316153569624078) (lf 7526974222789667537028)) (node (lf 3288702993) (lf 1144024267454660680) (lf 9076743947946906239044) (lf 3288702993)) (node (lf 8707800064226900869260) (lf 8043735266125826129950) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1974385) (lf 1157516374705487908) (lf 1974385) (lf 1974385))) (node (node (lf 5704491029) (lf 3441023) (lf 1062964968028782612) (lf 5704491029)) (node (lf 12416639145) (lf 7600761199080276983824) (lf 12416639145) (lf 12416639145)) (node (lf 48933972369477) (lf 9372062976718496792620) (lf 48933972369477) (lf 48933972369477)) (node (lf 1144050661371592886) (lf 141303619682354) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 87971467575436) (lf 900809546141335580) (lf 9076897047244492931098) (lf 87971467575436)) (node (lf 12819325103) (lf 6641539518842936737816) (lf 12819325103) (lf 12819325103)) (node (lf 16711884953) (lf 9298140914424935563348) (lf 16711884953) (lf 16711884953)) (node (lf 9445881521099733975230) (lf 693629112224530440) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 40134926082057) (lf 3457327) (lf 7748515293456293724172) (lf 40134926082057)) (node (lf 1342104577880981547) (lf 1135002774548742190) (lf 1098986069003108394) (lf 1342104577880981547)) (node (lf 110514274869385) (lf 6420223629252828135454) (lf 110514274869385) (lf 110514274869385)) (node (lf 2105561) (lf 90170758299668) (lf 2105561) (lf 2105561))) (node (node (lf 96217938927759) (lf 3539291) (lf 882795691481792532) (lf 96217938927759)) (node (lf 3959857203) (lf 981897981551394894) (lf 9003074072938827055186) (lf 3959857203)) (node (lf 114912858267791) (lf 8043618178033072422952) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846348531) (lf 1157554857613033508) (lf 16846348531) (lf 16846348531))) (node (node (lf 48932092846101) (lf 900809545336029200) (lf 8707601877799440515098) (lf 48932092846101)) (node (lf 32439015923739) (lf 9297870661063897497616) (lf 32439015923739) (lf 32439015923739)) (node (lf 118761551708356) (lf 8855392017465150701620) (lf 118761551708356) (lf 118761551708356)) (node (lf 69827377979483) (lf 1157536168196784198) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 122606218076303) (lf 878297595452440606) (lf 1125990074983727140) (lf 122606218076303)) (node (lf 499745) (lf 7822194189957278826520) (lf 499745) (lf 499745)) (node (lf 104576584825608357357961242) (lf 137449759055994) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3514795) (lf 1062924286098292744) (lf 3514795) (lf 3514795)))) (node (node (node (lf 900812294652559497) (lf 3408193) (lf 1107963581577723918) (lf 900812294652559497)) (node (lf 130304007577765) (lf 837769597188259894) (lf 909834881834975282) (lf 130304007577765)) (node (lf 181425459019851) (lf 9297933719155262193694) (lf 181425459019851) (lf 181425459019851)) (node (lf 16644964552) (lf 141301337702420) (lf 16644964552) (lf 16644964552))) (node (node (lf 26939175854089) (lf 3441009) (lf 107756703268884) (lf 26939175854089)) (node (lf 1098981675520925860) (lf 1117010366271782998) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 7583965263) (lf 9297969755648862617644) (lf 7583965263) (lf 7583965263)) (node (lf 139104933028021) (lf 1157533967026012198) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 6107144219) (lf 756694357796782104) (lf 909811792090578970) (lf 6107144219)) (node (lf 4094124077) (lf 7379508356586416799760) (lf 4094124077) (lf 4094124077)) (node (lf 16577667287) (lf 9372080996614564446262) (lf 16577667287) (lf 16577667287)) (node (lf 1144052860663316666) (lf 1098993768604794962) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1368227) (lf 1116982328389730334) (lf 7748542328248197529636) (lf 1368227)) (node (lf 1515697) (lf 6346391615862070296604) (lf 1515697) (lf 1515697)) (node (lf 6241869909) (lf 1157559253780561928) (lf 6241869909) (lf 6241869909)) (node (lf 3408145) (lf 747674506507747340) (lf 3408145) (lf 3408145)))) (node (node (node (lf 86321394720907) (lf 3424585) (lf 891790796242894862) (lf 86321394720907)) (node (lf 34637770743823) (lf 963872585778118714) (lf 1126010965704917042) (lf 34637770743823)) (node (lf 100344827939109294114947140) (lf 7600896314765679738910) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057627309) (lf 891797393312587802) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 114910844559497) (lf 3506553) (lf 891820483057057812) (lf 114910844559497)) (node (lf 16577454263) (lf 5756068777307456864272) (lf 16577454263) (lf 16577454263)) (node (lf 14027399313) (lf 7822338316140471222316) (lf 14027399313) (lf 14027399313)) (node (lf 69826975031351) (lf 141300800765994) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 837756402579759242) (lf 963859940656201752) (lf 9224254827052323602458) (lf 837756402579759242)) (node (lf 12684992669) (lf 9371864802941729341456) (lf 12684992669) (lf 12684992669)) (node (lf 5973401625) (lf 9372026963314640552008) (lf 5973401625) (lf 5973401625)) (node (lf 1153060609606975724) (lf 7453115184498247565320) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1368103) (lf 1080956280485314600) (lf 945847186716246054) (lf 1368103)) (node (lf 178126521466949) (lf 9371720694350722990108) (lf 178126521466949) (lf 178126521466949)) (node (lf 8523604055) (lf 88520081686540) (lf 8523604055) (lf 8523604055)) (node (lf 3522845) (lf 8707556834106585333772) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 106663500660868) (lf 3522857) (lf 909804095509184524) (lf 106663500660868)) (node (lf 97318121824393) (lf 1144008874291871788) (lf 9076861025044543668262) (lf 97318121824393)) (node (lf 117661570228418) (lf 9371864809538799108124) (lf 117661570228418) (lf 117661570228418)) (node (lf 761945) (lf 738678859104550926) (lf 761945) (lf 761945))) (node (node (lf 7527046286980976582788) (lf 3424597) (lf 9076861011850404134926) (lf 7527046286980976582788)) (node (lf 7583703057) (lf 963882481382768716) (lf 9224480030123436720196) (lf 7583703057)) (node (lf 1695823) (lf 9298140884738121613342) (lf 1695823) (lf 1695823)) (node (lf 1657395039200477232) (lf 141298250432548) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 46732801155093) (lf 734170311808974864) (lf 1099008059235991572) (lf 46732801155093)) (node (lf 12416622745) (lf 6198817656675055681552) (lf 12416622745) (lf 12416622745)) (node (lf 64327135158293) (lf 9371783754641110941742) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955258445950812216) (lf 141304022384690) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1302559) (lf 954870333855924252) (lf 747687701452734500) (lf 1302559)) (node (lf 12819292319) (lf 7600770210677578252312) (lf 12819292319) (lf 12819292319)) (node (lf 67626206978123) (lf 9298239996915272777818) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056889) (lf 6125057697579801018376) (lf 1056889) (lf 1056889)))) (node (node (node (lf 84122371432581) (lf 3277107) (lf 8707809035685718540300) (lf 84122371432581)) (node (lf 1417261) (lf 900818892459933748) (lf 1098987168514752554) (lf 1417261)) (node (lf 13490512009) (lf 7895963155152276619294) (lf 13490512009) (lf 13490512009)) (node (lf 1153043564894748832) (lf 2818842644) (lf 1153043564894748832) (lf 1153043564894748832))) (node (node (lf 113810124955787) (lf 3440993) (lf 1098968476816801812) (lf 113810124955787)) (node (lf 33538661834773) (lf 1144027565989544014) (lf 9224471030620763357266) (lf 33538661834773)) (node (lf 113813078204559) (lf 6641611587432091074604) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007157) (lf 1125990074983677985) (lf 2007157) (lf 2007157))) (node (node (lf 10330573028833030774792) (lf 954870333050617872) (lf 747682203894595610) (lf 10330573028833030774792)) (node (lf 94905178124558541550665770) (lf 7379472327789397770256) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 134154915848388) (lf 9372080995515052818484) (lf 134154915848388) (lf 134154915848388)) (node (lf 1702428837122097210) (lf 1157540566243360838) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 14966841503) (lf 878304192522305566) (lf 945846087204618276) (lf 14966841503)) (node (lf 401441) (lf 7379508360984463310872) (lf 401441) (lf 401441)) (node (lf 122610245066907) (lf 88519813005320) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211529) (lf 7748542312855034740744) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10403045515) (lf 3522881) (lf 7305604285601620901902) (lf 10403045515)) (node (lf 130303739076749) (lf 927848737836482614) (lf 1107993268392067122) (lf 130303739076749)) (node (lf 981897982156300482) (lf 8043564129339985739806) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 136355549610152) (lf 141303619682324) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 82209907356971112272592904) (lf 3539313) (lf 129749620178964) (lf 82209907356971112272592904)) (node (lf 1098981675520925860) (lf 1080983770423492698) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5436448785) (lf 9297978762848117375020) (lf 5436448785) (lf 5436448785)) (node (lf 1135043461982863540) (lf 945847192018108454) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 50031738740763) (lf 878297595049787416) (lf 1125984577425588250) (lf 50031738740763)) (node (lf 4094074909) (lf 7822257235954015617040) (lf 4094074909) (lf 4094074909)) (node (lf 135804116164807) (lf 9298077849736501100602) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727732084845) (lf 1157560358258262098) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 160531650773029) (lf 774711505823563816) (lf 9002956954059747770404) (lf 160531650773029)) (node (lf 2105521) (lf 7379409283991684235292) (lf 2105521) (lf 2105521)) (node (lf 6241820749) (lf 88520081440780) (lf 6241820749) (lf 6241820749)) (node (lf 3522833) (lf 891789696731086860) (lf 3522833) (lf 3522833)))) (node (node (node (lf 112710479093899) (lf 3162443) (lf 1107963581577904142) (lf 112710479093899)) (node (lf 11879702671) (lf 1116994973108994106) (lf 1126015363751493682) (lf 11879702671)) (node (lf 114912724082885) (lf 9297996769550045495326) (lf 114912724082885) (lf 114912724082885)) (node (lf 131957301805228) (lf 909811792090505242) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 7674638256168252850312) (lf 3277179) (lf 1098986069003108372) (lf 7674638256168252850312)) (node (lf 3825655861) (lf 6420151563962208682000) (lf 3825655861) (lf 3825655861)) (node (lf 50033618231379) (lf 9298077842039919706156) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775538391) (lf 141303619682346) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 981886983952621706) (lf 1116982327987077144) (lf 9002902905366661087258) (lf 981886983952621706)) (node (lf 1564735) (lf 5829873772398985314328) (lf 1564735) (lf 1564735)) (node (lf 8120901705) (lf 9150539935839179931724) (lf 8120901705) (lf 8120901705)) (node (lf 1153060609204256956) (lf 6124958618387998687240) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1324087980348211239) (lf 783720904101576748) (lf 1125991174495420454) (lf 1324087980348211239)) (node (lf 117111747289221) (lf 9371729701549977747484) (lf 117111747289221) (lf 117111747289221)) (node (lf 8523603999) (lf 1157532865769537548) (lf 8523603999) (lf 8523603999)) (node (lf 3473695) (lf 738667308058443788) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 11074117765) (lf 3260715) (lf 882782497342373900) (lf 11074117765)) (node (lf 11342766217) (lf 918829992434565166) (lf 115454224252970) (lf 11342766217)) (node (lf 40136939708425) (lf 9371900838335818137628) (lf 40136939708425) (lf 40136939708425)) (node (lf 729121) (lf 78073983025166) (lf 729121) (lf 729121))) (node (node (lf 43433863553039) (lf 3359063) (lf 84665750994964) (lf 43433863553039)) (node (lf 16174686383) (lf 1117004868713644108) (lf 9224281872839343685702) (lf 16174686383)) (node (lf 52232104534031) (lf 9372026940224896368670) (lf 52232104534031) (lf 52232104534031)) (node (lf 16175177905) (lf 891802896977936420) (lf 16175177905) (lf 16175177905))) (node (node (lf 14429905049) (lf 878288798419763216) (lf 1126034055449444372) (lf 14429905049)) (node (lf 16711622809) (lf 6862900443329807499280) (lf 16711622809) (lf 16711622809)) (node (lf 102762089264516544363790356) (lf 9372080992216517935150) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905775554777) (lf 1157540566109143108) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10551960966121102983182) (lf 1116982328255512604) (lf 7748380198661611896868) (lf 10551960966121102983182)) (node (lf 17114325151) (lf 8855148807692109463576) (lf 17114325151) (lf 17114325151)) (node (lf 52232909905947) (lf 9372063014101892137072) (lf 52232909905947) (lf 52232909905947)) (node (lf 2105593) (lf 7748380183268449107976) (lf 2105593) (lf 2105593)))) (node (node (node (lf 92919001391241) (lf 3359031) (lf 9076861010750892507148) (lf 92919001391241)) (node (lf 59926403964965) (lf 954870335466537012) (lf 1126010965704917034) (lf 59926403964965)) (node (lf 13490495625) (lf 6641602572536254922782) (lf 13490495625) (lf 13490495625)) (node (lf 16241934498) (lf 107756703195156) (lf 16241934498) (lf 16241934498))) (node (node (lf 927828394321764490) (lf 3539297) (lf 882796790993436692) (lf 927828394321764490)) (node (lf 64325255864357) (lf 1080980471888609364) (lf 64325255864357) (lf 64325255864357)) (node (lf 14966972615) (lf 7379508371979579588652) (lf 14966972615) (lf 14966972615)) (node (lf 68727329169461) (lf 141298384584742) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14564139161) (lf 1080953530431176720) (lf 7748380193164053757978) (lf 14564139161)) (node (lf 138001528610971) (lf 7895981161854204739600) (lf 138001528610971) (lf 138001528610971)) (node (lf 12617996333166656897094) (lf 9371846809433940754486) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 140204713140411) (lf 1126008769299300422) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 270365) (lf 927848736225869854) (lf 1125990074983792676) (lf 270365)) (node (lf 1564857) (lf 7600959361861928157208) (lf 1564857) (lf 1564857)) (node (lf 120410684874907) (lf 1157509775756574728) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195149) (lf 9224479997138087886856) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1155085) (lf 3227973) (lf 9224065669270903930894) (lf 1155085)) (node (lf 1062946280693858444) (lf 1116992774085738550) (lf 1062958370958917682) (lf 1062946280693858444)) (node (lf 981897982089117834) (lf 7379508364282998194206) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129722466349) (lf 738678859909857306) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 79724190736521) (lf 3228023) (lf 107756703334420) (lf 79724190736521)) (node (lf 65424633258023) (lf 1117024659922944112) (lf 65424633258023) (lf 65424633258023)) (node (lf 14027448525) (lf 7600896322462261133356) (lf 14027448525) (lf 14027448525)) (node (lf 2023543) (lf 1157560355305472038) (lf 2023543) (lf 2023543))) (node (node (lf 120407194837147) (lf 878304192119652376) (lf 945840589646479386) (lf 120407194837147)) (node (lf 8389107741) (lf 7822320286348798918672) (lf 8389107741) (lf 8389107741)) (node (lf 14967038151) (lf 9371909862027747311674) (lf 14967038151) (lf 14967038151)) (node (lf 114852675792889672658419772) (lf 1157562559026380908) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 95119098552453) (lf 837761900606865448) (lf 91262820892710) (lf 95119098552453)) (node (lf 1630403) (lf 8043492070646436053020) (lf 1630403) (lf 1630403)) (node (lf 6241755165) (lf 1157509776025010188) (lf 6241755165) (lf 6241755165)) (node (lf 3473689) (lf 1098955282677137420) (lf 3473689) (lf 3473689)))) (node (node (node (lf 95118293082253) (lf 3293515) (lf 945833992576712718) (lf 95118293082253)) (node (lf 12819226767) (lf 918844288233209928) (lf 1108019656671526962) (lf 12819226767)) (node (lf 112713566560397) (lf 8855337962174994251806) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114734767) (lf 1157540563290570778) (lf 17114734767) (lf 17114734767))) (node (node (lf 679957) (lf 3416479) (lf 945864778902454292) (lf 679957)) (node (lf 3825639465) (lf 8043465042451602014224) (lf 3825639465) (lf 3825639465)) (node (lf 133605092925651) (lf 9298113870836938735660) (lf 133605092925651) (lf 133605092925651)) (node (lf 136905775308983) (lf 107762944606258) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 51129237069845) (lf 734173611149213724) (lf 9076707896060143026202) (lf 51129237069845)) (node (lf 8523341883) (lf 7379400274593406222360) (lf 8523341883) (lf 8523341883)) (node (lf 14564384969) (lf 9150666036628746534988) (lf 14564384969) (lf 14564384969)) (node (lf 14093889002893577273406) (lf 747672307484491784) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 100067236438178) (lf 837764099630121004) (lf 9002893904764476096550) (lf 100067236438178)) (node (lf 954873085387358340) (lf 9371765730346996776988) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 14967070879) (lf 1157540562351046668) (lf 14967070879) (lf 14967070879)) (node (lf 3195173) (lf 7748371178268217606156) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1122313) (lf 3391789) (lf 1062926485121548300) (lf 1122313)) (node (lf 11879653513) (lf 981880387217866798) (lf 137447141163050) (lf 11879653513)) (node (lf 12101460473106039095304) (lf 9298140883638609985564) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1827025) (lf 1157562552718147598) (lf 1827025) (lf 1827025))) (node (node (lf 1216014783430770703) (lf 3359067) (lf 1125984577425457172) (lf 1216014783430770703)) (node (lf 11879653521) (lf 954876381639639118) (lf 9224480031222948347974) (lf 11879653521)) (node (lf 114912858300615) (lf 8855211866882985787432) (lf 114912858300615) (lf 114912858300615)) (node (lf 16174948529) (lf 945846087204503585) (lf 16174948529) (lf 16174948529))) (node (node (lf 117659959279768) (lf 878297594512916496) (lf 738675004639838234) (lf 117659959279768)) (node (lf 34638576115755) (lf 7822131135164449013776) (lf 34638576115755) (lf 34638576115755)) (node (lf 134704738771155) (lf 9297996781644673400884) (lf 134704738771155) (lf 134704738771155)) (node (lf 16712114361) (lf 1157560357318737988) (lf 16712114361) (lf 16712114361))) (node (node (lf 10671579279) (lf 878294296917508126) (lf 882795691481841700) (lf 10671579279)) (node (lf 516129) (lf 6862963498122637312024) (lf 516129) (lf 516129)) (node (lf 50033349713947) (lf 10805583892) (lf 50033349713947) (lf 50033349713947)) (node (lf 3350935) (lf 882780298319118344) (lf 3350935) (lf 3350935)))) (node (node (node (lf 756688309946753156) (lf 3391803) (lf 882783596853755918) (lf 756688309946753156)) (node (lf 90671650296583557193433100) (lf 1080962877555081268) (lf 1126015363751493674) (lf 90671650296583557193433100)) (node (lf 1663051) (lf 7600833264370896437278) (lf 1663051) (lf 1663051)) (node (lf 16712081609) (lf 108862456250388) (lf 16712081609) (lf 16712081609))) (node (node (lf 1187857) (lf 3342701) (lf 1098969576328445972) (lf 1187857)) (node (lf 93091568025198314593222676) (lf 1144030864524427348) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8191291231262545068174) (lf 7896017206044386557996) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104664576213) (lf 1157532867514368038) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 2080612379) (lf 734172511369134104) (lf 9224119719063502241818) (lf 2080612379)) (node (lf 137451571470490) (lf 9297933711458680799248) (lf 137451571470490) (lf 137451571470490)) (node (lf 135804250415315) (lf 9371900852629469298742) (lf 135804250415315) (lf 135804250415315)) (node (lf 138005018534075) (lf 1157560357721391178) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 1319069) (lf 981874339568369694) (lf 7453376408669798318116) (lf 1319069)) (node (lf 1548473) (lf 9371864807339775852568) (lf 1548473) (lf 1548473)) (node (lf 999919527894007962) (lf 891801246032773128) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326221) (lf 639588116256112652) (lf 3326221) (lf 3326221)))) (node (node (node (lf 42334217805837) (lf 3162439) (lf 747675606824828942) (lf 42334217805837)) (node (lf 1433647) (lf 900822190994817082) (lf 945866977925742642) (lf 1433647)) (node (lf 59928551710789) (lf 8855247890182446678046) (lf 59928551710789) (lf 59928551710789)) (node (lf 1639371844329504812) (lf 88521021210650) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 114910844559503) (lf 3408249) (lf 129749620244500) (lf 114910844559503)) (node (lf 12416639143) (lf 1135043456478969976) (lf 12416639143) (lf 12416639143)) (node (lf 14027432137) (lf 7896107278036934131756) (lf 14027432137) (lf 14027432137)) (node (lf 8121147479) (lf 17247387690) (lf 8121147479) (lf 8121147479))) (node (node (lf 102815008776331) (lf 927831143637172248) (lf 1125984577425653786) (lf 102815008776331)) (node (lf 16980091067) (lf 9371846788543219826704) (lf 16980091067) (lf 16980091067)) (node (lf 1777753) (lf 9371927876426256826426) (lf 1777753) (lf 1777753)) (node (lf 139105067245805) (lf 6051162634893771505672) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 810742502202319010) (lf 954870334661230632) (lf 1107976775717437478) (lf 810742502202319010)) (node (lf 46734412161093) (lf 9371657643955939688476) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087631) (lf 747686058225090572) (lf 6376087631) (lf 6376087631)) (node (lf 3391773) (lf 6125012663782550487052) (lf 3391773) (lf 3391773)))) (node (node (node (lf 112710479093893) (lf 3457357) (lf 7748515294555805351950) (lf 112710479093893)) (node (lf 3288719401) (lf 981894683016511560) (lf 9224263857341322543172) (lf 3288719401)) (node (lf 130306155323533) (lf 9371864810638310735902) (lf 130306155323533) (lf 130306155323533)) (node (lf 17047617710) (lf 1107974029354909722) (lf 17047617710) (lf 17047617710))) (node (node (lf 1946361877) (lf 3539325) (lf 1126008766681628692) (lf 1946361877)) (node (lf 8120639529) (lf 6420169578360718196752) (lf 8120639529) (lf 8120639529)) (node (lf 1089988771796639938) (lf 9371927868729675431980) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 140204310192311) (lf 111059332055090) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 85837127663781805736280084) (lf 783715955829489692) (lf 9076743924857162055706) (lf 85837127663781805736280084)) (node (lf 4228243487) (lf 8043483061248158040088) (lf 4228243487) (lf 4228243487)) (node (lf 16711885013) (lf 9372062994310682837068) (lf 16711885013) (lf 16711885013)) (node (lf 17114816703) (lf 945830694041583624) (lf 17114816703) (lf 17114816703))) (node (node (lf 10920724719606218145828) (lf 954857689941966892) (lf 9002902911963730853926) (lf 10920724719606218145828)) (node (lf 5302198343) (lf 8855274910680699322396) (lf 5302198343) (lf 5302198343)) (node (lf 17114587343) (lf 1107974028415385612) (lf 17114587343) (lf 17114587343)) (node (lf 3326245) (lf 747674507313201164) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 1597573) (lf 3424553) (lf 76969169731596) (lf 1597573)) (node (lf 101716168335525) (lf 1080958479508570156) (lf 9224281855247157641254) (lf 101716168335525)) (node (lf 963883583378350274) (lf 7822338307344378200092) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 778321) (lf 725164211931660302) (lf 778321) (lf 778321))) (node (node (lf 7527046280383705464964) (lf 3440975) (lf 9076707889463073259534) (lf 7527046280383705464964)) (node (lf 7583703085) (lf 927853684363739212) (lf 9224317900536851087428) (lf 7583703085)) (node (lf 1062963875027697804) (lf 8043744273325080887326) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1657395039200706640) (lf 90170758348836) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 5704687637) (lf 3473791) (lf 1098993765584617492) (lf 5704687637)) (node (lf 12416639129) (lf 8043483056850111528976) (lf 12416639129) (lf 12416639129)) (node (lf 51132995625029) (lf 9372080991117006307372) (lf 51132995625029) (lf 51132995625029)) (node (lf 1144050111280234678) (lf 135250735710258) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 103364831715482) (lf 918823944650850332) (lf 9224470999834437779482) (lf 103364831715482)) (node (lf 12819325087) (lf 6862900447727854010392) (lf 12819325087) (lf 12819325087)) (node (lf 9150562459341049888920) (lf 9372026969911710318676) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2105473) (lf 693629112761401352) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1188972293469110281) (lf 3522863) (lf 7748524300655548481548) (lf 1188972293469110281)) (node (lf 163830319906859) (lf 1144009973803499566) (lf 1126007667169984554) (lf 163830319906859)) (node (lf 14027399367) (lf 6862945487022662680606) (lf 14027399367) (lf 14027399367)) (node (lf 1777825) (lf 141298250317844) (lf 1777825) (lf 1777825))) (node (node (lf 113810124972175) (lf 3318163) (lf 891802890870751252) (lf 113810124972175)) (node (lf 1378133375436881971) (lf 1080977171206242382) (lf 9076861049233799479378) (lf 1378133375436881971)) (node (lf 14027448463) (lf 7822320299542938452008) (lf 14027448463) (lf 14027448463)) (node (lf 16577880275) (lf 1098968476816801825) (lf 16577880275) (lf 16577880275))) (node (node (lf 48932092846089) (lf 918823943845543952) (lf 9076536759274302636058) (lf 48932092846089)) (node (lf 67623924949035) (lf 6641602564839673528336) (lf 67623924949035) (lf 67623924949035)) (node (lf 134154915848402) (lf 9298113875234985246772) (lf 134154915848402) (lf 134154915848402)) (node (lf 69827377979451) (lf 945864778902454305) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 122608365592731) (lf 810737553727979550) (lf 882795691481907236) (lf 122608365592731)) (node (lf 466993) (lf 7895981166252251250712) (lf 466993) (lf 466993)) (node (lf 104576584825608357357895706) (lf 725156514947497992) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3547567) (lf 1098953083654127624) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597722763) (lf 3440961) (lf 6051225688587089690638) (lf 9597722763)) (node (lf 130304007577741) (lf 900819991971561526) (lf 945863679390810162) (lf 130304007577741)) (node (lf 120410416455883) (lf 9371720695450234617886) (lf 120410416455883) (lf 120410416455883)) (node (lf 16644964520) (lf 141303082745876) (lf 16644964520) (lf 16644964520))) (node (node (lf 44531361898505) (lf 3457393) (lf 108856349114388) (lf 44531361898505)) (node (lf 134153036562613) (lf 1135024764781297750) (lf 134153036562613) (lf 134153036562613)) (node (lf 5436465169) (lf 9371756731943835041836) (lf 5436465169) (lf 5436465169)) (node (lf 136905641074869) (lf 909818394999078950) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 50031738724379) (lf 774708756306296856) (lf 945840589646413850) (lf 50031738724379)) (node (lf 4094124061) (lf 7379517363785671557136) (lf 4094124061) (lf 4094124061)) (node (lf 122609976631495) (lf 8043681238323460374586) (lf 122609976631495) (lf 122609976631495)) (node (lf 1135045111048782010) (lf 1157559258746617938) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 1351717) (lf 1134996726899245086) (lf 8707773020082839044132) (lf 1351717)) (node (lf 1515681) (lf 6420178592157042720796) (lf 1515681) (lf 1515681)) (node (lf 6241869901) (lf 1157560353292206088) (lf 6241869901) (lf 6241869901)) (node (lf 3440913) (lf 76968632680460) (lf 3440913) (lf 3440913)))) (node (node (node (lf 95117487743115) (lf 3457353) (lf 909805195020812302) (lf 95117487743115)) (node (lf 11142112670088899641358) (lf 981886984287633466) (lf 1062964968028782642) (lf 11142112670088899641358)) (node (lf 100344237589254090412032012) (lf 8043618172535514284062) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127393965) (lf 891801247240732698) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 6493974569610265067656) (lf 3539321) (lf 909834881834975252) (lf 6493974569610265067656)) (node (lf 16577388711) (lf 5829855753602429288464) (lf 16577388711) (lf 16577388711)) (node (lf 16174948497) (lf 8043699245025388494892) (lf 16174948497) (lf 16174948497)) (node (lf 7986667575) (lf 141301337702442) (lf 7986667575) (lf 7986667575))) (node (node (lf 981871590655615114) (lf 981874339165716504) (lf 7453376403172240179226) (lf 981871590655615114)) (node (lf 16980091053) (lf 8043744265628499492880) (lf 16980091053) (lf 16980091053)) (node (lf 5973385289) (lf 9372081006510169096264) (lf 5973385289) (lf 5973385289)) (node (lf 9445872513900345131196) (lf 7748263089678137262088) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 30239724216359) (lf 1116985077504344104) (lf 1062940778772709414) (lf 30239724216359)) (node (lf 117111747322053) (lf 6715398554930970476572) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376054815) (lf 882782497342234636) (lf 6376054815) (lf 6376054815)) (node (lf 3359007) (lf 9076491715581447454732) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 9463472261) (lf 3162411) (lf 945832893065019404) (lf 9463472261)) (node (lf 11879653543) (lf 810743601377476654) (lf 107756703334442) (lf 11879653543)) (node (lf 1646665) (lf 8043708243428550230044) (lf 1646665) (lf 1646665)) (node (lf 761937) (lf 1157516373229092878) (lf 761937) (lf 761937))) (node (node (lf 1171471) (lf 3473749) (lf 9224480000436622770190) (lf 1171471)) (node (lf 11879702701) (lf 981896879892283468) (lf 7748542346939895201862) (lf 11879702701)) (node (lf 44535523106831) (lf 9371927861033094037534) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577380161132188794928) (lf 882795691481792545) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 46732801187861) (lf 878285499884830736) (lf 1108015258624950292) (lf 46732801187861)) (node (lf 16711622837) (lf 6346391609265000529936) (lf 16711622837) (lf 16711622837)) (node (lf 64327403610181) (lf 9298077843139431333934) (lf 64327403610181) (lf 64327403610181)) (node (lf 13872528070710259286072) (lf 891820489163980868) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 34636696870927) (lf 963859940924637212) (lf 7231871364596804927524) (lf 34636696870927)) (node (lf 17114325175) (lf 7822131139562495524888) (lf 17114325175) (lf 17114325175)) (node (lf 51133398212635) (lf 9372026973210245202010) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056881) (lf 738665109035188232) (lf 1056881) (lf 1056881)))) (node (node (node (lf 92918464454789) (lf 3309875) (lf 9002956940865608237068) (lf 92918464454789)) (node (lf 26941055131661) (lf 918833290969448500) (lf 1126008766681628714) (lf 26941055131661)) (node (lf 14027399365) (lf 8043537107742221467678) (lf 14027399365) (lf 14027399365)) (node (lf 1990851) (lf 10804871188) (lf 1990851) (lf 1990851))) (node (node (lf 113811198697611) (lf 3473761) (lf 1107975676205760532) (lf 113811198697611)) (node (lf 29140480991253) (lf 963886879429279828) (lf 9224480037820018114642) (lf 29140480991253)) (node (lf 14966972619) (lf 7600842279266732589100) (lf 14966972619) (lf 14966972619)) (node (lf 68727597867093) (lf 1125990077601628196) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 84628054252200188107194376) (lf 963859940119330832) (lf 7231871359099246788634) (lf 84628054252200188107194376)) (node (lf 94905178124558541550665754) (lf 7527046280379342618640) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1761367) (lf 8043618185729653817398) (lf 1761367) (lf 1761367)) (node (lf 1702429936633724986) (lf 1062958370958917665) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 8191210140627843104910) (lf 900809546275553310) (lf 1062939679261081636) (lf 8191210140627843104910)) (node (lf 1056817) (lf 7379517368183718068248) (lf 1056817) (lf 1056817)) (node (lf 122610245001371) (lf 74775447896072) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293449) (lf 9076707886164538376200) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13624270987) (lf 3547567) (lf 7453178238191565750286) (lf 13624270987)) (node (lf 130304812884109) (lf 954863187500105782) (lf 1126007667169984562) (lf 130304812884109)) (node (lf 8043708269824413548682) (lf 9150368773764572102686) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941613) (lf 135250735710228) (lf 1941613) (lf 1941613))) (node (node (lf 82209907429036952849072140) (lf 3277173) (lf 134148203560980) (lf 82209907429036952849072140)) (node (lf 1499191) (lf 1117012565295038554) (lf 1499191) (lf 1499191)) (node (lf 7583965257) (lf 9371765739143089799212) (lf 7583965257) (lf 7583965257)) (node (lf 1117027414004367540) (lf 1157540564095877158) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 6107389979) (lf 810737553325326360) (lf 882790193923768346) (lf 6107389979)) (node (lf 8389107765) (lf 8043618164838932889616) (lf 8389107765) (lf 8389107765)) (node (lf 14430134471) (lf 8043708259921224646714) (lf 14430134471) (lf 14430134471)) (node (lf 68727732084797) (lf 1157562557281550418) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 160532187643941) (lf 783718705078321192) (lf 9076743930354720194596) (lf 160532187643941)) (node (lf 2105505) (lf 7600770212876601507868) (lf 2105505) (lf 2105505)) (node (lf 8389369941) (lf 76974471151628) (lf 8389369941) (lf 8389369941)) (node (lf 3375385) (lf 909804095509004300) (lf 3375385) (lf 3375385)))) (node (node (node (lf 112711552835723) (lf 3195211) (lf 1125977980355821582) (lf 112711552835723)) (node (lf 105015105872015) (lf 1135009371618508858) (lf 1099008059235991602) (lf 105015105872015)) (node (lf 130306155323595) (lf 9371783745845017919518) (lf 130306155323595) (lf 130306155323595)) (node (lf 138554371571884) (lf 909815645750247450) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 7674638256168252833928) (lf 3342715) (lf 1107993268392067092) (lf 7674638256168252833928)) (node (lf 3825655849) (lf 6641512492847125954576) (lf 3825655849) (lf 3825655849)) (node (lf 6107603027) (lf 9371864818334892130348) (lf 6107603027) (lf 6107603027)) (node (lf 136905775538359) (lf 141303753916458) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1286173) (lf 1134996726496591896) (lf 9076689881661633511450) (lf 1286173)) (node (lf 4228341815) (lf 6346382606463792283672) (lf 4228341815) (lf 4228341815)) (node (lf 5973286937) (lf 9298113888429124780108) (lf 5973286937) (lf 5973286937)) (node (lf 2089087) (lf 9002650693891923230728) (lf 2089087) (lf 2089087))) (node (node (lf 100617059377319) (lf 810742501865848876) (lf 7305793449980110340134) (lf 100617059377319)) (node (lf 954875284611965122) (lf 6862999529118679597084) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14967070935) (lf 891789696731193356) (lf 14967070935) (lf 14967070935)) (node (lf 3490079) (lf 7231862344203410636812) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 13221601413) (lf 3309867) (lf 891789696731332620) (lf 13221601413)) (node (lf 97318121808009) (lf 927837191689322542) (lf 129749620244522) (lf 97318121808009)) (node (lf 48933166964745) (lf 8043744272225569259548) (lf 48933166964745) (lf 48933166964745)) (node (lf 663585) (lf 882794047180668942) (lf 663585) (lf 663585))) (node (node (lf 43433863667727) (lf 3424599) (lf 891797393312530452) (lf 43433863667727)) (node (lf 11879686313) (lf 1135019267223158860) (lf 9002956972751445442630) (lf 11879686313)) (node (lf 100948774286038799349235726) (lf 9298275992726942973982) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1974481) (lf 1157533966891794468) (lf 1974481) (lf 1974481))) (node (node (lf 14429905055) (lf 756694357259911184) (lf 1126035154961088532) (lf 14429905055)) (node (lf 1531963) (lf 7379409277394614468624) (lf 1531963) (lf 1531963)) (node (lf 102762974726248130400632852) (lf 6863008549512073887796) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130777) (lf 1157554859760517188) (lf 16712130777) (lf 16712130777))) (node (node (lf 10551960982613844549658) (lf 1134996726765027356) (lf 9002758795676143108132) (lf 10551960982613844549658)) (node (lf 516157) (lf 9297870665461944008728) (lf 516157) (lf 516157)) (node (lf 52232909840411) (lf 9372081028500401651824) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105585) (lf 74770146476040) (lf 2105585) (lf 2105585)))) (node (node (node (lf 110511187435657) (lf 3277113) (lf 9224434963340837355532) (lf 110511187435657)) (node (lf 59927477723179) (lf 963869287243235380) (lf 1062964968028782634) (lf 59927477723179)) (node (lf 14027399305) (lf 6862963501421172195358) (lf 14027399305) (lf 14027399305)) (node (lf 974919) (lf 107762944606228) (lf 974919) (lf 974919))) (node (node (lf 927837190414786698) (lf 3178861) (lf 891803990382395412) (lf 927837190414786698)) (node (lf 64325524299813) (lf 1117009266760155220) (lf 64325524299813) (lf 64325524299813)) (node (lf 122609439662223) (lf 7527082324569524437036) (lf 122609439662223) (lf 122609439662223)) (node (lf 1675407239156768852) (lf 91262820859937) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 119309428007049) (lf 1116982327450206224) (lf 8707610884998695272474) (lf 119309428007049)) (node (lf 104466222637210) (lf 8043555114444149587984) (lf 104466222637210) (lf 104466222637210)) (node (lf 12618104422856315822162) (lf 7896125297933001785398) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 139105067229403) (lf 1157562556476244038) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 270361) (lf 954852741804097566) (lf 7748515306650433257508) (lf 270361)) (node (lf 1564849) (lf 7822320290746845429784) (lf 1564849) (lf 1564849)) (node (lf 138003407855771) (lf 738678858701897736) (lf 138003407855771) (lf 138003407855771)) (node (lf 3244301) (lf 6051171644292049518604) (lf 3244301) (lf 3244301)))) (node (node (node (lf 24740957921293) (lf 3260741) (lf 738668407033200654) (lf 24740957921293)) (node (lf 1062952877965025420) (lf 1135007172595253302) (lf 1098987168514752562) (lf 1062952877965025420)) (node (lf 1679437) (lf 7600869293167915466782) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 747686059164614682) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 97316511015053) (lf 3252619) (lf 108856349179924) (lf 97316511015053)) (node (lf 11437512784544570728498) (lf 1135039058432458864) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 14027448521) (lf 8043618180232095678508) (lf 14027448521) (lf 14027448521)) (node (lf 8523817079) (lf 1157562554328760358) (lf 8523817079) (lf 8523817079))) (node (node (lf 102814874558603) (lf 900809545872900120) (lf 1062934181702942746) (lf 102814874558603)) (node (lf 12685107381) (lf 8043681215233716191248) (lf 12685107381) (lf 12685107381)) (node (lf 16577716439) (lf 8855419042361449857082) (lf 16577716439) (lf 16577716439)) (node (lf 114852675792889672658288700) (lf 1157562559563251828) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 99517145063557) (lf 900812295390167080) (lf 891803990382428198) (lf 99517145063557)) (node (lf 1663171) (lf 8855148809891132719132) (lf 1663171) (lf 1663171)) (node (lf 8389369885) (lf 738667307118895116) (lf 8389369885) (lf 8389369885)) (node (lf 3490073) (lf 1107962482066096140) (lf 3490073) (lf 3490073)))) (node (node (node (lf 112710479126669) (lf 3342667) (lf 1062927584633176078) (lf 112710479126669)) (node (lf 855780697969049742) (lf 927851485340483656) (lf 1126035154961088562) (lf 855780697969049742)) (node (lf 130305886871693) (lf 9150485867354883948574) (lf 130305886871693) (lf 130305886871693)) (node (lf 16174932143) (lf 1062938033081122842) (lf 16174932143) (lf 16174932143))) (node (node (lf 417819) (lf 3441021) (lf 1062958370958917652) (lf 417819)) (node (lf 3825639449) (lf 9297843639466133225488) (lf 3825639449) (lf 3825639449)) (node (lf 133605361361107) (lf 9371900847131911159852) (lf 133605361361107) (lf 133605361361107)) (node (lf 140204310421719) (lf 141300398063666) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 33537051025421) (lf 878288799225069596) (lf 9224281848650087874586) (lf 33537051025421)) (node (lf 4228309039) (lf 7526974227183351070744) (lf 4228309039) (lf 4228309039)) (node (lf 16711885015) (lf 9298239989218691383372) (lf 16711885015) (lf 16711885015)) (node (lf 14093889002893308837950) (lf 74769609424904) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1384489) (lf 900814494413422636) (lf 9076680881059448520742) (lf 1384489)) (node (lf 954875284410613892) (lf 7527109337371195686940) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 14967038159) (lf 1062926485121409036) (lf 14967038159) (lf 14967038159)) (node (lf 3227941) (lf 8707601870102859120652) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 22541666230281) (lf 3457325) (lf 1098955282677383180) (lf 22541666230281)) (node (lf 12416524425) (lf 981891932828155950) (lf 891820483057057834) (lf 12416524425)) (node (lf 12101460473106039078920) (lf 9371927859933582409756) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2105567) (lf 88521021014036) (lf 2105567) (lf 2105567))) (node (node (lf 87420906365067) (lf 3391835) (lf 747687700647411732) (lf 87420906365067)) (node (lf 16174686377) (lf 954876383787122766) (lf 8707809069770579001418) (lf 16174686377)) (node (lf 14027448523) (lf 7379508369780556333096) (lf 14027448523) (lf 14027448523)) (node (lf 16577896691) (lf 945846092506480676) (lf 16577896691) (lf 16577896691))) (node (node (lf 14362787992) (lf 810737552788455440) (lf 7305649328194964455450) (lf 14362787992)) (node (lf 67624193450035) (lf 7895918111459421437968) (lf 67624193450035) (lf 67624193450035)) (node (lf 134704470319301) (lf 7822320306140008218676) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641107641) (lf 1157562556342026308) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12819095707) (lf 774708756708950046) (lf 891802890870800420) (lf 12819095707)) (node (lf 1056831) (lf 7379472332187444281368) (lf 1056831) (lf 1056831)) (node (lf 67626072694811) (lf 88521021857818) (lf 67626072694811) (lf 67626072694811)) (node (lf 3416479) (lf 891787497708077064) (lf 3416479) (lf 3416479)))) (node (node (node (lf 900803498022609028) (lf 3522875) (lf 891790796242714638) (lf 900803498022609028)) (node (lf 90673421238059478307651596) (lf 1116991674574110772) (lf 1126029657402867754) (lf 90673421238059478307651596)) (node (lf 50033081294923) (lf 7895981169550786134046) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712081577) (lf 141300532297748) (lf 16712081577) (lf 16712081577))) (node (node (lf 9346855575561) (lf 3285391) (lf 1107976775717404692) (lf 9346855575561)) (node (lf 134702591025317) (lf 1144030866671910996) (lf 134702591025317) (lf 134702591025317)) (node (lf 1712209) (lf 8043591158634331406380) (lf 1712209) (lf 1712209)) (node (lf 139104664576181) (lf 891803990382395425) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 32437673631771) (lf 878287699444989976) (lf 84665751126042) (lf 32437673631771)) (node (lf 137451705688218) (lf 9371720687753653223440) (lf 137451705688218) (lf 137451705688218)) (node (lf 14564384979) (lf 9298140897932261146678) (lf 14564384979) (lf 14564384979)) (node (lf 1144052860663513306) (lf 1157562556744679498) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 1319065) (lf 981891931754414110) (lf 7748524313849688014884) (lf 1319065)) (node (lf 1548465) (lf 9372026936926361485336) (lf 1548465) (lf 1548465)) (node (lf 1126021967331868826) (lf 909815644542287880) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3211535) (lf 8707502790911056789516) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1206988891270283277) (lf 3211591) (lf 7231871352502177021966) (lf 1206988891270283277)) (node (lf 26941189349391) (lf 918836589504331834) (lf 1062960569982206002) (lf 26941189349391)) (node (lf 42336231399437) (lf 8043600158137004769310) (lf 42336231399437) (lf 42336231399437)) (node (lf 1639378441399271468) (lf 141297579343898) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 97316510998665) (lf 3424633) (lf 134148203626516) (lf 97316510998665)) (node (lf 135802102669479) (lf 1144050655733727352) (lf 135802102669479) (lf 135802102669479)) (node (lf 16174948557) (lf 8043681230626878980140) (lf 16174948557) (lf 16174948557)) (node (lf 66528440148023) (lf 141300398063658) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 120407194820747) (lf 927848735823216664) (lf 7305793443383040573466) (lf 120407194820747)) (node (lf 12685058221) (lf 7600977371862391160848) (lf 12685058221) (lf 12685058221)) (node (lf 5973401685) (lf 9372026955618059157562) (lf 5973401685) (lf 5973401685)) (node (lf 139105067245757) (lf 6124949611188743929864) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 774711505958748292) (lf 963862690173468712) (lf 882796790993535014) (lf 774711505958748292)) (node (lf 1459212463857270853) (lf 7379454319987958022172) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523604059) (lf 1157516373094875148) (lf 8523604059) (lf 8523604059)) (node (lf 3440925) (lf 693631311247785996) (lf 3440925) (lf 3440925)))) (node (node (node (lf 112711552835717) (lf 3490125) (lf 7453376396575170412558) (lf 112711552835717)) (node (lf 3288719377) (lf 1080973872671359048) (lf 7748542345840383574084) (lf 3288719377)) (node (lf 130305886822541) (lf 8043708244528061857822) (lf 130305886822541) (lf 130305886822541)) (node (lf 16107815086) (lf 1125988427864424474) (lf 16107815086) (lf 16107815086))) (node (node (lf 3556974613) (lf 3359103) (lf 945866977925742612) (lf 3556974613)) (node (lf 8120639513) (lf 6862891436130552741904) (lf 8120639513) (lf 8120639513)) (node (lf 1089990970819895490) (lf 9150666019036560490540) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 1144050661371822294) (lf 115459526115378) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 85837127663781805736280076) (lf 810737553593761820) (lf 9224317877447106904090) (lf 85837127663781805736280076)) (node (lf 8523341871) (lf 6198817661073102192664) (lf 8523341871) (lf 8523341871)) (node (lf 14564368537) (lf 9372081008709192351820) (lf 14564368537) (lf 14564368537)) (node (lf 140204578693311) (lf 1062924286098046984) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 10920688686960707141640) (lf 954870334929666092) (lf 9076689888258703278118) (lf 10920688686960707141640)) (node (lf 5839069255) (lf 9150422815860589019164) (lf 5839069255) (lf 5839069255)) (node (lf 14966972575) (lf 1157560353560641548) (lf 14966972575) (lf 14966972575)) (node (lf 3162407) (lf 7231871351402665394188) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 1335435) (lf 3457321) (lf 882782497342308364) (lf 1335435)) (node (lf 92919941079177) (lf 1116987276527599660) (lf 9002956955159259398182) (lf 92919941079177)) (node (lf 113263121064130) (lf 8043699236229295472668) (lf 113263121064130) (lf 113263121064130)) (node (lf 1056863) (lf 693632416597884942) (lf 1056863) (lf 1056863))) (node (node (lf 7527046286980976582794) (lf 3457359) (lf 9076743918260092289038) (lf 7527046286980976582794)) (node (lf 3288670225) (lf 954875282128011340) (lf 9003074065242245660740) (lf 3288670225)) (node (lf 1062962225558880396) (lf 8855419026968287068190) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1657395039200706608) (lf 141298250367012) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 29139004497941) (lf 3506559) (lf 1108000964973576212) (lf 29139004497941)) (node (lf 16711622839) (lf 9297861653864642740240) (lf 16711622839) (lf 16711622839)) (node (lf 64327135158341) (lf 7379508373079091216430) (lf 64327135158341) (lf 64327135158341)) (node (lf 2039929) (lf 141303753916466) (lf 2039929) (lf 2039929))) (node (node (lf 846764701413228684) (lf 927831143905607708) (lf 9224480007033692536858) (lf 846764701413228684)) (node (lf 17114325179) (lf 7379409281792660979736) (lf 17114325179) (lf 17114325179)) (node (lf 1794139) (lf 9372081013107238862932) (lf 1794139) (lf 1794139)) (node (lf 1056895) (lf 7748326140072920563720) (lf 1056895) (lf 1056895)))) (node (node (node (lf 1188989886728896521) (lf 3162419) (lf 8707754992490189996044) (lf 1188989886728896521)) (node (lf 163831125213227) (lf 819754099167117364) (lf 945864778902454314) (lf 163831125213227)) (node (lf 14564270279) (lf 7379454321087469649950) (lf 14564270279) (lf 14564270279)) (node (lf 2105553) (lf 91270269943828) (lf 2105553) (lf 2105553))) (node (node (lf 113811198713999) (lf 3375457) (lf 945846087204503572) (lf 113811198713999)) (node (lf 1482805) (lf 1117005968225271886) (lf 9224435001823744327762) (lf 1482805)) (node (lf 122609439695047) (lf 9372026945722454507560) (lf 122609439695047) (lf 122609439695047)) (node (lf 16846315731) (lf 1157559255659610148) (lf 16846315731) (lf 16846315731))) (node (node (lf 10330573015638421438472) (lf 927831143100301328) (lf 9224110711864247484442) (lf 10330573015638421438472)) (node (lf 67623924949019) (lf 6715389541134645952528) (lf 67623924949019) (lf 67623924949019)) (node (lf 1098997070630109380) (lf 9298140896832749518900) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 68727731871803) (lf 945864784204152902) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 12819095695) (lf 819744752982736926) (lf 891802890870865956) (lf 12819095695)) (node (lf 466977) (lf 8043555118842196099096) (lf 466977) (lf 466977)) (node (lf 122610245066955) (lf 630578723279699976) (lf 122610245066955) (lf 122610245066955)) (node (lf 3383707) (lf 1107960283043086344) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10403029131) (lf 3473729) (lf 693632410759413774) (lf 10403029131)) (node (lf 103915460010125) (lf 918834390481076278) (lf 1062957271447273522) (lf 103915460010125)) (node (lf 113813212455051) (lf 6641611579735509680158) (lf 113813212455051) (lf 113813212455051)) (node (lf 16107765928) (lf 134148203487252) (lf 16107765928) (lf 16107765928))) (node (node (lf 26939175837705) (lf 3482023) (lf 111055640805396) (lf 26939175837705)) (node (lf 134152768102564) (lf 1144031964036055126) (lf 134152768102564) (lf 134152768102564)) (node (lf 5436448841) (lf 8855256905078282829868) (lf 5436448841) (lf 5436448841)) (node (lf 139104664330421) (lf 1157536166049300518) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3959676955) (lf 878296495538143256) (lf 1062934181702877210) (lf 3959676955)) (node (lf 8389107771) (lf 9371765723749927010320) (lf 8389107771) (lf 8389107771)) (node (lf 135804653068499) (lf 8043699252721969889338) (lf 135804653068499) (lf 135804653068499)) (node (lf 1144052310303523002) (lf 1108000964973576225) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 29140078370853) (lf 1135014319085289502) (lf 9224281854147646013476) (lf 29140078370853)) (node (lf 2105529) (lf 6641539521041959993372) (lf 2105529) (lf 2105529)) (node (lf 8389369947) (lf 639588115115261964) (lf 8389369947) (lf 8389369947)) (node (lf 3457297) (lf 76969169551372) (lf 3457297) (lf 3457297)))) (node (node (node (lf 112709673787531) (lf 3490121) (lf 945833992576647182) (lf 112709673787531)) (node (lf 97318524477583) (lf 981891933633462330) (lf 1098993765584617522) (lf 97318524477583)) (node (lf 100344827939109294114947084) (lf 8855274911780210950174) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 138554573168844) (lf 891797397272313882) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 7674566190327676371080) (lf 3187075) (lf 945863679390810132) (lf 7674566190327676371080)) (node (lf 1107989974287311014) (lf 6198790635077291409424) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8855378520966094717072) (lf 8855355984270085161004) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13798732086666477617206) (lf 129753177489450) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 981886983952629915) (lf 981891931351760920) (lf 7748524308352129875994) (lf 981886983952629915)) (node (lf 16980091037) (lf 9372026932528314974224) (lf 16980091037) (lf 16980091037)) (node (lf 8120901717) (lf 8043735291414593568844) (lf 8120901717) (lf 8120901717)) (node (lf 1153060609606975676) (lf 8707493781512778776584) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 3154452519) (lf 1134999476013858856) (lf 1098969576328544294) (lf 3154452519)) (node (lf 112713432342661) (lf 7379481341585722294300) (lf 112713432342661) (lf 112713432342661)) (node (lf 8523604047) (lf 882794047046451212) (lf 8523604047) (lf 8523604047)) (node (lf 3408159) (lf 9224065668171392303116) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 11074084997) (lf 3195179) (lf 1062926485121482764) (lf 11074084997)) (node (lf 101716168335497) (lf 837765199141748782) (lf 108856349179946) (lf 101716168335497)) (node (lf 44535120453701) (lf 8043735265026314502172) (lf 44535120453701) (lf 44535120453701)) (node (lf 761889) (lf 78068681285646) (lf 761889) (lf 761889))) (node (node (lf 25840603766799) (lf 3490133) (lf 747682203089190932) (lf 25840603766799)) (node (lf 11879702697) (lf 981896882039767116) (lf 9002920943954426413126) (lf 11879702697)) (node (lf 52232104534087) (lf 9150666011339979096094) (lf 52232104534087) (lf 52232104534087)) (node (lf 1974509) (lf 1157532867380150308) (lf 1974509) (lf 1974509))) (node (node (lf 12282224793) (lf 734172510832263184) (lf 1126029657402867732) (lf 12282224793)) (node (lf 12416524441) (lf 6420178585559972954128) (lf 12416524441) (lf 12416524441)) (node (lf 64327672045637) (lf 9371927869829187059758) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872528070710125068344) (lf 1157533969039278148) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 52228882915343) (lf 981891931620196380) (lf 7305658340891777351716) (lf 52228882915343)) (node (lf 12819226783) (lf 7895918115857467949080) (lf 12819226783) (lf 12819226783)) (node (lf 67626206978075) (lf 9298276025712291807322) (lf 67626206978075) (lf 67626206978075)) (node (lf 2105599) (lf 9002749773083725561864) (lf 2105599) (lf 2105599)))) (node (node (node (lf 110510650499205) (lf 3391797) (lf 9076743917160580661260) (lf 110510650499205)) (node (lf 33538124898341) (lf 927840490224205876) (lf 945866977925742634) (lf 33538124898341)) (node (lf 114912455598217) (lf 9297915704756752678942) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990819) (lf 17247322132) (lf 1990819) (lf 1990819))) (node (node (lf 113811198828687) (lf 3490145) (lf 91262283989012) (lf 113811198828687)) (node (lf 64324987412517) (lf 981901280086278228) (lf 9224480052113669275756) (lf 64324987412517)) (node (lf 122609439694991) (lf 6715425585324827770924) (lf 122609439694991) (lf 122609439694991)) (node (lf 68727597867061) (lf 1157562554194542628) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12416393353) (lf 981874338628845584) (lf 7305658335394219212826) (lf 12416393353)) (node (lf 94905178124558541550600218) (lf 7600833256674315042832) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 65426781003847) (lf 9297996782744185028662) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204713140467) (lf 1157554859894734918) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1318945) (lf 918823944785068062) (lf 1098968476816916516) (lf 1318945)) (node (lf 96718788214909369626001440) (lf 9371765728147973521432) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003676356763) (lf 141296371138568) (lf 138003676356763) (lf 138003676356763)) (node (lf 3326217) (lf 8707809033486695284744) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13624369291) (lf 3178821) (lf 7748326143371455447054) (lf 13624369291)) (node (lf 846773498580074636) (lf 963870386754863158) (lf 909835981346619442) (lf 846773498580074636)) (node (lf 927853687049044106) (lf 9297942726354516951070) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 68727060930637) (lf 137449758998548) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 82209907429036952849072136) (lf 3309941) (lf 135247849406484) (lf 82209907429036952849072136)) (node (lf 31339772796967) (lf 1135026963804553306) (lf 31339772796967) (lf 31339772796967)) (node (lf 5436416017) (lf 7379535393577343860780) (lf 5436416017) (lf 5436416017)) (node (lf 1135041812513849524) (lf 1157554857747251238) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 87421711769739) (lf 819744752580083736) (lf 891797393312727066) (lf 87421711769739)) (node (lf 4094009373) (lf 9297996761853464100880) (lf 4094009373) (lf 4094009373)) (node (lf 16577650899) (lf 9371873833230728282170) (lf 16577650899) (lf 16577650899)) (node (lf 68727732019293) (lf 1157559260491448428) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 160532187676709) (lf 810740302842593320) (lf 9224317882944665042980) (lf 160532187676709)) (node (lf 9445588753034933305504) (lf 7822131141761518780444) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241820701) (lf 141296639574028) (lf 6241820701) (lf 6241820701)) (node (lf 3408153) (lf 945832893064839180) (lf 3408153) (lf 3408153)))) (node (node (node (lf 86321394720901) (lf 3244363) (lf 882783596854001678) (lf 86321394720901)) (node (lf 12819226791) (lf 1144016570873266234) (lf 1108015258624950322) (lf 12819226791)) (node (lf 114912724082829) (lf 7822320294045380313118) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135039063399170220) (lf 1157536165243994138) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 221205) (lf 3375485) (lf 1126007667169984532) (lf 221205)) (node (lf 3825655833) (lf 6862873421732043227152) (lf 3825655833) (lf 3825655833)) (node (lf 6107619411) (lf 8043708252224643252268) (lf 6107619411) (lf 6107619411)) (node (lf 140204444672215) (lf 137449758998570) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 15944730714125) (lf 1135014318682636312) (lf 9224263834251578359834) (lf 15944730714125)) (node (lf 4228341807) (lf 6420169582758764707864) (lf 4228341807) (lf 4228341807)) (node (lf 8120901657) (lf 8855419052257054507084) (lf 8120901657) (lf 8120901657)) (node (lf 14093889002893577470014) (lf 693629111150739464) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 95668787273890) (lf 878300894926897196) (lf 7453367402570055188518) (lf 95668787273890)) (node (lf 7822338331541218279556) (lf 7379508363183486566428) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14967070927) (lf 891801246301208588) (lf 14967070927) (lf 14967070927)) (node (lf 3522847) (lf 7305649320498383061004) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 13221798021) (lf 3326251) (lf 909804095509250060) (lf 13221798021)) (node (lf 101716168319113) (lf 954858789453594670) (lf 134148203626538) (lf 101716168319113)) (node (lf 44535120437257) (lf 8855419025868775440412) (lf 44535120437257) (lf 44535120437257)) (node (lf 106390194915959185433296928) (lf 891801246435426318) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 1216014782356914191) (lf 3473751) (lf 945840589646282772) (lf 1216014782356914191)) (node (lf 11879686289) (lf 1144026466477916236) (lf 9076743949046417866822) (lf 11879686289)) (node (lf 12322848423588720623630) (lf 9372080983420424912926) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1974449) (lf 909817295487451172) (lf 1974449) (lf 1974449))) (node (node (lf 12215107736) (lf 774708755769425936) (lf 6125057707475405668378) (lf 12215107736)) (node (lf 67624059232299) (lf 7526983229984559317008) (lf 67624059232299) (lf 67624059232299)) (node (lf 102762974726248130400518164) (lf 9371765743541136310324) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16712130745) (lf 1098986069003108385) (lf 16712130745) (lf 16712130745))) (node (node (lf 86441664369572614550798350) (lf 1144003926019784732) (lf 9076545771971115532324) (lf 86441664369572614550798350)) (node (lf 516153) (lf 9371657641756916432920) (lf 516153) (lf 516153)) (node (lf 67626341195803) (lf 9372081032898448162936) (lf 67626341195803) (lf 67626341195803)) (node (lf 3187075) (lf 945830694041763848) (lf 3187075) (lf 3187075)))) (node (node (node (lf 110512261177481) (lf 3309881) (lf 747675606019375118) (lf 110512261177481)) (node (lf 59926403964941) (lf 981883685752750132) (lf 1098993765584617514) (lf 59926403964941)) (node (lf 14564270217) (lf 7379472335485979164702) (lf 14564270217) (lf 14564270217)) (node (lf 974887) (lf 141300398063636) (lf 974887) (lf 974887))) (node (node (lf 927837191354318991) (lf 3244397) (lf 909818389160312852) (lf 927837191354318991)) (node (lf 64324987297813) (lf 1117009268907638868) (lf 64324987297813) (lf 64324987297813)) (node (lf 13893165199) (lf 7600869300864496861228) (lf 13893165199) (lf 13893165199)) (node (lf 1675407239156768820) (lf 91268122558502) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 972878685320454280) (lf 1134996725959720976) (lf 9002758790178584969242) (lf 972878685320454280)) (node (lf 137451705696443) (lf 8855211853688846254096) (lf 137451705696443) (lf 137451705696443)) (node (lf 12618104422856315822150) (lf 9298077847537477845046) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 139105067032763) (lf 1062960569982205985) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 270353) (lf 954870333990141982) (lf 8707745998485074772004) (lf 270353)) (node (lf 1564833) (lf 8043681219631762702360) (lf 1564833) (lf 1564833)) (node (lf 138003407790235) (lf 88519813185544) (lf 138003407790235) (lf 138003407790235)) (node (lf 3260685) (lf 6124958620587021942796) (lf 3260685) (lf 3260685)))) (node (node (node (lf 42333143965709) (lf 3293509) (lf 7748371179367729233934) (lf 42333143965709)) (node (lf 1062952877763625100) (lf 1144014371850010678) (lf 1107994367903711282) (lf 1062952877763625100)) (node (lf 44535388921925) (lf 7896017198347805163550) (lf 44535388921925) (lf 44535388921925)) (node (lf 1639378441600868428) (lf 88521021145114) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 114908697059469) (lf 3277175) (lf 111055640870932) (lf 114908697059469)) (node (lf 11437512784544570728486) (lf 1144046257687216240) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 16174948559) (lf 8855274919476792344620) (lf 16174948559) (lf 16174948559)) (node (lf 69827109511255) (lf 3355787297) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 120407060603019) (lf 918823944382414872) (lf 1098962979258777626) (lf 120407060603019)) (node (lf 12685107373) (lf 9150485859658302554128) (lf 12685107373) (lf 12685107373)) (node (lf 16577650887) (lf 9150566947541339553850) (lf 16577650887) (lf 16577650887)) (node (lf 114852675792889672121417788) (lf 1157562559697469558) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 99517413499013) (lf 918826693899681832) (lf 945847186716180518) (lf 99517413499013)) (node (lf 1728707) (lf 9150296715071022415900) (lf 1728707) (lf 1728707)) (node (lf 1826911) (lf 738678858970333196) (lf 1826911) (lf 1826911)) (node (lf 3522841) (lf 1125976880844013580) (lf 3522841) (lf 3522841)))) (node (node (node (lf 112711552868493) (lf 3391821) (lf 1098956382189010958) (lf 112711552868493)) (node (lf 1450033) (lf 954873083104755784) (lf 7748524331441874059332) (lf 1450033)) (node (lf 130306155323589) (lf 9298059819944828796958) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114456239) (lf 1157554856941944858) (lf 17114456239) (lf 17114456239))) (node (node (lf 679963) (lf 3473789) (lf 1098987168514752532) (lf 679963)) (node (lf 8120639541) (lf 5829873768000938803216) (lf 8120639541) (lf 8120639541)) (node (lf 133605361377491) (lf 8855419034664868462636) (lf 133605361377491) (lf 133605361377491)) (node (lf 140204310421687) (lf 108862456250418) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 85835946946058649289785356) (lf 756694358065217564) (lf 8707809043382299934746) (lf 85835946946058649289785356)) (node (lf 4228309023) (lf 7600761203478323494936) (lf 4228309023) (lf 4228309023)) (node (lf 14564384921) (lf 9372026965513663807564) (lf 14564384921) (lf 14564384921)) (node (lf 17114816759) (lf 74770146295816) (lf 17114816759) (lf 17114816759))) (node (node (lf 22542605918217) (lf 918828892922937388) (lf 7748524314949199642662) (lf 22542605918217)) (node (lf 1630279) (lf 7600896313666168111132) (lf 1630279) (lf 1630279)) (node (lf 17114587351) (lf 1157554856002420748) (lf 17114587351) (lf 17114587351)) (node (lf 3260709) (lf 9002749775282748817420) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 40133852274697) (lf 3506477) (lf 1107962482066341900) (lf 40133852274697)) (node (lf 6789194545579406164104) (lf 1080959579020197934) (lf 945863679390810154) (lf 6789194545579406164104)) (node (lf 119310502125765) (lf 9372026939125384740892) (lf 119310502125765) (lf 119310502125765)) (node (lf 1826977) (lf 84671052595220) (lf 1826977) (lf 1826977))) (node (node (lf 96216999387275) (lf 3440987) (lf 90162772344852) (lf 96216999387275)) (node (lf 16174686353) (lf 963883580894396494) (lf 9076743951245441122378) (lf 16174686353)) (node (lf 114912858300559) (lf 7379517376979811090472) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846332147) (lf 1157540563961659428) (lf 16846332147) (lf 16846332147))) (node (node (lf 14362787998) (lf 819744752043212816) (lf 7453223280784909303834) (lf 14362787998)) (node (lf 34638576050203) (lf 8043492064049366286352) (lf 34638576050203) (lf 34638576050203)) (node (lf 134704738771141) (lf 7822338320538517733428) (lf 134704738771141) (lf 134704738771141)) (node (lf 9445854497302812229816) (lf 909835981346619425) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14966579355) (lf 878296495940796446) (lf 945846087204552740) (lf 14966579355)) (node (lf 499769) (lf 7527046284777389129752) (lf 499769) (lf 499769)) (node (lf 67626072629275) (lf 141298384551969) (lf 67626072629275) (lf 67626072629275)) (node (lf 3449251) (lf 909801896485994504) (lf 3449251) (lf 3449251)))) (node (node (node (lf 900812294115631236) (lf 3350935) (lf 945833992576466958) (lf 900812294115631236)) (node (lf 90673421238059478307602444) (lf 1135006073083625524) (lf 1108019656671526954) (lf 90673421238059478307602444)) (node (lf 181424653697099) (lf 8043555122140730982430) (lf 181424653697099) (lf 181424653697099)) (node (lf 16174882985) (lf 115454224113684) (lf 16174882985) (lf 16174882985))) (node (node (lf 26939175854093) (lf 3375473) (lf 1125991174495322132) (lf 26939175854093)) (node (lf 134702859460773) (lf 981902377450422358) (lf 134702859460773) (lf 134702859460773)) (node (lf 5436465229) (lf 8855247897879028072492) (lf 5436465229) (lf 5436465229)) (node (lf 134706483601589) (lf 891803996489564198) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 50029859676187) (lf 734173610880778264) (lf 882790193923702810) (lf 50029859676187)) (node (lf 1548349) (lf 7527055287578597376016) (lf 1548349) (lf 1548349)) (node (lf 135804250415303) (lf 9372026953419035902006) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144052860663513274) (lf 1157554860700041298) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 1319057) (lf 1080953531370700830) (lf 8707755005684329529380) (lf 1319057)) (node (lf 1548449) (lf 9372080980121890029592) (lf 1548449) (lf 1548449)) (node (lf 1126021967331803290) (lf 1157540562082611208) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3293455) (lf 9076437672385918910476) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1207006484530069517) (lf 3293511) (lf 7748380186566983991310) (lf 1207006484530069517)) (node (lf 34637770743847) (lf 927843788759089210) (lf 1098989367538040882) (lf 34637770743847)) (node (lf 59928551710733) (lf 8855256897381701435422) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104396091597) (lf 882794047985975322) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 114908697043081) (lf 3449251) (lf 135247849472020) (lf 114908697043081)) (node (lf 16577405111) (lf 1144052854756982908) (lf 16577405111) (lf 16577405111)) (node (lf 14027432081) (lf 8855337969871575646252) (lf 14027432081) (lf 14027432081)) (node (lf 8523800663) (lf 108862456250410) (lf 8523800663) (lf 8523800663))) (node (node (lf 120409073901723) (lf 954852741401444376) (lf 7748515301152875118618) (lf 120409073901723)) (node (lf 12685058205) (lf 7822338300747308433424) (lf 12685058205) (lf 12685058205)) (node (lf 5973401673) (lf 9372080998813587701818) (lf 5973401673) (lf 5973401673)) (node (lf 139105067180221) (lf 630578717441228808) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 810740302977712260) (lf 981877088682983464) (lf 891803990382493734) (lf 810740302977712260)) (node (lf 178125984563269) (lf 6641602571436743295004) (lf 178125984563269) (lf 178125984563269)) (node (lf 6376087583) (lf 88520081621004) (lf 6376087583) (lf 6376087583)) (node (lf 3473693) (lf 693631311784656908) (lf 3473693) (lf 3473693)))) (node (node (node (lf 112711552966797) (lf 3539277) (lf 8707754993589701623822) (lf 112711552966797)) (node (lf 7583703087) (lf 1117002669690388552) (lf 8707809066472044118084) (lf 7583703087)) (node (lf 1062963875027697860) (lf 9150512888952648220702) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 139654084542638) (lf 1157562553523453978) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 5704458261) (lf 3383707) (lf 1062960569982205972) (lf 5704458261)) (node (lf 94300641405253634983526424) (lf 7379400270195359711248) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1089990970954113218) (lf 9372026947921477763116) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1144050661371822262) (lf 141301337702450) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 85837127663781805736230924) (lf 819744752848519196) (lf 9076861018447473901594) (lf 85837127663781805736230924)) (node (lf 8523341855) (lf 6346391613663047041048) (lf 8523341855) (lf 8523341855)) (node (lf 16711885001) (lf 9372026966613175435342) (lf 16711885001) (lf 16711885001)) (node (lf 17114783967) (lf 1098953083653881864) (lf 17114783967) (lf 17114783967))) (node (node (lf 10920724719606218145800) (lf 963864889196724268) (lf 7748542329347709157414) (lf 10920724719606218145800)) (node (lf 5839118407) (lf 9297996768450533867548) (lf 5839118407) (lf 5839118407)) (node (lf 17114587295) (lf 1157562552583929868) (lf 17114587295) (lf 17114587295)) (node (lf 3211559) (lf 7453232280287582666764) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p41960 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5fc9d6856f175e217c9dc4dc18f1e1e4c6a08623079a0f1c17e93c3026e2eba3cfc78f0f26350469d85670f22350c35687951a7e32843278d390ca2333468b878507960f0438788dd0f3e1f146e093a71b862d1c14586d11a664e8412c4dc18f1e1e4c6a08d3b0ace1e446a186ad0f0a1c3c46e879f0f8a1e5469f8ca10c9e34e43288ccd1a2e189c9dd8d3308661222699c05300ee2d1c0db8d329943345c3c787931a821e5469f87911a861e146e093bb277a230c3cf88dd2786328469d86ad0ace1c3a650c78f0f26350468b8dc1278610ac3ca8d3f27764ef4461879f100a3cbc9e0856f175e00e4650863903fd216e1f0884f10b54f0e17d82fd194200e45d753c19a2e3704219878f0f2a34fc9dd93bd11861e7c46e87931a821e1431193bf8e1e1aac29553bd8f1e1e5469f87850d0d4eee144828b194200dc5a353b98c460f341e38136a75f345c3c787951a7e1e446a183e51a72193c2198dc0a75b04e468b878f0f2635043ca8d3f0f22350c3c286270c460f341e0852b030a1aac5f9870f275a05bc46e86510c9e1e7c6668d390f8a122403b8b47051634ce26880d09a2f1e3c3c98d410f2a1e4431186671a2e4ebc2b3856b1a7634cc1f28522a76f1f3c09453b58516134434653b1869a1d629d7cd170f2a1e4433386690f1e0f341e093af27624ece5f9807f03114ec6326878f0f2635043ca8d3f0f22350c3c28623079a0f1c2ea83530eb24eb447883a505f60bf43ce8ca1175e230409b868d0072133469953af8f1e1e4c6a087911a86188c35586ad0a4a34ea9d6c3530baa1c3c3ac93ab91b64ea647988f0a74f189c1e683cb00ee03b268bcd170fe14bd678183e28fe31e4c3ca86448f2f1e5c3f881ce9e07216497781ce9a631fe442bc8a510ad1fee3fd92f507c5345e3ca87910cd21e3c3c98d411a86295c52c83c707820ee49d286330d4e4c6c68b86af1e0634c29d2c6a10c651f5e3d287d6a7470a2434653a183a219129cfc7930f2a190a698c3371a614e760a28f558e4e39fa781cf551dd60c94781539b8d5e4e5e75393971c954e667748df704623a8a9cbc2ad1e054e5612a8ccca727012c0b553918f2a1e44333538f9e7e03e4780538d83360592473c7950f1e19e23d4c7fd11ce1ea29c5c54d08154e26025800aa70f0adc0e753858f1e17ec3155383870a056c0d653818b9217649bb534fa6964d3a9bfc29503a2087a9bec78b0ac2176430b537b875e1c349bcd33d1089102e1e9840aa6c3136c9b05377a67605fa9bac78f0cf54dce26a800b268e0f4421c5371877218740d6415582aa002a9b7c04701094cce30b93330a2d4dae30b936b0ee14db630b930d26d74cac453535d83764d7247ec8fd11fe23ba9b4c1bb06b20e041e75367a6a616ea95ac3c307664ad29b2c69f0c654d8e1468254a6c30f9421c535f808e002a9aec5ef0c554d6e2bc8524883f0f4426a85ef083e18ac222857907e937ae6f38deb079d38961f284809c47389471183cea6b3111425d535790860eba9aac4b30c55107e26a841f0c554d4e27c84fb0d4e16fa9a8c44509094d3e0f9821ea69b0f441f9532da65a0eba9a5c1c10386087a9a4c69d0dfd107e20f84baa68f0f4c0055345808e02029a1c6a30df94d062b0933aa67f1e94459533d8f3e237299dc6170fb623cc4545339a62e05da99bc8f310354cd60dd807f030d4cce45488f3111122be3d188af0c2d4cc630c84ba903f174432a823f08d2207c43ec8b110f94cbe1d7930d265b2104995c8ff11f94ca622285baa38f473c2cd91c6a64f23cc4175325864e4832991c29506ba07446ebcdd91bae0f3a990c29506ba07441274ead9d5a3abc1e7531f82fe0aec3ee883191be20c298ec6a30c654c6e0e8835d05854c661ae8295079d4c5e3f083af0f462122713ce271c520f3a76ccedb1db20f3a759c77b0cf53ac67588eb3079d4c561c083349c5f38b471783cea59f10fc96782268f7b1ef4474886c8eeb1e1c2f18774a6271ddc382483991fe20e2988c43d08c910161e98404a61f1e1c2f38774a61b1e1c3ba530b91e61f6a984c78d0d164c1e1d788c5118e211a982c7890f1a1962449c8ff11254c0e47f8880a603203445ac8e711694bfe9678440a5fb20343cb88b50cb9217e313800b002200342444811914a217a3ccc79910214bee1308228a5f3011496e479b8f36205a97bc81707be4bd63cd8858a5c3110c962d2cf04514ade95b86a3258a4b82979c8e90f794bc62a6811ea56f4bc43c8878f25e61cf435392b6a5e74bc497985b1256d4bce1dc87910f1e18741e085bb0d4e0cd439f52f18c6e3c1a437c8d510dd4b869708e7301ea3bfa970c0f925c14bbe3cd87faa5db0f5400a847307e94bae3ca879107960f04024801508e6199c1288088a5d308cc973c1cf25cb4b6440652e38a0e0f8a970c0f71cb94b7e2108642a56f03e495b52dd802a002a962c7930f1e4b1296dc10b1c954b6647387f08f63239c3d8482b917a20aa96bc0d325ab011405a52d390e6110a968d2c907bd4b3e40a8873914a21ca966c44125970f8c964c86b109f239c42752c78f261e3c2a586fca58b153c37e52c382de0182960c04500154afe22d83e290bb23a442e48119022089a95ec8d510214aee11b845f19c94ae62a684fe8fff23a43ff52b781ea39ca95ac1c304e94ace26682890d15) (ReplayFast.packedGroup 6 0x1abc40c93969e634f5479853df983e175408393cd1a7604a29d9c845075d4b6e1e68045276538363ca878f15ae2b6496d800b0f2a1e443c783cd07960ee402280471c1a09d49b88d111926023c5b3806700ca08fc3378ced1dd24f7c76752db8f2a1e4c1e583c70026003410f86449c3714ac1658d8525b634a2706c7910f1e1e546ca861d07820ee402280470092383495b83390b7e386c6ae87271b194f7e3ca878f07960ee4046826104ea34429bcd379075d4dd63ca9374a63f06d409680d10f8b1f4446f87c48f4706d447187a3263d4ebe2cf8d8c911f1e8c44747e5a7be014c3ca878f15ae2b641e683c10772002c022804700924ebc9b88c1f19264f8c9f3879f022636242f293e50f221e3c3ca8d9506a617540d9878507820ee40be87d90fc21e9c3d187e511f206543aa83710e420ce46ae53e78f221e3c3ca8d9506a617540d987850c3a0ddc9f3817d0fb21f843d387a30fca23e40ca87550bbe1c842df8d8ca7cf1e3c3ca83c107724f92419c8ff10654f9609e83351ab94f8e3c787950f2236543c98d93078e0f049f0c6ab0d5e0b1469453df8c460f341e3800d026d4ebe1e683c1275d4f763ca878f0c4e0f341e583c109021124026804f088e3634074818726e235fc5b38c1f1926024409f8e08a7b70bf4385812d27b3238c9ebc8b10fa94f566e184131e314f4e026800aa7a31e543c782710cf54f3e0e0800aa79b0d4c0bf53b18d5e4ec29e5d3c7114d1f1e3e888df11551e863d087c6a7931e9445153c791fe1f929e2c15d00154f0e050800aa783185c45387a70fca06529dec06900154eee3c8878f1b0e189c3118f1507b6359421c8f2f16c618e476753b9825a34ec0bf48d191d223429dbc20703bd4e863c9878f27414ece0239370a75b1e4c3c783c707720b9c34e93a18aae1bf26bbc7930f2218bc3654ced8f2a1e443c78ced1aee36520efc1c103bd3cee78d845b1e7535de3298d0499db1e543c78cec9a431e543c9864a99db193c32a8cfe999b1e543c986270c4610e4321423f847e4e443c787951aee1e446be8d210ca23334676531f8faa04a296dc6af25b537060fa87f09a434e44780823f1d461e3c6d08d21055a39126d0c3c707820b026bdc43307e131ee1f18bbb9a6207325b1c7950f26084c3224a998f4a1f2a417c3cb047e1e3c9c887911afa1e546bb83c104b233b43289398903b0034005423f8fe21e4c3ca823f0c8520663c987910c461b2c36886a10a4508fe6e08053038a1e3c3c88d7d0f2a35dc40c801b006e2d8c0db828b09a203443e1879d1036207469081d119da19441a8823e903b1e3c40c8039177600dc5b187931af61e446be86af105d20666e080130f1e2a6454b87931af61e446be83cd078220643578d2103a22074605d35f0309207631383cd0796022c044804501d520666e0801300a607143c9878f1af61e446be86270c460f341e583c7275a2d8c07580451032302c04485d506a6074469082f7103a041c9d0481d83664c7a40cc62707960f34075808d1b82014c0e293910f1e1e446be87951aee1e141e0807319da0a1432883511b4208fc40c881d0f4e1e843f288f7030a1d6409c86010326066c63d53ad9b82004c1e683c101764eb40e8808b010a4ebe0238184a75b1e3c31183cd078e34849d0882f8f1e370400983cd078220bc0838c0b030a011c3c78a99152e002a417c7930f1e35ec2b782f70f2235f41a681b7038a0aec417879d276d4e9e31383cd079600dc0764dc18f1e1e4c3ca83cd078206246058dc10c894e8609b8bba9b831e3c6e08d2127221e446be87951aee189c1e683cb03a2075410c8ced01da05b45b153958f2a1e4c10486449b834e443c9878f1af61e446be8795078e0ee415386af272a3d3c3658f010d3a19147a882091b823b3a9cac3c127220f2c3c787951aee1e446be865104aa33b26e0c2e705a61e7a68bc7910f2a345c3374d4387be34fe69881ca9a771f6c47987ce9a731e844624d3380ca002a68bc3cb0782093a666c3cb078209420b6c16d0456194402a808b1bed2fce3ca87930c8a00e43214baf91c221964638864968f004c005480b8f4a202a3cfd39f1a2e1e3c3c98d410f2a34fc3c88d43175e34e4327879f1a761ab46e08f4e94b31e4c3c883c707821b441fa801705811e7e313879f003633341ec878f0f2a34fc5d78d3909921e446a1864f0ba2295c52c8785079a0f2c5f9805308d221dc3ce88c10d1a0a2c5a392f901d52fce3c78baf1a721e7c00d8627079a0f2c0768bf3168d33363cf801b0c46189c21c83cd078e04dc291854d02392ebe5d78d17199a3d3c6998d170f261e446e0c6c90d424e3a699cd17175e33347a7878f14ae296431183e5274a148a666c78f0f2635043c88d430c461aac3568d3b07ca14aa650c04900152ebe68b878f0f2a34fc3c88d4314ae29643138651199a2ebc23f8489009201f40054baf8f1e1e5469f87911a8619446668dc10f3e006c3c98d410f0a188c1e683c707820f641f28d3b0d5a159c2e6870f11b61e744448517026e2ebc08493b297e71e3c3ca8d3f0f22350c3278d1707960f046fb80592729217e027800a8f3f345c3c787931a821e5469f87911a86295c52c8627194219443278ccd1a7237043cf93af08fe1224024805300ee01fc5a38bf3036e0a2c2ea83531a661f0c3ce87db02fa)) (q (ReplayFast.packedGroup 6 0x74440c4c1f87960f0468b825897d71f6c1e083cb00a21e543c882550cce2f8e22388e6977b1e3c5f587910f1e344c687939d1a151f6e31383cd07960f043ed804b01d206245de823f27222cf63c783cb078237dc12a8b0997c62c2402d8b3c97c7015c02c8be2977b013c31380010f2a1e4c11d8e250c8508ee313848107a610841f940c38f2a1e3c1e683c10476030c0c48c1e96cf19bc6768df695b339bc22f8dd2911306cc44448f18ace06cc17e8109111304b469d817a9087024470c481f849e19a23cec3530baa1d549d5870a8c9713c4291442387820f2c12787950f2208fc3378ced2731030e3c8878f0f2a36542ea80c30f3a0f1c21187850f26364c478864b0c9a4ec469483c106a61d6435582ca8c97108c11d87950f1e0f2c1e383c10772096467f864b103e375c1198de0903f192c3c7879504760f041e5842304b233fc11b82391d0d192e3c7879504760f041e5842304b24e6467f4423903e4e443ca878f0f2236543c98d9306a6030c3ce88f10baa1e1440f864d0eb21ab46c2864b0846003c11d8ad715b20f949ee800a903f192c211800f01861e7444487910f1e1e546ca85d504762b5c3c98d930c4e0f2c1e0881f09120f641f28d850d5a159c28b8109177a00e412a81dc903f1e543c787911b2a1e4c6c983c707824f84061879d047e23c43c8878f0f2a36541a985d504761e141e583c10eb2095467647db8c9a189c1e583c1009e09542428ced047d192e21182191a41108e061879d0fb61e443c787951b2a17540d9823b0f26364c31383cd079603b45b388430d561abc694881f279a015467f81d11a421e3c3ca80c30f3a192c2118d84903f1e543c7864b1b0a189c1e583cd047603b45b388770f2236542ea8623078e207c09b852b177a0f641f2823f00ae132c649846890871e543c780c30f3a192c6c288f10fb61e446ca83530baa1e143ac864d1086108c40f4c9399da36a40e8801d194d207e3c78795079a0f1c3118137177a041c6948627079608ec0768b671ac6348440f81d100aa33fa421c78f0f2a189c1e583cd047603b45b387911b2a17540d993cd00ae20bc24483e51ac61e3c3ca862707960f3411d80ed16ce188c1e381371b5e007c5de464b8f1e1e5431383cb079a08ec0768b6711e222243ed87911b2a0d4c2ea81b30f26364c3c286ad0ace1d64326864b279a145c02b83d9091220ba325c7950f1e188c1e683c70212192a40fc78f0f2a189c1e583cd047603b45b38623078e36a400f864b826e2ef2211d3950f1e1e5431383cb079a08ec0768b6701861e7443b87db0f2236541a985d50366187421183d907ca08fc02b84cb02fa37742328139256e10ec6ff85bf275d108e9ca86270c4610e431183cd078e04dc291852b0a9a4eb408e40c38f221e3c3ca8d9506a606cc11d87931b261e143138623079a0f2c3e788db018634a42118bbd0ade0bf40958129003604240768d8516ce007400f8ca71ac6192c0e281d119fe01549df828307b20f9411f84cb103d192e3c283c70782324a211c23b0f1e1e4c3ca8627079a0f2c2118b6701da00cc01a864a88471e3c3c987951b26386c6c480c31a524ee421182fb1b1a329a211c78f0f2a030c6948e1b1b12210c0d987910f1e1e546ca83530f0a236c3c98d930ac24ee41d788a90c460f341e383c1026e3634211800f19270b2c355870e88470f341e38623026e02ec3c7879515ae2b6401f800b0f1e1e4c3ca8d930ac21e446ca85d5036608ec3c286270c3a357464985e506f6185c68884cb098a20bc6bf93dd015a111c21184ba9abb1e543c7861d079a043c3cf836d06ea357468880a9270536361e683c70c4604dc00d878f0f261e546c9856111521f0c3c88d950baa06cc56b8ad90f0a00e40188d63099e185c9be80cf0bca36340468c93278a4dc270dc78f0f2a210c3c88d9506a606cc3c98d930f0a04440898c930f3e0bc41bb83af0f1e1e540618d290f26188c1e683c7026e386c9dc8b670066192a9dcc23b0f2a1e3c1438283194e4c8467f4e1b8f2a1e3c01a803916ce0a1c65340c390861f9c3e787910f1e1e546ca8353036608ec3c98d930f0a189c1e683cb05ee1f945de8e1b0c0615846c481110226324c3cf8377075e066404680e916ce030c3ca878f073202fc0cc81111925030e3c787950f26364c70d856b1ac615846c486030f9e1f945de82f710861f9c3c88d9506a606cc11d87850222044c649879f06ee0ebc0cc82870186329c01c8da89c371e3c3ca87931b260bdc3c88d950d5e236c3c2870e8fcb0bdc0d9856f020e04a211dc7910f1e1e546ca87931b26014c3f28bbd036a15bc17e823b1a524f7c1e683c1030a1e3c3ca8e1b15ae2b649af4f55827e3d5211dc7950f2608ec322480783f21f4c4638806a72f06d49dc423b8f1e1e549cb87e5078e0f0416081c503a233fc11d8116a6931e4c3c793489c1b1e4c3c8851d10371a84364423b8f221e3c3ca8d9506a2386c9cb8c931c1a1e4c6c987e5177a0bf40da805315ae2b643c283c1077207b4688837b04f20ebc421879d103608ec1108d5d26be0cd29eac3af025621143e8c8df0fa1386e3c787950fca2ef41e383c10026005470d82c11031386e3c8878f0f2a36543c98d930c460f1c1e08e1aa72f4b6c3ca878f15ae1e446ca8ad90f26364c1e383c10016004c00a82c11a52) (q (ReplayFast.packedGroup 6 0x3ac5b48069026e06245df8c2100d604246c3939f26c235f402b8b6726ea4e449b1406b9b9e36bc05e8e0280d323143c8878f15be2b841e6861d077201a464b81ad00d64d7a03dc4730092020a034c7910f1e01a461080530c4e0f2c1e688c501d62da43c98d970186188c30e83c7026e2efc035807b07b21f2c6b28843003a32a446e8e031c7a02446c08639097638a49ca92ea908723143c787910c4e0f2c1e680eb16d201a4610807b0c46030c3c98d9700a60f1c09b8bbf07b21f2c6b2806b0f2a36bc46e86448f9715bc268828b036e007c068841d0f962134434407b8f1e1e441e683c70c4604dc5df80510c4e10e42958d651b0e007c0848dae80d701443c8878f0c4e188c00a801308722f6c7988d6480d301443c8878f15be2b84311807b192e01a4035800a80f701443c8878f15be2b841e686230c3a0ee40d6935f00d7005403d80790a56324c68240698f1e1e4431383cb079a23140758b6901861e5430e804900d201ac25d8d050cde35f46c0865310852fae3c8878f15be2b841e683c11815237602887910f1e0f1c1e08c210212041c6c38d2b07ca0b2c0e8808a918b1e443c787931b2e4e7c609939f17d610cc46e878f0f22329c46288c711c21e4c6cb87851b8232a401c8219177e15bc5ed870e994f030c3c2868a99271e3c3c88d7d01861e5411586530cde4eea5f9c1090b9e4e5a46ec01b00a21e443c787931b2e030c1e686270c460f2c308860d09a213245b48d7d01d200dc01a807700ea014c6548bbf1a0a308417d834f272e042446e4beb81861e443c78289051632a401b8b6897c701443c8878f0c460f6428888dc97b701443c8878f0f26365c31183c707820b2c2958a599a561ac46c348dd8a56361a3eac8c90e8322c43e4459585161344066459191c622c43ea812b836a04aa028c6ab0f221e3c3c98d970f0a0f341e08051003616440c48c21036616545df82fd0ade2f6a2cacbf300a11646028939f00361e443c780c30f0a014c2c88bbf006a2da40db828b09a203443a087c88b231e443c787931b2e15bc17e8051003606d43558be280a31aac3c8878f0f26365c3c283cd0c4e188c1e383c1026e2efc9cf88810b22206421c80510b2a004c16045958f1e1e445df8adf15c20f3431183c126be061461081091b0e148c2a6800b25b604622c8c7910f1e1e4c6cb83cd078e188c09b8bbf0ade0bf435587850e1e238c45887d5036a04ac9cf88dd11be22ac46d88f310ee2b8431383cb07820f647068a5917d60f946be8591031203b46108b690fca007402b8d2b19524c845b34591818613243c8878f15be2b843c283cd0c3a0f04029935f030a30842e9861708ca10ec2dd8d910b2216547394beb8f221e3c570939f14b21e1435583cd078e188c09b8bbf0f26365c44083c11b0e0fd40848c21031201ac5f54a5987ce0fa452c4c4580ce002a60ec5c52621304e17d82fd195200e45df4be38f0a2f6e38788e311621f540954bbd8f221e3c584cadf15c2002a3a0c8b111921a2a11dc5d5279a1f843ac40518e8208ec02883d30f2a1e443c78627079a0f2c1e08189177a08fc3378b67161203a4076819b17b62f8c0054bdb8f1e2c24008802b17b630062a68118977b2fac5de4b678f2a1e445b3823e97d71e4c3c883c707822f8c00583eb002e0b043684be3878e0f040e082c11aed2f6e6768f3f1c8a1e3c31185231e2a1424609805b19e92ef63138be309111d0602883d307960f0412781c10e8122060da82fd0ade04a49ec870e905f17541a9875902f61f8647c87db91621f823d3c69d0c651d0600581d7002e206211dc23b07820ee419a46bf8d7e3074600814b17b51afe6498c6d027e356a24ac3d30c6508ee1e083cd030e01441e987930f221e3c313861d079608ec3a085bd0fb61a8453784950d96002c00781d70d7e03b459e47418f221e3c34f873e8d7f189c5f18e0d091112561e083cb049e030c3c8878f1abe33643288be3273108ee11d87910f1e1a7c3a0423b87820f340c383d30f1e189c1e583b917d61f6c6ad8a6f092a03a49b88b5118da04fc6e98e0900aa015c05e8091011e31144178db31a9e2ef41278275001e4edc254823b0d7e18ca24ac78f0fb6356c1e083cd030e2fac02884951cfe1e9c7378599183e39ca3d3c3d30956114a2c9c3e509111256046878f0f22357c1a985d51ab61aac1fb80c30f0a307c6538f4d0eaa166c2c988ef1e7a1e9c25588811a9e130c24a4ca78b3a37cc0b78e42983f0f4c35092b88fb7329c3ed832706523b6a5f5c7910f1e308460e8c010e4e329c3edcef106463c2a028c6ab079a0f2c1e087db030e01440268beb04aa307c1e083b9066a013467f8d0b011a1e443c780ab015a2ef467d8c2117b630746008727029639fa685c7910f1e1d0a67fc7910f1e18742df85bb0d4e1cfa67dc3c107720cd432687910f1e33fc3a18cfa99ff06cc3c8878f0f0a357c6ad8c6d0baa0d4c3ac85df06f604fc47d81970f4b1e943f74cfb8f1e324c653ce591cfe0c9472e4beb80a21f6c5f54c458f221e3c6828c4519f63d5466c4beb809a0f041e681870c4e2f8c2428b3d0142239a5f1c7950f2219a2028c3c1079a1f6c0c38627079603a45f5805117c62cf63ca8791047e19bc6768b3c8d1b4c1c3464c93828a04f46464c1f87a61e543c98645080e10843138481183e) (ReplayFast.packedGroup 6 0x33660dd8cd880f301e46874ced8bde33b2649c791192533d63c88cf49a0b06fc6824ca7837e329a03dc01500f50fce00b83f280d30f540344e0386ae4d8a3c2c34d0f0916560db859494b3172452c4dff8f1a4ed26fcc57926c137ce0dc93829bbb0c249bf4dd389b638926e7c309263503b60df80ec81cf06fc07340e5837e0392075c1bf01d506160dd818487e30f441f840e9837e03a20c1c1bb0305061e0dd8186889f0f5422743ef87a20fba1fac3d107e913ee1eb84fa89f30f5c27c4dc18f1a4aca1f6c3d107d910261e98408880f0f4c20344fd87ae13f2225c3d50895114e1ea8452826f06f409b41ef838607ba226c3d5089911461ea84508ed71e443b541f1838607c20f9c1c303e51c7e3c9871e83bb07040ee41d9838207620edc1c103b507860e081e0835b06e40d647838f1e1e0a3b4c7910ed11d9e3c887668ecb1e443b247638f221d8a67dc1bf19f52f6e1e88bda9b670d8c99a484583fe0ebc422880591be20126d7c7490e8936a6341848b0cf9212e1d78617267e212a6cbc0f9231521061d7832d107221026cac841075d364e1d7884d109536460cd80b29b1b12dc2054d89808a034c04246598e861d2432c86830cf535260258d48999b116c1ef4b6396c633326c3c8bf104323fc41044ff87ae13fa37cc1170df204626c2c6391e691f263c8878f0f91360622a843e9aff066c9c94d7d801a4d7a6bdc7910f1e16dc351873c9aef141c1f041c9855e07223dfc8a50f7d225e44388c7112d35be2d984529acb1e443c785b10e79235e45e88d691d722f44754d6381f23c1a6afc3c107724adc19c4d3d8466089a686cd0d18161e443cf8d0d0e4a34f26aec7950f22030c6c587251aa9353e22a866691db122c12d867e902f066c08f472d902e1cb441f88ec9a9700dc0594d49833602e269fc48b088534be76682d31dfd34363c8879f1a5a1c8c6974c0b8e521c9c0284bf58f2208fc6a587231a8d0f366ee82371d9d05b621d83c1079a061c6058627090a1e543c8861d07720ce42df8d5f1a1a34fc56c8b4917ea35240b68d4a95b310ec56c859f16b934fe3ca87911a7d34366af8627087612143c882211aba34343928d4e9abf10ec30e85bf0f22357c56c8b5d0b3e34aa6afc43b0c3a16fc31384851ab6353a6aec43b15b20ca45ae4d5b99a21ca46724d4f887618742df8627090a37fc73f8f53257608dc668814b187134fe6aa8bf91ab205b45a64ad995b239da695ccd50e4a33e25aecdff08be3d4a59fd2ff044d2c5e59f8b5d012a2c5a694cd711ade19446724d2188fa199a68bc1b302120be40964d13803e0a0c02a931e9a231aec3194d0f86c60622685c78d2745341614b80e899ff17dc2ac4cfb89ca0a7c0754cf586ce1da2676c4d326b1336600681829953136c315468b8f1a1a2a653c4e301d1324e363876698431e4418686c30e3d06260dd818898270a5c12a4beb86a61d5a5edc0111af52efe30d8484977b15cc2fa84d50c552d9e31d863d007d2c261ed84c708d12b8630b93cb033129660d98345028a05ea3f7c1950b464f243f748dd8ac604a23f8c1b700ae174c0bf47c783660d3c02a817e8f0b1e242e686b30eb1108e15782b721a90fa617e856f0c2e1f1c094406980921132028c0510f1e1e441f48069008a2c221f4c3e9001a004c46e405187d201443c8878f07960f043c28423001e093c5ed8d051d4e37e41188eea8847189c1f48423090201a40268bbc8f931a8c39f442380d21e143c8878f15be2b841e683cb078235f43e482551a0a2d9c211805b001e30849c481868f931e443c2879507960f04337824f04321fc23c2c7910f1e0f3431383cb078203b45b4878514b21f2412a4a598f1e1e446be8d0500b22d9a3e4d3910f0b189c1f4806909021e1425588e68f0b33341f4c069011a1e443c780c30f2a1e4c3c283cd0c4e188c1e583c70782210c1f48bbd008a012c0268187184206cc5f580ed16d20a2c2688c0b0c9a4ed446488b10f92033c2ca80571afa296409b8bbf003e04246b293611b0d302e31383cb078209542428b3c97d710cc3214a5980d20fa45de80451b9e014472587910f1e012c1e083cd030e308442187931b2e189c31183cb078e03b409b8daf16d22efc00e801f00ae01546548d651afa34149b0932114b10fa602887910f1e1e4c6cb83cd0c4e188c1e583c70782004400a8017031203b4165813718422da46958bbf020e392c6d786b1003e361c1f48d6497c7005c005406b9a7e0f82034c06b00d24e7c215842111bb01443c8878f079a188c1e383c1059604dc5ed852b1a562efc725810b1b0d210e210939e80d701a43c8878f0f261e541e68627079601ac5b480eb0856190a035c06900d610ac035800f01761f2e10c803e80d701a402887910f1e1e4c6cb8623078e0f04035805300261f2c6b288431c9610842958d870d620b1469548c58d4a4b1a421c7910f1e014c3e58d65079a0f1c3118137177e01a40288beb184204246c384210a551f2e3c78791079a0f1c3118137177e01443c98d970186007c3e58dc317c636ba035c78f0f220f341e38623026e2efc0e28051078206240358c210212041c6c38d2b0a56210c02a8d0503a21fc2421c3d90f221e3c3c98d9701860f1c1dc8da90f9600746b28ca907ca4c8c5b340698f221e3c1e686270c460f2c1e383c1118a)))) (q (q (ReplayFast.packedGroup 6 0x235c3838644a7df122c77f44ef846639dc27753eb8566115422f863527de070c1e893eaa7df10841f8801501f247ea9f5d3eb002a4d7c07b93ed81f2453a9f5c0f9202908d632d8657046a1d529f4c7bb10b14f9e1b792d9109e22d40e781cb07be196c1a082f304f6133498453e58f3608929f1c421080d4f6e0fb81caa6ff00449a64d879b0e09929bec23327b513be2778440a6bb1fb41d742b38c6e0aca99cd33d120547ee0798fc69b2f221c4544ccb885a10c45d4800726ba39943154cc988421022159c2b30f3d23fe31a918e91a3477c36f91fa8f3f18d466346db802a4d342b8862a8a0b15d438f42b38db6365c390823305661e7c203848b1992116c28292ce8f3f08cc66542b38f3e1a7c11987210842101c07b848b096e23fc3fc8815039e089411382b30542234247fc873087e115422f83f1002a03e47fd48d1862a12dc21082330e42096c99c81cf0fe61fe43fa88d110e622ac47f876d0ce21b9c3838642a67303e4159c34106de3adc75a905b23ce0cb412e82b310764d5a6a0c0f7225933f697282248f3f33f4203848b04661e7c6a092cf266b116c6644d4184661e7c3908cc90a0b08cc22d8da9087e2c9c3fa885310d6073c0e583e3116a0d0428385050cb619746e08d038eaa4ea44604cfd84661e7c665c40d164e332607c91dc8f3f10844218ba9080e102407b80070006122c25084b3269a0fc42b884550c564b3c0dd81b91caa0c540b146df855e073a36dc52f0da61b9436d86df0f3e331e07c91de97530f443194b2788b60f7c6d488528f3f14b420584b7091610242158427084a19346cb82330f3e4cd4113822504b62c9c5d4867b0d2e18ec681825107620eec1734ba98ef619c4173830717512c9e12d8b271a8218ec33d4b2786de1a7c338872f19920f0c1dd82e901d609446638ccb164e09fc1a3937e99931c7c3228cc9052a087a3cfc52d0816122c99a82330a5a102c25b84b308120f4c326879f0c6633f499c83b1076a1dec1288a0aa67306b496dc2e7060a046267ec40b096e12cc52b9339023d1e7e1198227062a12cc213842507a6193431980070f3e33f49ae937d14164b6c39f537d8f1e4df29aec74702d21e3c9f04cfda75a4f8c9ae8cfd0c554f8e3a3816903764e123cfc0070f3e295c9be816927c306ec315537da6ba4e1467ec1b902c52ea61b782e707860eec1748301060a03ac1288cc117522ce467e8341036a09f49be53df88b64f761f184ed08814f6e6d7858708814f661308224a79b38643b94daf844e197418a8daea79710fc24584072793103466653c5859a07d40f853bf840e07629ddc1bd037204629dcd38127554ede07c9240a76b012c9d8c19b01614ebe69c868aa7030cc49c053ab8d3e1d1c3a2877b0eba0f3a9d1c2bd040a077a9cec8a910ca106a9c1c4df01d54e0619983cea5c7116c971537f836e4df62689308a6ef1cbc319537186ce06229b0c7790cf14d6646d93a90ea94d4e134933f840607ba99ad33510294ce63bd81aca66b21cc2778442a647117c98dc0bd00bd4c6607990a0a623116c1f184eb08814c1e119845f1b521fd40e752ff8f72205296ec04725b94be613881eea5d7116c7838da90916214c203840d07bd36a695e886f1156089421f865b04b636a296dc3650ed54aee0f981f104b607d495d52d184b607ca963c40d0916101a95dc22525734b940e552b3844a196c12d86830cf9235e33e867904b61db411286e711ae204a72ec7f9102a39727aac52d0816122c2778f4d9cee110a798c45b1e174b4421f4f078466116c77fce77087d39fe42988ab0cb939de435887525b239be3cd8e5d839639661128e3d83ea096c0f74e29808e00541e8800a9c4b0f449b24e1b87a6344a70cc8af120d38363a486830cad38266a48d7f04b60c541144d6f88aa117c22d8ffd002e0fd269fc23708be197268bc3d3161307045844d1383824d925f9c3d326bd2fae22f843e9613004c9af48ff8cb21a042c38d3e91e734e445447ef83621fba478c1b326ed23a60d9933891bf06cc9c048dd899e344a3cec7890f390fa60da83e8847706cc11d48d58f164f6a466c3d726a5231e2b48bf2917b173c478482f836620ba45bc04f1add22ce2b48d1691031e2c44048b1836a2372452c5cb161122863c48bea909b0c2498c470f8f161c3a386c78b0e191c263c5870882fb06cc0be417b836605ea0bbc1b302ed05e60d9817882ff06cc0bf47718f0e1dc23b9c7870ee51dbe3c3876e819706dc065470b8f161c2a3a9c7890ea503460db80d0819b06dc06646878f1a1a1a342c78d0d0904b60da812c824f06d40934129836a04a23aac7890ea91d663c487588eaf1e243ab46898f1a1a2241ec84d1079209642688248fc721343f148679162228241fc8b110cd1fb645887ec8f7720fc3dd47af907e1eba3dcc8a50f711eb645287ac910f231c443487b918e21ea411c8c71045225646f88949117237c445486391be218a44ec8f3113921de4798876907723cc41d489b91fe226a17fc8bd05fd22b645e88cc9157235445b47b591aa1ed23d5c8e90f55185e4598616915322b430b48a79156185a424c8a90c2d211e4538616875f21241d74835908e0eba17fc83505fd20de41b82fe9a1f0f4497c41938362064a0cac1b10329065e0d88196819f06dc067419983620662685c4cd1a15) (q (ReplayFast.packedGroup 6 0x141c70d80f923cd350643a879b10d622d482e84b7256608dc07b8ffd1a2e44b25afc1c108be116c7fe905d164f004c960448384b608d48f6825b250218dc241823489db144495f448384b6120c8f8845b23c613b421f848b162f101c33e840d0c7e2c9c293c22b046e0774009900089db0f4c0e0886b09da4004009800b01ea011c89944ed916a1ec411b865b00be1a0c05e8d6f1f25120e2419335252a10fc2458407084e386c2934483811a0f4c12d864d08764a546a0843f0882122c0498407085610942768013090513b60e08b170015120e073848309da2d7a58bc08d0cfa1a0431f869719f61de43bd81df03ba0d7412a806d008e06b458b4d4187a6350294ac86b109e4a52975c0f925c703cc85852c7846e017a94ace1b01f2477497191e69adf086421586469a83070422d8d6f0026002c0238d40a50308d41f991ed841207ba8c6c23726350fce11a801707a61b4c42193e3199210842fa83f307e215c4269862b037a0edc0dc83c505ce045a812d3e510e93d0e219937e811715349c5840909aa10249f7842727e5021e0458001010d19662a68cc8846b08d432c8f2987ae070c792c6a70c653af63a3873d06b61daa74ec00d008136a60f692ba91ff0c1c38f46e791fe020a159c4a1084a101a11ac659056608d41598ebd236a116c74e8e9f038618d48de83d326ca472c37382371fe636a421f84410916161c203840b084a109c9e48853257a3c9412d8229062a0534890804702d617e43154f2583de18fc33e4da990d6213c22d83e311a7144485346e78c6a46f422d8da910a6234c9e5845b10d621d445a879b0cba196c112868304b619ec0f9876d059a33341f1840d0d5a102429686e69d7b070c1598e251d7936062108d81080d3af674e8e9f0da618d48de8cc90842101c24584a109661b6c7f9823708be10fc43588b50cb61a0c32386430422141220bc40d03ea350a11acebd046a18d40f18f4304663ca4792927708b62c9c6d487f510a6073c0e583e3082e1acc97e4f4384664bac9228eff81e2439a11acebd0c6a08cc0f187211dfe3ca4792927708b63c1c6d48e77164e1fd44298441081a13040e781cb07c6176c0fa84170b8615944578647101a23e434188b504693bfe11981c307a64d9497592809d7b18d475e8eff24a20abc7a1930720493d0e1e881c301ea4b748b34eff84661084203848b1dfe115422f83f1002a3b2680c8ec181e23f3a75ec1c31c4a4a547a28f43199210842968407094212cc36d902d08be4fc23ccc7990fe9196631b865891ff0d8c12848f3a34e03c4852465991e6196447f4ccb8882161c6654daf81e24272479c63711e5332e27e850107c51fbe2ef87ee91e71964159919311e6332c8c64d9f8b6a13f2665c45b199610fc245938a999721ac42793c90a9a1022479c2b323263a0c74086a708422ea4001934d080e146425093548cb30acc119865908b618d431b8ccb1d823af46d48b270fea214c0e781cb07c6159420b8815101a21cc45a843f0882196c26085db0b8623cc6e044178aca0bcc22d8233044e08941a0836f27ce09ec4358845087e110420b85db0b86212a665c7210466116c66587f90fea215c43992bd11560f7c1f1843f0882089c112865b0982176c2e1827f0d1622fc44d814d0b45332e119845b039e072c6658815101a215c43988b507be0f8c220865d0cb6159408285c30d66370428a888f1191332e66586a704660894113845b164e103420384090916128429c843f10d622d49f38daf035e367c9f94ccb84660894113845b1d924f9c593886b19953b0e40a8eb990ae21cc1ef8ccba58e10fa32cc23305663ae49fb86a70cb21fe43fa8873257a22ac11386350c6e0c548f68ec31d7e2ea49be800308aa0fd41f88519085a332a32cc6370cb13b36323864306221c7a665d3f31d9919661598eb927ee1964468c63523d9196635383d70466193431980070cb222ec3cd82270c6a0c548ef8323225e16d40b484fd0e8a0d9c28e876a8cb31a9c1eb8633000608cc32c863519961154220858711a213f2665c3f511a3147446846598d4e0f5c3198003046621d43cd8227044a18d418a825b1d86477c191912f0b6a19646d7877908aa332c1f853f78c6a18dc8fb53f38b5218aa766c6a70e8e4fbc2fb862a9d9715cc27d4eb99d720acc2a68eca9b03122c6c083f09d974fcc40a88730c6e47c47658ecd0842101c24585f5094210fc36d845f20014fd600a83f0a7e708cc113863723e23b2c7668421080e478c2fa84a10db6400415193069d73102c20484d51992109c25986371d723aec31553ef8d4e13fa9f0c4ed07c54c4610881ee85670acc0798f5581f24282681c2371fd5235e10882db03e116260c0816289df09a4106c20d03dd0ace15984ef1eaa08cc9888e77088216241198e77087e122c95d82cd0e4236a43fa81cb039e07d40f7825b044a203445a865b0cba1a0c14484c3069a235c34586af1a054c4622d84ef26214ede9f08164a62303e493cc0f321a53d562978f55276e08cc6d487f510a639dc0e581cf08824c440fa85870b363c3478781ef03e2457413482db277249041579278a76f3d54296823327de102a7aac45b0a5e08cc7aa93b6a7d71efc40a44ef85664fac27793f1846636a43fa81cb1cee07d421f81ef03e2122c12d82cd044a203445a865b0d06) (ReplayFast.packedGroup 6 0xf041dc8eb11d06070410c93a708720f4468780170016095405580ad009605b2769ce99103e3b3c31986a307e63b4a1e6c7950f26190c32286270c3a239c25d8e99103e188c1e583c707820ee4a048eb1079a3a0c0098045038208649b95409903e070c9ca8b631a1e376279cc25b20493a0e40f8ecf0f2a1e4c321840d0c8a07d41e583c71d06087c119843328b23aea771c6391dc13b1e40f944a9d331e543c7867b1dc6207c79c8ec70f2a1e4c322939503da3a649ccc23325753b1e9cc8ec7096e239a6c8c04b1b214e9e3138623006e4e9c6878438a7331e543c783cb07724e627a9c55705cd3cf63c9878f28113c8e6ac813d18353b1e79186391d8d38be1e083b9066d35a640f8f3d1ea5338e76e83c707820f2c1dc8e2f103e3ba43ca87910c463b94291850919c635b43288d6897eb1e4411f8d710e4a2fd2694c7950f2234a26fbc237204937ae1e583c707820ee46fb845f1bd6116c6fbc81f1e2a11746fb545988b6350aa2bc1ed022d36260068d88a8ab072c21f88730ff1514e3c987911af219446745449903e51247a75451a67a229aa27c85707c1513631a8f50a8973d441198ea8a89308cc77540c39156196a028c0c30c9e0142a23c7bf0ff14fae02785b308a1026e11493eb013551163918c6ca887096c33d541f87a6507ca1654418d464e829ccc2750cf53ab640f83cb078e0f041dc8f531d5a08cc7784dd9a732510474382371bb1510611982391bc150fe007820700814dd600793749e7b3cf422d8f1ca87b05f43ec9437a78e0652605c27d286d23b660587950f1e08944768442a8770c9411454399dca03e476c54358f221e3ca1a52c5a58a10faa1bc197019e1e843f554358e7a1cfc2c3831525c14dd610381dc903f207c725c40d273d207e9ba87950f261e4431183cb07820ee472586430866207c334866708fa0f9c127939504ea239c0569372a8670adc0e6542fa85e19a29c8c231270d392e3ca87930f22189c31186450c8607d47258b63087208649c8866908aa08aca198d431d0618e474a543396c63c3c31c8eba9c974e4422a87930f2a19149ba942d03da4e543c88e4b1dba3a3ca1992ba9c971e4c3ca8645285a4e540fa87911c9650ce11586689c974dd412d8e4b25ee0892725cd431d0d390e7258f191c863c4c2858e36a863187427885b89db73b9407c8edaa85f11541159025a04a10faa16d3750f2a1e3c1e583b904ea12dc33c542b88aa3c2a6bdc7950f1e0f2c1dc8275096219e23e4c3c107721f246bd83349acb1a9c6b2542983864c72a13c54d09fd3c0e78183dea84b1e543c784a90cf123ae0fa822b03951cb63968228902723ac409542388aa0f7aa10c3d3283f070c319541da572089aa08c1cb0ff250443fa4b4783822d1aa0dc873088150669d48848a82f37fc3ea8594a82b34e43ef54138096058c03780b0a5a74b4c40a541190e64af42218c0b9816089a7a2c4450b71392e7218f450a12392a721c5070a22390aa07c557081550362ab8408a817111c00554098aae1c0aa03c6391d614b760e192dc9a43070c687481f8f2a1e44690881ea80b34e4482481f8f2a1e441e583c10382207aa01c20703dd50060248475089d4ffe4438904a7fb08fc3918440874b06dc45488a70f421f4406783a502594fee05793f6a7f3005c1f853f7871e06b26cfc6a71b3d4fc62068646a7cf0e249f2c30505cd4f2e14880eca79321bc21f537d834209b405c53638f7621d29afd3a926ad4cb6220814500c14a5604980cea3ef3b0c113505f870a0cd21f9c3f30d4e0f5c11a8f93838218ca795c5b527dd386e22d8cca9b030d5419a4cc787ae4d7a293c3d72711120e1ae828d079d0fce31b8cc709060fcc11a81c10a4e08249fb91f107a6116c6c08ec3046e08a480091e300260c8c7c991328a4f18d411a864d0876149c27791ed03e209c41378e1b252a3cac7d4d0f301e24942795c00f00263cac11282371d82417a795c8150f724cb48118fa920f6117c8c64527a7ee47c42938d809ce708dc1124d8188b63b0c11243f3998e120c11a86351b0208241f993f69b03005c0ee822b044a20544398d811e4e3cac9b191f69ce339cc73883ce9d6709bc7595363a6a6005c0ee81df03de07c41ae826f06020f3a996c45b1d854a0634f86c70e89331e31a8637198d386e9ca820903824d94004800503be07749d1835d26c60f3c31481bb037e11fc0414cc7846a120c66392811c36004c996935581f24cd607990d4a65b03e498392791d8603cc11282371f8d4c1e22f845b20254ace28390ba9c3708d470d80f923be13bc104939504de07c40ef81dd06020d7477b83ce9c3708d470d92eb041207c494ac1df03ba0c041ae82c4a50308d48f692ea998f08d424181c10c9a0f4400b8cc709de08249ca91ed03e2077c0ee826f060208ac1ae822526c60f3c9af881510e603dc6c08e64998f0fcc663505f8026406282ed33d0e1d3ff6248843e9f274d7c8004e0989ae101a6a0d32d0ee51e7e33e829f0169120e12d823523da120c31b863523ee18dc3cf42bd857a077a5afc86b109e4afa58bc4df1a09120e12d8235090647b431b823507e62d7c8f8905f096e2c5a5afc3f3046a18dc1e98b5f1a8210fc220848b0b0e166c7c983d316be03cc76190371c12423a7c9d05d1a9244b26a0c3d316be21ac4278d41257e))) (q (ReplayFast.packedGroup 6 0x233a11fcbbb07c105b60b68f35284a01420b6cef10f2a1e4c3c786391daa19149ca8eaf1d5a36a433d40ab840e07c2028c0ab00a205b411f88431ad108fe028816d047e3c74725840302da014476a881b1d3202ac3ca87930f1e19140fa8ccd10a21ffc31b8f571e7a0b34a2181ea8807392c028816d047e3c749ca8ead00a205b43ca87930c8a4e540fa8d431d5d08fe42180aa80a302ac201823f00a21a9ca0f423f903e189c242801508fd01462018051002a188c291801310363a643ca87911b422064721823f08b638dc78c8ef50562348c3278d24847f1e4c3c88d6d1ad64e6c68f40518806207c3ca879307960f04028825903a61912028c4030c3a206c5f98051046e207c6ec801719c5014640d879319d2014411f86d51d321e543c788e70cf6122c79c4bf3903602ac6958e988c3b02ac74c88431bd5100e40d80ab1d32207c1e583c11aea100c0e080070c5e343412893a119f202246ec89f708be34a2201c0ab103635d40288e99103e1e543c9878f07960f04473941f0cf61874a20942d0d4e2fcc12a84031a52117c6b98ce7046e1b5636a8eec9a533a6440d8de107e637f2201c0ab273e100c69783cb0782207c12a881b1aea01443ca879328a634a432281ed1a6a358a6bac0ab0c4e207c421847e9ae3279c4f186511395357e2f5837f26d535761bf87729a6b1b5c36c8d349a8f301c63c813d1a8d34de2da81649a5f206c0558e9908be34ae6f083f3288237f2694ce9910363d2c1f98ee4986b2f0c61f81451869187605587910f1e18741e083b9283e1a9c19a85bb0e85349e27885ba9a1b1e443c7862f0e7933e63c8878f07820ee4317873f02b20cd2663c091011e40925fac62f0e7a057c39f4ad981a600f2476c17d118b16541eec7a10fbd08fea2080aa80a3014411f416d9d32206c476845b02da2b64313881f0156210c23f87210f2218741e583c104a20f746758bf504663b1c46285b9198e3a7a5fac8ed07ba3a6440d845b02da189c40f80ab108611fc39087910c3a3bb446285b9198e3b92476c16d079602ac56c881b10861c8474c881f0c3a0f041dc8f1b1d1e23142dc8f131dea0cdc1288edd0b320c941198cd482db1e4c3ca86450796190c055842b078e2b6410f881b03ea210c74c816d1d1e3b7411981cb0fea39dc95e88ec82db1e4c055881b0c4e207c421847f1d321e4422d823f02da0f7656c87930f2a0f2c32180ab1d32206c22d874b17ea189c40f884308fe08fc391840d0e421e4430e83c104a234a42dc86a10d921404a1883dd0816214c24593c897eb1e543c98643081a19140fa8ea72892350a56cc81b272a2b645fa8cf91a1a1d2c31b8ed09a1b189c40f80ab108611fc74c845b047e1e4c3c8816c99f302ac42186371d752fd656c93951036189c40f80ab108611fc3ca87930c8610ac32287211d321e44311861d17ea3c6c78c88c50e9616e42908f130b3235c46c58d8f1b06194c3588cf91bba349a5face990156210c3ca87930c8619140fa840d0c4e207c23f881b15b2116c5fa8627103e02ac421847f0f2a1e4c321842b0e423a643c8861d1b8a370c462874b0b7236fc663c5991ae12fd622d8ccd10a2214c3d5886f0052009c9fe87950f261e446ba8bf51af12d8e17e856f16c52fd617e856f09a20a2c5b1c70d167b1a2c69c88e095b3206c0559395275a1e543c9864308560f1c39087910c462b6435086c9026e307ca18811c95b302ac9ca93ad2692189c40f884308fe1c8474c87910c3a16e459e859915b23d2c11f8d2f0e4634da59ec0ab272a4eb49a48627103e210c23f8e99167a2fd4686845b1e763aec1698ef4967b1c84717481b903e4e3c40f80ab10863c543ca87930c86103432281f50f2223147a886371d9e4e547518b3d054e07343fc885707c2140440d83c707820b0a59ec0ab1086206440f88c51ea218dc7679395103e3a8c05588430f2a1e4c3218f15081a19140fa8f4f167a07343fc885707c214447224b3d903e3d3c75182af1e012b6640f8f3f08b63c4a1e6c00d198d05b636a8d7881572b6459e83cd01563a6430e816d1abe16fc5b1825b0c7234aa6adc329045134ae40f87911e5e3b8479a8e690652167c6ac82291aba2054327941a96c71e543c78b63091619fa5b1c0ab103e34ac5b186391e5d34ae05583cd1b092d8e74c80ab079a2b6459e816d1dc618742df8d5f0f2218e473483290b3e35646ae86510c9e4b3a5aec68b0faa033a59ec3cd01563a6459e881f0f2a1e4c322863903ea3cbc7708e951e6a08cca084b3d8f2a1e3c2458678879b02ac74c87950f1e2b641e688e70cf6096c24581e3103e1e543c983cb078e19143218639043e3cbc7708e95086608cc787845b20492b66313861d0976239a1e6c0ab256e05b602581c10f2a1e4c31386230c8a190c10c8439015b0f445f140ab9d321e543c786270c3a0f2c1e383c10772239c24584bb01564f4433d8eb104b63a0ca1a81c10c5a3b4a055c0ab079a1e4c3ca864503ea189c30e88e70976122c74c881f1daa070c9ca8b631d5e343c5ae945481570f343ca87930c861914313861d11ce12ec40f83cb07821c8405581c3272a2d8c13893a704a2343c9da881f0c4e12143908e990f2218741e083b9067216fc0c38b3d1ab62b6469540ab8f2a1e4c32186450c4e187447384bb1d32207c31183cb078e) (q (ReplayFast.packedGroup 6 0x41c6528c5303aa375a3d4cdcb175a06fc0dd87a901f62bfa3d4cdcb175a3c4c6f383c5077e0f241db88011a3a37c46ed87a91e323c6c1668da503d6003c3fe8de31bad37c65d68d1d1b963c4c6f383c5037e0efc1e483b7037a37c46d28d7b0086375c6528f1503da3c626f8cdcb1be22eb26fdc81b02fd37c607d8f1a9bc7213c96c83e10216073268ec1bf037a07d400e80431b492eb60dd81bd16e61ea478e8bad05ca06f40dc8de31bf6046407c8df10a9a18d46f74ca58212041c11f47a98f52372a5a2cd1d03d5200600081bf037220023d4cca51e5e1ea40df81bd008636947898f1d168a379c1e281b9076e04643258bb50a1237c468682e68c9718943254f2f837a06e45c38001037605945db813f1ba132963d481bf037a010c6d28ddb1e263c745a286250372042408c8f2f003a329431c85230a9a37ba797c625078a06fc1db8b530a46327e2a782e6968b06fc0de8c9f175a00745a24f1d837206f468e47a99bb606e40de8dcb0f52347616681168f5307d400081bf037206f468e8af1170e1ea4400c25b011e02c46e447a99e26379c1e283bf07920edc3d48da5001e375c0f588010ffa215c96c83e1021a07323d4c0290f5207aa68ec1f51e26379c31283c503720efc1e483b7037a0424083823f1bae075468e85230232153431c8dee9e37006c7898de7078a06fc0dd83c9037a2bfc5b9801d17ba3c5412d8f19059a07b410f8ddb03aa07ac6e58bef1002042ca274f19837a06e408b4f15837606e45e581bf15fe000478a4f1380020f140df81b903760f240de8017002200546d28f1315fe2f2c5b9801d17ba045c10f81ed1e2b02c478a8be69e2700546e580fb1e253c560478dc89e27005400b8dcb076e0f241e283bf1bae06f41608de3055a2eaa74cc4d91d313c3e184830103e13c061ae83610cd93bd6009824b03c1349e2f68d2684af10ac203425384a60ef412b4ef18602077a776c041007615cc271833a9dd70a3c14986449dd30a2c268868a9dcb18b436486cd06c20c241644ee385fa15bc3e2c12b0f8a033a770c3d707a60f542fa84bb0c42156276ec3d707a63b6e2b985589db3023c1bd81989dab0f4c1ea84d5097509261c281ad0a9217cc27f42478af215c420442438492090c16442418482091c1644c9386c2324a769c04d0956113a768d3a910053b3e258844e9d8f0b840f94ea9a6a60392103c00f040e4dd4a01935303be09bc75480509d77138c0754eaf840e003c8f681df26ea3ab60f8838906020142754c00f1d520c140f84ea98076329ca1f4ea7872617fc0d64ea383aa07ba055cddd060202aa74fc209060e07c274cc291014e03a274ac5f10e721e0a747c7430e8e1a7c3b54e8b908e226c2d04e878bf63a0e1c687829cd3101c2058d8f8bda363a725c5f927ed3916a0c87549c87078418481dc9c6f003c10b81dc8f771eec45d4e2f801e085c0ef47af84e207ca013c7af004d37f60ee835d03bd37ae10481f09bc30d7c0444ddd801e4efa6ecc033026d1ebe3d788589b8b104c1ef4dc3861e045a6dfc5ef0bea13fa6d4c5b127dd368610981ee9b1f15cc1e54d8b8bfa17fc3404d85852a0d5c1644d838a220f826bdc1bf037a003c103803a9af30cdc0b14d758cd20d843b34d738ae235ae2fa833a9ad31ddc37e4d6580be009c3d587b29ac716c42284d3588b610fa697c04501a600346c480831a570d8c0c24d298cf2029c33d4d23809a114268fc6f311fd33363288ccc9a1b153c35284fa83f7202c6c982d103f533e608388b099d30db4175935699cf17549d4930b266e1d5c0be83290479338e2ea805b0caa05f43f08756999b0a143444ca98bee0e3437d878297ff11c42274bf386ca19943b44bbd8b060c4c09b4bbb853e03b2473c5730b020472467d3650ed521360068188908704dc5ed852a903f0e5c1ca8177103734ec09447c9846e4b1c97f82248d7b1af4319479588fa4fd23c9c68f0f220e4433c47918d1e19f23c7c08901060a5c07544838d1e19aa16ec21105ba07c2028c0510905022e028808a8db701449dc462b80a24eaa313c0510db5188e02893b6883f01449f943cf80a24e021e5c05119510f1e0288bbc8783014420f43b980a2213219ec05126d10cee028862a859301441e742c7864a0ca4849422986760ec419e416d85920eec1634051845201443ca87930f1e509433d8d7b0c8a4e540f683b902da18d49cc8e9482db01440b687950f1e19ec6bd87930c8a07b49ca82290f923b1c95d8ea8877301440b694250f92207ca268f2e845301440b68d651db505b61e583c707820ee4311816d04523bb43529438845301440b694250c6a3b820b6c0510f2a1e3c33d8d7b0f2619140f69395045205b4192862727323a2a313c16d0452207c40d42298c460144a12881f04523cbc31a86268453014431187950f1e19ec6bd942502da1e441e583c707820ee41148ee1272a18d44218eed0d3a3bac16183371db21d2c1578d1a84531e543c7867b04b61e4c32281f5045208cc95c822284531e543c98643081a01443c7867b1af619140f6939504b6239c24594251d2a18d41148ea9101e1c0c42e852d0801210e02887950f1e19ec6bd93951d0d206e77483251e0120667918c8a8dab04fc5ff46279ea21a949c7462380a20f543ca878f0cf618cc0e18d7a8c3b0f54005440390ae) (ReplayFast.packedGroup 6 0x19c45fb474f8e9e23925f2c1b9037631a409f8bfc960b06fc0dc8b1309a21314633867118c523960dc81bb037a2dc409f8b848e9f165c2c781af1b710c662ca816f02510b56390861f076e1b543c186d3077e1da40dc81bb1ab20c9c18c83210e9e0b5437dcc19027a322216acb910da606fc0d781bb0f160bf42b7870d11b2238447288331a72364c60d8db91bae04f42f485e5160a303460a82d504fa19dc37d8be49baf06fc0dc8b1f1dd209f464386731895306e0df81b9183604f458f8ee9098a321c3388c7c983706fc0dd8b051dd2131460b867118191d3e19483bf0e421da40dc81bb1b96306c3a78ee69b9704f42ea8c8a972306e40dd81bd172204f45bd4db98f160bf42b794510e1935660df81b9035e06ec0de8c65169a35645fc8bb11aae1e242ea82fd0ade1c3447088e31a723ba46aa86711a9a17a426288ae8dab06e40dd86d50d7d36d63d088348dab0efc39087691b561b540dc8c65037604ec5fc4dab837206ec394872510311b560dc81bb0e461b546354da59cda374422f8e749b37366c85585092371366e283850b214535ce11881ca979706cc0db81b115ee00d45e5405d836606dc02e4d6182a6061a68ed3650f05341e2af85e10c2d32960748e9d01d501fe03f8188993b0a5c076451f8a3e0cea63bc47108a131d617287ae98e7102426a840a98df0d741604c4986ca0a341274c018d461d1a42dc85b08012fbe22884d308a52f9e34f875b0e892f7600883ee977308dc22f8b3e976f094c4fb4bb580024e325d9c5ff0f0522de1ea88b697571b2418686ce96b7134c35393ef1ae613f25acc53d09f12d5e00692c096ab2ffc2f7845096a710843234b438412191a58ac1bf0376004c0414aff878a06e41db81bd022e3d4c08c4af18eee19e240fc1bf037202ca3d4c7a91e4d20060df81b90ffb12ac05947f38e96144415b86b88f5316cc732475983ee350a325ce65082636c2308c3c5077e0f241db839fa80e3b7a1cac1b9037a3002165c7110d9507ae76f84131b6d049631281bf037206ec0de8f13024a2bfc5788b1503d604240838b53168614ac36286c70d562d5c5ac82fd0ade0d4c2ea93bb0c962d5409f817d20ba1f720f5c1bf0372049458a81bd15e206ec57f8f1300020edc9dd81eb0c962d4c2e78569022e0b2c1cf8611032a38742f58163072a2d6a308c1bf03722c540dd813b15fd140e3e893b2873f1f9c3f4930b0fa205fc1cf8128872b1bec74a42cb872a0e5c6fd41eb837e06e458a81bb15fe05945aa813f1c3907562f5837f032d04960ea800d00263c4c00083c5077e0f241db87a91b56366c71a8e23059600743fe81250c1617242e7823f00d60bd41a5828303d604ec40f88e883d706e40de8c710a0631ba092c00103aa004c00687a905961ff46d5801d077e0f141e483b71c463c4c09288010372309c71a86250ad215bc11f806b18de31d41a587c70a561b0431e87db0d5631dc63988f90ca21d62092c00103aa004c00687a905961ff46d5801d1e2638d41df83c507920edc7118d9b037206bc0dd81bd0fe6180c3088569024a0f8411f806b10a20d2c14187c70232045c3ff87d90fbe1f6c16693c70f420ebc76c80cd06fe06340f58e1d1c4e05940b182e50c963a546b047f380020754009800d0f520b2c3fe8dab003a1fca3fecdab003a0f140dc81bb079206f45ee821f28ae06ec0dc8bcb037e02c43fe8be69003075400687a91b560b2c00e83bf078a004c1e48d9b037206bc3f98c27043e3c640f68c4904fa38c416080f518a605e440f82f506964c5a3f9c3bf078a0f241db8e23037206f409d8179103e1f643ee8119278e1f442968195025217a417a81cd0fe621742008e3b0a9a390407c8e30859706e40dd81bd16e62e1c09d82ca8ffb023c70042cb837a06ec5b987a91e2600040dc8e1d02ca1ff42e782ca8ffb06f40dc8bb50a07192c08c42cb837206ec00081d50f5238740b285030b6a004c1e283bf037a1ff435582cb0ece2eac3598bb88ffb14043d481bd03762dcc0bc87df0f421f7444587d9278e140c2748e1d03722e1c0008e490a2a1a84301861109f61ff40cb839901991ff60dc81bb02ca16cc0de8b870c3e18a404680911766153425d4503800206ec0dc87a91c3a058c0b281bd16e63c4c71a86250c3e39042918bb50b9e141c0bc87db11f21ff42dc85031c591ff6390873717721cb61a987548a071ea40de81bb16e63c4c0ea86250a462ed42e781792616390471a8503000206e470e8163062a05942c38b871b3600346d581af0b6e393c3fe808f018a1cb42f588488ffb06e400087a9037e380425880b28f53075478987a90002004c0de81b9170e06ec5b987fd02ca2edc09f80f11cb51ff60de81bb16e60f140dc83bf0232192c5da810d05822eaa3d4cf130f5203c477947a981f600040ea8013001a200400e87a9078a06ec1df87fd1b712eb611581ce90031ea41e281b903760f240de8ca517ba087ca2b81bb03722f2c3d483c5037e0efc0588be7011e38443fec2c1055a2fba3d4c3c5037e06e40dd83c9037a36d400e81170f522f2c5ee821f03da02c43fe8be68f5306f40dc8db5022e00741e281bf0792041c3d48c9d18a6087c0f680b11a0e1ff60478e0a8f530f141df82c083ab3c4c1e281bf037206ec1df83c9076e379c5d687a9162a2f2c68e8c271b96))))) (q (q (q (ReplayFast.packedGroup 6 0x2f845cf8ce519a217242ef8371068a2f4c7368bd70e42348c2d28e051146227405f80c10fc6364c424812302f52f5e1df87691cfa1c9c6754bd3998e065c3f3930b01f605ea5e7ce57037e06ec1df83c9010e094458a8045009238146638e6c8a070be42814b058e22190a467c7110c89212e353884a86330bd446340b7823606e40dd8167016e0c644678bcf07aa0efc3b58e7503720f245828d131ca6094472b823313392f3e18c80b7164306e40dd816702362c8472b4bb184c24092590ce751cda27063bb83f31cf526ce17e856f26f5233e05b81b90376059c08d87450d4e0edc1df83c50792212e73886bd81f2396a18ed41502f50c660c780b683230644393872519190646a228c64816f06e40dd8167023639f473a80b70e9639e430f83b7109606e40dd8167023639f473a80b70e9639e430f83b7136502de0dc81bb02ce046c73e83bf0ed202dc0c88c8b18d61ca41a28c9706321af418e8e5a8d7b06e40df8b2309a20a2c0d79308863306f40dc8b95138a271c17782fd18c2303464a417184b606fc0dc848b063102de08d81b90376059c0df83bf016e1da473e86bd119e322c6358b230e52325c339867102e20c6462748cf837202dc08d81bb02ce39f473a861f076e1d2c73c88cf136731944d589a90e461b5463648cf8c3e06e41db884b8e4e1c944de89bb191a1b563d387828d7b319c6438727192102de0c780b70322046c0dc81bb02ce0efc0de86d502e22e4c4df89c119221af43b54171837219c44d989b102e2320236ac777037206ec0b38625078a0efc3a487450d3e1c7c73c884b0ce231fc35782c518a902de08d81b90376059c36a818f091606fc0dc88cf0ce602dc7028b211646024c6274b21837e06e41df876b1642024c488891302e12c864d189a126c9233e0dc83bf137e270464888b3960a1daa18cc0b706311af635e8c5b020e387236ac7490e86122c08d81b90376059c31283c5037e1ddc73d87450d3e396c38f86d51c0a02dc33982711caa2ff41698c5e8dab06e40dd8167023639e41e281b9077e1b544258673189a1abc1628c4690970f140dc83bf191e1abc1628c5a8dab0f140df81b9077e024c59086af058a2c420c8c11b037206ec0b381bf12e62f245e9897515ee06445ea817117b21c9c73e87430ce619c436a425984b602c20c8c1bb0372046c0b3819104b22f6236acbc5016e2f3418cc0931c0909661df876b037606e44ba81bd16d625cc35e8d11178e2f3c0858e1c83231a0c0dc81bb17a62f240b3811b1cea18941e287490e4e194473e8bc30e861ddc3a2869f0e3e39e45eb86af178e373c322416fa7521d5a08dc16f029a046a0c6c7770c4a187c1df85590d4e1d140c684fc82df046c0dc81bb02de050c5e4418f877e3a3a0c6cd110ed505be0a4811b837206ec36a8c6502de355408d837f06f61afc3398d08823706ec36a8bf9037231945338a6502de35540b88f2306a617540de8bb104b2355c2b782fd116606fc5a6811b035e063435f85eb0ee6241c48488af1b26131413e8d4d0cea34220c6c1bf169a06e463281af0ce619c46848d4d04fa17a4262884a82eb17ac6ae4173a6b21c3a0b8c3bf119e1da20b7c1bd0daa2ec412c8d570ade0bf445981bb17f206fc5a681b918ca06bc1df83c9051613440b78f230ed606340b9834b069e05c40ba8d1919aa4c7c00e8ca303a209420c6ca6514ce06e463281bb06fe2c1435f4173831a1344145884b075e05cc9eb8128831b0a2c0c6416f851615bc17e835302de06360c8818f075e1d049eb831882df0d4c2ea84d1051615bc17e884b0c2e063454c859502de0fa212cc8b30daa299453381bd176206ec5fc81bf169a06e4632811b0c4a0f140d783bf1836096417c82ef05ea328c6968d190c7a30346aa86bf09a217ac6a8876b0e3e190479186d31a8a17542b68d5e9aa306f45d881bb17f206e463281af0d561b143618d511e46173c2b48e4491671b545328a670372319408d81bb077e1e246d188cf1e45096636a8ddb183635640de8bb103762fe40df8b4d0372319408d81af077e0f241d7935727661d049eb8bf7275220146a28dd7194600744598d511b721dac791863b0baa22841008d55038a134432880d119aa014c12c4dd78daa376c60d8d591bad376e5328a67037231940dd837f06ee1afc6068d2c983706ec36a8bf9037231941df834b06a6346460d8f229baf06f45d881bb17f206fc5a681af075e2fdc3208d4497ef4f5c3a0856d17ed36e635586c11e4617543aa4d59837e2d34143828b194618f46aa4d1d83720be43208c2c97f718941e281b9121223ec3b886d30e3e1aac3608bfa9913189430f83c5076e1bbc634cd1d0e3d318e0dc89bb137a06ec1b6837318ba303435f4be585f20a1c00e83af0a061d045f24c1b8d861daa60cc1b9027a06fc58f83450c4a308447f8dcb19161aac3aa88f7182b34e47744c0d8c4a187c1db86f11a3a23fa5fec3c5076e0b9a5fdc75519152fde00f84cf025a2f960b780d08dab050436a4503803a0a1c281812c960b187c1db87a71a391b560dc81bb05ab051c5e9411b8c3e06e41db81bd0e421b543c182d50de21bbc08d48e5914e1d3e44a853485ab1b541df87210ed206e40dd82d50e9e052c0a2872717b11d3e390861f076e1e0c36981bf03762f943a78b05027e2bf426884c517f6) (q (ReplayFast.packedGroup 6 0x15bc2b68c8519061bec6388c891a3a1afc6c98bfb0e4236ac3608766899706e4062813b027a26ec4de8b9100f619340dd84cb05de0bf417a8c5d0df6316460686bf160e20646e58dab114223e459085e3190a1bcc57c8c1916012c860df81b9018a04ec09e8b1f035e22bc2688af916012c1e31283bf18421b0c6008766899706fc0dc80c5027604f458f8345172206bc41a9357075e34e45fb84cb17ca031409d813d037230b4638807b0c9a1a2431f8b00899706fc0dc80c5027604f458f834500f619340dd84cb09a2351c580865f0cc6206461a805519cd04ee06281b902763192346c28b09a21a32580c1b90376305c09e8c8695f31a3c03d46fb818a1bec6ab4819818a06e40dd8818938304f45f846fb837206ec37d48ed80921142459c6770e85203e34786330c961cbc33347ff8fda065235ec6a50a9e13fa325c68f0cf5088e352854b09fd063e2588452831b1f840be417194ca299c31940c5837206ec0b380c51cb5046e024847508a103160dc81bb02ce03060788e1c817f147405bc6a109f901ee0dc81bb02ce06fc1df811b1cea395c03d80bf016e08ac11980871ca6192c0dc81bb02ce046c05f80b7045606fc73a8e570466394c0098081009205c473640b7816e03040c740b7816e11541df83c9018a094408d81b90376059c73a80bf162a00240e0807b1cae187c0df83b704461c843b486bd0f0606343194223823606e40dd81671cfa03061df83c9018a094408d81b90376059c05b8e75017e115458a8049044639b205bc07b037606fc05b8b4916c2030458040b7877e0f24062825100f6046c0dc81bb02ce06fc05b864b8ed239f40c7864b0d7b1af4393872316a11af65a7872916d1192e1ee811b037206ec0b38e7d077e1da403d8e571cea187c1db8783031a3e4a1eec62907aa0f4423f418d837e1a7473c874b031a2d3a0c7c11b037206ec0b38e7d00f6395c0df8b4d031b0c9472d40b7818a02fc03683bf0792094405b818f07ba114c03d81bf1262070408d81b90376059c1e283bf07920edc3bb84a91cf639940c68d1316ca1dac29787450d4e39c21eecb21031d09660dc81bf016102de05f805300f606e40dd81670236395c05b8259037e06ec57e87211cea089c40688b507ba0d4c32e43dd837e06ec57e85c90bbe05f43ec889b0d7a168a12cc0b70bbe1c8406280bf077e0f24128805300f6046c0dc81bb02ce096474783dd0b920d140be85a50c3b226c3ec43dd9cda0f541b885df0e4207041ee85a507cf228c3d2819487bb06fc0dd83bf0b8e22cc5834259837206ec0b3811b1cea088e72b81719382063a060c0b706e2177c05f805302360302062c0bf00a601ec08d81bb016e06fc5948b3515f20dc42ef80c18b920d14a1e40bf80f6046c0dc81bb02ce395c73a81bf077e18a41e48dd104aa08dc05f84851b4a2cb205fc1b90376059c08d807b07920efc12a8e751cae374411b81bf16522cd405f872115f20d142e480b70bbe06f457483c50876169445187e302f6041c0848b2516624a0416240bf837e0efc3b48e7d0e4e2cea03dc11b037206ec0b380b71cea01ec22a80bf1cda031402480c11ba236c42308bdb1cbd031622a8450818301240268dd1017a381205fc4551cea395c0df81bb0876116c6d28e5f010e00541158083008a0fc4702808f044a203c42e80451c0a024420684211cca100429693ba80f706e40dd8167023639d472b80b7037e01ec1158233046e394c6e88013010201140248e051cda023c04881dd087e21b43ff820903ea06e40de8b451ca901ee08d81b90376059c72b80b71cea18a405f807b1cda121466380531c0a011472b8cc71c0a06fc0dc80c1088221d43cd82590449030672b80c5198e177c060865a818b22e445d88730f3610fc0b88224818316543e093c7032501ee05f81b90376059c08d8e751cae02dc6ce81bf035e0efc1e4843b01820954029806d00f6397c1ee8db107ce177c1118e05011e03141128815101a215c45a83e307be4f8432e85cd0aca3a2a111c43b011a2f3c4008e651b8a214c95e88ab0446197432d884b0b2a2a6445143e7823606e40dd816707ba36c473a81bf07920efc060825500f6397c05f806d00a6395c05b86250c520f9c70288011cca192c21c8dc51806214c455865d0cb6175447683451a890f9e0dd81bd011e089440a885707c60f7c00f8b7b020638721eec3c9077e030412a8251017e01f40df81bd043200ea092c3dd01a103061ea80bf037206ec0b3811b1cae02dc31481250912187406089f307ce2f4c70280912816334a5e9c9f317370f549e943e7837a2e6c00883e71b621ff600f8cce8c3b395c0928dd1037a2e9c3fe861d00220f9c6d8801f19b918760268a010c391ff650083d51c0a02f40488db119de0044a054125837e06e40dd805300f6012472f8081002600347298e1d024a1ff4702808f044a2054406885725b20f8c08281ce824b397c31286290c9610e409240c1816e177c1b8843b037206ec0b3811b1cea395c0608e05032e1f9c44e884b179e4bf41124bcf809a06fc0dc82589097171c39385a48183046c0dc81bb02ce395c05b8e75011e089440688b50cba1c9c060412384320772060c1b90376059c73e83c5077e0f241db874910961d1205fc11b037206ec0b38e57016e36740d783bf079206f45e78dd104aa) (ReplayFast.packedGroup 6 0x34c01f51638b0e05aa82ec5ad08a53f4e0248be09eaf1a7ca104f5386ae0cd27a8c75b0e793d3e254840a9e97084c0f84f3f8b364a826e8c2b31ba20cea79ec0051cad2e6e0e18b9a8957013425542cb8d3a0b2a79dc75b0cd93ce634786429e6b084c323479784561e5a797c1df03c208141204f2784e21e42791c69d0e221b2278ec59b24653c6e2ce92929e2b1d6c3334f13853603aa784c68f0c8d3bc618182e69d1f1b3c74786ca9ddf1a3c7294ee78eb61b3a769c5bb00f53abe10481dc9cdb1a747364ead864e48f262ecc5d0589129e25b8d8d0d1e1bd433c449b8936129c19d4ea98b320c949704e9d912614da74ac59b24093a3e2bd852298f331e40e54e8ba6f21c2a736c5231cd939f61578bc899d70a9c6754e7b8d3a39b273cd30d1ceb0664738c7a5121139b638886cc9cd31c4437e47438e861b2a72fc5230d99397625b82569cb30c9489d4e57a3da08240ef8ead03b9014678780509ca712dc138867c9c9f1034a114e4986460c9c8d14e4585624702716c5571b192ebe3868baf0835389e980865a88f711ec19d4e239be2339a70ec23304492d7e5af8d349c0314448644df188b63ae2448c7e3112112d66bd81ce894712d4251833a9bcf12d42054de3839e377e75c87f89bb716dc08d4dd7876a09426e8c5511b9f12cc2054dcb8b6e11426dcc0c307c510a6214840890030e2413a44ab900212aa6d8c32724592f66213853f081112ae76984ab17b136ae310847f1a5d36962dd87469b470a7c14e803e9b3b18846314879883a218c43c4d998b2203126c1d33d018935ee3dc87f89ad708dc1134d69a7d201826b1c461047201826afc7770e8d357615b926c9ab308c495d4d5785ca4aea6aac29b0f99354601d8ca7008134262848d089a9b1424283910a9a8f219c47c48fb8fae23ea6a2c2ad1fa534f61188e591ae534b66e08d2383fe347e40588ca9a3b0abc15690cc9a33476411c8ff89a13141c8664d078af215f456c4cf98b6e114a675c74918f933a615690ca99cf08cc72e4ce5a44a458c191924c99c70ab45e44cd381a60202668c323044d333e2a18b20882f00f420b803a98f331e432d4cc78a0e01aa651c4131b05030e0618852992f0a441644c95830a0202648c5ef0b7d323e1858c8d86020472645c299053e0212644c4530bda16f2643c08127060222642ce7708813206172939898bb0d7c1ae8c5d1901320e20187f299030ef41af835d01d6020263fc35505851cae3a5872a98fb073c32e8c7991561fd211fc413047d31c61fd843e976f0c8c5db4c6d886a00fa633c15918c131961c886fe98c711fc0444c5d8112137c0404c5987020b225f6c46f06752f1e1c08c5c93832fb44e08bc7028a31624e0c14b13812fb65f68d19027e3142630c3590309317e2298bef1ad531761c181f298b7011c0b44c4f8c3214aa626c6210a55312e3bb873c9843020c1b18084983b14ac27d4c1b85ca07c260cc29101d5305e29c8c0d884e1022601c85907c5300631a907897fb058c2df424d849a09141644bfb81e640e25fcc41307c12fde213854108112fc6024849d08de113a5f2c12100512f86254844f17b339a422945b18b62358c5ad845297af15ec27d4bd3844a079c0e54bcf885610223fbc8ad0fed2f261928bb697770c941134bb784664b9c69e4bb3852609d25c8c5070a1241020fdc2ed03f504ee0da813a8d1b06dc34649b3836a26ca281c1b70a05210e2be884296d306c46af4623808e188a16bc36d05ad2d962608d06840f3aa46bd820696c30d04674462b80f618aa46ec56d11b90fa63c583e884770d4c11d48d5836a235235fc4d30d7d2d561818ef096a311c45aa4b4f83822eda5a6c2f519f12d261a88ce295b3003456c482f8f1220ba5a2c4bf183903162b780c48e5b17543964b318d464c4a590c6a31ad122862ea88a080ff0d8c03f4801809a2002583c39317652c066bd8eae95f315d468f481d89ca2eea40cc3871d291f3626c80e88e870d943b446fb8d1e191235fc4d507e1180e13481f289970b940f944938ad61c321cbc28d04e90c86009824b03b90c7e13f868a85af0d04175883485ab0a3c1c481ed04e908f61e183bd0581064640e80e8829b04ac16b88330f99031617e870c80f7031403d814d00f603140a180c500f606e40dd8149179104ee2b782fd27a901ee0dd807b17f203140dc82d480f7031403d864d037204ec5c8813d0322180c26583970642318c37d856f047a20646e588a111ea1f4409580c5027604f40dc81bf163e2e440c8860309960e5c03d864d064208f46e58819114223e45fb8c7111ee34e400e8c2d0c7e37fc580423d818a04ec5c8813d0322180c2658c630df615bc0dc81bb06e61afc1b78c4b063e06fc58f834500f619340d787431602134411e8c350cca31e402b85d315f223243a0887d115e033423384930cee31f257cc1bf03722c7c2688688847b134402a823d266e23043444743837206fc58f81bb0cbe198463c808700ae377a301c1bf0372031409d813d163e01ec0dd878d0f122c04645865f0cc231e404380571b3106460df81b9018a04ec09e8b1f04fa0a2c6258b010ce606fc0dc80c5027604f458f828b160201ec0dd8283186a198440c874303223bbc1918f08899706e4062813b027a26ec4de8345172206bc0dd83bf0996180c30585630ad2))) (q (ReplayFast.packedGroup 6 0x2c441ac836706be2e145ca8b8304422e045878b7d038e3a84710815712263a2475582b117ce3a92587cb0f05a92c4671580ab006206c40da89c716162dfc4d18941127e055471580ab006206c40da89c716162dfc4d181b715ca250449f81af170a08845c0899f06062c365868b87194e2c3e0ab9392961b10340204b0b86c6093a4d1c1b1036a06dc572802d16fa00bc5c38011000206bc00d88311baa21341ac835f170a05ac5c18221038e2e0471089a31d322e4c5c584e516162e349b98b8f080a0fe47484b0b836e06c40da8ae507b614245c48e9b0b6623d24e3c1b7036206d40188ae51c560ef414b829116fe2e041108b85109a02ac0d881b50062250449f815493570a5412749a387560e9c6858d1f0401267e1c48c9691eb137c240403193464dc401880350056268c05588f5022606c40c483bd06c6267c61e8c43186e012c0748e3f0f9a137c620866f1876101461c864f07f23cb24cdc297049d23d6018803300560c1411588f506be077416048f5845600c401a80330056268c0898305015638ac0d8801b03b226ac1ac88f518a6315c6288221188e3a6462a8405133526ae4d1818891eb08ac0ec883103620d6447a89c5138e30bc6358157038e38847508e8905620c947528be71d5523d61ac822b03b206c447a8c25038e38840788e8891eb0d641d8822b03b220c409c860f07560e9c1d1839b0442244c3ab88ef11ea20e4402832d1356071c7108eab03f20ac40f18ea505ce1a7c36586f10e7d26ae0d88c27184630ac74c84051852266e1fc8ded04623a42489c22b03b206c419287271d12071c4cc899b02ae30b2018c9a3022602ac71581b70362006c58e89ab161e06241de836306b20d9c1af8b0d16262c8c5888b1b0afa244c008800f0062148c5858f2b038e3aac1928e88922706c40db8b11161a0e2448989110c1e0eac1d383a302ae4e2458f82d504ea1c9c58581d903c6071c4188d4783f23b443ab4b1b836206dc5888b231226244409c860f07462c6c3598e3302ae2c7c3938de51a8e1d520abc157001538ce0d881b716222c8c58d86b30022003c0188dd51616071c7108ea50a123a6c35086ce9bcb183c304872709d6168a4d5c9a31c5606dc0d8818906c60d6458682211625268e0558047001a379405583051ca238cc0c08e2b035e06c406e833d05920e2474689ab0442268a746c1b11c56011c0068d7d275608844d04e33808e00347194e51815606dc0d880731222244c6be43ef86be0612055c3ef0156060c00680d31bcb06dc0d889111226002a4dbc9b7136a002a6eacde504623a32418c233046e375215dc8f510620aea1f7c0ab008a060a055c0ab274200ac7288e2b0306018c06e83ef060a0cf40d88e3304424eae4d489ab001538ce0d8899e87df4e840c180dd00c602ac0158e3306be0fba4cfc99d133e002a1f7d3a1030602ac015806301ba0fbc719c305035e06c416483891c650fbe05593a10056060c03a80dd00c600d40d883b106ce0fbc719c9a31342002a1f7c27503860fbc2be800b07e20f5c29143ef83620fbc9d593ad1c6626dc7c453ad87ae3e229d5cf890c5a1b3a9d0c183036e06c49d593a116254eae728800d1c5606c40db8b0d04422c3c16a8b0b030a0d7c58881d9275539460db81b106c62e5c4888913030e00349de40ab836a06dc0d88ae501562e5e1b18073030d02ae0db81b1036a2b94715861507560e9c1cd8609035e006c5bf93a1170a08845c082d507120a4413a8b7d03c602ac164836706be2e545c181c703f220146ee8e511206230c1948773199a2e5c3398b92815706c40da8b7f1c560c040558b832757071c72883231d114e361ac83349a0b01cc6824f4184422e020c8c0d301ba064278bc1531e2333640054e6380760c0c76b4191871606b430d81909c8f137c03a84849c7f13949c64e399c7203bc7314e339c663c4471f85111e8138ce7238e330a163c5a723c5070a12391a76bc36305920a5476b53a782a24e861ac93149daf0a5c01d4e2b9dae03c4715539f86be06229cdc1b5036606dc0d88b6b00562bda62cc30118b14cfe133933ea72b09bc7634e279c4e0892900c2091835380e1218e02a3df10b432351c78be20cea844d04f2106167c844511fa38e449c8908599223d471e8e3859f0b3a470a7ffd20123de11847ff4e959d2a4824899859f23fd3a5674a859d0b3244c274ace9522754ace22285bea3e74acc8f891f30a1642ca959d395256642e29cac5110a12481a9c7c34105e63652412c82512114e3614f80e8a7070e2414982c8a6c312cc9b053818cd6199c9bdc3650ecd4de62b88c5ea6e715c42f6833aa6d71b241b082c0a5834b049a65369952a2d3c3288a90a6b3070c389c5750e261c729abc45d08814d2632493378c860a749a5471d8e3a160c08e8119262f0e2c173531384520cdc1c28164a5ff17dc3a352c187ea363c27e52b98be213fa912c1c324494ade184830d0c914a865158a2f07f228d2912d22523a54a4e9a6926d8ae20cea91ec23913e91ade3fb86b69c1310947048642a44b03c4857520582c617cc0b451d988e60fc28e0ca1f13d619445114f898386002a700c5071c0137461928f8897b32f646e84f2f80263cba346c78d0d192da63c38b68a3730f5498e423b8f1208ea1e6c1c30799372e0278dca99f3013c67c51a3801a) (q (ReplayFast.packedGroup 6 0x1cee30f81b903760efc1db86230e761a9c19b8bfc8e77187c0dc81bb0b7616e439d81628c47189430f81b9077e18a41db807b0c460cd2337c623067118560e1934684b318a41ec843b090201f423f8663049608ac22a83b704b20e5c33e848b0c2a3a047428bb11c1518561e283c90c2a087c21f886b109e4fc41ef42598c520f6421d848100da06fc0dc80b308aa18a41ec843b08fe1204125807d00da08ac24584b704b2096c8128e850c2a19ba33fccfd27b519be1e283bf07920edc6db8eb103d61d6230ac22b082d183e1158e97082e3a5c30781c3268e36f41ec86250c5210e479084131a86184e0fa8646882f06fc0de84168c1f36f474b83c50792087c76293f10eb1182610281f08933180c0f9838f0591113622e92cc875715fc47f43a7809a02e21d1c5770afa13ea1cdc29b01d908060e886ce83ff0ca40fcc3252235079e1c5811c835f179c3c3828b265d0646380878282df1ccc583415d8bc61c943b888fd0ea905561f8852280d3134c240406580ca459478d928c80cb019494c859f22cd01962cd859922dd018e1ea885e806322742d2402f805e043c0d98031036200bc0db8af700c625cc5e58975273618543048155110a0574032806882bb25cc4ba808d093201a20adc3f9093105560d881b30062006c017806327362f2c30a861310c6056c0aa8bcc82b706cc0d8897312ea06dc9e18af680d34f0c5e64063805e00c471581b3036e06c400d806900c62bdc5e580331c7e2f045ea815b179a1f3474c8297178a2f0c0ae8805118637020aec3ab074e07fc10082610462371a0adc1b1036618543098dc1119220fc0aac41b00cb0fe4032414f8c2a0eac1cd860901571a2c054d4050ee501a6017810f036600c40d8802f036e2bdc0198bc101ba2f2c034801b0152078c40081e7178902a60d981b11782185430983ab074e07fc404883f07fa106a034c1b3036200c4017810f00cb044c5e84063821e00be0188063036606d40d88b6b022a2de4017838b127606dc571893d001601a45b6829700ca03a43e68ca70c36137c5bb840516e606b45ba83f9009e057478f843d16f501a60da81b3006224ec49e81b116d638ac031802f001606dc571806909c602a407483bd05222dbc1108b7102b64c52054c1b3036a06dc0188ae3127624f40d88b6b00c600bc005838b1afa019c02481ad16ea17cc2fe8b7b16ee10f473580f51df101a60da81b3006224ec49e81b116d638ac031811516f200bc00581b715c62dcc020829b05aa2dbc1108b711be6186c2f985fd01d22dec5bb840500ce01241fc8b75087a3c7a017c1b3036a06dc571800d005a00bc71f864680c706cc0da8031127606dc57181b116d624f4052809d16ee04540cd800b16f200bc5b9840507f238e2018c0310716018c034835f035e0c0416480ab030e053c4cf82971c564e9c0aa81b50152244a055c0ab02aa00c41af81b5036e38ac9d3838b035e0c04164894b1dae19fa055c35f060202a600782c080d3055403180311c56183c1d583a7074606d40db801b032202ac0f181c31bba21341ac836700d219bc226890d15da2ba4577867f15ce2bd441880a9038e3c5c0fc8af310061c9c0b7444d80d221341ac803103361132337c069109a0d64055819102aa00c471581b5036e07b433f809d005a244a034c84d06ce0d641de8191015637740e181e302aa018c018838b1c5606d40db806905aa19fc074802d0c36244c0a781ac80d300c408a815500c638ac30783ab074e0e8c0da81b70036354400080051e2e01a45768ae915de2bcc5738af51062071c3938d468157018c01880ab128202ac0c88155006238ac0da81b706b2066c226890d121619fc0548f10889b06440aa80311c5606d4051809d19b2244a055c19102aa018c018838b1c5606d40db8115109a0ef41ac8367100219fc074861b035a053c0a98069001e244a034ce3f01d2329c3e684df089a1014337806901552136018894703220554031838b1c5606d40d7893f030e0b240a7884d02ae0764148894b851e00ea4a3c15500c600c41e183bb060625044268d509283066c0c3493f82a2061a489c15703b30764489800a8cff2bac574822115dd06460aa806300620e2c0d7836303223b5c1b1884c83230f0c127800f16a90556087803080d320c475082311be9018e018810f001a06d40db806301a60114486890b0015018e0068031071638ac0da81af02aa01cc03180dd00ea4e9c49f82c903020d9c0d685f30bfa055c034894103223e244a288010cfd25060da895912ce251c4b7895d0cda195421e8f36927f38ac018815501ba4e9c0318073001a0e2c0da8157127e002c0ec82db04e924fe95a8913928a19fe110894883b3251c110894a82af25444a9800a82ab0034018838b1c5606d40d781b71cc600ec574830305aa2bac1108aef02a20cf475381ad053a17f433f40ab836a2e9c5d08ba5173e2e7421e83f91e3d00c60da8031036205540558047001a250449f800a82ab06dc0d881b500622b944a0893f0156055c0078b5502aa2dfc14b833d161a08640ab415582ae003c0d881b50062250449f80ab1c5607640aa8b85161e3d020ecc22b02ae003c7158b55036e06c40da803115ca250449f80ab035e07641af899f170208840aa8b8482af06c40da8031128224fc0558e2b138e2c2c5bf88311346) (ReplayFast.packedGroup 6 0x155c205840903e607c432086770e05082e105820f059129c61b381849497292c7c68f8f05623dc2525ca4b1f4a0adc7bb4a4b855e0ab47bf49c78d46357a4d1c42d07e1267e2fa83f109a6207a4bacc9109fd25be118931a92cf1a8428e806c92bb0f5c792495987a600340e08123043234cc4a3495387e213ce23c84f2928f10ac01f49418ae2156249fd12d0c6e458249ec0f92279246e8be832522a5026e130809a921b03e48a641d983b2055c4408a6a83b323fc0ec82211102281a47fc9491102288247eca491496002a036c06d09f5221626a84e115e1217e5388a730c6521365f8833a907f0d54164406d80da4b02028c06d00a120c6036899e903f01b4949480980da49b2402c06d2705200e03693788ff701b462f47a980da471a3ccc06d26e51d660368e028e7701b462c449980da126237cc06d17b11bae0368f3c8db701b4797447b80da11ea337c06d1cad126e036849a894701b425145b180da16c2314c06d17d9189e0368fd28c4b01b45f0424d80da093228fc06d0a3d090603682408c4701b4772424380da090a30fc06d1dd918560368d8e8c2301b45ad460f80da3612045c06d011513de03686da89e701b4313441f80da107a1e7c06d079d0f2e03683ca878f01b41e343c180da0f02224c06d27090ee603683b8867701b419d42c980da0b221f5c5072599063e026818e878b01dc64e43bf802e07749fc86630c8d0ede0cd8817073f04641cac305026d0ce60e78d7b263508fe2a58f2a83d711c43334123801e048a0dfc04d1d9d06f611887991ae506ee28092cc837321d421f41618e9631f20a1c1f7039901ee11892ce80db01b40dc81bd0232050c03683950a9e01ec77b41439dfa03cc718407b8c6a3c12036c143072a08fc03684490b6a1842036c23f02860e5427483bf076e0cdc03d860f00da07ac00083c480db08fc0a18395037206f41cf811900da13dc27983ea80db185407a8e6500da0c5403d85b51e660c9476f406d81ea39940468dbb07ae187c0df86291dbe0ce4000804f00da011c79084bb1bde02f40b081bb1d5e3a4c1188227165e205421e87b9263506ee0df8b3504623e4c7494161837e06ec0de84f102c22d2c57e8aef021238ea30ace170c22012c19c461181ea3992307c0f50f510f160a183c5037e06e41db81bd022e00ec08c8213193d11261df83b700f60cd40de81b9028606ec0b2811907d613cc1eb8447800e18ca11fc143037a06e408c854f047d0fae1df83b700f613f43538336847f03c411f43c988e20fc21cfc143078a06e41db81bd2776327c08b425587d613f211fc6351c99075e283823e828703e40788e408183117c1308df6815b1a8c7c9406d815a01b48f68f1905aa030403683c5077e0b140a1869f0d42111a0a1c0091f25030600081df00d902b6056800900da0f140dc83b7037a045c17386f91f2502b60df81b9015a02c440f848b04b6050c57f83c503760efc1e483b703d603040eb816302ca0c542c392e1073d07ae0f58339088d03061eb86a7018102b605681439d8a2bfc31c8f20815b112457f861f0c5212ec1db839700da07040a1825508aa2c546e4845d015a385212ac06d15fe0edc1cb861f0c5212ec2248143045609542c38b3f062a183c70283231c21183e0dc81bb02c509560dc81bb02ca01ec1df83b70669050e11581bf037609542488ebf27b2098440a88730c1e246c57d861102861102308c1c108aa2c546f7845d17c63c32307d3d9102a21cc1308491037206ec0488bc50286110422a8057162a37ba0a1c587037206ec0a181651cc9095611581b90376184430a8255259e409418a82610282183a12ac3bf0792095230ac1b903762fa40478bcc8c2308ac0df81b903760efc1e48b4116322c0c130861104ab115458a879104a918460dc81bb259e0c5409e860f82c63952224caff0c2107ae30f83bf076e07aa223c61f077e0edc19b85b900f5075e30f83bf076e075a19cc1b903760efc1db8d371af107ae19c85bf00f503067c9806d80da0f241df824f037e06ec0f58083000e002402386330182187c35385bb0c4507ae001800507920efc127800103d5105e969822487bb087c32341eb8e7618ca060c61f0b7e0302036c06d07920efc127825108fa3bcc0788e3483af0cd476941d3a70e14443fd407d8d46312a036c3d9037206ec1df8629076e01b4240807d088a111c307407d877e0f2403682550cca18a41ec8481049e187c0dc81bb076e074c1ee800108a601f4350869f066e112203ec1d707b23a3c45b807c83a707ac1e483bf00da093c0e984170c520f6424083d504aa198c31283c51f26191c32284390e3e1bac20541eb8c520f64036848107aa0f241df824f038207aa307c07b09eb059419a444982c616f220bc06d0c520f6424083c9077e093c00783dd87aa07041df81eb876e002c0318449066a01ea060c07b0c4a187c0dc83bf0c520edc337407d80fa03d4060407d9c6203bc72d406d80fa01b40f5824b07ba4f3a12cc4f50c6507ae036807d03d611541df83c904a211d4331860e83d70f6411584550c3e18a421d847f0902092c331807d00da096430a81eb1d0a3a4c20b8e0b09761244812825b0cf9105e0df81b90eb107ae30a81bf0372105c0f5875984e202c20f5c62907b2189421c843b0c3e12ec33e864703ea07b46a192bb03d5)))) (q (q (ReplayFast.packedGroup 6 0x70c4ad815712ae0cd40af816f02a2366c4b248198eda001c2278003038629d4490892510320cd40b781511b3710f433380831ffd363e1888d858d2a191a66ac94f19aa0074271891e8e37070438d8a4a9af31a5433e4d518d2a19e2684c71b06220c341838313139e1c5c6a68d091aa232b2684cd4d06220c1c1898d091abf13546aec4d70c8d35464a181b513a20eec1d986950cfa278c76692b5022e1e34271819b122a0cd41458ee913a634e416b4cad86260c1c08e8d4d06260c1c6564d4d86260c1c6a3c5750239350e26c84d5122a34ce00f89d49a3f275c4f189150006001c04289cb0cd601643298f669a130cec2fe811699af13c43674819923e24e449782a11032248253aca7509c6249a528c02112a928de5288a3705422992577c667139e279c4eb89e3139625dc3278aef19ad33f60e08cfd05a633bc7c84cfd838607047c582ad1ee533de2a9833a99df0ab41698f8099d30c9c1918f9899c327644ea83f913b9337e00e8023124533762fb873c99b70d2c0bb4cd98ad215b453b4cd7820e08ea4e6c9cd038e27aa66ac9d100462912656cc570675327e2fc8558993b27e41fc89fe9937260c4c683f9130d325e0858107131131ae4a181e51291317e2a9840a98b70cec62cc11d18af17e408b4c3583860c0c61a4c558aee1a5419d4c4b83863bc2620c1951ce21dc261fc5e50bd62b1a385c6b105ee1c2a618cc3f097230fc2f7861b0c3211242fe85f5189630c431781c3000e047c08c8c55060a0984173838102d61d1c6204c558c5e070c0038119184a0c141738381141e05ac3a38323064a461a625c1c31896314608f811907024f9261fcc3f0352314461f8007184a02e2625c62f000e1d1c0b58c4a98a3154c2a48c5101f2314e31c925698a318e494b4c47800e08a41c18ae2987f30c431781c3000e18e461f85ed0bf217dc6238679052609d41c1874702d631445c5855322d931462a9929a989730c493a8b8b22b1311e61f8c438bee1a0261fc639186218bc205908104c230fc34087790be24a6c27f8a1b0b324a5a620cc31211a2e2c8284c3f838630dc2ff81ab187b2ecc33c4c2b8c5e30aa61dc425067530e62048541094530c66189218986f070c08c8c25023e1a041828c35871a0b9a618c0f1219d30be1478274985b1cc43334c2b8af23b2a2d4c5a9083e0f2c34886670e6219e2614c409080e17d4613c4a1067530960e1811927ce047a611c58702d12ff631784fb0bda13f25f8c62f0a8a102c2f784fe97db007c00e8a2b0c82273a5f4c4d301092f8e086810b12752f8626c8082971b2e344f64bd995b62ae43588a3e97ab18bc0e0816d06164daa5e8c4db09ba190a5e6c581061e4cda5e5c2952695079e0f381ac978b001c0d181650172058c2d7838317870d6c19b4bc1a35a474415890a89763153c5834b7183822dc25d3d319235507fe0e081fe974b42a411b8fc083ff07fc5d048d39b3646d446991ca974307048d98e49224d2e2600180070382094c1ab8b88973f03e491b4b9d81f243223f0c7e102f52e5615b8fc69727193411c845f169d2e2e2cf8b8a971f03cc9334b8d93f604344bc4b8b865229925c4c083052e09425c3c63724c12e1690b82b721812e0e67492149703380490f850b21852dfe684922296fb03c48824b7b81f243725bcc0f102f52dde0e08357049d2dd6331825296e7042c096466186ca07043308b71853209425b7d0e91a9a440a5b6cb6d055a35725b6d0db055e442a5b5c00726252d6e00180070cda022480d4b55897e10f424b4b4b8462400a5a0c227101a4b6436f4b3983820b0259bcf1d24752cd6275855d0a692cce8a1859922892cbe3f0872c9657001c1aa93129653491c22e925c96472c7c81083231fcd2c7e19483251fbd2c760e08b1d0466401c22d900a963b3fb422d8ff09637070457e8fd89633406c191900e962b07041af82c096271ab40b94b118336058a587d03520360c948074b0d8d1e19a2585c91b22892c0e5368a6b0d5a298257fc98907b6261257ecafd047208c48a34afd9fc608cc7ee403980724d2a57dc9fb00b62a1a57bc05500ae27da57ac1c104a6199c14c824e95e7006c0954aef83822bbc118923108ba4882577d1b708ba471211ec1c104792bae4ca86551309237e1c28d808ffb0bec38647d781d61f5c05280a718611f5e61d80a319590ea62ad8621036a14b41d48107021232f46588cb9197e17640a2857b0f1a185c66087e30fae0bf40be805315d604aa1d4c55b0c420ea400d87fd19ee2bbc3c680eb01da014c47885e50bc230fc0528cee8ffb006c2ad8621036a176457988df0c2e014c3f180ed14b21ff45944af3803618843c68cd719be0514011801f19362cdc70f8c5b07350ea62ad81b515e6176457a86170f1a0ea466b814511112bd63f187d714b204b417a8cb095e7156c30c81b519aa32f466e8cf705ea1e34444812d027204f43e987d7186a1e845b281ad19de02340528b3515db0a2c0674aeb803603b45758aed15de17242ec8af307d2041c659801f16492bce670801f16712bbe66e801f16692bb65768cdf09a22caa576c01f099a2cda575ccdb003e2cca381c7030815111e0048446872b046408f857d07292ba60cd811895cf08c40e74ae58c6a482a571c16506b20cda539d38b284e15345fb87038bde31cc19d420f85ca) (q (ReplayFast.packedGroup 6 0xec43ae86c10d7612346604d0f87ca2f6a2a2c33b06c20d944f789ed1bea2e640298545003600dc0698c9905f235f41b28361067e0d9c5ef835b19620ec46b3817d0fb21f749e387d11a1e30cc2fc8cbb0ac604aa687c5d706ca0d6c1b08cb113830dc40ca454586c20d941b3835b07760cfc1de80eb008a023419d89ed17be27bc0058d0f00e210e46f38cb50bf217b42a28e111382148c3f3930b1c05379e6f384389c23175c65885f90bda30cc4e08e0586e2065a6fac3bb0b0237d2701c17d02f6015c5d18b251beb00d409b4c458c160d941b087ff005632dc1ad8cb106e20d9c5ef813d067e1f9c3f6930b120e05ec7088c4519660cec6f9c5790b022e8a622c33f0c160d941ad836119620d9c5ef813d0fce4c2c0be80530f4a1ffc0158cb70f1606cc1de856b0c2e133c26384cd164a32d465f80e90cbe12c4242460b86ca0d843ff802b196e0d6c658837106ce2f7c09e89ed13de0ef430585cf0ba6172465c8cb5197a17bc19d857d0af22e6465982fd032a1fa43e8812b0036007c59280ed00e231123ffc36506b60d84658837106ce2f7c09e87ff0ba632d426f84dd09a62c9465f8cb70122065c60a87ea8fff12f41b2835b06c232c41b38bdf027a1e2c0d985931bde4f1c423856b1966136c6f98cb48b271e2c0d98cb90ace3812015c36506b60d84658837106ce2f7c09e878b03660cfc1de859319761ffc01587d926164cac9e38197011a024459280eb003637d465c8567117a21245cc84c1006a32ca6fac36506b60d8465883710f32202465e85f7198a37b639487728fff0d841b2859319760d9c5ef85cf0ffe15c465c402b86c20d941ad8cb106e20d9c5ef813d0f1606cc19f817b1bea32e42b38def005637b45924df586c20d942c98cbb06b632c41b8836717be04f41dd833f0ae220242a48e028b270d941ad836119620dc41b38bdf027a1e2c0d9833f077a15840ca87e7278e1e949858e1502fa2d9442380531966131426184bf164a32fc65a80ed1bea197c2c94e1586c20d941b38bdf06b632c409e8371032a1fa444a85610762173c2e48cb9197a1ffc30c857919660fe429b86d30dae331439887828fff0d941b0836717be172465e833b06ca0d6c1b08cb106e20d9c5ef813d0bda17c465d8cc50dae4c3c3ff89069c0b211c9e38dee891b0cec2eb848d186604f41b881950fd21fb444a89071c2232dc70284e90a9232ec27f85610a6a1ea436b8cc49c23175c2fd85ef0bea331465e8cbb0e52382e36b87709c0b0cec2eb81950fda241c70185c9197a1e643d48cbb198a1b5c9874e03832a1f9c98593c70f1606cc0be85231c06211c2b5856f19662e641f28137196a00d402b8b249c07130425f8cb307ca32d2246c78b0bae06cc0d4819f0be617fc2fe85f91ace32f46628cb7197617241b987290ac21b5c82991870ee2503c483916f091a22ba700c6c10e3d37ce1b2835b06c232c41b881950fce4c2c3d293c70c4212f41b38bdf03660cfc2e9817d00ae2c9427284e309b232fc6598cb70f1a2d944238cbb0ad615b46608b990d820c4c6dbc54f0a49359e09e8145186632f42f981ac80570cfc3f3930b02fa014c3d293c706ca0d8408689ef0a022e8c1b38b8d07760ef46f98137006a00ac65985651bee185c3c68cbf09ca38fc9c48d670cbe36dc2444df786ca0d8425e84c7099a32d465f8df58cbe3d0c2444df38c42160c2c0857701da33046598cbb00661e2c64c8b6505f632dc6ca8e9904f632aa6f7ccb106e204f40ca4d679746043465a87e7278e4c2c0be805301da00d45ee8cb3098e0f6c2b28e61108d2e8e5d18b99021232e25d1c10d020e2e8a57ecafd1fb2446411b9122981f023c13e80ce980f359c6078c050b86301a607c5c50b96303a6b3c5cf0ba617246b3470b8ace1c2a6f6c1b1098a02446f648e589d617644724ded8bd22b826f2c2a70e0e140435886d107b604348754bb5976a4e226eec4df0789362600680451b120d8c04143138b060c4c38f4dd58dc61dc20adc5e102b537260da856f115d371e1fc85369b7b1bbc2824c698dde15d42fb8c6895db13445764dbb9b7a36ec9148239201136f68df8fef046e46726ddc2330462409a5b9c2f516e536de280840d26fd366e26993509b1f1c7c352854709fd35361aa83830591342607c80f722a101461c4805099bf03e407b915699ab1a3c33c43c98566305c19d85451b9d0f065ff8c7707820f22656c2371a7e1c9c1134c6b89b20e6a0f4c307062631640f44bed8afe135419d4b5d9aba0cea0f4c1e9062235346af833a94a3337c528890a94eb1dfc33c49138006001c4894a3b98d6253a0f4c1e9195920662a8840a8f8b0d041a68a6c8e37241c3f681d483d3342418683130e3607a44a68bed004624742718a2a8e370c4451d871b09ca191a38dc313061a0c4440c871b129a28ec515856d060e289c25e8d0905d224745ae8287256a02343e24a3b86260c3418888190e360c1c51384bd1a12138c270891d14760a1c53a8b5d923a28bc0e18007141a02d40f280931ed529d695a808d16b92066001803b09c601020f4cd09000e0c44183831307760ecc66a8d79256a363c20684e309b6138405986790e2e0acc21681e90386206415091e90c6a477a40cc007089e070c6cd801d14ea24844928819066a057c8f0843d125d366e003844f0006) (ReplayFast.packedGroup 6 0xcfc1de83b1196e10141f38cbd03aa202419d8593997615f41d48b98880b0ec43af8cd50c663ce4374878287cf19e417dc7310f062c143b141d59972159426681b3028a176c457861711921f8c6e08ee914b205f464c8b251746014c019839a8277033c0b3836506c200ac659836717be06cc4f6835b196227bc1d8813b198215ac0ea8cc50ce619c46558cb709820bec1f384051976158c65e85db0b26185c61987e314b204445d145638e621e0c3d38762880b13041fc85e1114e211c43193030836056c00d808d0126158a1f3c36506c232e465b8cb313da0d6c65889ef07621d7c32f8783196a0fb431983db0dea32ec20283f9248249ec192921c85f70d941b081d5198a0d941b089ed13de19cc33887911a224ddc3b141d586ca0d8409d8cc1019e0d6c658837306760754404857d19762e642f186d7261a4ce406241d5877a0d941b081d5196a033c19d835b19620dcc0158cb3027633042b5816706ce2f7c0d989ed13de0f9c65d85850bc61b5c9b6930d0982133c4818cb7164a4cf438682fb193200cc63580eb008a01c400543e786ca0d8465c865f06b632c41b9836717be0cfc2bb8b9917460f9c36c8caf022a30cc09e85eb188a22f40cb801b003e02342b1ccfb16490f9e1b980c511b2236c995930b261e29640bf8cb7197a014c6cd41d5819e0cec0ea836506c204ec660802b19660d9c5ef845507ce17ac2f18c33197620242bb8cb917460f6c08a8caf0db20fb487643e786ca0d840158cb3098e033c1ad8cb106e604ec660856b02ce0d9c5ef81b3108e4cac98686d70db232ec65788090b26045461941d5819e0cec3b6813b019e00ac1b081d51cf61a7440486fc83ab1b4c1b2835b06c232c41b9876d19823ce43b1872126861dbc2bb89031b062e6209dc0cf02ce0d941b0802b196627b44f7863d193204ec66283e703aa1c6419d43e7819e0eb638a833a83ab0d941ad836119620dcc1b38bdf03660eec19f85050e3e0c4c65d855b0af62e645d185e31972008c17c8503118e04b459280530fa220746fb88a682770ec409d416786c20d944f689ef07621e1c3c58cc5198204ee19d871526ee1e0a067c36106ca0d6c658836717be1aec30c85d7005632cc0d9833f019e2c9409d8c3306e2075448483ad02ce185c2608cb7089217bc6628ded1979059e1b0836506b632c41b38bdf0d7618646598787198a11242f885f7196e059c65d83f9080a399a1d6c6190bae0d941ad836119620eec2b2856b0abe32e46608cbb1c0217b42fb86d3197a3314394877083ab0cfc1de87e30f4a05f47028053011a03a209dc6bb036617cc2ff85fd0bf232f46628cb719761ca43c3837316ca20f43f18b790659033e1b0836506b632c41b38bdf0d76175c0158cb303660eec267813b03aa2e642b680cf186617fc2fe85f9198a32dc65d878707f24e72067c6190bae0dc40678091196e112466287872781033e0cb87eb278e1e8442383ad019d07561b3836506c22f7c1ad8cb1005632cc1dd813b099e175c0d983e7186637bc0ea87eb188a1e846608aed019e32fc143863d19310f9e2eb85f30bfe17e40878cbd198a32ec65787290f0e0dcc2af8e191ba9075626786190bae06cc0488def196e4f1c22485f5198a32ec3c3855f108d04ee30c80c98036007c09b8b9880570d9c1b2836117be0d6c65883bb067e04ec59280c906761aec2b1817b02fa014c02b8cb50056006c09b8ba307ca313c3b0848880570cfc1b0836506b632c41b38bdf02762c94064833b0d76158c0bd817d00ae32d41f385d7005633142ff8449186632dc1b88197098a1fac3d08aed181e32fc3398caa80570cfc1b0836506b632c41b38bdf02762c94064833b0d76158c0bd817d00ae32d41f385d70b4a17cc2f78c33196e075401587eb19821e84576863b197d169619f836106ca0d6c658836717be04ec59280c906761aec2b1817b02fa015c65a80530bae32f439488670b46169440d843b19762efc6e985f90ec21d7c65c81670a164612433c36506b60d84658837310ce228e483877287cf014c19d85d707ce30cc2f985ff0bf232f46628cbb06e61ca440d88a3107a03c419643e78676175c1b88091196e0f1c22485ef1976331465e872907ce206e2d185a509d610ec6e98cb88ac732c45ef833b0d76175c3ec932b278e158c4e08c328ac7175c2f985ff197a33141b98dec81930d841b2813b164a0d9c5ef835b19620cfc1d8855b0afe16046f98cc117320bf42b1808d01924e5c096805300ae1f4c65a87a115da32fc32f84310911158e2468545903605ea246c1391acd03261b083650b022e642bf8cc105fa15cc65d836717be37cc30c835b19620cfc2468057019232d42a2817b14b204e465e83e90bc2178c65b8cc50e624aca246c581173215fc66082fd1be6156c6fd413b86ce0d941b08bdf06b632c419f83bd076237d45cc848d0ab615fc2b98df3198232ec17e813b003603b4029817f0a8b1f743e888b082770bf43c58889272e04e409e80531ace30cc07680a3006e32ac64c836f04f604ea246c36106ca37d45cc836717be0d6c19f83bd0676151465380ed011a006c01b8c9905f2158c2468ba28ac732c45ef86bb111205ec2b187d919764f1c70846bb827a051461985f3197912361de854501da1234687852a891b0d841ad836706ca2f7c65883bb067e))) (q (ReplayFast.packedGroup 6 0x23409d8cb70bce17842ed8cc5197632f43988c691952330465782f106da0c7c65f84dd0ce632d40df8cab00ae16fc13e813911d10c7e14593088277134c26b8cb5197e015c46287f081932f7c0ea8cb90b9e188409d8137173203243c68dad197e007c2708cb28193188425e81b311e2185c02b87e3196a05ec26d848d1966023406483a482772f7c65c85cf097a06cc00d831f197e1e3445486170f421f8c576813b02f50c7e05d8cb917be138426e8cb317ba32d404383db00ae3f220b3c0bb07620cfc1dd8cb117be075465c85cf0c4212f40d98ba3026e006c18f8cbf09c2135c26e8cb317ba32dc65a808707b60ea402b8de902ce185a18fcba30776188409b801b07620cfc65881d51972173c25e81b30f1a0c7c02b8cb509b6134c6598cb70752211c45493c7112621946f78c33022232ec1fc84190a1214ca1d4c5e10bd20ea465d431f85161e3465c85cf0c3612f40d989ef02ce034430b87c3261605f409c813d028a12346198cbd022232ec9b385e1093e32da0eaccb90b9e18842b285690aba32cc5cc8cbb09b6138c2708cb5164a32fc0ea8e03027a0ea20eacc150fbd02ae015836506c20eec0558cbf09c2137465981d50ad615b46608b9904b31b0442141d586ce0d941b08bdf005602ac65f84dd196a174c2728b2500ae135c65b808709c232cc31084bd03660d6c65883bb067e0ec4064816710fe075443483d908322d1423283f9197a123c65d861709e2369c008815483ab0ec419f836106ca0d6c658836717be00ac25e80ab197e139459284dd196a015c2e983bb0c42138465980c902ce135c65b81b3189a148c3608cc10f16185c5b285db197613c465e41678fc62a640be80cb0277023424640ab8056188425e836706ca0d845ef81b307761e340558cbd0b9204ec26f84db09a62c946598cb70bb6059c65d855f07f2229c43180c90835059e1b28361015632f4015813b09a632dc2ed84db1966137c592836717be17243c684bd0366059c660856b115e23247744167805618841dd86c11b6e380209dc36506b60d84658836717be02ac65e81450b9200ac25e833f196a04ec2ec85db0bbe32ec65b8c3309b213545928cb300ae0a2c0be87df0f420444068801f173104ee1b28361196a0d6c658836717be02ac65e81450b921e3401584bd03660cfc09d8cc10ffe30cc0ea8b2500ae059c0be9341197507561b0836506b632c41b38bdf005612f4310878d015632f40a285c9036627b44f784e309b232cc65b856b087a211c44d85a109d2344429241678f1a06cc02b817d26162124088856f173104ee1b2836102763314055802b0c4227b44f783bb07621b047008c690dd2188427f852482770d941ad836119620d9c5ef80ab197a05142e4802b0c420eec1b987290bba04ec66086c11c021b4c3b88901113a168c2748524827717741b2835b06c232c4394837306ce2f7c2e4878d005612f40d987ff186604ec48388af1b9215845cc8111197504ee3b886d70db2096465d40ab805618841b3836506c22f7c1ad8cb102ce33040ea87210ebe1d743988cc506e602ac65a85d3027632ec278852484b3045465740ab897a137c2698b25196e0a2c2f380aa83ab0d941b08167198200ac30d84bd0762075426f84db09a62c946598cb7051615ac12c87630c9a11b434485b9117e13a4278889319760fe42f085310da61b5c3c18cc484b30d941b08167198200ac0ea84df164a0a2c2698cb70c3612f41b38bdf036627b41ad8cb113de0cfc1d886d5198a0dcc2f387ff261230cc17882fd04b232ba0eac31f03a90ea60888c32863f0d941b089ef13da344212cc10f173104ee2b0878d005612f41b3836506c22f7c0d9835b19620dcc09d41d586ca1a0c335876282cf1a0c015836106ca27b44f786c102ce1d8c335861b08da09642dc4167877600ac3108e0106ca0d844f689ef263900ae1b0836513da0d9c5ef835b196227bc1dd802b0c0218342e785d3197232d40b38cc506e60754660857b0d82380436983a9197e4c344828d390d0a193418f43a98cbe0c7e98e876283ab0d941ad836102ce33141b38bdf0056172465e85cf19721e64300860b186617cc19d85790afa2e6417e8cb319761b5c658837309262364995930c82cf0d941b0836717be00ac2e48cbd0ba632d42e78cb913da27bc1d885f10f5215e42bd857d196633045cc8167197e197c2b1416785fa0ec41b2836106ce2f7c2e48cbd0be21cc43c186d30b9e32e430689ed13de124c4708d390d0a193468887628277178c36b88af120e238c3b887090e42033e355876280570d941b0802b027632fc0678167067607542ad836506c232cc266836717be06cc1d8864d0ebe3ce434287150aea23243c18cbb115e178c66241d586c20d9401580cf02ce04ec0ea833b0ab632cc65f84cd06ce2f7c0d9835b19620ec417d8cc506e6190c38c85750ec632ec39085e3279907560ea80cf067507561b2835b06c20d9c0ea848b005604ec0678167067e0ef41d883e7063e160c321431f9972156c6588bdf197a05146598cbf099a06cc5cc8ba30752296465d87df261615d469c884919823ba418f85df117a2c9400d87d687cf0d941b0802b196604ec65f84cd019e0d9c5ef835b067e0ef41d888090b2507561b28361005632cc09d8cbf099a033c0b389ed06ce2f7c1ad8cb113de) (q (ReplayFast.packedGroup 6 0x32ba68dc239264532c68e582b12355304648188950a6d118e2e584628eeb1b8c3ba434d869a330c1a18d1a869b0d441a68347196130266048cf306923492604c351069a32e25b9c6191e892126267884891f703c484c478596e623ec3c2488986960bd44444463898e118a417c6b3021a20ba602cc11180a17342e78c08980b304460285d51ad930462e585d10ba630420b3c01f02cd118e1ed846286630cc439f4e1787a60f5405284ba9c2b028c7254e119d2a382e31c80649c0706dc4574dfb8012481238ec5750e3937de5ed8a4a9beb0b8c59842c386c20b0a6f9c65f08fd02ae0d880aa939b27340e3899d1416164c4fc4def8de204726f6c107021228c26f4c7610591379e26087870bce2e025b9c56916e5378e13d801d252937560f381188157131c2e580aa9a831e1c6a04b818b961594454887b1149164e1be859296ff2e045bf92369ba7436486e850721a537168539105055e43623bac3790ee937060e388d29a8b3fdc6a2901c9b6f402c6cdd02904663fc26c1c7870bc61b8c9b646c38e6e1da2161c30d0d860b0a6b3c37f0ee12cbe597851289e718542f684f29ab3005c3374d2b8ae615d479c4d2389ba0cea4a9c01512a5344631c92250c65343e235833a9a171a7c7734ccb8bde17cc05c46d18ec23c043684cc581d627bc14d81ee997f1a7c7a84bdf8d4a2f7a65bc355178e180c65b4cbd809a16c2092c283024932ee0418d2b010932de78782c8996b135427180b2996710244cf840684ab147435083ed04aa4d32657c6a50c6532b62098401088614b42c383e10a0213e2655c53d02620472576cbb515da35fa653c11d177a1c02613c4b3184d27be26c89ee99332bc43408293100131c61368ec698d317b42df4087810e19b49b78a70989f011c0b54c458b3a167c9174c33a2f645dc1f991709833188499840678426019a60ac5f30b79303e14682512802093a605c5f327ed1626022819b18160b241e785889817011413580d501612f7e2a584ff09f6091e2058c730bde091c19d4bdd86820a845b0883b06592f6e8f981f711a50ebe1408349075d2efe01a86ba8e770d5439d4b4d820e0d2c5a68d3b02f52eee2f784d306750aee3598785021a0aea5d1c57f0e3d2e662fa881e8d7f00445e78f4304ae15c42fa86bf06751bae0e086eb0c65119602485b0813f0e040f081df0606183a033c1ef07a210cc0088bdb007e137c7c4809f00ce11925bcc47d17b52d961d883bd04e92d4e23082370cb92d1635284fb0a760cea45bc5b308e611ac027851906762d142fe88b6968b05ac58fc16515db0d640c44a9988c237124f7c0a718312706118822491e30c0417383b10585238605e845f0f91236e31781e905be1c02463c45d1e1523162fe8118914f153c6d4489d8c6a426244dc0b118d602e2445cec705c20e3c08b487f9c464512434c63922cd219e897863722d9218e31c911c908718d4880483d84622eea412c45d10ae21cc665481b8b0e4b320ddc4fb0b0e06ea3ffc2311bc51fc61de83c305851f8e1728d588faf215c4398c7107bd1e962ab91cc837b0c940de44298a8210a2387c5b70eee3af2374c80309f91b5606c80b28d770a4475d46178bc6382a306c29d06060b222a2c1090b9e1512092c7c700aa0492305cf93049d181e3bb867a8b4b023c1bd86010c1a302a0adc4c102b50276358809c8b43342c0108d228b2717ac04a8e788ac74c3441282648a630c3c10f45178bba0de436c877126721c32289c5d506a605f2247c1090b9e05e2246c3770bd20662232c29101d1111e1c8878288373f7458f8fe68833199c624866a880b03bc85843e78c6e495a188d2df16a60c442828cc8875308dc0e787f90fea21cc95e88ab195a11021d2c4470c490c7e2b9833a83f307e488c42f78be216e20eac4cf0ada007c17a8107263d059e02b81071eb104ee77487d515d9033e2fe85f50231032618882c8815715941ed9332813b0bdc387402b86ca0d841ad836707760cfc6588bdf036600ac25e8621015632e42e781d501922c9427284e309b2137c65f8cb3196e32d43c683db013a2e8c09b83a9003622a4432841c813b0d941b0802b01922c942718cb3015632e426f8cb507b6139465f878d09b20ec419f83bb06b632c41b38bdf03aa173c30d84bd0366033c30b88a70fc6222c0bd8a590a2604e409e848d197a13a4619809d089e16ea067c36506c200ac0648b2509b232dc2718cb309ca32fc1b38bdf015632e42e7861b097a06cc4f6835b196227bc1dd833f0762179c2f085db0bd2331465d8cbd18661cc46348ca90f06330465786d305e20db4249930911b609fc9858cab02f6028c24640c9815600ac1b0836513da0d9c5ef835b196227bc1dd833f0762059c0648607019e32cc26d84d509c232d465b8cbf00ae1fc42f385e10bb60a2c3ef8cc5197632f43d0873118d216546548cc1011a32bc178848d06da23a2067c3b1067e0d9c1b0836506b632c401580ab02ce2f7c65c85cf097a04ec246817b0fbe34e40678cbf05161a2a067c33f06ce0d941b08bdf015632e42e7835b0056059c1d88cb1027612340bd87df10f61f7444583bb0192075426b84dd196e32d42f385db00ae0f6c6628cbd114a145c398864d019d04ee1d8833f07760d9c1b0836506b632c401580ab02ce0324303861b097a2f7c0d989ed13de) (ReplayFast.packedGroup 6 0x13642e58e0312210dc62ae89c90bc618bc390874713760d6c1c083350b8613ac09c85a30e9e227a15dc14f021a4d0c360857b0576387c29242bb8af61b0400185ef17762fb419d83f1189909660a7810d268607a431787050da618c439085930232160c3438371057617bc5dd833b093a096455d93670272219212cc11903d2096215dc6d30c5e1c149a181e9021a053c2c983890232160c34383710e421d1c70f835b066a04e443282ba8d0f0e243178721097a0cec2f7874706b60cd441888050272219456b84d112710dc63178705268607a42c9838903620434369872106e21d1c1ad8335100a04e44328ac715a22b5c2ae85c30f1a23921b8c62f0a0213ec9a181190b0630fc0d8814f021a1b4c39087370bde2eec19d84d7093a16ec09c886515ea2b1c5378ad70b9615741b8878d2781164e0a79343021a18bc2c983b1077a0d6c3a381190bde160c11d833a8b2704342c993428c0b173c2e589848b5f160c08c45938c0e1c4420ec68f0ed50aee55d86c10a49053e9a1810d03d218bc382814f0e8e0d6c340880515e1053e317870505c6043439b81c126860b0c0f4862f0e0a1b4c0e187210576053c61f841d15be1b4c00381c114de2aac520899713d20d9c5788661100a282c51280b9139a02541109054883b053c08693430c5e1c143908593132e0d9c20e4593987e18bc38281e90da60dfc6b38905120e34e43f68199011a0b542c983670592183413b829b0e221dac326868712660244552414f83824d0c08682c303d218bc38286d30006001c39093ab137227244b989a506e6178c1b3877105924cac0a78999083b1834578414f84ee1e1c1b9938f036e053c488829f137d0aee31787052686046408687370da61c8415d81c3000e2ef401a80b319310f9607c853485770aec56389c914de2aac54185e506e204f41fc855f032a14dc44a87e8857710742d782bb14b60f944d645af9372298c1f2c13d10c90aee00180070abe0aec9d589b106e60fe460887708577157c4328d67027a240c52f88951b8d04369a1862f0e0a1b4c390873f0e7a0e0408c8583021a2eec15d860107ca107430285af15022b144e28aa90abe0fe46088d668c0b25cc4c6841d1936260c6b3855f182118060ac938c883b180420e45af857618bc39e93430232160c0868bbb0da61c842ea83e50b5e107630285e30bce107453c45afa68618bc39e87050232160c0868bbb07ca17540d982bb0f0e1b4c0e187210b5e2b7e1bf8d67120e1fb40cc808d193116be4dc89b116d226b21f2cbbb0c762bc215dc62f0e7a4d0c38281e90e7e0e0408c8583021a2eec3698ac713922b7c55585e503621e242d783351ea60ef419f835506b2282c52089970baa2da454184db0072107c4f482f3038e2f0415d8abb07ca39a42904bc18ca218ec56b4b698abe0fe42608b688b5f1e245dd8aab0b5e05641e5833b132e2a0c25e85d50abe0fe45b4ce9d108d2bd64d78a9710cb30fc1bf8c408cab194c32a8ad4898f07045b68bc0883b2a7c4d88aab0abe2da2086d3430c5e1cfc39e8705070204642c1810d0b6a107c19a83bd04771a54730410d8e424d0c317873f0e0a0e040f4873d15ea107443281191cd207a4317873f0e7a2bd42c1852518fe131c1de8e610d2a18ec19d8a7713ea2a0451585ef06b2260c086805b0caa1acc11d44c783d20b2434b84c698ff070463f44c78b0607a419a82c90b5e131c19d8647120310d45de486583d218bc0e0885f135e27dc54a8c3f06a22404355864118fe392a263c21b17791076001840d07e24d0c0f4862f0e7e1cf4382838115ea19b408c85830da6001c390841d0e22395c164833d0e76398419f80890c7a1a547288e4b083e131c1ed8e4d0a4226d45b48aba883b000c20683f1268607a4317873f0e7a1c141c08af50232160c3908e551cae0b2439d833f1cc218f434a8e4b0676107c2eb85211cc60cf42c18521098e39345de801b005e10744328dc10f0e22a26e0c1c113d22aec5058dc11481398e2b2855f155939860e1860715e209d42f78e5b894a0cea72bc6970c8e0a3c3034e558c5e39a257acf5306ae056457a824d1711240654b8a9506fe05d4480890727521fb43968195130a04e49c64e51881a10240e084110abe36ec4ff4e4d8ba2174c4ca4e4b935e2a5c4eb8a2d13ee06c461f837f05e60a046a04de78f1a1e2c56947138e260cea689c77302ea178c4dc423b836608ec55c8a8115522a546f38ade9a170e441c1873e961b17cc1c2815f035908063ad869f0d9208046858d13161939063a285f10e7d344e1ae830d1a2538ee1c082e690930b9c08e42458bc24ea4122477d81f203cc8494593932e25ec2c989868edf17ac73a876e84031a3c1004245836e157c42442018d3e1d6c58683d107aa199c12282010642191c26d8480848b1d6c34f86c90e322c34685830d0eb6199c71d824d048a11ec3c985ef0ef938ee1ae824f26420a34323867b0f222f9e26a8448961b1d6c586483f8bda0cea3beccbf17ce1df441f4e398bda047a71ac5ef265138ce2c1811f0be60cea689cd1305811e8e062856f0f4538367918e0d160938c67da823720b138ae6a282b1055e3f02710c6f11d05387e35284fe968f01245a34e1988ba0faa698cca31a6250ca1dfc21908660efa6b6c0f920cd32ce2108cb29a4b1d6c3344caf87ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x297426d8a5a85730d0c14581b706da0a8416b8b611a724c9c41d8dff057208cc1954245845a07a43178c8f0d9508b6086839303861c8417386951576144c355822d1d4e047404684a5120a0b24451875d120231cc25e81c30382136c323821f003609146d9818306be0d6402988f10276032c5608aa514fa1f04981815a91e319a4496891f126624dc49389211246245c48e83f90ca20a84929424591e20914499890f126e249c491878d0366175439685e10abe5062122c13b13222b545528a7d0baa1cb43c482449417243c5978936845b04341c98695038608b426984db0cfa191c147819b04e908b6086851307261a5455d8003000e070411684f705921d741b186670106094a27bc28d052a357c6bc422d821a144c1c986951576000c9b7822d02a613dc1de818892032404273422d821a144c355839302de08b247cc6950c8a190c14784d51af1144e34a86210e3e3b3432288a309aa0a3c33e422d8006001c04486950cd63cac09c810d157631cc25e81c10e4223c44e2822d065e2614487897915d629e2197cb2f0e5a2bdc47b93af126508b609c86950c421c8413b839907420b241e788a306d2282c38f86c5180a1d5447788f711f220e469c87db065e2afc2898af7045a245a55fc9911dd2243a55dc4d91386028c33e416f800e05bc3988168938b19ac0e08ad5126e2a544e28a0894f336ec02c852e941729b452e8981169227ca4e6ca3f145a27b45a4897c93930db45ee49c580b2194c6dd852fa06614bc81549c38386136420f867c934f1e844438d39019a125c22f8dfe931b0b446da497396aa17146cb4939803604ea488c4a5000e02d4272867c920b1294003826b01b602d2478cac1125a2b14774898d11824ea439648a38d2a070c0e086450c8610d410f47e18e5a17543f046d58386001c0e0828f043e1b5413a489f913e26840498910913f02540488918912b13940018b6690cb000c27284e1007d1f9e00380b109b202e23b8c45525891d3e26b873789aa190a055c789147a28c44d28a2b0d5a02aa381c4d309ae199a20fc29104e90f965ea86cc85474fbc615841e829f04c40a4cbcd0c910436086811f03860e3408c83050eee0b9a0a3c64909c21912086c147029e0f94563837f029230fc0868721023e046418282bb0e06298a0a3c3e5028e0524086922505a6293c08c83050576298c39b82a314691cde0e1830505ce0ec459c470b944a1b5c51045cb94de1b5c53543e5828e0f9431b922487cb05240a3814f187e043431781c303821c84612811f02320c1415d82e70e7e0dac1d883b507ca1d6c12885cb0d0e1c2c161870314511c2e34381b10e06283c4f98279069205d46a0890705e61fb44e98ed9269600cc4904703864606543f688a28d0f29bc51282211415172e2e5842f0dae29bc1108a24885f29ac1108a2087cb070c086811f02320c1417383b506d60aec6128149028e053c61f81b103820c4c478861707ca087c34387870dae29ac51089e5064610ba343c1b114de289456e89e906461e2c217c27b286e4e3a1f2c147021a0464189811f038607044788617060a0b9c1d8862f05761cfc3b5874707ca052421786870a5e1b7636e82ad055e43da36ece45214910be08c8131085e107a343c1c11b8a32c40e082ad1b89185e52086d7147910be3178119074613ec0018c1d072a10bc23bc47707e105260a386350291172e50586d7140d16be36b86dd14ad14ce56e86e314a505260a48147029e30fc086862f03860704612811f02320c1415d82e70e7e1d1c1b583b1076a0f9490791a70a66289436b8a2106261d6c9298251046627aa299c1c323be483c130819920e21a0425c87e9094a0cec44a855b266a14ca2c9c4090afe1c0a0a4c62f0006070c0e0814902320e8c2be85810262160c5ea8aad269a2f3451a86cd1bee27720a4c10d184a053c50c8ac706fe30fc3908593012a023c54f892d09b20cec0ba85ef120e2afc3f681490329164e563837f187e1c8473a8174828f051c08f437389ca19e20a3c10d06e648640e191e9029e1c846128119060a0aec173836b0b5e051c2c945af8386046418282e707620dac15d8c3f10ca065453787e7167220ec520834106590dce317837309f604342d1c0f101f2441a1f2c4090b021c0a1b9c11f0c5e0dcc39f814f021a070c3908119060a15f41738e0106d603d41f2459394de283c130876e87cb30fc4328195158e2b743f48561112a0f921b9c10d04b1053e0a789b5139226e42f1810d0c5e000c0038721184a047c08c89a1060a15f41be82bb0e7e4eac70089c30dae158430b8903112a14d407c9219044226741b8c6610cf5053e086862f06e2053c12c874686e3043431782590e7d0aee0e18e3a84b3070c628414f9372272400180070e421cdc9d58373029e270c36b861712064cf438589a5023214045ea414f9392001c0018737275618bc28084fb137204340e181c103d20b0c4d2814f0dc6269c1738c2502320ec41da89a106261d6c128899d04422ef412c9213233e0ab486442598a5e14045e78f43243a1424862414f8e4227244dc85e3000e000c39b93ab06e61dc4483855d0f0e043408c85830b2630da086c62f0006001c39086d30e0a4d0c086814f04b226e44e485e30f0e0aec4da855d06e21cdc9d583730ee2241c2d785938bde2eec19d89af097a) (ReplayFast.packedGroup 6 0x5bc116810d02662b560cf833a957f05bc1dd822d021a417c542813306752aee52889151a66250a0b7c11d03d205bc18186fa957328c44af8989139a0d2c57d9396950f070c91291f314c227ec1108a16905f25344af893b105e25b2329c62f0eb61b2a0b7c16f150e2a2c3294a87821a29e45434653845a07a4324816f0776043431785ff067615e432984690ed632343664653877606120b7c3bb03d208b4086862f15160474180816f0bfa0cec55c8a870ca61daa55cc16f151619c40f486448ca325a44a2865112d92ab60f48648953f02946524653951a1b32151c65313ad05be08e830115160eec0f4822d021a18bc0b7905f05461b345428a9586762a362bc8648950b18bc2f985ff0e8d0a8e08683bb02de417c08e8301151607041e1825103d20ba4116862f0e421dac720833b0ab6192421b8431054615e4542834d947a25f451f834d1462173c5894a8587761dac0e083c304a2070c26387c5149605cc5ed88d316fe08cc4e5417383d20ba44c48ab9156a17543578172939b2f8c64b895e82df047416f822d021a07a408e819f067633e409c800306022a2c0e083bb078609441d9862f0386001c390819b04ea1a040b786cb0c9210dc21880eb190e11fc02d8a8513992a2e181811c950b38ac6a28b951fd508b654284d7045a3542543c3bb076618bc39f873d02be0cd2542c22d126e043253cc98514e1293e317860f052a1cfc1b282c88b5307041d88dd680b716a402d89f693c7070432a8fc4938b2f2c32349858c5e054c0a88746926f070c33d8679094a0e3c26a8275051e191a47bc4d50006136401f88f7128516be0e1838b27c914ce2d78533158524b615692a08b5f16bc56386d9149d24061c58c4a845b1ddc11647a385fa1e8a47bc4d31a86347a0ecc003000e0762454c007115123c664e89f491531cc4399816890f70074771485f92f227b408389448ca7278c32989ca8eaf3f8c2b38b1913a5016e2d4805b12f106ce50289f112f227cc48b89ed14021e34145836d036605145ee46858cd6001c001808102d2070457e85a90d0a366c39b859b205608cc7f94737951a2994564865316311a168059005201a166c51b45a98d0a01542d44685921e01644c24655974a08c41198fd08c9f247c150892088d318bc0a984688b53016c49245218caa14822b3c1c30382400c7fa81f71ecd016e57b805b122d14be26d864689cf0a543234467922e007c4a243518386070414d8033043d0a160f483bd2696191a122d34b028d08b634a810d072608b40f483c303860914046864e848b08b40f4824515a60a141dd83c30c6218bc0e08351140e0944305864d00a6505a1a8c22d03d20914569828506a22f44549435180b2194ca0b4245850a06dc11681e91bce04341c9883b07760f0c31084bd0006001c0e08467119234e43a0835108aa1a1404684a509ce1cdc12285611e564fbc2d4873104a202140c38e4d0ead0916116828508ce23243a083510d0a023439b810d1222129422a8d39036e07a46f38393107609141dd83c318e6188425e8003000e159c42f8053010a16541158aa50a5e17844b9485f88aa06dc0e08419049e1dac4e285d10eaf22a42f089f9154a01642ca473787760f0c0e08ac10b2a014c02c824f13fd159e2b085670a4a2ab2342c10d072608b40f483c30386193e13a87370cf90d4623388c9050a06dc11681e91bce04341c9883b048a0eec1e18621097a18bc0e083510c9e27dc54582510ac2199c39884ff151a176445785c30a4a2a1a327c1e917a10d4646093a9021a0e4c41d8245045a07a41dd872117a20d42234c1510e890d461158003000e2a44042866b0ed62a54328835111421d5c4c285c71ac22a32233c28508ce3ba45604467850a08b42b084671dd207a45e88a9088cf0a1411681e91bce04341c9883b048a0eec1e184bd0006070c003872108aa119c327822b0506016423480850cd623dc3b587a10caa03346ff900f200602341308275143d193e22a83bb078607042978dff0c9e1934128876b141114be1dd83c3038228145648c2d04a111a622a8003000e07041158059010a19ac3b586551bfe403c7fa8ad5045e17443ab446788aa06dc63984bd0c5e000c00381c10b0e17642e284ff17de22a443d846704560164042866b1b761dac297865507b211a2233c1c108ce1934128876b0a4328143278a0888cf171431084bd0c6218bc6ff8a050c16014c234846707b210f42908aa5156213541ed8a7c850b08b408683930c3620ec12283bb0786188425e86310c5e0704390892d12660a1448b82510c16193423d8667124a1cc449785d90b8a217c464868490bf07a449a8de7097a3724485830f028d0a160f4893512660eec25e822b050a217c49b876b0c9a19ac34484d309b622fc33e892712464c0c95a808d02b5217e0e0865106a2333446093a90ea61abc0b6891c9077139455d4245845a0eec0868c730006001c12284d709ba1384339869116e2113c04283f1016a3a9c79587c1107627fc5458a9f143201640498b1d1f7920ee003844f038220ec4fa89f913d63274049908120fe418c11a907c9077000c1f88007089e18bc0e08dbb0a5e217c1fc8a848a5f016458e852e8f8307044968917124e248c1fc8dba848b08b4122862f0e6213fc0f486210c8a190c184842d1cbd0ae615c86530657)) (q (ReplayFast.packedGroup 6 0x15d419d84bd03d204e40d9862f0386001c0e087210dde36f445486ab18521b3c6c28695193e2f2c10f86690b6214744bc8a0904ee121c19741d5821a15d42fc81c102da0b0c3628bf51b3e1bbc6148558804717e42ba833b097a07a4001803d15d6008c5158a2712fa247458982ef00aa06be6d3834e804707a409c8003007a008c0d7898300aa248a0d7c5f90aea0cec115805b09a613741a482f5097a2bac46e856d03aa007c02a87370eae33f44c3899105a20b4c37781af132d07561a48139121e24cc49381070f1a2634327815f125e17242ed933b02f5008e1a482f5000600f40e181c1045a23741228023003e2454487821f020e09dc0ea424583821cdc7ad82ad1eb108b61a482f5038629144c18923020e0a0c0eacdcd131a3f0c16888e8831b04e40d98003007a05bc318862f03861c841228567031a4cdc14e83bb0612182c2e881d514fe25545228983124628ac02a8107131a247c7e141d582de06cc3908139048a159c0c68003007a4cdc184862f0c620a741dd860b0ba208b44b5893513260ae451e828303a908b60b781b3000600f43908139048a159c0c6933705d20c243178631053a0eec30585d111ba2bac3c5856b12ee272c4858af5129a0a0c4e4895102be259428b8971115208b4357896c9397070c0e0801f121e2474083898d123e48947e18231213926360e08fc7214208c4860491f85a61e8a46ec94f123e25fc513810711b925de3ab87370ad61e2c5758685121624ec267834e8eaf070c0e092251f1608c47ae473783823e347ca86c784623d82342c2d31b311746001803d0382281c4fa885f13da25142338f711eee0abc440418d800600f457581c113ca27444ea8943122a25dc3c582fd003e133c1a789cb031a094a1a7c1c3069e0a0c02a80d11eba26347b0418d8c9a198433189e713ae17441a988a100ae06322b3c1b308ef07d432442b9838224d44c9805700aa2a4c5ba8a06848b190c0d9c10d078e17e42b9833b09c219f408685f90ae60cec0d9819b033a11dc0e188f904e906ce55287570ace04342fc85730676138423b8de70d8e044400383c709b6113c25e840d02de18bc0e08721048a417c3a2874707263a9c04680b5083231243b5805b03661aac3668afd1b6e1a1439b851d16421e7c5b08ba505922c741748a47057228b2122c5f90ae60cec1de83bb165e0912552c56714f3060c47281888eaf159c23b86c7021a04442fc85730676136c270862f0eae1cc433386cb14f2054c0c14a798382094c00383c7089e000c02d8a7907ea27344f18fcd1f923f4422d89f694f313c49ad4567821a001c2fc85730676136c27080030106159c3338a790006001c08685f90ae60cec26d80850ace1384333864d00a611dc6f3811115d612f41e383930e622bbc0d6808d15922e94a0b8ad312d22a945ca8a90974b2bac49a890b124e24945cac56f0bb625ca5b0cb21282e249c21e892496432a9421e8a90959324bca0b8ac895df0e4c0e1819b15bf0e5c33e4a0b84fe0a2c48c45678006001c08685f90ae60cec26d808501060d8c27083c70382159a23bc007021a0f1c2fc85730676136c22784e10006070423b8083010a0d8c282856784a20a3433e450583d204342fc862f1e2a09342828dbd070a06742a78da488ef04341e385f90ae60cec26d84e1038211dc20c867c88ef04341e385f90ae60cec270867908ee0ef40e0825303d21b1c0868111000e0f1c2fc85730676136c22784e10e421bbc6de86ab0cfa241421a842d056619049fb8adf1db604e46cf8e010312016c5778b61003a282a23bc1c104a607a4363810d0222001c1e385f90ae60cec26d844f09c2070c597934b0eae1bbc1c98dbd05921aac33e842d0eba2d9456f819b0306016c577856708ee2d823abc10d0bf215cc19d84e1078e19e223bc1e9038204342fc8111165e4d2c1298007078e15cc19d84db089e13841c98dbd059210b43ae847715bd1b1e0868111000e0f1c2fc85730676136c22784e10c5e000c0e181c10d8e07a41618667164202140b6823d273e0b04362805b06aa0fd439f86ef165e19f49a58b6115be2d940cd875708ef35c4290847696c33d7c7b38f6907e63d8a597c573086a0cea590c1c118dd1b1e590810d000e0f1c2fc85730676136c22784e10c5e070433c839302da1b1c3648d271b024a02363c1c1021a17e42b9833b078e138433c816d15e218bc363873109fa109464f4b218336067408683c70bf215cc19d84e1038608f413a867c95bf070412989451286255c590890a939b273456f897c9643016458e856688ef0074492422d92da2cbc49d416f822a0432099c003189a11dc3b5410d83860434116813302de0cec5908583023a0e2c38a82e6964304340998b21150a08b40b78b49957e0cea211c6dd24aa108c8d34b19838205b44b1896b129a25544b6895b0d5e0fe436e92548f8f2ad44c98935140e173c3e34b138036008c00f89cf123a0a6c9a545918e120bf42c84afb8b0637ba57bc62f038205b4160875d0d9104964bf89f1148a293448f84cf0212173c00f812495eb24ec4a2805512152bae0db81b5121523961b384688f3f001c135879e8b87170c4724adf939a37b44a64abf823a239c2c1814e950b070c98b45338da6160c2d7853282df043431785f30bfe2a1439e838506b6067c19a4133957e) (q (ReplayFast.packedGroup 6 0x3540e0822d1a560942116c10d01b615dc0d98023000e02942b98ad90c420f1422785f90a7a18bc1ab8745033616ea0d9c10d01b607040d98d2b04a506ce08680db0ae218bc2ba822d0d9217e4084853d0ae6000c310881f0aee008c0528007038209240b68a79139a0da40d982830e72114c47a866d0caa2d3c4fa89fb140e25e46f289ec8493043406d85710c5e15d411686c90bf214f42b980030c42207c2bb855b02de070c3908249019a06cc14c894513e228244fd8a0712f227b417786af23e60b4c3ce4299821a036c2b885730bf2000c310881f02120e4c29e862f0aea08b43648577049203340d989cd0506008c0e086550cd20a7c40e82c9043a187a141c1c1213e2dfc68e8a3083ab07544f6424988d2061a0d9c62f0d9203340d9422d821a17e406d8109072614f401185730006188440f85770aea15c4116824905060a64164829b0c910a661b383610eba06ce4e681b2850707041b2899a849308b408680db0aea15c457b8023014a001c084873108a61ccc08685f901b614f42b980030c42207c2bb85750ae2028c0b7862f0d9a29e451b89cd1152150c33e8661150e09241698a53129e289c52686b1110108b6011810d01b615cc2fc80030c42207c052800702121cc422988f50e6614f42bb85750ae2156c051816f0c5e07041e183bb05d203b44cd801b0c3e0c243668a79150e27344548c0703662ae451b854316fe244c09387cf261608b41698249a13244042cd9106845b25fc52c8a4283ab2514504878513f506ce4c68dd313f5042601180a501461a0206dc023021a17e419d84e309ca036c06c8108824b001c16483cf11ca05a2011c10d0222008a065c0cb282e1f0c53e8ab1152221dc4524023836604342fc862f0382008c092835f045a07a42ba81d505860cec46f873f07263a9c48282c8845b06cc001803d024a06be95b9348831b070c7db8fbb05a63efa099c003000e198432f8084824b008c0d9810d0bf218bc0928367026626140c68d9f03ae1b343b581af1a560cea0ebc5750dde30a464f418d804604cc4c2812506ce06cc08685f9101206343b581af03d236f20d7c6990c85063608680230bf20494404836703661b040c48003000e06345e88084831b19843214133804629c4092c0230366000c01e810d0bf218bc0e181c108d204942b8833b02661b2c0f48c610e7e3a9c482821f1b0904ce234810d0ae218bc001818318c214ac3a284f307e10496001803d021a18bc0e181c10d9e061463083bd07761cfc10f81ae804706cc001803d021a17e400381c10046020c04081250532198c26e825106760eec2ba8bcb0c9104962738124825307a44e240cd8c5e0704364816c80470704066816d019a06cc001803d0266070401182c30c91008e08685f90046033446f81b3000600f4099862f000e1cfc3a28ea70c8e04a436487991a4e135c26e844e825315d419d8673122104960018124819b03340c680030366049601e81098386070432181e907b903360018023036604342fc862f000e03342b8833b09ae137422783f102aa349c29581250d961d7482f874702123a9a092c10d000e17e42b8833b09ba135c2278d270c5e1b043a2873d0492042633980b4819b2734084822b021a17e4066833b09ba016c34889e2819b0434084822b019a05bc0d981250aea14f42a08477139a0bbc66c81290f9e4c2c11587c7000626349a6803d0386070448f88811ee6427485a90b321720abc0eb418d804606cc08685f9000e0ed40d6818d053a0a4c05a84d7067615d4324418d804604342fc83b5035a06cc3218575120a0cea084c1b30212063414a82990c8d042606680230366000c01e816f021a17e44f889f5122e25e4233856d045a0a0c09982a7038205b415c810913f61b1432442b983823dbc7bb8f711eea2edc7be428392f2070c0e0885f13da3dcc7bb8f711eea36b41a582d10542140ca0e422d848a07040b6822c848b04343ad82011e7619a42b88d22845b27d42338003007a070c0e0885f13da0cbc7b98f771ee2194c3888cee831b06cc001803d021a18c431781c30382094c3058b7707761d7c10f873f0e8a06340d7cdbd0c91063608682011b0a1e62066c0230366000c01e8aeb02de04342fc86310c5e070c0e08721129e2554485893b019a2514129864d031a2534175834b035e182c5bb83bb0ebe254410f896d06da250c3c488a1050e4d7a0d7c277052a0a3414c8943147616844b4418d83820d7411e824e819b255448584cf1276000c01e8aeb00aa0334099894314a20bb40d7413383860704184823d043d0336485893b00aa0a0c1158955099e000c01e8aeb129a0914528894302664d2c1d983bb03d206b482f896b011a25443c580cd0f420b5a099c3bd051e417c489895105424012011c1b3000600f40b7810d0bf2070c0e08139031a07a42ba833b03aa008c4a7890b12762534175834b045a08ac1418055048a29444a1863d043e0a3c4b483bd12921e341ba88e90d1a273432886c1026508b60118003036606340ea803d03822514116825317ea1d6c1a44023800606cc0c681d5021a00f40b78023045a2fd415c8711069307a4001803d065e19844e2432f800600f40e089f513da119c52542b9821a15d40f4813902de070438f8e010eb6336412989f113da25e44fd82ef06961512116c10d0bf2) (ReplayFast.packedGroup 6 0x1dec1a6838306d319ec1a7c4d70d010d3604a862f0e7e1dac348867909a619aa14cc023021a001c2f68298869705e41a4c3830d01092618c8248865f04a41ad817882e70d9c0b94319821a2be432442eb89ae190a15cc5730c910a6627a8178852f17ac0cc42498046045a117c99d011e245a116d3710cd9075e019811682ff15cc271833a82f3043431785ed25fd03ae09480e18676036e2bb8116812b008c086862f000e036c070829700e602541e3857309c60cec2f685f702521d1c0b28365066a4c541c180b901d600d408b409581b603840eb80df021a0254321857501570cec04ec5f50bee19e204ac0db01c2075c0698179021a037c3308129067615d4324821d0aee01cc2b880cd139a18bc3668077180a156c00d8053004634ac2d48b711712293c19f8671012a28bc4d28a2d147e17a4055409580060fc40e0809d012a428c86982af21d502764aa8983063229da04acaff02fe1f643ee93c7267a02744da8a171536298404a85e9027a381204ec3db013905e633a817883af08b45e581d7077607a479c8b70845b036c070822d13de05e406b810d0c8e1924330857502520cea116c0e1045a008c08680070fce02e42fa833b0aea05dc324409d813a2a4a116ccfb0249075e14c8bca81c3008c086800301c215d42bb8573007a19245e581c98606045a0bcc62f03860e5c685877b0cc219e20bbc5730aea2f2c695864307762dc2070c0db0456008c086862f0386001c0e080e10e9219841b2812702f2096c1468397072209443c983830eb6122c1e385f50e8e30a432386430b0e21340fa87070392075c31c822d082e483c0bb922a845b4a3c0bb924e83af070c9128417240605dc8f041c9838607040e48639244a105c8c841c9838246ec20b919c82f304340e0867d0cf6181c1e384491d9a134c27b8f1504a105de15786b70391049e05984b91cb5038606d8003000e0704094833b01c21374645808306c61a6412840e182520cec06d80230386001c07085a9024e134c0598ade82e718bc39e86010e7d049e00381c101b604a4070800301060d8c12884f70675038623d866681b7008c31781c3000e070412980db0cc61994094812701c20cec38180b30cfa342c1cb412781c2049a0b7c53f067504a6086862f0bda3372093c1c104a6036c332862f052e137c5bb8e4106750496094864281c3070412980db0cc6038408640db8382094c34781c104a6043420c80db0bea19f2084c89f1362249c0478a1481b7043406d833b01c315d42b9864281b70704129862f0c62199c1b284f70c1503564d48921011e283a011c02301aa043406d812501c2042400185f903aa188427184070b6a38fc5788558821338fc70a867c81c3035406d8023021a17e4001800702120cec26f80e10112054c0d683b1030903860038125004604342fc81090676137c22784e309ca035407081ad0b52141432140e18046049408685f902120cec271840701c2036c0b7862f0b6a15640ce81270e620d9437f81e90591049e08681090bf2008c19d84e301b616d42728bf503ae190a084c05301b6035408685f90006001c310855b0ae215d42bb8573269a05cc09c8153033a0424044878f0036187c1dc89cd02ee22a46028179024e255c4b5893b129a257c6f2895482f31f3c9eb930b11c605e44be8993013a26220bbc02301aa06cc09286808213014c011807701b605cc0a9810d0aee15c40e080030ae64d340928cf90c4211fc100816d139a19342da81390aea156c06a80230e42042467d8df3003620bc09387cf27524c2c0bb410982e6043400185730ae24d340928cf90c4211fc084866882e7043409280d5004638547538680824b035406d8b0d004604342fc862f0006001c26c833b03aa049470a81ad1d4e14f41d8873f030a38d41b88088824b04342fc802301aa136419d80db0b6e05ca06dc0d5004604342fc812509b20f1c19d8575045a036c67d8642845b000c08685f90046035409284d903aa0cec03a88ed02e7150460c40db800604342fc802301aa049426c81d501ba05cc19d85770c3e15d42b880db0c5e001c0b4854106b60f3c25d830902361b343b54173800604342fc802301aa049426c81d5067615c406d862f09fa15dc2ba855b078e2e640e180070e422fd43a284690d9219dc1e780cd0a82273425d867108a2046c03b817316fe47cc5b791c104c240fc5c8903a82e730240b98a3083ab0cec2bb822c82ef033441789cd0c5e1b240ea822f181205dc4c4422f8382234c5bf848f045e25f44ca89930d621d4a092c0d50492008c1c9810d0222036c2fc8003057233ec14f861f043a049216bcdd30a16144492242b9849203540118393036619f214cc1e90c85092601180d50c5e1d1c1c281b30d0108b607480e70536187a0d9c1c3083d042608685730aea18846f9864281b7035408685f90c5e06b475383850e8d0356011810d0bf2000c00380a50146036c3108573103e042406a873108a606cc6f9867c8367043406d81b30aee15cc56c80d5000615d400386430c92198499b80890776066c0c240d5821a036c2ba85770ae606cc56c93490382043406d85710c5e15d4364816d01aa15dc2b985f902120e4c29e80030c42207c2ad802301461c841dd82e90336061419a89cd069a1f140b988d316fe374c15781d881ab043406d80230366)))) (q (q (ReplayFast.packedGroup 6 0x1bd62548cd507aa18947a780070dea18ca3abc09d1e9d1d4e25493e28e8b205440687b9116a017c09d865a8407080c10282c88e7f0afc164473984624bbc737473781a63622399ce7b19d63c8a38dc815101a1ee442b92d900be0f7c01081ca8e1f2dec88246e785fa04aa189c71f0626351a14ac5252699032614a80c88d8b003c0ee46c3809a063c2588d49017206a42de46b78af20cea358c6930cf51ab60788fd08d334afc22d8e7e8d1b32a4743840a8b63013c2d8466380464c72286c4131aed0f86286841107c1194e3fc88151a79194671e89c08c1711746ef8d728ac700342b1460190b2386a2edc577107d17462ba85c989be20fa2e1c55f1b0516a61848d4c8b4301dc58b459b8bd206522b3c04b017113ce18184f28417082c0f7456387aa328217bcb0705ee05aa257c4af0675157601587648a8b12b419d453f8a7e151467886b31a01151635886af19e514fe6618cc10d5a32e2297c52f24d6167c92d452f8b361674931452b82f200fa28bc587138d144e22d92bf07be14042068e0c8a0b008c1e993648a0717f40f344f78d2e191227ac5790f51106e591841b200a0c9c808415589e20552054c0a91bfd13ce14781ed043d0a461468291192912fe172811e891f1c44467864909c210e2242c37d0ac511de351870e85f717c417d44698aba170a0a6c2ef0299119e1e8931c82bb0d1c0ae43758a520dd216bc6ab05ad107e26b88f6883b0dfc3b743dd820e22221d7c2f3075d0f162b485448493140412443b991f2228a1cec3530fc10e6e2628de286e70f543d3436987061d6214bc37f052d0d361ea8b4686972dcc5dd43498bfa385a19ac4dd1be50cbe34e8e68857315ec70042b5802a476214cc5ef256509de25b840684770d6c361422f8af20f2a0e4c69f1cbd0636388869d0d920d8473d417984a60a54373403789c600dc789417584661fe440a81cb039e089c11282f304f60abc15a836f108104362ba833a81c3137c242847f00e24d32055c38f0712045a04ac6750c85008e070862f021a008c2ba85710d921d7436681c1012a0c241604095821a008c2ba82b88047008c34a8023012a0234086833b02f205cc018c1c30319008e08680ab006210d411d8095011a19e43bd81c315e2008c0ba92b505ce04dc08b40318062191a04ac031021a08bc0708023021a070c00380950392137419d883f0bee05e414c81730ff632fc1c18e470526049c13a41c9812a00c4086809d0a5e0cea04ac031004604340038095024e072404e817f0c8d07260038023012a02e413981270f3e043439084e50ce60cec2eb85ed02f20cbc19a82c9027207a41a54095821a070c04a833b02f202740b9818d87062eca04ac0e1012a3cec003844f0046000c0e181c1097a1a5457886790cfa1dec95a8b65036609d4173808504ee0724122899d13f2245c50289f713e217a44d3818d06ee1fac02d81970272061a122ce31046208cc7de423b80620434117c3c70bea2d720e4c1c120aa41948348b931f7105d633e84e5021105ce2fa8c42825308c411c90688063008c086862f000e04a401885f506d20cec39f837109b2135c269867b256a0f1c0018095000e0214070875d048a04340e181c11852190c5828e01058615646cf818900b605cc31c8fc301de3f6a0b9c1c11b762e347e540318252008c08680070e421a0433c828f0c7a354419d85d70bda05e4197829906920e0c19a82c9011a049c09c821d00620e6c03a81748253008c08685f70ef61ddc61a833b025219dc6e186d4825304342fb833b1af2008c08685f706761f9c0708095048a1ddc61a877b0006001c26c84d30942021467f8117061e04a4164817300b634dc0e489e301de2c6a0e4c9f113d608bc0c6417381c20d640c185b50c5504a60118c35022e0c3c10d813681d727b44a2810b13f5038607081c902e603ac011810d069a08ec1b48129083a02720b9c3b102e50d36086839d03920384317873d18ce1cfa0e4c0eb00461ddc61a8dc3021a1ddc0758c350bee008c06d81c8849309245ec86ad14790726289833a81c303ac011834d01c21ddc61a811681c3008c075834d0392043401180eb01c20d3414c83690aea045c66782ba86d3001c19d837106d20d260e1834886e312941b98126869b03840758023021a070c0038577061e0d346ec81270532315433d8349870630ba14cc10d0bea0cbc1a48298869b03ac011810d0bee1dec3bb83710675038608680e1047615dc317873f004603ac1a6811718960ec41ce434d821a15d4667423b8c5e1d1c0bc80eb00460cec1a683b1077a08ec1b8439d9a561daa070c02302f203ac086877b0eee312c1b880e086eb07040b6828321810dc66258dc30a250db63c4878b15b50d2e0188175935e2a5c38d817481d7043407583c7069617dc094832f19aa1daa018c03106da065c3f587ed110e241c3b98aab16aa2b42018c9b1137617145aa843d0062220a1b6c1b1073a0dfc1bb8aab15ba2b4452b84bf12e60c142b789708697043407585730676001c1e384e1110a008c65a867d256a144a18cc0bd08c21f22124c6b317b103ae011810d063209241de8d8506961a4c3b580ea8697361418c8023021a02740704249821a09242bb834b065e361419d40d9800600fc43280d913850d2e08682490aee2ab4164877b06da0cec2fa834a86db) (q (ReplayFast.packedGroup 6 0x288c225857b0d820cec3b184d72701112e18b8a1903aa227c31786fd0e164564194921887fb008c1f484250bde18bc2de84fb0b2e127419d857b01290c5e1f48425004617b42de8317093a0e9e29e833a862f0fa42f6842511ca07543178023000e113c30a8317067615d420385c708aa18c432186490d0607d41d38475110231e41198d10874f0fa42f6833b0c5e008c2de800309e201b46958488862f001c227824789ba19e20eac3e9084a227c011862f0006001c2f885bd048e13c4036844b07fa113c0ea84470b4e1bbc5e841d5800e10941f48247113e18bc01185f10b7a000c278806d08960ff42278bb1074e268418b913d20c204f4084897b09be01d40ea4317913e18bc1f480230be216f4001824709e201b422583fd000e10942278615080e171c508841317620e9c50b8329062e412408484df03aa174403a85db144225ec45e894887fb008c2f885bd09e20a6433b83c71426285c1ed8a10848f0fa401185f10b7a1094317800709f6091c2e3858f089e19dc50c859707fa28422cbc4d50d6d163e01183e90b7a18bc27d82470b8e239421281c1088a08bc2cb86270c52163c440841b04a608e464e459780460fa431784fb048e171c0e0851b02da234c950458f8046070431386291102106c129923c87d3109444f8023045218c431783e91e9e1b5c2cb8a650b1e0ca4688458f804608a42cb8a6511ca1094003845108a6227c0e1913d2256163c5008bf3159e1c945688677143612c413090488b2f227c21283e91e9e1b5c29781c31152070c2ce863923c5163e01182310466106c08d888087d3109400383e90c4a1b5a1f4c007084a1fec2bb857508a60f1c2fa8bef0006207c297889f004608a40e188a907d2299419488de87d3000c003859d0b1e165c92292130652296c5358157081e03bc1f446d7884a14bc44f80230452453c2e392510b3a2992297c62f000e1ba427f4425913e008c114862f084a1b5c29788f90dea25d446e914f1716483a46ec62f09fa15c461346f5884a23e429786d7113e008c11488dd14ca171c250889f0a5e237421288f912161b5c011822914ca171c48a816f0c6e1bd4934490b8dae008c114842511f229942e38427084a23e429786d7113e008c114862f0bea13fc46e8a650966171a47cc023192114be36b8023249e14bc5f885bf12151b5e36b915111ef03bc86b46d7884a18bc01188f712ea17d42df86d691ef008c2e0852f0daf18e448a442580461b5c2e0852f122a18e4212452f80461704114915111f214bc5324425913e008c11488dd14ca171c203840b0ae6109467b46d7913e008c114862f0dae13f447b890b122e297c532859f087a453c52e8bf1045e101a48bc62f09fe13f42b880230b8e2fc461d8406922b227c0118229038644ac5c59224921718bca13924e91ef1b5c31788f711f218c4688889f004608a40e18b8b115123e644f91510652484247bc6d7004608a45328639113e070c8f0859f22551b5e01181c30b7e17c42f68bf117fa1b5c8f08639249d1b5e44f802304521b5c5638a630b8e1c9456288f9065e18d447b46d792161b5a487c023045229b454083f90b8d242e44f802304520cbc47c8905121e242c536490f804608a444f890507fe49543a58cd524a5242e1ff85c6920b297c5558725155123e60118cd50ec51b5e44f8023045223dc47c8a5f15561c9437186d7155229245538307057123e60e183ff0c6e477a47bc1c3186247a247ad1e301ee44aa474c003269a0fd42b983ca91a7239444f8b850652234c16348e5804607040ff919891bf03dc90948dd8b32167c8a948d3856e455a466c1c102da008c11485c7084628a2454c6392255228e31a9274873f0e7c450c62f074614f46ea489f8046456c07790e091231a9427e88031c3d1bde2fd86f69113117c11b81cb0ff250743dc8873265906ee35281ba9107070c9d248819102220c756914691070c94191918091034854938832922a921de2a680ec90cb155c08f484d89c20cea2d3c6a5168a169c27e44af809232ea0f5c1eb26f619aa24fc49f095d212e2a481a90729187627280b48783005402483c0873f113c228849d0ea503b61cf811e80e30cec2ba857b119900b614d84df00e200b407645c78b8e483c6d891408b8f171c426832924b1171e8a7832522dd05f6052803c828b0d4c2e38145109618740be484d864e0c8c9164841908240ac11891c8908308dc3e18ff28aa308e415b8c7c82df15440b7482f87ea18549a642558842095240ec02326c9206e236883f0ff508b6011895c80f301e411647e19f5602f484147dd912205ea3e7cd0d0a9e140440d8e1e8c0321d442c93dc844721d430041bb8a9606ec111442798e6109c20447c98a820cea37bc6f71d051f1e07a87c581de43623abc4610ead030e23080c28f8708e4119900c8f5348ec3a592368187030c1ef479d8f0609d4340478f846e33423a9c5a70675189e236833a89533394225c44b06520c948a6444ba64a44fa1d2c4a90c4e3d3c3a983a5080e15cc159833b091217b422547859ad20f7a3b7c0f321311dae15b8cb08ecb03cc07c80f721251d6607990da8eaf4bdc7394245a41a41bc13091dc825309147dc812920a9154e203840b0aa60f2a37ac0f722b10e96254879119aa1a3c3ab86f5088e0e94397866708da101c213c4270675) (ReplayFast.packedGroup 6 0xc8c193813f095e26c409e898707de28bc15690d08297060c0a580550046061c0ff85c103aa2a820ffc0232296070488c8057045218bc5fe81ff145e324c4828549257107fe1569090830f060c032802300ae070c19281ff20a644ec1308a1516ca4ad402b802303820b0484d82ad145d060e03280230306171c02a8057030e0a841929053092245d2150d0470922450a0c3c02306460c9c919849120d9060e62f814b80ae03d40a5802300aa019402b818305420c94829818722e90a8602a80650046411c8a1818789224e2c2e3418380ca05f602b802302f9052e01180550b7e0194550814b030607520a5c02300aa16fc09f8aa100ca163c02b862f038613f427f83a30676052c8a590532276098450a8d51004601542df862f09fe153c223414b8046000c00387290e4e2aac5548ca9192623f41508a2e827f2a8402a80650b1e015c191814b03aa164c4d84055800e114c2c780550bb617242f885f307d2047a02ac00708a6113c03280230386070430d846f09ba137c23684db0b7a094c20d84070b8e19f45b28679030e111c2a787c11936015447840658b1e008c11480070382297c032844f08a60e9c507859b027e1724237846d0b2e0c5a09fc065000e114c1d3813e8b93008c31785bd07460cea2cbc22b0816001c22781c108de137c23684db0b2e1f022cdc0070382176c2bb881b08de137c129892113e6165e0498128874f001c0328453089e008c1148a5f0b1e070c0e08b65181e27cc2cb8679074e13742ed4597800e008c114800318164eac31781c10be20e442de81b3074624843148627012204a21d3c00700ca114c60583a680cb008c2cb80650b7e0b1c2f8859b074f0e9c08f459b80ca008c2df813f8be21a02032c5970b1e01942bb813f0bee0cec2cd85771af20cea2cdc5f700464ad422383910dde1b540a3413f804608a45328a5f000e000c2cb93ab0bd229bc340837f256a0e9c52182b9120e1fb409f42b9804608a453280570c5e070c3b9930d0e461b4c16986d914da3a5453582b909f904fe0e18b6506fe008c114859b027e06144c040658b2e047c1f485c90b2e047c0e186f100ca200416a84f680cb17242c780230452297c531862f09fe2994205806507f2296c2c0867d0efe21322e4c58f0b2e047c18281c3184a0b9c1c686808b2f008c11484af14ca163c2c981d51d4e29bc52f862f0222043c2058a630e0a290c03286e30b4e165c79f92ac8b4f414424891728b2f2e2c2ce929e8b2718bc08884fe8b1f1094278c4450d0112be01185f30b7d11160e180ab187910960118ea707ff0464654811687d31a041d3c1c316ca4ad44028678873f03d402b42c7804631a20eac02303aa2ccc8a541d5988a008c59b418380ae008c191817d81f22c2a0b3c0230b82015c11481c31d2a489453283231cb1015e0118007084a0fa40ea825b00ae059c227867d0d0213742f8833b114216f20b3c05707d2109401180070bde0a641cf85bc80af075412d83e9084a008c31783a70b7a0ffc24f83a303820b1c1f4802303aa096c1d385bd084a0ffc24f862f09f6146c0b68597053208a40018007088a05f405284af0306015c52e8a5b02ae248451481671301015e16383e90046075412d83a70b7a10941ff849f0532000c2578183038218bc27d851b02da234c20d8a2d12fa015c48e4445858e04621ffc2c70c5e0fa401181d504b60e9c2de84fb084a12ac1148007089e02d42c7822f09be296c52f8a6306760fe428d88cc874f001c66542c783aa096c1f484250046001c2f685bd058e11141d380b50a7a17221d3c42507d20b1c22281d5004617b42de84f104b6070433e868109ba176c2d3878307620ecc16081d5030a27341d340eb81d6096c110891307fb29840858a28874f070c86090b104c240e2163c42507d2008c2f685bd074e001c24e844e83ab0fa421280230452001c0e081d5058e17b41fe844f07fe15d440d86290b250ffe1f482c7000e10941fe844f07fe2f4441f43ff87d20b1c01185ed0a7a16f21fec023045207541f482c70bda16f42788a610c5e000c036842503860a641e3849d14ba296c19d83db0a72477431c9240858f008c1f484250c5e0b1c1fe85ef093a16f45eb833a87fb0ff416383ff0c7619e22c9c25313e6164c8cc8d032359164e235921504724012235c2330462406a1ffc1d5004608a452f8007084a113c53183e9058e164c44f862f14b60fe48a7920f1ab6205442b83ff09f603dc92843ff88aa14042bd80f707c64944920846b0ea50ff61f482c70b26008c11481d514c6283c212862f000e07042f886770b7a113c52f84fb045e15ec52d86270c520fe46dd831784a627ca163c0230452075450783e9084a18bc00382c70be219dc33985bd089e13ec1178642858f008c11481d514c6283c1f484250c5e1bf42e582c70bde12742de833b18560252163c1c323d2102c62941d587d21094317800703aa0c5c1fe844f0b1e17cc1ff82c708971bf461242c7800e1094227858f0c36227c01181c303d219e431d844b0cbe1d8c3b48cf50e220ec417382c68897102c0118229120a008c2e3844b0e4a243c562444b958e0fe454142c783d20fa444f81c105860ae471989cd058e43021ffc023062e0ff420585c7142a0ffc50c43fd862e07541f4889f004618bc2f782990b7a13ec1fe8a250e4a))) (q (ReplayFast.packedGroup 6 0x16fc2bd849f089e091c3a940c580aa36340118229038616f4532818f1c2101c63b6801d0da60154011822904b60df44888681096212e447c833b14ca17749868903267a1c54011822900aa12e419d801d0da618bc001800714d61bf42bb80c502ad007602a8057004608a431781c1003a2c1c5378145141e362c488868106fa0cec25880a50ab623e44908a65036e09f40388a43022a2a14531897505d207a4180911f14d6172c1418a2880e3008c114801d160e29bc0a2868100aa12c447c8a650bba283c6c589110676156c1be867b00ae01c416982cf03ca4c344e989030c7a4cf43868a6a80e3008c114801d160e29bc0a2868100aa12c447c8a650bba283c052892104fa24446c5808d090a059c36c807114d505160118229003a01540578a5f01462484262808d0006001c0a285af150a24040ab81e913a629ac143887a828b008c114801d00aa02bc52f8b0714de02345218279052e0cec4738a5b028a298c3ba93ff02b505160118229003a2c1c53783790006001c088814502ad0a5e0118229003a2c1c537837900aa02bc52f80a3124213140db85e70cf21e1c046800709c2137452d844f14ba12bc53285c512e6170c2b68a630222254213cc01d029706a402a401d804608a400e8a6f0296111c2fb8c248297008c114801d14de001c00193ab00aa283c05c80b10fce12c425c8671089223e4741878314d2156c53283b3076a09fc2ef80230452290c507837b00aa023402b8003000e07040cc87e90fd61f444118265059e07944e98351269e2bcc0ab401d800e008c114800327560154046876d0bd60dfc19382970fd61fb441189070ee6007450780b90fce19ec25884b911f20cec532872314da19844f9827904ca052c53181190b06172a0a5c05509720cec0118229096223e453284b70a7a382a00ec007004608a400193ab00aa02340e183270296290c14b87e90fa21fb41bf8787036207041c48c2504d60b9c6258113077607a418089d302ae29ac514856f0dce0ebc3f2801d13e626044908073049d052e00380230452000c9d5837f0bd61db402a808d0dc61b6414b8a6314d61fb42ba81e9120e052c0938371014e0cec2f6845305710c9e00380230452000c9d5837f0bd601540468e78855315f45ea42838f160abc1548e8a83cf059c7058a64832b070c96d41878b02160c3244183989619220a6c2c10d99052e00380b90fce17d419d414580ae008c11481c30ab615042a1853d0ae215d42b985bd11d229ac52d8a650db205140a6814b22c24a2c2ce9282829b45b494d859d252d052e17784130d0905160a691f5082647f209fc05700462c2c1918327247503562668b6280ab035402a818700aa05141e38d5d028a01542fa80d5027e045c0d683b507660f1c19d8a9f0aea06520a2c0550bea035409f8117035a0ed41d983b1078e060c212814b0876015c01182290c5e000c0e0934f007a267c26c87cd06760b040c28053114215c42ba86cd139a16f43218f390ece0a0c51b8b710d0e07642ee8bd904922c0c0a28988827f01541e3814b01aa000c0f384d909ae04fc01e854f0c8e0c0c9a583b51895079e02a85f5078e060c19d88a10a82150c2ba81e7060619220f3c14b000e01542fa80230b7a114419d85750ae20f1c0018b99045218bc0e181c105ce0ec41da81950b420b0436688cd0c722a1a0cac0d50006070c0e0803d043e19220c1c14b01aa01540e192b5093a02ac25681ad0676046408b816f8a860b9a0a5c0d500aa052c0b7861b27ee046495a81c30156045c17386f30e9d05be02a818300aa03544628055029619dc06a816f03ce30920a5c0d500aa052c0c181878a0604620c1c5f50f9212ea0b7c62f097605bc37e8bed0811052e06a8425030e015206ac05501aa17f475393f70296060c0c3c4d70cf5052e06a8ea70c5e01542fe8111021e1c141cf8057093a052c19d852f0a6605f607c917a81ab0e7c02a818702fa035424e8545244a15dc2c084090c7245020bec18700aa18bc33b849d095a0cec2bb8583089503560c3839f00aa18bc1d380d502fa0e8c032849d0675035601182290386283c06a826109b2052c256852f14ca0cec89985770afa06521d3c39f00aa015c011822920a60c94256849d02960cec2978a650aee15f4827819594c613ac5304187873e015401182290c5e000c00388f9030e0e9c9d58a65141e06c42ef837b07de413482981971c0e16642c593c7211201944ba819503060f1c82584bd09b2135c52d8847124229a420a813a87df0fbc0c3802304520e9c507805501aa098426c816700ca060a1f7c0230452015447c83a714ca061c1cf904703aa035403284d903050e9e02a88f9073e008c31782a102fa509c0ff4187873e01540118187032a171c31c82a180ae008c0e18e59244907fe31c85c6832b12cc2508182830f008c114805511f2299400380032756061c52e84d3030601942598e0b02cd061e011822900aa19dc537837f036219d453488f914ca17142648195030e24820cac67714de070c95a8b6509b22efc418818314b6290c2fa85c314c5061e011822900aa19d4534867714de0dfc1cf828b0992008c114805511f229942ef8195275e1faa0c1c33b097615dc2c08408829717bc2e4413f8046001c30d85bd17dd01963178dbe80ab015c01181c100ca01540c1814b1c92) (q (ReplayFast.packedGroup 6 0x742c08ae9023206740ad862f028a008415d86fd0ce219120adc62f038619dc95a86fd05cd05162bc862f0d9a00741e385810232239c57480230c8a19c437e8a8507761d9c09fc13f028a052e1248bd90d5e2ad20a2c62f0dfa1b340ab815b028a052c3858a1882b718bc37e86cd14c6172c4a883fd2221055e0e090cd242e0ab48d0414b8386052c8f3826120ed052e011832501e2444a0a2c02324e64ac4192923e827f28d45148a31141a185c5208a3f04920dbc2e6815c8217135400e80230386001c0e0816916d6059401083bd0bfa087c21b833a819b118c1ed8878818b007400385ef0bfa05aa032c66b0a424da202bc0eb1226285c0858a0c803f28444a4801f1231015648988d5085e281a01cc1c303820a3c04a81e9043d008601183b307760cda00ec02100aa00e405780c5003a008c02b83c70232160431c84a30b8d015e02a8039018a00740118c3903fd00e600e8023027e0514062801d004600e40fb80cd04ae171c31c80c4807301940108055000e070402b803909e606a46a5403980ae0084147803918b2019201cc30f0071015e03280570c32031400e80230aa607fa02bc057029603d402b80f12121052e4eb8007089e276403285d7003a0154046805700460c6c191832522ea10f44ef82c7095e17c44cc89e91c0a39c46894145803a015c01181c11c9207e45d040cd803a015c0118ce91ba23e0a032c0c5003a008c032833b056607fa032c0650042015413980cd0046007409fc0c5080e07fa06ac0230cf2190c38a8782819b008c31781c10afe18fc21b85730cf213cc0c84065803a015c03281e9028e1924066833a80cb008402a827304d6096c00e80230006001c0e082c901aa028c09f833b0d2a36148f784db081a12a4610841b0832094c44082a30eae019209fc02100aa09cc0e1813f0c9215d438a8583109104fe317857f11ce15cc3228a850ce61bf206ac02100aa09cc0e18007016604fc19d80d505ce150c38a81190b02192209fc4e31b09035601080d50aea1c5461240d58c9205fc08f4065818a007402b802301aa07dc32286470afe0cec21a8ce91f050086032867d00ae007409f802081ab007402b80230382035209fc0c5003a008c0ff8055004618bc25584a30a7225d206ace4922310336615802080e30d84066406580ca01c4011801d018a109c0ff4071803a015403880650676015c29e8020818b007402b922506460a82032c055003a015c003814b017201940104071800e135c30e402181f204fa00ec055004618bc00e80c500e21dfc3c0802112220cec2a18afb0321008602b802304520314521805504d6007403887810efe18bc06a819103d20b2419f815b0ce629a43c68157028a028c49081b7011a059c4e982ed106a0b449128afb06760704774813b1192232c010874103f6296c2ca84db00a608c420c831682cf24e49a5415b804608a402a81570146248400e80710efe18bc062878101aa064457d833b028a19dc52f8a630bc219cc53484c3011a221c4d3815b0655055e011822900e219dc52f80d514c6178400e877f0c5e03143c08191148601540468003000e4eac1bb81990fd6221c0ad8a5b0afe32d419d40d5804608a4038867714be19cc53484c30f1a00743bf80c514861b4c02a808d0006001c3778a6b05e203549d580b3036217a41bb817f14b6124c2b588d911c64c0c9e388af092e065c21d858d0b7e299206ac0230452007403886770efe01540038bb11c5a16f464481e680e3008c11480c51486007436980550c5e000c0038a6f0e0a1bfc3c3807106f207a4507826b04e60b2419f80d501460444057892102ae297c33c930f0c7a274c57582ef12120a1c6c940d5804608a45378071141e0314317801d0dfe1c142ba8a4306f21b4c02a808d0006001c9d581270bd6029c9868a5f120e1fb424640c5803a1b4c02a808d004608a4001800701aa0e640628a6b02ce32a408a8a6f275617ac73c40c5803a008c11486f1018a29ba0b3c0d5003a008c114862f0e0e1bf40b386770ce2283c13f8a6882cf008c1148a5f003a18bc38386fd0efe298c2b080d50da60154046800704f2296c0b38145023232d42c0833a82cf283c33e827b0c7e274a0a2c055004608a433980a314d20a2c49040d5803a1b4c01182290006001c0a28a6f19521bc45318a6b03ca043c0ab82df048e0bf40da878b0ac200743c0877f0da6015404680230452283c488833b01aa297c3cf85e105920cfc13c8a5b185615e42de86c314c229940b384eb03aa14d412f8d93113109e62f083f902b6225c29b40d5836a1e2c00e86d300aa008c11484b10ce2029447c8a691242299426880d508d2296c2bc8a6083cb008c114801d028a29bc3788a6b1952298c2b08055000e079408c8279017202c433883510c8909e600e86d300aa008c11480070cee19cc52f80b314d20d4426189d3167a1ff20f2c007004608a400193ab003a051453786f114d61e2c6548a630da60154046805705d20c141808157145207941bd8a0f048f19dc3398a5f14d2130c5b141e58bca06c40cc87e9278e1f446ca82ab1161051600e86d300aa023401182290c5e000c003876d018a1bf408a93ab0bd60512062c055004608a400e86d3011a000c00386f314c6178c06281a9275605161bf8e78818b1db402a80230c5e001c06284ff09f6) (ReplayFast.packedGroup 6 0x1c4020821b059206940b285ed023101c600e801f03820b0c01b86c1139a019419d8bc503d2000c9a6802300b21da4003807126960a6c31e8bcb076a4d143358337090216b40b440718006001c3238cfb0cc2197c041805b01d501960e1871c80b300dc00e81c3000e0d9c1ad816302d217cc3894037803e0074011862f000e1d9c3b183b106ce0d6c0b181690be60cec2bf85750af613ec2dc844f0cbe035200fc01d0046070c00f81e9006e016403880a500ca033419d857501962ba408c811d0ece1d8c5b28a850de2192a066c0d1006e01640018071003e070403282c303d2008c0e184d709a61364066866b007a016c3b187690d820ef44e6821f01d72aec7ac40d1806e0164001807100ca0294011866106ca1d9c065833b09b200f409240cba6b2007a032c071014a00dc02c801f03d2019406887030195034603880a5006e016400f81e90382094c06580cd80e2000c00384d317c10196066870300c9033603880a5006e016400f81e901970cec2ba8119018b047404ac71515090196038803700b2007c0f4848b003a008c00181c309ae134c26c936f007a016c0328613161e403c801841f012a4d2c08c8117076a1bcc6254071818a00dc02c800300e217d400f85750676136401e84d70509031601b8059000601c42fa801f0aea0cec26c803d09a6135c0038189024a0212038c03700b2007c0f4801d000e046408e819f02a62a140388bef075901c600f81e9006e016400e8119023a2a14378819f15d2102425d84d7126d00de00f83c7006e2fb202cc01f0b0600740118003000e03142fa81110676135c26984d900b2020c0b180710e0619ac1ad814480e3001c0628111003a01640b28163003e160c2fa833b09a613645c4823b00b6000c00385f50676134c26c808309ae042a02cc01f0b0603142fa833b09b2134c26b8111003a18bc001800701d605ac038818106c60d9c1af806502aa19ac3678199098e0162038c01f0b0603142fa833b09b2134c0f48003000e07040388189010a14ac09b4071803e07a459c8583018a17d419d84d309ae0704335807109ce093a038c01f0b0603142fa833b09ae134c335822b00e2193400e8111000e03ac0b5858709b212f40898003133e07a42458053026e006c0658923125224cc492891d0c9e15940bb83db019a096c20b920c819706dc0658677029e0a2c34487d501a1053e5588ad714fa26fc54887870bd62e02065c0cb02ee26fc0478a1e81d7007c2c180c50bea0cec26b8111003a008c1ac8159066e311c1c3867a818b007c2c180eb067600de062803706b20292075c0eb003e160c0f4801d004618bc00181c3000e070426b84d309b20fc401f814f032e33d40bc936f273e062403283b106b2066402c84c70d9e0b2c29182e709fe054c08f4059923a27b402c8a2c8333008c0e08ff520362c3c7e882ad1451065e0a7800301d6136401f84d307e2135c25e801b003e160c00e8139004618bc0e0864d0e0619ac038836726e20b0c27d87670192014c736836b033a309408f838d005e05dc5608ad714fa26fc50f89330abe1e1c2f1808f0b4a2b820bbca0b0d1223243a0887d01a2248c49488a51249053e00180eb09b200fc26984d7000e0704041814f0e0619ac1b289aa829f000c00384d309b2020c26b801d0046070c0e0825300b6042c3b483b106b6058c0b4819b05f62d9433d410b8382094c0328fd101e22d6a075cbbd003d029600e8007033e17bc0b240958316066c04d8fbc80e3134c26b801f00461c0c3609380806f0074011819f018a047c1c08336803f053c01b8003014a010410e810b014a10a400180370082065c00f829f003a008c317809501d606740cd8671059230646aa8181056a3ce40bb811d195615c403889cd0d9a0dd43b18199029709240a58a308333070c47f904104c242ea0bbc62f022a1bf448040eb803e000c01b80a50082070404a810b0852007431780070232045c4cf85710a8614f462582bb0762058c59c86cd031201cc54381d50c72108a052c01f032e00dc67d80a5022e192401cc303266d007e0858037004618bc00181c10332267c2bb85710a7a00f40da8039266e4adc1dd80210d9a1d9c0bb81d51496052c00f815701d607620eaca31145228344f6822116fd06d601b86488333065c01b862f029e046408e86710dfa2404324414f821600dc0a74197806e190a0b3cae302d5042e01b801d0216067c0b3410b806e042c0108196821700dc0858197818a059a085c037021617d40b3c2eb0675056e1da83bd066d05165bb83b5066d042e317811f05761bf41dc8448806f007431783c709aa00dc224833b0dfa067c12c80c4806f0f1c00e8139004618bc00180070b0215e461588e715d204640ce815b028a0c0c62580370da61bf4575867102162b0c4b58ab502ce0d2c0af8153010618140cc899326422d3451e410b803a0f1c2c08ae9028a303460c811911ce0c0c0ce8c4b0da618bc37e867102b606d4085815f086e15e42c0934b1796065c11e895f139a1e8a0dacde70af2160400e800702a2054c228807f03322ac45308a1712be27ec13f836f068626ca0ccc437032f30ac2bc8581004618bc9a58431077a08f4366876716fe092402b81d882cf379c5618ab515a62b3449a84d108d10516473857903820514180815d80e20b020a2c3c711ce))))) (q (q (q (ReplayFast.packedGroup 6 0x70409f816d024a28fc4a68a310ad217340a59109219243643a68325145201fc4be817b0fb2224c0a780eb05de0f120a7c01f145e07a457c82bb146a1b4c2f0853480ff0074011815100fd052e0e086ab02da28c40f4801f0006070c28380f921a642c49a6857f17460cec40c812b8c724352092c02f027e03f435581c11b8a04ac15781c32162070431b8639024a437a095c1c11ea9049637c842281fb1aac01781c102da015c092895f01fa28c2092c02f0d56015c09f81c102da0494288850b0ed600bc095813f803a18bc27e85ab021a13ea095c02f18b6007c001857f0aea101c9a692a124ed0496355802f03d2007457c8119150a067c1d640eb944e29543598a4c80af07a42bd80570676363c2924057803a15ec19d85ab0a4900be0758057006e18bc08a812505be00bc36484fb02ba052c3878b8f007303e45be402f80ae03ac00e819f022a049416f86d30676156c00f803706da07042bc803902da2c5435581af003600bc09f859112c6256c4aa896d025624ea09fc36d003e2a9c4c98ac314fe2b6c095c5e10baa2da201cc0eb024a1b4c00e8057033e0cec2ad801f022a102c0cd838b006e18bc00181c10d962c6401c81b305aa00f455d8a4b027d00e600f80eb00ae045420580370c5e1b2c58c801d033e0cec2ad819b0006070433e80390082035467d82f914a204ac52587d3145e283448e87a1073500e600f80eb00ae045420580370c5e1b2c58c81250da600740cf833b0ab6066c1c581390006070401c860d053a006c01e80e900a6060409f842305ea326c09581071a76336a09fc01f254228bc51e8a2b05fa13045d74125803a015c0cf833b01d604540cd8037003e008c5838901150a11140108301151a04fa075c057003e0074011819f0336047419d8543160e13c2068c6352221032e0e0836300e6266a02bc01d0046001c02b816502d601fe1ac80ca80af00dc00f801d004618bc0018007038204642f68799105e034419d86c902da052c08b80eb139a05642a1853d0b72113c03f80570712060a02bc1c102da075402b815681d7437407c853d220903560e0816d003e102c4e78ce1084503462f6831e819b007c00e80e72796159a065c3370702045a02ac01d000e481201bc0cb01d6049419d816f0af2008c01b80551e721da202ac023000e007c06580eb024a034400e80d502d200dc19d8783019a058c0a9816f0af2066c0a781550b72113c5f984550d56324c28083d90da6156c3a48003038607041de8b650ec219f424486830c92321c0fa801b00aa05dc8cc80f1213d05de1f18c7b10a62e0c4558656829f008c0a7416f806e032c07581250676008c3c1800701a2007406a816302d2007c31781c31a1a150c46d819b0b72113c0ae86cd0ece1d8c5b2865f0cf905760e0815c82a718bc2bb810f0e01035601b80cb01d6049419d802319ea03542bc8f3881ab00dc06580eb024a0cec011878306ce1d9c31786cd0a8618bc0e0870106020b02066c0230196034401b801d000e0704066816906ce33d406a82c106121bea06ac0230196034400e8007019a05a41b3876719ea00dc075812506761e0c31786cd0af2007c2a188db05921a4c06a40cd82a6032c0758125004603342dc4153806e032c07581250676008c3c18c2b02aa053e79c8762819b00dc06580eb024a0cec0118783019a00740cd814f06c20ef40118007003e113c5f980cb01d60494312801d006e0cec3c180cd02a61b4c2ad80d10c5e070c0e082750a8619f4380865f021e1d8c35586cd09ea147c324803900360154861921d241a24b48cd405580aa244c42f8591085d053e01180cb000e007c227803703861da432f867d029e008c06580eb024a00dc19d8783019a066c00e40cd81a2007c00e8023000e03340b1836719ea1d9c0aa85b9280206220aac62f185614ec1d1851b0b09053e7758274824b17fc2f880cc81d7007c00e80eb024a17e419d8577033613c20a2c63921f1049609280eb003a067c5a4413381e6437a092c0eb019600dc00e8133060604940cf8a94826718bc0e182e7022a1bf2092c0230c5e0eec18086cd0ecd03ae06580d1006e0074011862f0386001c0b183670ece049419d80eb10121b34099830102dd04ce06d80eb8c5e03aa092c0cb019a00dc31785ed01d71bf40ca811e81a3008c5e140cd803a008c003816502d60d9c19b40cb803a001c06580cd01a20cec08c85ed02d60e0462c40d1819a032c06885710231034601183b10ece0ecc01b862f03820532066c19d0039032e00e819d00460ec43b38769006e007400380cb019a0cec06880eb02c605ac0c485ab16f2148a075c0d100460ec43b380cd0ed200740038381023e15242f6852302ca2de40c440d180460ec43b3862f07c9033631780cc819718bc065833b019b15f415486cc81970ecc03ac619026d016600e819f0046070c00380cc806f00dc065805900461da42bf833b003a067c0f4801d0046070c0038075019b0cdc1738e3902d501d600f8792806f008c02c8769006e3c240f4801f04361e4c1644065803e0074003905c806f2ef401180590ed200dc0f480650312032c38c833b019a01d40398482819b008c3b48003038600f4099864726960ed41738c5881971c4401b40a5803e00740038071834602ca032c0370e2200dc001805903d2007400380650676) (q (ReplayFast.packedGroup 6 0x57e0018b5682bb000c6be415b8006149a0acc0031c51055e001938882ab000c3d34153800618ca0a1c143005d054695f814f90ae05d20a5c2330221052631c93ec828f00bc11688690287000c3518494827f050c7c3412588b61f3a086c23304c2043200ed123003a218a088c45b0e66140434c92f50e920a9c165410d9c3a4b949ed40e381c6453a085c63922b900be017912b01e2423a017c02f0c6e45640be86390cb245b2071c0f121290356210851d04aa4f8c14c83ec8197000c5d4402f927e00bc3b780cb005d03363c88e870c95029607c915a805f02940179125227245ec06a91490062461c085917f01c60332085c45b046645641928e7d167e460c2c38c1e819b4e2c97884b709660332084cf091c9e120a066d3f7019903ae22d8ffc81d303c484b40cda5e22c1c325402f814a00bc31b9117227644cc89480cd01c7000c1eb863301421a841c48ef100fd00be31b9117227644cc894802f019b44d48958ce3211d00be066913b2252445c0179137225608a419282af0d1e038c1528d15104e1e5c6ba40e38dca1b842a692f1160e354a070ca732289036631a916681ab18e48b640cd8c6a44ba052c0a50ede0294065c637018b03e489540a5800602944ae917a814b000c31b895d2265028632586f70f21025608e81f517c901fe78483ab0df501d6210940c80cb005c659405b801e086412b89591ade251c0508e3e806300c407c915080b3000c24a4031806245c402bc003195d01569ca82c8806f06341608e7a806345cc018863522c900c68b8854d22e200c45ef9172806345c431b91311b9e363460b8bcf272a06b443b402f8d4229ca011c2e51e9500862488c752089007e0018562803b116c0dd400b8bb22cd2003c00b0007008434a80030042186c00f801d0046070c33c867d088e0e44003819b04ea0a3c017811d0dde051a017c0210c36008c7108146800f000c01183fe8007000c34a8020800700bc00180210c36007c00e8023000e19e433e83910f06153c01b8d9109be113c2dc8030806f007c33c80230cfa0e44010861b0f061bbc95a83b8805f000c08f802f003e0084003869b09ca02cc0e188010042007c6bc402f8006047c1828021003e186c01186791c420ee2001c0210c42000c01783c3026d00be00f801d033a066c01081c304ea35e2001c111003a0674087819b0c5e00bc38280550042038c001821b18d900be00f80210c360074011862f0006070c0c88895107619f45b28275072e0a3c06c84db26de19ac0c4876900b5008600e802f006e015c010811f02622b52010c01f00b200841f4405b80b6042a02cc02f060a015c00e80070262043c19d85f102d6059403f833c80af007c01b8021003a001c02b8059067603ac08f816b0be20fa202cc02f0b0616040a44057805e070c0e0807f0a62015c0c3833a80af00dc02b88db00ea00ba02bc037005e007402b857d0676067c0764057806e18bc27d802f003e0074011800700ae160419d8065033e309408f830505760bdc3404057805e015c1da83bd0786016419d85830291015e01781c3038214c45de864880ab007c00e80230386067c0ce879c806f00bc2bb833b0bda17e4011801d000e05ac623801f18850086017801f003a008c00380210aee0cec2fc85ed0ace00c6623816a804300bc00e80210b020cec0d180a5006a03b2010c02f006e007c00e8007004200c40f485830676175c02a81a3014a05ac2b383510be2309400f801d0ace032c046862f0da61c14418833f06be02543c480d501c2015c4d68a8314b61c9420e4031804200bc00f801d0c5e001c01887010dfa0c146bf819b1a9236442f8816310620cec0c08131019900c600f801d000e031401881a1017100c60628389006103160178031060a2a140ca4021818a008400f802f003a18bc0cd8d49184a364437e83510ce6191a062c07f004202340178037003e007409c80230b060cec2eb813f034618f42b383830ce6353419b833f06ae00c415d86d3012a1e2406a80e100ae28ac4d68a8313aa03144fa40e1803e007409c8aab136228bc4ec80c513f1035600e813913722b1c51a89ff13ba03160d8819306fe0bcc140935c812b007c5548a81158a015e2af82788063205c00e402f803a00bc04a80310c7a015c09f833b0aea2ba202bc02f03d2025403f801d000e015c2ba80fd067617e40b2833d18b1015e018802f0c82015c04a83850231015e04a807f000607040e1802f03d200c410f803d01d2007c31e8037003a008c00383370c1e0d6433480890232057c229847f01c2015c0cf851e80ff008c0ad4031812a01fc0178037024a00c419d85750af604640018041003a008c0a8815f16560352018c095005e07a40628095005e007c00e802301d600c42b3810d188d00c601780eb00060494020809500fe007c0a5803119f62aec08487111ed9052e3238125805e007c2bf833b0c7629d4092413f803e00740118007034602cc2b38c470be234a2092c02f0afe0cec04a81e9018b0aec62c4095803a001c04a816b15aa02540178575003a001c0b581e90189025601781e901fa04942f9833b012a2afa06ac62f0386070436789cd027e035485d81f7215504fe31786cf139a3dfa092c02f021b046407ec5ed021901fe017807f0d56015a075c19f003901fe07e86ab005e00dc00e81390046) (ReplayFast.packedGroup 6 0x30407c80f321aa2fdc1db85570c6e437a0cac63900b206540d980f11cba43ca0d9ce5d24a1065602c80f901e6397486a415182a243f4078925a82a303cc07c90d6818308b4060802101ab1f1c00e40c9802a32ca060c021011703dc00e40598c72016431b80f10042065400e80c11e56022c2a790f8818303c407c8069a1e60f4c33181b280b318e402c81f70042065400e872100d2383c709907120c241d41e9881d20ee08d483c86a3047e032c839815120dd01a602c81f70042065400e8069041a03240fd80d50466030440692d927b608b47d041fba4263cac2a5821e80d301640fb8021032a007403483d303f6088406a8233046a203496c93db0182198c7d3422187a618dc108c663243107ee1e9863703f3198c9374069a4a6483c03480d50d46032c40a924110ae21cc9ef416fa66a4942060c6bf01aa20541e9825702ba122c6f880c120250326045926480d3494c907823524ad016631c805920e20f4c331863720f101661168059042205d202cc021032a00740fb868f03c601a435181530eee032c3038af100b2490412d8b650916483c0b792550a0e07e422a84830456032420b83330a2d07e6965843e82df1d6c1978cbf160a185433340698042065400e81f70d1e078c1f383d300b21414188821f04c201a433e879303f501a6245816f16ca07ec0fc8333071e01a4115824f082e011c8b140698d1e120c33480690e6a313a0b7c68f0c9605bc397942e843f18dc90c42118d460164106c22d24a107fe9748e1c83ef18e40fb41fb8d1e0e5c13a8d2503f30a3c1e184f717463c22064c3970192192c3c887791da907de010924f07a6198c5c341e981e6435a0f3c0f12079079631b929083b30e5427d41958c7203d40ca86a714e607020eac777069e181a0e1c45d1805070607790d48377135c25d41b58c6e40ba0d9c637220d06be31b929e81933c240648f38835b10c415a41a38c7246f20bac63724d1029607890c8804318e40108cf9014a2fdc24d40a5834600842db8cf91b9618440ba80a4804300841d283d503c6198c43341a38c7203e40d141a5a88e02620d1c0210346013c1d2914e834703cc31290d4834303cc860419f88aa10341158f02833318d4843419581ea03a607b87c4804318e407b802081ab098470e40318d1e10640b7402180420e9401840a58c6e4a5a018c0f524a100861d28da90c6e03d42a79256803b0354052801d0062015c0ca802101c703e4074402182fa00848a982e5273245548ad859901c6453c265825b18ea41242488417045608c4241847d1fbd008607184cb04b6449c890911d22360084754419581aa015c49e914481c7132c172940f10ca17f49fd40d581aa23ec8ac40d581aa18d407140d58efa065405280d50cb2052e35480ca81ab03540a541958efa06520cbc6a70195065605280cb0d4e052e0749152814b1df4052414788b618020a1c267041904fe1098da10856095c33a8646821709dc729863f25f10296052810b22be00748908031027e45f48a291531236051c8b3814b028645da0a5ce7d029645e20a1c2e5099631d495d825b209e08ac2488142828f454c8a2917d07a6051c157815522f104fe8a287770d46306c17292bb16621bfc1158233046215542a1863d22ee3f8423d866a8217015c05240e188b61f5c67340d990e632b2062c75f0591029607080d901c202948b0863522b90296070810b018a00740529187027e45fc8a4915919c6426209fc01d0062461c8b683d7229245641928883230604fc0ca8873087e115422e88d7272a120c1268fe4832b0abc088413f89163c9c2d341118ff220b40e693c5054902960888635014904461eb813f110604440a9413f827e0f5c0f88f4b2576084411588830d1e120c189864309b6239c21c413f8c6a4502070c10b018a007401883c922be03848be914522a604fc3468bf70d1e309c33c413f83e64aec12d822b287604fc7614171890605266138552828f0c940a382cd054a209c41492d9257a073471e943a828f07c40f981f504b60734972943a82874b1409fc4550905044603f81ed014104260fa81088217042c11680d981b245ea085c0c5003a00c4085808b22be04446199144822345e48a982af0d1e3acc27788d717ee1c7c16486fb0ebe07d433381cd08aa377a085cf570039038643f9176818b449489083c90c6a4472017c22710261caa00ec01d018a0074017913280eb4afc20186b8805f015c017401187a20044003401d803a00bc070863900ea4fb2070c01d005e18e402b807522cd02968b7909522d24504671914e803b0074486801d028600bc01880e1029202942cc940f281a122c206844310d6213c6bb8cde81c313a42e080310d3a08a40528599032618e42e38170803b00bc00e915f17be042a00ec03102860384017801d224245f48bb9145046604448bc8e7d22a500760708143005e00c400e8bdf0c7245bc8b49141229e08cc73e811122d5007600e803081c300bc0a1814701c2015c43440e187a6064c070805702a6454c8bc891b094e0abc82792fb0aae20345e792d9027d03868a286a501c1064e1e98154828f44845ef88628287051c0a1814882a3141c0a8400380064e920c8c00315d906260018e24830f000c5da418380060dca0bec00308cd018e001806282ef000c5934175800646e20b7c003101d))) (q (ReplayFast.packedGroup 6 0xba20bad1ad02ea46bc35187770d02032c24591a50a0e2d7a198d2f903ea062463a8175028e0cbe31a926e828f0fcc119924b03964bbc0a34175a35a0fcc8d840f7a5f246a4908924f24ba08cc07b925f065e490c0ba8d08865f07d4663841304263e7a07bd1a9242234240c492430d561c8409c80f70646405a195c64b0d1e368439886691bba199a193c75f06610c8e1389311272a162218fc63524310c6e673926e862f484c02d922e85fb091c80c42a3854646aa17dd1b324364084123926285eb09c4174c19b059f012c2b380b118d607ba06ac02d05d20b3c06a42e9805a0b3c04542d78c6a433a167c2cf04e23682167c19b009600b41678d7f05ae05940c082e885e318d486f42ef81a6003401d4175a5f209c40258d21044205d2016c02d17350a7e07880f5212d0a7614f9386837f0a74323404d8caa432c11c8fc4805b01342588271005a06fa176d3551f510bae07c8132816b406439c9212805b02d401681ee85d32f1c19b42dd82d60cf40b242cf859e16e430c83b685af066c0258b1f1afd0a8e02d91c280db1a9400a806d0a320a8c70f85ab067611e44d142a38a8e0a8c4a942d38b662242168c6190b710b3e2f685b8858f0b7401b42c390c221d442c8cac830f0f5c6bf818706b20cdc1d983b505c20e0c9a781f08577153c26586bd181612fa15cc80309fd0ad62c380b6855b18d48cb409585ca025460d42a3885a2022143c6a505ca153c65342578c6a42b2113cba7035f03c407c90a6833f18d48d8418b8b6602fa076c74b046e02f459d4011809e004204dcde9029100060008cb280f712042414079a81a0a1ca07405b80b60f2407890a680b701e402d80f1033e016421d807b079218dc88391090aae503c7168bf7064a122c81f80ed0316026a0cfc3c9217104fe0aa910680f3016c151813f0792067c0ac8cc919664f8c000848b01e23f3c11892bb1cee045421f844308aa161c03c8164833f0f2465993e3002a122c0789103054e3f3a09fc05b07920f4c09f8227035e091c10788d717ee054c277868f272a0b240cf90310d520c943b086690cce08ac22a91f6833f1a3c1e48f570ebe40b438f86690cce0abc0cf8f38835f016c0d7813f044e0f241e990230462083c46b8bf725760b84777815309de1a3c83d82c9017a0914942868d01420c9433c825b0832122c3b842458d1e3d5c3af871f00fe199c79c81f508aa10346b24227887601ec46b8bf7036b04dc445824d02e104fe02d83c9027e388c77f413f879204fa0d7c43b00f60f240ca41758336226a09fc0f1220502963de809880b70f24052404380b605d4021842b0c6e503493040f784621ce4673846110b222ec3dc865d00c20f8c284839c80b705d4021813f23c1010e35f805b01ee05d400e804307a605740d781b50856089c12282ad2631091631b940d203d089e12b848b03c646948098059046249342cc84171cba09120dac175008603dc00e81af036a483422e8226855b0f2402c80f321c21664226863701820aa60c990de844f089c2cc83eb0c6e485c0c9921884bb03cc8704227a332016490d41b587a6057480241af87a605741e492452356406422e921304623ae440a93d91cba41ca021c6bf00b606d40d7804325d506d60da83d301ee00740ae8175003604fc8ee8eb71d6a416c8c58ffb0462182c22e8eb90ff220540e789c1044e0bcc12e8263068221120dac175027e474a0d7c1750792478c9228b0102ea03dc1e4915307a606bc0ae9018835f0f240ba91ab048e484a0bac07b02ea03e41e48bcf0aae06ba0bac0f900f60f2409f91fe80f71afc07c807a815b0f4c056407b80b60ab41e482a900f60ad415c81b508ba05d48e7832504ae122c96282611cba415a0dac3c9179e155c0da42b980b22f3c1e486370f490ad607b83d302ba0072156c0f9079201ec2158637281a48e2154c0f907923bfa03dc13f05520ad415680f907920f4c0ae900108ba0ae4904832500b6095c8c9848b00f50ae622e83c900b614148c99207055e1ffa15ac13f01f20f248eb42b181e242e2156c13f079203dc155c0f922650aa609f83c901f247c2153c65310e62faa021cbcf0856095c0218f4a81ef03d407b83c90f89052612681490cd90a8e21d823c852f16fc0cd83948227167c1948bb88087084c6d0811300850a4600b8006842b0a441568296814f08543624043814e010a150d1e101e242da14fc7f70fe50a765d1864485330ab485b429785624652148d09d055e42ea144c0f120750a1e245840d118d0a16347831084170b24134820a85072fac22f8e7301264b1a140d1e501ea44d202dc3d3001e016c00340c187b203020f5c47103d509ee1de829084f30a24696427789b2331212fc45f075109661eb888280070f5c0014255851e16a2127c4d9069101660e2805881fb03f471940758e9601d2124c32504622d02123c45d0c163b0c328423fa6c6017a11ec0f5003908a607790d28443012c008421f8c72064607c80f121e503066e982d70a12499a034c1e924b501660348059018201be7958d9f0ae216d41eb804b0336055c0c3819100de049a106c1f5091d07ee07c922683ef03c487e41b381e63dda0bac45d04623ae43fc881517a501a60d981750c7203c4034419581e23dea0bac1b3032a030402c863924a22fdc1db855702e906ce31c819500b2) (q (ReplayFast.packedGroup 6 0x3045fc406380c608f203ac3d502a5018e07a805b07aa004407881530d4a227202dc0f501c5004600888f30022070202ac2b300f5004602a805b0136496490780e721aa03bc8a7801100c6493c12c939502b2490402390d524aa108c28888d709de0b240c0807524a60934241868f08aa19a4966835b1845018e02385b3023623b405b925308aa4954211823302c1004604d805b241e039c02a901500220a1c031924f04b208c486a925924aa108c9c8825f25761fd492992bd019a2702031c05b013641c4073920f21aa40540088f9d017a08c4077914f0b66013c031845308a2006405b827708e205b421182531649004604d805b241e08c486a80ef229e039c07b924f0b66013c0088451248202dc22a81d324a903de86a823100ce490422e873901ee074c43a850124aa0ad49ab40e780b605bc04dc05b03ce0484073805b01e2026c07a801d079a015487d90c51f9620f4118880d25b21b7c12c90f681cf016c04d805501ce0482066c25b0199039e07a801d01e2431487890fb1ef20c9407382590dba06b47e5815921c6044442b81b525b22eb408441b5864a209c40682a528760b349684109a5b204240e641ad907a08c497340e7a18a039c87a90f70466339c3508e770f72215c70d8d1b21c60bd47e5413797d64d8c68d412180b6064204dc05b0136012409080f501e2064484a85b3016f1a8415c80b68243026c02d8055024203d40788191212a16cc08d90f701cf43d473e90c4819311cc9f54015802a06b414a935b25d9026e02d809b0006064204dc0f100b63f2c02d805501ea03c487d809b009e4504124916a8137016c02a80f101f243ec04d83d502a603243528c1b244e07d40de40c987aa001c86286dd00322f2403f90f4813703c407a8191218a43dc84a8e7d009e16cc63b90f480b70f2402d80c503d2016c1e483d300aa0e9407380c9026e06d492d8e2324ca083c5fb88d709de054c9ca809b0d5106d602d81e9074a039c0648137008603cc86b8e2317ee235c0da90da826f0f24085d2792489039e1d281e900b60f2402a810b01ce0bf492d40e787b20bec1e483d3041e235c0738599048e388c80d82b309de4e540a9868f05921aa403d87610456199c22a8c8481cf0f6409b820f0086405c11880bd25761a3415980e703f61a3c325825b0832089422a871a83f7405c1ec848704a649742308b2c826f010c18b8f9e8217016c1d2804303d201541e481fb24b640640858cc900024f8c86c848b01de00745fb88d7026e222c11892bb1cee0454221858702cd07ee0fd825c848b4d8c98d41fb81e607ec92190130b3208c410792bb1cee1a34221844109164c1c66a8b2883f74f8c86b8fc7091616641188f4c83d3016c0fd419b8792066a02ac055059e469c0e0c3c9044d01561678055045a05ba0adc66324ad05260e0914e80ab3d5c1e482cf00aa03165fd907280ab07a421d815b07920b3c02a82450216388c123926520322fdc46b84ef272a03140a4424587920f4c6598663002a0c4418a868f24c9015610781e9059e056c14280f321be03cc21d8043046a015486d8bf711ae04dc445824d0d1e120c9b0847a80ab08d421d8055048e406c80e8bf711ae1c7c7048f39081a35dc42c92ef00f623ac37d4055862e491c8098231017a2fdc46b92bb048a13bc02a43178876010c7cd82471ec10a160f482cf02b60a1465980150eb20c5621d8043046a339c7d3901f0f72346a0f4c3c9059e07a41d2925a83d30b3c1d281e880ff084c03f8f4a85eb00544b342e9802a1e5423e84310a4a0fd2167c05b045a06420fbc4711b95016e1e480f900b60e940fb415b82b6483c0ad81fb879206860d09212833f0f2407880f900b643f20adc22d02b60e940cdc0f9062d056e11681fa828703c488740b998ea0096045822d004900b6065867b0dee19f2012c02501160f2401691a7241e09c43d792f9019a36840fa92530466507418a85c702b6066ca0982f4805b00b421d802504e21ebc97c80cd03ea067c0a1801d1146167c16780450476122c05c8b070d010b3e18f832908d650720a1c7af04e203340cf9311028600b4012804b03360b742b38587091608ee221863510e60c6c90c419f804a067a0ecc6352219061e07890ca824303c487d402583b200b421d823d011600b40c392f903ea1ebc1668271262236840a1804b02b6066c05c80b1059e0b74a09848b094a12e405d8587062a0cec29e81190242110c43688710f5620ac15280251495061e016843b047a022c13893111b421ebc0a1804b02b60ba40cd941305ba08ec1c081870591076613880cd0f5d061e04583d702be0114350819b030e060458881d906aa335a191c3d7103900b604583c9005a0c8c016808b079203c4880863521e10c8e0a3924e821749f402d924481ab03e48d4408b8216022c06a925118ea0a6e31a926881ab00b497c827101aa03d400e804b03360c8c6d0889a844318d495441c38c6a4a7a0dcc635250505d639c845d037103de39c81c2811700b406a80f7011609c498892f90f5e012c0cd80b105360cac16e41478c6a498207bc0f9005a035413892f903ea03dc0a3920f234e494c1f9823324ae088430392410d06116c63c414781ee051c63a831e828f09c419881750eb24be40fa83f3044231d40a34221a5f207d41388d2102fa407c444801d0442) (ReplayFast.packedGroup 6 0x25411d40c9802200b4003800500c6032436980d901964994640921281971d64248813705ca05649cc90048193062414d84910c6a050a016c00700220014031802d0a3a062c1638146805b001c1e881550022018c0028007019206240a3804f08e22d445ff849d0a3e0cec1f6857f0da24e5447382db059209a4349802c8193001c00280c903064974640921081930044002829b00220014018c0f305e100ae90c896f203d001e06480050022018c003803101ca05649ca80cb00ae03dc31a921921be407c34788d7014208c415b82c9032a00ac6a740e580ae02da018c011000a001c0188491027e018c0b6828702b2094c27780e5019a02f409b8b6d242a11ac592413f80c63e547d18159054e3d82064c197000d0296143926e81370a1c7d34031800e004400281970062026c02b81468063001403180070022065c01880a501920a1c0a340c9819205b4129846b009e16cc2298451095a22dc68784f90ec615d429f40a5a4be013c2d9845308a212b445b8b591a1d00c690d9217242248543a5804f0b66032422890c1200a11542a84007800a001c01880a5027e032c354921305d21f8c80c40a184d20284301413f9f42004424883d1027e018a052c0310022001c248800500c6032c354814b0996056412d80a51aae08c48fd40a5a43640142cc80bd014a110a0a5cf951aae05643634143a4ea166411d40d99f463e546408fa680630f4406c94290022001c00280b70c6a48641748031203e115411882451ff904fe932813725ba406206cc0050022001c24883d100c603640be863524de04dc96e901e81b33e8c7ca823502fa3e9a003c00500c6001c06c809b2422032c3548d5702b208c480b40d983ee01a2003c005000e00563ac9264800f0364003800500220054088d211046603a66ab8146802b001400a82330295005690b80e9002a02f411c825309de05b486080e5056e2c92074c0152009036600380051f3e3e54074814a800f00140318011000e496c23b829a800f18d41e8942902650016003800303d2001c0018004812b1c4435086c9031a1da2002c011000e025407c849101e2036431a811100220fdc8738f7b220e04fc34788d708264e542658009000a2c1401b88c709de0b246fc86bb18423f3a088d0e71ef6048488140d98022001c07880f907a2034631a813e812b001c00880f901e243f407c80f1030607aa01cd29d1902070a005c52d0129001e003800b002203c431a82872085001e0088007001600e40688143055e1244078822d0c6a0a1c88a8f8121da0c94088881110ae03620a1c01100c60abc078822d0c6a0a1c0ac9115035a3f52068c00b01e2034400840398022002c078828705ad001e008800b000e03c414388428033320c651400b83d2004400c80f101f2050c2488039055e439c7bd84130c6a3c2c22c845700161fe40e681f51836441a005c41310221eb442b887308020f845fc84430a5a1764005809511263d1c7a48846830f4aec17281b8828703e4078800721f90066008800700c604e41e8801901e203e401c90fd25ba124415783d10286091c0c387f90c6a073c0e6823103ea306c81741878f7e21cc21f84430b8a3f3c05e81ad030d050e15781430ff218d40e78231285240ba0a1c1430e4212443df8873087e110c22a85c5030e00c481580bd1f5d061e04c809704c61fba0a1c233046a07fc0e7825b0ff21fd43dc8873257a0a0c265902e80330f4403192dd173e0abc008800701f248bc248900d1f2e02f431a92391836132c0fa825b034a0732003c0630022050c0c385b30b6208f4003811b003203c435e820f03b100662d9811b003203c47bf81b510ae339c88540198b66046c2d89289250e338c8754007809e0f5400c8006847b16cc07886bd05ad06d620983df08aa4faa0c3c1e90286018c0278011030e00e411080f101f2439c11e80750d52442473e82e52576440c11581b4847b0abc1ea823d048e104c1248325035a40ac0a9868f02221aa43d6825d8996025420c8d2b1035092695390310462065446b93950d1e13bc22a82c90056199a123cf65035a3ec211ec2af1cfa40c47d88461032908860788b9c830f00440c380f101f207ae31a9106832b08c419c418787aa50a20a1c063032a05b400885b1013603240f582af030e083c0a181ad0d59083e73e81fb850e03c431a9114830f061c15780c904a616c4078804d21a215743a58cc283d703c4068c28701a106560ca81e981e203e481f419583d20044031819501f207ac04d81fb055e083c95381ad002a40aa107ce7d01e244220fdc01100c606540f480f903d6026c95592a31792338c6e241eb809e0f542db8dcb18ee1154239884103d60abc0e787f90f7250a498d8635205d07aea14822083d335b4031819503d2026c07c923500c606540f4809b01f248dc15787a9002a094c80687c3017a157459d8cc30fe203920f4cd6d009e16dc63b8dcb08e6115407c9235201a48dc3e1931b055e12d20cac0f90329039e194802e80c7004407380630eca454c31a82bb22b1052e95d82e50295079e0aa829a837b404c0dac4750905048624884131e61042692f925b0a1a490a07bc63524e503be15d832e81cf0044073806301de0aec17840e9846208cc7b083c11f45039e03180e881c718d492540cd8c6a407a05bc6351f4d026e34781ea80f7)))) (q (q (ReplayFast.packedGroup 6 0x35d204acf0917461bea045c24103b901fe13981a7016101ee025816680eb18e40f2406b8712090a033c3251ad5018e1e482a280b7081c002404d80964df201cc04f05a500ae05c8004804b009400240298116001200fc01f044d008e9808d3e803f0f244798005003e18e46d7401f8c7200148c5401987ae198a008c6390559002e115800797ee05c2002c005000e002c008863500ae46c2005c005044d001e0038011000a03c402b8256800f06bc002c00700560014011802900220014003801f00160a2400c8635210a41ac070908a803f00a400f80318d4a01d200fc005005200640028031000e00e400d8011003e04a431a908d1f7e422c835883d08c21d1201cc00700160a22018c22d0053001c014802b800a00440118c0080530014003801101f2008c0cc4007800a001c00c802b000e0044002803104261a3c01488cf053500c60028007005600440148039006100ae0038005005600661eb801880570044002800b000e00ac07880f921fa124487382131e9636843478f090df60e242068307041600a43b0942b0ccd00e610987110df500ae0038011000a0f54015801984b20062015c0f901e20f5406883d5003300640a94029804601fa00cc2131e9601fc37686fa800f002c0028011000e00640149247242a00ac92e849102ea406c1e680ee8057485400f846b0c6a355c9374029801600640038005002200e4014802b19ce1ee442b887301d6013480b83cd11ee0072026c4611ac60f8c08190d680574844248845b01d63c2c436886b0426368420692f30f62213c12d92bf013202ec01f800d218200ac8024029a41a490c24882a720260f340144039801600640038011000a02fc01c801f0466006c0f18da104b6387440692d9039e072c31a82f3009a355c80f404d88c21d5c13c8e26807300e400192168073007c80284610472074c860402b8206358a014c229229900660038011001600140148019005603d4078801d079a43fc24890cb02ea3f42015c01901ea03c400e83cd009a00ac2488f070c6a008c867402ba18e3f3467388570071006601580f501e200741e690c321ca00647e44029800a001c01480f1003e08b403a86a121963f448878b6d035900a600880050016001c01480f1003e08b403a86a50d42013416b8ce710ae00e47158bc91fad00e6230873907be22ec206865b0d063cd2014c029005703c4874402981e208b403a86a1218643bc73e90ea800f001c0058005002200a4065802b0c6a008c937402b805608cc673887301d603a2015c023063d00a6014924524ca484c00f901908c202d467388590f720f8c6b1810321b100a6079802305e1001e008800b000a001c07c8029092200ac31a80391e0e008c9524039804648e2015d27f243e08cc0c34029807248ba003c00507aa004407c805b0c6a03c40ae90c9220e001c6ab4027a3f6406200cc491054d00563e291528017019c00240078f86210491a4005800a001c008800b0c6a0a1c83c400b800a0314003c0050022001c00a800b0922006412c802701ca104c16192ef1e161154143863524e6120c115938721bd009e02b80e2803300440058491002a001400c802d08263c2c22a8635004e484c93480b70905009e0058011003200140168413092203cc00a8f0b08aa00c4241822b1aae430200cc007000a042a005c015000e00440028063001600640138057028e013c2d981b505a64fac08d885308aa1ed431a802a804f490c02782d301c500667cf804f0141002e002800b005201a2005c011000a001c00a802d0032002c92f863524c2306c0fa8d3121ad002e0088413000a0054031806b004e500424580c1001601ea013c01100c6001400a804f00d6009c80c87e32425009e2098027203a1a3c28688510f560972013c0bd0fc6104c90b8c1b0a1a07d4013406b80d60f54354815280d70f542098dcb1bb611541ef88530f6a18d4331802a8033490c31a924b241a355c1158231037900560038011000a006400a806b0c6a0292035c007000a004400c801500d6048414380e280d718d404d401580d6025400a40b78456355a04ac121017d01ae7cd8fa31f42116c31a8ffd1f4e21ac42788b5257e144c2838fa48033001c002801107ee006405b86a100ea3e7c921925d08260c8c9088233028e0254280851b041a01aa05bc005002202dc088925c816f0064014c00500220f540f383d501910066003800500c6004405b80290032497c921925d01ee3bec77c81390e42367c9088501029e2fe200cc04f0b6216cc44880e30c6a49cc93a926f0032437a014c01100c6001400380b701b200a207bd2630032435a014c0cb0052499c932926b00324362014c7590c6a104c07b81090a0e35dc00c874b10a2215442b87ab115a1ad43d1802903ea306c67392188213485c640927281ef486c6409274817f02fc90640d98272004439080d924be3be477d925d0212053c90840d980220f546e584550196104c31a821103f20f7c42b8ce68197483492380bf8c6a08cc6ab924a816f3e7c027802d01430b4c05b402d83663e82005c85110b61eac0054007802200140318007005a02fc12c83d1031205540a980b701964e540ac9019242602f4118868f0142235c16487610cce115411f8ffc81970f44064c155006102fe008802d0922001c00280630192147405f8d9f0b0e) (q (ReplayFast.packedGroup 6 0xf5c068800d072209d406e894a810702ec1eb80d1006e1a0433c8b650526200413a838f07060f5c068862d07a600241ea80ab023e04c42ac85ed02d61d1c00e81851d2a020a01bc0bb07ae034401b8042810f0f5c1e88141026647cc0b680e48107299c4de813d131d01c61e9800907aa003425d84d909a632ea01bc03707a60f5403880df01ba034c12784bb02e617bc03c812f019d01e6004807880e300dc00493b1006e0f5c00483d500e20ecc1da8083070e1dec050408387a60f54004867b09ae12ec6c581730bde01e616e811e80e30f4c1ea8c19006e003403c83c3077601c4128807b17ce192a03dc03f061e00f2038c3d307aa3064004808509a633b422484bb0cf6362c038816680f30f4c1ea8c19006e00240068079049a021c040847b030217ec35882c880f300dc1e883d300120f5400680790976362c2f785fb08fe059c0b5867b19160f3a03cc009001a134c26a802d805a00fa038c3d10c5a0f5433883350e7900de1eb80d1001a00dc1e9800907aa0e3c12780af0bfa0e5c5f484ba806f0f4c1ea803701be0374069809d097500de05d83d701a20f4400483d5001a020c01b861b0c3212e42f78523003e2d940b58383066e09d41cb83c3051e0214160847f0212051a01bc6750cee02ec1eb80d107a20f4c00483d5001a01c460c8ed516ca12ec01f803d09a60c3c14782d5023e148c01682c91dc21934333836b006e47cc3b389b712562acc55e87210bd602a2038c0830cee0f5c00483d5094a09ac139812700f201c4094807b059104a63168327025901ee09a8129022d01e6004816b00f601e41e78135022d020e00683d500120f4c1eb80d101760f4413d809d010609cc33a81270b7634bc6d58d0702a60204538866882a70f5c31683d50cca09347a988b31756053e74a814881072d9425d84d3030a020a04ec67507ae034425c809d1002047a095c3d707aa170474a812a829b0ac48f1414b853247820a4c3d707a247cc2948aae81c3003402083d707a20384294857903910386006803b01be02ec1eb80d107a218b436691f301c2051e51989db038e27f20a2c12f07860ecc05d83d701a20f441e9800d023a045c64f8c570aea15c430f8623061247cc072c0e51465050e1eb83d3001202cc08f85f50ab1042e06983d701a20bbc56c810b1dba047409b80b105cd042e00481a9019e02ca05ec0bd021504ce3168133029905061eb83d10a4504de0978a8a81770f5c1e98137017504fe1eb83d100120f541658e6d0ec20d9c6ce413787ae0f4c10f41338c5a1b341b086c8825b0f441ea847f0e6d04ae51c89e1038e280a03cc07902530c1418182ee80f30e04006833d05920d5c03c412386be01e2058c00907120e2c0584121a3aa18d48ed411b85f24e5c09683a1100d044607c800a821b40dc078905a8213140410091f2820f4d4c9ca82c905b6041a06cc2db01b1041e9ca820303e103de1e8829081df0c2c18781de800b1a9c65e86eb000903a613791ec81cb085403a40e182da00a400682ef0076007c682805923e628cc4b0898b042a041c85840b9841202e205fc6eb0d4602fa06cc2e1048503465808028817f1bac104869f01731bec74f8094816f18e40138721016e10ec0cd40b7804e467402c922c80eb4b8c8f1404391ea03d4155402d82f20212005c63700ea0f24005813324d1002e03a80b7005a002c71680f320720984086867f0456001c86d400b816e00b403a83c91c5a41cc130810d0cfe002c932402d80ea0e9402183c9005902de03a8027003e18dc71691b0815b1a940a940a58c72009c8d3409b8fba145203ac075017501c62e080710b7101d602b807480d334342a786bd10960a5a013c069074a026c06580690306009a04dc0f101360e94034409b80d2009c0c180758c6e314a034c09b00ea01a431c80cb014a064204dc3c9013601a4013863701f2064c883409b80d218e486a86370552009a03ac12b00d301d41e4806900ea02b403a806501e2026a056c3c9016d02661c48c6480e3011c06984b900e101d631c807501e205ba03ac003004d01b610b82bc804f009c1d28075043e01b203ac06d004e0f240788031019501b601386370c7201b41e4803124ad01b60138639074a05ba013c07500da009c04c80ad016f345c00a40ad8c720644056409981320f240788057019501b6013806d01b2004c659406d8c72009c1e480b700da032a05bc0270c6e18e407883c924ae01b603680be815b02ec04cc6390c6e0f2405b925724820264092925280f301146694027804e01d603a8150804f02e41e48637004e02b42d1863707920f4c07080f324d1009e1e4802700ca01e2013c3c900ca009c04d90e121ba434c06890d881370f24013863701e6026c92240b98c6e18e405c80f10c72032c02b81908173495c86a8057017101a6078806881c3198c86f40d98c720bb205bc3c907ae056a03cc0f90c6e02dc078910700f2439a05fc14901e202fa011c74b0045022e009808a81a3166470c40cb8c6e0512064c1411ad503161c180a78592090405340c1877e003c10c8123086637f4609803e817f03d484a40bd81f23bfa05dc63902dd02e60799250816f03e476040158eca0a7c00a40b584420682011c02300cd01d61e4805700e902961eb86a51f2502863c082f68133092c04c8ef4813701e493440998d1e) (ReplayFast.packedGroup 6 0xc9ca88d704122c048f6808b012a4be47c0825b1faa44344709042809f01ec01b802701e2013c2d986bd012218d404790bc81231af401383c9216a023e46b820923da000c2298675037d01ee03d8037004e03c407a908f16020a1c44e407b81e203d41e49094806f03c41e4807b00ae009401b407b805618e431a805700f50236013806301e20f240fd90fa8083010485a407981e201e2043c3c9006a483a042c3c920e1020e11c81050206073c6bd8d6280ff1cec04f407d8472058203dc0f1217901e6202912a80ef44e431a83a5225d01c607a800a80970ecc025406d820e00aa031d1eb01e242fa028c1d103e201440f740598e9608dc97e80668043008403192eb00b1018e05f806c80b308b40318059004202fc8f1406380b202fc010807080b30084036807100da008411691e28043009c02c802100ee018c11681a280ef009c02c802101aa01640138111016e4662039c2db0c1101c607c822d056101b601483d728520092025c3b107161262021c04b1621010631a90bc807b0f248ef83d10c6a02b48f4403b805642c201bc0cb216900d600591de806718d48f4402da17603c48f3401b9a3208cc5a5400d846e36e41f188530f6a4af4963931b044a35ac0638ee906de361a004c15f001a014c00d83d107ae034401681c5004e002410b80ef1c6e01b4717803b00e601dc29491f3061a262c4b08a8913b62adc2e9856f01f6046a004c02d00f600dc0218009033a06ac1c7839300e21a02004c03707ae0f4c0548033007a00b401383d701a200dc02183d107a600240068079023e075c08b80db03ba00d42ac807700e617b40b2852300fa0104340407d87ae0f44316800907aa1d1c03f8a67155e2a3c53d83db095101e61d888310d0100ce01e80df006e010c1da802d004e0f5c06883d10c5a0f4c00483d518323b8425d811f023217bc2fd8381006600d429180790e8e01fc1908a7b14ce2abc23f84a907b62a3a01ec02d004e0f5c06880370086043431683d300120f5401e811f07120e341c086810cf6135c25d85ef00fe28744de808f126100f601b800d00fa04c42b9803c80fb3b84016802707ae0344086862d07a600241ea8cff0ab217b403e807f008205ca03fc74702d63a5203ecaa3137a0244498404381a6069c058811f01b6050a01bc009006e034c03f802d001a0904053812303c100de0168037008601ee10c808a808718b41e983d505c61e0438286810cf605cc0dd4037806e00b401383d701a218b400483d516ca01040538391071e026417187050aaa00fc0b58e950e22052201fc3d707aa16e201bc62d0eee00fc02080370e8d00fe3bb802d07a60f5401f81d50d02271c03e84bb06b605cc6fa80a6808300b41eb80d116ca031201bc037007f0f4c1ea877703aa1a042f784ba806f0f5c068802d0c5a00345b280a701320b8c05580fd01be22143e5402d87ae03441e8862d00120f5400680bb006e020c043808d007e1a0433c829304ea20041c7809907061c1406d85550082342c19a863b0676037c348802c80830f5c1ea85b907ae00240b58042807f020c03d877f007e037c098833a807f020c01f82df010600fc0068717010a010403d877f0c5a05fc380403f81061e0403d80dd0592003404280410efe002401f816d013a08bc0c6403f81061e0403d80dd059200340428041006e00fc33e877f0eee021c046801f01760f5c06883d107a600241ea80a1016602241b284370596050405740b3811a007c1eb83d10c5a0f4c1ea8335045e1b3c057d1f314662a742118491029502860c08b970255021603d80dd01be00dc01f867d01061dfc3bb878101760f5c06883d100120f54006868f043a18f416485b908fe02740428181172e3a5409f8148810b0f5c316800907aa02243a18084813b31bc6f0407b806e00fc33e800d00f60274050407b806e00fc33e80830f020f4400483d5001a368c03d82c918421a54347847e810b183c042409d806e00fc33e80830efe1604426408582d2053a01fc0830efe1e04043808d07ae0344004800d04ea0a3c146809d01ba00fc04285810795021e041803701760f5c068800907aa006c08680d325ae02cc6c880af0eee021c60a8e95126102be01b800901a602cc0068679015e043c05040af806e19e406980830c5a00345b386fe810f0f541eb87770ce6305474a813b1595020e01b808325ae09cc135800901a602cc08581a9026204bc1648737010e348c33c4087810600dc96b810b025e04c400480d30166043c0d48d9101760f5c0688b07010e0c4c19d827304d60b243ae873707ae0f4431683d509b616ec29191a30c56095436740a9871a02a408f813119fd020e041803707ae03441e98009001a02bc1da83c301ba086c34b84f705ce00fc33e857f086a09ec67f8ad5023d02be041803707ae0344057867d072209d2057c08307ae0f4c3398695015e04c40978cff019e0e4c1c6811e819f0f5c1e98cff01a20b9c08f8d8b067502be3478695010619cc05d83d701a20f441e983d5003602a40578d8b1d4e04e40678145023a0b2467f89410302156c2ba813308fe47cc0b68a89146625844c585d307b9033e0418b070152007c1eb80d105ce0c1c1808115026e0382057c0830152007c1eb80d1022e04641738307060232a410e80e081530e4c1c68116814300f431f803a813b))) (q (ReplayFast.packedGroup 6 0x2c2400a40118006002407c800d21ce00a422e8ec323da096c1128e730456001c881400f800600141d28190801b000c0028191001a0e94013819e8013000c0c88005800a18e4004800d81f2000c15840098006001431c8074800b000c0149201000618d4002910701e249a2002c63505d5000e030800f010600340458071001a000c1508125001a007402e4003802e0074004800d000600b4002801900c6004473e91dd002e002400680050032018c001802d002239f4119801d053a01ec00b8009002208cc00680050032018c01c8003005a0124448908f0b0e039a008c00d0116001401c8280800b015c00f801d001a0044001802d0036018c2d8800501ea019a00dc009002e39f40334011801a000c016846500c6006c008401f803a016a00dc017001208cc00e829d00b5004600683c9008100260118009003e0034013805d0012007c013800d004a000c01682a100360434045800f216200448f24025801e0034004801f004e0094019801a804b0034004801f004e00e4012800f216100960068009003e009c03c401b801a002400f8027079242d400d80f10069008e004801f004e007600680588037009c00bc00d011d004607592c909d90026004863900220f24007920e8023013c004c00d011601c4006801100120a840188024801300340348011231200247fc8003005a117c00b806300fa0adc8574017832e0212008c00d010a01a40048017002201bc0068fe9000600b4011803c802301a400680170792463c15080310021005e0068003005a0024045801b003a0a8400b818f0b66161c018802f065201da00ec00d00120214034843b0076007407a8ffb022601be0cb8062807701a4004800d007601bc031403b801a000c0168e7d1ff6097c15b803a810b0024007807a800b00341e48fdb225a00148974069801e003404591e500d20024060807b801a01ea034c06901070034019808680d30f5c018866300d101ee8ee8067801a3fec0028086801300240308067001e00340194067801a01ea030c00d0c7201ea02dc00d079223448fa4057801a022c1e48ae523f1009600683c9024100260188009045a01a2006c057004a000c1048b01045a4be4006805b00c2003c04583c924b240549078f9d24aa494c042924108c21d2c8c687bb16a5003602d800d00c2003c07140619ab20092006c00f0019016e9ca80250db600946f580251ab20094337802500062c0418082c506c20d7404583c900263a8c12d827100b6003c7ce901524820214907831924a5016e007805b004a000c1168b0100c2003600680050199003631a800c80c3022c9068f9b248e404c924906f01da493202ec00f23b90036045805724dd0016046800d000a020c287851100c239cc02e8d6a80c308dc2308815101a1ee445a92c700c22d4c32d8ee90ea20c7202ec08d046e0034230800506de01743da87b910a622e41ef8b530cb6103c3a5875104fe019c345405d86de096c00680830a22143c31a8639011a08dc2308005258e018413e834502f61f643ef88211a720994774918d0cb622e400787d7012236848f482a100720172048cf9f1f4e00e47c24083811a08dc0068461000a0f8c6dc88530f6a4af445592c700c239cc6b58b531dd20d4c1b7874b00cf024445f405d801644aa006c00d0006003c90b400d88c213a411b800d00ba1e1403084130822103c3d987b70f724bcc40a88b91ce635ac5a9865b260a0d1c1b785cd04fe1a2c45f88c9119623044618d39104220cc447880b27524cf428a875500ce18d4005870904ca0fec082808301fe07f416c82ff106a06c40db809680bb0034230800509d201745a988b91176215c3cd83df1ad610441a2809280bb0d4c11b846101324b1c02e8095018502661a984610f6a214c1ef80958822024e08185cf013501761a985cf1dd223243ed810302f5003611b8461000a0f8c6dc885110a6216442b885d0f6a4af445592ef258e01740308e731ad62d4c14584d106a617541b78635012a019c0058ee9001a4c2445f88c91196230c09d88330fb6202c99e809302f6040407d82d915ce07f441b87090ac215ac200409586a61cb447780919072003c19640058c6a0012038c00f23c9001600280570116003c937400580e2026404a809d01221a9c0388057013e205441280051f59027e3c78fa6813b118411b809e8123015c04a809101164abc11b8461013a3ecc04fca990826214c3c292bd019102760388099960200aa038c09500e2024403180990542229c00791e88133024403186a7012a11743e7808b241647a4111879b0f1d025631c800f23a63ca4048800f24350246274808d0652024411b84611ad6205440687b910ae22d402f806125860f7c1f18b530cb6133c2e784110e960a2c28a93af11190246045800f00ae0cba046c00f00ae0c7a045c08b012201ea045c00f01160f24052808d0123024435086a5017200aa048c02b07ae3e4a045c639038a00ac31a800f0115023e00791d2811b18d4045c05723d101ee007808680b3003c01e404f801e002a01bc26704da0b2200bc2a1197a018a007c037004e03c41e4808b216a023c00b90e3001e0a1c02790f100f60f5c5848fcb08ba082446b90c5000608b404a90f7011a016487a408f806e009c07883c9011619bc85a408b81e2013c01b8057004e18d485e90cf2202) (q (ReplayFast.packedGroup 4 0x340038015220603c4932401580a60e94012400d802a103400640159602001c011800307a600545848ec88047006c0018757004608dc230825b0d060f7c42987b510de017c1d2867d091634d43f04023803608dc0614007800e008a012d1ed11ae01ac02a400781b2001a011c3d300462c2400a4023801a47b4206825b003603e40798fc70eae436a010c01d1bd6007a008c01f003a004401082bf00d900860088073058a0d541af8043002b000c00a4011800608240ed807323da00dc1b1801106d2010c00a4011802231c436d4011800601cc00a817700a24cfc1a68013005a01fc0148011004200940258023009900b60228cb703e600dc1af80810146058a014c01300a2077499f8045069a07b403f802925aa013406b820306be318a014c01302ee01440ee804500520d7c040824f02c500a60748202804f000c05e4025a7461cfa011d3930bde00fa008c0030026092c7219375008e3bd40108011058a055c1aa835f02d202246fd82d108f5007e00e801f003a009c975401f8006009c0a6401d8006089a00dc0030169006697580030299005e002800e8023004c1908ef5040a3172007c00305d900360018029041207bc20386751685002607880030442000c006800900520194001800f02a2000c006800907a600a407c80111f9e) (ReplayFast.packedGroup 1 0x24000800b0035000600c802b038a001400781c1000603dc00180050002003a001c0170006007c0108011003a009c003800d0cde004c764400d8006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41960 : (runProg 6 (evenMask 217) (s41960,get4 s41960 0) p41960).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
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
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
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
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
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
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h67 h74 h75 h85 h89 h110 h114 h116 h117 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u57 := (R u51 (R u49 Z2496 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s41960 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3505,Z6964,(R u65 Z20 65)⟩,⟨(R Z1015 u52 52),Z4350,Z7607,(R Z1015 u52 52)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5147,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2456 48),(R Z6102 u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z294,Z3680,Z7143,Z294⟩,⟨(R u32 Z1212 32),Z4582,Z7751,(R u32 Z1212 32)⟩,⟨(R Z1972 u110 110),Z5290,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),Z6350,(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨(R u9 Z465 9),Z3882,(R Z7270 u74 74),(R u9 Z465 9)⟩,⟨(R u96 Z1440 96),Z4759,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2136,Z5506,Z2136,Z2136⟩,⟨(R Z3049 u115 115),(R Z6516 u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z705,Z4146,Z7482,Z705⟩,⟨(R u96 Z1599 96),Z4923,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2286 112),Z5837,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u119 Z3255 119),(R Z6762 u74 74),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨Z160,Z3536,(R Z6991 u89 89),Z160⟩,⟨Z1044,Z4410,(R Z7647 u85 85),Z1044⟩,⟨(R u116 Z1847 116),Z5192,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u112 Z2481 112),(R Z6177 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z330,Z3739,(R (R Z7204 u74 74) u89 89),Z330⟩,⟨Z1255,Z4630,Z7817,Z1255⟩,⟨(R u119 Z2009 119),Z5362,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u113 Z2927 113),Z6381,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z565,Z4006,Z7404,Z565⟩,⟨Z1482,Z4781,Z1482,Z1482⟩,⟨(R Z2183 u110 110),Z5624,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3105,Z6570,Z3105,Z3105⟩⟩,⟨⟨Z764,Z4198,(R Z7509 u85 85),Z764⟩,⟨(R u32 Z1633 32),Z4958,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2317,Z5934,Z2317,Z2317⟩,⟨Z3335,(R Z6832 u89 89),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3614,(R Z7050 u74 74),(R Z191 u67 67)⟩,⟨Z1133,Z4466,(R Z7688 u89 89),Z1133⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5218,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2674 116),(R Z6206 u74 74),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z357,Z3827,(R (R (R Z7227 u74 74) u85 85) u89 89),Z357⟩,⟨(R (R Z1354 u74 74) u89 89),Z4678,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u48 Z2035 48),Z5440,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2984,Z6415,Z2984,Z2984⟩⟩,⟨⟨(R u9 Z624 9),Z4056,(R Z7425 u85 85),(R u9 Z624 9)⟩,⟨(R u32 Z1520 32),Z4818,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u75 Z2224 75),Z5706,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3154,Z6641,Z3154,Z3154⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4240,Z7536,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1651 96),Z5057,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2346 u110 110),Z6012,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3392,(R Z6903 u74 74),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3651,(R (R Z7107 u85 85) u89 89),(R (R Z272 u2 2) u5 5)⟩,⟨Z1160,Z4526,(R Z7710 u89 89),Z1160⟩,⟨Z1943,Z5256,Z1943,Z1943⟩,⟨Z2775,Z6311,Z2775,Z2775⟩⟩,⟨⟨Z395,Z3862,(R (R Z7247 u74 74) u89 89),Z395⟩,⟨(R u75 Z1403 75),Z4732,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u112 Z2073 112),Z5470,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u51 Z3017 51),(R Z6460 u85 85),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z664,Z4096,Z7451,Z664⟩,⟨(R u96 Z1558 96),Z4871,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2248 48),Z5773,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3202,(R Z6720 u89 89),Z3202,Z3202⟩⟩,⟨⟨(R Z934 u114 114),Z4296,(R Z7580 u89 89),(R Z934 u114 114)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5093,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2406 48),(R Z6056 u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3456,Z6939,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3514,(R Z6973 u85 85),(R u65 Z30 65)⟩,⟨(R u116 Z1019 116),Z4362,Z7617,(R u116 Z1019 116)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5163,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2460 48),Z6112,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z298,Z3708,Z7157,Z298⟩,⟨(R u32 Z1219 32),Z4596,Z7767,(R u32 Z1219 32)⟩,⟨(R Z1976 u110 110),Z5304,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z2864 u55 55),(R Z6357 u89 89),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z472,Z3886,(R Z7277 u74 74),Z472⟩,⟨(R u96 Z1450 96),Z4767,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2145,Z5537,Z2145,Z2145⟩,⟨(R Z3073 u52 52),(R Z6530 u89 89),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4162,(R Z7489 u85 85),(R (R Z723 u74 74) u110 110)⟩,⟨(R u96 Z1603 96),Z4928,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2300,Z5859,Z2300,Z2300⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6792,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3557,Z7011,(R (R Z165 u2 2) u3 3)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4426,(R Z7655 u85 85),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1853,Z5200,Z1853,Z1853⟩,⟨(R u112 Z2485 112),(R Z6184 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z340,Z3759,(R Z7210 u74 74),Z340⟩,⟨Z1312,Z4642,Z7830,Z1312⟩,⟨(R u119 Z2015 119),Z5417,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R Z2942 u89 89),Z6396,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R Z588 u11 11),Z4022,(R Z7411 u85 85),(R Z588 u11 11)⟩,⟨Z1486,Z4802,Z1486,Z1486⟩,⟨(R (R Z2187 u74 74) u110 110),Z5649,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3121,Z6575,Z3121,Z3121⟩⟩,⟨⟨(R u75 Z768 75),Z4210,(R Z7514 u89 89),(R u75 Z768 75)⟩,⟨(R u32 Z1638 32),Z4963,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2333,Z5956,Z2333,Z2333⟩,⟨Z3351,Z6841,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3618,(R Z7071 u89 89),(R u65 Z227 65)⟩,⟨Z1139,Z4482,(R Z7694 u89 89),Z1139⟩,⟨Z1906,Z5225,Z1906,Z1906⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z6222 u74 74),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩⟩,⟨⟨Z366,Z3831,(R (R Z7231 u74 74) u85 85),Z366⟩,⟨(R (R Z1358 u74 74) u89 89),Z4694,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u48 Z2044 48),Z5451,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2993 u114 114),Z6421,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u9 Z631 9),Z4066,(R Z7432 u85 85),(R u9 Z631 9)⟩,⟨(R u32 Z1530 32),Z4850,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u75 Z2228 75),Z5721,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3158,Z6647,Z3158,Z3158⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4250,Z7547,(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1655 96),Z5062,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2352 48),Z6030,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3397,(R Z6907 u74 74),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z281,Z3660,(R Z7113 u85 85),Z281⟩,⟨(R u119 Z1181 119),Z4538,(R Z7716 u89 89),(R u119 Z1181 119)⟩,⟨Z1950,Z5265,Z1950,Z1950⟩,⟨(R (R Z2782 u114 114) u117 117),Z6316,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z403,Z3868,(R Z7252 u74 74),Z403⟩,⟨Z1413,Z4736,Z1413,Z1413⟩,⟨Z2083,Z5478,Z2083,Z2083⟩,⟨Z3026,(R Z6476 u85 85),Z3026,Z3026⟩⟩,⟨⟨(R Z669 u73 73),Z4106,Z7456,(R Z669 u73 73)⟩,⟨Z1570,Z4903,Z1570,Z1570⟩,⟨(R u48 Z2255 48),Z5798,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3208 u110 110),Z6729,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u51 Z945 51),Z4310,(R Z7586 u89 89),(R u51 Z945 51)⟩,⟨Z1753,Z5107,Z1753,Z1753⟩,⟨(R u48 Z2410 48),Z6063,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3463,Z6946,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3521,(R Z6981 u85 85),(R u65 Z65 65)⟩,⟨(R u116 Z1024 116),Z4382,(R (R Z7635 u85 85) u89 89),(R u116 Z1024 116)⟩,⟨Z1820,Z5176,Z1820,Z1820⟩,⟨(R u48 Z2465 48),(R Z6126 u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z309,Z3715,(R (R Z7190 u74 74) u85 85),Z309⟩,⟨(R u96 Z1235 96),Z4606,Z7774,(R u96 Z1235 96)⟩,⟨Z1990,Z5308,Z1990,Z1990⟩,⟨(R u119 Z2869 119),Z6365,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R u75 Z545 75),Z3982,(R Z7290 u74 74),(R u75 Z545 75)⟩,⟨(R u96 Z1457 96),Z4771,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2156,Z5583,Z2156,Z2156⟩,⟨(R u116 Z3080 116),Z6541,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z740,Z4174,Z7493,Z740⟩,⟨(R u96 Z1607 96),Z4932,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2306,Z5868,Z2306,Z2306⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6804,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z181,Z3566,Z7021,Z181⟩,⟨Z1101,Z4442,(R Z7662 u85 85),Z1101⟩,⟨(R u116 Z1858 116),Z5208,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u113 Z2520 113),(R (R Z6190 u74 74) u89 89),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z347 u67 67),Z3763,(R (R Z7216 u74 74) u89 89),(R Z347 u67 67)⟩,⟨Z1317,Z4658,Z7852,Z1317⟩,⟨(R u119 Z2019 119),Z5432,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2962,(R Z6402 u85 85),Z2962,Z2962⟩⟩,⟨⟨(R u75 Z600 75),Z4032,Z7415,(R u75 Z600 75)⟩,⟨Z1502,Z4806,Z1502,Z1502⟩,⟨Z2210,Z5662,Z2210,Z2210⟩,⟨Z3134,Z6592,Z3134,Z3134⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4222,(R Z7520 u89 89),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1643 96),Z5007,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2338,Z5970,Z2338,Z2338⟩,⟨Z3372,Z6868,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3633,Z7080,(R Z244 u85 85)⟩,⟨(R Z1143 u85 85),Z4494,(R Z7698 u89 89),(R Z1143 u85 85)⟩,⟨(R Z1922 u117 117),Z5236,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2749,Z6293,Z2749,Z2749⟩⟩,⟨⟨Z379,Z3852,(R (R Z7237 u74 74) u85 85),Z379⟩,⟨Z1371,Z4706,Z1371,Z1371⟩,⟨(R u48 Z2050 48),Z5455,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2998 u114 114),Z6440,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z647,Z4078,(R Z7436 u89 89),Z647⟩,⟨(R u32 Z1534 32),Z4858,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2232,Z5733,Z2232,Z2232⟩,⟨Z3176,Z6684,Z3176,Z3176⟩⟩,⟨⟨Z920,Z4266,Z7558,Z920⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5067,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2362 48),Z6042,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3434,(R Z6912 u74 74),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z286,Z3666,(R Z7119 u89 89),Z286⟩,⟨(R u119 Z1193 119),Z4554,(R Z7726 u89 89),(R u119 Z1193 119)⟩,⟨Z1956,Z5272,Z1956,Z1956⟩,⟨(R u119 Z2821 119),Z6322,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z3874,(R Z7257 u74 74),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u32 Z1420 32),Z4741,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2110,Z5491,Z2110,Z2110⟩,⟨Z3032,(R Z6492 u85 85),Z3032,Z3032⟩⟩,⟨⟨Z677,Z4118,Z7461,Z677⟩,⟨(R u32 Z1575 32),Z4910,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2269 112),Z5809,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3234,(R Z6750 u74 74),Z3234,Z3234⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4322,Z7590,(R (R Z986 u67 67) u115 115)⟩,⟨(R Z1761 u114 114),Z5122,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u112 Z2430 112),Z6074,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3488,Z6951,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3527,(R Z6985 u89 89),(R Z87 u74 74)⟩,⟨(R u116 Z1031 116),Z4398,(R (R Z7641 u85 85) u89 89),(R u116 Z1031 116)⟩,⟨Z1840,Z5184,Z1840,Z1840⟩,⟨(R u112 Z2473 112),Z6152,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3724,(R Z7200 u74 74),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1242 96),Z4620,Z7781,(R u96 Z1242 96)⟩,⟨(R Z2002 u55 55),Z5314,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u116 Z2878 116),Z6372,(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z3994,(R Z7399 u85 85),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨Z1476,Z4776,Z1476,Z1476⟩,⟨Z2164,Z5603,Z2164,Z2164⟩,⟨(R u116 Z3092 116),Z6560,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R Z749 u11 11),Z4190,(R (R Z7501 u85 85) u89 89),(R Z749 u11 11)⟩,⟨(R u32 Z1629 32),Z4953,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2312,Z5879,Z2312,Z2312⟩,⟨Z3322,(R Z6828 u85 85),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z187,Z3589,(R (R Z7042 u74 74) u89 89),Z187⟩,⟨Z1114,Z4452,(R Z7671 u85 85),Z1114⟩,⟨Z1866,Z5213,Z1866,Z1866⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z6197 u74 74),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨(R Z352 u67 67),Z3816,(R Z7220 u74 74),(R Z352 u67 67)⟩,⟨Z1329,Z4666,Z1329,Z1329⟩,⟨(R u119 Z2023 119),Z5436,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6410,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z618,Z4046,Z7421,Z618⟩,⟨(R Z1516 u85 85),Z4810,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2217,Z5679,Z2217,Z2217⟩,⟨Z3147,Z6612,Z3147,Z3147⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4230,Z7528,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1647 96),Z5019,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R Z2342 u110 110),(R Z5986 u89 89),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3378,(R Z6889 u85 85),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z263,Z3641,Z7090,Z263⟩,⟨Z1147,Z4512,(R Z7704 u89 89),Z1147⟩,⟨Z1929,Z5242,Z1929,Z1929⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6304 u85 85),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z386,Z3858,(R (R Z7241 u74 74) u89 89),Z386⟩,⟨(R Z1386 u11 11),Z4720,(R Z1386 u11 11),(R Z1386 u11 11)⟩,⟨(R u112 Z2065 112),Z5463,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3006,(R (R Z6450 u85 85) u89 89),Z3006,Z3006⟩⟩,⟨⟨Z654,Z4088,(R Z7442 u89 89),Z654⟩,⟨(R u96 Z1548 96),Z4866,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2236,Z5745,Z2236,Z2236⟩,⟨Z3184,(R Z6714 u74 74),Z3184,Z3184⟩⟩,⟨⟨Z930,Z4282,(R Z7573 u85 85),Z930⟩,⟨Z1712,Z5071,Z1712,Z1712⟩,⟨(R u48 Z2402 48),Z6048,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3451,Z6932,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z290,Z3674,(R Z7126 u89 89),Z290⟩,⟨(R u32 Z1203 32),Z4566,Z7738,(R u32 Z1203 32)⟩,⟨Z1963,Z5280,Z1963,Z1963⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),Z6338,(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z3878,(R Z7263 u74 74),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u32 Z1430 32),Z4753,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2131 u73 73),Z5501,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3041,(R Z6501 u89 89),Z3041,Z3041⟩⟩,⟨⟨Z693,Z4130,Z7471,Z693⟩,⟨(R u32 Z1579 32),Z4915,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2279 112),Z5814,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u119 Z3251 119),(R Z6755 u74 74),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z1010,Z4338,Z7600,Z1010⟩,⟨Z1770,Z5143,Z1770,Z1770⟩,⟨(R u112 Z2434 112),Z6092,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3495,(R Z6959 u85 85),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3509,Z6966,(R u65 Z22 65)⟩,⟨Z1016,Z4352,Z7609,Z1016⟩,⟨Z1796,Z5152,Z1796,Z1796⟩,⟨(R u48 Z2457 48),(R Z6104 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z295,Z3682,Z7145,Z295⟩,⟨(R u32 Z1215 32),Z4586,Z7752,(R u32 Z1215 32)⟩,⟨Z1973,Z5293,Z1973,Z1973⟩,⟨Z2840,Z6352,Z2840,Z2840⟩⟩,⟨⟨(R u9 Z466 9),Z3883,(R Z7273 u74 74),(R u9 Z466 9)⟩,⟨(R u96 Z1444 96),Z4760,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2138,Z5507,Z2138,Z2138⟩,⟨(R Z3050 u115 115),(R Z6524 u89 89),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4150,Z7486,(R (R Z719 u74 74) u110 110)⟩,⟨(R u96 Z1600 96),Z4924,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2287 112),Z5845,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3260,(R Z6781 u85 85),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z161,Z3540,Z6994,Z161⟩,⟨(R (R Z1064 u17 17) u53 53),Z4414,(R Z7649 u85 85),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1848,Z5194,Z1848,Z1848⟩,⟨(R u112 Z2482 112),(R Z6178 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z334,Z3741,(R Z7205 u74 74),Z334⟩,⟨(R u9 Z1260 9),Z4632,Z7824,(R u9 Z1260 9)⟩,⟨Z2010,Z5368,Z2010,Z2010⟩,⟨(R u113 Z2930 113),Z6384,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z581,Z4010,Z7406,Z581⟩,⟨Z1483,Z4782,Z1483,Z1483⟩,⟨(R (R Z2184 u74 74) u110 110),Z5634,(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨Z3108,Z6572,Z3108,Z3108⟩⟩,⟨⟨Z765,Z4200,(R Z7511 u85 85),Z765⟩,⟨(R u32 Z1634 32),Z4959,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2318,Z5951,Z2318,Z2318⟩,⟨Z3337,(R Z6834 u89 89),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3615,(R Z7051 u74 74),(R Z192 u67 67)⟩,⟨Z1134,Z4470,(R Z7689 u89 89),Z1134⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5220,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R Z6208 u74 74),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩⟩,⟨⟨Z359,Z3828,(R (R Z7228 u74 74) u85 85),Z359⟩,⟨(R Z1355 u89 89),Z4682,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2038 48),Z5441,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2985,Z6416,Z2985,Z2985⟩⟩,⟨⟨(R u9 Z625 9),Z4058,(R Z7426 u85 85),(R u9 Z625 9)⟩,⟨(R u32 Z1521 32),Z4828,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u75 Z2225 75),Z5707,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R Z3155 u117 117),Z6642,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4242,Z7539,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1652 96),Z5058,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2349 48),Z6020,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3393,(R Z6904 u74 74),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z275,Z3654,(R Z7109 u85 85),Z275⟩,⟨Z1162,Z4530,(R Z7711 u89 89),Z1162⟩,⟨Z1945,Z5260,Z1945,Z1945⟩,⟨Z2776,Z6313,Z2776,Z2776⟩⟩,⟨⟨Z398,Z3863,(R Z7248 u74 74),Z398⟩,⟨(R u75 Z1405 75),Z4733,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u112 Z2074 112),Z5474,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3018,(R Z6464 u85 85),Z3018,Z3018⟩⟩,⟨⟨(R Z665 u73 73),Z4098,Z7452,(R Z665 u73 73)⟩,⟨(R u96 Z1559 96),Z4875,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2249 48),Z5785,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3205 u110 110),Z6723,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z936,Z4298,(R Z7581 u89 89),Z936⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5101,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2407 48),(R Z6058 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3458,Z6941,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z3515,(R Z6974 u85 85),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨Z1021,Z4366,Z7625,Z1021⟩,⟨(R (R Z1817 u67 67) u115 115),Z5164,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2461 48),Z6114,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z299,Z3710,Z7165,Z299⟩,⟨(R u32 Z1221 32),Z4598,Z7768,(R u32 Z1221 32)⟩,⟨Z1977,Z5305,Z1977,Z1977⟩,⟨(R (R Z2865 u52 52) u55 55),(R Z6360 u89 89),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z475,Z3974,(R Z7284 u74 74),Z475⟩,⟨(R u96 Z1451 96),Z4768,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2146,Z5541,Z2146,Z2146⟩,⟨Z3075,(R Z6532 u89 89),Z3075,Z3075⟩⟩,⟨⟨Z724,Z4164,(R Z7490 u89 89),Z724⟩,⟨(R u96 Z1604 96),Z4929,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2303,Z5864,Z2303,Z2303⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6793,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z178,Z3559,Z7017,Z178⟩,⟨Z1095,Z4430,(R Z7657 u85 85),Z1095⟩,⟨(R u116 Z1854 116),Z5202,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u112 (R Z2487 u110 110) 112),(R (R Z6185 u74 74) u85 85),(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩⟩,⟨⟨Z341,Z3760,(R Z7212 u74 74),Z341⟩,⟨Z1313,Z4646,Z7831,Z1313⟩,⟨Z2016,Z5418,Z2016,Z2016⟩,⟨Z2946,Z6397,Z2946,Z2946⟩⟩,⟨⟨(R Z590 u11 11),Z4024,(R Z7412 u89 89),(R Z590 u11 11)⟩,⟨Z1488,Z4803,Z1488,Z1488⟩,⟨(R (R Z2188 u74 74) u110 110),Z5652,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨(R (R Z3130 u53 53) u57 57),Z6576,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u75 Z769 75),Z4212,(R Z7515 u89 89),(R u75 Z769 75)⟩,⟨(R u32 Z1639 32),Z4981,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2334,(R Z5962 u74 74),Z2334,Z2334⟩,⟨Z3352,Z6856,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3619,Z7073,(R u65 Z231 65)⟩,⟨Z1140,Z4484,(R Z7695 u89 89),Z1140⟩,⟨(R Z1918 u117 117),Z5230,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u116 (R Z2679 u115 115) 116),(R Z6224 u74 74),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨Z375,Z3832,(R (R Z7233 u74 74) u85 85),Z375⟩,⟨(R Z1359 u74 74),Z4696,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2045 48),Z5452,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2994 u114 114),Z6422,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z634,Z4068,(R Z7433 u85 85),Z634⟩,⟨(R u32 Z1531 32),Z4852,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2229,Z5723,Z2229,Z2229⟩,⟨Z3163,Z6648,Z3163,Z3163⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4254,Z7549,(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1656 96),Z5063,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2359 48),(R Z6034 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3399,(R Z6908 u74 74),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z282,Z3661,(R Z7116 u85 85),Z282⟩,⟨(R u119 Z1184 119),Z4542,(R Z7717 u89 89),(R u119 Z1184 119)⟩,⟨Z1951,Z5266,Z1951,Z1951⟩,⟨(R (R Z2783 u114 114) u117 117),Z6317,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z404,Z3870,(R Z7254 u74 74),Z404⟩,⟨(R u32 Z1414 32),Z4737,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2084,Z5479,Z2084,Z2084⟩,⟨Z3028,(R Z6484 u85 85),Z3028,Z3028⟩⟩,⟨⟨(R Z670 u73 73),Z4110,Z7458,(R Z670 u73 73)⟩,⟨Z1572,Z4904,Z1572,Z1572⟩,⟨(R u48 Z2259 48),Z5799,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3210 u110 110),Z6735,(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4314,(R Z7587 u89 89),(R (R Z957 u3 3) u17 17)⟩,⟨Z1756,Z5114,Z1756,Z1756⟩,⟨(R u48 Z2411 48),Z6064,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3464,(R Z6948 u89 89),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3522,(R Z6982 u89 89),(R u65 Z67 65)⟩,⟨(R u116 Z1025 116),Z4386,(R (R Z7636 u85 85) u89 89),(R u116 Z1025 116)⟩,⟨Z1822,Z5177,Z1822,Z1822⟩,⟨(R u48 Z2467 48),(R Z6127 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z310,Z3716,(R (R Z7191 u74 74) u89 89),Z310⟩,⟨(R u96 Z1236 96),Z4610,Z7775,(R u96 Z1236 96)⟩,⟨Z1992,Z5309,Z1992,Z1992⟩,⟨(R u119 Z2870 119),Z6366,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨(R u75 Z548 75),Z3984,(R Z7291 u74 74),(R u75 Z548 75)⟩,⟨(R u96 Z1458 96),Z4773,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2158,Z5586,Z2158,Z2158⟩,⟨Z3081,Z6544,Z3081,Z3081⟩⟩,⟨⟨(R Z746 u11 11),Z4178,Z7494,(R Z746 u11 11)⟩,⟨(R u96 Z1608 96),Z4933,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2308,Z5870,Z2308,Z2308⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6811,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z184,Z3572,Z7029,Z184⟩,⟨Z1102,Z4444,(R Z7666 u85 85),Z1102⟩,⟨(R u116 Z1860 116),Z5209,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R Z6193 u74 74),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117)⟩⟩,⟨⟨(R Z348 u67 67),Z3764,(R Z7217 u74 74),(R Z348 u67 67)⟩,⟨Z1322,Z4660,Z1322,Z1322⟩,⟨(R u119 Z2020 119),Z5433,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2965,(R Z6404 u85 85),Z2965,Z2965⟩⟩,⟨⟨(R u75 Z601 75),Z4034,Z7416,(R u75 Z601 75)⟩,⟨Z1508,Z4807,Z1508,Z1508⟩,⟨(R Z2211 u11 11),Z5671,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3135,Z6598,Z3135,Z3135⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4224,(R Z7521 u89 89),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1644 96),Z5013,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2339,Z5972,Z2339,Z2339⟩,⟨Z3373,Z6883,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z247,Z3635,Z7081,Z247⟩,⟨(R Z1144 u85 85),Z4502,(R Z7700 u89 89),(R Z1144 u85 85)⟩,⟨(R Z1923 u117 117),Z5237,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2750,Z6294,Z2750,Z2750⟩⟩,⟨⟨Z380,Z3853,(R (R Z7238 u74 74) u89 89),Z380⟩,⟨Z1375,Z4710,Z1375,Z1375⟩,⟨(R u112 Z2058 112),Z5456,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2999,Z6444,Z2999,Z2999⟩⟩,⟨⟨Z648,Z4080,(R Z7437 u89 89),Z648⟩,⟨(R u32 Z1535 32),Z4861,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u75 Z2233 75),Z5742,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3180,Z6688,Z3180,Z3180⟩⟩,⟨⟨Z921,Z4270,(R (R Z7567 u85 85) u89 89),Z921⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5068,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2363 48),Z6044,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3436,(R Z6914 u74 74),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z287,Z3668,(R Z7121 u89 89),Z287⟩,⟨(R u119 Z1194 119),Z4556,(R Z7730 u89 89),(R u119 Z1194 119)⟩,⟨Z1957,Z5273,Z1957,Z1957⟩,⟨(R u119 Z2822 119),Z6324,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z3875,(R Z7258 u74 74),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u32 Z1424 32),Z4746,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2112,Z5492,Z2112,Z2112⟩,⟨Z3035,(R Z6494 u89 89),Z3035,Z3035⟩⟩,⟨⟨Z678,Z4122,Z7466,Z678⟩,⟨(R u32 Z1576 32),Z4911,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2273 112),Z5811,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3235 u55 55),(R Z6751 u74 74),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4326,Z7594,(R (R Z988 u67 67) u115 115)⟩,⟨(R Z1762 u114 114),Z5137,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u112 Z2431 112),Z6076,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3489,Z6952,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3528,(R Z6987 u89 89),Z141⟩,⟨(R u116 Z1034 116),Z4402,(R (R Z7642 u85 85) u89 89),(R u116 Z1034 116)⟩,⟨(R Z1843 u52 52),Z5185,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2474 112),Z6168,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3733,(R Z7201 u74 74),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1244 96),Z4622,Z7796,(R u96 Z1244 96)⟩,⟨Z2004,Z5323,Z2004,Z2004⟩,⟨(R u116 Z2885 116),Z6373,(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z3996,(R Z7400 u89 89),(R u75 (R Z561 u73 73) 75)⟩,⟨Z1477,Z4777,Z1477,Z1477⟩,⟨Z2165,Z5606,Z2165,Z2165⟩,⟨(R u116 Z3093 116),Z6564,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R u75 Z761 75),Z4192,(R Z7502 u85 85),(R u75 Z761 75)⟩,⟨(R u32 Z1630 32),Z4955,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2313,(R Z5887 u74 74),Z2313,Z2313⟩,⟨Z3328,(R Z6829 u89 89),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3591,(R Z7043 u74 74),(R Z188 u67 67)⟩,⟨Z1116,Z4454,(R Z7672 u85 85),Z1116⟩,⟨Z1871,Z5214,Z1871,Z1871⟩,⟨(R u116 Z2671 116),(R Z6198 u74 74),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z353,Z3817,(R Z7224 u74 74),Z353⟩,⟨Z1333,Z4670,Z1333,Z1333⟩,⟨Z2025,Z5437,Z2025,Z2025⟩,⟨Z2978,Z6412,Z2978,Z2978⟩⟩,⟨⟨(R u9 Z619 9),Z4050,Z7422,(R u9 Z619 9)⟩,⟨(R (R Z1517 u85 85) u89 89),Z4811,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2218,Z5692,Z2218,Z2218⟩,⟨Z3150,Z6624,Z3150,Z3150⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4234,Z7531,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1648 96),Z5028,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2343 u110 110),Z5994,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3380,(R Z6890 u89 89),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z267,Z3642,(R Z7096 u89 89),Z267⟩,⟨Z1148,Z4514,(R Z7705 u89 89),Z1148⟩,⟨Z1930,Z5243,Z1930,Z1930⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6306 u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z389,Z3859,(R (R Z7243 u74 74) u89 89),Z389⟩,⟨(R u75 Z1394 75),Z4722,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u112 Z2067 112),Z5467,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u51 Z3007 51),(R (R Z6452 u85 85) u89 89),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z658,Z4090,(R Z7443 u89 89),Z658⟩,⟨(R u96 Z1549 96),Z4867,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2242,Z5746,Z2242,Z2242⟩,⟨Z3189,Z6717,Z3189,Z3189⟩⟩,⟨⟨(R Z931 u114 114),Z4288,(R Z7576 u85 85),(R Z931 u114 114)⟩,⟨Z1723,Z5072,Z1723,Z1723⟩,⟨(R u48 Z2403 48),Z6050,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3452,Z6933,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z291,Z3675,Z7130,Z291⟩,⟨(R u32 Z1206 32),Z4572,Z7740,(R u32 Z1206 32)⟩,⟨Z1966,Z5284,Z1966,Z1966⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),Z6342,(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨(R u9 Z460 9),Z3879,(R Z7264 u74 74),(R u9 Z460 9)⟩,⟨(R u32 Z1431 32),Z4754,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2133 u73 73),Z5502,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3044,(R Z6503 u89 89),Z3044,Z3044⟩⟩,⟨⟨Z694,Z4134,Z7472,Z694⟩,⟨(R u32 Z1580 32),Z4916,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2280 112),Z5815,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u119 Z3252 119),(R Z6757 u74 74),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R Z1011 u52 52),Z4342,Z7602,(R Z1011 u52 52)⟩,⟨(R u51 Z1771 51),Z5144,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u112 Z2435 112),Z6094,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3496,(R Z6960 u89 89),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3510,(R (R Z6971 u85 85) u89 89),(R u65 Z23 65)⟩,⟨Z1017,Z4354,Z7611,Z1017⟩,⟨(R Z1812 u115 115),Z5158,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2458 48),Z6110,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z296,Z3683,Z7150,Z296⟩,⟨(R u32 Z1216 32),Z4590,Z7753,(R u32 Z1216 32)⟩,⟨(R Z1974 u110 110),Z5298,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z2861 u52 52) u55 55),(R Z6354 u85 85),(R (R Z2861 u52 52) u55 55),(R (R Z2861 u52 52) u55 55)⟩⟩,⟨⟨(R u9 Z469 9),Z3884,(R Z7275 u74 74),(R u9 Z469 9)⟩,⟨(R u96 Z1445 96),Z4763,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2141,Z5508,Z2141,Z2141⟩,⟨(R Z3051 u115 115),(R Z6526 u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4154,Z7487,(R (R Z720 u74 74) u110 110)⟩,⟨(R u96 Z1601 96),Z4926,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2292,Z5849,Z2292,Z2292⟩,⟨Z3264,(R Z6782 u89 89),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3543,Z7002,(R (R Z162 u2 2) u3 3)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4418,(R Z7651 u85 85),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u116 Z1850 116),Z5197,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2483 112),(R Z6180 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z335,Z3756,(R Z7206 u74 74),Z335⟩,⟨(R (R Z1276 u17 17) u57 57),Z4634,Z7825,(R (R Z1276 u17 17) u57 57)⟩,⟨(R u119 Z2013 119),Z5375,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u113 Z2933 113),Z6389,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z585,Z4014,Z7409,Z585⟩,⟨Z1484,Z4800,Z1484,Z1484⟩,⟨(R (R Z2185 u74 74) u110 110),Z5636,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3109,Z6573,Z3109,Z3109⟩⟩,⟨⟨Z766,Z4202,(R Z7512 u89 89),Z766⟩,⟨(R u32 Z1636 32),Z4960,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2319,Z5954,Z2319,Z2319⟩,⟨Z3339,(R Z6836 u89 89),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3616,Z7068,(R u65 Z221 65)⟩,⟨Z1137,Z4474,(R Z7690 u89 89),Z1137⟩,⟨Z1899,Z5221,Z1899,Z1899⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R Z6216 u74 74),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩⟩,⟨⟨Z360,Z3829,(R (R Z7229 u74 74) u85 85),Z360⟩,⟨(R (R Z1356 u74 74) u89 89),Z4686,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2039 48),Z5442,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2988,Z6418,Z2988,Z2988⟩⟩,⟨⟨Z628,Z4062,(R Z7427 u85 85),Z628⟩,⟨(R u32 Z1522 32),Z4839,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2226,Z5712,Z2226,Z2226⟩,⟨(R Z3156 u117 117),Z6644,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z883,Z4246,Z7541,Z883⟩,⟨(R u96 Z1653 96),Z5059,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2350 48),Z6024,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3394,(R (R Z6905 u74 74) u85 85),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z276,Z3656,(R Z7110 u85 85),Z276⟩,⟨(R Z1173 u55 55),Z4534,(R Z7713 u89 89),(R Z1173 u55 55)⟩,⟨Z1946,Z5263,Z1946,Z1946⟩,⟨Z2780,Z6314,Z2780,Z2780⟩⟩,⟨⟨Z400,Z3864,(R Z7249 u74 74),Z400⟩,⟨(R u75 Z1406 75),Z4734,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u112 Z2076 112),Z5476,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u51 Z3019 51),(R Z6468 u85 85),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨(R Z666 u73 73),Z4102,Z7453,(R Z666 u73 73)⟩,⟨(R u96 Z1560 96),Z4889,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2253 48),Z5788,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3206,Z6724,Z3206,Z3206⟩⟩,⟨⟨Z941,Z4302,(R Z7583 u89 89),Z941⟩,⟨Z1749,Z5103,Z1749,Z1749⟩,⟨(R u48 Z2408 48),Z6061,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3460,Z6944,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3517,(R Z6975 u85 85),(R u65 Z62 65)⟩,⟨(R u116 Z1022 116),Z4370,(R (R Z7633 u85 85) u89 89),(R u116 Z1022 116)⟩,⟨Z1818,Z5167,Z1818,Z1818⟩,⟨(R u48 Z2462 48),Z6120,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z300,Z3712,Z7172,Z300⟩,⟨(R u96 Z1229 96),Z4602,Z7769,(R u96 Z1229 96)⟩,⟨Z1984,Z5306,Z1984,Z1984⟩,⟨(R Z2866 u52 52),Z6361,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z478,Z3976,(R Z7285 u74 74),Z478⟩,⟨(R u96 Z1452 96),Z4769,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2150,Z5557,Z2150,Z2150⟩,⟨(R Z3077 u52 52),Z6534,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z738,Z4166,Z7491,Z738⟩,⟨(R u96 Z1605 96),Z4930,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2304,Z5865,Z2304,Z2304⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6795 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z179,Z3560,Z7019,Z179⟩,⟨Z1098,Z4434,(R Z7659 u85 85),Z1098⟩,⟨(R u116 Z1856 116),Z5203,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u113 Z2518 113),(R (R Z6186 u74 74) u85 85),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z342,Z3761,(R Z7213 u74 74),Z342⟩,⟨Z1315,Z4650,Z7832,Z1315⟩,⟨(R u119 Z2017 119),Z5423,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2958,Z6398,Z2958,Z2958⟩⟩,⟨⟨Z591,Z4026,Z7413,Z591⟩,⟨Z1489,Z4804,Z1489,Z1489⟩,⟨Z2189,Z5658,Z2189,Z2189⟩,⟨(R (R Z3131 u53 53) u57 57),Z6581,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z774,Z4214,(R Z7517 u89 89),Z774⟩,⟨(R u32 Z1640 32),Z4992,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2336,(R Z5963 u74 74),Z2336,Z2336⟩,⟨Z3357,Z6861,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3620,Z7074,(R u65 Z233 65)⟩,⟨Z1141,Z4486,(R Z7696 u89 89),Z1141⟩,⟨Z1919,Z5232,Z1919,Z1919⟩,⟨Z2734,(R Z6226 u74 74),Z2734,Z2734⟩⟩,⟨⟨Z377,Z3847,(R (R Z7235 u74 74) u85 85),Z377⟩,⟨Z1360,Z4698,Z1360,Z1360⟩,⟨(R u48 Z2047 48),Z5453,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2996 u114 114),Z6424,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u9 Z637 9),Z4070,(R Z7434 u89 89),(R u9 Z637 9)⟩,⟨(R u32 Z1532 32),Z4854,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u75 Z2230 75),Z5727,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3165,Z6652,Z3165,Z3165⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4258,Z7550,(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1657 96),Z5065,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2360 48),(R Z6035 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3432,(R Z6909 u74 74),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z283,Z3663,(R Z7117 u85 85),Z283⟩,⟨Z1191,Z4546,(R Z7724 u89 89),Z1191⟩,⟨Z1953,Z5267,Z1953,Z1953⟩,⟨(R (R Z2785 u114 114) u117 117),Z6318,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z405,Z3872,(R Z7255 u74 74),Z405⟩,⟨(R u32 Z1418 32),Z4738,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u9 Z2090 9),Z5480,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z3029,(R Z6488 u85 85),Z3029,Z3029⟩⟩,⟨⟨Z671,Z4114,Z7459,Z671⟩,⟨(R u32 Z1573 32),Z4906,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2260 48),Z5800,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3211,Z6745,Z3211,Z3211⟩⟩,⟨⟨Z967,Z4318,Z7588,Z967⟩,⟨(R Z1759 u114 114),Z5116,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2428 112),Z6065,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3465,Z6949,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3524,(R Z6983 u89 89),(R u65 Z68 65)⟩,⟨Z1027,Z4390,(R (R Z7638 u85 85) u89 89),Z1027⟩,⟨Z1827,Z5178,Z1827,Z1827⟩,⟨(R u48 Z2469 48),Z6130,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z320,Z3719,(R Z7193 u74 74),Z320⟩,⟨(R u96 Z1238 96),Z4614,Z7779,(R u96 Z1238 96)⟩,⟨Z1999,Z5310,Z1999,Z1999⟩,⟨(R u119 (R u116 Z2872 116) 119),Z6368,(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨(R u75 Z557 75),Z3986,(R Z7292 u74 74),(R u75 Z557 75)⟩,⟨Z1466,Z4774,Z1466,Z1466⟩,⟨Z2159,Z5587,Z2159,Z2159⟩,⟨(R u116 Z3086 116),Z6552,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R Z747 u11 11),Z4182,Z7498,(R Z747 u11 11)⟩,⟨(R u32 Z1627 32),Z4935,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2310,Z5871,Z2310,Z2310⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z6818 u85 85) u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z185,Z3585,Z7030,Z185⟩,⟨Z1104,Z4446,(R Z7668 u85 85),Z1104⟩,⟨(R u116 Z1863 116),Z5211,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z6194 u74 74),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨(R Z349 u67 67),Z3810,(R Z7218 u74 74),(R Z349 u67 67)⟩,⟨Z1325,Z4662,Z1325,Z1325⟩,⟨Z2021,Z5434,Z2021,Z2021⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6405 u89 89),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z611,Z4038,Z7418,Z611⟩,⟨(R (R Z1513 u85 85) u89 89),Z4808,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R Z2212 u11 11),Z5674,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3137,Z6600,Z3137,Z3137⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4226,Z7524,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1645 96),Z5014,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2340,Z5974,Z2340,Z2340⟩,⟨Z3375,Z6887,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z261,Z3637,(R Z7083 u85 85),Z261⟩,⟨(R Z1145 u85 85),Z4506,(R Z7702 u89 89),(R Z1145 u85 85)⟩,⟨Z1924,Z5239,Z1924,Z1924⟩,⟨Z2754,Z6298,Z2754,Z2754⟩⟩,⟨⟨Z382,Z3854,(R (R Z7239 u74 74) u89 89),Z382⟩,⟨(R Z1383 u11 11),Z4714,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u112 Z2061 112),Z5459,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u51 Z3004 51),Z6448,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z652,Z4082,(R Z7439 u89 89),Z652⟩,⟨(R u96 Z1546 96),Z4863,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u75 Z2234 75),Z5743,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3181,Z6708,Z3181,Z3181⟩⟩,⟨⟨Z923,Z4274,(R Z7569 u85 85),Z923⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5069,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2364 48),Z6045,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3437,(R Z6915 u74 74),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z288,Z3670,(R Z7123 u89 89),Z288⟩,⟨(R Z1195 u85 85),Z4558,(R Z7732 u89 89),(R Z1195 u85 85)⟩,⟨Z1960,Z5274,Z1960,Z1960⟩,⟨(R u119 Z2823 119),Z6330,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z3876,(R Z7260 u74 74),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u32 Z1425 32),Z4749,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2115,Z5493,Z2115,Z2115⟩,⟨Z3037,(R Z6496 u89 89),Z3037,Z3037⟩⟩,⟨⟨Z679,Z4124,Z7467,Z679⟩,⟨(R u32 Z1577 32),Z4912,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2274 112),Z5812,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3236 u55 55),(R (R Z6752 u74 74) u85 85),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z989,Z4330,Z7595,Z989⟩,⟨(R Z1763 u114 114),Z5139,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u112 Z2432 112),Z6081,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3491,Z6954,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3531,(R Z6989 u89 89),Z158⟩,⟨(R u116 Z1035 116),Z4404,(R Z7643 u85 85),(R u116 Z1035 116)⟩,⟨(R Z1844 u52 52),Z5186,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2475 112),(R Z6174 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z328,Z3735,(R Z7202 u74 74),Z328⟩,⟨(R u96 Z1245 96),Z4624,Z7798,(R u96 Z1245 96)⟩,⟨(R u119 Z2006 119),Z5342,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u113 Z2921 113),Z6374,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z3998,Z7402,(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨Z1479,Z4778,Z1479,Z1479⟩,⟨Z2170,Z5610,Z2170,Z2170⟩,⟨Z3094,Z6568,Z3094,Z3094⟩⟩,⟨⟨(R u75 Z762 75),Z4194,(R Z7503 u85 85),(R u75 Z762 75)⟩,⟨(R u32 Z1631 32),Z4956,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2314,Z5895,Z2314,Z2314⟩,⟨Z3331,(R Z6830 u89 89),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3596,(R Z7044 u74 74),(R Z189 u67 67)⟩,⟨Z1119,Z4458,(R Z7681 u85 85),Z1119⟩,⟨Z1873,Z5216,Z1873,Z1873⟩,⟨(R u116 Z2672 116),(R Z6200 u74 74),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z354,Z3823,(R Z7225 u74 74),Z354⟩,⟨Z1348,Z4672,Z1348,Z1348⟩,⟨Z2030,Z5438,Z2030,Z2030⟩,⟨Z2979,Z6413,Z2979,Z2979⟩⟩,⟨⟨Z621,Z4052,(R (R Z7423 u85 85) u89 89),Z621⟩,⟨(R (R Z1518 u85 85) u89 89),Z4812,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u75 Z2219 75),Z5700,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R Z3152 u117 117),Z6628,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4236,Z7532,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1649 96),Z5053,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2344 u110 110),Z5998,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3384,Z6896,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3644,Z7097,(R (R Z268 u2 2) u5 5)⟩,⟨Z1151,Z4518,(R Z7707 u89 89),Z1151⟩,⟨Z1931,Z5253,Z1931,Z1931⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6308 u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z391,Z3860,(R (R Z7245 u74 74) u89 89),Z391⟩,⟨Z1395,Z4726,Z1395,Z1395⟩,⟨(R u112 Z2070 112),Z5468,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3009,(R Z6456 u85 85),Z3009,Z3009⟩⟩,⟨⟨Z659,Z4092,Z7444,Z659⟩,⟨(R u96 Z1556 96),Z4868,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2243 48),Z5749,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3191,Z6718,Z3191,Z3191⟩⟩,⟨⟨(R Z932 u114 114),Z4290,(R Z7578 u89 89),(R Z932 u114 114)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5078,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2404 48),Z6052,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3454,(R Z6934 u85 85),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z292,Z3677,Z7137,Z292⟩,⟨(R u32 Z1209 32),Z4574,Z7741,(R u32 Z1209 32)⟩,⟨Z1969,Z5287,Z1969,Z1969⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z6346,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨(R u9 Z462 9),Z3880,(R Z7265 u74 74),(R u9 Z462 9)⟩,⟨(R u32 Z1432 32),Z4757,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2134 u73 73),Z5503,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R Z3046 u115 115),(R Z6506 u89 89),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z695,Z4138,Z7473,Z695⟩,⟨(R u32 Z1581 32),Z4921,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2281 112),Z5816,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3253,(R Z6759 u74 74),Z3253,Z3253⟩⟩,⟨⟨(R Z1012 u52 52),Z4344,Z7603,(R Z1012 u52 52)⟩,⟨(R u51 Z1773 51),Z5145,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2436 112),Z6096,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3498,Z6961,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3512,(R Z6972 u85 85),(R u65 Z29 65)⟩,⟨Z1018,Z4358,Z7615,Z1018⟩,⟨(R (R Z1814 u67 67) u115 115),Z5160,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2459 48),Z6111,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z297,Z3684,Z7156,Z297⟩,⟨(R u32 Z1218 32),Z4594,Z7760,(R u32 Z1218 32)⟩,⟨(R Z1975 u110 110),Z5303,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z2862 u52 52) u55 55),(R Z6356 u85 85),(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨Z471,Z3885,(R Z7276 u74 74),Z471⟩,⟨(R u96 Z1446 96),Z4766,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2144,Z5511,Z2144,Z2144⟩,⟨Z3052,(R Z6528 u89 89),Z3052,Z3052⟩⟩,⟨⟨(R Z721 u110 110),Z4158,Z7488,(R Z721 u110 110)⟩,⟨(R u96 Z1602 96),Z4927,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2295,Z5852,Z2295,Z2295⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6786,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3553,Z7004,(R (R Z164 u2 2) u3 3)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4422,(R Z7653 u85 85),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u116 Z1852 116),Z5198,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u112 Z2484 112),(R Z6182 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z336,Z3758,(R Z7208 u74 74),Z336⟩,⟨Z1307,Z4638,Z7826,Z1307⟩,⟨Z2014,Z5414,Z2014,Z2014⟩,⟨(R u113 Z2936 113),Z6392,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z587 u11 11),Z4018,Z7410,(R Z587 u11 11)⟩,⟨Z1485,Z4801,Z1485,Z1485⟩,⟨(R Z2186 u74 74),Z5645,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3115,Z6574,Z3115,Z3115⟩⟩,⟨⟨(R u75 Z767 75),Z4206,(R Z7513 u89 89),(R u75 Z767 75)⟩,⟨(R u32 Z1637 32),Z4961,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2332,Z5955,Z2332,Z2332⟩,⟨Z3341,(R Z6837 u89 89),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3617,(R Z7070 u85 85),(R u65 Z225 65)⟩,⟨Z1138,Z4478,(R Z7692 u89 89),Z1138⟩,⟨Z1901,Z5222,Z1901,Z1901⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z6221 u74 74),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩⟩,⟨⟨Z365,Z3830,(R (R Z7230 u74 74) u85 85),Z365⟩,⟨(R (R Z1357 u74 74) u89 89),Z4690,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u48 Z2041 48),Z5450,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2991,Z6420,Z2991,Z2991⟩⟩,⟨⟨(R u9 Z630 9),Z4064,(R Z7429 u85 85),(R u9 Z630 9)⟩,⟨(R u32 Z1523 32),Z4848,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2227,Z5720,Z2227,Z2227⟩,⟨(R Z3157 u117 117),Z6645,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z894,Z4248,Z7545,Z894⟩,⟨(R u96 Z1654 96),Z5060,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2351 48),Z6029,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3395,(R (R Z6906 u74 74) u89 89),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z277,Z3658,(R Z7111 u85 85),Z277⟩,⟨Z1180,Z4536,(R Z7715 u89 89),Z1180⟩,⟨Z1948,Z5264,Z1948,Z1948⟩,⟨(R (R Z2781 u114 114) u117 117),Z6315,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z401,Z3866,(R Z7250 u74 74),Z401⟩,⟨(R Z1408 u89 89),Z4735,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2079,Z5477,Z2079,Z2079⟩,⟨(R Z3022 u57 57),(R Z6474 u85 85),(R Z3022 u57 57),(R Z3022 u57 57)⟩⟩,⟨⟨(R Z667 u73 73),Z4104,Z7454,(R Z667 u73 73)⟩,⟨(R u96 Z1561 96),Z4900,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2254 48),Z5797,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3207 u110 110),Z6726,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u51 Z943 51),Z4306,(R Z7585 u89 89),(R u51 Z943 51)⟩,⟨Z1751,Z5105,Z1751,Z1751⟩,⟨(R u48 Z2409 48),Z6062,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3462,Z6945,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3519,(R Z6977 u85 85),(R u65 Z64 65)⟩,⟨Z1023,Z4378,(R (R Z7634 u85 85) u89 89),Z1023⟩,⟨Z1819,Z5173,Z1819,Z1819⟩,⟨(R u48 Z2464 48),(R Z6125 u89 89),(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z308,Z3713,(R Z7189 u74 74),Z308⟩,⟨(R u96 Z1232 96),Z4604,Z7773,(R u96 Z1232 96)⟩,⟨Z1988,Z5307,Z1988,Z1988⟩,⟨(R u119 (R u116 Z2867 116) 119),Z6364,(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨(R u75 Z544 75),Z3978,(R Z7286 u74 74),(R u75 Z544 75)⟩,⟨(R u96 Z1456 96),Z4770,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2153,Z5580,Z2153,Z2153⟩,⟨(R Z3078 u52 52),Z6536,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z739,Z4172,Z7492,Z739⟩,⟨(R u96 Z1606 96),Z4931,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2305,Z5866,Z2305,Z2305⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6803,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z180,Z3564,Z7020,Z180⟩,⟨Z1100,Z4438,(R Z7660 u85 85),Z1100⟩,⟨Z1857,Z5206,Z1857,Z1857⟩,⟨(R u113 Z2519 113),(R (R Z6188 u74 74) u85 85),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z346,Z3762,(R (R Z7215 u74 74) u85 85),Z346⟩,⟨Z1316,Z4656,Z7848,Z1316⟩,⟨Z2018,Z5431,Z2018,Z2018⟩,⟨Z2959,Z6400,Z2959,Z2959⟩⟩,⟨⟨(R u75 Z599 75),Z4030,Z7414,(R u75 Z599 75)⟩,⟨Z1490,Z4805,Z1490,Z1490⟩,⟨Z2203,Z5661,Z2203,Z2203⟩,⟨Z3132,Z6584,Z3132,Z3132⟩⟩,⟨⟨Z777,Z4218,(R Z7519 u89 89),Z777⟩,⟨(R u32 Z1642 32),Z5001,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2337,(R Z5964 u74 74),Z2337,Z2337⟩,⟨Z3359,Z6864,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3632,Z7075,(R u65 Z238 65)⟩,⟨(R Z1142 u85 85),Z4490,(R Z7697 u89 89),(R Z1142 u85 85)⟩,⟨(R Z1920 u117 117),Z5233,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2748,(R Z6230 u74 74),Z2748,Z2748⟩⟩,⟨⟨Z378,Z3848,(R (R Z7236 u74 74) u85 85),Z378⟩,⟨Z1362,Z4702,Z1362,Z1362⟩,⟨(R u48 Z2048 48),Z5454,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2997 u114 114),Z6432,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z646,Z4074,(R Z7435 u89 89),Z646⟩,⟨(R u32 Z1533 32),Z4857,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u75 Z2231 75),Z5731,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3166,Z6680,Z3166,Z3166⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4262,Z7551,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1658 96),Z5066,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2361 48),(R Z6036 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3433,(R Z6910 u74 74),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z284,Z3665,(R Z7118 u89 89),Z284⟩,⟨(R u119 Z1192 119),Z4550,(R Z7725 u89 89),(R u119 Z1192 119)⟩,⟨Z1954,Z5270,Z1954,Z1954⟩,⟨(R Z2786 u114 114),Z6320,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z3873,(R Z7256 u74 74),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u32 Z1419 32),Z4740,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u9 Z2096 9),Z5483,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z3031,(R Z6490 u85 85),Z3031,Z3031⟩⟩,⟨⟨Z676,Z4116,Z7460,Z676⟩,⟨(R u32 Z1574 32),Z4907,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2261 48),Z5807,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3233 u55 55),(R Z6749 u74 74),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4320,Z7589,(R (R Z985 u67 67) u115 115)⟩,⟨Z1760,Z5117,Z1760,Z1760⟩,⟨(R u112 Z2429 112),Z6066,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3467,Z6950,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3525,(R Z6984 u89 89),(R u65 Z71 65)⟩,⟨Z1029,Z4394,(R (R Z7640 u85 85) u89 89),Z1029⟩,⟨Z1831,Z5183,Z1831,Z1831⟩,⟨(R u48 Z2471 48),Z6134,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3721,(R Z7195 u74 74),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1241 96),Z4618,Z7780,(R u96 Z1241 96)⟩,⟨(R Z2001 u55 55),Z5312,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u119 (R u116 Z2873 116) 119),Z6370,(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z3990,Z7398,(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨Z1475,Z4775,Z1475,Z1475⟩,⟨Z2162,Z5597,Z2162,Z2162⟩,⟨(R u116 Z3087 116),Z6557,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z748,Z4186,Z7499,Z748⟩,⟨(R u32 Z1628 32),Z4936,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2311,Z5872,Z2311,Z2311⟩,⟨Z3318,(R Z6822 u85 85),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z186,Z3586,(R Z7040 u74 74),Z186⟩,⟨Z1105,Z4450,(R Z7670 u85 85),Z1105⟩,⟨(R u116 Z1864 116),Z5212,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z6196 u74 74),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨(R Z351 u67 67),Z3813,(R Z7219 u74 74),(R Z351 u67 67)⟩,⟨Z1327,Z4664,Z1327,Z1327⟩,⟨(R u119 Z2022 119),Z5435,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6407 u89 89),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z617 u74 74),Z4042,Z7420,(R Z617 u74 74)⟩,⟨(R (R Z1514 u85 85) u89 89),Z4809,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R Z2214 u11 11),Z5678,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3141,Z6609,Z3141,Z3141⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4228,Z7526,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1646 96),Z5016,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2341,(R Z5982 u85 85),Z2341,Z2341⟩,⟨Z3376,Z6888,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z262,Z3639,Z7088,Z262⟩,⟨(R Z1146 u85 85),Z4510,(R Z7703 u89 89),(R Z1146 u85 85)⟩,⟨Z1925,Z5241,Z1925,Z1925⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6302 u85 85),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z383,Z3855,(R (R Z7240 u74 74) u89 89),Z383⟩,⟨(R Z1385 u11 11),Z4718,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u112 Z2064 112),Z5460,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3005,(R (R Z6449 u85 85) u89 89),Z3005,Z3005⟩⟩,⟨⟨Z653,Z4086,(R Z7441 u89 89),Z653⟩,⟨(R u96 Z1547 96),Z4865,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u75 Z2235 75),Z5744,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3182,Z6712,Z3182,Z3182⟩⟩,⟨⟨Z926,Z4278,(R Z7571 u85 85),Z926⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5070,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2401,Z6046,Z2401,Z2401⟩,⟨Z3439,(R Z6916 u74 74),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z289,Z3672,(R Z7125 u89 89),Z289⟩,⟨Z1201,Z4562,Z7734,Z1201⟩,⟨Z1962,Z5275,Z1962,Z1962⟩,⟨(R u119 Z2833 119),Z6332,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z3877,(R Z7262 u74 74),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u32 Z1426 32),Z4751,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2121,Z5499,Z2121,Z2121⟩,⟨Z3038,(R Z6498 u89 89),Z3038,Z3038⟩⟩,⟨⟨Z692,Z4126,Z7469,Z692⟩,⟨(R u32 Z1578 32),Z4913,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2275 112),Z5813,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u119 Z3248 119),(R (R Z6753 u74 74) u89 89),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z992,Z4334,Z7598,Z992⟩,⟨Z1765,Z5140,Z1765,Z1765⟩,⟨(R u112 Z2433 112),Z6084,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3493,Z6956,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3533,(R Z6990 u89 89),Z159⟩,⟨Z1036,Z4406,(R Z7645 u85 85),Z1036⟩,⟨Z1846,Z5189,Z1846,Z1846⟩,⟨(R u112 Z2476 112),(R Z6175 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z329,Z3737,(R (R Z7203 u74 74) u85 85),Z329⟩,⟨(R u96 Z1247 96),Z4626,Z7801,(R u96 Z1247 96)⟩,⟨Z2007,Z5353,Z2007,Z2007⟩,⟨(R u113 Z2924 113),Z6376,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4002,Z7403,(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨Z1480,Z4779,Z1480,Z1480⟩,⟨Z2176,Z5618,Z2176,Z2176⟩,⟨Z3101,Z6569,Z3101,Z3101⟩⟩,⟨⟨(R u75 Z763 75),Z4196,(R Z7505 u85 85),(R u75 Z763 75)⟩,⟨(R u32 Z1632 32),Z4957,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2315,Z5902,Z2315,Z2315⟩,⟨Z3333,(R Z6831 u89 89),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3613,(R Z7046 u74 74),(R Z190 u67 67)⟩,⟨Z1121,Z4462,(R Z7685 u85 85),Z1121⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5217,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2673 116),(R Z6205 u74 74),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z356,Z3826,(R Z7226 u74 74),Z356⟩,⟨Z1351,Z4674,Z1351,Z1351⟩,⟨(R u48 Z2032 48),Z5439,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2982,Z6414,Z2982,Z2982⟩⟩,⟨⟨Z622,Z4054,(R Z7424 u85 85),Z622⟩,⟨Z1519,Z4817,Z1519,Z1519⟩,⟨Z2223,Z5704,Z2223,Z2223⟩,⟨(R Z3153 u117 117),Z6636,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4238,Z7534,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1650 96),Z5056,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2345 u110 110),Z6004,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3388,Z6899,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3649,Z7100,(R (R Z270 u2 2) u5 5)⟩,⟨Z1159,Z4522,(R Z7709 u89 89),Z1159⟩,⟨Z1934,Z5254,Z1934,Z1934⟩,⟨Z2774,Z6310,Z2774,Z2774⟩⟩,⟨⟨Z392,Z3861,(R (R Z7246 u74 74) u89 89),Z392⟩,⟨(R u75 Z1396 75),Z4730,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u112 Z2071 112),Z5469,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u51 Z3016 51),(R Z6458 u85 85),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z660,Z4094,Z7446,Z660⟩,⟨(R u96 Z1557 96),Z4869,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2247 48),Z5752,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3193,(R Z6719 u85 85),Z3193,Z3193⟩⟩,⟨⟨(R Z933 u114 114),Z4294,(R Z7579 u89 89),(R Z933 u114 114)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5089,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2405 48),(R Z6054 u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3455,(R Z6935 u89 89),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z293,Z3679,Z7140,Z293⟩,⟨(R u32 Z1210 32),Z4578,Z7749,(R u32 Z1210 32)⟩,⟨(R Z1971 u110 110),Z5289,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u119 (R Z2838 u115 115) 119),Z6348,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨(R u9 Z463 9),Z3881,(R Z7267 u74 74),(R u9 Z463 9)⟩,⟨Z1437,Z4758,Z1437,Z1437⟩,⟨(R Z2135 u73 73),Z5505,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R Z3047 u115 115),(R Z6508 u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z697,Z4142,Z7481,Z697⟩,⟨(R u32 Z1582 32),Z4922,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2285 112),Z5834,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u119 Z3254 119),(R Z6761 u74 74),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R Z1014 u52 52),Z4346,Z7605,(R Z1014 u52 52)⟩,⟨(R u51 Z1782 51),Z5146,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2437 112),Z6100,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3500,Z6963,Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41960 ok41960)
