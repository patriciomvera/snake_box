import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s25520 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6641539518842936737816) (lf 57349) (lf 57349)) (node (lf 11879686285) (lf 141300532838408) (lf 11879686285) (lf 11879686285)) (node (lf 14027432081) (lf 129751768203276) (lf 14027432081) (lf 14027432081)) (lf 2039929)) (node (node (lf 13624254603) (lf 6863008536317934354460) (lf 13624254603) (lf 13624254603)) (node (lf 12416639157) (lf 141301337702426) (lf 12416639157) (lf 12416639157)) (node (lf 8120901717) (lf 1125982378402398230) (lf 8120901717) (lf 8120901717)) (lf 3293443)) (node (node (lf 5704491033) (lf 9150566932148176764958) (lf 5704491033) (lf 5704491033)) (node (lf 96718788214909369626001440) (lf 135254024396882) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070879) (lf 134153707503732) (lf 14967070879) (lf 14967070879)) (lf 3473729)) (node (node (lf 1302559) (lf 9298059835337991585850) (lf 1302559) (lf 1302559)) (node (lf 129207314784459) (lf 8707745983091911983112) (lf 129207314784459) (lf 129207314784459)) (node (lf 139104127639725) (lf 8707809069770579001418) (lf 139104127639725) (lf 139104127639725)) (lf 3359103))) (node (node (node (lf 4630618117) (lf 7896017195049270280216) (lf 4630618117) (lf 4630618117)) (node (lf 104465350049934) (lf 882794047046451212) (lf 104465350049934) (lf 104465350049934)) (node (lf 8929206034056162730178) (lf 882796795959738382) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 140204713140459)) (node (node (lf 112711552966797) (lf 9371864809538799108124) (lf 112711552966797) (lf 112711552966797)) (node (lf 67623924949019) (lf 2105510) (lf 67623924949019) (lf 67623924949019)) (node (lf 51133398212635) (lf 134150485868566) (lf 51133398212635) (lf 51133398212635)) (lf 3211535)) (node (node (lf 47832447049751) (lf 9371927866530652176424) (lf 47832447049751) (lf 47832447049751)) (node (lf 9445588753034933305504) (lf 630578717978099720) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827037) (lf 945863679390810162) (lf 1827037) (lf 1827037)) (lf 3457357)) (node (node (lf 999903581619609742) (lf 9298239979323086733370) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 100344827939109294114947084) (lf 8707809033486695284744) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140753663525072) (lf 16510779508) (lf 140753663525072) (lf 140753663525072)) (lf 6641512492847125954576))) (node (node (node (lf 13745036271621) (lf 6715326497336932417564) (lf 13745036271621) (lf 13745036271621)) (node (lf 16174686377) (lf 88520215707662) (lf 16174686377) (lf 16174686377)) (node (lf 134704738771141) (lf 945864782929084430) (lf 134704738771141) (lf 134704738771141)) (lf 114852675792889672121417788)) (node (node (lf 81605370651179753903570950) (lf 9371720695450234617886) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8389107757) (lf 909834887673495620) (lf 8389107757) (lf 8389107757)) (node (lf 1126021967399051474) (lf 108864805044250) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3424537)) (node (node (lf 963857191877664914) (lf 9371927868729675431980) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8412670172896167502018) (lf 78074452492296) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990885) (lf 135254023749682) (lf 1990885) (lf 1990885)) (lf 3440993)) (node (node (lf 12148121733) (lf 9372062994310682837068) (lf 12148121733) (lf 12148121733)) (node (lf 8707854109071898132676) (lf 9002650696090946486284) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1675405039931916340) (lf 7526983229984559317008))) (node (node (node (lf 900803498022609028) (lf 6862963500321660567580) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 101717107859607) (lf 141297310711830) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068499) (lf 137448483930126) (lf 135804653068499) (lf 135804653068499)) (lf 1153061708849987774)) (node (node (lf 9346855575561) (lf 7822257243650597011486) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228243487) (lf 137452242346106) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 2015258) (lf 14832804045) (lf 14832804045)) (lf 3326251)) (node (node (lf 32437673615371) (lf 7822320306140008218676) (lf 32437673615371) (lf 32437673615371)) (node (lf 114912455598217) (lf 9127018504) (lf 114912455598217) (lf 114912455598217)) (node (lf 8121098281) (lf 1108019661906018372) (lf 8121098281) (lf 8121098281)) (lf 3408249)) (node (node (lf 12416524455) (lf 9372063002007264231514) (lf 12416524455) (lf 12416524455)) (node (lf 999913480378728590) (lf 108861046800396) (lf 999913480378728590) (lf 999913480378728590)) (lf 9298262528114529304756) (lf 9371864802941729341456)))) (node (node (node (node (lf 1138821) (lf 7822131139562495524888) (lf 1138821) (lf 1138821)) (node (lf 15906218125) (lf 17248092168) (lf 15906218125) (lf 15906218125)) (node (lf 1728595) (lf 675618012786769934) (lf 1728595) (lf 1728595)) (lf 136905775554745)) (node (node (lf 24740957921293) (lf 7527109337371195686940) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416622761) (lf 134151224066074) (lf 12416622761) (lf 12416622761)) (node (lf 8120901657) (lf 1107993270539550742) (lf 8120901657) (lf 8120901657)) (lf 3416479)) (node (node (lf 5704491013) (lf 9372080983420424912926) (lf 5704491013) (lf 5704491013)) (node (lf 1564833) (lf 1157562559026380908) (lf 1564833) (lf 1564833)) (node (lf 17114587343) (lf 1098989370893828170) (lf 17114587343) (lf 17114587343)) (lf 3178821)) (node (node (lf 34636696870927) (lf 9298077849736501100602) (lf 34636696870927) (lf 34636696870927)) (node (lf 120410416439435) (lf 909835985507401736) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104396091565) (lf 9003074068540780544074) (lf 139104396091565) (lf 139104396091565)) (lf 3506559))) (node (node (node (lf 13221568645) (lf 7822257240352062128152) (lf 13221568645) (lf 13221568645)) (node (lf 3288702993) (lf 945844441829752844) (lf 3288702993) (lf 3288702993)) (node (lf 8929206034056095482002) (lf 1125991175838187534) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 138004481663163)) (node (node (lf 7527046286980976582794) (lf 8855419025868775440412) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 137451705696443) (lf 107762944606258) (lf 137451705696443) (lf 137451705696443)) (node (lf 67626072694859) (lf 107763280150554) (lf 67626072694859) (lf 67626072694859)) (lf 3440913)) (node (node (lf 10256777044238889312262) (lf 7527055302971760164908) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1728707) (lf 7748263089678137262088) (lf 1728707) (lf 1728707)) (node (lf 1826977) (lf 115462009143346) (lf 1826977) (lf 1826977)) (lf 3457359)) (node (node (lf 270365) (lf 9372080998813587701818) (lf 270365) (lf 270365)) (node (lf 121509793849541) (lf 129751499767816) (lf 121509793849541) (lf 121509793849541)) (lf 16577896691) (lf 5829873768000938803216))) (node (node (node (lf 40134926082057) (lf 7600770212876601507868) (lf 40134926082057) (lf 40134926082057)) (node (lf 168229171789875) (lf 88520215904270) (lf 168229171789875) (lf 168229171789875)) (node (lf 1098999269854716114) (lf 1126008768024231950) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 9445872513900345131196)) (node (node (lf 113809185431691) (lf 8043564129339985739806) (lf 113809185431691) (lf 113809185431691)) (node (lf 12685107357) (lf 17248583748) (lf 12685107357) (lf 12685107357)) (node (lf 6241869909) (lf 1622042) (lf 6241869909) (lf 6241869909)) (lf 3293467)) (node (node (lf 1253401) (lf 9372080991117006307372) (lf 1253401) (lf 1253401)) (node (lf 8412670172895966150788) (lf 675614712641273864) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443613413) (lf 16375513138) (lf 16443613413) (lf 16443613413)) (lf 3539297)) (node (node (lf 125355869667460) (lf 9150666041026793046100) (lf 125355869667460) (lf 125355869667460)) (node (lf 8707854107422429315212) (lf 82472767504396) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 134706483601589) (lf 6862963493724590800912))) (node (node (node (lf 1138699) (lf 9297933718055750565916) (lf 1138699) (lf 1138699)) (node (lf 135801968320663) (lf 17248206870) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068487) (lf 108861717692438) (lf 135804653068487) (lf 135804653068487)) (lf 1056889)) (node (node (lf 82209907429036952849072140) (lf 9150422816960100646942) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12819325103) (lf 1062960573539254346) (lf 12819325103) (lf 12819325103)) (node (lf 9298154428528259072156) (lf 111061815083058) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3195187)) (node (node (lf 10404368998033204142090) (lf 9150566944242804670516) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 936859236700815496) (lf 882796795557085192) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906726091) (lf 1098989373041311818) (lf 15906726091) (lf 15906726091)) (lf 3539321)) (node (node (lf 11879653513) (lf 9372081032898448162936) (lf 11879653513) (lf 11879653513)) (node (lf 5436465169) (lf 1125976880844259340) (lf 5436465169) (lf 5436465169)) (lf 136905775538359) (lf 9372026932528314974224)))) (node (node (node (node (lf 1597579) (lf 6641602569237720039448) (lf 1597579) (lf 1597579)) (node (lf 4228243471) (lf 1157503178955145228) (lf 4228243471) (lf 4228243471)) (node (lf 185823505596499) (lf 7748308128972945932302) (lf 185823505596499) (lf 185823505596499)) (lf 2056315)) (node (node (lf 42334217805837) (lf 9150422815860589019164) (lf 42334217805837) (lf 42334217805837)) (node (lf 16711622825) (lf 141304022384666) (lf 16711622825) (lf 16711622825)) (node (lf 14564384921) (lf 111060741341206) (lf 14564384921) (lf 14564384921)) (lf 3547567)) (node (node (lf 1237015) (lf 9150422822457658785832) (lf 1237015) (lf 1237015)) (node (lf 1548449) (lf 16778535034) (lf 1548449) (lf 1548449)) (node (lf 778329) (lf 1126015366704611410) (lf 778329) (lf 778329)) (lf 3293509)) (node (node (lf 86441664369572614550798358) (lf 8043735281518988918842) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8634058123378647646346) (lf 1098987169857306632) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 139104127393965) (lf 129756465823826) (lf 139104127393965) (lf 139104127393965)) (lf 878304192388087836))) (node (node (node (lf 1006706695) (lf 7822320290746845429784) (lf 1006706695) (lf 1006706695)) (node (lf 11879702701) (lf 17248124940) (lf 11879702701) (lf 11879702701)) (node (lf 7852433491) (lf 1062927584633176078) (lf 7852433491) (lf 7852433491)) (lf 9372081034554964132026)) (node (node (lf 17043571204107) (lf 9372026939125384740892) (lf 17043571204107) (lf 17043571204107)) (node (lf 4094124085) (lf 115459526115378) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825608357357961290) (lf 134151559610394) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3277077)) (node (node (lf 118207768879251) (lf 9371783753541599313964) (lf 118207768879251) (lf 118207768879251)) (node (lf 1459212463857270853) (lf 1107962483273990152) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1810593) (lf 137452242026546) (lf 1810593) (lf 1810593)) (lf 3293523)) (node (node (lf 1319069) (lf 7896161338824648720460) (lf 1319069) (lf 1319069)) (node (lf 130305886871693) (lf 137448081276936) (lf 130305886871693) (lf 130305886871693)) (lf 16577880275) (lf 7379400270195359711248))) (node (node (node (lf 79791760605869319544422404) (lf 8855148809891132719132) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11363716799950966136882) (lf 909815644944941070) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1761367) (lf 115458251046926) (lf 1761367) (lf 1761367)) (lf 2089087)) (node (node (lf 113811198697611) (lf 7822230222052832739358) (lf 113811198697611) (lf 113811198697611)) (node (lf 16980091061) (lf 1126007669787672644) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 13556596762) (lf 8389369941) (lf 8389369941)) (lf 3359007)) (node (node (lf 828750302635278472) (lf 9150566940944269787182) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 117661167575234) (lf 7748308125674411048968) (lf 117661167575234) (lf 117661167575234)) (node (lf 2007269) (lf 111063828348996) (lf 2007269) (lf 2007269)) (lf 3457393)) (node (node (lf 100067236446375) (lf 9372081013107238862932) (lf 100067236446375) (lf 100067236446375)) (node (lf 114912858300615) (lf 108861046603788) (lf 114912858300615) (lf 114912858300615)) (lf 136905641074869) (lf 7527055287578597376016))) (node (node (node (lf 5033271307) (lf 7527055294175667142684) (lf 5033271307) (lf 5033271307)) (node (lf 9076653869361651826838) (lf 17248337946) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191327264458147414166) (lf 1062940781591756822) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2105593)) (node (node (lf 97316510998665) (lf 7600977379558972555294) (lf 97316510998665) (lf 97316510998665)) (node (lf 12819292319) (lf 1098989370558283850) (lf 12819292319) (lf 12819292319)) (node (lf 6376087583) (lf 13154697284) (lf 6376087583) (lf 6376087583)) (lf 3326259)) (node (node (lf 1946378253) (lf 9372080995515052818484) (lf 1946378253) (lf 1946378253)) (node (lf 1663051) (lf 882780298319118344) (lf 1663051) (lf 1663051)) (node (lf 68727060930637) (lf 15839314028) (lf 68727060930637) (lf 68727060930637)) (lf 3277179)) (node (node (lf 1342104577880981514) (lf 1157502079175065608) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 5436416017) (lf 909835985775837196) (lf 5436416017) (lf 5436416017)) (lf 140204310421719) (lf 6641530511643681980440)))) (node (node (node (node (lf 872488965) (lf 7600842268271616311320) (lf 872488965) (lf 872488965)) (node (lf 104465417232550) (lf 141296639623180) (lf 104465417232550) (lf 104465417232550)) (node (lf 133605361377491) (lf 108861180821518) (lf 133605361377491) (lf 133605361377491)) (lf 69827243499579)) (node (node (lf 112709673787531) (lf 7822338307344378200092) (lf 112709673787531) (lf 112709673787531)) (node (lf 67624059232283) (lf 115459862306898) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711885001) (lf 9002956946363166375958) (lf 16711885001) (lf 16711885001)) (lf 3326217)) (node (node (lf 30238247673863) (lf 9371846801737359360040) (lf 30238247673863) (lf 30238247673863)) (node (lf 2105529) (lf 141304023400570) (lf 2105529) (lf 2105529)) (node (lf 1056857) (lf 2015398) (lf 1056857) (lf 1056857)) (lf 3260747)) (node (node (lf 122608365592727) (lf 9150566947541339553850) (lf 122608365592727) (lf 122608365592727)) (node (lf 42336231399437) (lf 8707773004689676255240) (lf 42336231399437) (lf 42336231399437)) (node (lf 9298240007368015970476) (lf 16510500946) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 963886881576763476))) (node (node (node (lf 13745036271623) (lf 9372080980121890029592) (lf 13745036271623) (lf 13745036271623)) (node (lf 11879686313) (lf 141303754096652) (lf 11879686313) (lf 11879686313)) (node (lf 134704738771155) (lf 7748515294555805351950) (lf 134704738771155) (lf 134704738771155)) (lf 68727732084845)) (node (node (lf 43432789811215) (lf 8043537107742221467678) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094074925) (lf 137449758998578) (lf 4094074925) (lf 4094074925)) (node (lf 138003676356819) (lf 111055640870938) (lf 138003676356819) (lf 138003676356819)) (lf 3277079)) (node (node (lf 118208171532435) (lf 9371864818334892130348) (lf 118208171532435) (lf 118208171532435)) (node (lf 117111747322053) (lf 639585917232857096) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105553) (lf 1098989367538040882) (lf 2105553) (lf 2105553)) (lf 3490139)) (node (node (lf 11611218053) (lf 8855419052257054507084) (lf 11611218053) (lf 11611218053)) (node (lf 130306960629957) (lf 891790800940285964) (lf 130306960629957) (lf 130306960629957)) (lf 68727597867093) (lf 9371648630159615164432))) (node (node (node (lf 110511187435657) (lf 6862945485923151052828) (lf 110511187435657) (lf 110511187435657)) (node (lf 1499191) (lf 1098966829294845966) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 129751902421006) (lf 135804250415303) (lf 135804250415303)) (lf 1720445434923302974)) (node (node (lf 927837190414786698) (lf 8043600158137004769310) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 4228341807) (lf 1622177) (lf 4228341807) (lf 4228341807)) (node (lf 14832853205) (lf 1099008059235991578) (lf 14832853205) (lf 14832853205)) (lf 3162411)) (node (node (lf 972878685320454280) (lf 9372080992216517935150) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 114912455614661) (lf 882780298318921736) (lf 114912455614661) (lf 114912455614661)) (node (lf 991305) (lf 9003074065242245660740) (lf 991305) (lf 991305)) (lf 3309941)) (node (node (lf 12215238823) (lf 9150666044325327929434) (lf 12215238823) (lf 12215238823)) (node (lf 113813078204559) (lf 91268860755980) (lf 113813078204559) (lf 113813078204559)) (lf 9298276040563618513108) (lf 7600959357463881646096))) (node (node (node (lf 221195) (lf 6862999529118679597084) (lf 221195) (lf 221195)) (node (lf 8120639541) (lf 13288874010) (lf 8120639541) (lf 8120639541)) (node (lf 9076798001593970114710) (lf 909809593067388950) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195139)) (node (node (lf 14161207443) (lf 9298077834343338311710) (lf 14161207443) (lf 14161207443)) (node (lf 17114325151) (lf 1157562556744679498) (lf 17114325151) (lf 17114325151)) (node (lf 8523603999) (lf 111063963320394) (lf 8523603999) (lf 8523603999)) (lf 3350935)) (node (node (lf 103364831715468) (lf 9372026953419035902006) (lf 103364831715468) (lf 103364831715468)) (node (lf 1486237360156401674) (lf 1062924286098292744) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1639371844329504812) (lf 2015430) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3391869)) (node (node (lf 163831125229578) (lf 91270270746632) (lf 163831125229578) (lf 163831125229578)) (node (lf 16174948559) (lf 115458116829196) (lf 16174948559) (lf 16174948559)) (lf 1144050661371822262) (lf 7600761203478323494936))))) (node (node (node (node (node (lf 90117) (lf 6862900447727854010392) (lf 90117) (lf 90117)) (node (lf 15906250925) (lf 909815644542287880) (lf 15906250925) (lf 15906250925)) (node (lf 16174948553) (lf 16509927436) (lf 16174948553) (lf 16174948553)) (lf 8121131097)) (node (node (lf 13624270987) (lf 7379517370382741323804) (lf 13624270987) (lf 13624270987)) (node (lf 12416639145) (lf 129753177489434) (lf 12416639145) (lf 12416639145)) (node (lf 5973385241) (lf 7748515298953851863062) (lf 5973385241) (lf 5973385241)) (lf 3318163)) (node (node (lf 3556974597) (lf 9298140884738121613342) (lf 3556974597) (lf 3556974597)) (node (lf 1564861) (lf 141303754670162) (lf 1564861) (lf 1564861)) (node (lf 14967038159) (lf 137452242387066) (lf 14967038159) (lf 14967038159)) (lf 3506497)) (node (node (lf 17044242358287) (lf 8043699252721969889338) (lf 17044242358287) (lf 17044242358287)) (node (lf 120410282221707) (lf 107761266884616) (lf 120410282221707) (lf 120410282221707)) (node (lf 130307900154029) (lf 115462277578826) (lf 130307900154029) (lf 130307900154029)) (lf 3383707))) (node (node (node (lf 565253) (lf 8043591147639215128600) (lf 565253) (lf 565253)) (node (lf 3288719405) (lf 108862456823820) (lf 3288719405) (lf 3288719405)) (node (lf 8043744303020015894674) (lf 1062940781054885902) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 139105067229403)) (node (node (lf 6346382602072256233604) (lf 8043708243428550230044) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8254873627) (lf 134151559979124) (lf 8254873627) (lf 8254873627)) (node (lf 67626206978075) (lf 16510009366) (lf 67626206978075) (lf 67626206978075)) (lf 3244303)) (node (node (lf 47832446984199) (lf 9150666016837537234984) (lf 47832446984199) (lf 47832446984199)) (node (lf 1614019) (lf 7231754255613330292744) (lf 1614019) (lf 1614019)) (node (lf 1827033) (lf 13153894450) (lf 1827033) (lf 1827033)) (lf 3490125)) (node (node (lf 8191210140627843072142) (lf 9372026955618059157562) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 100344827939109294114897932) (lf 115457848393736) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140753663525040) (lf 16779231354) (lf 140753663525040) (lf 140753663525040)) (lf 7379382255796850196496))) (node (node (node (lf 22541666230281) (lf 6862900449926877265948) (lf 22541666230281) (lf 22541666230281)) (node (lf 16174686353) (lf 141296773840910) (lf 16174686353) (lf 16174686353)) (node (lf 134705007206597) (lf 1062958373240930318) (lf 134705007206597) (lf 134705007206597)) (lf 114852675792886373586534460)) (node (node (lf 81605370723237347941498886) (lf 6862972508620426952734) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8389107741) (lf 1062957275004371012) (lf 8389107741) (lf 8389107741)) (node (lf 1126021967399051466) (lf 13153894426) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3473689)) (node (node (lf 963870386017198226) (lf 9150666019036560490540) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 7822338331541218279556) (lf 9002650693891923230728) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876163) (lf 15838576690) (lf 1876163) (lf 1876163)) (lf 3473761)) (node (node (lf 15369412781) (lf 9372081008709192351820) (lf 15369412781) (lf 15369412781)) (node (lf 8117504253868195217548) (lf 675616911664529420) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1675407238955171892) (lf 8043492064049366286352))) (node (node (node (lf 900812294115631236) (lf 7527046286976412385308) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 135802102669479) (lf 141298385469462) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 9224470993237368012814) (lf 135804116164807) (lf 135804116164807)) (lf 2105473)) (node (node (lf 26939175854093) (lf 7896044219945569435678) (lf 26939175854093) (lf 26939175854093)) (node (lf 8523341871) (lf 141304023007354) (lf 8523341871) (lf 8523341871)) (node (lf 16980353237) (lf 137455463251994) (lf 16980353237) (lf 16980353237)) (lf 3391789)) (node (node (lf 50029859659787) (lf 7822338320538517733428) (lf 50029859659787) (lf 50029859659787)) (node (lf 119310502109321) (lf 135249057234952) (lf 119310502109321) (lf 119310502109321)) (node (lf 7583899689) (lf 1126035159927177284) (lf 7583899689) (lf 7583899689)) (lf 3424633)) (node (node (lf 11342766217) (lf 9372081016405773746266) (lf 11342766217) (lf 11342766217)) (node (lf 999913480378695822) (lf 909804095509250060) (lf 999913480378695822) (lf 999913480378695822)) (lf 9298276040562678857908) (lf 9150566924451595370512)))) (node (node (node (node (lf 1204357) (lf 8043492068447412797464) (lf 1204357) (lf 1204357)) (node (lf 1062952877965025420) (lf 1098966828892192776) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1522266157846528083) (lf 7231799294908138962958) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 9445854497302812229816)) (node (node (lf 42333143965709) (lf 7822257242551085383708) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416622745) (lf 16510099482) (lf 12416622745) (lf 12416622745)) (node (lf 14564384981) (lf 909835986446925846) (lf 14564384981) (lf 14564384981)) (lf 3449251)) (node (node (lf 5704687645) (lf 7379535391378320605224) (lf 5704687645) (lf 5704687645)) (node (lf 2105535) (lf 17248977012) (lf 2105535) (lf 2105535)) (node (lf 14966972575) (lf 135253487566922) (lf 14966972575) (lf 14966972575)) (lf 3195205)) (node (node (lf 52228882915343) (lf 9371864826031473524794) (lf 52228882915343) (lf 52228882915343)) (node (lf 8634058124478226456770) (lf 945864782526431240) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 132507057627309) (lf 134153975529546) (lf 132507057627309) (lf 132507057627309)) (lf 3539327))) (node (node (node (lf 1155205) (lf 7896044216647034552344) (lf 1155205) (lf 1155205)) (node (lf 3288670225) (lf 1157540562351046668) (lf 3288670225) (lf 3288670225)) (node (lf 1744981) (lf 108861181018126) (lf 1744981) (lf 1744981)) (lf 9372081034555501134042)) (node (node (lf 7527046286980775231620) (lf 9150566931048665137180) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 137451705696443) (lf 13288874034) (lf 137451705696443) (lf 137451705696443)) (node (lf 50033349713947) (lf 13288914970) (lf 50033349713947) (lf 50033349713947)) (lf 3457297)) (node (node (lf 10256777044239291965446) (lf 7527109346167288709164) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1613893) (lf 8707493781512778776584) (lf 1613893) (lf 1613893)) (node (lf 1810649) (lf 129755660517426) (lf 1810649) (lf 1810649)) (lf 3162451)) (node (node (lf 270361) (lf 9371864833728054919240) (lf 270361) (lf 270361)) (node (lf 130305886871749) (lf 1108015259832909832) (lf 130305886871749) (lf 130305886871749)) (lf 16846332147) (lf 6420169578360718196752))) (node (node (node (lf 79790579942186610048679940) (lf 7822131141761518780444) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 168229171806259) (lf 882794047180668942) (lf 168229171806259) (lf 168229171806259)) (node (lf 1098997070630109380) (lf 7748542316153569624078) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 9445872513900345000124)) (node (node (lf 113811198713999) (lf 6715425577628246376478) (lf 113811198713999) (lf 113811198713999)) (node (lf 16980091067) (lf 1098986072023400516) (lf 16980091067) (lf 16980091067)) (node (lf 6241869901) (lf 134153707094042) (lf 6241869901) (lf 6241869901)) (lf 3375389)) (node (node (lf 1677910025) (lf 8043618181331607306286) (lf 1677910025) (lf 1677910025)) (node (lf 118211393167559) (lf 747680010642571272) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906676933) (lf 2015282) (lf 15906676933) (lf 15906676933)) (lf 3178861)) (node (node (lf 125356406538372) (lf 9298239993616737894484) (lf 125356406538372) (lf 125356406538372)) (node (lf 8707854109071898083468) (lf 91268860559372) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139104933028053) (lf 7600833256674315042832))) (node (node (node (lf 1006739467) (lf 9371720694350722990108) (lf 1006739467) (lf 1006739467)) (node (lf 855785096552431766) (lf 141303754178582) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 122609976533143) (lf 1062931982679490582) (lf 122609976533143) (lf 122609976533143)) (lf 1056881)) (node (node (lf 82209907429036952849072136) (lf 9297996769550045495326) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12819325087) (lf 1157554860163170378) (lf 12819325087) (lf 12819325087)) (node (lf 6376087639) (lf 1359922) (lf 6376087639) (lf 6376087639)) (lf 3227955)) (node (node (lf 10404369013426366930954) (lf 9298140896832749518900) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 972888033719779464) (lf 945847190340386824) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16846250187) (lf 135253487829066) (lf 16846250187) (lf 16846250187)) (lf 3187075)) (node (node (lf 12416524425) (lf 88520082333708) (lf 12416524425) (lf 12416524425)) (node (lf 5436448841) (lf 891820487754678284) (lf 5436448841) (lf 5436448841)) (lf 140204444672215) (lf 9372062961325334003728)))) (node (node (node (node (lf 1597587) (lf 6862963498122637312024) (lf 1597587) (lf 1597587)) (node (lf 97318524477583) (lf 725162012774154252) (lf 97318524477583) (lf 97318524477583)) (node (lf 120410953392339) (lf 82472901722126) (lf 120410953392339) (lf 120410953392339)) (lf 69827377979483)) (node (node (lf 81000834017446539126980612) (lf 9297996768450533867548) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16711622809) (lf 13288915105) (lf 16711622809) (lf 16711622809)) (node (lf 14564368585) (lf 9002920917566147346454) (lf 14564368585) (lf 14564368585)) (lf 3383707)) (node (node (lf 17044108140551) (lf 9297996775047603634216) (lf 17044108140551) (lf 17044108140551)) (node (lf 2105533) (lf 17249026170) (lf 2105533) (lf 2105533)) (node (lf 778321) (lf 15839051884) (lf 778321) (lf 778321)) (lf 3342661)) (node (node (lf 86441664369572614550765582) (lf 8043744288718243676218) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8634058124478159274122) (lf 135253218885640) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9298240007368016167116) (lf 9003074072938827055186) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 963877533110681628))) (node (node (node (lf 1543577607) (lf 7822338305145354944536) (lf 1543577607) (lf 1543577607)) (node (lf 11879702697) (lf 1098966829160628236) (lf 11879702697) (lf 11879702697)) (node (lf 6241820741) (lf 9529868302) (lf 6241820741) (lf 6241820741)) (lf 9298289549712696230074)) (node (node (lf 17043571204103) (lf 9372062967922403770396) (lf 17043571204103) (lf 17043571204103)) (node (lf 4094124077) (lf 1318962) (lf 4094124077) (lf 4094124077)) (node (lf 121510733439179) (lf 16510140442) (lf 121510733439179) (lf 121510733439179)) (lf 3293461)) (node (node (lf 118208171548823) (lf 9150485875051465343020) (lf 118208171548823) (lf 118208171548823)) (node (lf 1459208065542299652) (lf 5534662808028219293704) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1777873) (lf 945866977925742642) (lf 1777873) (lf 1777873)) (lf 3342675)) (node (node (lf 1319065) (lf 8043735291414593568844) (lf 1319065) (lf 1319065)) (node (lf 130306155323589) (lf 1126035155900645384) (lf 130306155323589) (lf 130306155323589)) (lf 16846315731) (lf 7600761199080276983824))) (node (node (node (lf 110510650499205) (lf 9150296715071022415900) (lf 110510650499205) (lf 110510650499205)) (node (lf 16443187381) (lf 945844441963970574) (lf 16443187381) (lf 16443187381)) (node (lf 1540282755513507922) (lf 9002956941965119864846) (lf 1540282755513507922) (lf 1540282755513507922)) (lf 1720445434923532350)) (node (node (lf 113811198828687) (lf 7896017198347805163550) (lf 113811198828687) (lf 113811198828687)) (node (lf 12684992669) (lf 1157562556342026308) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 1062964968028782618) (lf 6241820701) (lf 6241820701)) (lf 3408159)) (node (node (lf 972865490711134344) (lf 9298140893534214635566) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 117661570228418) (lf 82472499068936) (lf 117661570228418) (lf 117661570228418)) (node (lf 1876165) (lf 8707809066472044118084) (lf 1876165) (lf 1876165)) (lf 3482023)) (node (node (lf 100067236446375) (lf 9298140915524447191126) (lf 100067236446375) (lf 100067236446375)) (node (lf 114912858300559) (lf 945832893064888332) (lf 114912858300559) (lf 114912858300559)) (lf 139104664461525) (lf 7822230214356251344912))) (node (node (node (lf 1812062219) (lf 7600842270470639566876) (lf 1812062219) (lf 1812062219)) (node (lf 3825655833) (lf 10804936730) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061571222) (lf 11141300246) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2105585)) (node (node (lf 7674638256168252850316) (lf 7822338308443889827870) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 17114325175) (lf 1157559258209747018) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 1098986072358944836) (lf 8523604055) (lf 8523604055)) (lf 3391797)) (node (node (lf 4093878299) (lf 8043618185729653817398) (lf 4093878299) (lf 4093878299)) (node (lf 50033081294923) (lf 108860778364936) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930605) (lf 1099008064738984044) (lf 68727060930605) (lf 68727060930605)) (lf 3309947)) (node (node (lf 163831125229612) (lf 725157614459142152) (lf 163831125229612) (lf 163831125229612)) (node (lf 7583965201) (lf 13288701964) (lf 7583965201) (lf 7583965201)) (lf 135805995245751) (lf 6862891440528599253016)))) (node (node (node (node (lf 73733) (lf 6715425574329711493144) (lf 73733) (lf 73733)) (node (lf 96768768655502) (lf 91270270779404) (lf 96768768655502) (lf 96768768655502)) (node (lf 120410953375891) (lf 945833992576516110) (lf 120410953375891) (lf 120410953375891)) (lf 1702428837122097210)) (node (node (lf 112711552835723) (lf 8043699236229295472668) (lf 112711552835723) (lf 112711552835723)) (node (lf 4228341787) (lf 129753513468012) (lf 4228341787) (lf 4228341787)) (node (lf 14564270233) (lf 9224317875248083648534) (lf 14564270233) (lf 14564270233)) (lf 3244301)) (node (node (lf 47832447000599) (lf 9371864816135868874792) (lf 47832447000599) (lf 47832447000599)) (node (lf 1450145) (lf 5239505895649074839560) (lf 1450145) (lf 1450145)) (node (lf 729121) (lf 16778575994) (lf 729121) (lf 729121)) (lf 3293515)) (node (node (lf 855771900802154638) (lf 9298140900131284402234) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 59928551710733) (lf 111059801817096) (lf 59928551710733) (lf 59928551710733)) (node (lf 9298226494919463764140) (lf 1108019662845542482) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 1144046259834699888))) (node (node (node (lf 22541129293831) (lf 6198817663272125448220) (lf 22541129293831) (lf 22541129293831)) (node (lf 11879686289) (lf 1125988426924900364) (lf 11879686289) (lf 11879686289)) (node (lf 121510330785989) (lf 107761669537806) (lf 121510330785989) (lf 121510330785989)) (lf 114852675792889672658419804)) (node (node (lf 43433863553039) (lf 6862963501421172195358) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094074909) (lf 141304022384690) (lf 4094074909) (lf 4094074909)) (node (lf 138003407855819) (lf 129749620244506) (lf 138003407855819) (lf 138003407855819)) (lf 3293463)) (node (node (lf 118209782145171) (lf 8855392013067104190508) (lf 118209782145171) (lf 118209782145171)) (node (lf 125907840344261) (lf 7231763262812585050120) (lf 125907840344261) (lf 125907840344261)) (node (lf 1712289) (lf 1062964968028782642) (lf 1712289) (lf 1712289)) (lf 3318163)) (node (node (lf 15369347241) (lf 9298140910026889052236) (lf 15369347241) (lf 15369347241)) (node (lf 121509793800333) (lf 7453124193896525578252) (lf 121509793800333) (lf 121509793800333)) (lf 68727597867061) (lf 6346391609265000529936))) (node (node (node (lf 110512261177481) (lf 7379454319987958022172) (lf 110512261177481) (lf 110512261177481)) (node (lf 11437260579666835947542) (lf 1157559254183215118) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 119311441649815) (lf 9003074035555431710734) (lf 119311441649815) (lf 119311441649815)) (lf 140204578889951)) (node (node (lf 927837191354318991) (lf 7379535385880762466334) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4228341791) (lf 2105542) (lf 4228341791) (lf 4228341791)) (node (lf 14832853197) (lf 135255768793114) (lf 14832853197) (lf 14832853197)) (lf 3244331)) (node (node (lf 32437673631771) (lf 7896026217641687826484) (lf 32437673631771) (lf 32437673631771)) (node (lf 119310502125765) (lf 108860778168328) (lf 119310502125765) (lf 119310502125765)) (node (lf 991273) (lf 134153572876356) (lf 991273) (lf 991273)) (lf 3342709)) (node (node (lf 1384489) (lf 9298239996915272777818) (lf 1384489) (lf 1384489)) (node (lf 122609439662223) (lf 108862792368140) (lf 122609439662223) (lf 122609439662223)) (lf 9298276040563618513076) (lf 7822320286348798918672))) (node (node (node (lf 5033385995) (lf 7822230220953321111580) (lf 5033385995) (lf 5033385995)) (node (lf 3825541145) (lf 111061479538714) (lf 3825541145) (lf 3825541145)) (node (lf 5973401685) (lf 945838390623223830) (lf 5973401685) (lf 5973401685)) (lf 3227907)) (node (node (lf 14094090387) (lf 8043735266125826129950) (lf 14094090387) (lf 14094090387)) (node (lf 516153) (lf 1062964971585765458) (lf 516153) (lf 516153)) (node (lf 14967070935) (lf 115462009831506) (lf 14967070935) (lf 14967070935)) (lf 3375425)) (node (node (lf 120958896832669) (lf 9372062982216054931510) (lf 120958896832669) (lf 120958896832669)) (node (lf 1486237360290619402) (lf 9127215112) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1639378441399271468) (lf 16778838138) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3416479)) (node (node (lf 1417261) (lf 88519813251080) (lf 1417261) (lf 1417261)) (node (lf 14027448465) (lf 9002956940865608237068) (lf 14027448465) (lf 14027448465)) (lf 1117028513516011702) (lf 7822122132363240767512))))) (node (node (node (node (node (lf 90119) (lf 7379409281792660979736) (lf 90119) (lf 90119)) (node (lf 12684992653) (lf 945844441561317384) (lf 12684992653) (lf 12684992653)) (node (lf 14027399313) (lf 1126035156169080844) (lf 14027399313) (lf 14027399313)) (lf 13872528070710125068344)) (node (node (lf 111060205011083) (lf 8043600157037493141532) (lf 111060205011083) (lf 111060205011083)) (node (lf 12416639129) (lf 1318938) (lf 12416639129) (lf 12416639129)) (node (lf 8120901705) (lf 107762206408726) (lf 8120901705) (lf 8120901705)) (lf 3326211)) (node (node (lf 5704687641) (lf 9371927861033094037534) (lf 5704687641) (lf 5704687641)) (node (lf 1564857) (lf 1157562557281550418) (lf 1564857) (lf 1564857)) (node (lf 17114587351) (lf 1062960573874798666) (lf 17114587351) (lf 17114587351)) (lf 3522881)) (node (node (lf 34636696870935) (lf 8855355991966666555450) (lf 34636696870935) (lf 34636696870935)) (node (lf 129206375243915) (lf 1107993269600026632) (lf 129206375243915) (lf 129206375243915)) (node (lf 139104396091621) (lf 9002956974950468698186) (lf 139104396091621) (lf 139104396091621)) (lf 3408255))) (node (node (node (lf 9463472261) (lf 7379517368183718068248) (lf 9463472261) (lf 9463472261)) (node (lf 3288719377) (lf 909815644810723340) (lf 3288719377) (lf 3288719377)) (node (lf 8929188018558074372242) (lf 11141234702) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 139105067163867)) (node (node (lf 7526974222789667537028) (lf 8043735265026314502172) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12752224443) (lf 17248993446) (lf 12752224443) (lf 12752224443)) (node (lf 52232909905947) (lf 1108019658819010582) (lf 52232909905947) (lf 52232909905947)) (lf 3375377)) (node (node (lf 10256632915856673923078) (lf 9372026945722454507560) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1630403) (lf 891789701160206344) (lf 1630403) (lf 1630403)) (node (lf 1827025) (lf 135253084110898) (lf 1827025) (lf 1827025)) (lf 3539277)) (node (node (lf 1318945) (lf 9298276008120105762874) (lf 1318945) (lf 1318945)) (node (lf 114912724082885) (lf 9002956938666584981512) (lf 114912724082885) (lf 114912724082885)) (lf 140753663295664) (lf 7526956208386795044880))) (node (node (node (lf 40133852274697) (lf 7379409283991684235292) (lf 40133852274697) (lf 40133852274697)) (node (lf 1378133375436881971) (lf 91270270795790) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 9003002018649834406084) (lf 13288718350) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 139105067245805)) (node (node (lf 81605370723245044522893318) (lf 7379481342685233922078) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12685107381) (lf 1157554859760517188) (lf 12685107381) (lf 12685107381)) (node (lf 1126020867820241098) (lf 135253084110874) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3244315)) (node (node (lf 963870386419859607) (lf 9372026947921477763116) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8412634141899923931268) (lf 1107963582785634312) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 1099008059235991602) (lf 1990891) (lf 1990891)) (lf 3490145)) (node (node (lf 98967590600836) (lf 9372026966613175435342) (lf 98967590600836) (lf 98967590600836)) (node (lf 8707800064226900869260) (lf 675616913275142156) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 139104664576213) (lf 7822176171160722800656))) (node (node (node (lf 900812294652502148) (lf 7822194192156302082076) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 105015642742935) (lf 909815645481811990) (lf 105015642742935) (lf 105015642742935)) (node (lf 118211661586583) (lf 91269531648022) (lf 118211661586583) (lf 118211661586583)) (lf 1056895)) (node (node (lf 26939175854089) (lf 8043618172535514284062) (lf 26939175854089) (lf 26939175854089)) (node (lf 8523341855) (lf 945866983227408458) (lf 8523341855) (lf 8523341855)) (node (lf 14832803997) (lf 107763280150578) (lf 14832803997) (lf 14832803997)) (lf 3506477)) (node (node (lf 50031738740763) (lf 9371864822732938641460) (lf 50031738740763) (lf 50031738740763)) (node (lf 972891882211819716) (lf 1125974681820807176) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 8120770601) (lf 1062960576022282314) (lf 8120770601) (lf 8120770601)) (lf 3449251)) (node (node (lf 97318121824393) (lf 9372063014101892137072) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436465229) (lf 1062926485121548300) (lf 5436465229) (lf 5436465229)) (lf 140204444672243) (lf 9298140877041540218896)))) (node (node (node (node (lf 1597573) (lf 7379454317788934766616) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 1125988426656464904) (lf 1433647) (lf 1433647)) (node (lf 185823237144659) (lf 891795199121080334) (lf 185823237144659) (lf 185823237144659)) (lf 1153058410315055288)) (node (node (lf 42334217707533) (lf 8043618171436002656284) (lf 42334217707533) (lf 42334217707533)) (node (lf 16711622837) (lf 17248993306) (lf 16711622837) (lf 16711622837)) (node (lf 14564384969) (lf 13288783894) (lf 14564384969) (lf 14564384969)) (lf 3482023)) (node (node (lf 1243039680132481028) (lf 8043618178033072422952) (lf 1243039680132481028) (lf 1243039680132481028)) (node (lf 1548473) (lf 2015393) (lf 1548473) (lf 1548473)) (node (lf 17114587295) (lf 14094221394) (lf 17114587295) (lf 17114587295)) (lf 3227973)) (node (node (lf 52231030431771) (lf 8043708259921224646714) (lf 52231030431771) (lf 52231030431771)) (node (lf 8043708269824413548682) (lf 1062958372838277128) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 139104127590605) (lf 16510435402) (lf 139104127590605) (lf 139104127590605)) (lf 963877532842246168))) (node (node (node (lf 13221601413) (lf 8043618169236979400728) (lf 13221601413) (lf 13221601413)) (node (lf 7583703081) (lf 1157554856002420748) (lf 7583703081) (lf 7583703081)) (node (lf 64327135158341) (lf 909805195020877838) (lf 64327135158341) (lf 64327135158341)) (lf 9372081034555501134010)) (node (node (lf 7527046286980976582788) (lf 9298140883638609985564) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16778756283) (lf 111061479538738) (lf 16778756283) (lf 16778756283)) (node (lf 67626072694811) (lf 129753513033754) (lf 67626072694811) (lf 67626072694811)) (lf 3490065)) (node (node (lf 87421443301523) (lf 8043618180232095678508) (lf 87421443301523) (lf 87421443301523)) (node (lf 46734412161093) (lf 76974940848136) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810641) (lf 1622066) (lf 1810641) (lf 1810641)) (lf 3227987)) (node (node (lf 270353) (lf 9372026963314640552008) (lf 270353) (lf 270353)) (node (lf 112713566560397) (lf 134149546344456) (lf 112713566560397) (lf 112713566560397)) (lf 16443662547) (lf 6641530507245635469328))) (node (node (node (lf 79791760533807327459983364) (lf 7895918118056491204636) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1482805) (lf 1157532865903755278) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364932) (lf 111060204470286) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9445872513899808129212)) (node (node (lf 96217938911371) (lf 6862999530218191224862) (lf 96217938911371) (lf 96217938911371)) (node (lf 12685058221) (lf 1157559257807093828) (lf 12685058221) (lf 12685058221)) (node (lf 8389369947) (lf 137452242026522) (lf 8389369947) (lf 8389369947)) (lf 3391773)) (node (node (lf 84628054252200188107210760) (lf 9371783754641110941742) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 963883583378350274) (lf 675614714251886600) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1941733) (lf 13289160772) (lf 1941733) (lf 1941733)) (lf 3285391)) (node (node (lf 125356406571140) (lf 9372026969911710318676) (lf 125356406571140) (lf 125356406571140)) (node (lf 1695823) (lf 76969169600524) (lf 1695823) (lf 1695823)) (lf 139104933028021) (lf 9371720687753653223440))) (node (node (node (lf 1812045835) (lf 6862972507520915324956) (lf 1812045835) (lf 1812045835)) (node (lf 1107989974287311014) (lf 1125988427595989014) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804116066455) (lf 10066542614) (lf 135804116066455) (lf 135804116066455)) (lf 2105599)) (node (node (lf 82209907429036952849055752) (lf 9371783745845017919518) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 17114325179) (lf 13557309514) (lf 17114325179) (lf 17114325179)) (node (lf 6376087631) (lf 16510140466) (lf 6376087631) (lf 6376087631)) (lf 3277107)) (node (node (lf 10404369013426501148682) (lf 9371927873127721943092) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 972891882211819656) (lf 1062940780652232712) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 137454793089226) (lf 14094483538) (lf 137454793089226) (lf 137454793089226)) (lf 3219847)) (node (node (lf 828759099802173576) (lf 137449759055994) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 7583965261) (lf 7453367388276404027404) (lf 7583965261) (lf 7583965261)) (lf 140204444672183) (lf 9372080975723843518480)))) (node (node (node (node (lf 106662426919044) (lf 7527046284777389129752) (lf 106662426919044) (lf 106662426919044)) (node (lf 105015105872015) (lf 1157507577001721868) (lf 105015105872015) (lf 105015105872015)) (node (lf 118211795902611) (lf 91268994777102) (lf 118211795902611) (lf 118211795902611)) (lf 69827377979451)) (node (node (lf 81000834017453136196747268) (lf 9371783744745506291740) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1531963) (lf 111061815795786) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 8707809041183276679190) (lf 16711885013) (lf 16711885013)) (lf 3178761)) (node (node (lf 30238650343447) (lf 9371783751342576058408) (lf 30238650343447) (lf 30238650343447)) (node (lf 1515697) (lf 141303754948724) (lf 1515697) (lf 1515697)) (node (lf 761945) (lf 135255769268332) (lf 761945) (lf 761945)) (lf 3162443)) (node (node (lf 105014031999119) (lf 9371909862027747311674) (lf 105014031999119) (lf 105014031999119)) (node (lf 1679437) (lf 1126008767621578760) (lf 1679437) (lf 1679437)) (node (lf 9298240007368016167084) (lf 1108015264798965842) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 981891931620196380))) (node (node (node (lf 1543626759) (lf 9371864807339775852568) (lf 1543626759) (lf 1543626759)) (node (lf 11879702673) (lf 1157559254048997388) (lf 11879702673) (lf 11879702673)) (node (lf 7852433477) (lf 1098956382189010958) (lf 7852433477) (lf 7852433477)) (lf 9372076526007534436538)) (node (node (lf 25839664226311) (lf 9372080982320913285148) (lf 25839664226311) (lf 25839664226311)) (node (lf 4094124061) (lf 2105394) (lf 4094124061) (lf 4094124061)) (node (lf 138003542139091) (lf 107756703334426) (lf 138003542139091) (lf 138003542139091)) (lf 3326229)) (node (node (lf 118209782161559) (lf 8043699245025388494892) (lf 118209782161559) (lf 118209782161559)) (node (lf 1459212463588810756) (lf 639585915622244360) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 2105561) (lf 1062960569982206002) (lf 2105561) (lf 2105561)) (lf 3359063)) (node (node (lf 1319057) (lf 8855392030659290234956) (lf 1319057) (lf 1319057)) (node (lf 114912724033677) (lf 639588114645499916) (lf 114912724033677) (lf 114912724033677)) (lf 1126035163149394130) (lf 7822122127965194256400))) (node (node (node (lf 92919001325701) (lf 9297870667660967264284) (lf 92919001325701) (lf 92919001325701)) (node (lf 16443220149) (lf 1062938032275816462) (lf 16443220149) (lf 16443220149)) (node (lf 119311441748167) (lf 1108000966584188942) (lf 119311441748167) (lf 119311441748167)) (lf 14093889002893577273406)) (node (node (lf 783713206245908618) (lf 8043591150937750011934) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16980091053) (lf 115462009790546) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 14093533210) (lf 8389369933) (lf 8389369933)) (lf 3490079)) (node (node (lf 972878685320454294) (lf 9371927869829187059758) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1646665) (lf 1107967980832210952) (lf 1646665) (lf 1646665)) (node (lf 991345) (lf 115461874925636) (lf 991345) (lf 991345)) (lf 3178869)) (node (node (lf 11678318759) (lf 9372026971011221946454) (lf 11678318759) (lf 11678318759)) (node (lf 114912858267791) (lf 9395453964) (lf 114912858267791) (lf 114912858267791)) (lf 139104664461493) (lf 8043618164838932889616))) (node (node (node (lf 122891) (lf 8043564128240474112028) (lf 122891) (lf 122891)) (node (lf 8120639543) (lf 17247387674) (lf 8120639543) (lf 8120639543)) (node (lf 9076770979996205891734) (lf 882787994900512790) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162371)) (node (node (lf 7674638256168252850312) (lf 8043699237328807100446) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12819226783) (lf 141303754604618) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 135253084913732) (lf 6376054815) (lf 6376054815)) (lf 3359031)) (node (node (lf 6241361947) (lf 7822338321638029361206) (lf 6241361947) (lf 6241361947)) (node (lf 1486237360290627659) (lf 909801896485994504) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 62129722466349) (lf 1126029662503256172) (lf 62129722466349) (lf 62129722466349)) (lf 3342715)) (node (node (lf 163830319906826) (lf 725162012505718792) (lf 163830319906826) (lf 163830319906826)) (node (lf 14027448525) (lf 1126008767890014220) (lf 14027448525) (lf 14027448525)) (lf 140204310192311) (lf 7379400274593406222360)))) (node (node (node (node (lf 4630585349) (lf 7379508360984463310872) (lf 4630585349) (lf 4630585349)) (node (lf 104465417232526) (lf 141298385387532) (lf 104465417232526) (lf 104465417232526)) (node (lf 133605092909203) (lf 9529671694) (lf 133605092909203) (lf 133605092909203)) (lf 1702429936633724986)) (node (node (lf 112711552868493) (lf 8855355975473992138780) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959840795) (lf 141303083221100) (lf 3959840795) (lf 3959840795)) (node (lf 16711884953) (lf 129752439291926) (lf 16711884953) (lf 16711884953)) (lf 3293453)) (node (node (lf 30238650327047) (lf 9298113868637915480104) (lf 30238650327047) (lf 30238650327047)) (node (lf 2105521) (lf 5534653800828964536328) (lf 2105521) (lf 2105521)) (node (lf 1056849) (lf 135256306139252) (lf 1056849) (lf 1056849)) (lf 3342667)) (node (node (lf 999887088878010510) (lf 9371927876426256826426) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 59928551661581) (lf 1107996568134959112) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007367613317292) (lf 134156257230956) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 1144052856904466556))) (node (node (node (lf 40133315338247) (lf 6346391615862070296604) (lf 40133315338247) (lf 40133315338247)) (node (lf 16174686381) (lf 1157562552583929868) (lf 16174686381) (lf 16174686381)) (node (lf 134705007206611) (lf 9224254820455253835790) (lf 134705007206611) (lf 134705007206611)) (lf 114852675792889672658419772)) (node (node (lf 43433863667727) (lf 7527046288075924013086) (lf 43433863667727) (lf 43433863667727)) (node (lf 8389107765) (lf 108864805806148) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956933029675210) (lf 409626) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3375385)) (node (node (lf 118209782210711) (lf 8855419034664868462636) (lf 118209782210711) (lf 118209782210711)) (node (lf 117111478853765) (lf 891790800671850504) (lf 117111478853765) (lf 117111478853765)) (node (lf 9445732885817342951584) (lf 14093533234) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3375457)) (node (node (lf 12148088965) (lf 9371927886321861476428) (lf 12148088965) (lf 12148088965)) (node (lf 130305886822541) (lf 7748272099076415275020) (lf 130305886822541) (lf 130305886822541)) (lf 66528305913909) (lf 6862900443329807499280))) (node (node (node (lf 110512261243017) (lf 8043537106642709839900) (lf 110512261243017) (lf 110512261243017)) (node (lf 11437260579666835947542) (lf 1125988427059118094) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 135804250415255) (lf 134149948997646) (lf 135804250415255) (lf 135804250415255)) (lf 140204578889919)) (node (node (lf 927837191354310794) (lf 7527109338470707314718) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8523341883) (lf 134153707462772) (lf 8523341883) (lf 8523341883)) (node (lf 16980353243) (lf 1126029657402867738) (lf 16980353243) (lf 16980353243)) (lf 3260715)) (node (node (lf 50029859676187) (lf 7822257255745224917044) (lf 50029859676187) (lf 50029859676187)) (node (lf 110514274869385) (lf 945830694041632776) (lf 110514274869385) (lf 110514274869385)) (node (lf 598057) (lf 16510386244) (lf 598057) (lf 598057)) (lf 3252619)) (node (node (lf 1333096279248805896) (lf 9372026973210245202010) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 999913480378728646) (lf 1062940780920668172) (lf 999913480378728646) (lf 999913480378728646)) (lf 9298276040563618382004) (lf 9371846788543219826704))) (node (node (node (lf 614411) (lf 8043591149838238384156) (lf 614411) (lf 614411)) (node (lf 8120639529) (lf 141300800765978) (lf 8120639529) (lf 8120639529)) (node (lf 8120901719) (lf 1062931982679687190) (lf 8120901719) (lf 8120901719)) (lf 3260675)) (node (node (lf 1946361861) (lf 8043744273325080887326) (lf 1946361861) (lf 1946361861)) (node (lf 516145) (lf 17248698450) (lf 516145) (lf 516145)) (node (lf 14967070927) (lf 129755660992620) (lf 14967070927) (lf 14967070927)) (lf 3408193)) (node (node (lf 990895282853224588) (lf 8855337977568157040698) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 120410416455883) (lf 135249057431560) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507057873101) (lf 1126034060549767284) (lf 132507057873101) (lf 132507057873101)) (lf 3506557)) (node (node (lf 7315234829) (lf 882794046778015752) (lf 7315234829) (lf 7315234829)) (node (lf 14027432137) (lf 1108000966449971212) (lf 14027432137) (lf 14027432137)) (lf 1144050661371592886) (lf 8043483061248158040088))))) (node (node (node (node (node (lf 141837671120900) (lf 7600770210677578252312) (lf 141837671120900) (lf 141837671120900)) (node (lf 15906349229) (lf 1062938031873163272) (lf 15906349229) (lf 15906349229)) (node (lf 16174948497) (lf 747680011045224462) (lf 16174948497) (lf 16174948497)) (lf 136905775554777)) (node (node (lf 1155085) (lf 7379535384781250838556) (lf 1155085) (lf 1155085)) (node (lf 16711622839) (lf 2105370) (lf 16711622839) (lf 16711622839)) (node (lf 5973286937) (lf 9002893895968383074326) (lf 5973286937) (lf 5973286937)) (lf 3350935)) (node (node (lf 3557007365) (lf 9372026940224896368670) (lf 3557007365) (lf 3557007365)) (node (lf 1564849) (lf 17248911468) (lf 1564849) (lf 1564849)) (node (lf 14967038111) (lf 13557350474) (lf 14967038111) (lf 14967038111)) (lf 3547567)) (node (node (lf 52228882915351) (lf 9150503897146556252218) (lf 52228882915351) (lf 52228882915351)) (node (lf 129207314800843) (lf 9224254817156718952456) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104396091597) (lf 129755928952906) (lf 139104396091597) (lf 139104396091597)) (lf 3473791))) (node (node (node (lf 1122437) (lf 7527109335172172431384) (lf 1122437) (lf 1122437)) (node (lf 7583703087) (lf 1157536164304470028) (lf 7583703087) (lf 7583703087)) (node (lf 8929206032956583854226) (lf 135251071451150) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 140204578791643)) (node (node (lf 7527046280383705464964) (lf 8043744272225569259548) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 137451705696443) (lf 137450094862458) (lf 137451705696443) (lf 137451705696443)) (node (lf 52232909840411) (lf 11140481050) (lf 52232909840411) (lf 52232909840411)) (lf 3408145)) (node (node (lf 10256777031044749778950) (lf 9372080988917983051816) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1663171) (lf 7453115184498247565320) (lf 1663171) (lf 1663171)) (node (lf 2105567) (lf 111063962566706) (lf 2105567) (lf 2105567)) (lf 3359055)) (node (node (lf 270367) (lf 9372062984415078187066) (lf 270367) (lf 270367)) (node (lf 130306155323595) (lf 1108000966181535752) (lf 130306155323595) (lf 130306155323595)) (lf 1153054011597390000) (lf 7822104113566684741648))) (node (node (node (lf 40134926016521) (lf 7526983236581629083676) (lf 40134926016521) (lf 40134926016521)) (node (lf 168228903354419) (lf 141298385403918) (lf 168228903354419) (lf 168228903354419)) (node (lf 990910679573217476) (lf 1098987170259959822) (lf 990910679573217476) (lf 990910679573217476)) (lf 139105067245789)) (node (node (lf 96216999387275) (lf 7822203200455068467230) (lf 96216999387275) (lf 96216999387275)) (node (lf 12685107373) (lf 13154656324) (lf 12685107373) (lf 12685107373)) (node (lf 1126021967331868874) (lf 129755660517402) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3277083)) (node (node (lf 963870386419851410) (lf 9298276000423524368428) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8412670170696942895236) (lf 9224011622776840503304) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 133056612303042) (lf 1126029657402867762) (lf 133056612303042) (lf 133056612303042)) (lf 3514795)) (node (node (lf 125356406571176) (lf 9372081009808703979598) (lf 125356406571176) (lf 125356406571176)) (node (lf 8707854109071898132620) (lf 7748308127873434304524) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104664576181) (lf 6420241635954756255760))) (node (node (node (lf 900812294652559497) (lf 8043555121041219354652) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 135802505322663) (lf 10805755926) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116164759) (lf 82466727739414) (lf 135804116164759) (lf 135804116164759)) (lf 1056893)) (node (node (lf 44533509398537) (lf 8855274911780210950174) (lf 44533509398537) (lf 44533509398537)) (node (lf 12819325111) (lf 1157540566511796298) (lf 12819325111) (lf 12819325111)) (node (lf 16980353229) (lf 13288914994) (lf 16980353229) (lf 16980353229)) (lf 3162419)) (node (node (lf 10404224882845128286218) (lf 8855392017465150701620) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 7969930299079227113608) (lf 91268592320520) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846266603) (lf 13557612618) (lf 16846266603) (lf 16846266603)) (lf 3506553)) (node (node (lf 101716168335497) (lf 9372081028500401651824) (lf 101716168335497) (lf 101716168335497)) (node (lf 7583965263) (lf 9395650572) (lf 7583965263) (lf 7583965263)) (lf 136905775538391) (lf 9371927853336512643088)))) (node (node (node (node (lf 1204363) (lf 7822176175558769311768) (lf 1204363) (lf 1204363)) (node (lf 3288719375) (lf 725157614727577612) (lf 3288719375) (lf 3288719375)) (node (lf 185823505580115) (lf 7453160223793056235534) (lf 185823505580115) (lf 185823505580115)) (lf 1153058410180837560)) (node (node (lf 24740957888517) (lf 8855274910680699322396) (lf 24740957888517) (lf 24740957888517)) (node (lf 12416524441) (lf 137449758998554) (lf 12416524441) (lf 12416524441)) (node (lf 16711885015) (lf 8707773012386257649686) (lf 16711885015) (lf 16711885015)) (lf 3514795)) (node (node (lf 1243039680132513796) (lf 8855274917277769089064) (lf 1243039680132513796) (lf 1243039680132513796)) (node (lf 1548465) (lf 2105590) (lf 1548465) (lf 1548465)) (node (lf 778333) (lf 1098993768940339282) (lf 778333) (lf 778333)) (lf 3260741)) (node (node (lf 52228882882575) (lf 9371873833230728282170) (lf 52228882882575) (lf 52228882882575)) (node (lf 8634004080183119200394) (lf 13288669192) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104127590573) (lf 137452510462026) (lf 139104127590573) (lf 139104127590573)) (lf 878288799225069596))) (node (node (node (lf 1613957) (lf 9371783742546483036184) (lf 1613957) (lf 1613957)) (node (lf 7583703057) (lf 10805673996) (lf 7583703057) (lf 7583703057)) (node (lf 5704933445) (lf 945833992576712718) (lf 5704933445) (lf 5704933445)) (lf 9372081034555501002938)) (node (node (lf 1171471) (lf 9371927859933582409756) (lf 1171471) (lf 1171471)) (node (lf 16778772667) (lf 141300800766002) (lf 16778772667) (lf 16778772667)) (node (lf 67626072629275) (lf 1359898) (lf 67626072629275) (lf 67626072629275)) (lf 3522833)) (node (node (lf 100615582834835) (lf 8855274919476792344620) (lf 100615582834835) (lf 100615582834835)) (node (lf 46734412128261) (lf 9002641686692668473352) (lf 46734412128261) (lf 46734412128261)) (node (lf 2105565) (lf 134153707094066) (lf 2105565) (lf 2105565)) (lf 3277139)) (node (node (lf 1319071) (lf 9372081006510169096264) (lf 1319071) (lf 1319071)) (node (lf 130306960629963) (lf 16509894664) (lf 130306960629963) (lf 130306960629963)) (lf 16846348531) (lf 6862891436130552741904))) (node (node (node (lf 79791760605864921497911300) (lf 8043492070646436053020) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7852171315) (lf 108862456840206) (lf 7852171315) (lf 7852171315)) (node (lf 1098999269854716100) (lf 8707809036785230168078) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 9445872510601273245884)) (node (node (lf 113810124955787) (lf 7379508364282998194206) (lf 113810124955787) (lf 113810124955787)) (node (lf 12685058205) (lf 141303754555460) (lf 12685058205) (lf 12685058205)) (node (lf 6241869853) (lf 1062960569982205978) (lf 6241869853) (lf 6241869853)) (lf 3490077)) (node (node (lf 119307280507017) (lf 7600959373956556062766) (lf 119307280507017) (lf 119307280507017)) (node (lf 113263121064130) (lf 891795198718427144) (lf 113263121064130) (lf 113263121064130)) (node (lf 16443547845) (lf 1126008771648110660) (lf 16443547845) (lf 16443547845)) (lf 3375473)) (node (node (lf 100617059377319) (lf 9298276022413756923988) (lf 100617059377319) (lf 100617059377319)) (node (lf 12322848423588720623630) (lf 882782497342177292) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 136905641205973) (lf 7379481334988652527632))) (node (node (node (lf 106507) (lf 7379481341585722294300) (lf 106507) (lf 106507)) (node (lf 1107989974287310998) (lf 11141390362) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 9076798002144061571270) (lf 882796796496609302) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2105597)) (node (node (lf 79724190736521) (lf 7600959365160463040542) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819292335) (lf 17248632906) (lf 12819292335) (lf 12819292335)) (node (lf 8523604059) (lf 909834888009039940) (lf 8523604059) (lf 8523604059)) (lf 3309875)) (node (node (lf 1286173) (lf 9372026952319524274228) (lf 1286173) (lf 1286173)) (node (lf 972891882211803272) (lf 11141185544) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1941613) (lf 1098993771087822930) (lf 1941613) (lf 1941613)) (lf 3244411)) (node (node (lf 3959808045) (lf 725156514947497992) (lf 3959808045) (lf 3959808045)) (node (lf 5436448785) (lf 107761535320076) (lf 5436448785) (lf 5436448785)) (lf 136905775308983) (lf 5829873772398985314328)))) (node (node (node (node (lf 1089541) (lf 7379481339386699038744) (lf 1089541) (lf 1089541)) (node (lf 855780697969049742) (lf 88520081489932) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 120410819158163) (lf 78068681228302) (lf 120410819158163) (lf 120410819158163)) (lf 68727731871803)) (node (node (lf 95117487743115) (lf 8043681221830785957916) (lf 95117487743115) (lf 95117487743115)) (node (lf 4094124059) (lf 141300801519690) (lf 4094124059) (lf 4094124059)) (node (lf 14564368537) (lf 115458787917846) (lf 14564368537) (lf 14564368537)) (lf 3211529)) (node (node (lf 47830836387863) (lf 7822320299542938452008) (lf 47830836387863) (lf 47830836387863)) (node (lf 1515681) (lf 1157562559563251828) (lf 1515681) (lf 1515681)) (node (lf 761937) (lf 16375922804) (lf 761937) (lf 761937)) (lf 3244363)) (node (node (lf 122606218043535) (lf 8855419042361449857082) (lf 122606218043535) (lf 122606218043535)) (node (lf 59928551710789) (lf 7748542312855034740744) (lf 59928551710789) (lf 59928551710789)) (node (lf 8855504637150434525356) (lf 134154512400466) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 878304192522305566))) (node (node (node (lf 1122313) (lf 9372026936926361485336) (lf 1122313) (lf 1122313)) (node (lf 16174686383) (lf 135250735890444) (lf 16174686383) (lf 16174686383)) (node (lf 119311307530437) (lf 7453367389375915655182) (lf 119311307530437) (lf 119311307530437)) (lf 2072701)) (node (node (lf 25840603766799) (lf 7379454321087469649950) (lf 25840603766799) (lf 25840603766799)) (node (lf 8389107771) (lf 17248993330) (lf 8389107771) (lf 8389107771)) (node (lf 122610245066955) (lf 13287964698) (lf 122610245066955) (lf 122610245066955)) (lf 3211543)) (node (node (lf 100615985488019) (lf 9150503889449974857772) (lf 100615985488019) (lf 100615985488019)) (node (lf 1459212463857246212) (lf 747675612595994632) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1777825) (lf 13556596786) (lf 1777825) (lf 1777825)) (lf 3359067)) (node (node (lf 12148121769) (lf 9150539935839179931724) (lf 12148121769) (lf 12148121769)) (node (lf 130306155323533) (lf 7231763265011608305676) (lf 130306155323533) (lf 130306155323533)) (lf 2007157) (lf 8043483056850111528976))) (node (node (node (lf 92919001391241) (lf 9371657643955939688476) (lf 92919001391241) (lf 92919001391241)) (node (lf 134153036562613) (lf 17248141326) (lf 134153036562613) (lf 134153036562613)) (node (lf 135804250415315) (lf 9224317870850037137422) (lf 135804250415315) (lf 135804250415315)) (lf 14093889002893577273406)) (node (node (lf 927828394321764490) (lf 6863008537417445982238) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4228341815) (lf 129755660951660) (lf 4228341815) (lf 4228341815)) (node (lf 8389369885) (lf 15838576666) (lf 8389369885) (lf 8389369885)) (lf 3457321)) (node (node (lf 7969822190145161576584) (lf 9372026949020989390894) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4899512329) (lf 9224047651573859532808) (lf 4899512329) (lf 4899512329)) (node (lf 925769) (lf 129755526299716) (lf 925769) (lf 925769)) (lf 3277173)) (node (node (lf 12215189671) (lf 9372081014206750490710) (lf 12215189671) (lf 12215189671)) (node (lf 122609439695047) (lf 1125976880844062732) (lf 122609439695047) (lf 122609439695047)) (lf 139104664330421) (lf 9371783738148436525072))) (node (node (node (lf 5033287691) (lf 9371729701549977747484) (lf 5033287691) (lf 5033287691)) (node (lf 3825639449) (lf 107762944606234) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061472918) (lf 108861717889046) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3187075)) (node (node (lf 7674638256168252833928) (lf 8855355976573503766558) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 17114325167) (lf 1126010968322555978) (lf 17114325167) (lf 17114325167)) (node (lf 6375989279) (lf 1126007670123216964) (lf 6375989279) (lf 6375989279)) (lf 3522871)) (node (node (lf 85837127663781805736280076) (lf 9298140897932261146678) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1486230763086635018) (lf 945830694041829384) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 68726792233005) (lf 16376184948) (lf 68726792233005) (lf 68726792233005)) (lf 3375485)) (node (node (lf 163831125213194) (lf 88519813054472) (lf 163831125213194) (lf 163831125213194)) (node (lf 14027448521) (lf 111060070252556) (lf 14027448521) (lf 14027448521)) (lf 1144050661371822294) (lf 7526974227183351070744)))) (node (node (node (node (lf 106501) (lf 7822230218754297856024) (lf 106501) (lf 106501)) (node (lf 855780697969049742) (lf 88520081686540) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 133605361344659) (lf 91268994973710) (lf 133605361344659) (lf 133605361344659)) (lf 140204713140467)) (node (node (lf 112711552835717) (lf 9298077833243826683932) (lf 112711552835717) (lf 112711552835717)) (node (lf 8254873651) (lf 1360033) (lf 8254873651) (lf 8254873651)) (node (lf 1794139) (lf 9003074039953478221846) (lf 1794139) (lf 1794139)) (lf 3326221)) (node (node (lf 47830836371463) (lf 9298140890235679752232) (lf 47830836371463) (lf 47830836371463)) (node (lf 2105505) (lf 630578716367486984) (lf 2105505) (lf 2105505)) (node (lf 106390194915959185433296928) (lf 108864805044274) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3391821)) (node (node (lf 999903581619609750) (lf 9150666026733141884986) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 100344827939109294114947140) (lf 9224281838754483224584) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13577380161132188794928) (lf 16510713964) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 5756068777307456864272))) (node (node (node (lf 40133852209159) (lf 6641539521041959993372) (lf 40133852209159) (lf 40133852209159)) (node (lf 11879653521) (lf 725162012908371982) (lf 11879653521) (lf 11879653521)) (node (lf 134704470319301) (lf 909835985910054926) (lf 134704470319301) (lf 134704470319301)) (lf 114852675792889672658288700)) (node (node (lf 81604190059559036492267526) (lf 8043555122140730982430) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 4094009373) (lf 141300533329988) (lf 4094009373) (lf 4094009373)) (node (lf 999920078253867210) (lf 16509190170) (lf 999920078253867210) (lf 999920078253867210)) (lf 3408153)) (node (node (lf 819742003801809042) (lf 9298140892434703007788) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 125907840311429) (lf 7748272096877392019464) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925349) (lf 1098993765584617522) (lf 1925349) (lf 1925349)) (lf 3408225)) (node (node (lf 15369412777) (lf 9372026965513663807564) (lf 15369412777) (lf 15369412777)) (node (lf 130306960629901) (lf 78074720927756) (lf 130306960629901) (lf 130306960629901)) (lf 68727329169461) (lf 7379409277394614468624))) (node (node (node (lf 756688309946753156) (lf 9371702679952213475356) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1396149973103861782) (lf 1157562552718147598) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 122609976631495) (lf 16509943822) (lf 122609976631495) (lf 122609976631495)) (lf 1153061709118423230)) (node (node (lf 1187857) (lf 7600896314765679738910) (lf 1187857) (lf 1187857)) (node (lf 4228309023) (lf 16510402721) (lf 4228309023) (lf 4228309023)) (node (lf 14832853149) (lf 16375513114) (lf 14832853149) (lf 14832853149)) (lf 3309867)) (node (node (lf 50031738724379) (lf 8043618184630142189620) (lf 50031738724379) (lf 50031738724379)) (node (lf 119310502125705) (lf 1062924286098096136) (lf 119310502125705) (lf 119310502125705)) (node (lf 8121098313) (lf 137452107808836) (lf 8121098313) (lf 8121098313)) (lf 3375481)) (node (node (lf 11879653543) (lf 9298276025712291807322) (lf 11879653543) (lf 11879653543)) (node (lf 8191291231262545068174) (lf 11141218316) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 9150688575524852891828) (lf 7600977371862391160848))) (node (node (node (lf 9597722763) (lf 9371756723147742019612) (lf 9597722763) (lf 9597722763)) (node (lf 8120639513) (lf 115459526115354) (lf 8120639513) (lf 8120639513)) (node (lf 5973401625) (lf 10066739222) (lf 5973401625) (lf 5973401625)) (lf 3285391)) (node (node (lf 3557007385) (lf 8855419026968287068190) (lf 3557007385) (lf 3557007385)) (node (lf 499761) (lf 1157559258746617938) (lf 499761) (lf 499761)) (node (lf 17114587355) (lf 1622182) (lf 17114587355) (lf 17114587355)) (lf 3440961)) (node (node (lf 990895282853224588) (lf 9150485882748046737466) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 113813212455051) (lf 7453367386077380771848) (lf 113813212455051) (lf 113813212455051)) (node (lf 132507057873069) (lf 137455463874682) (lf 132507057873069) (lf 132507057873069)) (lf 3539325)) (node (node (lf 11068532865974057410572) (lf 108862456791048) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 16174948557) (lf 9224317869750525509644) (lf 16174948557) (lf 16174948557)) (lf 1144050111280234678) (lf 6420178589958019465240))))))
set_option maxRecDepth 524288 in
private def p25520 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4b47298131025e03e448388b113aa25e42fe847d04ea0b7c5468b03156e05740ad8dd70c0a1da412f86910ded064672d8e590222021c339866d0f360c7c189830b002a01fc0408e531c5222c44838e5d1cca25e409a89d509ea398c337866d0ce6279c16184d70352198c189830b02ee1b2c36786930d1e1b443be81910c7e0b6c735c6111cd30aac4d14e658cde19b433989e70586135c0d486630a5e149c16f8e6502ee1b2c36786930d1e1b443be81910c7e13c43088e6789862772732c66d0ce60c4c1858e6382b6398615289a29cbf1e0c37a4e5d8cda19cc33789e70ce2279418c83130b6e16ec12b896e9cb714d418f8319004a056272cc31f063214d40aa4e438106005255fc6730cda0fb41f289c4923716ec721491992362afa2b2c6730cda24642af8564923319cc33689191359395e28f86c10eca1d02346c68d0d5539560f189bc9b9719c4337866d0b5217dc2fc85db08a20964126840d1b96091a4e0c6710cda2702567c5510bb52806338866d06320c2c135826d0b52270623685f692370d5c50048358ce619bc33688351236279a4dfc5450bb115962b28924937b15440e549ab959e0e5c57a49198ac224624b2c36f1273157c4d7491b8aea252241ac6730cda20d2450c6730ce219b44f289250aca26b241ac5710aee25123f0c6910d5d07fe3368671138219cc4df81ff13791b8e18c831304ad07fe3368671138219cc4df81ff0abe26aa2cec6710cde14d429785db0bba16b422341ff8b3a021c336866f138619cc4df88a1006e016c3f081ad045e0fcc07686a70d121b8c41a8965036e24e42b981fe906b19b4450805d123620d24c5c539063e0c7405680ab00fe03d2450c59d005619b429c8535063e0c7418c898b0fc203d403f8e53114202ac0db8e5712c9394e18f852f062605ea4c5c59d005614bc18f831301be262c0db817b0159262e3368535063e0c644b28e53123719b4297831f062603fc4c5459d8ce219b44e08673137e14d4297831f06320c4c2af85611356246c2ce81b712ca05fc72a4e5782b203fc41a459d8cda19c44e08673137e157c4d585611236395c3f0859d0cde270c297831f062624e42b98a2d011205fc4504e578a720c7c18e805b01ed395645080ff106a01740ac4e5382b220d22cec59d0cde19cc2cc866d0ce227044df81b7137b158448d459d8cde19cc33686711382270c4b289bd0b7615342c985670ad2167458b49bd8ce619c433785490bb615142c9498b82f622823a8c68d0ea11676308866d0cde270c297852706260c2c15584c31316185c4de45998b3a14fc2cc45e38ce219b42fc45dd8bc615042ee4e5184121652726c1111c9921fe082810110fd393e01280149c9b149c18f830b033d392e013801483ff0b040ff4e49803a0cca723c339089d391604080149c870af43214e418ec21dee3bd87789c7f14e418f831d013a03da388c73b0e2125ee2d6854692f319b4338897b0ce615544bc4e3d82be38ee30b8a909c731044397c0070e5e1d3433e4e37829638d600380510cea1a563b586949c6711941a94e318952103a717c29f049138b633685090a7921a671682b7056621a2716c8610582224a715c66908fa13ac28f4e298616149c0d04e2789be0b3c712c1b102f538861fb8e208fff02ec05c87fe9c4708c41054e2186960db270fc49308910f7e19183f709fa20641ef853d06fa124c1a44e018ce6380270ec5af04dd386e19c84e10785169e33985a69033136426d8348900f201c05b88189c331bf418043df87ee0f7c29e494f88461094477c5b30985231647780bb01722312477c8ef016e253a70bc323068d383670683009c2b16a42fc419d835e06721efc35b07bd384e2d785f69c230a7c1254e0f8d221d223a2c68b0ec51c8e34787450a3d1b9626a857703fe0e8c37287470e45383637d87818f061e0235bc76d0d6d382e24c860c9c13103c703c16d1c0b1cb4362c75d0d89380e20480fa9c03100c2d34dff8ace166a6fec5670b2d37ee2d7854682a306cc0a8419b835e066a6fcc5670a8d37de28084be9beb0b9c1524df3864a00526f8c74d0db936de6db81f69bdf152c2a341578366055a6f6c017002937ae1bc8de98e2e1cb26f3c75d0d450d36192834c8cb3199432c4de58ef61b3233fc00302da1b1c33f871906f51dbe3ae876e8e9715442a347358f061cd21a9c32506a519de36c876b0e9515ee36c86770e9615ea35cc74d0d71244629c831f063a0274079490b8ce619c4488890b0abe243a6e3c5b11b8d36fe6df837a8cf719ec0034de39b6e07e26e4cdbd0d891b8603f8dc88d0f1a1c37046838dbe1a0600386830d0137861bd8db71b551a863b686a09bbf11940a347178eba1c5a384c7090ed61b9a6e7c6730cde373a6eec327005a0eb41a44ddb9b661caa6ecc06d02e205aa6ebc5bb0b7237561248dd39b96103a398c73b0e6137463a6872e9b9f0eac2c94dcd8822092c6e5c7310e761bba58acb15085a2b3a6e4c02d0029371e338866d06320c2c2fb85f908ce09aa6e2c171003e043a6e1c74d0dd937061bc8dbf800e1c5c6dec75d0cf536ee03e83789b7336d41994db78dbe1c6e39d871a9b6b1c546d9c76b0e1136c6338866d08c617da6d7c07f01de03626d6c07f002936ae03c81f88db71d7436d4da988ca10a26d3c5750aee276a6d2c34b06c9) (q (ReplayFast.packedGroup 6 0x4dc5164157813219cc336831d062602441058944826f082c41a40e581c6009c02b86890ef219bc336867313ce0b0c26b80990f3619c44f286630a7214bc4d680e5139a16e4321856f02660f2c0ff832d106a2b342ee81b7114104ce2a9834681cb015c34487790de619bc336867313ce0b0c26b867113ca198c45080e512de16ec13c863f04a21844336867306260c2c154829f1345039602b86890ef219bc336867313ce0b0c26b80990cc614e429781b70dc616dc31f86430ade20d40ff83cb087e1844337866d0ce6279c297852706260c2c15389a30c2e1a42071c0570d1219bc336867313ce19c44f281370b6e16ec4b786730cda038c4e68539063a0c7c04c80f70fd21c7c33789e709ae14d4297831901ca0564227883706560ce40ff808b07de04cc1d141378ce619b402b868901c6273429c831d063e026407b87e90ef219bc4f382c309ae198c29a83190c86056441b80ff12de03941b7833903fe022c099c83513e206dc021892481cb19b4339831f063214d40ac883701fe25bc29c831d013203dc3f489ad114203940db80891289038e339866d0a6a0c7c18c810101c5039633686730a720c7418f809901ee1fa429a831913e20114071c159106d015e337866d0ce6279c16181a9013219c44f285390a6a0c7c18e86bf01c625bc02b8837091209fc0a68037020203dc4e687e90086011449289ad036e2514044836f04520cac19c81ff07de1b9202bc535063e0c640aa80990cda19c433989e50a720c7c18e80e50fd2015c07b40e58cda19c433989e502662754071896f01ca055c13e81371249055e336867301c625bc09989d50ec20c6433686710ce6279423e86630626095c2db8604826f0c7c18c853502b200dc33686710ce6279423e873f0d4e19bc4f384d70352198c02e89ad07e2147c07584f5015e38a448341338cda19cc37e866f13ce0b0c0d4867113ca198c0998135120e25e413a82df060219b433980e312de19c44f28535063e0c640ac80e500ae1fa2072c6730cda08ac1148925036e2512071c6fd0da619bc336867313ce0b0c0d480990ce227943318539063e0c7413c80ff106e04dc288847d090a27544d68e59026604d4483897905be0c040c980af01e61fa407286730cda14d418c82fd0456038c492819300ba241c099815681cb19b4339867113ca04dc24289ad08fa275428880ff106e09e437e86d30cde279c16181a90132198c50a8133026a241c4bc82df0602064c11580e5124a01744f841378cda19cc33889e504f219bc4f385bb0ec204b6331860480af015c02c8564813319cc336812d106e0264138413182ba38ea04cc3190626095c04c86730cda088c29c88a10a6a1bfc1b681d503ae1bdc4928131120e19c44f2812d106e09fc24481ab0cde279c3318319061616dc2a7813704de16a42fb86050bb20d2c3b18339138a1a2c0ff84f707ca1d0434741378cda19c433989e5025a20dc13f848903561e6c08881370fd2010c115814d03ba1b0c3a986d6826f14e418f831d01ea04dc370813b06a51bfe111802b025a017c077822301320c7418586f48def088c450802b013204b429c8535063a0c2c1b7805f01de1bd610e81d48583118c1374223805619b43398131120e02640968837010e14bc18f83190626095c0f181b70b6e251411182c112f204543688a6b027e003c0bd88b101560eb473246d18ce219b470a46cf8ce219bc21f85ad0bb10b06336867301320c4c18581cf12ae07bc73042238cde19b433989e7128a0b040988907013219c44f2812d106e09fc24481ab0f36198c29c853506de26b448c834f0d9e073c4ab82e104460c0437f868b0ec61812367c66f0cda19cc4f382c10262241c04c867113ca04b441b827f091206ac331897903b2045416f81370fd208a402286c18602053437f87650d8104de29c831f063a032c07a41318bc619cc336879b06320c2c09886d104de04dc36746d182620264293831f061609a40cf413192f2178c33686730f3604c4367c02b00291b2e37f83008bc70c7c03f8e288263149c18f830b033e044433686710ce62794096883704fe122433789e70cc614bc18f83130616178c0bd85b71162181426b82c30ebe1d8434986890dea1de412f863f05ae39aa04cc6730cda1e6c338802b0262026400a86cb120e04dc09c85fd15491b2e3368673026200ac3cd8099002a04b441b85e30b6e19c44f2827f0912198c36586890ec21812365c66f0cda19cc4f38313026200ac3cd8099002a14bc18f817b11620b0c26b812d106e178c2db80f90356021c33185270d9a1de40bb863f02ba1844348c4c113b90266339866f0cda0c7c18e830b00fe1b3c10b8e2912ae241c05b87e90132025c0ff8599106a2a722f1c66d0ce614d4297831f06320c4c07c8257089205ec43f89cc826300ac3368673025a20dc3cd83190626298c36586cf002a1a4412b86730ce219bc33685350a4e0c641858551026209ac2ec89790236275420a85e308e51a46339866d04e325bc33686730a5e0c7c1898690826319cc33685350a4e0c6418585a90b5a09c423981308d9f01fc52346cb94c619b4339812d106e149c18f8319061602bc0d18907022a09ac4bc469182f603fc458468f89aa147a0c8c6c10eca1aa2098c9d5023625e2096ce5903220444339866d0cde279c33889e50cc6) (ReplayFast.packedGroup 6 0x181223ec66f0cda19c44f48057107211f41f2c66d0cde19c44f4893900ad09f6336866f0ce227a402b89390cda19bc1f28971116a19c44f48057063e14e429a831904fa05641b6883901ca00b4242898b036e0f9a242c66f0cda13da13ec66f0cda19c44f4848504fa09fc493805d1071121601b85b70cde19b433889e900ae198c242883909121584493805b0fda13d430244f7867204044e844f580ae0fcc117866f0cda06a43b187650d5203b4045810113860ce44e844858cde19b433889e900ae11f602e83e78ac2249a1f2c66f0cda22d433889e900ae093407f88390abe26bc2a8859d063e0c6429a8159005201744de43a3820205ec45a433f924e158c4d741ff88ca0502071c6730cde038c0ff42c1864a00a41ae834484a316a46e5842b0bb107be2d4854683bb0d7403240e581ca0706189830b0549055e2a78546826f04dc457889502ca215a09bc25111da05744ce40e58a5e0c4c18f817d01ca0c94338866f0a72149c18e813703ba130c26085ad0aa2176c2ec8417002a009c0e0815701ee02620eec1370a5e0c4c18f817d01ca0c94338866f0cda14e4293831d0b5618b429f856b0ace176425f83c70416104c20b809906a2005402980f682af14e42978381070a0f2c19f86ce826f04dc337866d0b5618ba09bc52f06260c7c0be866d0a720c7418581dd0262267409b80f31c521f5c476815d148602dc10e8156826f19b4098899d0a5e0c4c18f817d03ba039429a852706320c2c0f78a91074629f42548a81026e05540cf8a61105e23b408a811712f20b044ca43a3864a19c433785390a5e0f641c683930a7e15142b4834f0bb20ce41e541ef815e19b433789a90586135c4ce85b700ae198c293831f06160574476819f026e07bc582863f095612943bb8af90d260f64393898f07ce0f3a0f7c4ad02e228aa09bc32501f216b46d4413183de0a8c14e8aba81cb0c74189830b026e020c098820b054a0e7c072831306160a94297831f02fa07745188171150d0776336866f116a22bc0ee889481cb19bc33680e4873f19bc336852f0a4e130c25f85670b6618b20f7ca91053e29d2098c137010614bc189831f02fa0c9433986710cde19b429c852706160e7c29f85450bb20e8c2cc85670786386c26182ab0d9e0d3c06480cf01a2055c1f2813108fa289c50c8a2b03de12ac4ce447d80ae19c4336808908f904c6337866d129223044a08131126111f63f5855f0fb90f96336886b03de22521d1c083064a14e4297831f063a0f1c0ff8099106a03dc0648aeb145a0d3c1cc835d15890e7e041852f0a720e141e381ff106a2c1a1c2c6730cde0e8a09bc52f06260c7c0be86730cde14e418e830b01e604dc042809907060dfc1c2821d073e2c1c1d1c5490b290e7e2978313063e05f402b866f0cda0e7c45a857310d50e7e18f8e290a720c7407980570cde19b41cf85730fda25644e38089017628421cfc66d118225040ae8a86813319cc33781ff0b3220d404c427180ae19c433689a70ac22452128c15f02b62412111c2a11b9904de189831d041602142b485491b9e04dc2ce41578cda055c43b41d1854607da09bc31d061608740db813703aa280209bc52f06260c7c0be831d061608740e88137143a05c453841dd8c2e2c4a0abc66f0cda25644aa8e3d129904de02b86710cda22cc2b0885e813319b418e8313145a082c04c87b901221f3204cc08b011a21aa02bc6730cda14bc18f83130132015c0be88b0825b0d7403040e58ace18c2071c599106a28b202bc0e30cde19b433989e70586135c04c867113ca198c29c852f044620dc244827f02ae16dc02b81ff01ca0f1a02bc1a90cde19b433989e709ae0b0c09b89cd00ae04b40bb8099063a0c4c0488945041619b4339866f13ce135c1618223106e19c44f2848904fe055c2db866301cb15bc072864282af19b43398223106e03fc371896e825b19b43398223106e03fc4b78319062604b42db8256825b1b3434487610cda19cc11188370ce22794244827f0259015e0718057022219cc33685350a5e149c18f83190616067c483815b02ba268c4ee84c30c52077209bc66d0ce60942071c057022219cc337866d0a4e0c7c18c830b033e241c07189dd02ba088c41b811512f204dc548856b1c3a18aa09bc66f0cda19cc4f383130616184430b8e6881c7015c088866d0ce614d418f831902ae19b4339830b0a4e015c088831f033e241c33785350a5e045c08a89d512f2038c08089cd08261304239856b0be618b2071c66d0ce6038c09b8101139909461118101106d088e02b81111cb1077609b815782aa20da09bc66d0ce60c2c293805702220c7c0cf89070cde279c3cd867113ca198c29a852f091209fc08b811513aa25e42098473098217cc3088547026e16dc2a98444826f0b0c26b863f01cb390430240e386260c2c2b582aa80af015c34487790e3e19bc336867313ce0b0c26b867113ca198c29c85350a5e149c07180e5026e15bc2a686430c8216dc2dc8611139a055c0ff85930ad2113c195835d07ba271455f839f06e6399a0abc6730cda19bc4f3867113ca0b0c02b86890ef2135c33181370ade190c2dc89cd0b6e039429a852f1c8d04de07280e3004e19b433980990a7214bc18e8313026e0f2c19c8553139a040441b805d0416072209bc1ff02ae07fc04c831d0626))) (q (ReplayFast.packedGroup 6 0x5de0d481768c7b199432b46058cca194a0d6c6690c0906ae333863c81db06b407640e9835a03a20a6c1ab029918fe333863e8c87199c321463b8cce18ea320c6670c81167e335859e8dab1d1c36a46858df21a12378c6f90de11ad637c86b48d3f1be434f46998df21a62364c73b0d911aee39d86ba8d671cec359469d8e761a72394c7530e511c863a987208e6f1e0c39b473f8e9a1d5a363c74d0d8d1ac63a686b08d371d7434d46978eda1a5a39ec76b0ea9147e3a4851e8e731d0c28f47038e82147a380c73f0a3d1b8639e851e86031c0c18046758e020c02003c675000d1a1634280068cf319e400346558cce13bc30984cd0ca9069e19186e081d706b40754193834e064a237c66d08dd0f9e33783e68e4f19c47054481836a12021f6c1b507d913de01684f6826700bc099433f86460cfa0bdc32702f51c7e1638e2284fb0c8c13e41a3835a068a383c0271ca91c1619188188dff0ff470d40f7836a03da07ac1b501e90d16191834481e706d40794179836205e21c7c327071d067e0d7819e8b4b19cc2d245a38ce6168a2d0c6730b410d0e191834286930c8c1a4442586521092211c32908451086194842086830c8c1a04351864a0d421a7c325069d109e194842688530ca4214438b864e0e2a1c9c327072505660d9815882a706cc0a94155836605521c6c32707190e4619383908dfb15a46e7464f8cde193a307c6710c1d198633686608c1b19c4306460b8ce2182a0d0c1af0341197e336865e8c9b19bc326464b8cde192a324c66f0c9103960d980e48df7092c37181f68def0c0428f8e0f0e091bce37d83008ddb0c0438387048dcb092c0fc86e39be21bb236bc07f01de029a110c0ef01ad086e10d83070441157e039855e8da70964125467d8cfa001a071c66f0cda038a367c0e101851b3622882590bf91afe3a687708d4f19c4353890a8d5f19c4336805713c2158449046ad8a5e149c26146ab8ce619bc02b89db0c2a265a32ac4b10caa1ce43a387888d5301ec257837a8d4f15844bf46a3888e1762349c07d1bc11a4630c861701311a3e430808b0f910c7e18e80af061608741b8852f0a4e0c4c15584c302620c7c314898c863f0dc4297852709860c7c0578e290c52239405e894a8d1728c40fe8b068d1324b430a893e8cc728f41cd8b088c532a1c2578b128bc71f443ef80bd0f81167655081e3141115964dd89b90ae624d22b1c8c50fb1157e0c18035018a001c6de86a2890b17142e98546890308ec079446f89fe19821b5c50508dd0da61b4853306d510ce1fe84db0a790fb620280f2844f089c2cf43e78bae138c32543e58cde0a342e6860a874708ec105434785861902072c135050a039219fc54b068909f62a58348845b148429283c6843f123428183f70a7905f60038dc902cd05ee040838c81cb12440aa40998cde19b472980991169038e2d7862c81330264072866f0cda14d429783190626113c4e8810b067d0266337866d0ce227a402b831f0a7214d4297831302f602644e8855f0ac226bc493836d00ba0e8c41c4099813205ec07180af01ca19bc336867113d21e7402b85390a6a14bc2af8561135e249c1b68339067a016c01b822d138600543f683ed035a03ac35787070e92112420a841713ae278c2658e2a813305ec071866f0cda19c44f48057063e14e429a852f062601fc0be88b50abe15844d7892706da016c02e8839020203fc4e88971067206dc04c417f86860d1c2a583c682f70f941ae80e50cde19b418f85350a5e0c64189815902f6095c242883881c719bc336867113d2015c18f8539063a038c3f680f502fe24e20c7c257039905fe337866d0ce227a402b805b07cd038e10f80e50cde19b433889e900ae0c7c29a852f0626038c013818f02fe22d41f2835d089e158c4e88a35021615840448971124e06dc4a4418f806e015c1f9822f035a19bc336867113d2021c07686af0d561c1c3a987490d8624e401b821f01ca19bc336867113d2015c331831f0a6a14bc293830b06ba113c4e884810ac6296c56685610866249c28f805d107209f413f818f0299158e337866d0ce227a407285350a5e113c4e88319062616f419fc25712e1038e071802b067d13d62d88db0867f19bc336833f135e0c7c18c853502b220e406f80e50ce227a402b852f1ca622d408089d1089e13d41f3433f8cda19bc33889e90abe015a071c66d0cde0c7c18c853502b220e407280570a5e0c4c0bf88b5020203fc4e88971089e038c044808b1292270c0db8339067d038e337866d0ce227a402b89f10abe010c4d78927067206dc07144f7875a0204052421f843e19b433785390a6a015c33889e90abe0db44d744f58cde19b445a810101fe27444b88339036e02b210fc66d0cde015c33889e90abe26bc2b0892700b61fb40f1821e890b22d407f8970845b015c337866d045a08bc493805b0fd9087e29c8527063a0c2c1f1821f0cde19b44e389590176295a23ec7470d59068e11783f301d1063e0d1818f121109f6336866f10721e7418f85350a5e0c4c0bd88b50202274422380f908ca00542f1814081cb0c7c297831302f619b4337867113d2015c29c853504fa259413e866d0cde22d40d485b70ce227a402b86630a7214d401b847d04fe12242af8561135e249c1b2805b01ca1fb4043822f07e603b435687470ece) (q (ReplayFast.packedGroup 6 0xe142c98395036e247c24f84bd01c60a544838dcb155e01f46f18dba920f089c4838ae6923f19c433785a90bb210ac3368313061618ac1538271160a372c55d469180fa1a42483c56701320834339866f0cda15242d583850b2618ac0fd8395093e36ec03e890692270ca4357c5490a8d1a46483837684e3244c13886910d5d244e33986710cde247c3488613134226942b08912923f19bc35589550ac2247c30a890c92ab19c433789df0c2a26624a9c6730cde15347284951844e19cc33785390a5e0f0c6d8491186260c2c15280e2844f089c56d47e78d0607e2113c54d044e15a419385470b5e2c3a113c56901320c9c18e830b043a020c1ec854706a60e4c20c82268fcb1afc36e42278a5e149c04182268fc715a419387788c530c942a3409995b60c9404c86290ad21de2205c9af081518a6314809915b60c9458987878ace1de62a685468c532bbc30886730ce20c4c18581310c520aac1cf89970aaa26623a7c77b0e011bf61ca842b0ea917ce03e83768b730a94317437580d61de2113c4c10725026656d85410cde19cc2a2859301322bbc37e8ac9076228c40108227156a0e5458784f50b5e16a457e8b13161610b419b87130e1e1bc46e8824b0d22103a04cc099044f09640ec8aa081330dc456d856f0ce619c42978527161e13d42d785a915fa2c4c25e8ab5161612a44a8837501320b8c11386151b9e37344ec84f307e61e1c32c422785c619cc337897713b617cc1f989d3044e13cc3a787810cb10266338866d013227842dd85b91ba6091a1bacadb161e13d457e85af162612a429783710a4e12f4339866f0a8215142ca85930cda14e41ba87e712a625e21bacadb0a8219bc33985450b2616541b88b0f09ea2bf42d78b1309521f9455a85a9161614bc29384bd072a19c430a8dcf04961f8c37789110e36297c1e683748fcb14bc27a85270b5e12f433785390fca25dc4a9ce3f013a17cc4b783c292a319c4337866d12aa25444a98dcf8c2a375a52fcadb0ce619bc2a085450b2a164c1a78353154207640ea8a5f00b638fa52fc5270616036c09e819e8fa312a43e8431f863e297a3c3c2270ea21e1a6e4c1e303a936f62b387469b6315342c94da980de07d237ec54b0df92bae2b4838e959b0a1c3064ac589b2130a47cc02f0689227e47c815b113d2afe10d821d0466075a55bc2f503412a7602e828f02b129365258a4d0a792a1e06e80d7150308d407b4a7f841a1fb253ec36f0a4a11ca53ac2ef04dd1b8e0e481cb03f609343714a7186aa0d42535c49102b1298e31f8a618ef6386252dc6db1329295e0198682948f0e5c19b83790856127c2134a438d0607da51ac1d7145b083412c86e4945703e463f4a298042253a403c033100d289e697829d199528761688256943300d44a74a158cfa1b1c0b44a11859a08c41904a09886a2fea500c031129d25c631a862d09ba25c24f8ca2b14520c824f4ca8114fe0c824f3c68303e9279621685c293c70d740f649bd872e10b4490c9bd0e1a1c5c1bb83cd12420d4a4eec0071b66263a4ebc49702a9275611e85a693a30fe41a749cd9c1a18f24e3c71706f1271622883528903100424048af80fa22bc36f86ef0ed5270e0158dac937b0cc41aa83511243114449049bb83fa024a4dcc40d135f0d544d6c45106a126a61fa83e0920f241c38e46d38da607624d3c29d0dc9268e19b842b084d26763888336932b0074019867a931f0e5c19b494f8cf6246c38b894e8e131c24124498d849602b66e1867c815302b400480a893170bbc10e497f8c6618b4179846e859718d431582cb0c9d25c6168864e8dc707dc371824892df0d741a84965893e109c215895991660cda4abc54f087e0d224a7c79b06ed25364938426896b12d425c853c929300b41a249458c66193c1818660928310fc49cc425124f002c1a449258b6610a2490c40d0e5a1cac38b8db306ee1e6c19847d18fa2104248dc8b306652466019801b0cf924561bd890b9bd2103a3ecc4ab0fb11d4e0fa87530dbd1a7e34f871292130d4c1a883cd06aa36e41bb49078d0e07d2460c02906ba385a318c359069d18be31885450c5d22d636a8300916736cc00348b1893e0de2457c02f0e621c6c2558dbb081e0e5421587569143076c0eb489583c6071243fc6df03e91c1e38381e304aa07540eb82ef064121de0a5801b006604a609486b90cf921ae34086ef048d094e12981e11379217e127824690af154c3a648398c3e151a41bc1df03a920d639e86e6905f154c40cc02b07760d22403c01b0d011ffe1cb8e488fdb09640ec47eb86f61fa622887df879a0d4a3eec4ab069e0d441e684510fb30dec6f4873a8faf12ac39d87d19bd236ea3e6c0330d011a7634e86de8f9308340fa47b980fa12ac39d829d0e5a373436d825903f21e7610681d88f370d541e6834e8f0716ac32386328e9710bc3a547798062038400c867b0d36024a3a1c07d0e851dc60ed820d03a91db619185ab02ad1dae14e8765849207dc3b1c24d03f607323b0c3250e8d1d7e163820a8ebb1c8c3c447578aa60d223aac553005e0d223a9c73108191d3601781cc8e97008c3a4c40d1bb60cda3a3c5ab0e951d0e255829d06f6092c3a0c6f10e391cee255841082ff0c8c0bf46f98652253a32bc7ff100d089e335822683bb00a40ee43478cce0d1a329c6691235) (ReplayFast.packedGroup 6 0x2c1c5858ab50c720a7c128431992d2240a138c15d1125015e04c8b0702620c9c48e854716260c4c18582a700ae247433986710cde2ad414f83190c722c2c2ed8271133e24bc0db855b121d09c60988b13063218e45858ab5053e0c4c18582a700ae19b42b88271126224ac3098381125909c6338891d0cde176c0988b13053e06dc13883810aaa261a18ccb13156a0a7c189830b054e19cc338866f04a326842aa89a480af04c448e80990ce619bc29c853503f6094455a829f0d1600ac0e48057134215d41d68ac9154216fc2ce836f06ae260202bc1310ce615cc2bb8057130a184c1c086aa84a304c4193891d0a8d07ce3788248831f078c0eb4131831e2c3c0988adb0b5e270453441c183fa36a20c7c251162504c60c78251123e04c401781c10b5216ac58c41c1923a19c433785350a5e1a8a098c1c1031e247c09886710cda16bc0f985f88263094457780990a7214d42978527162e2c1425e802f078211145698131085a26cc2558a908383063c017830b06320444137891f1c9a24cc04c85390a5e0f044d5852f0a6a1114088852708e62c0c58a88f3136204844ba418f9c9a044456d8aef0a72149c18c830b1ca607040c7831d127a159427a826f063e106c1a983cd07c22a940ec820d0196029405183950d4d15967268e530382063c2dc831d84a219c433686ad1522226c582889d063a1b341288b050d5a2bbc56d831d08a20d4c1e6874315750c7657784ab00fa24cc1288adb123a14e418e84110fb21f5c39683cd072a1b4436d80a50aca03d44a981f4913b094458c489b84a22b6c27a8b188cc7226c47a815b1305063e7298e4d0cc6070449e818f0b730c4c297866f0cda149c1858978831f16cc18f831d06260264105891d0ce219bc18c84170bb2063a18fc66f0cda0c4c18585b883833934729831f0cc60c741898099041614e429783c712662b6c577866f0cda149c0e0862f097e13d445f889d073628e244ec6730cde24d444e857513092276339866f113e15cc47b815b113924d6495886302b622f245fcadb09ea2a32331c251147a026457786630a5e149c2618a910a720f1c499831d06260c2c10582ab126a07f43e8816512551f4641e88bf02be22ea18fc07f15b61f4418f85270cde19b42978313061610244bcc4bf0b710c7e29c852707c2094418f8aee92a3104c25f493f81de018249ecdf315b51b4e10686d2926b19cc3378565126a24fc2b8893c8acb07ec339866f1b4e159236cc02f0391094656d86d901322c1c29786110a4e12f44bc8afd161e254431c8b0b04a22ad24a8c6730ce219bc4a84251923a19c4337825092f32bbc2548afc92ef006c0198e3681c70dec1e680e306a51dbe3b786db03ee15dc30d496d854607e24b5c711066925a64cd815b1159259e232842892ab12bc151869292a3277c2aa89da826302640988b088acb19cc33785648daf009436b49478956103a4a1c717127701ec1bd41c392ce070c49d49379b6e36ea48ec91d16262544587491d923a24ce04c8b06923b14bc49985530a6a247c2a884450376255433986710cde2b24585842d0c72272c4e78561123924ce4b4896b01322c1c33986710cde25b44a389430ae224dc4bb833b0aae24ca4bbc099160e25b44aa896912d619c433989430cde251c2b8874b159125b62a9891f12aa25a44b58551159219cc29a852f088a2c2c2168555127525ae04c8b0712aa247c339866f0a6a14bc2a9855115921114585842d12d610343958db30aaa15644e58577066125ae33986710cde273c2b989c892d31504338866d08a217dc58740c380ea030a4aac91f15f9088e256822292a7083406e49518a7e2442491c08301b9247e36c8ada9227238c46b811b100523b630988ec920f01cc48d47dd81020eb41c745758aea15cc4c447d1961e13d457e46e580f61f7236cc4f5161d1b461ca82c102610e7e01381e300c9089e01385be83e719bc336852f0a4e0c4c25f8df50c5d04c657c839715a5038e22884108133089c09880e3013219cc338866d0ab2155c2ae81f315ea248c1cf8a9683e71514113813101c619cc33885590aae157458789230b52241c55781f315e51a9e0fd86908b7f078c0e445bd866636cc36c43859bb61032071cb0f044e14e429a852f0a4e0e143688ab50382038c0988af915e60a7c0f982710d4e12f419484f50b6237bc1b241f3844e0264338866d03e62b9c2d88dc7073f073c2fc41f381c6089c57c829f0132083433986710cde19b41cf85f90bfa1504228859503f607cc36f86dd0e62370c20682490b7e16f44d2439f844e02640e78a9682632c3c3688ab5013208341cf81310fa2096437247d18382038c1c286730ce219bc33685f90bfa15042d884510b2a164c1ca8b1304e206dc48987d115fd244e57e86710cde12a448989990b76266a489c6710cde19b44b4896b1b9e25b2098cb0f0da207040718130873f0704113839e8d4f19cc353897c8dcb01f4372490786260c2c15385af12a61de419189508da32c3c11380990ce219b418e8313061615142b385f90432073c1538b13073e09c21c2c227013219c4337866d063a0c4c18585490b521b442fb85d908560e142b38219039e0a9c48382711576372c58284f515c5241e2978527082612f21c2c6710a9219bc2d485d90856176c1138099041a19cc29785271226)))) (q (q (ReplayFast.packedGroup 6 0x23aa3eec3ad005a1f741c889c9055a0d12575c00f0ad612ec2dc842109c22764128478389b61e0a573c34f06a6273e1aa8451139d250e4a1872c930f2abc4c3447189f611c2571c49702b12b6e14685d10c1d2b4e039868495931104221825095770eac1c84ab580f21a12557c35107ee0d4a000c00103060492357c5a90d5d2a962d785670c692a8620884ad1c0d2a5e1c883f50725277603e89dc9523159c2d586450c652a36014834294d3136c1e3493780de07f41cd893694c70fe42d24a5f865216b43bc4a4d8cfa1ac46e1810f02be092251ec3350e1e37444674a37875a0e32512c56b0595233e217840e916f118c1a94133864604ca450c0251b59220e29a84fd072121be29d85310782209242dc00b0149211610c80d4904b06d40d8802b0149203e18d830904391f163e28045101d2076298853b0a5214dc5268087004a0dbc4f9881786ae00ea406c80d00da01ac520480d941e01cc50b4805836a06bc06b47b1836a06bc3d1c3d901ad1c2e0da81af0362002c3d14245848a06d40d781b100d201d4385807900de285c01587a3814a0df406b470b80f229020ffc1af036603e40ff424580fa01e453d41bd8a6e14a429d8531149a10bc529403b805600ea058c2c30c7d00ee0da81af036200ec12287bf108a02c445b80ff037a233a122c00b007609140898a13036206d43d187b1143e06cc0d7813f04b21c2c12586ef0e2200bc510801702020cd23d1c00b036606bc01d82450226284c09f8009036a02cc01c8a0f13de035451e8066848b0914385c81d0f45091601d802f1442005c0da81b1048a1ec43858101143e04a43fac96b0ddd09161228a1a8f47216c4374245848a1a2c4f742458076005c42d870b048a28943774245943e04a607f8244816306d40d981db0086019c4f7403b836a06bc0d881b30f461fd44028a1b0e16220c4128817039e019c40689ef007628dc1348a13016211441a88a228163005c0588128903b056c50b470b9436002c0d781b304b204fc509881d11421c2a40ec1af0366047408c88048e17002c0d981af04b204fc5098a5f143600bc510801703c606f44f7814b00a2207434b810b0e15289634080b18162283c00481b5035e035c03e8a2307b2289252fc1af036622dc08a880c910700240da81af110509b6233826c9107083405b80d5141d21be01389ee90b706d40d881b30f621fd4021885b10de220c51ec1cf1435220e0d981b10fea06bc422800b027e220c08a8a1290df06c40d78845036a1ec400480d510de02dc50749ff86ae27fa4a9c3fb12a528e6144828103ad00fe35987110d02043401f8334946300ac10481cc92a3136427d8950882312b42084a11862a0c3414081cb038a15341054479864a0c9c1fc83dc832309fc244814d032203aa23ac4790a4611d24f0c2830466073c0f649df84fe06b24edc4ad081d2766249848b06a1274e2ff85f908b2183a4e8c5210a5a0f82102c207040604c2100c201040a04c24e7c40d0eaf376c19a462387aa0f6c49e825106b60d4209ec13d06a50f9e16883e68b8b00bc19283ab0ad223e43ab87790b26165c1ad835909c6171410382510c960f5c311838a939701fc10a80d505e207624e4c08307b20e3a49ec325069624f447c84e10265270647b89d10b4926ee70089d10b4d26ce1a78353091a0dba4d8c2370cda23dc1a7440791ee16942038062935715ac6fd49a584ca07624d0c55303950e7e013839f133f0a140eb439f80be0fb41cf49898c92193c29084dd0cc218d24c3c36f06a1261617c850d0341260e26e864c930306f40ea497d912a0a040c749798a9a165a4bac55103dd254e11a80cb01e5252624c8495026524f610f85030266122c1284933805e154c3ab839111f2124c27e84d907ee0942498c34f06a61aae27d86aa925f0e64199492d8a0e2ada492c74f0c7d1c2e3858334923f1ad4087491d839a0a240e441eb804e07ac0e44911804e07ac0e5490f81c2013a47bc4030b4922fe01381e31139227e2708250913b072416681ca879311b40a143c5879214b41e24895804e225244dc5f90bfe123c30747e98a12197a34cc6990e251f6628486608e0f079c0e946d182960142366c2d502611ab625d89248d57123415745e99bd21042143c287159a183c2f486ae8d4f0ea41ad82508d4708e416381308d1706d40d9868a8d3b05c4537468b804e078c02f46718ce20cda339c0750d0919c66ed840e8cdf16542cb82d109ce192a336c3f9046e16922dfc02d0a7e0d741608e1706a20d3c1dd83f50916140c12845b989760e422cec3970be515d603f80ef004a1b5c05282d31c491596143860e8ab7123c306451b8a2a146428d861505ba298a29ec0f908ce16c421245398522183a0bbc4d70ef6379432082a302ed09e613c85bb035904f606d8507027a0bc40cf453587562baa297c2d50b22193224ec49d05260562293c49d092217f227ac48d0936050a25ac49d02a911162368352886707f44dd869d1b510f7e1de89488643136c2708426863f02ac052823b01e9031601a86a10d6e03143f4812a863b098c0eb405780ae2842189c0570e0d0c2e02b84b4855f015c219421f80ae087a156c05707bd094602b853c8263015c1904099855a0c0c15740578262015c2b58911161d015e189830b00ae2c3c15385a91626026433986710cde) (q (ReplayFast.packedGroup 6 0x21441f9822f0cd606cc3f7847b034a16dc2528855099a0adc31f877d0e46120c23f84891096213442985d105f620fc09b82770a35129616c81b1045602c40b281b5035e057c3d48af310a20fcc117866b0f1e06cc3f781a5062214c432685ab094a17342eb85d510a6212c2a3827f091213243108723026e0b7414b8300894b0b640d8822b016205940da81af02be1ea45798851045e19ac0d987ef08f6069441f82b104ee129409b82dd139912960d881af107e14c4188864d0f1e06cc3f78621090a041442542d9845602c40b281b1035e057c3c781b30fde14a41888531061213ac27784a7094a13b442681371092198432f85f105b215ac2a386330c9e174c2ea81ad9096041441f40b1845602c444881af035a14ec18d85a70aaa239a17ec7e115e90b66294853b07ba118c57240b185b206bc0d6822b03620bf428880b109d613bc47182fb026d0b660d781ad0a760c6c33582d88a2306bc0d681b1108608ac4c985370906238456d84d381fe233217ec1af036a1ef429d831b07e60b62058c22b035e06c40d68843099e0694391877d01610b662d388e6816308ac0d781b1035a210c267899308f614dc18b80b10b6e183a058c1af0362210c1888531016223ac32785cb04f7040447041ad8456264c0d883110a6205740d6864f04f6224415ec5cb0b9a222c15dc10510f109ee0d8822b02ba2bcc2aa888e835b06b412ec47b043318bc58841ad836208ac0ae853b063606b42d3888e835b08ac0ae852903620c2432f827b112206b426688930c4209720d6c22b1326122413f81b5036205743d783f3045e19ac10c84f1034a0c4429886f70e4615843b38859035a16dc327827110d20af40db887884f706c40ae8993035e06cc46482fb1102051408a8a6684bb06c43c883110a6213342648893111612143274219836a06c4115815d0f5e264c0d782fd05ca06240c282e105be04dc436888115e62324447889107e60644021821910b108ae115853b06361d740d9822b105a09744cc848904fe0b640d8888d036a1f540d788e5034a08bc1f9827b02e6063213dc1b3105a06d43ea81af11ca06240c282e105be06444a58973034700dc02189e1121906360c683f3045e05d437b418d845e06340c5830108fa068a12ec2d9045606cc41681b1036a1f540d788e508f614dc15d825d04f609cc13b890d12e6257c57988c9132e04dc1f984f90a7206cc41681b1111a06bc47281a50b6e17442e6899112d2134c241892485b308ac29d831b0cd61d7212ec22b05860aec12e81b3105a06c444681af11ca11ec29b8317034a38643bd810113220b6430742c3835e23940d882e505be04dc4648972857706c4115888d035e2394188853105760b0c4af8afd12d1135e080899085b316dc2e5896909ae18fa12ec1b50faa08bc5798996845711ec0da81af034a06c432c825d02b60ad43e1822b0a221464241847f091223ec47e890105b20bec09b87850c0a1bb411788aa8c0b14dc0d7827b04ee22e446a85d10a710bee29483090bd6198216cc1af03620b5c16e88d9119204da115c1af04ba056c0da87c3056a19640d281b105b222e417d813715e623fc33583f304560b5c46c88c90ac22402115c27b0456010c180847d15e90bee32c827b036a06bc0ad87c30456010c15a81a50a760c6c33282dd060205c423e80ed07e6181216cc1af04ba056c0da87c30cb211ec0d281b1062214c445682d905f609cc13f827711b2240446a8af311fe0fcc464813715f217bc47e84f30c7a1e24391868915fb17343274af98a6e0c5c30648c98a520c242ddc5ed0cc10b6612e815b035e16ec16c82d71192236410cc1cf06360c2410c45bb84ba056c0da81af0f8614ec18d85bb045e18122ddc25d02b622b40d782b508f614dc0d286ed0efe2be446a85bb120214e42db85cd0d1218fc48145bb84ba056c0d78af911aa19640d288ad056a2bcc47f86ed0efe0c4429885bb0c9e175c08088fa95f3097407f86588b77097415a815b08f606bc0d8868912060d1c31f85bb0ae623540db87d095eb05c407648ad835e19ac455caf311fd18162d388fe84bb19640d883110a620974456864f0c0a1e2e2e685cb10fa04144524605836218123c2c78b0c7909760d8825d0c0b22ac0d8831b0a76169c2aa88a884bb0adc33381af0362213c16d81b50f6e196423d8537062e069429d831b04ba04dc2d3860f115216dc11786050f0a1e2c3bd86ed0c7e09dc268887d0ba2229212ec5290612198415b8667035e06c442782db036a1edc32c81a50a760c6c2f68885022a09cc2d388a9045e0a743798e5f04b911ee29483090c22197c23d49d5836a06bc3de822f11cd22460d781b111d205744484271835e06c41384993835e06c40d987f302ba200a0d1c1710345202e455815b12011a260ad84d7120519660d781b10366202c0ad87fc88f714c418886110c9a06d40d781b10a7604dc57786130faa11ec114822f0d1227544cb447b8362223429883110c2219344cd84d7058606bc47284f905ca19940d2847b0dda1e2c32c475d8b4e265a23dc1af11ca13e417281b3105a06d43ea86650a6e0c5c0d2827304fe09dc4b9899912be2bcc4cb83f30c1a2b6c2f789910cb2264c23d875c95e714ec18d85a6916b045413988b503252bbe0d781b10c32185418c4613835e06c4309827184e2) (ReplayFast.packedGroup 6 0x3a60bb80e9150a06c444681b50f6e08bc28d8560830b060c0c58e57029903a60d781b102ee03a4057884f036a1edc05b880f10e90586244827f0d8103a607481b102ee223454281af109e0b6c0d987fd034a0c4429881610c220a6432585b704ba04dc33285730a22122413f86cb0e8a277a0b0c1b102ee22345428297036606c40bb87fd01d206d43db8161008621740c2851104fe19a444681af109e0b6c3ca80b1034a0c0436586d50e8a06242b381870c3e1de20c3c0b1036205dc44681af109e0b6c0d987fd150a0c5c0d28309026e2a9427c8193116a04440c34189836606c40bb87fd10ba06142888489062214c432585b713bd06160d981b102ee1ff429b878b0a710586074818d036205dc44681af109e0b6c0da87b7016214dc18b81a501d611f40c281890a22182c0b083e5152221f44f682b1060106260d881b502ee1edc0c681af109e06cc3fe8317061206440888115030f09bc4424185836206d40bb87b7031a03ac352878108fa22340d7884f05b606cc3fe8a85030a14440c88115022e061c44288a70c7a17d409b418581d206c40bb888d035e213c16d8795016206940b0818506020acc158886710fa16042c781890bca151a0c2c1b102ee22343ca8a85016206bc335866513da158409b85670c3e16142a34161836606c40bb87fd04e609dc442887d11920622074c18d036205dc4468a85035e213c0b082db036a1edc18c82190a1e13542688663114a061407481370c5e0a1c16180eb0b1a1a92161c1b303621ff40da87b7008a010401c889712360ad619c8ad0850f03a431781af03622a1410c818502ee0c6426888a509aa198c42781b50f6e02c429b85290a7614c40578183017229b445183e307c207fc1d5844681d306c40d78a850632086426a866302ee1e54294830901d2228c3ec865f0b5e11fa074c1b102ee0c6410c84d1114a06bc54284d50cc6143c44682b70cce063442782db03661ff40da87b7034a02e445a88851192144413f86750d1a1ca407580e9008a021c44b86ff06e20f3a10cc319043206163088529061206bc0d88a85063205dc0c2888c843306c40bb888d056e199c0d7884f05b606cc3fe8a85016215bc0d286410eee1dfc3c086ed04e609fc4428511119204dc27c863c831b06c40bb888d035e213c16d81b30ffa06d43db8795150a02c42b78537034a147428b83ef07e6198c2b0858b0afa161c18c8869031a19043bf86ed04e609fc44282870a2106365428529035e06c41848611030b185432f813682ef2a140c2818d04320a6c0bb4219836a06bc542818502b61f0c05881b10cd6199c2b089030b0e162447a80a9011627aa0c6c1b5035e2a140c2815b0f8602c429481b1061208a411787d10ac215fc2c4818d0cbe19840d1c5af0c6506360da81af150a06140ad87c3045e158405881b104521f442c483190c5e086414e8ab882ef06bc542818502b61964058856f036205dc139827f04ee236428888d5119204dc0c483190d122bbc1a387770f0218f427988fd0bde2be20c4c0b10a6e0c4429883e50b9a2a943254177830a0ad40d286751c321d440bb8a85030a02c42b7853b0636167c2d2856082ef06d40d78a85030a056c3e182b5016215bc0d883ef07e6198c2b085870b160c643e8808902ed06160d9882d05861444244866909ae169c0da87d5035e239454281a50a36265c11783f3031a06240c282e105be06444a581a309d90b0e29b83170c1e2a1416184d70ba6169c0da87d5036620b40d788e5016215bc0d281b11522097409b86650a36265c117818d0dda1454241877f1322190c2e5899a89af06cc416827f04ee14444af85f10ba2135a2f8c1b3105a09fc288827309da14dc2b245e98b66151a2eac537062e183a2e9c5b7036620b42e980ff12bd174e18b831104ad169e0b98a84857b190c1f7874e835b161c30941ab950a06ac4c980b1152216dc2b781af0362097409b82bd035e06c442182e509e209c430984cd0b4e18ea0d5c0b1152216dc542856f035e06c40af816504ba04dc30c84ef05ba06b442a82b70356169e3bb858d8f0218f20d6c1af036606c43f785cb0b9a06b22b9c1af03622a140588a9104ba04dc32c878b15dd15860d781b11152056c47f451b8a760c6c2d24511950a14444cc4319950a06bc0d883188a3314dc18b83110a62040407f825708922572288c1af0362202a276ca85035e06c44b988d702ba2202252c081072111fe05885670c6618d423dc5670b1a20e21b3c5b108c610a217dc56901020ec41c842d98a7614c41938323078103b607681f484f31a0c6d4403b86ce00ea12ec5290612197a115c5e906f1086610c86170c2a241210cc8ed11c902c60588a8481db083406a40b188f60c4429884a50c9e08640d8822b016205940d7815f04ba20fc29883110c9e215415b84cd05b206d43d48af310a20fcc117866b03661fbc23d8529034a14ec18486610cbe0bec2d786330e021ce42b5877b0d1a19042b88573108e1f441e38087036e03b4021883a84bb02c40d7822b02ca057c0d885310622193c42a82b7099a0b640da87a915e621441f9822f0cd606cc3f781a504ee097417d87030dee1d1416b82791082232442942fb836206bc0d987ef08fe122442682fb10a5097629883110c9e0972252c2d9036208ac0588165036a06bc0af87a915e6))) (q (ReplayFast.packedGroup 6 0xe42225c4330e661cea219c07b0d090fce21a8a5887e3150c72743ef89b209421f4c4ab00f637021f2c71114e20cd21efc44d0a56112a1e7c24b0c3a096432885fe873f130401b4347854212b46ea4319886a314a17ec49f05f90c061c782ff92620e4a17ec39507210b861ca835512350b7e397840e85b701e43b542c38aa6188a15fc5530b890af60378432857302043ee42b783c60e7a15ac02d10390ace2a9893c85630d64353429b92660e3a0bbc3f502ed05862d6816085330a0c50842978756220a149c00f0e150a1e012893e84f7153c4a042778ad22aea138c0830f45097e07c896684bb020451b425b8ad616e2022c54d008908be24a8ada8453020c3d842258a1211e210cc54d1461085e24c8538835b0c8c4a441ab8a960f7a0d2c2930969068e273852e8327126c54e41918aa623e20c6c01d06ae0cd20c4c28f02a9061616a84e30c9905de296853307ee0d141a1854f0891058621f84250016385a075c4c70a421312074c26903b1039e1188216816312543074045805608240e44041829a097c72f86bc806f14a40d781b1061202c45428045026e00dc32f86610ace068a01bc1af03622a14022813701d200dc0b2815f0162039c02084a70a26143c0bb81b30fde09fc0da87a90f1e19a42b781a504ba159c30f847b0a8e211c2c787d1011a0e84392829b01d5039e308825c80832a1401b829b035e06c45428045026e05dc074803702be06cc0b287ef09121e3c33480b10a520c2407381610fa20acc02084cd09962154423847b0cbd01063bf856f035e06940d8851f0c82010442a4161836206d40d787a9034a058428f83ef07e6211c2c5885082c306bc0d8816081cf05dc54280e9006e057c0d781b3036205943f7827f036a1ea433480b1034a03ac3e880e702c3133426588550b22211a073ca85036206bc074803702ca06940bb866902be06d43d481b30fde09fc07587d1008a04dc3c780b10a520c2407388550b02163c41c865e81d70acc11486ec81cf05dc54280e9006e057c0d781b3036205943f7827f091206d43d48669016215bc0d282b70c821bb43be822f04521c8c42887d107de162c423404582ee2a14074803702be06bc0d981b102ca1fbc13f8489036a1ea433480b10ade069430c84ef05ba011442a84cd056e19043be877f0e461bb41f783f30452211c428858b0fa1011601b82dd01d213bc30c8177150a057c0d781b3036205943f7827f036a1ea433480b1034a011426588470b0e164442887d1045e0acc4e6404581622a14074803702be059402082dd09de18640bb81af036606c43f784890cd206942c686e0808306c40da81af0f520fbc1f988470b0e214201bc1770cd203a454280b10ade06d40d781a50362264c24481890b6e2a44020815d099e1ef412e813709de00dc02283f10326039c39182ff04521df432187d10b1209c201bc0e9035e06c454280b103122a44020815d04ba04dc27781b50f7a133c2db81771326122433481a5006e0fbc391876713bd00de0748a85008205740d781b1016206242a48a910f2e097409b84ef099e05dc4c984890cd2237401b80e70afa03fc46681010a8e172447040e7835e06d43de81a511ce27541f98190806f06bc46e88db0a6e14ec01b836f067209ea020c0b103122a4454280e9132606d40d781b10f5e210c0b180eb008a010401c888701ce132c26484a31112246c15a888a81cf03a454281af0362210c0da87af132602c40c48a9104ba04dc17284f10b6e05dc13f84890cd2069407381610ece1da439186ed07de0fcc444888f0b16161c43441618912277a073c1b1036a1ebc54280e9132603ac0218859035e210c05881891522097409b82e509e205dc24486690ade06941178229044a039c447886110da1b8439185891cbe1df41388653035503ae0d781b1150a02c40c48a9104ba04dc074884309e206d43d785b702ee264c13f84890cd215bc0d28161030a223c07582ff045221842c5858911120af413840eb836206944c981b50f5e06bc42184f1030a223c17280eb07de06340d68888830b08bc1f980ea82c306bc0d88843150a02c40c48a9104ba04dc17280e9036a1ebc4c981770cd2069426684cb09921284251818504e222244458af7111e16442eb83ab045e218443c8ad10572040c19b81610e26044c55a4189836203a4542818902ba146c447855502ed06ae0d880e9150a05740da87af02c605dc4c9827f006e010401c89e10d0213b437781150492096a0c2c1b1099a132c1388587111103ae0c2851f0fc203aa0c6c1b503621ebc2b781a50a2e0fbc444858b0b0e21a413886ed0efe19020c4c53b0636062407481af0362210c26781b50f7a05dc542899304fe19a4058856f034a063409b81ab04320fbc1f983e911ba239c46f858b0b0e19b43e8827111860afc32082e314c1086654280e9035e06c409b81ab09de210c26781771326122433480b10ade069418885310e461df41a382710c96159c31a85b30a3106ae18885310c22192c3094193808a0fc40c8c2fd0a3d063605881af0f2e14a418486610cbe062e2b385af0ef106262d289d482ef03a4542817702ba06bc0af88e90366200c0c4810111c217442694189950a03a40bb815f035e05742ea88e882ef03a45428537062e05dc0d5860e830f11b41a84177835e06c4448816510a5) (q (ReplayFast.packedGroup 6 0x15442a68063067634ac6b9838f198d0cee03185510046028403e839701de289c697833b17220d7e1ab803312350cee03e860a81df008c050807d022210d44ee835f006a00cc08c83cd196e30ac5b9833b0dda2f82031c5510a9a0efc6ce8063077e15341c78cd680c70efc07785510a9a008c050807d0c2a04440058d45186210d42c78b7903c637240eb821500c62f9414c839904de118c48443bf8046028403e8615072e24242318d4b014201f401186770ac2154408c8cdf0aa201f414e860b175904660118435131e1c4c35a81188253008c21a824f0e12263a077c54d0046028403e869f006a0e641cb867d0cf619e43638de7025218ec5f2818301dd04a601181290c8102860508cff1a5a15446bb8cc9049e01e414e87030c1607160198b8e8143028430a873f0aa2008c29f800f077e0bfc0e283e5182e13e459c80790b1d071600581e31b92075c177821d061e0c54118825703890f96007853f05fe154462e8023086a093c60e829d0492317c377846307c90efe2a8854d077e3624667838f1a690efe2a8802302220efc65c8d3900f230b421a858f16ea078c0eb80630dda2f8a1dfc5511b1633441c7c24f086a008c14e80c584921bbc37387110e7a1c02050c0c50aa215343b4838f014234041df8ce6871f00d403a80230cfa1b1c6b98cc71a5610d40c1829d049e29340b640a1806a01d4011867b1bce19cc38985510a7e003c3b58d2f086a2564205818d072a2f845b9838f014237241e680df041a030a3b5c023077e04a466547699ad20efc69340c58aa201d401a8615004619cc38980c50ed21dac21a8d168ed714fc0078959066a0e541aa839108360d423b4cce9077e3422320c3bf0c8103162a880c519be0efc65e40c5806a008c339871300ea19e42a88183025203146a481e3086a06345bd4129830600d403a81258cfa1ae434086ef0dbe0a740fc817d041a076412c812902491d9e21583348e7f341c3708c2482331bc408c4703886a008c33e86850e7e1c4c3804677803a00cc2b045798cee15e2077c0c5037603ba1dfc023086a093c3388702876f0edc1df40ef872a01cc005800f01dd1d761aa83950d810d7e2ce8db5131d03be05380ab01be05bc060837302d1018e00580ef13961d740e7806300be0d7c262475d81de003c6d780d507b6067a3adc3570da11d46128830b087a10823a7c42b08c61082062c1d703aa0964062474587b60f54128473988d20f6c1a9473786a62abc2a083d715d51cbe1aa86e48e071c4c38144df89be0cda08cc24f0231146625585188e5312ac03d86850a331ccc38e873b08a21462392c4ab1286233a08cc10d0232091a391c6850d191c2e2a68cd68e071d6c380c3350dff15642e046f780de2f8a04ac06d01291bb60fe809580460e740b88095066d102e1ce806b12b10cc61cb84ab08f21c5438c8db31ba2102c19846e18a7e1b5600782fe8d7b0e5c35e46cb81de0292360c035120d1af603e89208d4f05b4090824a8d4b1b1c0b640c5841a031234fc07714311a6614e85e485fb1c4439882fd066d0bfe11482fe8d1b1ccc389857e8d1310bc01185808237043408d840c85fb0bf42074675806a2b4a338c0350ce519b62fd866b85e61fa2334c45906a11996204861489e71164279444d8a7e003c22689d9088d0bfe4e483d905fd11e603d84788cc7008c21a89588c7f0e5c31f465984b2063a329c551192603e46c2464f853e07e22f8c0790be1190e03c829d1485188e2a6862301f2154464f46418a9a154466c463f80f612ac6f5863d885a251a31dc54d197518d60fe81f68c4715442a68d92812b1a7c04a46218a16067a30fc5530aa2321a30cc39d12b1185e03686848c2b044407d461385461dba26bc43509ad182e6e481e3146912c639b84b089af093c26b46058dbe1bbc2fcc6d303f117d61508aa089db093c27645f1853a07da2f2c1d7145a07522ebca2b1a7917562168a3c8ba704746e645c984d2075a050c00b001e029c05282d30141169e127810c8aeb10bc19a433b8b1a148429285230aea169c19d83648b4f03bc00585a68b8b10d46c945b9895601ec16f45a7850e06260c480628b3f148429683dc82ab055402f4591846a04c2028c03302960d5c0c6869900a11636007858c8b1f063401988b28b1b03bc6d780d70b170bd40cf4589885e003c29f858787260e3c24f83950ce116164c4897e89bf271c38640a19c4a028426f84a482ab05440aa849b00c50efe1df82508b031c44398857f93720cd22bec21d03b115ce23283508ac30e5c4a74539851a183a297c1b1036a028a288c2cf059a144418782cf059a03d4051451f88020f0228ece270155146e14e86f1156a048c12545198fbe24ea056c0ad0491145e03c829d14ae07da28acc47085a3102289c2f70bf1144605584010145143e173813089f310d461a4319885e0c62269c2e709a513be2a084ee89e70d7c1a844f18a5a27444d944ef88aa276421244ed853a092226bc7f5049113566fa82a509a70ba40ec44d18a42148c22744cd8a5a14cc22744cb83ce075a264c7130669131e4ad88cb022e206a25ac4b511a6045441044c5850a055225ac12102362002250c425094210a2251c23501e9128626c844e89070a746d5447f846a087223ec4ab0dca103c1aa875688f720d42e1447989560de2226c4d909c2) (ReplayFast.packedGroup 6 0x1c946c6470980de2eea381c01d0f991b5e10483b70dad1bfe0c1816c8ddb1a041df44798956242c23c46d1818a2ea21dfc6ef0dbe0efa361c0790066265433e8e390d4f1b146e186a68d7310b434646a58732248234fc4a90d131a1471c871d0fd5102e30a840a8cef10b42bf466d80fa0a7c4c6440b8046102a31bc6370b3518f600985af1bf10e7e397839e8bab12b42ea439f885a1d5c31e42a9861214c418882a9073d102e33b806300261a2434f86a5088a061c1e683550cda151c2d486b91a22102c68746b9885e0cd43878d1b1ba2276a336cd0d0cda1c9468346a598e61a7e0e180fa8cdb03142b4866c8d2719bc0e64689995e070c636467f885e168425483cd122919de03180130b5e151c2b380c50cdb32740e18d128cd701e44b6465383863662320c11f02d918ee1ec8352866301cc01a8183066219f2311c4ad0bf30a842f4c073006a060c352867c8b1319b42fb43318d7204aa062c331018a16242f485f88c03138418fc4e5063d17e619d86f10d0e018c00582db19d517a62d083d90676008c00580630bb61bc434385e900e61a1401882db16f517a616d8c328aef1b7c2bb4589995e002c03185db067616841ec80230aab3074339803116c10d7e296852507fa13041c64331818a1624198800b00c6176c1cb856f001e0cac217835f03be1d2c2288aaf06a226ec4c3852b13b212641e089b70aaa26d2198ccaf018a0cc42c445e5885e24822c4ccd10b1234da2efc01d0b1d176e34584f880a3008c02845d78ce60cea2d0c023085e2b9a094c72d02521cca2c4c33b0de21a1c265c063099515de37782da8ae312bc1bc41858bbe06142ed44f9917e37240f1822703ae072c11882ef147204c226fc41d0a8d135e1fe89b28997002c16d44c982da047412544879472015a23ec5fb0bee19ac1a943a1895e0a840c1867e871f0bb433040d380661b42062c0d3018a33521b4c0330eb50d7e0e581c9113a075c0ea8a390462082c177886f040106fe2f085d9051a156a069c1bf018a34346cc80fb01a60e3c2224313873a0cda0dfc0c5037d070e1af80e901a611142858ab6837f360c0df8d98818b031465e80c50046070c18985d706d2118c6a543698a8a0e82189c0630026003c2a3841d083e0d441a9839106aa0f641ca85d70d8230ca0e1c0c51a9606fc69b40c5818a0c4c0098063004611f42a381c319c2118c1a8835306aa0f641c38369183911f62d88ce08627031407c80230626328c01183130026018c1f58d191b460a8403c860b0bca2ebc0ed846d8066052c1ab8e348627004c031800b0b62118c2a3835106a60d541c3842108560cd4386871302531b6c37882da818b04a40628ce08253008c0948463072e01f4484412999a2031607c80c51946018c0058d8d072e01ec09480ef062511361cb807b1211102e15084d6818b03e40df8c9100c6004c2d88547037e15bc683856d00c6004c2d8854708c6008c1958079053a182c4c38b9b018a163c21a8d8a837f0e5c0df43e58c6e0f921f5c56b0bd10f9612685e087430d441a9835507b20e1c6198369884219c421584c886272ebc68c8da1161a094c18941bf804601ec0df89088627089c6e48231062506fe236846301f5031621c8607084218942ec4063818a332403180c51a59018e031807901f20e842a8832b07be10bc1f283eb049e0314195829d0c1617941248369037e1b9c4b0873d0dfd0fae2a880c51aed0f960628cfe87430314011855100f20a746b78435049e092467d86ef0c1600fc5c540f1895601ec1cb84de80c7018c0628c8c81a711141af80d301d1031607880c50a9a350a078c0c5197a0e8421783e5004603140058ae707d61b8461980730e4600c46758b7b1b92078c0eb812f04ca017c4a980f104390fae19880c51a6d0f9670183a1818a018c2eb40c587421a243ac842f07ca093c2e0860106761bc442f8259018a0fac670854108da17ea1f5ce0307410f96062855119bd0e860628063038731b407c8cd4829b0a7425587b908a20d4c1e6874314fe1a4a062c023053a053421a824f018905360a680630386188a0a6c14d004610bc23e415f879a1c92094c24f086a008c03d83970252263c26f871302be247a0e1c023029a01ec1cb8909038603e423683310aa2366a198c42f0661070e0a6802300f60e5c484806301f6118c2a88ca482eb0984265414d8386018c2a0853f002601e414e810f0ef215446ce410f804610d412782490dde1b9c3598711007e1cf46e2810d021e0cd419b85c102ea121c1f5814c84ff154462d414d84fe05341d087210d85070e20586e10ade0cac01183e50812162419d8689089a0f4435a86870de21d642a885a10386317403a829d03f2092c106825903b2345a0e1c42f0046093c4f28249021e057c467872b1b660cdc2bb857103850f960118551053a0f940318ca101f2365a1f2c435049e0f921c7c38f01d1102e011840b06761bc427685511b15102e0318653086a093c14e83e584921bbc37386eb0e221cf436d83370b8615dc2f843bf853a17e21afc26908da0d7c0c3438f84d211b40c383d7156e0d7e0eb819302890cee011842f0d190466162825681df00741af40a186a2085c2fd40638a9a154403180a11a0203bc67e40a180c6153468980630aa2008c050807d0c2a0e5c2b0890908c6347408c8cec80c7))))) (q (q (q (ReplayFast.packedGroup 6 0xcac104886f0f020b6404f853715b2261c0ea80150376043c0628629083a2bea3c0c31106120e042b587808ac723142b187cf017a1efa2b1c1b5035e158a3c7c529036a06bc29d83dd01ad1e2e24f8295006d1e2629485310f0a23bc2948531097d1e1618883090ef51e0615580368eff102c558477d86220c2420f877b854a00da071c7310e36038a3bbc23903d906b60d682170a721cb23b7c4e108911dae0f081d68d9b00bc39681cd03be1b323b4c50308e508ee0d6860c83d31cec0ec82f50261019e2a9802f03d208ec0334765805e1cb435181cc8e77075c11981d88c9319244c1873b0c991d6e2468da48eaf08fc07b4751836e06ec2f0474b8916138c128419d85e2050c0ce474984f619822c8c2ef0b211d0e2a981c88e7f0754135423b8476072239dc43d0d4d1cde037801f0cf1143e140850e8af3084c41b44c78af207d225ac4b5098d1bfe03986fe8e5b00bc4d046cf886a10bc68746c38a5611da310c0d50c420362353c5ad084d19661778237026104360a5801b0219116e22d8159027d191e2cb85930c830b54311c4e30c95184e2d6843f0849174e26c848b09f609421f2c2a107c9146e28d8e168b1f01c41cc83788abb2a5c71683928a370d2435584268a2b385c1a2848b113d13e61d683448957379c36744a58b661d421f5c02b0c250d7e1fb835e856f1cdc3564297864e0faa13dc3271355034e00d80d284470c5415b41618a9e05820bec569052d04b6014812c824716b413d403f804600fa075c3251b59014e011805302fa048c0a680eb1b19047e2d585670a9218a2075c0eb189a19d408f85510d1a10b46c540eb81d60c94087811d1b0e01e408f85511b1610b4361858f073a2e6c4508bf6823f0cec34386f1156a0b6c0198027173504762d783250f0d03ae1118c4d0246026420480eb02221ce42c3819f1b1e01e425682a1023a239408f81211319048e0918d068897148c25f427f858e0a92138c6450c5505f60be8123853a048a0bec0531acd048e255807b0246112c33d86a70cf9048e255807b02fa05b436286eb0e5a092c091873a82fb047c2e9405380a605f4111832b0812043c0888c5f064e0bfc04183d90c7615ac2b4834f091a0d7c239836f0a4213ec45083cb071907c62b5874680a7188c0be8223021e0c9c19584090222014c03c81f10a7e15ac13880090aee176c3818b4084e3043c00a8027085e1a342c7851b023a2d1a0f8c07903e20c9c4ba41f186561024087811100a60c9c0f8800901020a74138842d178212942a6827f073a07f407786fb0cb22d0a252ca591bf613e43234271853a1a342c786f1049609640eb81e3168107c620483190d1a1904342405389960bfc04183d90c761ce42c3856b069e11640cf835f06de014c138417d80f2188c2ae87430a2a10bc33e8dc3053a092c12c867b0db61a14399862312b2103c2068395093e0484252838b02fa0f340ec820d0abe07c40488bb88a2b188c193810f081200d40198a4f167a1cfc01384f9010215342a88bb9188614541ce86c28e8701e4311855d0c46043c26587430cfa370c14e824b04b2009c0eb8b8f03b610bc0284743810610bc320c29d0d860e541c8849f081e382432085d28abb15ac217855d1af51cfe0198015004e2cf2311cd1919fe188c29f82ff184a01e414e80350aa219f46e18249049e345a311ccff064e26ac08784090656188c19389ab01060c9c1ec863b002a0d3c22c80270e7d188e61286231a35088e33a833a823b12b4111811d1c711cfe1af836e8c8f191c631472f841a096403d89a68e57009c0e546c3866e1d2428d87128ccb01b426485588c8f0a8425686c31685132e1938e42892b0f641a742ff81060bfa087c647021e332217ec6451bfd0bee005800f05f5043e3238d2d0c8e018c0058023085e0bf4395810f01e215dc38885db031a2e22087c2fd092a043c2b384cb1b0d043e17e8665092a191c0098079053a132c08787471ad1132e031800b09951cae17e842f0046191c39580f119f11cae24a86470e56159c67e472b892a018c0098dfb05fa191c031800b1ad6132e2558129119d0bf62178023092a15ac17e86ef0dbe132a392c731077d0bf600782fc8e4316a46be46178db6370c3b24613839607340f082008b0f099c10a81d8892b191c66484950c8e35ea2aec0790e411566010861687cb370c35f824907ca186a24ac4ad0c8e008c21788cf0e5a1cac6d983370c260a8c04c8023095a233c3958db3085e0cd4204832b0b0e03ac4c885590aae15744cc8997121a125412084470a5a16922c3c4ad119e1cb4011842f0e5636cc19b83950db61024031800f0ad2161c1c884fd098213742cd81fb03a301e40e846418e5a1ccc36286411569184e6b880790c25191e20487248a3b191c31742fb85f60ec4104851d043103d611f80f48e4b102c07d8ceb0386352a2fac40506dd155603b868086d3008c1b4440b8aaa102c6cc411d823a17d21dfc079077d1c864ed8731077d1b567028dd88b0f10bc01185868da319142f045a187ae0d4a2aac5a108161b4468c85690daa018c00585db0aaa018c390833a8aab008c2aa833a8da310bc06280630016345466d85db0e421b44389818c8e431bc4343800b00f20a74125824904b209340ec81cd041a07ec0f845a1881616841e687208e4712fc01b472199c2) (q (ReplayFast.packedGroup 6 0x4860f88037048a127c36f86dd0d92370c37f84c9141e1a040418dec822b07c401b8245093e06cc0e886fb0dbe1b743648dc302da132408a81210d02209c415832f082620a21c1c36506220c241538037048a07c40da81b115522ae450f8a73010202a405d81fb070627ea047c36508360c4418482a7006e127c0f8808f15522ae4539841d80420a8c2f48a4904522aaa047c3650b5a0c442c1808f14ee107432485490ad218a453c441d810e0c4429d831b083a082c2a885690b4a164a20ec6f5150615242b4859a811f160c1b28037048a127c0f885510e462b443a8808f083a186c2b48636811f1dcc3ba86c90d0e1bc40b581f70992023c340475183f6074436f86c91bb11c8e1b285830e4615a452f4723806e127c0f880210bd2021c188831b04161bd452a822915ad1bd61ce81fd125510760f88037048a06bc0d98ac303fa1bec45d81151025106e2a8800f06ca0c4418482a7006e106c20e85ad06520c6c2a38569070e082c40283530bc7087451780b7149d160e14e829f151d0cf62d285968177009419e80ba894306d40d880ed015214ec298831b0612159c10e83c100fe12822b1c011001a14ba26ac567064637ba250c02d0a5d0cfe0468864867b02d4297409b8056026a16fc02d036206d427b855301da0732149c1b5036213dc073426d8b5e17ea0ffc5370016109419e84a083e302cc53341658a5214c41938329097d02f61ca8190809f17e4027403b810e14dc29d802d007502ce0598ab2817706d40d88025014902de0da81af036202f42f180b71252022443840b7816e02ec47841638a96166a04dc1b5036214bc04d80a482070c4418484bb0ef502ce05981ff01f206bc0d98103027e09a456f4103816603e418b81af061206cc081814082b703b4054410b87560cfa081c26d027d02e6154827b01cd02ce56c80b3064a0aa405c81f10ac502e61888309054902ce188831704ae14c429b84490b0606d40d781b1036602e453c8a89049e10c443d87d3103e234407e83110612039c1528229006e0a4c520849f01660b7a05cc5310a6e11242c181af06220c240d98163049e2b7405c80ff021620240ad82a5105102e612785310a6e11240d88311061206cc05c87fb02060594207c49f0ef505960d881af109606d43da85290a6222942078245097e1ccc11486850166296205cc311062e095c2988537089214a40da81af03620c6c0d9842f020a2b2c3cf87ef0eaa04cc39689e302ca1ff425f837d04521fe405c8a5882cb06cc0d881af0fde0c440b284d51325058e188831704ae14c429b8449036a06bc0d881b30dea10bc2188acb15ba04b4505801b0e461fc43d6883f00721d543a8816502c602b23a8c529036214c443e8245097e0df44e28e388e4714a40da81af036214c40d9810102e22004519815d09ee12fc41146f5835e06c443d88d102ba056c6ea458395aa2a640e18b00855314a415445638a5214c439144bd94a224dc52a44b595e2198c56040bd836a06bc25a84bd0ac602443dd80bd0f8d158e0da81af03621eac05e87a8897b06bc0d8808d0172022c41e44b5896a022c2c144b5836a06c43e580910f6503b656c831106120a9401b85290a7612d4073846306a60f841e6849f15da09141bd871d0d0e12f40fd81b5035e0d943c8800f01d912f62d885af0979130623187de896b0d9407385b306521bd4188831b0ac6039c2d98329153e1bd40fd8317036a06bc0d8831106360c240d9878f01aa035c15281ff0f2208341e680370f0e1304137800b0836105c105862503ae02943a881b7072a1de425a8691155a093c578456380fe158a3c8c31106360c944e185628f03052c501477f947e21dc4f9477d862e0c6c184826f0af91de63488a648deb2a7c18b8309101e1bd413781d88deb039c0ff8ade8bf31a5c33c4583835e06c443980b7109112f629483110a620c2415384bd006d158e3c3820a89830c4418d87790a8e082c2a9886e81cf14a418885310612039a20ec1b50362003c42d43658a5214c4261879081cf0a9439140b586560c4429d85310612026c1e180b506fa1dea05ac0b506220c6c04d820b0b0614c429d832b078607ec1ca8317036a06bc18480e7001e043c1c980d706ca12ec5028a5306ea27c21b2c245093e14a429884c101f2008c1b289f31482297451f838394b607421b2c2d906ea28344fb89f50bf227ea16cca1f1426285c14e85e881cf0b6400481b901ce06d40d780d706360c2437a40e7836a06bc16c800901ae02d429d832b0a6e0dbc1a789ff01cd012602487a685b314c429d832b01360f0c1938311061200541c1877a8377008448d40e78612039c52281b5035e158a05ac0b501360c4418d820b004e160c298853b06560f0c29b81b5036601841b281bb021e297c3bf41bb864e0c441848015070600dc6de82aa816b026c298853b06560f0c34581bb072a02d20ddc1b5035e0c6c1848069108a203205ac5370a620cac22780230d1607ec0d7853b061206ec1aa833312361c3434d83650452039c55184351436291404980b3016a231a0ddc027013f06d40d98060813706ec04d832b041221bc3c082d9013e10743be4791806e0c4418482aa8efb00540878a98852701e403a8a408377026c195820910de027c0dd84cb05261e120ddc80f0375107600a80630efa151a0ddc68b0136) (ReplayFast.packedGroup 6 0xd943458089005a044c29784a100fe0e540ec873f07c2026c0ed86850cf21c7434b837914a2280c3c086570095022601d832306ca02e42d885470ace0c4418482a5006e14ec5348089011a0024047846306a2184c0ff408f8a760c4418482a5006e29a4076849f00da14a418d83dd0f1e087416c80b7097a290414e8a48811b00ec19180b906220c2415280370b62151c1b285670a7629a43138537062e0d244ab89510c1e384a044c00b082e0d22036ca9f00da005c01d81b1036a13dc076852f00fe003c044808d01661df2046c03b036a06c427b878906ca0b7c2a98323062e0c4418d8309043a2a7c6fd81d90f0a095c312843f0c2617bc2ec408980760a4c036c01f145d00ee0f8808d0122022403683b115b208a401d8ac7072a03bc05a8355022a027c4f789f30042023a08ac1f1011a2b1c0448395007603bc048806d07622b641148017004e27bc04789f28177157c53f8330816b02d40f88ac701120e5401d80ef012201b41d88ad9045227bc04d81ba816b07c4046809101122b641148ac7072a008c360868b148902360da81b3011a27dc05a802700c102d65638091011201b41d88a17004207c456c8229148200d401d82e0811b2b1c0f88089072a00ec077406d812200ec0448ac7072a07c429d85310796020405d806d01de27da036cac7012214c429d80890796020405d80b500462b64114809b00760e5448d86790d6e2564297800b00da0d540488229158e07c40a58115030602341f9411586aa07c44d68126811b10ac0488229011206f4353837d069d01b604483950076024456380b50a7614c41e580810176008c56c82290136256421586790d6e14bc00581f113e6198c2178183011a282c50281010b5a049c22884248077024401d806d02422032036c03b00d2022456380b50a6e14ec04380bb0a5e27dc1b78816807701a40448ac7016a01cc036852f056a2b1c048806900da02ec04480b50a5e08a401d406d80da0244255880c8137160c0f840918a7614c404483c3158e1e2405a856307821e1c1b240898136022408a809b022e292c53b80730121045e04d83830111024600f808f82e20232044c0ed011102360f880350cfa1b1c17e40898112026c0898a2115522b040da81af03620c44184808d14ee0a9414e868f1269023604d81fd158615340388aa906220c2453b82a5053a15dc01b86c90e36127c1bc809102d5022604d811314422b04076809b1552023c0f88317036a0c440d9802713fa052c044839b15860a545658257049e204404687a0822706d40d8815a8137008c0f883110612045c04d806b150a0a9401b849f065d026e089809b148204861148a788137045c047811303e2026c004800f010605940908a5282cb01b42b580b30a5206d429d831b061206cc25d86ad07161144522821d07c607641a5825900c21dfa04dc08f0226096c04d8a5304522b5204dc11303e2014c04d81f100a62aaa090c0531491045e5178121022706d40d881650226056c50b411382ca045c089839914f5045e0388a7a8227059404781f1036a06bc08b80ed01120a9c08986850cf6198c38e86db14f62a242f98295079a2a0c19e80da854f0a9c2094089836206cc04487f6867b07f43e4411783e2023c0b28a41006a1a1438e87330cc614dc18b81af062214c418d830903662a242d5833d15160cfc4f48447085e1034419811711e50cfe4ac874f14f10cf64588a7a811306d40d9881501121e9217ec18302ce1e2c15d42a7836a06bc0d882a7108e02243e042a7836a06bc0d88091011a1ea20b2c165054e023c076833d052a03b40d882fd15d205c41ce81fd10c50cf607682a702ca0bf429b8531089e01b40da81b115e212d40b88435067e1ed217ec5590e3a0c44184840f0b1d0a9e0da81b101da02a451742958a920bf20b2c08f0a5206d40d8853101da02a419e82a7052a00dc25f8165053a287a0b2c295035e06c41cc89350b6600dc0b281f1006607f430d868b0f0e281a30dc5b30f0e2a6a19ec1f10066280c3458a94854f06d40d8808f01da02a4002853b0636186c50d8399054e07f454d85670a9a0cf230dc1b50362023c07680a903e200cc002853b06361a2c4f78399054e07f42d28a070ace25e22c1c033006a27ca255c2291445107625785e88837020c4024413836a06bc0d888bd107a022c3dd438384522af2153c1f1035e06cc0fb8815117a0a9c36f432f82e20aee01a818314290aa653782a3154d00ee4ff803a854f044c34041d1895619ea04dc2291491023e29b8317062214c418482a7011e0cbc12b844f01360aa40d881b30b060744544817111160aec3f941d18b060742154c1b1159629dc127858302e221e204dc365022a0d9404785370a62113c188831704ae0cbc18482a70706020c04d82a914650e0e1b2831106120a9c01b849f0046048416cc0b305b2283a154c2a914750cbe1888309054e00dc24f81f115522ae41b28a73083a0e0a154c29f03a310d4127895c811f023c15440a594fe3842047c41b06220c241538365011e0e0c2c180a5142e29dc090c0810135029605281159442020441240a5806e127c0f881b50362045451d8081014a005c57085e90452297208ac329006e06d40d8811503f602a40908dab041a07443778e1104b2076450d41d1893e07c40da81af0d921bfc507808301a9))) (q (ReplayFast.packedGroup 6 0x51c247831b0c59123e17985ed0cb619821b5c48f08ea09c42f5836a88eb136c27d8112808f16ac2a486450bb236f4023847186520c9423a848f08e217ac1384047808e36f41948327052a169426d84be8b4b0a542b385490c8a16541ff865915220c6e162831a808f0a542b385490c8a16541ff85ab0bb219641468523008e17fc30640478a46011a18dc31b0b49196e2b386450b56196c27f862d0da30b146fa465b8a4609c432d8acc8d9b118c1a6447b88f6092235cc3630266125c03046ab84ce098c08146a7804a03aa085c3ab0a96042c24983488d47002c141835086cb118c1eb836506a119de38887310ced10a62d884288d3b12b436a89da85f7020401582fb0029162e192840b00290cfe2a980631aa902f61aa80bc85cb035c2c580d885c7003c00482c38a9e0b0a16ec2dd190e10bc64c42dd886210d46414049826e0b7417282e31185011e32d833f0c19010e02180490fb5010e023804310611a3e17081c687df18941f7468b87aa0d641a64663874a044a32cc5ab0a921b422f9c00b04d217ca138c5ab0ace09c232bc43f0d4d19261e88630816702cc041820507a614d2264c2c509a61cec324443388be05ae21d8112820f0a8403d84af06f61c6438e86c71b8613240b58249020e10ca324ca39020504c62a885ad087e1d5409985d9093204c228fc00f0016028c28f80aa8c6f0fdc20280d68c0314b4300461b86a21da41a745f98bf20132309c081075a0e422f9c143093a17ea2f1c4e10225174e34286b889470fec25145cf83ae1cbc0ea45c58a8216fe0eb81cb03aa0ec40e4459f842a26922cdcb3f16662ce40298b348b230c9c72245838046007c00d8b228ac709bc181825684bb0d4c318825c8a03140455b455f830211440a3455d801613f6231842909b310941a98aaf09fa13644ec8112854f0b14153455989fa0fd408942838a060aca0d8c2e7039a072c14181b08a77154c2ed45378ad61db2298c46b07ae0d32297c21303a502de005800f016e045a251c0cb094514a61fe836c836b0d3c1a883f503690df606a837d01b9146e4d2826505ea04fa28ac49f1345039e2a0846701ce14f2076c54101da10a2287c353155e045227bc4bb084d12f61208283020512d62468e2087c714cc247835107c512ae181830f043908c6711823106060872252c35d069d128627e83e0890f153c2d6894c883710ec223841b069612841a4894d0012151424344a18876106c223834b0a7e1504213800f090f0e442cf444786860d040058541084d106e21084230a82249a20bc38b071a14fc00483488827090447b440f8a0206821f9c15902260a14281814687df14fc4df43eb87fa044a1e0c2c505d2040a1dbc02f03aa075c396874307630bbc15b41178a6a152c13b811702150e0e21b811284bb3774154825c82cb0eb40b2437d87f61d5a1b2c49907ee044a19fc3150b490cf62348352865f0a7414f8ce2833b06740d0431b860e0a9218bc39908f10c4621785c48617164c184c23d0b490c061808d47054632ea180c29f053a337217ec2fd17d20a745eb42fd85460a7c5e642e1861e0c5412b405785de015a16fc353155e13f40894097812e017a04dc141028e125c04d41e783ca079c08142d98a060d141fa82b2858716b421f8036857f15ac17f4037806e109215cc54104be11940764037806e146a15bc037090d0ad601b8590856700dc28a42b1806e1b32157c0370e950ab601b8658855700dc2ae42a9806e174a153c0370a1d0a6e01b876483d300dc0f44293806e0faa148c0370dad094601b83b6848b00dc180422b806e1292114c0370e89087e01b82b6840b00dc5644201806e0ae20ffc037058507c601b8200837b00dc10241bb806e1aaa0dac037056506ce01b82be836300dc35141af806e16fa0bec0370561059601b829a80af00dc02b415b806e0c2a098c037055d048601b821e822f00dc1564115806e38b2089c03704a1040e01b813081db00dc1a984fd155e109427783ee81cf09a40eb80b18bf60a442e780b0817300dc1d5854b04fa0d04004835b06b205f413b825109ba164c2cd823d11ed02de1ec8534816b12a411540b3810605f204fc14101370a140ac409186ba15ca047c5530db100ee2a583ab0a6a00241a24037806e00ec56f408d8052132a044c24d10ad01b62d98420807700ec017831106121dec01d83230a5214c4044806d098612fc2d985530a8d01b60368529016614dc01b84bb08e60d4c1c4803b064602cc07d801480db00ec1848037045206c40da84f701660c5c13781b3025a01b2044c309016600dc18b826f036600ec0da812d0362022427b82290ad601b655f81d900d9022629f8317007614a4188853b0a62130c25f856701da0224534895704ae1d32044c309016600dc18b826f0942076454f406d86120c4415581f1036206cc50d89f90d3a0aa40a587f280970eac2b48592806f00ec2a980b9006e02cc18b8309009609ac56c85b10a520c2423185ff0206197a01bc0e701660c5c184804b04d600ec18885b1054a0d9401b8a9308c617fc03686270ed901b629b83170c1e17ea025c03b064602e42d88547036a06c4188831b06120a9401b804b09ee15a41c083870416106c45b85e280970c4418482a5006e091424f803b064602e42d88547016601b40f88529062e06bc29d81b301da) (q (ReplayFast.packedGroup 6 0x10ec1a883590b42044a04fc09f028d0ce62d883f506ce108400083390d450e0e2708382899f056c03644bf834619341688856897b12f414e82a31a6112f665b829f19990b3617082cd0415122e21f85ad0841111e01480148233215c48e811882d7122c0b5434b897a117c22a846f07a20d2c21983af088d12f6318845f08aa11bc21983af082d12de32483af071508e611c875e896331440708ba2894f05ec0168590894b00ac2c8423d81060b9411e834e87f7000426f412580521234245812486d70fec25243438a9e16b40df84e709ba0daa0bfc02906ba123c4608481068605fc2a08320892310ec40c448786b2121c1a0448f86b22a34243c3f50c610b2e165801312890896234822483770d240dd8e168903002c0008e1688eb044c23a851c88df0ea4331445788c6004a229c41b0225065e1ac835b022608a42358197008e0502008c43f00210ba638e82e88897008400e8b1a886b154417543eb80420e741f543ff83fa17c20aec8eb112605744cd43af896e112a1d3c3af074e044a04ac43501290fb60fe809486230c446a984311ab10fae2de81c087830d3c1a9846b07d50dfe000800b001e040c288829284ef077c0f081028217077c0f085510526095408140b381060eac085827706921c14059844884a314cc2928250868b03441bf8084867f385c3b783448117022c17e4237846e352219ec50f0bed068618281a0846b00042a18e4a80cb0024032805f018e08d41f641e583ca14ba076c00108c603b206fc0df015100960128590863f19ec342871705d31c4c523428985d212ac152428785120f0204ec09d090109d62a8897a84bb0d5c487420186aa0f341a6417b8002002c00783ad1bba0bb4100817b058227641ac83d907ae0c7c0894201800208041c3825c842310e422b8420841f05cc000800b001e0d3c19e817d02261c141c641f388a218ea000c553000106a61ad845506a104962958491050e05fa084c109180e00d4092417386b619a2093c28f133d04960188b4a821300d40198b3681fb0d7437240b18a320a840f94063869e140c0bb83e0800311bc031810902e60cfc2478073097e042424380f900c6150414e861f006a060c09281a90d761b242868167093e03f4000812704b211440eb853b016210820d4c487053a0cfc24780730c0905ce2a88cf28213018c661833f091e13dc01a8075097e121c1278409053a13b437486ef0dce1bac35b86c90e7a1b6c2868453097a1a0403a829d09da1bac36d81f90422083c0c186ef0d92059c0b9850d099e06a4373873d0dd21adc01a824f021203f41ff85c30b82049c000866704ea13ac25886f288a701d40c186c902ce05cc0d48035094e1a040fc810901fa083c10885c30b82049c000866704ea180c379873508a513de25f80f909ed12f603184bc897f12fc27d453b8aa2358225fc615097d143614e86fe897f018c25f8c8509f3070c6ae433f80c6353427c848701f20cfa27cc0630a1a154424384f909ee330c6ad8b8309da370c48c44f780c6321219fc4f700c60cfa25ec54d1aad0cfe19f84bd1985143627d81e309f6018c24384f90d32330a128c2510b3113ee0318cf089f301f427b439b8736007c1f444f780c612fc3708d50897f018c6a644bd829a33c2247c0631875121e0318d2288f70b9402d85f488e31fb4708411b806a01d4339867d10d61ccc358811a821b2464358810c88df018c661445b80fa193a225c4b30225101e22d8146880b09a40a343ff853e18e423d4283805225bc1ae817705060d3a0bbc1770c610f9e28785fe857701c41cc80ee84e701cc15d404184e6010213fc03304fd04c6010813087c712641f142818502158a158c553056109f613e8856878700a435c43bd80f615c21c7c0230ae90a6e2a9829a852b154c14a42fb864e0bea1b5c43f090d0c6e014853a861716cc27b40b98ad202e2025c54b00950be61fb875a85db00b427c42eb804e176a15ec5b10ab90ae626d8558855b03e415c429583560ef410480450432104c6fe827c81eb101402d80f4851b26c40ea427d811e00bc13e819107ce104c2cc427f8046052c2fc413180de186206bc4b90c4a04c2023c00b001e037406b827f008e2a0213fc00f0c6e2a1a138c14d1aa9090e1ce82bc847b12342028112846f328466f8d5b00a6365a112c4590225040621884351a41036613585fa808f10041a240118a9216ac0088df8802714141c740118cb2004416685ab0a9219142ec83270652011c009845101b20c1c13f40d9851a16ac08182a705da09c42ff860d0a56112a023c5670c6618b427f84bf0a5a136c18540138022004c175827e802716ac32286590a921764008800d059a159c10481b7008e05e42c9823d054e004c203849c8027004c2d585490c8a176409f84710f321e4c080878c808f0a34104832906460c9c023827105da06f2023c4db097e14941e140118b56152432285d90ace0a542ca83ff1b7a0c9c1948047055a143417c80110c661e0c089860708dd004602382951b7a0c9c19482ad05f214342b385490c8a165411285ab0bb2004432c828d058a040c11b824301b20682156c27109b637da023c5ab0a9219142ec82950ace16541ff8dbd064a0ca41b580130cb20a3418d8047055a18cc31684ff05e616ea156c2c505ce0ab425e873e86370ffc2b386450b56) (ReplayFast.packedGroup 6 0x34c01180d30006054c0d085911911068600b8111033a33d2001c00308c616c41b881a106a603b40698107079a0bac0118cf719ca084465441a186e2000c08385b108c6034c1d081a107e2130410843f18046006c5ac43a18046006c5c343798046006c5b441078b62168a001c0d300060dc40838379055a0bac0118cf486f30de4001c3a10aa60b6400180d300362d120cec09703390e8600183a087df112c5db801916750e8606980231875000e00180d3002e0e841f7809718e50fbe1d08003033a31ca1d0c00301a6006c5aa431f8036007c58e400381a6005c001831f0742025c67543a1863e000c069819d003e2f6218fc00301a6006c5be41a18046006c5b840038006154c16c80d30342006c5d941a18006154c06981a1092206d40d483590226117c1a983cd07420a1600d8b608343034c093c01b003e2cc2001c0030341025e17581e31b920fc40eb82ef04de25f409380968343034c0118d5e8007034c0a98d190006106a0cec1e30446372453a81d682a7034c0a980231709054e00d80d28213072c3bb81cc820f024407c8465155e38cc08381a913a2142c0a98140820f03e423280910352067414281a102b1034e1b88325020e04242d980d308c60ce4076854706ce0fbc175898681a7041c0848c5f0b220c7c1db81b50636076c1aa8ca300ee00d4003869501a62eba18fc3250b661e1c2c885b3063e0f3e01a8ca2863f01dc6ae831f1b3d0d9e1a98aaf07c21284268806c8213041c1b881ad0211084625786a905421c646e186bf079d06b62318aaf06a203b417581ad024608441b741ad88c62abc1a888b70b62118c23e83e1094206b41b341098212317a201c9870a460f82084c109020e00c401a8402883737240f1829f1469100e65182ad05d62eba1bcc46501f215cc4c3852305b7126c0ce4201855a0baa084cd4b0402041c20d85550dde1b7c6b18553005e0422100c1071a96155403b85610dde1b7c6cf854d129e0e6420d8c050056042616d8ce2820f0c9408481070402118c0c58c23182a0ce42268c20820f042460f8c29020e080661381099a3216c426c820106f200d40848c6486f33464100807708060de40918cf088070c940c585b1063e344a100cd190b621364100803518e5080668c85b104021364201812319ca107463744039a32080403b837999e216c42318379093e10844ec843b0a1e14721bcc6850e3a118c6df8379079a0e543668755096e06b420142019a3233ac2d88077063e1a142aa846304020e643778d1b1a262f7c2b2821886ef154c16c40898dde1b7c14f81f7049207ec04441098b22118c01a810903ca11341438c70813703e4048809a821300d4084896f18dd041e2d884d9180e118c1a98caf079a041a100c71d0e260ddc1008332883b33dc610841d195104662a9811884bb008412e4101865604021b3c5b106cd0cf6231833c89ab1424277443987561432023c001008d02ce2a580b287df10e41f74433886e10ca25fc8f709d504962998124882f139c25f43e38a460f8a1fdc54f0b49058e1d5816287e70ca41fd43a98752105a13ac32904e90a1e000863c846708cc143415387e6054a18fc0c5063d1076150841c89731aa44aa871908e308346e18470888f111c59c80351699111e018803318110f561ea8630884b35b407c8c8c820304042178d3e881f10bc69e40138c56004c31943e98d0a1c741cc89650b1d0e4e03b806b17d9097e1918446813716cc12f8465097210940ce809b15c60c14207425b8b7210ac1a4839507d105ae2d784d4824316cc25d856b001e002c000825b072605ac1d484210242385a155c06f176905ae2d983a509c20eac25d816b001e0aaa0b5c4bb0cae1ab40b585051449115e35682cb08be11541d3436788c2134421042cb86161ab42d984bb0ad60d9c22f82cb09c618cc22b862a8b4b10fc46045a3824606a423188b7155e14744e8811487e300041f845a180661a222cac56d0c5116462d984d88aeb10bc0c6441b853e01f43368a7f0fcd039e23380e683df153c0f742118b6214ac29184c304210fbe2d882110c0e0fba19cc12308c616c40d48351155e0d4c28e815b0672106c1fb4343818a079216cc02912de0d7416c834e82470d0c09144d988ca097c07c84d88ae304fc49681428acb093471741b5836a064227fc0310bad13f635581030a260762243c02906ba0d440bb84690565039e2d8832901f214f413480e7085217fc2a384ff0c4e2b1215cc8b30319048e245812303520ae41a9434388c6117c22a854f087e0d0c2438112879708a41a641e78c4e17da0f2c5b109f906260d381e503ce00a400a810303a60a2c032406183120182155c5b307960f1c21f84370ad60aac512456387ea178a2aec29f015915665958b8107322e622a4c503022514ee28483e0833b06740a0452f9bd238c228ec5f70aca17fa26fc46501f2027a142c15902a60a1426f440388760cf21fcc54b1bfa09f20b1c56902c500ee1fc840300750d062a7843f024604841a0451185420922286c54b09f50fde1fb811489f715a432344f783221d5418d849306d913be17987490fd1114e25b845289d7298c01d85a289bf03e46ef44dd8a42148c22444178966106c20b433d8b620cf225bc43706b61204277834088a7137432484b7075e0f5c22944dd869614fc2a28939086e)))) (q (q (ReplayFast.packedGroup 6 0x75a031c05d0026018c050c07d195215442a68cb1137a32b2031c013004e06740ba8dc903c6075c1778259046a15342a8808503e2225412686d1048e1bac36d82ef041a150429f84ab0b0a116c671405d8026000c66a4017830e1724134805d0791004e00b8d3701420d740318029002e000c19280c9090e13cc0c3834f0002004c00a40c99a0e00a41ae8003064a0a0c1a8834f0002140c092801508e6034406481d9026a04b2031c0a1002e018c683835d06a20d3c22880d908561c9420640d98a06123c1f040a18142005c69b40c5885e0a8434e40bf826a0d4a050c0171a0e005c0318d5100a602840e18c908143005c6c64063802e000c6c1401780c603f400b4063802e018c050835d00060a0c1a8834f0002097c06880c903b2039409640638006005c014835d00c60d42024c99d0dbd005e00b80490a9a0bac67540498092005c05f8ceb05d615446a1863f1a9102fe00b8d228093012400bc0bf012203146788053002e31ca062c0911a3102fe04880a180063432048c1e30b9d01ce26280648093000c69e401782be1112001c01708ca000c31d8049002e03e419280a100e6012604880491a0e005c232863b0005012600b80f903ca012468c832b06e201cc048c201002d0126024801701f20c9404880a1805e005400b846500060d4c0d480cf09bd0246024837100e7005c07c846500060d4c4c383db0a56276437c4049802e024407c81e51ab9005e001807308c616c439c88b701da0d4431d80170142162424c80490246261c1758d068093126402440a180e6118c001863b002e02840628d06802f000c039846306a222dc39c85b1002e02842c484990092048c4c340a18b620c94076854708c60d4419c898713b212640f38420802f01cc05085b1064a000c076854708c618ec2b6873909e622dc1a881e504521624024829100fa0f3421e8421093e0dec38a8db3018a003c05f835501b2005c654892f179503662d8800301da0af4231873909e622dc1148589009201f41e6843d0842127c1bd871b018a15dc67540498a3a012430740a180e6031400188b709e608a42d8832501da151c0f2800f057a118c55787390ace133c11584e50ac61474365865d01420b3429c81eb01b1028648881cb04d60282062c0ed05d502660108098817f097c000800306ba097c460843b086e10541e540a580420fa2039cd191a96328c05281151b1a01cc03e8ce1175e00bc2a988070aed01ce00181a900e5029600180a501060f6417f863b0176151422f823d09660e341908d9f018a3572052cd4b1946000c05f8d8d19c235746d185cf053a12e425783cd014a0d4c1a78c0308aa117c03f847a812f078c01380971b92075c14c821504dd02fe19285b30f0e36346708d5d1b3e01f414e83970c1603bc5d740bb8ad20bfa039c35d05b201cc000825e814b163c38c871d0d8e370c3324099873236e42c7408b804e37240f18065002901ce004834f002703240304003800630940018107002604540458c5e8007041c08a8073000602642d884d918e5026668c807382fe022c001807301f2328a039c17f0116000c0838ca308ca0ab45578e330ae60bac1b783d705b5000e0bf8073011632bc039817f0116086c0c18cf100060792024c3050cbd000e08884630b62029404c8107000610241928001018a11f41a9854706ca06942b4838706022394210891309ca138c26a8137009219540ae40a5930a066c17885fe811716c423188b706a203b423e8aaf05d60f8c1b740739a3204440bf815b1aba008c0398ce3197e02945b14073820e35740118073001e00040628d9f0ad218a41f9841f06a21d741c840738222056c083817f1aba008c252807306a2261c2498423093e05c2039c11102b6041c0bf8d5d094a008c01a80730cf21adc33d8de70cea1c4c0c18451017604ac0b483cd04b20d3c4d981d906aa0ff4296820d035602fc2a281a1099a1b04213849f0bd2022c13941718bd209cc0b882fc835718a420c838a834312ac2d682750ad219343b381be82d314fc01a8073030602ec33a83310cf60f3438982591bce1b141a789b303b20d541fe820d06660e2c05f849f0bd2022c0b4417f820e05fc14b810700021534165417f820e15ac3b0410782fe041c0018d8c814b00d403a829f0e061f9c37780a482ff000c0bf8d07000606b46c6417f80060c940bf8cef1a16062c1a18d0482ff000c0bf81a106cd05fe001855102fe06862318d8c82ff0bac0d0835282b7009c0ce41158696114c1a8835307ae05f2069c5b10a8d004e25d856b0b660c9431480ed0002087c185845f00261214157845707a20e2a04dc01b003e2cb200bc0231951000e0698003022a05fc00b83390b05005e0bf811508c6000c2d980d3002e0dc427980ed01360d44557835302b6133c4e883f7067a113c1f385d10b9606c4317417f86e2000c08a817f067204541b88463116e0686557840282ff118c2d984f312de07941a88aaf06a60a1c0ad84cf13a20fdc19e844f07ce172c3178df505920b1c28f41538036007c590411581a6000c0a98115024e026e04d80d3002e0dc41ae817f086e01841b5809b023303cc18a823f13ae077208ac1530006034c00b811501a6006c5d741158aa6124404d85b307f60d740d788c1058206ac21b83b500c210cc04e834d10ae046408a897082a7) (q (ReplayFast.packedGroup 6 0x75a02bcc45020e1f8c2b485b7026e0c3c00185c503c204940de805704ce16d2092c54d0d25015e0ec8c45020e1f8c0fd830f041a00ec2a682eb05f616dc00185b5038630cc02b8c3d1676302c15e8bb680af000c0d080690b360c6443f8711031901162a681d5008a075c0e481cb0532015a083c125005600ec622830f0b6e000c2a682eb020e317c0e181870632314462686a5177d049601d8c45061e16dc0928c5e83070b6c4d485030a46261a092c1370a9a0bac092826304ce0c2413b81bd047219bc16885450b320b6c1fa89a90a76140c291851c824b075c0f0873b03b2087417b81d713a604942f3821706a1049639d81d9043a0bdc4e98545095604dc2a681250bfa0d3c23489d11352060a092c1370a9a0bac0ec84ab043a0bdc27e85fd024a151417c836f05b614b40c1403b80763112180c00f076e07840da835906b6153417581930a3606f41fc83b90782046408940e383d2101a01dc30f005e16dc01d8c33005e0a542a682eb0006317c0e180e318220c0459f40e3820e31840718c4c861f159c192854d1bf6317a184c54d03aa0bbc10e82030d1d0c0662b8bbd057a30ba174c52702b10b8644e82990205061e001818718710b6e26b834e830f0fbc61e8b3b186e302c25481870b4108d611a82ea843f01e410f42c58006311a15ec06f003200cc10f427592ae09d41d7846109150abe0b78c0c854b000c622428f83c61caa145c1e11472071a029c05319a108e62a681cb039a081c13b4147827e051c535828b057907b613082da83cf0424157825703da22720d6c28b051e072a021c0430f8a245a085c02b0aa2094c08581e68357076c0d5409d813a05520cac239035a0b1436882a503a606540f1837c85b709940de42cd849e008c43542cb8a9a0baa119c02f04a606f4047885704aa09da0d6c71f011e08cc42b408980fa022425481ac81c712a4071808883df0c940f742c980fa01d462542c180fa01d461f4287885e2822141c159093a11742fd40a780fa0a1a046c081075a0bb407a80a680c3192416088c106ba02341418060858f0bbc28941858b5215440e681090c12061213ac3a5070609d215ec28f038d01c603886a4845b16cc0018e17069200dc11683fd14d203e41e386c300d90ae62a1800113850abe18a82e102110ab600d801f164909ce03a8272855715ac193874683cf00ac0f342a38cba226a079c10f19e100ee2a983ab00760d24320827c80cf009c2a9864906ba0234460833f0786125c03380f2854301e40378bd28523006c00f8b28851b0ee413e423990ae08e4396428780de2fc2141c531040909d61a48e1706c611ba09cc0ad0ec6290a023c4cb008e04e431d424180220902139c079055509ae03c806f179d06961ec81a5099509761dc84430691092e03e86f6848310fc16189571c2e04841fe83c70a560db211fc523091a130c245423d805e0b0a0d7c399085e14bc0d7405f839222741d1805e846f0a745b2422b800634b210fc67d0cf60a7c30b421b80e20e64514420f8e221c6c10740a580e20292108c07d0042070434382e8841f00841cc85150b1d08060098b74804b0094009418786e20e4c0c341eb80d237ca0f3c1f103910796010806f0d0107760b88cae82cb15ac0b241d1877a1d04288417387aa1ce40b941af895236ea06cc29f01b106b638d87311b761bf471841718aa622ba00ec01d02e106ae018825c82ef000c0bb41a98006186a027c019009d057e2a8815e82bb000c0ae405581f201520d2c649041d0686001858a820f01d4083419d86e2004a0cdc43b0751065e001840a83130c8c0c4416986ba065a0abc54f05b102e605c8439097e00ec187862280f70ca42d68156802f07ec00b404b80f61a7a01dc04b007605a208ac0f90229061e0388bb68307192c2c9417382e6044a0bfc03100ea1572083c07d0e1101ae15084ad082201ac125404f8062013a035c10702d9013e035804e82eb0c942b4854b075602e4025848509f505c601882b8809f0384027416f806a00cc59e416982c60c2402540df8cf61b6c06f4117864e045a076c2a301d9059e29685330891057e12a85e082bb149429984730d15011e1ec808d094e011a0adc42f08a20e140c64137851a09044e0410d849e043209ac4310b4d04b601482c2811b0b64000808c82570d3c1af89b2824b1aac22c85fc81fb00c407e4123865203e472141198a46140c285809e81fb01ac07e405588ce09a42e480550231045623380e9022a1404202405580aa050a08cc5b108ce17ca08bc5690d5d04562338428820f09642af40fd80320742076c06f01b2006434140df853e07e4238867c81b301bc31a40d180de007c34181c08167002c00780b3022d0326151869c81830eac21f82e307520d0429a40bf968200d45a940b58bde181c4c3407780ee2802050c00318a102665fd811f17fd025e0018c9b023e326200bc39500f619ec3628de7030617a40b3837302de037c0604013802e004c65e40178026005c668408b885e160200bc377002d0186014835d088201842008118802f004c657801705d5018e1cc80710bc9017603884a9073202644d780b4802f004c02e80630142004c045870b072e000400b80030aa208d40348921085a08da045c0131985018e031808b002632ca045c0010d4e0c9411a8dc903c6025c04580d1017e) (ReplayFast.packedGroup 6 0x16c11581570242017c03c8003001e00040058577100e2e3a02fc0031991016e30a800e808f0d544bb403b836e075c1d881d4801f03ec01d800f01f2343201dc05b001e00ec023806102f6341c02f800b02e101860078caf00c2003c683800b02e2011a030c0fb001600ec023800f01f2000405b805f053a065c5ef80a10dba370c124824d0212018403340a1801e00ec02380b707fe344a02fc00f195d016e0078cea808f003c079403b99fe003e01d80fb001e03e46b6403b81f603e4087800f007602cc051403b801e011c6b8400f808e043c07d80f90016000400781c3036a0edc050819303c200ec05881370216167c02f82770252016c0ca81690a42198406582b1015504a614a81bd02d20ee41fc410b81f2002c09b83b703be076c0da835500020b640e1812904e6042c0598053001a04ec10e823903b2093412c81a30062013c5f3809b10d504ee00583b703c206d40c9835b02ee000418182650052269412b8145041a0734228846b03f6044c1dc834908561d4a094c3b703be07840da819306b6002c0bb800105b2003c0b2410b876e076c0da835500020b640cc40b1834203ea02fc3b703c202c40da404781f6017c0e180f9008e3662058c59f04ee042c12a8169056206a202fc425008f15bc07d800b0002011c058805f032e332469680a3053a04a42bb86c91af205b413d8d7a8163043c07d80f902c2028e087800b199234b40b88d66808f043c07d80010016003c16c81b5076e05dc1ad819303c2077c023816500b7043c07d859f014604ea023c0fb0016070c07c810f076e078401d81b5032602842b78001001e02c413b805b032a011a02dc0fb0386317c07d810f076e076c0da835500020b640e1805a83472e745b1814d16f902c61db81df03c2076c0da819306b60d54005817700020b64181826509a6167c01489a50416026c0a282f7039a1144235824d04ae08141a4839508de11d405881a303772f540278b6083471f5c0d18b9a816330746308c3301623132023c1690a42198406582b10c5e011c2b686290b6a06a622185dc8197028400581c301f2000412a82d1015718bc2da80470b29028e00082930016003c0da83b7056e0d6c13b82cf0156028c1dd80cb078104ee00080fb0526043c005800f01d235e41db81d904ee06dc09d82cf06a602ac1dd81fe82cb0dfc1328029028a11ac0898601105d0586007816502c1068e000800b0062013c12d8bf6834303e4329419b809e2f920cccc011752013c62c41978002002c097c315061a082c48e405f8002002c0f18227117e017c711812f03a5043e07d8197021e347c0e18d24821f03ec07c8197021e34a40e18d40832f06640cb810f084904ae1ec82bf0255066607d818189f235320b6c07901d209a4106816d0fca19aa0b6c4ad082218740b684510ca20604174814482bf110c0af41878a16141c1a940a1836a0d641ad800100161c1405040fb81f605d60018c8c82c3000400783ad02c20bb2057c0af055d05861af84f6825b18e40fe857b01b1049663d800318ed048600082ea815f02bc0b78031169d038e0578031006a111c5ab8b1d169203145a840d381a635e206bc5830d09030610382cb03da075c0f080e2813b16bc13382a280b7016c5d7407b82ce13da036c1370601016e0278c0280b300c400c890e80530c0c17881e88023000c21f82e300b2035c0088133091a01ec673401181ae01b402c801105c616b42a7843f000602740148e17091a153c0148e17072a01ec092805b1955027606b8059087e000c099848d0a51016e257809c80b316b42a7843f091624e402d8058813b0ef41f2871880b305840088611087e153c2d689390916136c11f82e3000601ec6838059049a17840d1885680b310fc2a785ad12720e54008800319ce07446554011847a0164171843f0006002c2408957002201ee1fe823506d9004621f848100da0044295823e80db00442d6854f087e03040cd807b047a002c240895707fa0e04210848d0226118420b81be80b300440018d028023153c0368029025a255c07c801102ae089c0f182530139004621f854f0052385c1b08363099e04b407c82e30006016423b80110a0e140c11040d7887e1d52036c121005a255c21f854f1c2e000c1fe836d091a01b406b876c8243153c001802f0481016e1c0807a802304b4014854f087e0484008822c80b300a4161848106c6153c1b0827505c614f400184cf002211841ee858d05ca016402d805e82af000c67f412582ae33e202ec0311849015e2a182ea808b261c53e81a88077156c3938350801b311401d8c5d0006003409b805300ae0174022830302150116001800d0076317409b8053059601140ef825300ba041c10c820904a2317c2e385cd09f9041e27889b307c2148c2a4898680a7011408f8003064a15340da8295046609740bb817506b6064c0898085002a014c07d40a185be0aa40dd405d8076317408f8c61177e30ec050805d1899015e01d8c5d022e317a029c19908d609940a2400d98a2003402b8c6100562efc61982cb005e003402b8c45007631740158c5f0386045c0c3805d00a6303a02bc03b1b7a317201dc5b70a9a311400182eb061e00ec09b810705f615a43f183ef00ae002412283d7024a165c1d385b508b20d441aa8c5118c230ec2ea8c1c824b080c0dc81d51316))) (q (q (ReplayFast.packedGroup 6 0x70c01880e100421cdc33e868504b21a5c3508dd10e2621ac044808d08a201341aa834f036a0f34061820d03aa06ac642404d80060384018801f00b201340ed8105076e0cd42068c82811b0384018835106a60d541e680590ee2030a044c14b10ee26bc0264073808201240e181e3046a37240c7802509e601ca035c1bd02d60a3202ec3b7008f06d40ed80468093012403c8cc8809335e4020806b0b92078c5c7804900ba15d4020806b01d208342e481e303c209a4024805d085e008c38687130e1e1b6c35a8dd103f2103414f8451016e052424e80a10b4e09b4390406b80d63234024805d085e177a035cb8f0082078c11a8dc9031e009c1318155018e12ac15a405d800635b2024c0031ada3534016c0410636154c017802d04f616bc0248b8f199215dc0b888071915012618d85c904d203a406081df03c2028405880f3019a0872016c02d1af602246b3402d808200bc2a9831b01a6017414f80490dc61b740fb81f903f6083442b802d01d2093415680af01590176020802f01a60c6c5ca8c49003600c425e81648093010418d8b8f1ba2370c3638041005e034c18d801b01be02bc018806b183101060468cf10092010402e82fb1a0d01760018041014e029468d829f0092008c67f807d0cfe2dac2a6802b01d6017409c4041800634345ef842f0092029468d8cff035e341c05d8c250082345c08b8d18814f029468d8cff004a2f7c0a080c5195d01260538023014a346c5ef81411a2603641ce842f0091029e00180a51a3633fc0518d0700fa19fc68640a599fe02946838141014e02e4038801300fa1af405f8b6d17ba00ac075801d184902fe0528d0719fe004c0468379028202e4192811d1b7a345c1cf8cb28173023467840a7828202342178cf0814b05040468cf1085e33fc15f8c25011a33c41558d17008301d4011824f0ba6046c018808b06761bbc3ac86b510be09242e0813505ae122402040918146341a046c003011a345c0528cfb049e10c40488d07014e127c655834709da346c377856b0d6637143098bda814f000c0528cfb011a345c218824f1baa0a7465540a59a32154c16c802f011a024468384a704f602e409781e6812300bc048408d805e023468d85371a0e02460ee8140811b33fc68c81ef011a15a46838089028102362a782d916de006c0f786110ada00bc0c280d3049a05fc61240878006348c66182711aa101fe05f80310066304a02ac3bf19a9013e0018d3c806f00cc10d402183ae076c0ec820d01fa1e6c027401980460c4a005c0db01ba01fc3ab4003800633fc0018d2d0006002c6bc805501cd005e0f18dc903ae0a6453a401180d20304135400b8006002c5f980a302ae002c00c801702ea000c0088beb0636000c592803317a2000c2a9802f053a0ab409c40118056008404882950032021c00880030ada0232008c01102ea000c2d9803708562e3c0868d768123006400b81688043000c00c80170041021e0ab8019002e000c01082ea8033000c19480a701da0b0200bc0170016000c5f940178006005c6b38157000602446644017865203b40018123054a2e3c0ba832901da000c0b7802319920a74321801701dd002e07c800b02ae16cc0ba80030032021c0f18d67038a029200cc00b00320a5a043c0f90006002c00c815705d60cac2d9808703aa08346b3813b02da1b7c24141038426085408140f9800635340018d79001616cc0178019006e10ac0ab801100de05d4001832903160bac07c8b8d021a35ca07cc1fd010e000c15681751992145c5c740198032000c010c5531a990066037800b02ae05d4001854d00322e3c6b88dc903fa0e7410684c70aae0faa00cc0030bbe03bc15d842b073a03e46b2400b800635ec0018157025205d4043800b018200bc2a98083057a0c6c5ad816f055a087a005c157000605d4094816900160bac00c8b8e8017000c0ab81750aa215340108083046a2e3c6b8800b1991008614f815702ea000c0108035058a310c1ce812c80430084037800303ca290c1df81fd198d05a60018d4c8253048c094815702ea000c0b485410b620bac5c9801980de00cc00c80de82d305a40ab80031a9a04ec1df8cc882d3055c0ba8003005e154c18d82bd171d04a6037815702ea000c6bf85b1025200440178553063600dc6be8b9508560432094c0870006353c0b48dc9059608340948d748247000c6b34115804e034a073c0e702460452007c00f16e905de58f846d178505b66608c6916b60aec5e841699a9e2e5415d8bf482cb19f46e186d30fcd058615381b0817b0dd405e804e807700ec2ee4145800605120a3c26104ca040a0a2c107008b14cc022414380062c9c1008b7f173e03145cb414182ae3432060c323005e0052000c001018104660008118827f00040a3413b8002083a094c0010421048600081ea804b0004012406b800201aa087c00104bd042e0008188821300042b8409f8002027a07dc001080d03e6000830a81e7000428d4037800200da076c001138503ae00080ea81a7000426540cb800213d205bc001028502ce00081408163000409f401580020052055c3d301ed029600080a48147000425240a18506054204ec00316b9023619480d2805b00b40464067860a0272030c021048500a6182802880bf00040d3405b800237ca007c24b12ed002e01980ec8003) (ReplayFast.packedGroup 6 0x4c03981d9157e0bd407d8019026e0bec1048219030605142cc85cd0b520b1a00cc00303b2083408f800d00ea008c00c811701c61f9c1978d4a803307641068018802f004c00b80730006076455f87e305ee00a4083889b01f6011200bc01703ae077c2be40198006008c039807501c600643f3802105f90066001802300e601d407187e705fa086c0a18cd0802f000c0eb800d00ea153400980230606005c01581b903b207a4106813f0032019c07187e705fa01cc0108025803e2dea00cc003001a15342da8073026e37f41ca800300ea008c1e78959085e366200bc303001a01d42a680130046095c0e681fb00e60764000820d03ea1b7c03f868080130fac030803d01a1001603e809b00e600140ec820d00120d5c00b801907d601bc0128d9f085e02ec03140258006070c023804f081e177a00cc0570099005e0018009000a015c5fc800303ae076c011806f1b3211b40e18c968013004c5d7801300c900160398025000a002412a810300ae004c2bc8981028e1aac069801680130014126825900ae004c004801916f6000c080806f1a9609a42ef804e80330014009805704b209340048003003210bc0238d98803301bc0118049048e1bbc2c0803f00b100260018023050e2f9c12386ef0dce1c4439e870100f10016001801904d2001402b8013004e07340048c0300e604ac01c402780ae14fc021804c8033001402b8013004e0bc400c81c7039a073c0048036809f011c63f4037833e188429287568033009c17880250026054402b853f0a9a154400c826e804f001402b8013006e14fc2a685510af20094009815100ae006453a8027002e35e200cc04d000601bc1ef802300e60bfc1e28065008e013c08080711a6a07f400c4065808e2dea026cc03008e2f9a01bc1c7039a073c004837c800b015c0128013000a06f40f68587006d009e041892301560352002c00300ae008c0028269180601cc6a58d99009a009a031c0711b19010e001807305fe00e66cc802780c63632002c06505aa0b4c1818025002601cc002826f0b5202d4567400580060094009815103f6015c00281db0372034c1e28121004e00e40218ba5174202545ae404380060f7c0118043073a006407782dc8087000c6c082bb192900e600183c507be008c21780430032177c6358317191d00660988019073a1c34419869b0072024a021c42f00060f141ef804316be2e642ac847880870e744b1883301fe2262013c00300460a1c0bb80271792177c59380f11655009e0018bc70bbe2ca2002c00303aa083400282a103ea1b7c0138bc70e062ca2013c00303aa08340fa86df0e220f7c01180a106aa12541a783cd0946010c19682dd0d221c0c5cb40058006075410683df0046009c00281f50dbe1c4433b807901420d5424a834f094610bc021c3370032010c2ac407980060a1c0c68b2e804f008c0138bd500f2279a050c0031b520fac36f831112d5019602b85790415015e01580eb00e500960f0802500560ae42df40258ed609840f0831d004a004c01bcd790176005a013c06f04f1009618a830d04160784009807303ae0a2c130853f05fe005e6c68baf194600dc60140138026009c06980a08027009c0f180130b9237240c782ef04c611fc0aa4013800610d41ef82cb004e015c00a81e30b8a00941118017014e14fc6e4818f00ca0bbc072814f00e62abc1a9801307ae0e241a284ab051226240bc84e90225029e45f8257051d00960128072814b06b403287068137000c6aa807d0302026c05280a718ea01cc019801b0e5232d2053c04700fa026c662814d00e5029604d83711706028600980728137348c6ae8d51003e000c08a808302563532048c05b00e501f6678807d1a360244683809b00060aac36780a3195e344c1f68bde8137346c039811d1a3102460a08023085e01cc0ce80710082329c5b38bd90b7200c401580eb184901f60a0842f00fa32bc0648bde80fb02440a0807d0cfe01ca01dc3b7036a064c0f08359038603cc11d827704aa215c158803b040a061c23580b2811b0edc0f081df005e134c0b084c90535021e018801b0ce501ce0248d2c80ab00bc069404d885e012424a89cf0c75011e001804100920c9400f80ed00e6070c0238bf9192e2e8c037805d1aaa0aec0778d83073a02ec6c84047803e01cc0248047009a2e0c01781a5173605c45b0404d80920c9400f80ed00e6011c596833b085e1a1c0388b9b01760afc5d480d91761011e0248325003e03b4026804700d201f403780c117ee2fbc0ad863a809b007c020804903860134642802f034a32440b88c6c809b012419280ed179215d4217870f00e2374464881f30819011e0208049064a007c0768073013600cc4038685077e0cec02e8cc2803f01cc02080490386007c023807500fe013402a8b2d01362f24339833b00ba2fba02ac04d00e6010402480a300aa2d840a68b9a80ab010402480a3009a01cc0e1807f008e01d400d86730d020cec1df808700ba31b2026c003008e01d403980410092070c64b8ba3100e0152023c01f000601040248bbf18a2028c60e814d1899007e0018073008201240e1806f003e01340068b4100fe31446098c590d0a034419d820d1876011c0ea404d80e6010402481c300fe01cc026801f00de010434083bf16c101660018ba2809b007c03780410092)) (q (ReplayFast.packedGroup 6 0xc42b8255005e094c00381d9020604dc029808f04ee0bdc0da83590aa6023419185a912ea17fc1638469044a08bc2e687050eaa18bc0be856c800700bc0008253000e01cc0ec800302060b5400481730b52057a004c073000200ec0094003800e01cc0ec8003000200bc09b80530461000e00181b7076d000e0608553051e001c000805f03f601a4040807303b200ec106800300fe279c005800900362e6a005cb7b00ba31fa004c14d0509000e000855300760a3c0018c9700ba2e8a000c0070aa6002400088bf051e029c182810a8003001c00480010182002c019807303ae07640f080cd01f631fc0238012801700745bd40098636001c000802103ae078400681d9006200d455f80f316a50006017809100e6000400381d900be0c6c00581d7001a042439d80810026002400f8d368013017c18d821d0026019c00f800916f500360c98ae30265002e0f083b68003001c01785530002043c0f180a5014d0006039800100160034023805d16f5003600081110025002e0178069012100060178323000201a400a40018006000418f8291024e070c01681528003000c003802f0aa6002c0608001025e00340c88755019610ac0b38ae306da02c405b81d903861144066867d1ba2103400b8c54801b000c005800d0266059c2708010801b00bc0058553000204bc06080070196056405881d903d203342554001800e0034000800f07660ee4008813301960db2008c003000e00bc2a984dd1c3e11241598497016d003e001807b0ea90036017855310ae247450e8553000e04fc0608163010a03340ec400b805e154c005800d10ae2474007830305a2058c017807300b60214651806b02e5003e0178553123a095c42b400d800e07ec3ce89e68017001c00586810dbe07641068c7d03822f12005c007005e154c34086df0aee07641068bc3038231aa003c007008e002a003c02f0646001c005858701da0a6400681bd031609f41dc817300e500360178323000e03b400585870aa615e417081db04d20c6c02a8073036a0d540068c7f16f600cc008400b8016003c01d80728023000c5f38d3d197a0e6c6a1400f802601ca006c00f18f1002e0058073194606d4003855305d60edc0e78579064603b41ea80f7027a12d406080cf06b6027a005c073001a00bc191800701da0a64088826f05e60b9c1788a750656004412c855305d606d41db815d026e0d6c005822907721c143aa83f909c607ec317801916fa1bec14f823680330c8c003832b01da004402e400d805e0c8c00380ed0532044413783070031001e0398007001a007c00940198606082c1408856802700bc02d80690aa60bac651805d175d003603983b703be06d407a8265028e00341db81e1036a0d641ad855305d60a4c0f882cf01520eec0898119078100360068073005e01b402d400d80e6154c0038269004200bc02d806905d6096400681fb10ae0934093886b00622cc40fe8baa801b01cc2a98007004200bc02d83b703b606d41aa82eb04b201a437d829d0375001e619800300e6001c2a982eb1a7a2dec69b8cbd010e1462004c02f00b601a402e801b024a319c0258c80800f0edc0ed81b506aa00bc02d855305d6020420981b31866001c00481fd17cd00260cd8b78800f2f9c05e8b7a800b01cc001807d0136001400480070032004c012800d004600d40188b5104d22e9a011c259000601d40118d3d00061a04377885f10d6037c126821901310096001807d0136001401280190026008c6278ba11a7601d401886ed19a5001e00180250032004c0378059000e313c070835704fe32541348d94800f004c00c8059001a0384018806f04b2001c1668026800f004c011801900b2003400380e100de009e001835704fe04941348d40800f0384018854d00de096406f886b000e093434a8089012e07b40d581c6804b000c00c8013004a00a401381fd073a0dd45d1402980060d5c59f40278006004c00c802506aa00a4051834f079a008c03a8027072e16744a7871b006200ac04e402980060d5c5944025800600640098023004a00a401b802701462fe201bc00300260064011802500520e5c199871100ee2d74015c3bf16ed00a60018b3f185e2ef40518c4b18361ffc38883be804f00640098023000601d45cb803119a21bb46994025800601bc0fe839d06661c3434d84b10125006600c802198be007c619401d808e2eba00cc013004613fc0128bae8013001403e801303ae0784004807303b203ec17a8abe802f000c5d3802117f90026039807d013600140eb81db002e004c0ec820d0032007421780030046313c59f8c11001211b45de80a305910076001859b00a2304a00cc00300fa026c00281d703b6004c01180750032111c33c8697003a10bc092836916ed007604d807d0026008c33987130e6615fc00e401983ae076c00980190042009a00cc0030026008c00b81d70052076c01581d9041a00645d081fd004d00ae346807f0ce500a6009801703ae008c0ec820d00ea00dc4f3802b03b6009e0138028806f000c01a8031085e2d42014c075004600a406b867100622c72015c003004207f42178ba08053000c3898023005211b41ab838f178d00a6001833b1651009e00980a3003e051200ec00300ea00745bb40198006008c03a89e703ea00d401886df01162d4200bc76b002e) (ReplayFast.packedGroup 0 0x500020104675400180e6000401d80130002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25520 : (runProg 6 (evenMask 217) (s25520,get4 s25520 0) p25520).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h10 h21 h50 h51 h52 h57 h67 h74 h77 h82 h85 h89 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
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
  have u55 := (R u52 (R u51 (R u49 Z2576 49) 51) 52)
  have u59 := (R u52 (R u51 (R u49 Z2577 49) 51) 52)
  have u35 := (R u52 (R u51 (R u49 Z2578 49) 51) 52)
  have u19 := (R u52 (R u51 (R u49 Z2579 49) 51) 52)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s25520 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4924,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z1133 82),(R Z5996 u35 35),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u112 Z2071 112),(R (R Z7027 u55 55) u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3052⟩,⟨⟨(R u65 Z227 65),Z5127,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1440 96),(R Z6324 u77 77),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2254 48),(R Z7352 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3325⟩,⟨⟨(R u10 Z472 10),Z5304,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u32 Z1642 32),(R Z6646 u59 59),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2431 112),(R (R Z7602 u19 19) u35 35),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3617⟩,⟨⟨Z724,Z5715,Z724,Z724⟩,⟨Z1905,Z6843,Z1905,Z1905⟩,⟨Z2769,Z7798,Z2769,Z2769⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4985,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1200 u85 85) u119 119),Z6062,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2130,(R Z7097 u19 19),Z2130,Z2130⟩,Z3133⟩,⟨⟨Z293,Z5164,Z293,Z293⟩,⟨Z1485,(R (R (R Z6436 u19 19) u55 55) u119 119),Z1485,Z1485⟩,⟨Z2304,(R (R Z7392 u55 55) u119 119),Z2304,Z2304⟩,Z3384⟩,⟨⟨Z531,Z5411,Z531,Z531⟩,⟨(R u96 Z1658 96),(R Z6720 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2472 112),(R Z7690 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3675⟩,⟨⟨(R Z774 u77 77),Z5748,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1948,Z6864,Z1948,Z1948⟩,⟨(R (R Z2887 u116 116) u119 119),(R (R (R Z7849 u55 55) u59 59) u119 119),(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩,Z4738⟩⟩,⟨⟨⟨Z152,Z5061,Z152,Z152⟩,⟨(R u96 Z1245 96),(R Z6110 u77 77),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2176,(R Z7138 u35 35),Z2176,Z2176⟩,Z3182⟩,⟨⟨Z322,Z5221,Z322,Z322⟩,⟨(R u32 Z1534 32),Z6538,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2344 u77 77),(R (R Z7444 u35 35) u77 77),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3434⟩,⟨⟨(R Z560 u67 67),Z5502,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1759,(R (R Z6744 u55 55) u119 119),Z1759,Z1759⟩,⟨(R u113 Z2508 113),(R (R Z7716 u59 59) u89 89),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3760⟩,⟨⟨(R u82 Z926 82),Z5815,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1971,Z6898,Z1971,Z1971⟩,(R (R Z2970 u50 50) u57 57),Z4775⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5091,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1394,(R Z6236 u77 77),Z1394,Z1394⟩,⟨Z2227,(R (R Z7169 u55 55) u119 119),Z2227,Z2227⟩,(R Z3262 u119 119)⟩,⟨⟨Z354,Z5261,Z354,Z354⟩,⟨(R u32 Z1580 32),(R Z6598 u35 35),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2385 112),(R (R (R (R Z7484 u55 55) u59 59) u77 77) u119 119),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3525⟩,⟨⟨Z632,Z5610,Z632,Z632⟩,⟨Z1857,(R (R (R Z6789 u55 55) u77 77) u119 119),Z1857,Z1857⟩,⟨(R u52 Z2646 52),(R Z7766 u59 59),(R u52 Z2646 52),(R u52 Z2646 52)⟩,Z3859⟩,⟨⟨(R u82 Z1017 82),Z5867,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨(R Z2027 u119 119),(R (R Z6983 u35 35) u89 89),(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z2997,Z4875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4930,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u82 Z1140 82),(R (R Z6016 u55 55) u119 119),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z2083,(R Z7057 u89 89),Z2083,Z2083⟩,Z3082⟩,⟨⟨Z261,Z5139,Z261,Z261⟩,⟨(R u96 Z1450 96),(R Z6338 u77 77),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2261 48),(R Z7360 u59 59),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3331⟩,⟨⟨(R u10 Z477 10),Z5312,(R u10 Z477 10),(R u10 Z477 10)⟩,⟨(R u96 Z1646 96),Z6688,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2435 112),(R Z7609 u19 19),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3632⟩,⟨⟨Z738,Z5723,Z738,Z738⟩,⟨Z1912,(R Z6848 u35 35),Z1912,Z1912⟩,⟨Z2775,Z7809,Z2775,Z2775⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5005,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u32 Z1215 32),Z6074,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2135,(R Z7106 u19 19),Z2135,Z2135⟩,Z3151⟩,⟨⟨Z297,Z5183,Z297,Z297⟩,⟨(R (R Z1515 u77 77) u89 89),(R Z6494 u89 89),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2312,(R (R Z7413 u19 19) u77 77),Z2312,Z2312⟩,Z3394⟩,⟨⟨(R Z536 u9 9),Z5422,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6724,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2476 112),(R (R Z7698 u35 35) u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3684⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5752,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1955,(R (R Z6874 u55 55) u119 119),Z1955,Z1955⟩,(R u113 Z2921 113),Z4751⟩⟩,⟨⟨⟨Z161,Z5065,Z161,Z161⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6126 u89 89),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2185 u74 74),(R Z7144 u35 35),(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3206⟩,⟨⟨Z330,Z5230,Z330,Z330⟩,⟨(R u96 Z1548 96),(R (R Z6556 u55 55) u119 119),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2349 48),(R (R (R (R Z7457 u35 35) u55 55) u77 77) u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3447⟩,⟨⟨Z565,Z5508,Z565,Z565⟩,⟨Z1763,(R Z6764 u77 77),Z1763,Z1763⟩,⟨(R u113 Z2553 113),(R (R (R Z7727 u55 55) u89 89) u119 119),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3764⟩,⟨⟨(R u82 (R Z932 u81 81) 82),Z5847,(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨Z1975,(R (R Z6928 u55 55) u119 119),Z1975,Z1975⟩,Z2982,Z4802⟩⟩,⟨⟨⟨Z194,Z5100,Z194,Z194⟩,⟨Z1406,(R (R Z6280 u55 55) u119 119),Z1406,Z1406⟩,⟨Z2232,(R (R Z7298 u35 35) u77 77),Z2232,Z2232⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z377,Z5265,Z377,Z377⟩,⟨(R u96 Z1600 96),Z6610,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2399,(R (R Z7580 u19 19) u89 89),Z2399,Z2399⟩,Z3555⟩,⟨⟨(R Z640 u9 9),Z5644,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R Z1867 u116 116),(R Z6808 u19 19),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u113 Z2713 113),(R Z7773 u35 35),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3864⟩,⟨⟨(R u82 Z1027 82),Z5872,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u48 Z2039 48),(R Z6991 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3029,Z4900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4953,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 Z1162 21),Z6032,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7061,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3105⟩,⟨⟨Z267,Z5145,Z267,Z267⟩,⟨(R u96 Z1457 96),(R Z6348 u77 77),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2275 112),(R (R Z7373 u55 55) u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3339⟩,⟨⟨Z512,Z5370,Z512,Z512⟩,⟨(R u96 Z1650 96),(R (R Z6698 u55 55) u119 119),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2457 48),(R Z7617 u19 19),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3639⟩,⟨⟨Z747,Z5733,Z747,Z747⟩,⟨Z1922,(R Z6853 u35 35),Z1922,Z1922⟩,⟨Z2780,(R (R Z7823 u55 55) u119 119),Z2780,Z2780⟩,Z4148⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5014,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u96 Z1229 96),(R (R Z6088 u55 55) u119 119),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u10 Z2146 10),(R Z7123 u89 89),(R u10 Z2146 10),(R u10 Z2146 10)⟩,Z3155⟩,⟨⟨Z302,Z5189,Z302,Z302⟩,⟨(R u32 Z1520 32),(R Z6506 u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2316,(R (R Z7420 u19 19) u77 77),Z2316,Z2316⟩,Z3417⟩,⟨⟨Z542,Z5463,Z542,Z542⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6729 u59 59),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2480 112),(R (R Z7704 u35 35) u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3704⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5796,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1960,(R (R Z6880 u55 55) u119 119),Z1960,Z1960⟩,(R u113 Z2933 113),Z4758⟩⟩,⟨⟨⟨Z165,Z5069,Z165,Z165⟩,⟨(R Z1329 u18 18),Z6138,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2189,(R (R Z7154 u55 55) u119 119),Z2189,Z2189⟩,Z3211⟩,⟨⟨Z342,Z5240,Z342,Z342⟩,⟨(R u96 Z1558 96),Z6566,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2360 48),(R (R (R Z7464 u55 55) u77 77) u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3460⟩,⟨⟨(R Z612 u74 74),Z5578,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R (R Z1815 u67 67) u115 115),Z6772,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u113 (R u82 Z2557 82) 113),(R (R Z7744 u55 55) u119 119),(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩,Z3829⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5852,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z2004,(R (R Z6937 u35 35) u77 77),Z2004,Z2004⟩,Z2988,Z4817⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5106,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1411,(R (R Z6300 u19 19) u77 77),Z1411,Z1411⟩,⟨Z2237,(R Z7327 u19 19),Z2237,Z2237⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z391,Z5277,Z391,Z391⟩,⟨(R u96 Z1604 96),Z6618,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2405 48),(R (R (R Z7593 u19 19) u55 55) u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3561⟩,⟨⟨(R u10 Z676 10),Z5652,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1871,(R Z6829 u89 89),Z1871,Z1871⟩,⟨Z2748,(R (R (R Z7787 u35 35) u55 55) u119 119),Z2748,Z2748⟩,Z3870⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z5956,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R u48 Z2048 48),(R Z7001 u35 35),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3037,Z4908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4971,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1196 u85 85) u119 119),(R Z6044 u77 77),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z2121,(R (R Z7073 u35 35) u77 77),Z2121,Z2121⟩,Z3121⟩,⟨⟨Z277,Z5158,Z277,Z277⟩,⟨Z1476,(R Z6422 u19 19),Z1476,Z1476⟩,⟨(R u112 Z2285 112),Z7380,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3359⟩,⟨⟨Z520,Z5381,Z520,Z520⟩,⟨(R u96 Z1654 96),(R Z6712 u59 59),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2466 48),(R (R (R (R Z7628 u19 19) u55 55) u59 59) u119 119),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3666⟩,⟨⟨Z769,Z5744,Z769,Z769⟩,⟨Z1931,Z6858,Z1931,Z1931⟩,⟨Z2784,(R (R (R Z7828 u55 55) u59 59) u119 119),Z2784,Z2784⟩,Z4652⟩⟩,⟨⟨⟨Z146,Z5056,Z146,Z146⟩,⟨(R u96 Z1238 96),(R Z6096 u59 59),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2165,Z7130,Z2165,Z2165⟩,Z3163⟩,⟨⟨Z309,Z5203,Z309,Z309⟩,⟨(R u32 Z1530 32),(R Z6530 u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2333,(R (R Z7436 u77 77) u89 89),Z2333,Z2333⟩,Z3427⟩,⟨⟨Z551,Z5480,Z551,Z551⟩,⟨Z1749,(R Z6737 u89 89),Z1749,Z1749⟩,⟨(R u112 Z2484 112),(R Z7709 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3739⟩,⟨⟨(R u82 Z921 82),Z5807,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1967,(R Z6892 u35 35),Z1967,Z1967⟩,Z2958,Z4767⟩⟩,⟨⟨⟨Z185,Z5077,Z185,Z185⟩,⟨Z1360,Z6158,Z1360,Z1360⟩,⟨Z2223,(R (R Z7163 u55 55) u119 119),Z2223,Z2223⟩,(R (R Z3236 u55 55) u59 59)⟩,⟨⟨(R Z349 u67 67),Z5253,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1574 32),(R (R (R Z6586 u35 35) u55 55) u119 119),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2375 112),(R Z7480 u77 77),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3517⟩,⟨⟨(R Z617 u74 74),Z5586,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1845,(R Z6783 u77 77),Z1845,Z1845⟩,⟨(R u52 (R u51 Z2636 51) 52),Z7760,(R u52 (R u51 Z2636 51) 52),(R u52 (R u51 Z2636 51) 52)⟩,Z3848⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5863,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z2016,(R (R Z6960 u19 19) u89 89),Z2016,Z2016⟩,Z2993,Z4860⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z5116,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u32 Z1426 32),(R (R Z6314 u35 35) u77 77),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2241,(R Z7345 u89 89),Z2241,Z2241⟩,Z3319⟩,⟨⟨(R u65 Z447 65),Z5283,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1608 96),Z6628,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2411 48),(R (R Z7597 u19 19) u35 35),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3613⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5704,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6834 u89 89),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R (R (R Z7792 u35 35) u55 55) u59 59) u119 119),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3874⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),(R Z5978 u19 19),(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨(R u112 Z2064 112),(R (R Z7018 u55 55) u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R Z3047 u115 115),Z4913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4926,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u82 Z1134 82),Z5998,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u112 Z2073 112),(R (R (R Z7032 u55 55) u59 59) u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u52 Z3066 52)⟩,⟨⟨(R u65 Z233 65),Z5128,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1444 96),(R Z6330 u77 77),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2255 48),Z7355,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3326⟩,⟨⟨(R u10 Z473 10),Z5305,(R u10 Z473 10),(R u10 Z473 10)⟩,⟨(R u96 Z1643 96),(R Z6648 u59 59),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2432 112),(R (R Z7604 u19 19) u35 35),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3618⟩,⟨⟨Z735,Z5720,Z735,Z735⟩,⟨Z1906,(R (R Z6844 u55 55) u119 119),Z1906,Z1906⟩,⟨Z2770,(R (R Z7799 u55 55) u119 119),Z2770,Z2770⟩,Z3881⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4986,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u32 Z1203 32),(R Z6066 u35 35),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2131,(R Z7102 u19 19),Z2131,Z2131⟩,Z3137⟩,⟨⟨Z294,Z5167,Z294,Z294⟩,⟨(R u21 Z1486 21),(R Z6438 u19 19),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2305,(R (R (R Z7393 u55 55) u59 59) u119 119),Z2305,Z2305⟩,Z3385⟩,⟨⟨Z532,Z5412,Z532,Z532⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6721,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2473 112),(R (R (R Z7693 u55 55) u89 89) u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3677⟩,⟨⟨Z775,Z5749,Z775,Z775⟩,⟨Z1950,(R (R Z6865 u55 55) u119 119),Z1950,Z1950⟩,⟨(R (R Z2888 u116 116) u119 119),(R (R (R Z7851 u55 55) u59 59) u119 119),(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩,Z4741⟩⟩,⟨⟨⟨Z158,Z5062,Z158,Z158⟩,⟨(R u96 Z1247 96),(R Z6112 u77 77),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2179,(R Z7140 u35 35),Z2179,Z2179⟩,Z3184⟩,⟨⟨Z323,Z5224,Z323,Z323⟩,⟨(R u32 Z1535 32),Z6550,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2345 u77 77),(R (R (R Z7449 u55 55) u77 77) u119 119),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3436⟩,⟨⟨(R Z562 u67 67),Z5503,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1760,Z6745,Z1760,Z1760⟩,⟨(R u113 Z2509 113),(R (R (R Z7723 u55 55) u89 89) u119 119),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3761⟩,⟨⟨(R u82 Z927 82),Z5816,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1972,(R Z6917 u77 77),Z1972,Z1972⟩,(R (R Z2971 u50 50) u57 57),Z4779⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5093,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1395,(R Z6244 u19 19),Z1395,Z1395⟩,⟨Z2229,Z7171,Z2229,Z2229⟩,Z3264⟩,⟨⟨Z356,Z5262,Z356,Z356⟩,⟨(R u32 Z1581 32),(R Z6600 u35 35),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2386 112),(R (R Z7488 u59 59) u77 77),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3528⟩,⟨⟨Z633,Z5618,Z633,Z633⟩,⟨Z1859,(R (R Z6791 u59 59) u77 77),Z1859,Z1859⟩,⟨(R u52 Z2647 52),(R Z7768 u59 59),(R u52 Z2647 52),(R u52 Z2647 52)⟩,Z3860⟩,⟨⟨(R u82 Z1018 82),Z5868,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R Z2028 u119 119),(R Z6984 u89 89),(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z2998,Z4895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4932,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1145 u85 85),Z6018,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R Z2105 u9 9) u33 33),Z7058,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3101⟩,⟨⟨Z262,Z5141,Z262,Z262⟩,⟨(R u96 Z1451 96),(R (R Z6342 u59 59) u77 77),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2269 112),(R Z7362 u35 35),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3333⟩,⟨⟨(R u10 Z478 10),Z5363,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u96 Z1647 96),(R (R Z6692 u55 55) u119 119),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2436 112),(R (R Z7610 u19 19) u59 59),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3633⟩,⟨⟨Z739,Z5724,Z739,Z739⟩,⟨Z1918,(R Z6849 u35 35),Z1918,Z1918⟩,⟨Z2776,(R (R Z7812 u55 55) u119 119),Z2776,Z2776⟩,Z3886⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z5006,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u32 Z1218 32),Z6076,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2136,(R (R Z7119 u35 35) u89 89),Z2136,Z2136⟩,Z3152⟩,⟨⟨Z298,Z5184,Z298,Z298⟩,⟨(R (R Z1516 u77 77) u85 85),(R (R Z6498 u35 35) u89 89),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2313,(R (R (R Z7414 u19 19) u35 35) u77 77),Z2313,Z2313⟩,Z3395⟩,⟨⟨(R Z538 u9 9),Z5455,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1712,Z6726,Z1712,Z1712⟩,⟨(R u112 Z2477 112),(R (R Z7700 u35 35) u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3697⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5760,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1956,(R Z6876 u59 59),Z1956,Z1956⟩,(R u113 Z2924 113),Z4754⟩⟩,⟨⟨⟨Z162,Z5066,Z162,Z162⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6130,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2186 u74 74),Z7145,(R Z2186 u74 74),(R Z2186 u74 74)⟩,Z3207⟩,⟨⟨Z336,Z5235,Z336,Z336⟩,⟨(R u96 Z1549 96),Z6558,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2350 48),(R (R Z7458 u35 35) u77 77),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3451⟩,⟨⟨(R u10 Z567 10),Z5537,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1796,(R Z6766 u19 19),Z1796,Z1796⟩,⟨(R u113 Z2554 113),(R (R (R (R Z7728 u55 55) u59 59) u89 89) u119 119),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3810⟩,⟨⟨(R u82 (R Z933 u81 81) 82),Z5848,(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨Z1976,(R (R Z6933 u19 19) u77 77),Z1976,Z1976⟩,Z2984,Z4805⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5101,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1407 u89 89),(R Z6288 u59 59),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2233,(R Z7302 u77 77),Z2233,Z2233⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z378,Z5266,Z378,Z378⟩,⟨(R u96 Z1601 96),Z6612,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2402 48),(R (R (R (R Z7584 u19 19) u55 55) u89 89) u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3557⟩,⟨⟨(R Z643 u9 9),Z5645,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R Z1868 u116 116),(R Z6811 u19 19),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u113 Z2724 113),(R (R Z7774 u35 35) u59 59),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3866⟩,⟨⟨(R u82 Z1029 82),Z5879,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u48 Z2041 48),(R Z6992 u35 35),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3031,Z4902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4955,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1180,Z6038,Z1180,Z1180⟩,⟨Z2110,(R (R Z7064 u55 55) u119 119),Z2110,Z2110⟩,Z3108⟩,⟨⟨Z270,Z5146,Z270,Z270⟩,⟨(R u96 Z1458 96),(R (R Z6414 u19 19) u35 35),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2279 112),Z7374,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3341⟩,⟨⟨Z517,Z5371,Z517,Z517⟩,⟨(R u96 Z1651 96),(R (R Z6700 u55 55) u119 119),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2458 48),(R (R (R Z7623 u19 19) u55 55) u119 119),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3641⟩,⟨⟨Z749,Z5738,Z749,Z749⟩,⟨Z1923,(R (R Z6854 u35 35) u59 59),Z1923,Z1923⟩,⟨Z2781,Z7824,Z2781,Z2781⟩,Z4168⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5022,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u96 Z1232 96),Z6090,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u10 Z2154 10),(R (R (R Z7124 u55 55) u89 89) u119 119),(R u10 Z2154 10),(R u10 Z2154 10)⟩,Z3156⟩,⟨⟨Z305,Z5191,Z305,Z305⟩,⟨(R u32 Z1521 32),(R (R (R Z6518 u55 55) u89 89) u119 119),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2326,(R (R (R Z7421 u19 19) u59 59) u77 77),Z2326,Z2326⟩,Z3418⟩,⟨⟨Z545,Z5470,Z545,Z545⟩,⟨(R (R Z1735 u33 33) u50 50),Z6732,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2481 112),(R Z7705 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3706⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5797,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1962,(R Z6883 u59 59),Z1962,Z1962⟩,(R u113 Z2936 113),Z4760⟩⟩,⟨⟨⟨Z180,Z5070,Z180,Z180⟩,⟨(R u82 Z1348 82),Z6142,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R (R Z2210 u35 35) u59 59),Z7155,(R (R Z2210 u35 35) u59 59),(R (R Z2210 u35 35) u59 59)⟩,(R (R Z3233 u55 55) u59 59)⟩,⟨⟨Z346,Z5241,Z346,Z346⟩,⟨(R u96 Z1559 96),Z6568,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2361 48),(R Z7469 u77 77),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3462⟩,⟨⟨(R Z613 u74 74),Z5579,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z6775 u55 55) u119 119),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u113 (R u82 Z2558 82) 113),Z7749,(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩,Z3830⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5855,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z2007,(R Z6939 u77 77),Z2007,Z2007⟩,Z2989,Z4831⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5107,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1419 32),(R (R Z6306 u77 77) u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2238,(R (R (R Z7328 u19 19) u55 55) u119 119),Z2238,Z2238⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z403,Z5278,Z403,Z403⟩,⟨(R u96 Z1605 96),Z6620,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2407 48),(R Z7594 u19 19),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3564⟩,⟨⟨(R u10 Z677 10),Z5658,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1873,(R (R Z6830 u35 35) u89 89),Z1873,Z1873⟩,⟨Z2749,(R Z7788 u35 35),Z2749,Z2749⟩,Z3871⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5958,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R u48 Z2050 48),(R (R (R Z7005 u35 35) u55 55) u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3041,Z4910⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4979,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R (R Z1197 u85 85) u119 119),(R Z6050 u19 19),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2122,(R Z7075 u77 77),Z2122,Z2122⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z283,Z5160,Z283,Z283⟩,⟨(R u21 Z1480 21),(R Z6430 u19 19),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u112 Z2286 112),Z7382,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3375⟩,⟨⟨Z522,Z5389,Z522,Z522⟩,⟨(R u96 Z1655 96),Z6713,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2467 48),(R (R (R Z7629 u19 19) u55 55) u119 119),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3668⟩,⟨⟨(R Z771 u77 77),Z5745,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1934,(R (R Z6859 u55 55) u119 119),Z1934,Z1934⟩,⟨Z2785,(R Z7830 u59 59),Z2785,Z2785⟩,Z4720⟩⟩,⟨⟨⟨Z147,Z5057,Z147,Z147⟩,⟨(R u96 Z1241 96),Z6098,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2167,(R (R Z7133 u55 55) u119 119),Z2167,Z2167⟩,Z3179⟩,⟨⟨Z310,Z5211,Z310,Z310⟩,⟨(R u32 Z1531 32),(R Z6532 u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2338,(R (R Z7439 u77 77) u89 89),Z2338,Z2338⟩,Z3428⟩,⟨⟨Z554,Z5490,Z554,Z554⟩,⟨Z1750,Z6738,Z1750,Z1750⟩,⟨(R u112 Z2485 112),(R Z7713 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3756⟩,⟨⟨(R u82 Z922 82),Z5809,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1968,Z6893,Z1968,Z1968⟩,Z2959,Z4769⟩⟩,⟨⟨⟨Z186,Z5078,Z186,Z186⟩,⟨(R Z1381 u19 19),Z6160,(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨Z2224,Z7164,Z2224,Z2224⟩,Z3249⟩,⟨⟨(R Z351 u67 67),Z5258,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1575 32),(R (R (R Z6588 u35 35) u55 55) u119 119),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2376 112),(R (R Z7481 u59 59) u77 77),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3521⟩,⟨⟨Z621,Z5592,Z621,Z621⟩,⟨Z1846,(R (R Z6784 u35 35) u77 77),Z1846,Z1846⟩,⟨(R u52 (R u51 Z2637 51) 52),(R (R Z7763 u55 55) u119 119),(R u52 (R u51 Z2637 51) 52),(R u52 (R u51 Z2637 51) 52)⟩,Z3849⟩,⟨⟨Z989,Z5864,Z989,Z989⟩,⟨Z2021,(R (R Z6962 u19 19) u35 35),Z2021,Z2021⟩,Z2994,Z4861⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5120,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1430 32),(R Z6318 u77 77),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2243 48),(R Z7346 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3321⟩,⟨⟨(R (R (R Z455 u74 74) u77 77) u89 89),Z5293,(R (R (R Z455 u74 74) u77 77) u89 89),(R (R (R Z455 u74 74) u77 77) u89 89)⟩,⟨(R u32 Z1628 32),Z6634,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2428 112),(R (R Z7598 u19 19) u35 35),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3614⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5706,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R (R Z6835 u55 55) u89 89) u119 119),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R (R Z7793 u35 35) u55 55) u119 119),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3875⟩,⟨⟨Z1095,(R Z5986 u89 89),Z1095,Z1095⟩,⟨(R u112 Z2065 112),Z7019,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z3049 u115 115),Z4914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4927,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u82 Z1138 82),Z6002,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u112 Z2074 112),(R Z7036 u59 59),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z3075 u59 59)⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z5133,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u96 Z1445 96),(R (R (R Z6334 u55 55) u77 77) u119 119),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2259 48),(R (R Z7358 u55 55) u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3327⟩,⟨⟨(R u10 Z475 10),Z5306,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u96 Z1644 96),Z6652,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2433 112),(R Z7607 u19 19),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3619⟩,⟨⟨Z736,Z5721,Z736,Z736⟩,⟨Z1907,(R Z6846 u59 59),Z1907,Z1907⟩,⟨Z2771,Z7800,Z2771,Z2771⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4992,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 Z1209 32),Z6070,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2133,(R (R (R Z7103 u19 19) u55 55) u119 119),Z2133,Z2133⟩,Z3139⟩,⟨⟨Z295,Z5173,Z295,Z295⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R Z6444 u19 19) u59 59),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2308,(R Z7395 u59 59),Z2308,Z2308⟩,Z3392⟩,⟨⟨(R Z533 u9 9),Z5414,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6722 u35 35),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2474 112),(R (R Z7695 u59 59) u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3679⟩,⟨⟨Z777,Z5750,Z777,Z777⟩,⟨Z1951,Z6866,Z1951,Z1951⟩,(R (R Z2891 u116 116) u119 119),Z4742⟩⟩,⟨⟨⟨Z159,Z5063,Z159,Z159⟩,⟨(R (R Z1275 u9 9) u17 17),(R Z6118 u19 19),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2183,(R (R (R Z7141 u35 35) u55 55) u119 119),Z2183,Z2183⟩,Z3189⟩,⟨⟨Z326,Z5225,Z326,Z326⟩,⟨(R u96 Z1546 96),Z6552,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2346 u77 77),(R (R Z7451 u59 59) u77 77),(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3445⟩,⟨⟨(R Z563 u67 67),Z5505,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1761,(R Z6746 u59 59),Z1761,Z1761⟩,⟨(R u113 Z2515 113),(R Z7724 u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3762⟩,⟨⟨(R u82 (R Z930 u81 81) 82),Z5834,(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨Z1973,(R Z6921 u89 89),Z1973,Z1973⟩,Z2978,Z4792⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5095,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1403,Z6262,Z1403,Z1403⟩,⟨Z2230,(R (R Z7294 u19 19) u77 77),Z2230,Z2230⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z359,Z5263,Z359,Z359⟩,⟨(R u32 Z1582 32),Z6602,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2387 112),(R (R Z7578 u19 19) u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3533⟩,⟨⟨Z634,Z5624,Z634,Z634⟩,⟨(R Z1865 u116 116),(R Z6792 u77 77),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u52 Z2648 52),(R Z7771 u35 35),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3861⟩,⟨⟨Z1021,Z5870,Z1021,Z1021⟩,⟨(R u48 Z2032 48),(R Z6987 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3026,Z4896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4942,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1148,Z6026,Z1148,Z1148⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7059 u35 35),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R Z3103 u116 116)⟩,⟨⟨Z263,Z5143,Z263,Z263⟩,⟨(R u96 Z1452 96),(R (R Z6344 u59 59) u77 77),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2273 112),(R (R (R Z7366 u35 35) u55 55) u119 119),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3335⟩,⟨⟨(R u10 (R Z483 u9 9) 10),Z5368,(R u10 (R Z483 u9 9) 10),(R u10 (R Z483 u9 9) 10)⟩,⟨(R u96 Z1648 96),(R (R (R Z6694 u55 55) u59 59) u119 119),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2437 112),(R (R (R Z7614 u19 19) u55 55) u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3635⟩,⟨⟨Z740,Z5727,Z740,Z740⟩,⟨Z1919,(R Z6851 u35 35),Z1919,Z1919⟩,⟨Z2777,(R (R (R Z7813 u55 55) u59 59) u119 119),Z2777,Z2777⟩,Z4100⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5007,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u32 Z1219 32),Z6084,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2144,(R Z7120 u89 89),Z2144,Z2144⟩,Z3153⟩,⟨⟨Z299,Z5185,Z299,Z299⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R Z6502 u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2314,(R (R Z7418 u19 19) u77 77),Z2314,Z2314⟩,Z3397⟩,⟨⟨Z539,Z5459,Z539,Z539⟩,⟨Z1723,(R (R Z6727 u55 55) u119 119),Z1723,Z1723⟩,⟨(R u112 Z2478 112),(R (R (R (R Z7701 u35 35) u55 55) u89 89) u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3701⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5785,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1957,(R (R Z6878 u55 55) u119 119),Z1957,Z1957⟩,(R u113 Z2927 113),Z4755⟩⟩,⟨⟨⟨Z163,Z5067,Z163,Z163⟩,⟨Z1307,Z6132,Z1307,Z1307⟩,⟨(R Z2187 u74 74),(R (R Z7148 u55 55) u119 119),(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3208⟩,⟨⟨Z340,Z5236,Z340,Z340⟩,⟨(R u96 Z1556 96),Z6560,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2351 48),(R (R Z7460 u35 35) u77 77),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3452⟩,⟨⟨Z590,Z5541,Z590,Z590⟩,⟨(R Z1812 u115 115),(R Z6768 u89 89),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u113 (R u82 Z2555 82) 113),(R (R (R Z7737 u35 35) u55 55) u119 119),(R u113 (R u82 Z2555 82) 113),(R u113 (R u82 Z2555 82) 113)⟩,Z3823⟩,⟨⟨(R u82 (R Z934 u81 81) 82),Z5849,(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨Z1977,(R (R Z6935 u77 77) u89 89),Z1977,Z1977⟩,Z2985,Z4812⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5104,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1408 u89 89),Z6290,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2235,(R (R (R Z7303 u55 55) u77 77) u119 119),Z2235,Z2235⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z379,Z5267,Z379,Z379⟩,⟨(R u96 Z1602 96),(R (R Z6614 u55 55) u119 119),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2403 48),(R (R (R Z7586 u19 19) u59 59) u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3559⟩,⟨⟨(R Z644 u9 9),Z5646,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R Z1869 u116 116),(R Z6813 u19 19),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R Z2731 u85 85) u119 119),(R (R (R Z7778 u35 35) u55 55) u119 119),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,Z3868⟩,⟨⟨(R Z1040 u116 116),Z5951,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u48 Z2044 48),Z6993,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3032,Z4903⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z4957,(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨Z1191,Z6040,Z1191,Z1191⟩,⟨Z2113,(R (R Z7069 u19 19) u77 77),Z2113,Z2113⟩,Z3109⟩,⟨⟨Z272,Z5147,Z272,Z272⟩,⟨Z1466,(R Z6418 u19 19),Z1466,Z1466⟩,⟨(R u112 Z2280 112),Z7378,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3351⟩,⟨⟨Z518,Z5372,Z518,Z518⟩,⟨(R u96 Z1652 96),(R Z6704 u59 59),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2461 48),(R (R Z7625 u19 19) u59 59),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3661⟩,⟨⟨Z767,Z5742,Z767,Z767⟩,⟨Z1924,(R Z6855 u35 35),Z1924,Z1924⟩,⟨Z2782,(R Z7825 u59 59),Z2782,Z2782⟩,Z4172⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5028,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u96 Z1235 96),Z6092,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u10 Z2156 10),(R Z7125 u89 89),(R u10 Z2156 10),(R u10 Z2156 10)⟩,Z3157⟩,⟨⟨Z306,Z5192,Z306,Z306⟩,⟨(R u32 Z1522 32),(R (R (R Z6520 u55 55) u89 89) u119 119),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2327,(R (R Z7434 u77 77) u89 89),Z2327,Z2327⟩,Z3420⟩,⟨⟨Z548,Z5476,Z548,Z548⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z6733 u77 77),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2482 112),(R Z7707 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3716⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5798,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1963,(R Z6886 u77 77),Z1963,Z1963⟩,(R Z2942 u89 89),Z4761⟩⟩,⟨⟨⟨Z181,Z5071,Z181,Z181⟩,⟨(R u82 Z1351 82),Z6150,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2217,(R Z7156 u59 59),Z2217,Z2217⟩,(R Z3234 u59 59)⟩,⟨⟨(R Z347 u67 67),Z5242,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1560 96),(R Z6574 u35 35),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2362 48),(R (R (R Z7470 u55 55) u77 77) u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3465⟩,⟨⟨(R Z614 u74 74),Z5580,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1818,(R Z6777 u59 59),Z1818,Z1818⟩,⟨(R u52 (R u51 Z2633 51) 52),(R (R Z7750 u55 55) u119 119),(R u52 (R u51 Z2633 51) 52),(R u52 (R u51 Z2633 51) 52)⟩,Z3842⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5859,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z2010,(R (R (R Z6942 u55 55) u77 77) u119 119),Z2010,Z2010⟩,Z2990,Z4854⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z5110,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u32 Z1420 32),(R (R Z6308 u77 77) u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2239,(R Z7343 u89 89),Z2239,Z2239⟩,Z3317⟩,⟨⟨Z404,Z5280,Z404,Z404⟩,⟨(R u96 Z1606 96),(R Z6624 u59 59),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2408 48),(R (R Z7595 u19 19) u59 59),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3572⟩,⟨⟨(R u10 Z678 10),Z5673,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6831 u89 89),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2750,(R Z7790 u35 35),Z2750,Z2750⟩,Z3872⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z5966,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R u112 Z2058 112),(R Z7008 u35 35),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3044,Z4911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4981,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1198 u85 85) u119 119),(R Z6052 u19 19),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2125,(R (R (R Z7078 u55 55) u77 77) u119 119),Z2125,Z2125⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨Z289,Z5161,Z289,Z289⟩,⟨(R u21 Z1483 21),(R Z6432 u19 19),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2287 112),(R (R Z7388 u55 55) u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3378⟩,⟨⟨Z529,Z5401,Z529,Z529⟩,⟨(R u96 Z1656 96),Z6715,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2468 48),(R (R Z7630 u19 19) u59 59),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3670⟩,⟨⟨(R Z772 u77 77),Z5746,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1943,(R Z6861 u59 59),Z1943,Z1943⟩,⟨Z2786,(R (R Z7843 u55 55) u119 119),Z2786,Z2786⟩,Z4732⟩⟩,⟨⟨⟨Z148,Z5058,Z148,Z148⟩,⟨(R u96 Z1242 96),Z6100,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2168,Z7136,Z2168,Z2168⟩,Z3180⟩,⟨⟨Z320,Z5213,Z320,Z320⟩,⟨(R u32 Z1532 32),(R Z6534 u35 35),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2342,(R (R (R (R Z7440 u55 55) u77 77) u89 89) u119 119),Z2342,Z2342⟩,Z3432⟩,⟨⟨Z557,Z5499,Z557,Z557⟩,⟨Z1753,(R Z6739 u35 35),Z1753,Z1753⟩,⟨(R u112 Z2487 112),(R (R (R Z7714 u55 55) u89 89) u119 119),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3758⟩,⟨⟨(R u82 Z923 82),Z5810,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1969,Z6894,Z1969,Z1969⟩,Z2962,Z4773⟩⟩,⟨⟨⟨Z187,Z5083,Z187,Z187⟩,⟨(R Z1383 u59 59),Z6166,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨Z2225,(R (R Z7167 u55 55) u119 119),Z2225,Z2225⟩,Z3250⟩,⟨⟨(R Z352 u67 67),Z5259,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1576 32),(R Z6590 u35 35),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2377 112),(R Z7482 u77 77),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3522⟩,⟨⟨Z622,Z5601,Z622,Z622⟩,⟨Z1848,(R Z6786 u77 77),Z1848,Z1848⟩,⟨(R u52 (R u51 Z2638 51) 52),(R (R (R Z7764 u55 55) u59 59) u119 119),(R u52 (R u51 Z2638 51) 52),(R u52 (R u51 Z2638 51) 52)⟩,Z3854⟩,⟨⟨(R (R Z1010 u18 18) u19 19),Z5865,(R (R Z1010 u18 18) u19 19),(R (R Z1010 u18 18) u19 19)⟩,⟨(R Z2024 u119 119),(R Z6966 u19 19),(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z2995,Z4867⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z5122,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u32 Z1431 32),(R Z6320 u77 77),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2248 48),(R Z7348 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3323⟩,⟨⟨(R u10 Z470 10),Z5298,(R u10 Z470 10),(R u10 Z470 10)⟩,⟨(R u32 Z1629 32),(R (R Z6640 u55 55) u119 119),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2429 112),(R (R Z7600 u19 19) u35 35),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3615⟩,⟨⟨(R Z721 u77 77),Z5713,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1899,(R (R Z6837 u59 59) u89 89),Z1899,Z1899⟩,⟨Z2763,(R Z7795 u35 35),Z2763,Z2763⟩,Z3878⟩,⟨⟨(R u21 Z1105 21),Z5990,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u112 Z2067 112),(R Z7020 u59 59),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z3050 u115 115),Z4916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z4929,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u82 Z1139 82),Z6010,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u112 Z2076 112),(R Z7055 u19 19),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3081⟩,⟨⟨Z247,Z5138,Z247,Z247⟩,⟨(R u96 Z1446 96),(R (R (R Z6336 u55 55) u77 77) u119 119),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2260 48),Z7359,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3328⟩,⟨⟨(R u10 Z476 10),Z5309,(R u10 Z476 10),(R u10 Z476 10)⟩,⟨(R u96 Z1645 96),(R (R Z6676 u55 55) u119 119),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2434 112),(R (R (R Z7608 u19 19) u55 55) u119 119),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3620⟩,⟨⟨Z737,Z5722,Z737,Z737⟩,⟨Z1911,Z6847,Z1911,Z1911⟩,⟨Z2774,(R (R Z7808 u55 55) u119 119),Z2774,Z2774⟩,Z3884⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z5003,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u32 Z1210 32),Z6072,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2134,(R (R Z7105 u19 19) u59 59),Z2134,Z2134⟩,Z3145⟩,⟨⟨Z296,Z5178,Z296,Z296⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6446 u19 19),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2310,(R (R (R Z7412 u19 19) u77 77) u89 89),Z2310,Z2310⟩,Z3393⟩,⟨⟨(R Z534 u9 9),Z5417,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6723,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2475 112),(R (R Z7697 u35 35) u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3680⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5751,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1953,(R Z6867 u59 59),Z1953,Z1953⟩,(R Z2892 u116 116),Z4744⟩⟩,⟨⟨⟨Z160,Z5064,Z160,Z160⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6120 u19 19),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2184 u74 74),(R Z7142 u35 35),(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3190⟩,⟨⟨Z329,Z5228,Z329,Z329⟩,⟨(R u96 Z1547 96),(R (R Z6554 u55 55) u119 119),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2347 u77 77),(R (R Z7456 u35 35) u77 77),(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3446⟩,⟨⟨(R Z564 u67 67),Z5506,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1762,Z6747,Z1762,Z1762⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),(R Z7726 u89 89),(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩,Z3763⟩,⟨⟨(R u82 (R Z931 u81 81) 82),Z5837,(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨Z1974,Z6925,Z1974,Z1974⟩,Z2979,Z4799⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5097,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1404,(R (R Z6278 u55 55) u119 119),Z1404,Z1404⟩,⟨Z2231,(R (R Z7296 u77 77) u89 89),Z2231,Z2231⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z372,Z5264,Z372,Z372⟩,⟨(R u96 Z1599 96),Z6604,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2388 112),(R (R (R Z7579 u19 19) u35 35) u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3553⟩,⟨⟨(R Z639 u9 9),Z5634,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1866,(R (R Z6807 u19 19) u89 89),Z1866,Z1866⟩,⟨(R u113 Z2712 113),(R (R (R Z7772 u35 35) u55 55) u119 119),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3863⟩,⟨⟨Z1023,Z5871,Z1023,Z1023⟩,⟨(R u48 Z2038 48),(R (R (R Z6988 u55 55) u89 89) u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3028,Z4897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4945,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 Z1151 21),Z6030,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7060,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R Z3104 u116 116)⟩,⟨⟨Z264,Z5144,Z264,Z264⟩,⟨(R u96 Z1456 96),(R Z6346 u77 77),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2274 112),Z7372,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3337⟩,⟨⟨(R u10 (R Z484 u9 9) 10),Z5369,(R u10 (R Z484 u9 9) 10),(R u10 (R Z484 u9 9) 10)⟩,⟨(R u96 Z1649 96),(R (R (R Z6696 u55 55) u59 59) u119 119),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2456 48),(R Z7615 u19 19),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3637⟩,⟨⟨Z742,Z5731,Z742,Z742⟩,⟨Z1920,(R (R (R Z6852 u35 35) u55 55) u119 119),Z1920,Z1920⟩,⟨Z2778,(R (R Z7814 u55 55) u119 119),Z2778,Z2778⟩,Z4124⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z5011,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u32 Z1221 32),(R (R Z6086 u55 55) u119 119),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u10 Z2145 10),(R Z7121 u89 89),(R u10 Z2145 10),(R u10 Z2145 10)⟩,Z3154⟩,⟨⟨Z300,Z5186,Z300,Z300⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),(R Z6504 u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨Z2315,(R (R (R (R Z7419 u19 19) u55 55) u77 77) u119 119),Z2315,Z2315⟩,Z3399⟩,⟨⟨Z541,Z5460,Z541,Z541⟩,⟨Z1730,Z6728,Z1730,Z1730⟩,⟨(R u112 Z2479 112),(R (R Z7702 u35 35) u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3703⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5788,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1958,(R (R (R Z6879 u55 55) u59 59) u119 119),Z1958,Z1958⟩,(R u113 Z2930 113),Z4757⟩⟩,⟨⟨⟨Z164,Z5068,Z164,Z164⟩,⟨(R u10 Z1317 10),(R Z6134 u35 35),(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨(R Z2188 u74 74),Z7153,(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3210⟩,⟨⟨Z341,Z5237,Z341,Z341⟩,⟨(R u96 Z1557 96),(R Z6564 u59 59),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2352 48),(R Z7463 u77 77),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3456⟩,⟨⟨Z600,Z5543,Z600,Z600⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6770 u35 35),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u113 Z2556 113),(R Z7740 u35 35),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3826⟩,⟨⟨Z967,Z5850,Z967,Z967⟩,⟨(R Z1999 u35 35),(R Z6936 u77 77),(R Z1999 u35 35),(R Z1999 u35 35)⟩,Z2986,Z4816⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z5105,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R Z1409 u89 89),(R (R Z6298 u19 19) u77 77),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2236,(R Z7322 u19 19),Z2236,Z2236⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z380,Z5269,Z380,Z380⟩,⟨(R u96 Z1603 96),(R (R Z6616 u55 55) u119 119),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2404 48),(R Z7589 u19 19),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3560⟩,⟨⟨Z671,Z5649,Z671,Z671⟩,⟨(R Z1870 u116 116),(R (R (R Z6814 u19 19) u55 55) u119 119),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2734,(R Z7779 u35 35),Z2734,Z2734⟩,Z3869⟩,⟨⟨(R u21 Z1044 21),Z5954,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u48 Z2045 48),(R (R Z6997 u55 55) u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3035,Z4904⟩⟩⟩,⟨⟨⟨⟨Z35,Z4969,Z35,Z35⟩,⟨(R Z1195 u85 85),(R Z6042 u77 77),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2116,(R (R Z7071 u77 77) u89 89),Z2116,Z2116⟩,Z3115⟩,⟨⟨Z276,Z5152,Z276,Z276⟩,⟨(R u21 Z1474 21),(R Z6420 u19 19),(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u112 Z2281 112),(R (R Z7379 u55 55) u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3352⟩,⟨⟨Z519,Z5375,Z519,Z519⟩,⟨(R u96 Z1653 96),Z6708,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2462 48),(R (R (R Z7627 u19 19) u55 55) u119 119),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3665⟩,⟨⟨Z768,Z5743,Z768,Z768⟩,⟨Z1930,Z6856,Z1930,Z1930⟩,⟨Z2783,(R (R Z7827 u55 55) u119 119),Z2783,Z2783⟩,Z4212⟩⟩,⟨⟨⟨Z141,Z5053,Z141,Z141⟩,⟨(R u96 Z1236 96),(R Z6094 u59 59),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2164,Z7129,Z2164,Z2164⟩,Z3158⟩,⟨⟨Z308,Z5198,Z308,Z308⟩,⟨(R u32 Z1523 32),(R (R Z6528 u59 59) u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2332,(R (R (R Z7435 u35 35) u77 77) u89 89),Z2332,Z2332⟩,Z3424⟩,⟨⟨Z550,Z5478,Z550,Z550⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z6735 u19 19),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2483 112),(R (R (R Z7708 u55 55) u89 89) u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3733⟩,⟨⟨(R u82 Z920 82),Z5799,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1966,Z6891,Z1966,Z1966⟩,Z2946,Z4763⟩⟩,⟨⟨⟨Z184,Z5072,Z184,Z184⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R Z6156 u55 55) u119 119),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2218,Z7157,Z2218,Z2218⟩,(R Z3235 u55 55)⟩,⟨⟨(R Z348 u67 67),Z5247,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1573 32),(R Z6582 u35 35),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2364 48),(R (R (R Z7479 u55 55) u77 77) u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3512⟩,⟨⟨Z616,Z5583,Z616,Z616⟩,⟨(R u52 Z1834 52),Z6778,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 (R u51 Z2634 51) 52),(R (R Z7759 u55 55) u119 119),(R u52 (R u51 Z2634 51) 52),(R u52 (R u51 Z2634 51) 52)⟩,Z3847⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5862,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z2014,(R Z6945 u77 77),Z2014,Z2014⟩,Z2991,Z4858⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5114,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1425 32),(R Z6310 u77 77),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2240,(R (R Z7344 u35 35) u89 89),Z2240,Z2240⟩,Z3318⟩,⟨⟨Z405,Z5281,Z405,Z405⟩,⟨(R u96 Z1607 96),Z6626,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2410 48),(R Z7596 u19 19),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3579⟩,⟨⟨Z695,Z5700,Z695,Z695⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6832 u89 89),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2754,(R (R (R Z7791 u35 35) u55 55) u119 119),Z2754,Z2754⟩,Z3873⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),(R Z5970 u77 77),(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨(R u112 Z2061 112),(R (R Z7012 u55 55) u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z3046 u115 115),Z4912⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z4984,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R Z1199 u119 119),(R Z6058 u89 89),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2128,(R (R Z7096 u19 19) u89 89),Z2128,Z2128⟩,Z3132⟩,⟨⟨Z292,Z5163,Z292,Z292⟩,⟨(R u21 Z1484 21),(R (R (R Z6434 u19 19) u55 55) u119 119),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2295,Z7389,Z2295,Z2295⟩,Z3380⟩,⟨⟨Z530,Z5410,Z530,Z530⟩,⟨(R u96 Z1657 96),(R Z6716 u77 77),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2471 48),(R (R Z7688 u35 35) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3672⟩,⟨⟨(R Z773 u77 77),Z5747,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1945,Z6862,Z1945,Z1945⟩,⟨(R Z2864 u55 55),(R (R (R Z7844 u55 55) u59 59) u119 119),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z4733⟩⟩,⟨⟨⟨Z150,Z5060,Z150,Z150⟩,⟨(R u96 Z1244 96),Z6106,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2170,(R Z7137 u35 35),Z2170,Z2170⟩,Z3181⟩,⟨⟨Z321,Z5217,Z321,Z321⟩,⟨(R u32 Z1533 32),(R Z6536 u35 35),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2343 u77 77),(R (R (R Z7442 u59 59) u77 77) u89 89),(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3433⟩,⟨⟨(R Z559 u67 67),Z5501,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1757,Z6741,Z1757,Z1757⟩,⟨(R u113 Z2507 113),(R Z7715 u89 89),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3759⟩,⟨⟨(R u82 Z924 82),Z5813,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1970,(R (R Z6897 u55 55) u119 119),Z1970,Z1970⟩,Z2965,Z4774⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5087,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R (R Z1385 u19 19) u59 59),Z6168,(R (R Z1385 u19 19) u59 59),(R (R Z1385 u19 19) u59 59)⟩,⟨Z2226,(R (R (R Z7168 u55 55) u59 59) u119 119),Z2226,Z2226⟩,(R Z3261 u119 119)⟩,⟨⟨Z353,Z5260,Z353,Z353⟩,⟨(R u32 Z1578 32),(R (R Z6594 u35 35) u59 59),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2378 112),(R (R (R Z7483 u55 55) u77 77) u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3524⟩,⟨⟨Z628,Z5603,Z628,Z628⟩,⟨Z1853,(R Z6788 u77 77),Z1853,Z1853⟩,⟨(R u52 Z2645 52),(R (R Z7765 u55 55) u119 119),(R u52 Z2645 52),(R u52 Z2645 52)⟩,Z3858⟩,⟨⟨(R u82 Z1016 82),Z5866,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z2025,(R (R (R Z6967 u19 19) u55 55) u119 119),Z2025,Z2025⟩,Z2996,Z4868⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5126,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1432 32),(R Z6322 u77 77),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2249 48),(R (R (R Z7349 u55 55) u89 89) u119 119),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3324⟩,⟨⟨(R u10 Z471 10),Z5303,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u32 Z1633 32),Z6644,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2430 112),(R (R (R (R Z7601 u19 19) u35 35) u55 55) u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3616⟩,⟨⟨(R Z723 u74 74),Z5714,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1901,Z6840,Z1901,Z1901⟩,⟨Z2764,(R (R Z7796 u35 35) u59 59),Z2764,Z2764⟩,Z3879⟩,⟨⟨(R Z1121 u18 18),(R Z5994 u35 35),(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨(R u112 Z2070 112),Z7021,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z3051 u115 115),Z4923⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25520 ok25520)
