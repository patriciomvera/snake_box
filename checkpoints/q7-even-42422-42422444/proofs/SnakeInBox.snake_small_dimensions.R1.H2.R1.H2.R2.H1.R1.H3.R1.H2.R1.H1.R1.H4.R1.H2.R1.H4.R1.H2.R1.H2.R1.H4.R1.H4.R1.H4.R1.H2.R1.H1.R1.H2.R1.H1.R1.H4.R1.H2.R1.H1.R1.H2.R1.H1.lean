import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s38528 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457359) (lf 57349) (lf 57349)) (node (lf 1062952877965025444) (lf 1144027565989544014) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 100344827939109294114947140) (lf 88521021767706) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676901) (lf 9224281846451064619030) (lf 15906676901) (lf 15906676901))) (node (node (lf 1206988891270283268) (lf 3539327) (lf 1206988891270283268) (lf 1206988891270283268)) (node (lf 34638307680295) (lf 6346382606463792283672) (lf 34638307680295) (lf 34638307680295)) (node (lf 185823505596499) (lf 639585916427550728) (lf 185823505596499) (lf 185823505596499)) (node (lf 68727597867061) (lf 1125984577426210842) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 118209782161559) (lf 837759151492251678) (lf 118209782161559) (lf 118209782161559)) (node (lf 8389107757) (lf 8043735265026314502172) (lf 8389107757) (lf 8389107757)) (node (lf 8120901717) (lf 74774710435848) (lf 8120901717) (lf 8120901717)) (node (lf 139105067245757) (lf 108859033698342) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8191210140627843104918) (lf 1144009973803499566) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747322053) (lf 8043618184630142189620) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832804045) (lf 8707773007988211138574) (lf 14832804045) (lf 14832804045)) (node (lf 3277083) (lf 9002920942854914785348) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074084997) (lf 3375457) (lf 11074084997) (lf 11074084997)) (node (lf 12752126127) (lf 1135026963804553306) (lf 12752126127) (lf 12752126127)) (node (lf 43435743043599) (lf 10805428262) (lf 43435743043599) (lf 43435743043599)) (node (lf 136355549839528) (lf 738675008666370074) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 9961593105863934074886) (lf 1080953530431176720) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 3825655861) (lf 7527109335172172431384) (lf 3825655861) (lf 3825655861)) (node (lf 119311307530437) (lf 7748308125674411048968) (lf 119311307530437) (lf 119311307530437)) (node (lf 69827109511223) (lf 7453367401470543560740) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12416393353) (lf 1144003926154002462) (lf 12416393353) (lf 12416393353)) (node (lf 8523341883) (lf 8855220868584682405918) (lf 8523341883) (lf 8523341883)) (node (lf 1794139) (lf 6051225688587089690638) (lf 1794139) (lf 1794139)) (node (lf 1153061709118423230) (lf 1099008059235991590) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 29140078338053) (lf 927841589735833654) (lf 29140078338053) (lf 29140078338053)) (node (lf 963883583378350274) (lf 738678858701897736) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 6375989279) (lf 7453178242589612261398) (lf 6375989279) (lf 6375989279)) (node (lf 3260709) (lf 909835983762571334) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13745036271623) (lf 3506545) (lf 13745036271623) (lf 13745036271623)) (node (lf 11879702697) (lf 6420169578360718196752) (lf 11879702697) (lf 11879702697)) (node (lf 8191291231262545068174) (lf 137449758998578) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127639757) (lf 945840589646479386) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 97316511015049) (lf 927831143637172248) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416524441) (lf 9150296715071022415900) (lf 12416524441) (lf 12416524441)) (node (lf 48934106488855) (lf 891787497707978760) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056315) (lf 8707809048879858073636) (lf 2056315) (lf 2056315))) (node (node (lf 981886983952629915) (lf 1144006675268616232) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325151) (lf 9371783745845017919518) (lf 17114325151) (lf 17114325151)) (node (lf 138003542139035) (lf 738668412133474318) (lf 138003542139035) (lf 138003542139035)) (node (lf 3293443) (lf 909835981346619442) (lf 3293443) (lf 3293443))) (node (node (lf 3154436103) (lf 1080966176089964602) (lf 3154436103) (lf 3154436103)) (node (lf 14564270279) (lf 78073983025166) (lf 14564270279) (lf 14564270279)) (node (lf 761889) (lf 909809593067290646) (lf 761889) (lf 761889)) (node (lf 3162419) (lf 945866980341727306) (lf 3162419) (lf 3162419)))) (node (node (node (lf 900812294115631236) (lf 3277179) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 33538661834789) (lf 7600833256674315042832) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027448525) (lf 945866983227408458) (lf 14027448525) (lf 14027448525)) (node (lf 69826438094895) (lf 8707773014585280905242) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 116560313417880) (lf 918823944650850332) (lf 116560313417880) (lf 116560313417880)) (node (lf 138001528610971) (lf 8043591149838238384156) (lf 138001528610971) (lf 138001528610971)) (node (lf 122609976631495) (lf 882780301137838088) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372081034555501002938) (lf 115454224252966) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 52231030431771) (lf 1135001675037114412) (lf 52231030431771) (lf 52231030431771)) (node (lf 1450145) (lf 7527055302971760164908) (lf 1450145) (lf 1450145)) (node (lf 9224371956382669815962) (lf 78073244827662) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3375377) (lf 1126015363751493682) (lf 3375377) (lf 3375377))) (node (node (lf 163831125229612) (lf 1144024267454660680) (lf 163831125229612) (lf 163831125229612)) (node (lf 120410416455883) (lf 909815645481811990) (lf 120410416455883) (lf 120410416455883)) (node (lf 9445732885817342951584) (lf 7748515298953851863062) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3522881) (lf 9224471044914414518380) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3293523) (lf 1597573) (lf 1597573)) (node (lf 1062952877965025444) (lf 1080980469741125716) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 130305886871749) (lf 882795697723179044) (lf 130305886871749) (lf 130305886871749)) (node (lf 974959) (lf 1062931983351250966) (lf 974959) (lf 974959))) (node (node (lf 1171471) (lf 756694357259911184) (lf 1171471) (lf 1171471)) (node (lf 65424633258007) (lf 6420178589958019465240) (lf 65424633258007) (lf 65424633258007)) (node (lf 981902380739748034) (lf 7453124191697502322696) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1675405039931916340) (lf 945846087204519972) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 117659959230615) (lf 918823944785068062) (lf 117659959230615) (lf 117659959230615)) (node (lf 12685107357) (lf 9150566931048665137180) (lf 12685107357) (lf 12685107357)) (node (lf 8120901657) (lf 1125974681821560840) (lf 8120901657) (lf 8120901657)) (node (lf 9445872513899808129212) (lf 945866977925742630) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 270367) (lf 918833290969448500) (lf 270367) (lf 270367)) (node (lf 7822338331541218279556) (lf 8043735281518988918842) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14832738461) (lf 9224281842053018107918) (lf 14832738461) (lf 14832738461)) (node (lf 3391773) (lf 945863681806843972) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221798021) (lf 3490145) (lf 13221798021) (lf 13221798021)) (node (lf 1450033) (lf 1144046257687216240) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929465414) (lf 7919157281) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726091) (lf 84665751093274) (lf 15906726091) (lf 15906726091))) (node (node (lf 113810124972175) (lf 734173610880778264) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825639465) (lf 8043744270026546003992) (lf 3825639465) (lf 3825639465)) (node (lf 14832804051) (lf 675614718815289352) (lf 14832804051) (lf 14832804051)) (node (lf 69826975031351) (lf 882795694837497892) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 32437673631771) (lf 810740302842593320) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228243487) (lf 8043591150937750011934) (lf 4228243487) (lf 4228243487)) (node (lf 52232909905995) (lf 7748326143371455447054) (lf 52232909905995) (lf 52232909905995)) (node (lf 1056889) (lf 137447141654566) (lf 1056889) (lf 1056889))) (node (node (lf 1315079681447600132) (lf 981884785264377910) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1646665) (lf 891801246032773128) (lf 1646665) (lf 1646665)) (node (lf 17114587355) (lf 738672804811276310) (lf 17114587355) (lf 17114587355)) (node (lf 3309863) (lf 945864780781600838) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13745036271621) (lf 3342709) (lf 13745036271621) (lf 13745036271621)) (node (lf 11879686289) (lf 7895909104260166680592) (lf 11879686289) (lf 11879686289)) (node (lf 999912930287337614) (lf 1062957275004371012) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104127393965) (lf 84670314594330) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 792721505079378056) (lf 1080953530968047640) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1531963) (lf 8043537106642709839900) (lf 1531963) (lf 1531963)) (node (lf 65426781003847) (lf 1098953083654029320) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827243499579) (lf 9224317882944665042980) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 4093878299) (lf 837764099630121004) (lf 4093878299) (lf 4093878299)) (node (lf 466993) (lf 8855355976573503766558) (lf 466993) (lf 466993)) (node (lf 138003676356811) (lf 909805195020779534) (lf 138003676356811) (lf 138003676356811)) (node (lf 3449251) (lf 1098987168514752562) (lf 3449251) (lf 3449251))) (node (node (lf 26940786663461) (lf 918844286085726280) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455598217) (lf 945844441963970574) (lf 114912455598217) (lf 114912455598217)) (node (lf 106390194915959185433296928) (lf 1098960780235423766) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3326259) (lf 9224434997425697816650) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13624270987) (lf 3391869) (lf 13624270987) (lf 13624270987)) (node (lf 64325524299813) (lf 9371720687753653223440) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027432137) (lf 111061479899210) (lf 14027432137) (lf 14027432137)) (node (lf 13577380161132323012656) (lf 9224281848650087874586) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 17044108140551) (lf 981874339434151964) (lf 17044108140551) (lf 17044108140551)) (node (lf 1126004373065261210) (lf 7527109337371195686940) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 999917878962176198) (lf 7453376393276635529224) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 2072701) (lf 7919255590) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572614550798350) (lf 878301994572759086) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1663171) (lf 8043681230626878980140) (lf 1663171) (lf 1663171)) (node (lf 8389369947) (lf 882783599672721422) (lf 8389369947) (lf 8389369947)) (node (lf 3490065) (lf 137447141654578) (lf 3490065) (lf 3490065))) (node (node (lf 1417261) (lf 981896879892283468) (lf 1417261) (lf 1417261)) (node (lf 8043708269824413548682) (lf 82472030093334) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1990891) (lf 9224254824853300346902) (lf 1990891) (lf 1990891)) (lf 3293509)))) (node (node (node (node (lf 1089541) (lf 3539285) (lf 1089541) (lf 1089541)) (node (lf 7449485359) (lf 981902377450422358) (lf 7449485359) (lf 7449485359)) (node (lf 990906280989769924) (lf 90167872618529) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 974887) (lf 1098960780370280470) (lf 974887) (lf 974887))) (node (node (lf 43432789811215) (lf 819744752043212816) (lf 43432789811215) (lf 43432789811215)) (node (lf 93696104730989123407757334) (lf 8043492068447412797464) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1744981) (lf 639585921796259848) (lf 1744981) (lf 1744981)) (node (lf 136905641074869) (lf 1125990074983694372) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10330573028833030774806) (lf 963859941058854942) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 16980091061) (lf 8043537107742221467678) (lf 16980091061) (lf 16980091061)) (node (lf 14564384921) (lf 675618012786769934) (lf 14564384921) (lf 14564384921)) (node (lf 69826975227999) (lf 111058593857574) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1319071) (lf 981883685752750132) (lf 1319071) (lf 1319071)) (node (lf 1630279) (lf 9371927876426256826426) (lf 1630279) (lf 1630279)) (node (lf 6376087639) (lf 1062927584767868942) (lf 6376087639) (lf 6376087639)) (node (lf 3359007) (lf 9224434994127162933316) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3244397) (lf 4764803079) (lf 4764803079)) (node (lf 7583703087) (lf 5756068777307456864272) (lf 7583703087) (lf 7583703087)) (node (lf 114912858300615) (lf 107762944606258) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727060930605) (lf 945840589646381082) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 927828394321764490) (lf 783715955561054232) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8120639513) (lf 6641539521041959993372) (lf 8120639513) (lf 8120639513)) (node (lf 14564368581) (lf 9224065665972369047560) (lf 14564368581) (lf 14564368581)) (node (lf 13872528070710259515448) (lf 891802894092255268) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1270064576834273307) (lf 918826693899681832) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12819325103) (lf 7379535385880762466334) (lf 12819325103) (lf 12819325103)) (node (lf 67626072629275) (lf 738668406764765198) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105593) (lf 891820483057057842) (lf 2105593) (lf 2105593))) (node (node (lf 8412526037914533249156) (lf 1144014371850010678) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12101460473106039095304) (lf 74775448633352) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 14967038111) (lf 7748371183765775745046) (lf 14967038111) (lf 14967038111)) (node (lf 3522857) (lf 1062958371630317638) (lf 3522857) (lf 3522857)))) (node (node (node (lf 40134926082057) (lf 3424633) (lf 40134926082057) (lf 40134926082057)) (node (lf 16174686353) (lf 6715326490739862650896) (lf 16174686353) (lf 16174686353)) (node (lf 7583965263) (lf 107760058925089) (lf 7583965263) (lf 7583965263)) (node (lf 9298226494919463764140) (lf 8707745992987516633114) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 936845490254913672) (lf 756694358065217564) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 4228341811) (lf 7895981168451274506268) (lf 4228341811) (lf 4228341811)) (node (lf 65427317907479) (lf 891787497708077064) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204713140459) (lf 90167873224740) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 14832345243) (lf 927836092177694764) (lf 14832345243) (lf 14832345243)) (node (lf 1564857) (lf 8043744273325080887326) (lf 1564857) (lf 1564857)) (node (lf 120410684874907) (lf 1098956382188912654) (lf 120410684874907) (lf 120410684874907)) (node (lf 3383707) (lf 1062960569982206002) (lf 3383707) (lf 3383707))) (node (node (lf 10920724719606218129416) (lf 954873085252239432) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14027399305) (lf 1098956383061966862) (lf 14027399305) (lf 14027399305)) (node (lf 2105567) (lf 891795194289471510) (lf 2105567) (lf 2105567)) (node (lf 3424567) (lf 9224471026222716846154) (lf 3424567) (lf 3424567)))) (node (node (node (lf 5167521797) (lf 3506557) (lf 5167521797) (lf 5167521797)) (node (lf 12685058213) (lf 7527109330774125920272) (lf 12685058213) (lf 12685058213)) (node (lf 14027399313) (lf 1126015366369067090) (lf 14027399313) (lf 14027399313)) (node (lf 16174948529) (lf 9224317877447106904090) (lf 16174948529) (lf 16174948529))) (node (node (lf 30238650327047) (lf 1134996726765027356) (lf 30238650327047) (lf 30238650327047)) (node (lf 4094124085) (lf 9150422815860589019164) (lf 4094124085) (lf 4094124085)) (node (lf 999917878962077846) (lf 9224263824355973709832) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 68727329366077) (lf 945863679390810150) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 122606218076311) (lf 927837191689322542) (lf 122606218076311) (lf 122606218076311)) (node (lf 42336097181701) (lf 9298140892434703007788) (lf 42336097181701) (lf 42336097181701)) (node (lf 6241820701) (lf 7453376396575170412558) (lf 6241820701) (lf 6241820701)) (node (lf 3326231) (lf 7453376426261984362564) (lf 3326231) (lf 3326231))) (node (node (lf 368677) (lf 1144026466477916236) (lf 368677) (lf 368677)) (node (lf 1679437) (lf 882794047985975322) (lf 1679437) (lf 1679437)) (node (lf 1597603) (lf 891795196973989910) (lf 1597603) (lf 1597603)) (lf 3539273)))) (node (node (node (node (lf 303109) (lf 3391835) (lf 303109) (lf 303109)) (node (lf 7449468943) (lf 1135024766928781398) (lf 7449468943) (lf 7449468943)) (node (lf 1062970472298815684) (lf 108860308766758) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 16712081577) (lf 7231862351899992031258) (lf 16712081577) (lf 16712081577))) (node (node (lf 43433863536647) (lf 927831143100301328) (lf 43433863536647) (lf 43433863536647)) (node (lf 12349530262) (lf 7600842268271616311320) (lf 12349530262) (lf 12349530262)) (node (lf 64327135158341) (lf 675614713446580232) (lf 64327135158341) (lf 64327135158341)) (node (lf 9150688575524852891828) (lf 1062939679261081636) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12416393367) (lf 1080953531370700830) (lf 12416393367) (lf 12416393367)) (node (lf 1564735) (lf 9371720695450234617886) (lf 1564735) (lf 1564735)) (node (lf 16711885001) (lf 7748308128972945932302) (lf 16711885001) (lf 16711885001)) (node (lf 115457138711701987074490430) (lf 1098993765584617510) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1351843) (lf 1144013272338382900) (lf 1351843) (lf 1351843)) (node (lf 5839118407) (lf 88521021857818) (lf 5839118407) (lf 5839118407)) (node (lf 6376054863) (lf 1098956382323769358) (lf 6376054863) (lf 6376054863)) (node (lf 3490079) (lf 9224471022924181962820) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617434119) (lf 3408241) (lf 2617434119) (lf 2617434119)) (node (lf 3288670225) (lf 7526956208386795044880) (lf 3288670225) (lf 3288670225)) (node (lf 113813078204559) (lf 129753177489458) (lf 113813078204559) (lf 113813078204559)) (node (lf 1639378441600868396) (lf 1125984577425555482) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 1187857) (lf 837759151089598488) (lf 1187857) (lf 1187857)) (node (lf 16711622839) (lf 7600770212876601507868) (lf 16711622839) (lf 16711622839)) (node (lf 16443416773) (lf 738665113061720072) (lf 16443416773) (lf 16443416773)) (node (lf 16712114393) (lf 909817292064899108) (lf 16712114393) (lf 16712114393))) (node (node (lf 120409073885339) (lf 981877088682983464) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819292319) (lf 8043618172535514284062) (lf 12819292319) (lf 12819292319)) (node (lf 138003542139091) (lf 7453223274187839537166) (lf 138003542139091) (lf 138003542139091)) (node (lf 3195139) (lf 107759522054194) (lf 3195139) (lf 3195139))) (node (node (lf 30239321546759) (lf 954865386523361338) (lf 30239321546759) (lf 30239321546759)) (node (lf 13490512069) (lf 693632416597884942) (lf 13490512069) (lf 13490512069)) (node (lf 9371950412022486253726) (lf 9224110709665224228886) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3309867) (lf 9224471024023693590598) (lf 3309867) (lf 3309867)))) (node (node (node (lf 110512261177481) (lf 3539321) (lf 110512261177481) (lf 110512261177481)) (node (lf 168229171789875) (lf 9371657637358869921808) (lf 168229171789875) (lf 168229171789875)) (node (lf 5436448785) (lf 945864784204152902) (lf 5436448785) (lf 5436448785)) (node (lf 69826572574767) (lf 7453376403172240179226) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14295670937) (lf 819744752848519196) (lf 14295670937) (lf 14295670937)) (node (lf 8254873651) (lf 6862972507520915324956) (lf 8254873651) (lf 8254873651)) (node (lf 103367511432038939215052822) (lf 74774709944328) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204578660539) (lf 1125990074984349732) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 17044242358287) (lf 963877534184423468) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548465) (lf 9371927861033094037534) (lf 1548465) (lf 1548465)) (node (lf 8191345281055680184474) (lf 909805195020877838) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3326221) (lf 1126010965704917042) (lf 3326221) (lf 3326221))) (node (node (lf 11879653513) (lf 1080973872671359048) (lf 11879653513) (lf 11879653513)) (node (lf 50033081294923) (lf 88520752775190) (lf 50033081294923) (lf 50033081294923)) (node (lf 1810593) (lf 82470754467862) (lf 1810593) (lf 1810593)) (node (lf 3408193) (lf 1126015363751723090) (lf 3408193) (lf 3408193)))) (node (node (node (lf 3020136453) (lf 3408255) (lf 3020136453) (lf 3020136453)) (node (lf 1499191) (lf 7896125277042280857616) (lf 1499191) (lf 1499191)) (node (lf 50033618231379) (lf 134149076598900) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315731) (lf 84670315085850) (lf 16846315731) (lf 16846315731))) (node (node (lf 10256777044238889312262) (lf 878296495940796446) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 4094074925) (lf 7600977378459460927516) (lf 4094074925) (lf 4094074925)) (node (lf 5973401673) (lf 945830695921139720) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792889672121417788) (lf 107760058925094) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 105014031999119) (lf 981880387217866798) (lf 105014031999119) (lf 105014031999119)) (node (lf 11953868503918762827780) (lf 7896044228741662457902) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 14832853205) (lf 9002902898769591320590) (lf 14832853205) (lf 14832853205)) (node (lf 3473689) (lf 891820486278299716) (lf 3473689) (lf 3473689))) (node (node (lf 7315234853) (lf 1080977171206242382) (lf 7315234853) (lf 7315234853)) (node (lf 7315497035) (lf 1157540563290570778) (lf 7315497035) (lf 7315497035)) (node (lf 1876165) (lf 8707773012386257649686) (lf 1876165) (lf 1876165)) (lf 3293515))))) (node (node (node (node (node (lf 17314136068) (lf 3162451) (lf 17314136068) (lf 17314136068)) (node (lf 129754184655012) (lf 963886879429279828) (lf 129754184655012) (lf 129754184655012)) (node (lf 114912724082885) (lf 1125988427864424474) (lf 114912724082885) (lf 114912724082885)) (node (lf 16443547845) (lf 945838392502534166) (lf 16443547845) (lf 16443547845))) (node (node (lf 1207006483456327684) (lf 734170311808974864) (lf 1207006483456327684) (lf 1207006483456327684)) (node (lf 34638307680279) (lf 6862891440528599253016) (lf 34638307680279) (lf 34638307680279)) (node (lf 120410953392339) (lf 639585917232857096) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528305913909) (lf 882795691481808932) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 118209782210711) (lf 878304192522305566) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107741) (lf 9298113862040845713436) (lf 8389107741) (lf 8389107741)) (node (lf 5973385241) (lf 1125974681821495304) (lf 5973385241) (lf 5973385241)) (node (lf 139104664527069) (lf 1098987168514752550) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8191210140627843104910) (lf 819754099167117364) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 112713432342661) (lf 9371783759039157452854) (lf 112713432342661) (lf 112713432342661)) (node (lf 16980353237) (lf 909805197436993550) (lf 16980353237) (lf 16980353237)) (node (lf 3293467) (lf 909834884787814468) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221568645) (lf 3408225) (lf 13221568645) (lf 13221568645)) (node (lf 11812593806) (lf 1144034163059310682) (lf 11812593806) (lf 11812593806)) (node (lf 52232104534031) (lf 8657944614) (lf 52232104534031) (lf 52232104534031)) (node (lf 131956697792680) (lf 9002749782979330211866) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 9961593105864873598982) (lf 1116982327450206224) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 3825655849) (lf 7822257240352062128152) (lf 3825655849) (lf 3825655849)) (node (lf 14564368595) (lf 8707538817509052563464) (lf 14564368595) (lf 14564368595)) (node (lf 66528440148023) (lf 7748515306650433257508) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14563877001) (lf 774711505823563816) (lf 14563877001) (lf 14563877001)) (node (lf 4228309039) (lf 6715425577628246376478) (lf 4228309039) (lf 4228309039)) (node (lf 51133398278171) (lf 693632410490978318) (lf 51133398278171) (lf 51133398278171)) (node (lf 140754602934462) (lf 129750291808294) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 1315079681447624741) (lf 927848737836482614) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 113263121064130) (lf 88519813152776) (lf 113263121064130) (lf 113263121064130)) (node (lf 8523603999) (lf 7748326147769501958166) (lf 8523603999) (lf 8523603999)) (node (lf 3309861) (lf 9002920943954426413126) (lf 3309861) (lf 3309861)))) (node (node (node (lf 22541129293831) (lf 3539313) (lf 22541129293831) (lf 22541129293831)) (node (lf 11879702673) (lf 6715317483540607893520) (lf 11879702673) (lf 11879702673)) (node (lf 936862535504150670) (lf 891820489163980868) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 139104396091597) (lf 1062934181702942746) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 114908697059465) (lf 954852741401444376) (lf 114908697059465) (lf 114908697059465)) (node (lf 16711622825) (lf 9297870667660967264284) (lf 16711622825) (lf 16711622825)) (node (lf 65426915254295) (lf 945830694041731080) (lf 65426915254295) (lf 65426915254295)) (node (lf 69827377979483) (lf 945846089083928612) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 981886983818403978) (lf 783720904101576748) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 9371806279240076607646) (lf 8043681222930297585694) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 122610245066955) (lf 78068681326606) (lf 122610245066955) (lf 122610245066955)) (node (lf 3318163) (lf 945864778902454322) (lf 3318163) (lf 3318163))) (node (node (lf 3691307015) (lf 1116994973108994106) (lf 3691307015) (lf 3691307015)) (node (lf 119310502125705) (lf 882794047180668942) (lf 119310502125705) (lf 119310502125705)) (node (lf 1056857) (lf 945838390623125526) (lf 1056857) (lf 1056857)) (node (lf 3227955) (lf 1062960570116702282) (lf 3227955) (lf 3227955)))) (node (node (node (lf 900812294652502148) (lf 3309947) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 64325524299827) (lf 7895981161854204739600) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027448521) (lf 1062960573539254346) (lf 14027448521) (lf 14027448521)) (node (lf 1974385) (lf 909811794506760218) (lf 1974385) (lf 1974385))) (node (node (lf 116560313385092) (lf 927831143905607708) (lf 116560313385092) (lf 116560313385092)) (node (lf 104466222637210) (lf 7896026204447548293148) (lf 104466222637210) (lf 104466222637210)) (node (lf 122609976631447) (lf 9002893888271801679880) (lf 122609976631447) (lf 122609976631447)) (node (lf 9372081034554964132026) (lf 129749620244518) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 86440483642843358226989070) (lf 1144008874291871788) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 9445588753034933305504) (lf 7379535393577343860780) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1810525) (lf 7305793436785970806798) (lf 1810525) (lf 1810525)) (node (lf 3408145) (lf 1126029657402867762) (lf 3408145) (lf 3408145))) (node (node (lf 19998818348) (lf 927853684363739212) (lf 19998818348) (lf 19998818348)) (node (lf 120410282221707) (lf 88520753266710) (lf 120410282221707) (lf 120410282221707)) (node (lf 1925349) (lf 8707745990788493377558) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 137447141720174) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335435) (lf 3342675) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 1117009266760155220) (lf 1433647) (lf 1433647)) (node (lf 130306960629963) (lf 909817295487451172) (lf 130306960629963) (lf 130306960629963)) (node (lf 909383) (lf 1098960780236013590) (lf 909383) (lf 909383))) (node (node (lf 17043571204103) (lf 774708755769425936) (lf 17043571204103) (lf 17043571204103)) (node (lf 65424633159703) (lf 6641539518842936737816) (lf 65424633159703) (lf 65424633159703)) (node (lf 1089988771796639938) (lf 7748272096877392019464) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 1675407238955171892) (lf 1062939679260983332) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 117659959279767) (lf 927831144039825438) (lf 117659959279767) (lf 117659959279767)) (node (lf 16980091067) (lf 9298140883638609985564) (lf 16980091067) (lf 16980091067)) (node (lf 14564384981) (lf 5682272792713718054926) (lf 14564384981) (lf 14564384981)) (node (lf 9445872510601273245884) (lf 1062960569982205990) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 270365) (lf 927840490224205876) (lf 270365) (lf 270365)) (node (lf 8412634141899923931268) (lf 8855419042361449857082) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16980353181) (lf 945833994456023054) (lf 16980353181) (lf 16980353181)) (node (lf 3440925) (lf 9224317900536851087428) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 1006706695) (lf 1006706695)) (node (lf 3288719405) (lf 1135043456478969976) (lf 3288719405) (lf 3288719405)) (node (lf 100948774286038799349235726) (lf 10805493798) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846250187) (lf 882790193923670042) (lf 16846250187) (lf 16846250187))) (node (node (lf 113811198713999) (lf 756694357796782104) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825639449) (lf 9372062965723380514840) (lf 3825639449) (lf 3825639449)) (node (lf 134704470319301) (lf 693629111956094984) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986667575) (lf 9224254832549881741348) (lf 7986667575) (lf 7986667575))) (node (node (lf 50029859676187) (lf 819747502097350696) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341871) (lf 6863008537417445982238) (lf 8523341871) (lf 8523341871)) (node (lf 67626072694859) (lf 693632415322816526) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056881) (lf 134148338384934) (lf 1056881) (lf 1056881))) (node (node (lf 99517413531813) (lf 1080963977066709046) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933166964805) (lf 909815644542287880) (lf 48933166964805) (lf 48933166964805)) (node (lf 14967070879) (lf 7231862349700968775702) (lf 14967070879) (lf 14967070879)) (node (lf 3424553) (lf 945864781318471750) (lf 3424553) (lf 3424553)))) (node (node (node (lf 22541666230281) (lf 3252619) (lf 22541666230281) (lf 22541666230281)) (node (lf 16174686381) (lf 8043483056850111528976) (lf 16174686381) (lf 16174686381)) (node (lf 1712209) (lf 107762944950340) (lf 1712209) (lf 1712209)) (node (lf 9298240007368016167116) (lf 1125984577425653786) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 936836693155233928) (lf 1116982327987077144) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 67624059232307) (lf 6862963500321660567580) (lf 67624059232307) (lf 67624059232307)) (node (lf 47834326425623) (lf 74774709846024) (lf 47834326425623) (lf 47834326425623)) (node (lf 1702428837122097210) (lf 1062939679395774500) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 6241361947) (lf 900814494413422636) (lf 6241361947) (lf 6241361947)) (node (lf 401441) (lf 7896134291938117009438) (lf 401441) (lf 401441)) (node (lf 122610245001371) (lf 945833992576614414) (lf 122610245001371) (lf 122610245001371)) (node (lf 3482023) (lf 108859570569266) (lf 3482023) (lf 3482023))) (node (node (lf 31338833174565) (lf 918844288233209928) (lf 31338833174565) (lf 31338833174565)) (node (lf 14564270277) (lf 1062938032275816462) (lf 14564270277) (lf 14564270277)) (node (lf 1827037) (lf 82471291240470) (lf 1827037) (lf 1827037)) (node (lf 3391797) (lf 111058594152522) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13624369291) (lf 3416479) (lf 13624369291) (lf 13624369291)) (node (lf 11363716799950966136882) (lf 7527055287578597376016) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16174948557) (lf 1126010968322555978) (lf 16174948557) (lf 16174948557)) (node (lf 13577380161132188794928) (lf 945840591525789722) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 30238650343447) (lf 981891931620196380) (lf 30238650343447) (lf 30238650343447)) (node (lf 137451571470490) (lf 7822257242551085383708) (lf 137451571470490) (lf 137451571470490)) (node (lf 8191327264458147414166) (lf 8707754990291166740488) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727732084845) (lf 137447141163046) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 86441664369572614550765582) (lf 837765199141748782) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1728707) (lf 7600977387255553949740) (lf 1728707) (lf 1728707)) (node (lf 6241869853) (lf 9002893891570336563214) (lf 6241869853) (lf 6241869853)) (node (lf 3522833) (lf 134148338384946) (lf 3522833) (lf 3522833))) (node (node (lf 3288703013) (lf 1080976071694614604) (lf 3288703013) (lf 3288703013)) (node (lf 8634004080183119200394) (lf 88521021112346) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925315) (lf 7453376400973216923670) (lf 1925315) (lf 1925315)) (lf 3342661)))) (node (node (node (node (lf 73733) (lf 3359063) (lf 73733) (lf 73733)) (node (lf 4228243495) (lf 1080981569252753494) (lf 4228243495) (lf 4228243495)) (node (lf 1062963875027697860) (lf 1125990077601628196) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 581671) (lf 1125982378402955286) (lf 581671) (lf 581671))) (node (node (lf 43433863553039) (lf 837759150552727568) (lf 43433863553039) (lf 43433863553039)) (node (lf 104465954168982) (lf 6862963498122637312024) (lf 104465954168982) (lf 104465954168982)) (node (lf 48933972369477) (lf 9224011622776840503304) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104664330421) (lf 882795691481907236) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 84628054252200188107210760) (lf 963877533244899358) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12684992669) (lf 6862963501421172195358) (lf 12684992669) (lf 12684992669)) (node (lf 14564368585) (lf 7231799294908138962958) (lf 14564368585) (lf 14564368585)) (node (lf 115457138711704186634747966) (lf 1126010965704917030) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1319069) (lf 1080962877555081268) (lf 1319069) (lf 1319069)) (node (lf 47834058006599) (lf 9298122893429356281928) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376087631) (lf 1098956382189502478) (lf 6376087631) (lf 6376087631)) (node (lf 3408159) (lf 1098986069003452484) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1543626759) (lf 3309933) (lf 1543626759) (lf 1543626759)) (node (lf 3288703017) (lf 5829855753602429288464) (lf 3288703017) (lf 3288703017)) (node (lf 114912858300559) (lf 108856349179937) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722466349) (lf 84669777625114) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 927837190414786698) (lf 878297595049787416) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12416639157) (lf 6715326497336932417564) (lf 12416639157) (lf 12416639157)) (node (lf 16443449557) (lf 738665108229881864) (lf 16443449557) (lf 16443449557)) (node (lf 113643749955258445950812216) (lf 9224263839749136498724) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1270064576834289691) (lf 927833893154439208) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12819325087) (lf 7527109338470707314718) (lf 12819325087) (lf 12819325087)) (node (lf 104576584825608357357961242) (lf 738668407570071566) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105585) (lf 909834881834975282) (lf 2105585) (lf 2105585))) (node (node (lf 8412526040113556504708) (lf 900822190994817082) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12101460473106039078920) (lf 88519813808136) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 17114587343) (lf 8707601875600417259542) (lf 17114587343) (lf 17114587343)) (node (lf 3162411) (lf 108859570896966) (lf 3162411) (lf 3162411)))) (node (node (node (lf 110510650499205) (lf 3449251) (lf 110510650499205) (lf 110510650499205)) (node (lf 32439284441139) (lf 6862900443329807499280) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465169) (lf 1126007669787672644) (lf 5436465169) (lf 5436465169)) (node (lf 8523751535) (lf 9002893898167406329882) (lf 8523751535) (lf 8523751535))) (node (node (lf 12147990681) (lf 774708756574732316) (lf 12147990681) (lf 12147990681)) (node (lf 4228341787) (lf 8043555121041219354652) (lf 4228341787) (lf 4228341787)) (node (lf 65426780905495) (lf 945830694041829384) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204713140443) (lf 1125990074984284196) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 14832607389) (lf 927848737165393964) (lf 14832607389) (lf 14832607389)) (node (lf 1564849) (lf 8855419026968287068190) (lf 1564849) (lf 1564849)) (node (lf 138003407855771) (lf 78073244729358) (lf 138003407855771) (lf 138003407855771)) (node (lf 3178765) (lf 111058056986674) (lf 3178765) (lf 3178765))) (node (node (lf 11879653541) (lf 963880282359513160) (lf 11879653541) (lf 11879653541)) (node (lf 14564270217) (lf 1125988427059118094) (lf 14564270217) (lf 14564270217)) (node (lf 1826977) (lf 909809593067388950) (lf 1826977) (lf 1826977)) (node (lf 3522871) (lf 1126010965705277514) (lf 3522871) (lf 3522871)))) (node (node (node (lf 3020136465) (lf 3539325) (lf 3020136465) (lf 3020136465)) (node (lf 16443220149) (lf 8043618164838932889616) (lf 16443220149) (lf 16443220149)) (node (lf 16174948497) (lf 1126029660020228204) (lf 16174948497) (lf 16174948497)) (node (lf 1153054011597390000) (lf 9003074042152501477402) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 47832447049751) (lf 1144003926019784732) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094124077) (lf 9297996768450533867548) (lf 4094124077) (lf 4094124077)) (node (lf 999917328870719638) (lf 8707773004689676255240) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 114852675792889672658419804) (lf 1062957271447273510) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 105014032031887) (lf 927848737299611694) (lf 105014032031887) (lf 105014032031887)) (node (lf 46734143692805) (lf 6863008546213539004462) (lf 46734143692805) (lf 46734143692805)) (node (lf 8389369933) (lf 7748524301755060109326) (lf 8389369933) (lf 8389369933)) (node (lf 3375385) (lf 7748524331441874059332) (lf 3375385) (lf 3375385))) (node (node (lf 7315234853) (lf 954876383787122766) (lf 7315234853) (lf 7315234853)) (node (lf 59928820162635) (lf 891801247240732698) (lf 59928820162635) (lf 59928820162635)) (node (lf 1089999767986520226) (lf 891795197510860822) (lf 1089999767986520226) (lf 1089999767986520226)) (lf 3162443)))) (node (node (node (node (lf 565253) (lf 3473755) (lf 565253) (lf 565253)) (node (lf 61026049777679) (lf 1144031964036055126) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695823) (lf 111061479538726) (lf 1695823) (lf 1695823)) (node (lf 16174882985) (lf 7453223280784909303834) (lf 16174882985) (lf 16174882985))) (node (node (lf 43433863667727) (lf 954852740864573456) (lf 43433863667727) (lf 43433863667727)) (node (lf 104465954168982) (lf 6715425574329711493144) (lf 104465954168982) (lf 104465954168982)) (node (lf 12544308438262711230546) (lf 675614714251886600) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9298262528114529304756) (lf 90167335862308) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14563877015) (lf 1116982328389730334) (lf 14563877015) (lf 14563877015)) (node (lf 4228341815) (lf 6715398556030482104350) (lf 4228341815) (lf 4228341815)) (node (lf 14564270233) (lf 675618016813301774) (lf 14564270233) (lf 14564270233)) (node (lf 140204578693311) (lf 115456640434214) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1351717) (lf 837769597188259894) (lf 1351717) (lf 1351717)) (node (lf 47834057990151) (lf 137449759055994) (lf 47834057990151) (lf 47834057990151)) (node (lf 8523604055) (lf 693636808537489430) (lf 8523604055) (lf 8523604055)) (node (lf 3522847) (lf 1126007667170394180) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764917767) (lf 3441009) (lf 4764917767) (lf 4764917767)) (node (lf 7583703081) (lf 7600743184681767469072) (lf 7583703081) (lf 7583703081)) (node (lf 122609439694991) (lf 7919255585) (lf 122609439694991) (lf 122609439694991)) (node (lf 1639371844329504812) (lf 882790193923768346) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 1140973577) (lf 878304192119652376) (lf 1140973577) (lf 1140973577)) (node (lf 12416622761) (lf 7822131141761518780444) (lf 12416622761) (lf 12416622761)) (node (lf 9003002018649834406084) (lf 738665113598590984) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712114361) (lf 9002920925262728740900) (lf 16712114361) (lf 16712114361))) (node (node (lf 120409073901723) (lf 1080956280485314600) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325175) (lf 8855274911780210950174) (lf 17114325175) (lf 17114325175)) (node (lf 121510733439131) (lf 8707601871202370748430) (lf 121510733439131) (lf 121510733439131)) (node (lf 3227907) (lf 1098986069003108402) (lf 3227907) (lf 3227907))) (node (node (lf 3691323431) (lf 963872585778118714) (lf 3691323431) (lf 3691323431)) (node (lf 110514274869385) (lf 738668412871671822) (lf 110514274869385) (lf 110514274869385)) (node (lf 778333) (lf 82466727837718) (lf 778333) (lf 778333)) (node (lf 3326251) (lf 1126008766682021958) (lf 3326251) (lf 3326251)))) (node (node (node (lf 110512261243017) (lf 3187075) (lf 110512261243017) (lf 110512261243017)) (node (lf 168229171806259) (lf 6420241635954756255760) (lf 168229171806259) (lf 168229171806259)) (node (lf 7583965257) (lf 1062958374515998790) (lf 7583965257) (lf 7583965257)) (node (lf 62129856700463) (lf 7748524308352129875994) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14295670941) (lf 837759151358033948) (lf 14295670941) (lf 14295670941)) (node (lf 67623924949019) (lf 7527055294175667142684) (lf 67623924949019) (lf 67623924949019)) (node (lf 119311441748167) (lf 7453367386077380771848) (lf 119311441748167) (lf 119311441748167)) (node (lf 138004481663163) (lf 107756703334438) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 34636696870935) (lf 981879287706239020) (lf 34636696870935) (lf 34636696870935)) (node (lf 1548449) (lf 9298239963929923944478) (lf 1548449) (lf 1548449)) (node (lf 9224371956933029675162) (lf 1062927584633176078) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211535) (lf 115456103563314) (lf 3211535) (lf 3211535))) (node (node (lf 12416524425) (lf 1117002669690388552) (lf 12416524425) (lf 12416524425)) (node (lf 181424653697099) (lf 882794047717539862) (lf 181424653697099) (lf 181424653697099)) (node (lf 1777873) (lf 1098960780235522070) (lf 1777873) (lf 1777873)) (node (lf 3440961) (lf 9224471030620763357266) (lf 3440961) (lf 3440961)))) (node (node (node (lf 5167620101) (lf 3441023) (lf 5167620101) (lf 5167620101)) (node (lf 31339772796967) (lf 7896134284241535614992) (lf 31339772796967) (lf 31339772796967)) (node (lf 1522266157846528083) (lf 137449758998646) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 137455330025682) (lf 1125984577426145306) (lf 137455330025682) (lf 137455330025682))) (node (node (lf 10256777044239291965446) (lf 783715955963707422) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4094074909) (lf 7822338307344378200092) (lf 4094074909) (lf 4094074909)) (node (lf 8120901719) (lf 9224317867551502254088) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792886373586534460) (lf 1126007667169984550) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 122606218043535) (lf 1080959579020197934) (lf 122606218043535) (lf 122606218043535)) (node (lf 1459208065542299652) (lf 9371783754641110941742) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 14832853197) (lf 891790799464349710) (lf 14832853197) (lf 14832853197)) (node (lf 3490073) (lf 9224263857341322543172) (lf 3490073) (lf 3490073))) (node (node (lf 130304007577765) (lf 1117005968225271886) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436448837) (lf 1062938033081122842) (lf 5436448837) (lf 5436448837)) (node (lf 1876133) (lf 909809595483504662) (lf 1876133) (lf 1876133)) (lf 3342667))))) (node (node (node (node (node (lf 1138821) (lf 3227987) (lf 1138821) (lf 1138821)) (node (lf 129754989985965) (lf 963886881576763476) (lf 129754989985965) (lf 129754989985965)) (node (lf 130306155323595) (lf 90170758316068) (lf 130306155323595) (lf 130306155323595)) (node (lf 16443547813) (lf 945838393039405078) (lf 16443547813) (lf 16443547813))) (node (node (lf 1207006484530069508) (lf 734172510832263184) (lf 1207006484530069508) (lf 1207006484530069508)) (node (lf 30239992635415) (lf 7526974227183351070744) (lf 30239992635415) (lf 30239992635415)) (node (lf 133605361377491) (lf 7231763262812585050120) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727329169461) (lf 891802890870767652) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 100066162573463) (lf 900809546275553310) (lf 100066162573463) (lf 100066162573463)) (node (lf 12685107381) (lf 8043744272225569259548) (lf 12685107381) (lf 12685107381)) (node (lf 8120901705) (lf 1098953083788886024) (lf 8120901705) (lf 8120901705)) (node (lf 9445872513900345131228) (lf 108859570569254) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8191210140627843072142) (lf 837768497676632116) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117111747289221) (lf 8043681238323460374586) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832803997) (lf 9002920913168100835342) (lf 14832803997) (lf 14832803997)) (node (lf 3326235) (lf 9224281871739832057924) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1351813) (lf 3440993) (lf 1351813) (lf 1351813)) (node (lf 104465417232526) (lf 1117024659922944112) (lf 104465417232526) (lf 104465417232526)) (node (lf 61028197556239) (lf 17247879206) (lf 61028197556239) (lf 61028197556239)) (node (lf 136354744303784) (lf 738675009203240986) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 113809185431691) (lf 1134996725959720976) (lf 113809185431691) (lf 113809185431691)) (node (lf 3825655833) (lf 7896044216647034552344) (lf 3825655833) (lf 3825655833)) (node (lf 121510330785989) (lf 675614718278418440) (lf 121510330785989) (lf 121510330785989)) (node (lf 8523800663) (lf 8707745998485074772004) (lf 8523800663) (lf 8523800663))) (node (node (lf 7969822190145161576584) (lf 783718705078321192) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228309023) (lf 6862999530218191224862) (lf 4228309023) (lf 4228309023)) (node (lf 51133398212635) (lf 693632411296284686) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056895) (lf 134148204118054) (lf 1056895) (lf 1056895))) (node (node (lf 1315075283132653572) (lf 954863187500105782) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 117661167575234) (lf 88519813251080) (lf 117661167575234) (lf 117661167575234)) (node (lf 14967070935) (lf 693636813906198550) (lf 14967070935) (lf 14967070935)) (node (lf 3326245) (lf 909835984299442246) (lf 3326245) (lf 3326245)))) (node (node (node (lf 22541666164743) (lf 3178869) (lf 22541666164743) (lf 22541666164743)) (node (lf 16174686383) (lf 6862891436130552741904) (lf 16174686383) (lf 16174686383)) (node (lf 999913480378728590) (lf 909834887673495620) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 139104396091565) (lf 84669777723418) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 114910844559503) (lf 963859940656201752) (lf 114910844559503) (lf 114910844559503)) (node (lf 16711622809) (lf 9371657643955939688476) (lf 16711622809) (lf 16711622809)) (node (lf 52232641470535) (lf 1062924286098194440) (lf 52232641470535) (lf 52232641470535)) (node (lf 69827377979451) (lf 9002956954059747770404) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 981886983952621706) (lf 810742501865848876) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 499769) (lf 7600977379558972555294) (lf 499769) (lf 499769)) (node (lf 138003676356819) (lf 882783596853903374) (lf 138003676356819) (lf 138003676356819)) (node (lf 3326211) (lf 1062958370958917682) (lf 3326211) (lf 3326211))) (node (node (lf 10846928735012546469894) (lf 1135009371618508858) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 13490512009) (lf 891801246435426318) (lf 13490512009) (lf 13490512009)) (node (lf 729121) (lf 1062931982679588886) (lf 729121) (lf 729121)) (node (lf 3277107) (lf 9003074068540780544074) (lf 3277107) (lf 3277107)))) (node (node (node (lf 900812294652559497) (lf 3342715) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 64324987412517) (lf 8043555114444149587984) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948559) (lf 111061479833674) (lf 16174948559) (lf 16174948559)) (node (lf 13577380161132323242032) (lf 9002920919765170602010) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 116560313417860) (lf 954852741669879836) (lf 116560313417860) (lf 116560313417860)) (node (lf 137451705696443) (lf 8043600157037493141532) (lf 137451705696443) (lf 137451705696443)) (node (lf 118211661586583) (lf 882780301674709000) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298289549712696230074) (lf 7382384678) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 86441664234464075638292494) (lf 810743601377476654) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1614019) (lf 7527109346167288709164) (lf 1614019) (lf 1614019)) (node (lf 6241869909) (lf 7453367389375915655182) (lf 6241869909) (lf 6241869909)) (node (lf 3440913) (lf 134148204118066) (lf 3440913) (lf 3440913))) (node (node (lf 19998916652) (lf 954875282128011340) (lf 19998916652) (lf 19998916652)) (node (lf 120410416439435) (lf 82471291199510) (lf 120410416439435) (lf 120410416439435)) (node (lf 1990885) (lf 882787997719232534) (lf 1990885) (lf 1990885)) (node (lf 3178821) (lf 1126034055449460852) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597579) (lf 3391829) (lf 1597579) (lf 1597579)) (node (lf 3288719399) (lf 1135023665269669972) (lf 3288719399) (lf 3288719399)) (node (lf 130306960629957) (lf 945846092506480676) (lf 130306960629957) (lf 130306960629957)) (node (lf 909351) (lf 82471291830294) (lf 909351) (lf 909351))) (node (node (lf 25839664226311) (lf 783715955024183312) (lf 25839664226311) (lf 25839664226311)) (node (lf 93696104730989123407855654) (lf 6862900447727854010392) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1089990970819895490) (lf 639585921259388936) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 139104933028053) (lf 90167335764004) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1253401) (lf 954852741804097566) (lf 1253401) (lf 1253401)) (node (lf 12685058221) (lf 9371927859933582409756) (lf 12685058221) (lf 12685058221)) (node (lf 14564384969) (lf 6051207674188580175886) (lf 14564384969) (lf 14564384969)) (node (lf 2089087) (lf 111058056986662) (lf 2089087) (lf 2089087))) (node (node (lf 270361) (lf 954862087988478004) (lf 270361) (lf 270361)) (node (lf 8412670170696942895236) (lf 9150566947541339553850) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9298154428528259072156) (lf 945833994992893966) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3490077) (lf 1062957271581818948) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1543577607) (lf 3539297) (lf 1543577607) (lf 1543577607)) (node (lf 3288719401) (lf 1144050655733727352) (lf 3288719401) (lf 3288719401)) (node (lf 100949364644900102929465358) (lf 17247944742) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941613) (lf 891797393312628762) (lf 1941613) (lf 1941613))) (node (node (lf 113811198828687) (lf 774708756306296856) (lf 113811198828687) (lf 113811198828687)) (node (lf 8120639541) (lf 6198817663272125448220) (lf 8120639541) (lf 8120639541)) (node (lf 14295916741) (lf 8707556831907562078216) (lf 14295916741) (lf 14295916741)) (node (lf 2039929) (lf 8707755005684329529380) (lf 2039929) (lf 2039929))) (node (node (lf 50031738724379) (lf 837761900606865448) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341855) (lf 7527091324072197799966) (lf 8523341855) (lf 8523341855)) (node (lf 50033349713947) (lf 693632415859687438) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105599) (lf 1126034055449444390) (lf 2105599) (lf 2105599))) (node (node (lf 8412526040113757855906) (lf 1116992774085738550) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 40136939708425) (lf 945844441561317384) (lf 40136939708425) (lf 40136939708425)) (node (lf 14967038159) (lf 7305649325995941199894) (lf 14967038159) (lf 14967038159)) (node (lf 3457321) (lf 9224317901636362715206) (lf 3457321) (lf 3457321)))) (node (node (node (lf 40133852274697) (lf 3375481) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879653521) (lf 9371648630159615164432) (lf 11879653521) (lf 11879653521)) (node (lf 5436465229) (lf 141300398407748) (lf 5436465229) (lf 5436465229)) (node (lf 9298240007368016167084) (lf 7453367395972985421850) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 936845490254913678) (lf 1144003925751349272) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 4094124059) (lf 7527046286976412385308) (lf 4094124059) (lf 4094124059)) (node (lf 65426781003799) (lf 1125974681820905480) (lf 65426781003799) (lf 65426781003799)) (node (lf 1702429936633724986) (lf 9003074047650059616292) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 10478164998020239958042) (lf 900827139401121836) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 96718788214909369626001440) (lf 8855364983772758523934) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003676356763) (lf 1062927584633077774) (lf 138003676356763) (lf 138003676356763)) (node (lf 3514795) (lf 1126008766681628722) (lf 3514795) (lf 3514795))) (node (node (lf 22542605918217) (lf 927851485340483656) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502109321) (lf 78072707817486) (lf 119310502109321) (lf 119310502109321)) (node (lf 1827033) (lf 1125982378402299926) (lf 1827033) (lf 1827033)) (node (lf 3424565) (lf 1126010965705211978) (lf 3424565) (lf 3424565)))) (node (node (node (lf 111061010333835) (lf 3441021) (lf 111061010333835) (lf 111061010333835)) (node (lf 12416622757) (lf 8855220860888101011472) (lf 12416622757) (lf 12416622757)) (node (lf 14027432081) (lf 115459526344786) (lf 14027432081) (lf 14027432081)) (node (lf 16175177937) (lf 9002956948562189631514) (lf 16175177937) (lf 16175177937))) (node (node (lf 47830836387863) (lf 1080953531236483100) (lf 47830836387863) (lf 47830836387863)) (node (lf 137451705688218) (lf 8043618171436002656284) (lf 137451705688218) (lf 137451705688218)) (node (lf 999917878962176150) (lf 891787500392595464) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 68727732084797) (lf 891820483057057830) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 87421577519247) (lf 900815593925050414) (lf 87421577519247) (lf 87421577519247)) (node (lf 1613893) (lf 8043699245025388494892) (lf 1613893) (lf 1613893)) (node (lf 6241820749) (lf 882783600209592334) (lf 6241820749) (lf 6241820749)) (node (lf 3211543) (lf 1126034055449444402) (lf 3211543) (lf 3211543))) (node (node (lf 401453) (lf 1117004868713644108) (lf 401453) (lf 401453)) (node (lf 8634058123378647646346) (lf 88521021210650) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1925283) (lf 7748524306153106620438) (lf 1925283) (lf 1925283)) (lf 3424585)))) (node (node (node (node (lf 2483101701) (lf 3424599) (lf 2483101701) (lf 2483101701)) (node (lf 3154436111) (lf 1117010366271782998) (lf 3154436111) (lf 3154436111)) (node (lf 1062970472298815690) (lf 107762944606246) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 15369576617) (lf 738675003834531866) (lf 15369576617) (lf 15369576617))) (node (node (lf 25840603750407) (lf 900809545336029200) (lf 25840603750407) (lf 25840603750407)) (node (lf 12752191671) (lf 7527046284777389129752) (lf 12752191671) (lf 12752191671)) (node (lf 64327403610195) (lf 5682272789415183171592) (lf 64327403610195) (lf 64327403610195)) (node (lf 9298276040563618513108) (lf 891802890870865956) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10330573028833030774792) (lf 981874339568369694) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16980091053) (lf 7527046288075924013086) (lf 16980091053) (lf 16980091053)) (node (lf 16711885013) (lf 7305586271203111387150) (lf 16711885013) (lf 16711885013)) (node (lf 115457138711704186634616894) (lf 1062964968028782630) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1319065) (lf 1116991674574110772) (lf 1319065) (lf 1319065)) (node (lf 5839069255) (lf 9298113888429124780108) (lf 5839069255) (lf 5839069255)) (node (lf 8523604059) (lf 78073245319182) (lf 8523604059) (lf 8523604059)) (node (lf 3440927) (lf 107760059269188) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617368583) (lf 3285391) (lf 2617368583) (lf 2617368583)) (node (lf 3288702993) (lf 6346364587667236257808) (lf 3288702993) (lf 3288702993)) (node (lf 114912858267791) (lf 108862456250418) (lf 114912858267791) (lf 114912858267791)) (node (lf 68726792233005) (lf 1098962979258679322) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 927837191354318991) (lf 810737553325326360) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416639145) (lf 6862900449926877265948) (lf 12416639145) (lf 12416639145)) (node (lf 14832804037) (lf 7231862342004387381256) (lf 14832804037) (lf 14832804037)) (node (lf 13872528070710259286072) (lf 7748542328248197529636) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 102815008792731) (lf 954855490918711336) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325179) (lf 7822257243650597011486) (lf 17114325179) (lf 17114325179)) (node (lf 104576584825608357357895706) (lf 7231862345302922264590) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162371) (lf 945863679390810162) (lf 3162371) (lf 3162371))) (node (node (lf 30239724216359) (lf 918836589504331834) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912455614661) (lf 1125988426656464904) (lf 114912455614661) (lf 114912455614661)) (node (lf 14966972575) (lf 738672809643114518) (lf 14966972575) (lf 14966972575)) (node (lf 3244331) (lf 1126008766681956422) (lf 3244331) (lf 3244331)))) (node (node (node (lf 92919001391241) (lf 3473785) (lf 92919001391241) (lf 92919001391241)) (node (lf 1378133375436881971) (lf 7526983229984559317008) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5436448841) (lf 909835981346619425) (lf 5436448841) (lf 5436448841)) (node (lf 7584210991) (lf 882790197279359002) (lf 7584210991) (lf 7584210991))) (node (node (lf 14295474329) (lf 783715955829489692) (lf 14295474329) (lf 14295474329)) (node (lf 8254906427) (lf 9297933718055750565916) (lf 8254906427) (lf 8254906427)) (node (lf 103366625961301253300994070) (lf 74774173073416) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204713140411) (lf 1098968476951674916) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 990895282853224602) (lf 954857689941966892) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1564833) (lf 9150566932148176764958) (lf 1564833) (lf 1564833)) (node (lf 138003407790235) (lf 1125977980355788814) (lf 138003407790235) (lf 138003407790235)) (node (lf 3244301) (lf 1098989367538040882) (lf 3244301) (lf 3244301))) (node (node (lf 12416524453) (lf 963880284506996808) (lf 12416524453) (lf 12416524453)) (node (lf 7969930299079227113608) (lf 88520752676886) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1810649) (lf 945838390623223830) (lf 1810649) (lf 1810649)) (node (lf 3350935) (lf 9003074072938827055186) (lf 3350935) (lf 3350935)))) (node (node (node (lf 5167620113) (lf 3359103) (lf 5167620113) (lf 5167620113)) (node (lf 16443154597) (lf 8043681215233716191248) (lf 16443154597) (lf 16443154597)) (node (lf 8855378520966094717072) (lf 10805493870) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16846332147) (lf 9224434971037418749978) (lf 16846332147) (lf 16846332147))) (node (node (lf 47832446984199) (lf 756694358199435294) (lf 47832446984199) (lf 47832446984199)) (node (lf 4094124061) (lf 9371783744745506291740) (lf 4094124061) (lf 4094124061)) (node (lf 1777753) (lf 909801898902110216) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672658419772) (lf 107759522054182) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 122606218076303) (lf 954858789453594670) (lf 122606218076303) (lf 122606218076303)) (node (lf 46734412128261) (lf 7600878309163263246382) (lf 46734412128261) (lf 46734412128261)) (node (lf 6241755165) (lf 8707754993589701623822) (lf 6241755165) (lf 6241755165)) (node (lf 3408153) (lf 891820485741428804) (lf 3408153) (lf 3408153))) (node (node (lf 499757) (lf 963883580894396494) (lf 499757) (lf 499757)) (node (lf 59928551710789) (lf 909815645750247450) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941733) (lf 9224263832052555104278) (lf 1941733) (lf 1941733)) (lf 3244363)))) (node (node (node (node (lf 4630814725) (lf 3539291) (lf 4630814725) (lf 4630814725)) (node (lf 91277957943850287122137102) (lf 1080983768276009050) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 52232104534087) (lf 129753177489446) (lf 52232104534087) (lf 52232104534087)) (node (lf 16711753897) (lf 7748371185964799000602) (lf 16711753897) (lf 16711753897))) (node (node (lf 9961448981879765196806) (lf 963859940119330832) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 12752183446) (lf 7896017195049270280216) (lf 12752183446) (lf 12752183446)) (node (lf 12544308438262509879364) (lf 7305586267904576503816) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8523817079) (lf 90167872733220) (lf 8523817079) (lf 8523817079))) (node (node (lf 119307280507017) (lf 1134996726899245086) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228341807) (lf 7600842271570151194654) (lf 4228341807) (lf 4228341807)) (node (lf 16711884953) (lf 675618017350172686) (lf 16711884953) (lf 16711884953)) (node (lf 140754603163870) (lf 1126015363751493670) (lf 140754603163870) (lf 140754603163870))) (node (node (lf 29140078370853) (lf 900819991971561526) (lf 29140078370853) (lf 29140078370853)) (node (lf 5839052807) (lf 725157614459142152) (lf 5839052807) (lf 5839052807)) (node (lf 6376054815) (lf 693636809342795798) (lf 6376054815) (lf 6376054815)) (node (lf 3178789) (lf 7748542346939895201862) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4765048839) (lf 3457393) (lf 4765048839) (lf 4765048839)) (node (lf 7583703057) (lf 5829873768000938803216) (lf 7583703057) (lf 7583703057)) (node (lf 122609439662223) (lf 10805493810) (lf 122609439662223) (lf 122609439662223)) (node (lf 1639378441399271468) (lf 891797393312727066) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 5435957263) (lf 900809545872900120) (lf 5435957263) (lf 5435957263)) (node (lf 12416622745) (lf 8043492070646436053020) (lf 12416622745) (lf 12416622745)) (node (lf 1761367) (lf 74770146443272) (lf 1761367) (lf 1761367)) (node (lf 16711884985) (lf 909817292601770020) (lf 16711884985) (lf 16711884985))) (node (node (lf 837756402579759242) (lf 1116985077504344104) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12819226783) (lf 9150422816960100646942) (lf 12819226783) (lf 12819226783)) (node (lf 138003542139083) (lf 738668411596603406) (lf 138003542139083) (lf 138003542139083)) (node (lf 3252619) (lf 107760058925106) (lf 3252619) (lf 3252619))) (node (node (lf 2751782919) (lf 981886984287633466) (lf 2751782919) (lf 2751782919)) (node (lf 14027399367) (lf 88520215805966) (lf 14027399367) (lf 14027399367)) (node (lf 761945) (lf 882787994900414486) (lf 761945) (lf 761945)) (node (lf 3359023) (lf 8707809069770579001418) (lf 3359023) (lf 3359023)))) (node (node (node (lf 756688309946753156) (lf 3219847) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1482805) (lf 6862963493724590800912) (lf 1482805) (lf 1482805)) (node (lf 5436416017) (lf 108862456578118) (lf 5436416017) (lf 5436416017)) (node (lf 8523735087) (lf 891797396534116378) (lf 8523735087) (lf 8523735087))) (node (node (lf 98966516727940) (lf 878304192388087836) (lf 98966516727940) (lf 98966516727940)) (node (lf 8254873627) (lf 7600842270470639566876) (lf 8254873627) (lf 8254873627)) (node (lf 119311441748119) (lf 7748515291257270468616) (lf 119311441748119) (lf 119311441748119)) (node (lf 9372081034555501134042) (lf 108856349179942) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 52228882915351) (lf 1080958479508570156) (lf 52228882915351) (lf 52228882915351)) (node (lf 1515697) (lf 8043618178033072422952) (lf 1515697) (lf 1515697)) (node (lf 9224371956933029609626) (lf 78072707956750) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244303) (lf 1098993765584617522) (lf 3244303) (lf 3244303))) (node (node (lf 828759099802157192) (lf 1135017068199903304) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 181425459003467) (lf 882787998994300950) (lf 181425459003467) (lf 181425459003467)) (node (lf 1777825) (lf 82471291338774) (lf 1777825) (lf 1777825)) (node (lf 3473729) (lf 1126015363751788626) (lf 3473729) (lf 3473729)))) (node (node (node (lf 5167751173) (lf 3473791) (lf 5167751173) (lf 5167751173)) (node (lf 31339772796951) (lf 8043744265628499492880) (lf 31339772796951) (lf 31339772796951)) (node (lf 185823237144659) (lf 5534662808028219293704) (lf 185823237144659) (lf 185823237144659)) (node (lf 2007157) (lf 1098962979393536026) (lf 2007157) (lf 2007157))) (node (node (lf 100615985504407) (lf 810737553727979550) (lf 100615985504407) (lf 100615985504407)) (node (lf 8389107765) (lf 8043699236229295472668) (lf 8389107765) (lf 8389107765)) (node (lf 5973401625) (lf 1062924286769856520) (lf 5973401625) (lf 5973401625)) (node (lf 139105067245805) (lf 909835981346619430) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 7010483411371519295630) (lf 1116988376039227438) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1459212463588810756) (lf 7896134300734210031662) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 16980353243) (lf 9224263827654508593166) (lf 16980353243) (lf 16980353243)) (node (lf 3522841) (lf 7748542345840383574084) (lf 3522841) (lf 3522841))) (node (node (lf 130304812884133) (lf 1135020366734786638) (lf 130304812884133) (lf 130304812884133)) (node (lf 6241755205) (lf 88521021702170) (lf 6241755205) (lf 6241755205)) (node (lf 16443613413) (lf 9002920917566147346454) (lf 16443613413) (lf 16443613413)) (lf 3391821))))) (node (node (node (node (node (lf 1335429) (lf 3277139) (lf 1335429) (lf 1335429)) (node (lf 129754989961380) (lf 981901277938794580) (lf 129754989961380) (lf 129754989961380)) (node (lf 121509793849541) (lf 90170758414372) (lf 121509793849541) (lf 121509793849541)) (node (lf 15369543845) (lf 9224317875248083648534) (lf 15369543845) (lf 15369543845))) (node (node (lf 1207006484530167812) (lf 734173610343907344) (lf 1207006484530167812) (lf 1207006484530167812)) (node (lf 65424633258023) (lf 8043483061248158040088) (lf 65424633258023) (lf 65424633258023)) (node (lf 8929206034056162730178) (lf 7305550239107557474312) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1675407239156768852) (lf 909817289648685092) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 117658348617879) (lf 900827138461597726) (lf 117658348617879) (lf 117658348617879)) (node (lf 12685107373) (lf 8855419025868775440412) (lf 12685107373) (lf 12685107373)) (node (lf 5973286937) (lf 9224470989938833129480) (lf 5973286937) (lf 5973286937)) (node (lf 9445872513900345000124) (lf 1126008766681628710) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1318945) (lf 900818892459933748) (lf 1318945) (lf 1318945)) (node (lf 8412670172896167502018) (lf 8043699252721969889338) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16980353229) (lf 909805197973864462) (lf 16980353229) (lf 16980353229)) (node (lf 3375389) (lf 945863681269973060) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1613957) (lf 3473761) (lf 1613957) (lf 1613957)) (node (lf 12752117902) (lf 1135039058432458864) (lf 12752117902) (lf 12752117902)) (node (lf 61028197523471) (lf 134151224066086) (lf 61028197523471) (lf 61028197523471)) (node (lf 16846266603) (lf 9224110711864247484442) (lf 16846266603) (lf 16846266603))) (node (node (lf 96217938927759) (lf 1144003925214478352) (lf 96217938927759) (lf 96217938927759)) (node (lf 8120639543) (lf 8043618169236979400728) (lf 8120639543) (lf 8120639543)) (node (lf 134705007206611) (lf 9002686722688942260232) (lf 134705007206611) (lf 134705007206611)) (node (lf 8523800631) (lf 882795694300626980) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269787) (lf 878297596123529256) (lf 1269787) (lf 1269787)) (node (lf 8523341879) (lf 7896017198347805163550) (lf 8523341879) (lf 8523341879)) (node (lf 67626206978075) (lf 7453178238191565750286) (lf 67626206978075) (lf 67626206978075)) (node (lf 1056893) (lf 7919747110) (lf 1056893) (lf 1056893))) (node (node (lf 1315079681179164676) (lf 963870386754863158) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 117661570228418) (lf 882794046778015752) (lf 117661570228418) (lf 117661570228418)) (node (lf 14967070927) (lf 9224065673668950442006) (lf 14967070927) (lf 14967070927)) (node (lf 3211559) (lf 9224281872839343685702) (lf 3211559) (lf 3211559)))) (node (node (node (lf 40134925950983) (lf 3277173) (lf 40134925950983) (lf 40134925950983)) (node (lf 11879686313) (lf 7600761199080276983824) (lf 11879686313) (lf 11879686313)) (node (lf 999913480378695822) (lf 945863684692525124) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 132507057627309) (lf 1098962979258777626) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 114910844559497) (lf 981874339165716504) (lf 114910844559497) (lf 114910844559497)) (node (lf 9150418326558640242840) (lf 6862945485923151052828) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 52232641470487) (lf 74774172975112) (lf 52232641470487) (lf 52232641470487)) (node (lf 68727731871803) (lf 945846089620799524) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1286173) (lf 819749701120606252) (lf 1286173) (lf 1286173)) (node (lf 499761) (lf 8043699237328807100446) (lf 499761) (lf 499761)) (node (lf 122610245066907) (lf 891790796242862094) (lf 122610245066907) (lf 122610245066907)) (node (lf 3350935) (lf 108859033698354) (lf 3350935) (lf 3350935))) (node (node (lf 1384489) (lf 1144016570873266234) (lf 1384489) (lf 1384489)) (node (lf 14027399365) (lf 909815644944941070) (lf 14027399365) (lf 14027399365)) (node (lf 1056849) (lf 82470754369558) (lf 1056849) (lf 1056849)) (node (lf 3309875) (lf 1062960570653573194) (lf 3309875) (lf 3309875)))) (node (node (node (lf 10403045515) (lf 3375485) (lf 10403045515) (lf 10403045515)) (node (lf 64325255864357) (lf 9297933711458680799248) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027448465) (lf 1098989370558283850) (lf 14027448465) (lf 14027448465)) (node (lf 111225898279995991998988336) (lf 909811795043631130) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1237015) (lf 963859940924637212) (lf 1237015) (lf 1237015)) (node (lf 1126004373065261210) (lf 7379535384781250838556) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 122609976533143) (lf 9224254817156718952456) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372076526007534436538) (lf 134148203626534) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 86441664369572614550798358) (lf 819750800632234030) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1630403) (lf 8043618180232095678508) (lf 1630403) (lf 1630403)) (node (lf 6241869901) (lf 8707745986390446866446) (lf 6241869901) (lf 6241869901)) (node (lf 3457297) (lf 7919747122) (lf 3457297) (lf 3457297))) (node (node (lf 19998916654) (lf 963882481382768716) (lf 19998916654) (lf 19998916654)) (node (lf 8634058124478226456770) (lf 88520753332246) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1876131) (lf 882787998256103446) (lf 1876131) (lf 1876131)) (lf 3227973)))) (node (node (node (node (lf 106663500660868) (lf 3424597) (lf 106663500660868) (lf 106663500660868)) (node (lf 3288719375) (lf 1144030864524427348) (lf 3288719375) (lf 3288719375)) (node (lf 8707854109071898132676) (lf 1062939682818326564) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974919) (lf 1125982378402889750) (lf 974919) (lf 974919))) (node (node (lf 25840603766799) (lf 810737552788455440) (lf 25840603766799) (lf 25840603766799)) (node (lf 93696104730989123407855638) (lf 7600770210677578252312) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1089990970954113218) (lf 9002650693891923230728) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104933028021) (lf 90167872634916) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10330573015638421454856) (lf 954870333990141982) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12685058205) (lf 6862945487022662680606) (lf 12685058205) (lf 12685058205)) (node (lf 16711885015) (lf 675618011981463566) (lf 16711885015) (lf 16711885015)) (node (lf 69827243729007) (lf 1098989367538040870) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 270353) (lf 963869287243235380) (lf 270353) (lf 270353)) (node (lf 8412670172895966150788) (lf 9298140900131284402234) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1826911) (lf 9224317870850037137422) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 9003074065242245660740) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617319431) (lf 3178861) (lf 2617319431) (lf 2617319431)) (node (lf 3288719377) (lf 1144052854756982908) (lf 3288719377) (lf 3288719377)) (node (lf 100949364644900102929432590) (lf 137449758998566) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930637) (lf 909811792090546202) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 783713206245908618) (lf 878296495538143256) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3825541145) (lf 6346391615862070296604) (lf 3825541145) (lf 3825541145)) (node (lf 16443416787) (lf 693629117324804104) (lf 16443416787) (lf 16443416787)) (node (lf 13872528070710259515480) (lf 891802893555384356) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 50031738740763) (lf 900812295390167080) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325111) (lf 8043600158137004769310) (lf 12819325111) (lf 12819325111)) (node (lf 67626072694811) (lf 9224065669270903930894) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105597) (lf 137447141720102) (lf 2105597) (lf 2105597))) (node (node (lf 8412490009117514285188) (lf 1135007172595253302) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535120453641) (lf 88519813742600) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114587351) (lf 7453223278585886048278) (lf 17114587351) (lf 17114587351)) (node (lf 3506473) (lf 1062958371093446726) (lf 3506473) (lf 3506473)))) (node (node (node (lf 40134926016521) (lf 3408249) (lf 40134926016521) (lf 40134926016521)) (node (lf 16174686377) (lf 6346391609265000529936) (lf 16174686377) (lf 16174686377)) (node (lf 5436465225) (lf 1098986072023400516) (lf 5436465225) (lf 5436465225)) (node (lf 8855504637150434525356) (lf 7748515301152875118618) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7674638256168252850312) (lf 734173611149213724) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 67624059232283) (lf 7600833263271384809500) (lf 67624059232283) (lf 67624059232283)) (node (lf 65427317907527) (lf 882780298319118344) (lf 65427317907527) (lf 65427317907527)) (node (lf 140204713140467) (lf 9224434976534976888868) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 12684861595) (lf 918828892922937388) (lf 12684861595) (lf 12684861595)) (node (lf 1564861) (lf 8043735266125826129950) (lf 1564861) (lf 1564861)) (node (lf 138003407855819) (lf 78072707858446) (lf 138003407855819) (lf 138003407855819)) (node (lf 3547567) (lf 945866977925742642) (lf 3547567) (lf 3547567))) (node (node (lf 10920724719606218145800) (lf 954873083104755784) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 13490495625) (lf 88520216395790) (lf 13490495625) (lf 13490495625)) (node (lf 1827025) (lf 882787994900512790) (lf 1827025) (lf 1827025)) (node (lf 3359031) (lf 1098989367672602698) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1946296325) (lf 3473789) (lf 1946296325) (lf 1946296325)) (node (lf 16443187381) (lf 7896026197850478526480) (lf 16443187381) (lf 16443187381)) (node (lf 16174948553) (lf 115459526410322) (lf 16174948553) (lf 16174948553)) (node (lf 16175177905) (lf 945840592062660634) (lf 16175177905) (lf 16175177905))) (node (node (lf 47832447000599) (lf 1116982328255512604) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548349) (lf 8855274910680699322396) (lf 1548349) (lf 1548349)) (node (lf 972895731106496662) (lf 891787500929466376) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 68727329366109) (lf 909834881834975270) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 105014032031895) (lf 918829992434565166) (lf 105014032031895) (lf 105014032031895)) (node (lf 46734412161093) (lf 9298077842039919706156) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369941) (lf 9224254820455253835790) (lf 8389369941) (lf 8389369941)) (node (lf 3277079) (lf 137447141720114) (lf 3277079) (lf 3277079))) (node (node (lf 4094009381) (lf 1135019267223158860) (lf 4094009381) (lf 4094009381)) (node (lf 8634058124478159274122) (lf 84671052791834) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1990819) (lf 8707754997987748134934) (lf 1990819) (lf 1990819)) (lf 3457353)))) (node (node (node (node (lf 4630585349) (lf 3359067) (lf 4630585349) (lf 4630585349)) (node (lf 7449468967) (lf 1135024764781297750) (lf 7449468967) (lf 7449468967)) (node (lf 1062970472097464516) (lf 108862456250406) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16712081609) (lf 738675004639838234) (lf 16712081609) (lf 16712081609))) (node (node (lf 43432789794823) (lf 918823943845543952) (lf 43432789794823) (lf 43432789794823)) (node (lf 104465954168982) (lf 8043555118842196099096) (lf 104465954168982) (lf 104465954168982)) (node (lf 51132995625029) (lf 6051207670890045292552) (lf 51132995625029) (lf 51132995625029)) (node (lf 9298276040563618513076) (lf 909817289648783396) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10268893321) (lf 981891931754414110) (lf 10268893321) (lf 10268893321)) (node (lf 16980091037) (lf 8043555122140730982430) (lf 16980091037) (lf 16980091037)) (node (lf 14564368537) (lf 7453160223793056235534) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711704186097745982) (lf 115456103563302) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1319057) (lf 1135006073083625524) (lf 1319057) (lf 1319057)) (node (lf 4899528711) (lf 88520216551438) (lf 4899528711) (lf 4899528711)) (node (lf 6376087583) (lf 1125977980356378638) (lf 6376087583) (lf 6376087583)) (node (lf 3473695) (lf 1126007667170328644) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764852231) (lf 3375473) (lf 4764852231) (lf 4764852231)) (node (lf 7583703085) (lf 6420151563962208682000) (lf 7583703085) (lf 7583703085)) (node (lf 122609439695047) (lf 111061479538738) (lf 122609439695047) (lf 122609439695047)) (node (lf 1639378441600868428) (lf 84670314496026) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 927837191354310794) (lf 819744752580083736) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12416639129) (lf 7526983236581629083676) (lf 12416639129) (lf 12416639129)) (node (lf 16443482325) (lf 7748371176069194350600) (lf 16443482325) (lf 16443482325)) (node (lf 13872528070710125068344) (lf 8707773020082839044132) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 120407194837147) (lf 963862690173468712) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292335) (lf 7896044219945569435678) (lf 12819292335) (lf 12819292335)) (node (lf 121510733439179) (lf 7305649321597894688782) (lf 121510733439179) (lf 121510733439179)) (node (lf 3187075) (lf 1062957271447273522) (lf 3187075) (lf 3187075))) (node (node (lf 3154452519) (lf 927843788759089210) (lf 3154452519) (lf 3154452519)) (node (lf 119310502125765) (lf 725164211931660302) (lf 119310502125765) (lf 119310502125765)) (node (lf 17114587295) (lf 738672810179985430) (lf 17114587295) (lf 17114587295)) (node (lf 3260715) (lf 1098987168649347142) (lf 3260715) (lf 3260715)))) (node (node (node (lf 110511187435657) (lf 3506553) (lf 110511187435657) (lf 110511187435657)) (node (lf 168228903354419) (lf 8043492064049366286352) (lf 168228903354419) (lf 168228903354419)) (node (lf 7583965261) (lf 909835987185123398) (lf 7583965261) (lf 7583965261)) (node (lf 69826572574799) (lf 9224254827052323602458) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14295441541) (lf 810737553593761820) (lf 14295441541) (lf 14295441541)) (node (lf 3959840795) (lf 9371720694350722990108) (lf 3959840795) (lf 3959840795)) (node (lf 103367511432038939215151126) (lf 1098953083654127624) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139105067032763) (lf 9224471005331995918372) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1302559) (lf 963864889196724268) (lf 1302559) (lf 1302559)) (node (lf 1548473) (lf 9298140884738121613342) (lf 1548473) (lf 1548473)) (node (lf 9224371956933029675210) (lf 891790796242960398) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293453) (lf 111058593857586) (lf 3293453) (lf 3293453))) (node (node (lf 11342749833) (lf 981894680869027912) (lf 11342749833) (lf 11342749833)) (node (lf 1663051) (lf 82472029437974) (lf 1663051) (lf 1663051)) (node (lf 1810641) (lf 1062931982679687190) (lf 1810641) (lf 1810641)) (node (lf 3375425) (lf 115456640663634) (lf 3375425) (lf 3375425)))) (node (node (node (lf 5167751185) (lf 3383707) (lf 5167751185) (lf 5167751185)) (node (lf 1098981675520925860) (lf 7600977371862391160848) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1728595) (lf 17247944814) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 1098962979259269146) (lf 16443662547) (lf 16443662547))) (node (node (lf 10256632915856673923078) (lf 774708756708950046) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 8389107771) (lf 8043681221830785957916) (lf 8389107771) (lf 8389107771)) (node (lf 5973401685) (lf 9002920909869565952008) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672658288700) (lf 1098986069003108390) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 122608365592731) (lf 963865988708352046) (lf 122608365592731) (lf 122608365592731)) (node (lf 1459212463857270853) (lf 9371765740242601426990) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8389369885) (lf 891790798927478798) (lf 8389369885) (lf 8389369885)) (node (lf 3424537) (lf 9002902928456405270596) (lf 3424537) (lf 3424537))) (node (node (lf 892973) (lf 981897979403911246) (lf 892973) (lf 892973)) (node (lf 5167996997) (lf 945844442769276954) (lf 5167996997) (lf 5167996997)) (node (lf 2007269) (lf 7748542320551616135190) (lf 2007269) (lf 2007269)) (lf 3260747)))) (node (node (node (node (lf 1122437) (lf 3318163) (lf 1122437) (lf 1122437)) (node (lf 104465417232526) (lf 1117012565295038554) (lf 104465417232526) (lf 104465417232526)) (node (lf 61028197556295) (lf 7382286369) (lf 61028197556295) (lf 61028197556295)) (node (lf 136355549839560) (lf 8707601877799440515098) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 9961593097067841052678) (lf 981874338628845584) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 1515577) (lf 7896026202248525037592) (lf 1515577) (lf 1515577)) (node (lf 12544308438262711230532) (lf 7453160220494521352200) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 69827109511255) (lf 1125990074983792676) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 119309428007063) (lf 1135014319085289502) (lf 119309428007063) (lf 119309428007063)) (node (lf 4228341791) (lf 8043564129339985739806) (lf 4228341791) (lf 4228341791)) (node (lf 9150562459341049888920) (lf 9224047654872394416142) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 140754603163838) (lf 129749754937382) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 29139809902597) (lf 918834390481076278) (lf 29139809902597) (lf 29139809902597)) (node (lf 118211393167559) (lf 725164211529007112) (lf 118211393167559) (lf 118211393167559)) (node (lf 8523604047) (lf 7231817313704694988822) (lf 8523604047) (lf 8523604047)) (node (lf 3227941) (lf 8707773038774536716358) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (node (lf 11879702701) (lf 6346382602065745772560) (lf 11879702701) (lf 11879702701)) (node (lf 999913480378728646) (lf 137447141163041) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 132507057873069) (lf 909811792090644506) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 82209907429036952849072136) (lf 918823944382414872) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622837) (lf 8855148809891132719132) (lf 16711622837) (lf 16711622837)) (node (lf 65426915254355) (lf 882780298319020040) (lf 65426915254355) (lf 65426915254355)) (node (lf 1153058410180837560) (lf 9224281854147646013476) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 981871590655615114) (lf 1134999476013858856) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 17114325167) (lf 9297996769550045495326) (lf 17114325167) (lf 17114325167)) (node (lf 121510733373595) (lf 9002749776382260445198) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260675) (lf 1126007667169984562) (lf 3260675) (lf 3260675))) (node (node (lf 3691372583) (lf 981891933633462330) (lf 3691372583) (lf 3691372583)) (node (lf 114912455614601) (lf 88520215904270) (lf 114912455614601) (lf 114912455614601)) (node (lf 761937) (lf 891795194289373206) (lf 761937) (lf 761937)) (node (lf 3457327) (lf 945866979804856394) (lf 3457327) (lf 3457327)))) (node (node (node (lf 900803498022609028) (lf 3244411) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 31339638579237) (lf 7527046280379342618640) (lf 31339638579237) (lf 31339638579237)) (node (lf 7583965201) (lf 108862456643654) (lf 7583965201) (lf 7583965201)) (node (lf 7449731119) (lf 9224263834251578359834) (lf 7449731119) (lf 7449731119))) (node (node (lf 116558702772356) (lf 900809546141335580) (lf 116558702772356) (lf 116558702772356)) (node (lf 138001394393243) (lf 8043564128240474112028) (lf 138001394393243) (lf 138001394393243)) (node (lf 119311441649815) (lf 8707745983091911983112) (lf 119311441649815) (lf 119311441649815)) (node (lf 9372081034555501134010) (lf 111055640870950) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 52228882915343) (lf 1116987276527599660) (lf 52228882915343) (lf 52228882915343)) (node (lf 1515681) (lf 9372062974519473537064) (lf 1515681) (lf 1515681)) (node (lf 9224362949183415074970) (lf 1098956382189010958) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293455) (lf 115456640434226) (lf 3293455) (lf 3293455))) (node (node (lf 3959808045) (lf 1135017070347386952) (lf 3959808045) (lf 3959808045)) (node (lf 181425459019851) (lf 909809593067249686) (lf 181425459019851) (lf 181425459019851)) (node (lf 1712289) (lf 7453367393773962166294) (lf 1712289) (lf 1712289)) (node (lf 3506497) (lf 129750291824748) (lf 3506497) (lf 3506497)))) (node (node (node (lf 5167751197) (lf 3506559) (lf 5167751197) (lf 5167751197)) (node (lf 31339772698647) (lf 5829873772398985314328) (lf 31339772698647) (lf 31339772698647)) (node (lf 185823505580115) (lf 6051171642093026263048) (lf 185823505580115) (lf 185823505580115)) (node (lf 68727597867093) (lf 9224470999834437779482) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 118208171548823) (lf 819744752982736926) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094009373) (lf 9298077833243826683932) (lf 4094009373) (lf 4094009373)) (node (lf 5973385289) (lf 1098953083654619144) (lf 5973385289) (lf 5973385289)) (node (lf 139105067245789) (lf 945864778902454310) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 8191075032088930599054) (lf 1135002774548742190) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1459212463857246212) (lf 7896026217641687826484) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 14832853149) (lf 7748542316153569624078) (lf 14832853149) (lf 14832853149)) (node (lf 3244315) (lf 8707773037675025088580) (lf 3244315) (lf 3244315))) (node (node (lf 103365905588388) (lf 1135020368882270286) (lf 103365905588388) (lf 103365905588388)) (node (lf 7315497029) (lf 1098966830100152346) (lf 7315497029) (lf 7315497029)) (node (lf 15906676933) (lf 909809596020375574) (lf 15906676933) (lf 15906676933)) (lf 3359055))))))
set_option maxRecDepth 524288 in
private def p38528 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5b4058444982da427a221c0671641089e22485cf0885088e1118353044d1ef643b87bc8ff31b3481d87f88e7f1cfc0015127817602823afc81f0ebd44962a883ee90c320d443040d7801e035c08351238a620f7a890c6cd10be120288fc16d02151eee3dd86cd0faa2192590c16d016d29b632b8a6d01222c8288ecb651ffb2b2c03a8a5c96e32d9c3628b7094d729ac53b809b14a91d760ac80330146000c7fe875c8fe3062c15781148efb04541d887f10ef9446e12480cca23316a439151178b5e13a288ac47304a2033a889c3170e114446234857b0bc119a63958668a21f065407f8184a21b11c4066510b8d26160c38351098e5e0afc34786bea20f0c0c37c45c18b8216ec07690fb02ce44163c88772a17f008c2fc90bea20717fc1c551018b96173c20a50ff8a1a16b423185e0a1fb185c30c8060a1a31724868816aa19b062c17a812d02991e6e0b38533219a1e6a87dc4fd01da0442840c025210143e6393856f0d0a1bea87bc67706d612bc24650f5856214243b3c5c90ece0442879c221016543c61099030871b0e241c685ff08291fc63f187f0a1df21043b4c82b0ed143b62fb85f297230d9c01183bb07151fd60cc87f48e9b063415885090e9a0442586c57706061bec0a68af590e21e36415878c95af2b5c5868af5025e2b1256bcad7168204ac5c84feb86ce19dc7f5474f8e9e1e6a817d02f0cd52b5e096812916b129a616e81e4949b2b5c526807f14d12b5e03a807715ad43ae1dd805e8f13062c3c450e590da1d263a490e48f1304543c4814ca1d3007c007475183161d42873c18b0d821d4629a88170ea21e1c0a650e5901e126a3bdc48309d91d363bd874d10ae1ada871c60707191eb641f87aca1c30d3408987db0eef214c3bb50df8fb60d323b2c77710a61d923e9c74f0fa51f3e43b87cea1bb0ac4359811521b7215c86cc82b0ef5435e118866aa1ab01a400750d382024102858c681216143463c88820a19f17243b3c77710a620923a5c74b0ecd43363a7881ca19720dc3c8c8770f2142a6854880ea11f009c84747cd8f9a09aa864c6050d2d428629590a0a18f14bc85050c5833218140d850c381b61a52860d0ab06f542fe1e7838aa15742ac0d3476b8e9e1daa3c4c78910d61dd241ec74b10791fbe42a883f0fdd1ec63a787b0a17b009c1c750bb8702106285cc06b001d42de0d58208a14b429410450b5879e1062859c23d08be19aa858c2fd0df542be427886990d621a2856c67f0a0215bc35b849b101a213a3d2c01d06fe1fac3d281a8a1571e8c3f4c81f0fd11f363e690a990a621b2853c74f0ef942960d58620a14740cc42750a185b2403284fc067028942761728144a1371204403c003100e20d439f50999fda201284bc4e520514256033800ea1271cb42d985e0a123424417b82f315a94246565830115e5214627d8729054e0c8c3518850a11f17e41c750698b9241a424f508d8e4a159436490898b92422438a508b8b9240d4844d061104121461a687db0e92214435a5077855a1ca483b487590ea21dc433507785e21b2483b508783260c241978362a0fb41f42ac508586ba420e1a8821ea10317ec0d84a8981260244544507386ca118c2d3907f20e617841f08513071d17462e885d306c541fe2bc857b071d2a3e547808f15311f663ec834ca0e7118c83985e0a0fb122424586790ab941ee006806b074a110283cc365071941de38a9063a0c60d3283ac19903b941ce1db844095571c943948aaaa0e30b6412d506f8e9e20b25afc7250e522d7a836c74910a141ae0c9858902a941a6411880d90d62032414c74d10521722833ceb109963b1a832c2a10d520d3481a90638fae418643b88749d93144c071485d87c215623b6c85d0ed93afe764852d1d7d1f2e43587caa0bf11fc82ec133100a1dfe425877ea0b717e41c650598c4e194282bc247061a06ac0ff505585760372829c6270bea17ca0bec19102f9414631385f2a09f1e341a6874d0fbd413610c8ee4a0970cbc1715049906a1eda823c517208141161f883daa0870f6c7fccff903c904960ca851b024941060ca8124a07f0f7481ec7b5100940ee40f8862a073212c3ae47198e4a166c38c43a186ce0e8281bc7250b3e1c6281ac7250e3140ce4358788a0631cac334902f869a20f441f87dc90bf2014425885ea05b18142f943a7801a0e9a409c877102540ae41b87ff90ee1ffa814c367074d409e3d9882f90b620ba812c5fb20491cde0f187b30e6e20bc31e46378e6e20bc31b502584ea06ca3b7c8350edd3ffe7ff83dea0471d0c0f3473b8e76000a810c21503cd407e08b84f08e8f1d1c3dd47438f721d0600187430e8140761ef8ff903cd1d6e42e875aa037139408547f5804a003a3dac84b0fe91cf600e87b5034a1cf43cf47a58e8e1e9280cc79d0f65405e3f288029fdf000c7f781a8a02b0a1c264900ca0270964805847e9013207c4045011906a201a807c3b90c3d4036240825b2017202440f87c6a013009407250078f821e7642d879ca00b099412c475390b61d4a801c8350f8940061ee8fff80061fd47fec84b0e753fee7fa837a9ff31ee47fbc81f0ff13fd63f987e590b61f927f9c381081d3fc60018fef8f3a216c39a4fed90961ed22f5c5eb0bd23fae272848e8f4f21743d34fe9842e079a12ac2c904a93f9e22d823b0cd1) (ReplayFast.packedGroup 6 0x466e144825aa08b17e41dc904507451e7e3cf8fed03c946660f287c504b10a761dd83a485330a741a88298843b184410e5195895641e23cdc5970f35087610e8e8ca2ef12448a4d14906fd1ef62a9848c8e6312a4246421d8e6218448af801d07ea08748ca87a2843b00741fa919703e600740d281e3045a079418e81a905e20aa41fa8c1f18461f5c8bb87bd0fe608741ed80990005465e3dc91958fd23fdc1bd911ba2360f6a8c9c2871935462e308915e8e631844398915ea313080447b45458a7215142f04731a31607cc39891910cf2136c8c483b90746106c1fc85f907b61fcc3ce882f0c7a18ec37486630c46187c0e382c303461afc12e84ab0d3546463088f16a08b106c822838aa31f1b94385918d869e1c8a8c5d1572313184477a51878956122a8c2c679091d200e23e880510061ed43f283db22360dda8c1d03f090146068a4837aa2ff11ac339517d88ca19ca6f2c02d1bc945ee18b86e4a1db19d4876475f8ebe1ee28a5c289229544a6403847ca087124423f47318c22458c894860903e6308c60f8ef507ea410c39881e322ee1fcc1ee915f0a5a45ec7194731803a0fd43dc87b30fd23fdc3ce882f06fe0dec39883daa08700741fa81f303ca410c3dc87b30fd23fdc3ce882f06fe0dec398c3dd034a18ec2498497089e1cc42948b0ca2f700741fa8c1f22ee1fcc1ed841b22f6371c001802d07460f14663517b8836082c22183a31a9e0ea4049917986f602143ac87eaa2ef0c7400e879d0fca20bc0d481a506f618ec17882a9045a116c81851298c2244a28bac74703c545ce01183bb20f145c61da83a28dc70ee41d146e18dc617a4370516f804e0e2289ac1cd226945b610c81e2a2d71cfc8b4c491202211f28b3c6091b8d45960118732a25344a48b1c6091d1944a6894915f8c1e457a8b0c015225944a68b081f30bf20ee41d1841b22521e8c41983f907b618ec3fb86632022188c23e81c7092206940088732a2c313248ae915f8c123c028aec4bd22ad456e143903aa2b31e641a6515787720e928aac50f0d7d44a67fb880907b60fc48948386a2a700ac65f5151822e007c031514f9fea0f6a8a6c01d002a32fa8a5c26504ad45263f28002a28f08044b15145852a0adc0835143842a078a8a0c0f90ede1cfa89fc02b0e8144f63a087c704ad44ee80190f4a2730b7c1708362909f14740714825909e21a437b47c1904a1f0289bc25d04b144d600a81a4a2670f7c25e841b205144c629683a3074a106c25e83df207a4192897c52d207e4192896c02d0e8144963ab87b8a2370ea420d83a2a23319d437f86e4a22700ac05d80130e761d54042510f84ca401e12b90070351441e16b906ea1f700640d250f585ae437612c81e521af09740f481b2a1630d9c81650ad893211f23dfc21d0f7e1cd2846c1f707f218f283dc47d202e0dfa816c1990cea40b283bc41b07bd41962968480961b20f44114a8f80ae033a544c32720c91df6283877c8f3706243cd4a6d8642423243bc32120ed21ae3308a6c871b0d941c6485b831a43d2429c72921b9212e0c58b0c908f1c9c856484580ce41ea41fca89151d20d603591248fe3140c3f8474d8e521d32418c18d21f520ae3939106903f1ca485847e38e56435a3eac2b505251ade39486b68d6b1ca435a46b18e521ac2357c7290d5d05360c5814c8e2b1c9438a47178e4a1c5a389c7250e251ace39486b28deb1c9c37a46658e561992335c72b0cd504560c68114821f06340874111831a0442089c18d02251bde39386f68df71c9c37d46f38e4e1bca37cc7270df1199e39586668f1f1f8c3c7479990561e623a2c7d50e891f263ea87c88f0b1f543c247718faa1dc23acc7d50eb11e0e40f87828eaf207c3ab4801907e20023dfc83f0f7d20564298814901f214c40747ed90a61fb23e8c8530fa1206643588188ffb21ac3fe481790ee205a416c835108d1e0641a8780904f212c418475590961d52412c85b1089172641685c89047209c2e44821904a17223efc8230b911f7641085c8869b1f7c1a647358fba0d32001c73500051d163a280028e731ce40014165831205920b3c18902cd05a60c4816882c706240b140bf831e02fa0b5c18902d5442e2d8910e8e5b1cb488c472f8e5e442a886c72f2225440e0cb911aa1f3065c88650e38052438a866c365220542060cc9080a17b0bf487c5025804a4092859c56b2199423e39590b2a0ff0d9485e505b86ca423a7f3c36520fd1cce1b2905a81a3065c06840cb832e032a064c1970191033e0cb80ce87170d941c540cd832e03320aac19302a90fae1b483ea830b06440c2418183220602339c7330ce50e261b28388871f0d941c7448b86d6122a244c36b0911121e1b584868e631cac7f3438786ca0e1a1d2c36707490e8e1b383a2891b0dac246448f86d6123a1f3c36907cd0fbe1b483ee87d30da41f443ed86d20fb2385c72f0e151c8e39687228d7f1cc435f41af833206ba0d8c199036106b60cc81ac836706640d9417f832205fa0c1c19103051c8639687208e3f1cb438f471d8e5a1c72384c72f0e111c1e39787068e0b1cbc3825115832e445285fc365217d44ae189906a8fb7073c1a687db0f57214c3d5506f84b61f140f247e1869a172483787e0a253124423e47d78fae0d32824c34d0fc61f8281dc25b03ce1f1682487c49643)) (q (ReplayFast.packedGroup 6 0x45e2955c06300ba14342388362a55308f422f8668a54f0d9c1b492a588ca10fa3b2c5b70e4513ce158850902261d9405f44ef89e6173427752a38a1a13a2950c08f065205aa94fc4590ada208294ec2b10d654a6e2db8184a53300d40158cc0a52f14bc23f52958a26142c1d2529389c240a2948c5cb0bae1112947c1fd03f60bb2946c47d202f405c1be528b867616bc391472f86221cba944c06908720faa943c4cb08f935666ac9287084a109c7a052879ea610847a35285868216dc0c152838afa1c22940c6811bb535666ae8d57083e356293fc2430156033292ec49924b949f619f9270a4f71b8437386750e1549e61d1902924d3169493452778c02194293acc2d0ded1e163c287fa882f16041b14413882e175c20952738b661c82938c5b30e4549be2d385ad091d49b62d48720a4d7153c8c252698a1a43fa81ec3df207a1202933c4110c9d49962bd8410a4c7101c1db8362a4c30ce408185b10309497e123830705d949761bf925ba02e11fa92cc2e50279495e3f2920ca4ab009c06f52538326065406f5251832e065400f805ca49f16c40bf524d8a16492e2d68362a493153c1f64c4d80d218ac1f6477b8a161dea2e2c5bd0b86171436283211899491e2d7924586761c828f6c40923d9490e18a86490e11490612880d0a47f143428d8108a47b18542f951c5a1da1c2a892c1f7238a44940f141ad8bf606b291dc5e70c4148e62a78679091946c62bd8581091941166ea84991b9d30966129044a34f30948d85139984a469a2a2cc250a8944466129138a1ff30948885087984a43fa839cc2520e51786612908686c730942f042ed984a0d8a175c2eb069e0bb291bd21716ad2bce0958af2a46b47c4334523381b604f2855c01d21560df2844c5a3065a4222918c32d0e2d48be24c907aa45b168c19687e0a4572bf45a38129170d48a62a9813ea44f2d945668129162948469088acc962f2abc58b812d162548962418558a2eb02440479174a44717b42f786dd02761b7a910c871243f1e340a6521d8562142435a88558cd220f442a521b85ba079a90cc28504ad2c860338b20a42f2e3c0948b0aa42b139424752138a620b7480e521182562c52907c52d08fd483600e837aa41712641be4ff9a006095a413cff907b918ee413863aa41301a405b5207803a1d0a59bc06b0aa20fb23afc75f01452cae59b8b2b01de2a325a0c6c316814816013838aa40700741bf520186f647fe3f287b2a3fb405c23e51fb8906155a8bad17507b51eee3dd81e6a3f3260432b897aa3ef066430085f28e7b1cf40f251f59fee0f72029c05301a130b643487de984b30943068609185931de1f08556984b31dc3088c24a3e707c43ce90faa3e320f443e51ef85b241ba8f6c62907d547ae11e845f108219aa8f4c155061e038a8f3c58523cb0c240aa51e38af215728f0c3130409477e1228672a3bb0cf40c147bd8cf21ef28edc33723b30adc14a51af816e02c48afc24301a1456e16b915aa1c716cc21f4759810e1d643fd408d8c1202326f2c2f7189b1bdc299c8690fb10236299821d21c600a40108011011a183c3088ef51e8e0fd46128c21198e46c48d78dc68a671844299481b87ea0dfc1ee84910a421232299c21d21c600a40108011011a457c29982d71dea0fd440d45338cf211dc3608c4d07ea14cc3f3837f09221ef47194c4d88ee1b046708c4d189614cc8d88de50e7547563a181e4a1c7438c3088ee48a67209c3da8fed03ee0fe41ed853307b9438e10e808d23aa183c3088f0107f20f5c31690e31dea206e0fb801b232e0792299c59303c618f431d8569046211442998669107a206a8eac21d011a066431683d70c1e184478083f921c63bd416b8e33184230948e391b11a9e47546e350e38bf60dac37183b921c60e2c25284610829475e19982e2a26f44dc0d951d58066474e00d91aca3a3154c8c251cf851634428e6c30505c5472e20d9096a38f0dac84a51918aa61b9a046c08d23214116186823f06c52fe601591ac97ef2fe45fb8362a05710bc8158668811b0234308860f043a00948228f01238e075c77a8cc707ea005c8cb91c983ee078a8e3d0450bf606bc0f481e31dea0fd400d9196a08b411430351bd8d261b921bbc74303c502661bb87e70f6a0f6c20d8099205145a61258672a27741b435b5063822e038a822c3670052455c82283b9097a1fdc8b490e29007418c38b47f58f6a0f72046c08d0c22181e3078f00811b02343088f17043a18441b383f90c0e0f742968d4f1c66019c3fa460786ce17ec0cc8d4f1dca0094401800f00ce38ca046c6070c220232401c7fb0e8e44ec3fb437786ee0ea41d28099897a200a046c08d237a0f6c20d809907460f141d48ef5198e005c8c0408d8fe61fec3a991bd011947160fb8084a38717ec0eb83c50c45470623e91bf875212f41d2408d9dea07dc00d8085011a1d128dec3f51de9181e044821d0052181c1eb86e322ae0ee42d6838b237711842225175a2ea1fea8dcc2d7207546de00b8cb2843b182410e5165879e45928d8c4e5212e0e9423191b0a36b005c016873aa3670fd41bf51b1874a46141e08544a35f00b48d6c73b23021ed488d51ab84b646a6801873ea34f19e4246848b09b615128d2c6e50dbe0cec39651a38dce1b74185870aa3430c44385519f85721afa8cec3bd0745) (q (ReplayFast.packedGroup 6 0x57611e815c82c308f428482b106061bbc0aec16102ba1c461a690d902211bbe181857708be08f428482b10fc2056c42d45c38da20de40ca8aa70326065c539819116722dc42ee835f0e22170c15782ab16ba2e0430c931517162b5c22f85a30d7e0654553819315da064459c81870cfa1a443478b89242e15c428192748da30de44de89bf03222ce45b8819306b61764392872717362b5c90b86d12389170e1bc90a50e22170c0ca8aa703262bb40cb8a7303222ce45b8818706b617641b0834d0fb2437c86c891710d21eac5c28b5516ba012c3f88b890dde1c2c90b86170aee20ac0e88b8b033618c41048b6696ab0de485287110b862d52852c1911672064c63dc32d163d1c460c9837915da064459c835b0bb20bec1818b810e22485a5aac195154e065c5398187069a245c30e8b84922f43642838b088ddf19f434692170aee1bda2e1c19714e608e411e8b5d0c322e2a1bccb71032e06440c38a910dde04a417a8a5706f2170c2de85030a0e14245a78b4316aa245c4088b8f209208e411e8b110c362d4a5c7c191055e187458848118bba0d7c0c888730d7e19f43468810922f06440c98321163d0de60c886ef0252064c1bc8b11122e2c7e98a8ad696170abc852491795220abc0cb81910252295c17a81870e4a0c84852437983221bbc0948a9116e2245c1bc82a505620aac5978b551652186430a8b528e231a3c38546158322064c094931515ae065c52b845f05ea17740c39109233e2e3c5ab86e10cfa31ec37b886f10e220f4414871125510de6377812903220de418e8b1f06c20d5411043798dde04a40cb819114ae177c1b08379047a18521bcc6ef0252245c0cb819114ae0bd4548818721be1ddc5848b4306f218745aa48118dee2d5a1bcc6ef025206441bc8b291522065c52b8187122e0bd486f877716122d0c30d8b5320922044439835b0bb22c2c385867d0d262d3c2b890b686f3061c3778129122e0bd486f877715220de408a50b7822a01d424f804100924602585c6ef05ea04a45b8819103260d6c1b08b8f16ae20ac37b86810c622ca485b8b169613013408a491783221cac3948b530c322d5230ac67316a50de6377819102522a440cb8a57008201243a287eb009a2d0c12e8915122e2dc42ee81930bbe176403a922b16122d3c1bc838118a6103c30a862b0be643b433c84ba9613064c0ca849101c11bbe0c9835b0bb206543778b0b0e162c2495bc68f0d1a0382852c04b04724adc08a4b0983261bbc5858a9116120ac428490a4a62f1a7438a50a583262c2439485d906b61c2c33e8191157a0c7c0cb8a4b030e177c1b085f70d6e19cc42c8b07047a412417982f115a6429457046ef8322064c55e831f15220bdc98b8b090562142437786e9262a1b82377c19303222dc42e9835518e61c8456b819103262af42d18727032e292c0c3931b160e08f422f90490fc2216437786b6a637177c1b08672a62f1ba454893150dc24c5a98cc69116014c5e5b88c730326065c5258191262e2c1c317863124562b4c85a8bb5009a012c57b861d159142d62ef85d9216a065c1ad8361032a01940eb8208a62f064c0cb8a4b032a186430b8ac900ca012c5da53158ba60d543914b718ba60d54360872116e14c4e410881509ad2bc60c88193167a04ac5784af38322064c5794a838322064c0ca8a8302562a32988cb0902522d525c7c1290aee2d5a548c191032606545488129150d2dc62ec835b0d821c240cb81910326177c56b930b261229cc9888b8f046a08f45b8916917152e3e0c98aed0bb20d6c3608709171e15dc18181911672168c1968195154e065c5398725030e4c4c8248881206a4c545c5869d171a185c5c2845d0a0e1f8298ac1872092210c0cb92a914e54c4e0c88b390b460654553819714e61c940c382af05622d745c686191716117c30e8669170a21042838828a62306440c98ad70bb20d6c360870926164c242ef83610ce6194c5c5530f8fae1f3c148530d81d60a948ac816aa61706440c986c90d8a48da984c19103261b0c579caf3167d4c1e5fa930587f22fea8adc21722b54c0e16d853122461c3c3fc5301a52a0d8a88cc57b22314bfe0f881a4a5fb169427540818316063c0404c11987609946084103820616c40c052fb89f216642e452f988120fb297bc1f303c94bd61d284632051406680c81a8a5e70c54978c23f03fd1d7e3af81e6a0bb4ab4297905ca5df0fb423083eea5db189c33a86fd0dc94bae0118388a5d307dc1fc8826a5cf0dac33b91f6a5cb00ac2128ffea5c71f0c402825908fe0974970c49101c94b7e101894ea5bb16dc390483586d220d42a885e9091d4b6e1db9078a49b118433c91b10cf24614926848c90bf11fc42f86caa5b347b42d383eca5af0ee42fc8622a5ab088405752d386be06441aa8195052a0412806c4cd20194b4613b80e0a59f132c142900ca59b065c0c880b0a597065c0c8843901614b26600860917f94b1e96186130c163082962cc431897182c62552c398ba183460b52c198b24afe3058c6ca57b05340b387910f0d4aee5f9860f18014ae60e38624a56f1ddc86f52b58b460cb40b452b386061bda958c31d06994abe248825d01c149fe233927ea44b15e42d29224a55b14bc2405103878a0e8a5f0c05d00c611c4881420798360a2c5f0420384060d64103517987ee) (ReplayFast.packedGroup 6 0x11646164a67847a117c8174a658326065c5258aed0706022c11a823d15a619144df4a5d8ad21bca52cc6432611293622f8b0d211d28fe1c18a4d01164bb433e862d0322064c0ca863715ae4adc0c98197148a2a0c0ca8af3261215a4379886f107a423c57786190c2e28fc5634a4d81164bb433e83830c5a065c0c88193032a04b40978a3d14fe18dc56b86c90f962b0c17b86f510de20f48478abf0c32185c51f8aac8f9706540c992b684d706440c9838301164bb431b8ad7157a0c7c548867d030e0b3c98582db0d1e2b8415587d90f9609aa4dfc19103262c1c0948b5280cb06440c983830ba60d543908ad71522065c0ca86190c2e019452689bf0096014453a4a4d8322064c5648129162105261578149209128fe032804b137f2ed45d9870f175d20be1c1882f1719245e1c18191032648da417c19103264c42412c2d7050e266a3a8c23d0ccd0e0e0c8819302824b220d5c07315d105760cc90248117022c0ae8191032605045fd819706b6177c2ec8361040a07dc0d58415260e297a0d5c191032605040ae808b06c20d6c1028bfb03ee065c52e8a6507061b0451f82f50ad606ac2cb83d70ea10e0e0cb835b0bb21c2460186c714cd022e0ae8191032605045fd808b07e24c145fa882507062e7c1ff90bf17e120961f8835b0bb20d541f683e90c561c24601927317f6065c0c9835b06c2081403a81f7149a2b4c3618ad4870701a405d8bb6811706440c9814102ba2fec0fb85df0bb2209420a835b06c2081404540bd832e06540eb805c811720940c88193028205740d585df0bb2106404580bd159601bc1c181e50f72065448b8a9287070654549802307062e7c0268b628117064c0ca8ad3152e01bc045882f03c61ee44df802307062e7c0268b68937f065454b89178e6e2e7c02087408e6f065c0ca83cf00bd022e0c98ad300de2edc047808b06ed02f60d58597063e0f5c0c88193028205745fd80bd176e05a43c98819092a1cdc417c069032e06442e244958ad21b1c29a40bd82ba06440c981410356165c1eb8bfb011e02f40f187b90f662024417863d0d8e12543158c02897f075c0d744958322064c0a08c0317320d7c0c3835b06c20d5437485690dca14d433a8679102e2ffc5fb8c010fba125425f847c904b05740c88193028206ac1ad8361040a2b345b68b650ad6165c18f82f5104a439c1ad85d90e12300c3638b6e904b45d40b487930f5f40cc0a646378ba60d5439041aba62a06440c9814102ba18dc1ad81ab032e0d843d78a5900e6081458c47af8ca62ff2378c7210de21b1c3628b588de32d0459c463782ba06440c9814106b6177c2ec83610c6e1c24601867316762d4c3638b5a8c6f06441aa86f10c6e4c6c9388b4c8c6f1bc40ae8191032605041ad85d924f61b8431586e917ea2fec98383db0c6e1fca378c15d0322064c0a0835b0bbe17641b0931524f619cc3158b5317ea0f6420a8b48835706440c985df06c206ac3398abe8b8b082c05741ab8322064c0a0815d17fa4c543298ac482bb1bc40c9815d035604bc0cb8191025a28f498d8abf08be08f4395819514fe17741af835b0bb217143858ac30ad20bdc98a8ad706421ebc28486bf15811ebe0c88195032629fc2ee81870fc20a941588ab3233e2b022e2c6f1032605740d5812f032e06440968a3d26362afc22f823d0e56065453f8b71030e19f43d78ac30ad20bdc37b88711052140c2848abb15821a4498a8ab115ae0aac2e247af8bb20d6c384819302ba06ac0978197032204b451e85df06c24c5493d862b082a081455b8077162d1bc60ae819303221fc21bcc72315ad06ae0cb81910bbe0d841bc8a530356117c3398b3a8357177c1b0867302ba2a0c0d58af10a12061c0c8819306f22ad42b587af262a2b5c2ca88291082065c5298b3b0ca64aa2377d0a7022906ae3d7819106f205740c986ef0de206ac3f8c595163d1ebe0c881930e4a2c7a378c19106f2057454185030a0e2cd45988191032e294c0c98ab50bbe176403a90bb16651bbe0c8819714a6082622f845d1676185c59841ab82ba06440c98379156a15ac0cb8a531506061c41487df0b9221c43d7880d214e06ac59d86190c2e2c3c59882af161106ae0ae819103260de455a856b032e294c5418b7106b6177c2ec8663047a1bbc33e870b15e620ac317863116662c5c3788b3503562c941558b0921762cc20d5c35b0bbe17641b08209083217ec0d583810c451bc60c8819714a60d6c1b08685164a08240cd81ab161e012c15781d08ddf06440cb8a5303262ad41ad85d925662cfc385868d0d1e2cd459282ab161242da1bcc15d03260d6c2ec819506f21c2c37792b715e11bbe0c9815d02564c6c2cb8191262a2b5c39285d906b60de4385867d0e1249ec3158a83056214242f186ad032e064c5228aef08be061c2ef85d90c3e1adc42b88290ace15945748ff315d50de60cb819302ba04ac522931b15de117c11e8191262a2b5c39283790b2e2a0c5b8818715e61b842b48c730c6218bc5658ae90dde2bc415885090fc220a437888570d6d1bbe0cb8193148a42d45da804d00962b9c30e8ac686f3064c0c88c7a82bb0de42ef836102ba19cc5c546d18b4648c22e1c8250d6d05760ca8379154e170c5c6850905621b440c98aed032e29cc0c88b39030e42940a4815d08be08f40a5c14b0fc1)))) (q (q (ReplayFast.packedGroup 6 0xcb40af84590b7e296457442cd847a117c0af415b8706022c0a492ed00ca149c29190f718e105260cb819300ca0e0c30a812b148a2a0c045835b0bb2056c2b485670aca148c5798ae915d61c1c320814900961b3c563414981160e0c03286150256064c0cb8a4502922bbc31685c90112023c1668ad88d9f064c57488dd11b6065c522804d009201045739181247a0e0433c8c468b93065c0c98a4508be08f405f876923d5056e0cb819300ca0e0c30a812b148a0524577859702962a0c2848729011618b40c38a4c8293064c03283830c2a04ac2cb814b15061424394808b030e1b840a48ac70d9e172485381970326291454182b10a120454026815a8d9f01941c186150256064c0a48ac7032e291422e815b8c362b9a0a4c08b0706019409586e1032e064c522859702962a0c15885090e52174c0c8818706aa1b3c22c8ae90c862bcc0ad86c10d8605220adc12b0326065c52281871506165c37086cf08b22ba43218af30c8e424402582390c5a16fc37c815b10da1bbe3bb81128dc3064c2b4856715e6190c57446cf809608e40afc15f0b921dac05f45bf832e064c522862d030e16fc22c8ae90c8e190c8488af3209221cc37c46158706022c0cb81910326294c55a93150c2a116422f8b33154e2cea30ac38300ca06440c98ad70c2a165455a856b02962a0c2848729011618b42ee85d306be061c1ad85d906aa0654414887110562bcc38386270dce19e442d80e7052e13b4595461586b617643608707261108260c8819714a6061c30d82088b8f013422e826b8dde1722104ca4d1675052e0328383011618b40cb8191030e064c0ca814b025615ac0968a53151a2cf4135861d0c322cc41048b3b0a0e1cac84788410fe220a2135c0650706052c0958191025a2cf40ca8a8d032e294c0458193161e012c13592ed0c6e1f2c56b930924a22ed2135c38300ca052c096819102562cf42ee835f0d7d052e0328383029609aa2ddc77702290d2600d914884d706440c98af1025e2b020a5c0650bba0d7c51f86be80cb0e0c0cb819300ca2bb4525826b047208f456489bf0de20194135838303262bb40cb8a4b047a26fc2dd823915920d240c88abd032a2a1c1aa85090296044c07380eb0faa2b920a5c06504d6299448b8193032e292c11a8ad301160e0c576823d137e191c57e8573068e18b43ba886902961be20afc15902be433c08945bb8326065c525823915920654543804d0c362bda279c83d0cd509ae0c8819300ca204413542cf8a120ac487042cd86c20d54112426b8c2a064c0328aed0706064455e831f032a2a1c0c3835b0bb20b3436082cf0e0e19f431b8ad70e4a09ac4178509056244ec86f42cd832601945768383059a06540c98065150e18540cb8a4b09e6012c564804d15ee187441782b10e522bb40c88abd063e23a4475808b030e0d3486f879920da16ec31385c70d9e48f22e3c19300ca2bb40c88abd063e0654543838306be061c1aa8ad70b4605ac98680e70dc116ee0ca819300ca2a1c5648af70c3a20bc158850906b61764383867d0d6d13ce30a85c7032601945768191157a0c7c0cb8a4b011617741af8187017e1da4279882f0d7e16ec88492ed15c22e6c178834c89e7064c0cb80651496171c0c88abd032a2a1c1af835509e6039c07586e1852e2b922ddc1950326019454382ab0b762b8230ac5c7032601941c18191032e292c48b86150ae615bc9158b0102964c543708a57155a1d8c05f4aad832a064c543819714960134024804115ee4604548c38118a51d8e0a5819300ca2bb448b82f70e4e064455e831f032a2a1c045862d0bba0d7c0c387630ed221a41a686f5056219f435f882e94af06440c9806510232af40cb8a4b06c20d54044808f044a2b7a30ac9170c2a052e36085d306aa06440c98383122e01940a58aec8c2b064c0328aed05ee1c9c2e38191157a0c7c0ca8a870706022c31685dd06be061c37c887110e6412415882ab105e2b8498a8ad70b4620a428193190d7d171e0c9806515da064455e831f032a2a1c0cb8a4b0706022c31681870b8e16fc22c845f245626fc3238643122e424430a86f910e6412415782b115921bc630c882e8c2b0e0c2e9819103260d54360814b8d8a05263908ad680cb0e0c0a4861502960b4c032414b832e06441c181490252295c045872b0e4e26fc5ab8643029518560cb8191070605240948a57047a26fc0458193046a2c5c323814b80ea2d1a032c1910706052409482f51522061c0c9835b0bb201942de85030a12141c5a7882f16864c545c78ad720922044360930b0d1a1c1a032c191070605240948a910326052c15282b105562cbc4178b29262a2b5c2dd86e12616019430a89be8b771774884414b830e052417a8aad209221cc0cb8191070604a452b808b0c5a174c0c98355029616ec0398075162e48ac32489170df21b043784aad832e06441c181490252295c045819308b2117c91589bf154f191c0398b1694e715dc37d41618cf217ca0a4c19714e605240398b668293065c539808b029208f40b04a978eee04420a4caad122e065c539808b029205865c58647152d05262bb8727032e29cc0ca8aa703222ce41c1808b0c5a061c0c9816108be20bc852908f108620f40a48b5d0c3a4c545c28ad70a0e168c4114aad832e29cc0458649152f01d45c34a758df6) (q (ReplayFast.packedGroup 6 0x2bd42b550658aaa0fb282fc4991735411e0ca835b03260d7c968503f9d7240be3068e86a04b3bac3068f68969b1d045a650198072452231dc63b06fd402e1fa80989ff307cc7f9c03304320dda7a9cedf1c4318347a94c7b826603cc12d4c738f0204ca638d131005a0f146644bfb878a44c255fcabf22621fcc1d49256976b1e2c3f683b0975f0cdc10f4b9f82b2417a46ec8dd06fd245e2af891697371d145ccc80b0fd62c7a5c7c60d1c412e3690188dd91ba11fa5c5c1f3168d2e260198744922f4a2421c8916970f09441278060970b0fd45b34b81866606025bfc4cb245d2dc60f987c585ae2d1c3e2900496df0b640f34b6d8092436c0894b6985ae47525b3c52d207e2d8e24c920e872f12641cb4b5d83ee07925adc01903e23fba5acc3ed07e2021a5abc3ff22912d3e580839d85ae2d3a1cbc39d072e4a32135c24d04d52d5602e90f900c5068e3ce81a2813f1d6c04f4b538aaa0fba5a7c7b903c92d363dc91429693395c16b8f3e8eeb20643ba4b4785ae07925a1d1fd24052d063098b3f8c163bd259eceaf0c1a3a1259dc7c910c92a1e01d84cb150d2ce62e585d7087d18ee31d87e6966b00e410b83769667428c0244b318dd21b72597c33d03011fd63fa87e6900f14b423dc80708f52cae2e585d509d52ca62d391e2964f1e8c592c7e91fee446c9064b238fd2202458fd1c106f92c6627283a4962f2c2c6a94b118c2218346ca4b0f87de0fac2d2857b0ab52c366a884991a952c2e3048d4e961309dc18780de960f051c0984b0180761d0257ec30504ed2bde15e80de90ef062443b4af38dd61b2a578d00b08f92bbe1d690aa9507184c54140f585ae1f243a280f504b52bb68d4825895d71cb436f4ae9875a4602573c3d100c12b9619782ec95c310dc9494adf8bca2b7a1e1c3c307492b7e26d929509152b661f792ef24952a6e5bf8b2301da2a6a56bc5ab02fd2a762b9882895172a2c59380eb15392b5668882d71a152a2e07980ef15152b4e20f8d80959b0cf40c24acb832a064c06e4ac989b60f041d24ac7958e355a0d3c1a71ff21e82563c60b1ab92b1619f872090b31d3c42c47058afa1c12561c5ad088d1f06296913108fe0ea480b468b8f821a2a560c52d05ae404a55fc52d07b92af640587eb08fa0e541be4abb8c22365255acd4f0c16351a558caad1a9d2a465488d30955b184c6bb4aa78782137c1d24a918c1a34f2546c6091aa52a262bc858107d92a1e3a2880b20c92a0e3078d5294ff153c2df924d07dd29d62bc836294db0f141d24a678a5a4002532c26524312966403929694af0b5c8d4900494a707cc80c92f6949b156c0204a4b84ca0b6c2979012948b41040928511074128fe122821e937f037482380e491bb148446e4917a4f20fba475c03b099644a246ec3f107d921de392922c90b7063498648538e4a2a22425c72b14990b3e0c682ce905f063c533482b831e2c2a408c18921111df60c6877c8fe3165453647d58b2a21da0a5c31b029502f601080bc8f9f113c97d47cb831e4a7a3bdc3b524c51dae394885a8ec7063442947518cee461a0a4c23102911cd600c92fe8de3102496c46e183324b7a36dc7271095012628480488d9f117c3a8469d8aee4aca320c62925f118de3018027097241e230ac03725311726284929c8b8f16943bd45bf8c5649222b5c5771055158619b87d482070ce4081455f80d24b2a293c5b3254d148e1a092dc87070d0494d43798a1e467a1a3c47324810b362c392428523162c886426b88ce0332104c35306ba0a4a0afc5610b96157a0adc23f043d052e17882a10e69052632d86688117044c14887cf0ee5019636d82e480930ac435a40418ba606440c9835507060de40a5838300ca01040968191032a064c0978a7f056214240cb8a3d0e52022c31681870d9216541908049158615a417b86f910e221cc414904908b2117c11a8ab7157e191c58b404980820c84032814b070604b40c88195032604bc53f82b1032e28f4394808b0c5a061c0248567156e190c3248abf162e0bcc533404981160e0c0328041025a04bc02483210b2a1b240a58191032a064c53f85090e52061c3ee9061262d01260c98197032228f422c845f156e190c55f404182961ca403283830116065c0c8818703262a0c28482b102924bb4020812b0ad6294c31b8ad70b2a171c032819103260e0c045814925da0104095863715ae16540cb8a530ad619f40a58a830a121ca40c3804908b220a442b82cc809301941c18041025606440c9808b02924bb431b8ad70b2a065c529856b02962a0c15885090e5218b45998049154e06440cb8a53030e2cec22f826a80930644598819714a61424394804b04122c3a020c08b02924bb41c180651506065c0c98a4502b60134024804115ce057c2b385650a4e2ba48c08a9115d5057e03283830322064c55a8197148a2a0c045814925da18dc56b832d0b2e19f40a582b10a121ca40c3815f068e215c42c88292092116422f8ae915de191c3219090868f1424166c69d2539057e0c98197148a0e0c0328a8302b60134573804b158e08f430d8aee82b706440c9838301160524976863715ae019455a8597032e291433e814b15060ac428487290c5a061c0ad82cd15de057c1a382351596191c3228ae914ea2bca0afc193030e2a0c0cb8a4503222ad42cb82cd15de) (ReplayFast.packedGroup 6 0xe407c84bd098e0e941d48b5b0fde1d1439c80030c1a460412f826105a22e643b6879d07f603dc39a81c90fc229b45d840f986d2003c2f68285007203d407c8497092607c45ad873b2136450412f826116b31d54290878916b12d8e5b18d47006630625b1c03918311dc61b48b63001d03e65c6928d16861dc43e4845501f2095c155877c973f152c1f74b638bda4d0c5b184cd173e17b49a18eb11833000c3ce873b1fda1d540f88b5b0e6a02040f181e504be098411681b7063a30643ed4b9f80723c125b1cb63173700e4142907b0e8a450412e880b021a11f424880e296c717b49a1847701ce13bc14c8f050512269a585c2d91e0d2bc610a903a949b0c1c17148eb8dfa1b7207ac0f50c2623ac57885fb002e184c52681d71603183c6654af1803a183c74748eb81ea184c01d84cb26822a1c788836911d60b5c580909b092212643dc87c70a5e3cac12c8f2f0bee097431586750d361bf47918b8b205a3a3a526c011036206bc525c25d03d2245e16b82590f863fb45a340f5803603d23aec52d1fa503d607a932f0eba245c16b8a4b201a14b43048f0c922f292c266828924920d9c526862b21da245c5854a4d949613341449249218e4d1c881930b005a3332525c03926151d7685a82d70eba3c442968c7b22611d7616b8367149614842978f2f0c5643b4005891707de354c20d875d1e4d292e6398c7b1aa6478c66547c18c1a3f8a33dcff1226903d600d8a4d1496126433d87c101ea4cfc85a8f1081eb126499f84990c5642d407a83f12512354c0198b9a949b292c24c8a4d0022007400b933f1e0a3ac467782850bf6441a526ca4b09324cfc85a8f049497292c00d934d15e229349854af1899a0a249248af1005a4c2a578d0b51992478c6a84a4d807231c47874a4b9f6e1844781467b803619ea42fc80516c519ee997836708ee19ec52590b70932293457881990bf617cc8cf84990c52217c99f8fe30c1a3cba42fc4990a5e0b6c5cf885f248218343758f2295e30b5c92090b51d1d292e85b8a4b15e242d479750b7a69a133414490c7216d4d3685a8f2aa1d30d9c874510783ae06bc0f49106a69706648294c71807231c285bd0b51e5941ee01c90b691bb202c3f588dc922f002c48b40f586fe41ec07a87ea971b202c3f58b8ca693075c8405331a3824cd25cfc2db0a5e4a5c40587c904b60a147808b9f1a9e10e48819331198d2e7e16d852f173d43561b490d4a68f355421c8f06a68b10e41d1534380d2245a82cc6fd20b14a3600e928ca0cb18ac8324b538c562d4a9a0c03b26154cfe16b9240a1bb3fb480190dc81ef06240c680f6a4b714ac92d533d88d64cda99dc1c70c454ce63129337849e19ca92dd25b23654cd600d8744a66705ec0584b3b8d561a9459d825aa663005c63d5109a006218412c91090d954036144900ca65f462c782932d8c1a18447d94fa19f42183477e4fa78a5e3e9a995cf050c163c9a994c60f1b7d4c9e37e864aa64b183477453238c123a6a990c5af0e394ade31492b6a63f3b9498ec6091dd14c663048cd88f771c3c3dd4b3b96761b32763d3191d8d4c6e10a8d8aa633182476151638c22458a98bc2b505294c561a08722a6230b6c3f751638c1a3b428a5d1631d1d2bc6266849915e2452a986c6091e5144c689883c519954c2e26682890e7e426c3b7900301f604bc8cd53098c123b621e1c4df07854c1e16c8033260b086481152ff85b24bee01991a923354be633a9052a5bf1b74372833505c5453e37e914f25d94b7637e869a8437056410d8b1aa5b310dc814512d802e44b2968c15902654b2e3e491c0a36b0fb4020840b06c51fbe01c87eea16b00e485a4c7b805a46d439f909b0efe400c63d52c98582410295bc431086e0d8c205853f07d94ace1fb8098a2671d1484d87fb22654a9e1fb81f1104d2c7e24c8b1ea3570b648d5529f85b2407294ec6e90ca1204e40984d89497126452550cf8c1a39ea844c1bf04b529368448a4ca02f00d416c90ce949b126480b8b6285cf0d542ec835b05ce293294dc52d1e254a663048ee4a52716bc390519fa33e18343088fcaa33f467c786527b8c2249e63068fd6a42f485c78b51fd8c1a3efa8e2d1c523fa39e2907d20f1b3549d6144910ca4e30a141448f1aa4c718246b05257887240a2924c03302b2492439f525183e6441a639c03302b231cc39f524d80361d023f0c49709261f82925c6091d1d49263b780faa1eb1ee487a52438a560b6441351878e7e1d048c35241899a2bc48cd523d8c22383291bd035246305ac88dc74f11012016402911b101548b625b869a96af006c5ab522b8c223b4290cc4bd14da32e287ac7c721e9485e3048f1aa41f18446d251fd8c2238ca8f5c2d91c71478e21c9102a38b18343048e36a38304cc078825aa33f18247885187a0061ee487a514f8dba450e19a8722a2531fec1ee511b9fda1f2487a510d9b4a0a1471b51098dd244220b0c62b02c1442612e869a9fd33fa401c8742a1cf182466a4b4d806a2d32870c33f24e5437e0ca85d906b6064c1af85dd09764b42867c743204142ee164825aa16f0a1489e50b585ae1fbe14291aa86fb12441be43b18d6a1fbc1d850ab83e6078a853c6091f811d7610c875ca14b453c90650a38432079a848c43d086a0d8a844c3a922611e161ee878502651fd63fa837e95eb))) (q (ReplayFast.packedGroup 6 0xd841aa806925a92f561ad835500d60b8a032c35b06aa01925dec193032a12b492a4b7d881243321c2c38509192bbe24c8aee96ef401400a91a896eb426c3a085210f8e42ec0204b4b87721cca54cc5dd0bb212ec0c9819501be009486f4a6185ce06440c9835b06aa0a6c172806b02790b9e2e982e694b700142e9819103261764020813d0ab129060cb819114c22a64520807f149e026c52d4a41832e06440c98a41013628f254cc191032601dc0488075155d298652380751531291e0cb819314c201fc5234a7b8996134c63742258ba6177c220819703220d841aa8225163a2d2c53d808f16f92c7658e8c5726da317258ec421084e3192103c207258d2b76174886b05352ae61428c3c953306440c98add011e2ae231fc67926950ba62e9835b0bb20d541744207840e30843088c748537174c1ad85d906aa0b942ab8040840f0a6c103863f00ce0e9a435c19103260d6c1aa922924b10a6e1b0835506ce4da42e9835b0bb20b8c020855d0ab219e414d42e985d21574020463f86c20d541108197032202bc1d3c60d17790a6e9a58204840f174c2ef8089088a0d9c9b485dd25a6081c8b4863f23ee0e9c33c829a874f174c0c8819306b617641aa82e50082155c2ae8485074e04f214dc4ed2051081e1aa85d30e4608642ef8089088a0d84110835f0322065414d820715322c745ba80eb17ce2f541438bd8840f0d7c1aa829b032e0644212886b18d2081c5bb536d883e10945e2536b83ba188a004c007001217ca9b4c36106b607fa33dc02f0cf54d9e265909aa6cb009413a8acaa6c70b8c0205361827e0b8a9afc5dd032617640ca8acb01be09d425d4ae98ba6065c0c885df087e02c2018c03115d14d7625884b506c54d6e2d684ec909f14544275357804a17ec9ab535987ee1fd29abd08124be06ca9aac51509154d4e288851709154d4612680d0a69f35246a7841f1a8d4d3616e82d91c2d12fe2fd84bea68f142c2c183629f4f0ce4084817e9f3b04240c048758b361b1438a88750ded396e72d8e591f4e3e7272dd3471f5a14c472d53478a5a14ac72f50b986d242e29a0c3d90ace47c63ef88190a6910be1c9842e8cd319a48f88716916722ec457c8af001e22b40ef88b0915f22bc0ef88b2917722e445d800ea67f0c4c0ff532d816e0332985c24703fd4c062368410a56f09240ff529b921e243400748f991ee23e400749039202240c00750afa15e1ada887c473221d4a3619c9316a20f0c4c1768247220d478612391e0a20f092402e44a7894e441a869c2b721a54a26194816895cb0acc5724be1803e045c5f045f78bee12bc8838677091616947f884f095370374071858502a92a2e5458a9a9f1717e41e386229efb15e42d483629c3b38747be852d0a5e3e127becf8b0a623df270ece571c9e14ac7264e1b9d7e389c70e852b1c353afe75f85310a5e3ad278ed301088d3c267948e330a623c32717ce2f1e3a38c42988f089c5f4a24297852b1c5d4a2694d8e38a18f2a2486352418af60f842ae52199c6605646e34eaf9b6a3b442698eaea3c713bc276850d074544c61789130a2f3162c0aa51358d4636da3e9c7d3110144c615487d6a24f16d4054817ea21f094406651078cee1232875c64f0c960c542c18706a18f142c56c50c58af2142c2d28362a16f415c3114bb1976241e283dc46b0c3d4196232861ea07327bc370863113d540b600380e29fe3213c34c4fb787ee0f7270ac62519df187c127907498f74bbc84983ee98e30bac1728333027d308e07f84ec983316bc3734bb1871e49a42464b9b89324a325c7c5ad08892e362f382bb057e189220bd0790716142c20b4b6383f2252a5acc13d0b56050a5a9c21504323c5a46ec97b128618c44bf47a9a072449a263c2d92025020600d8080838b126446e41ad84ea4312040c613010218ac30686110fde0b647f1408181020a1401c8b53042a2d3483d874103d209743d481c5038e06b2040d1630102131c3068611003e34025a9c6110c1a3ecc9a18d9485070a1401c8282967b44140b440818c26020242dc32510b5214e2cd8852961b01ac95b484b831e212a417c72b105d29fe00d917890231c94408416186d205823f0c62b14fd1e9e309932c829311440a446f18c521bc23bac02321d51dc603590648edb01ac5a94081a2c60204263c1cd050a00b489687ef0f461ea489a81df0389124e3068c8c85071ce483d87a7042a07140ce8b4c81f70af413b408181ea0204035806901f6385469181f11fe638ca07dc0f5171e41ec3f783d701ea097c30682d901f6133473c40fb80721cfc3b7874510160a1407a909b228211f407d84970926165c29a87750229020607a877101020a0c7428d311c2a32cc0198b89220629b474687390e76202c20d84bd04321d6c7f6848103ce028c29082c902ae0512141c081167a183490c8b9a81f30a644b340818ee22d8c07c8081097a07c45368c811fe6331a040c0f906d2003c04081f1200e098412f825d221e17b407a80e708ee0a0c24b8493098e00cc39d909b16b24502263c491161a1db464042838bda039c23b8b99251a2d0c5c483a907e235441d183a507da171c26340818512354c141827d03e200cc5ad873b0006098412987551fda1e740f080810e6a08641078c230fb51db68818a6d098f10dc2f785e70d321ae427640f9850a) (q (ReplayFast.packedGroup 6 0x3a4076917516ea2f0c6108c468c7f019461880790326065406e867d04ba2a642a98041059246622dfc06500f207c40fb8c091892293c54c80a386d618fa050c0650142007c5d340a180ca31141038025181200445f18c31005a458400187a30ea6028462483f903f243ec51c804b010902860328079149e313c1328b5a80cb006c5f1835b06c201942df80a102b2218c0ff8205014600949af40a38c0206640b08078814301e4032886b00f201943b88be30b7e00cc315835f06b60d841aa8bf701460284422852117aa0102050cbe300661ce43ad84bd09962fcc1d2902917fa0ea420d82191fe6460403b80a081472f8c01987390eb60fac1f6841b0a4221145fe82191fe6028405181e900ee03b451c484586aa0d6c1af836121362fda2dfc07900ca1dc45f1835f06b60d841aa8845176e01a42af8c4d0b7e2fcc2908bf706eb132c1ba484580f201945f1884500d221ac5e480f5177d211603c80650b7e21145e4855f2581211603288450abe0e9a422cbe3108a13342658c5e908b019403c862b07da14842e2909a86eb00ec84d4255908a0e82032c37517c60d6c1aa820710c628f451c80e90e8a1fec0328bf507ba0386290936280cb2f8c1038863147a28e4074807900ca45dc3de406597c6081c4318a3d147203a43a087c701d606440c981952292124407080df04ba001452d813f04aa019251ec20706ea01e40c88193032a0fdc1ff8bf51496318c5278a992452154c0028c3700820374164825d15d9218e51e88629473064c0ca8a85032e065454a8073147128f60cb8191032628f455b807314a928f60cb8191032601fc03b8a3c86eb0dd403c820714c2293c0ae93350ff606440c98a6907ee3edc290852d242243dc0f88c0c94d3064c0ca8c6318162d5c9578b5a94c32984615904694c30dd499a87eb00f217742ec849109762d5c1b5867914c2480c1fb8c6714ae30da530d14907ee302c9a58c62949f17f482c4375824e01e42e985d9040e292c1ba82c900821564164819103260fdc913812700822b6c0f881f70cf22f8c01c8c0526963072525cbe30072306a1bac20717c600b401c8ba307ee0dd40f88c05097f008425f4a43805a00cc5ce40b5832e06443a290230ff6082c1ef841b0169218e0cb819103262c545578075149d1f162af92c486eb2f8c0c8819503ca2a5458a83750f711efe0cb819314ee2dac0398af88f3f07c43cf87348f53064c0ca8a8100ea2a521d3c3a7179d1bb60338ae88d9b2fc416e8c528b8b2f8c01c803b182d07163a281c486eb03a43a04071832e064c03d807114850ba60c88193027906ae3d4873a80f31714530886306b60d54172835f0322064c03c813d187a30840028207159609dc0d5801b002607b625f8ba680f30ba45f185c50bb20d6c431870706aa0b94020852103da313c5f88c53180601e45798c490c5209f460480250c022b2c525865084fb07c43e241ed97c6006c0f68bff05ae1fbc61341ed94c20d6c1aa82e500362f8c60187ef17d630bc00d8be300821fbc2908195169e0dd403c8c730e4e1bb40f686cd04fa1e0c9268131026603a403f8aa084fb2f8c0c387b90f8e079c838865d065609f43df45c586b60d5417280410a422f8c0cb81911862310453482e917da0b7400d8c73177e01a42af8c35007649343dc85c503cd29a602085210322064c0ca813d187a001461b80df00360fdc24887f490c729841ad835505ca01042908be310c630f4610820710ca06ac6188c3714d22efa0d5c20717c6010429081ab18a631ac5e98a6987ee2e2489441ab832e064c16c8a6917862f1c1fb8b65035629c2534c2d917c6010401987410e761ee43e387b503ce466c1058c3918d1219600d801902ba30221bacbe3008214840ca8a6920de1ee43db8783200604cc8e080eb01e61d045508aa506ea120c551486385d20d6c1aa82e5008214845f18863186231045f6801b05ba31cc5df855f186a00ec3a087b914d24d940f88c0690c72f8c601886317e2006c3f78bea90c7300c17480410a422f8c5e58b1318a6303c03c8a930d9618a494e407990c621943c187470f9204c40f291c100f21d02607c35b06c24d940ff4b1385d2300c5e5835b06c22c4c3148c0f25ce07fa607cc03008214845f18197032619443748b4f181e07c488e4c0fa5ce304a5a7c6cb10c621943c192cb24992c4e020852100360d6c1b0820516262d3c0f8815d181d2f2e020852106b60d842fe8605040a2a4c5898c0f03e2006c5a7cbe318e62f2c2af8b4f18b52c4e1ff81f716c92a4e5f18191032a31240fb906f162603ac5494c0385ae0b646014be789720e3a5f1d2d317c64b4c5f34c5d83e2078a5f3c60917cd30f60c8819300d62b7656e813e9857064c0ca802501bd2f6e0c881930aa22d86035813e82c744140b14b45a5a62fc45e18c7317b52ae655c8c2a95b7174c2ec836906d6156243bc2f910ed1cde0118736948311145204a7986aa0b8a535c0410322064c1ad835505c62f5409f4a6380261d12524ca4914c601fc53c4a41832e06440c98a4114d62d145b0807315b52d160478093168930e629083dd07be106c5204add8aa2155453040658bb2177c1b68411186e081c2908191032604f456e82c90dae019495392e9180e49dc61c486b86b60d542a7804105c62f544354c2180ce21aa5ecc1970322) (ReplayFast.packedGroup 6 0x1048434193808241ca0c8c0412125061e020836281d3010417640bd89321fd2050c0412052169c97a848b15be29d203cc52b230501c6323862280cb019c0ba91ae808301040388be30326065405e800500ce028406f84910e8a202c0c39287030e03a40388041017a019c0508065177a1d143fd807907e202d45e441878322061c961419181d201c402080bd00ce02843a287fb00f20fc420d83da830f019403c80bd032a064c002818701bd03a60388041017a019c050806b00ca2ef43a2880b032a064c00280df00f20e042488be30ba6177c630928708fa315c25e8254817b010405e82c905d102f603c80e900e22f8c05e803b0e8a1fec1f882250a420f745f1803b00e20e4481185d30bbe10fc9668c6504322f1a074c0410322064c56e40bd817a01040c8819301d1061e1c083a281d3148409f407981d207d414b81ed178a02840388be325a617742e98bc909d6132c3a287fb030e29ac2908078830f064c1038bc7030e065c1ee807700ea2b4214bc1f501d20284020806525a617742e9835b0bbe0d8414d806b17b629ac2758521052e081422391ec852f01945f18863032e02ec17380ed217e0a5a14dc5d30bbe081c2208b1d0535065e5f1886306ea03b40cb8193149107d607480a1008201c40c88193072202f42908141059207d48118391017a148453582070ba6177c1af4375832e065451c863f0b7d0d7e1058a4083eb0e4405e852114d603a40c381ed1791061e05080710e821f1c3dc8b970322064c020852102820b240938187178e081c2948863204607941158329251207d45df87910fae0964150825a814301945f18197032a00ec05040e98082019c0c8819301d204fa173ca3900ee1ea214dc1930f7e291c03b8075159d03a65ec8521017a0e440744225908a010205ec22500e21d1405e829b101601940c98195004e2ef462c904301bd0a6e8ae8064844b02f425e806522ae171205ec041187a02f2050c03301421dd45e240bd844a010403881970322064c05e806724520a6c3a287fb0162106c84d83df18c10a6e020806700ca2f8c0cb8191032a00b4058841b05361dd4574429b975a40f45d540bd80ca2f8c0c9819503da0a6c5e28c590066009c06f849101790a6e0328197032a1dd405080650326065401380df092202f45e48bad18c201c49728c6c852f01c484d8bac844b07b414d40e98dda010205ec07108f501e6038909b179101060328bbd05ce0a5c95d82970082317c3058c748083183c2ee92d30ba60a5c278807901d249ac034806517c6316426680410e6e02f2020cc5900ca01c41af909b0f721484020864105922d7462d40e9852e01941d380e90c1e2f8c0388b891016009c5de8c59099a11f4248925281d32f8c1d38065052e01c462f8bbd14f62ae492440b588420f6a03cc065177a01e424882970bba4b4c2e984f100e22f8c0c885d9032a156405a8c5f18b22fcc62b84cd100e14b455480e916a102d65f18a7b007601c439f901108fa4afa03cc5dd25a6174c14b84f100f20dd402082c917c6065c0c980b518be31645f98c57099a14b48978a7d00ea2c1205acbe3007608943078c0118de31a4038852d016908965f18a7b00e208945db8bc9150e2f1a112c2970bba4b4c2e984f104490dd633c848680f3174c03c8064852f174c96985dd03da13b414b435f80e21d021aac891036a223214bd15700c907b65de8064817b2f8c01d802d175101e62ec8bbd0ab101c603280710032004c39b8ba080e302f40328bbd00262eb45d28be325a617742e9835f06aa0a5c2768bb3099a0a240cb819315c601bc537406580f230f403892c700f201941ad835505c60e8c1f0804080e301e403281ed258e157c03883f107520f14050918083db006c03840e18cf2414a050ca4317c501e603285df0bb21042038c5d90bbe019420880710a4206440c98b6100e21484020835b14f101c60388c4700ca2f8c969835f032e06440c985df0bb20d542088bdb17e201e40088019181230c40cc90d5178630541498159050a2acc0378a5080f301c462385d90bbe01942088bdb1896310c2af8b4505921b342a7804080e301e45f885d90bbe019420880710abe310c5f1886518624b3c60a40798142004403c40a197c617642ef80650822028403840798bb2177c032841100e201a40c8819300f204f2038c06500e22f0c1f881e922262e9c23b835b06c2007c9af81fe80e317642ef80650822038403883e3008201e6164807880e303842ec85df00ca1044038855f188607b41ba8be280e3038403881ed8032004c0f68c0880e32f0c0388bf1168a219616b8c3080e317642ef8065082201c4422c191032604fa070c06507e203845e1801f004a2e9c60487c583e2444a070c0110bb2177c032841117c602862af8375188501e60c981951596037c12e8491202630c2038c3e117c600cc84d84bd099640a4621406580f202843b8835b06aa03845f1806500f202843b88bf10f8a2f0c0ac92d306be06441aa8c31108a3054149828500e22cb2422c0650f8a01e4050877117e20b5c5a247c580ca1f14050463f80fe28d22dfc1970326065451c8a8100ee28c2050c20700ca30c40cb819103260d6c1aa85bf01422fc417182d71ffa489a050c065188a02842df8863186201e45f181970c7e313c4328a4f18920fe451c8a5f01d6))))) (q (q (q (ReplayFast.packedGroup 6 0x15ec44fca210286256c4de872714d201cc44f4a698316175c2e5856301a2045c02a8293030224e44d4891504660c6c151812914c3487c1a6478f8f1e07dc5304a65938a18d44da4a618f1e17b42f3806f0afa1944003819900f6037c15e827706b2175c4a7896114bf18bc520c67312b91e3e2f685e700de15f432880071492066403d80df057a09dc18283590bae1e3c4a78955129201d444580d100ae252c1b787cf9f220b6479b478f8bda179c037857d0ca2001c03d858d1492066406f82bd04ee0c141778359069e29042eb85cb00e601fc44b89ef019a034402b87270f1e045c0938129030224223c7c5ef0bda179c2ec818b0ac6002c0a68a4b0f1e04f429d80a902da0e8c4f18b2b0f9e279a524ca1d033201ec00380df057a09dc18283590afa01bc2f385ed11a623a446d857b1fce19444708a3514b62924525853f148d296e00385e71fce295629e8a46949706640f88e1e9493001c06f8a551496292446f4a559f220b6c79b4a4991c2295402b8a4894ab175c0688a4980ee221250ec19900f6001c06f82bd04ee0c142be806f0bae17542e585ef001617b4290848d0b1a1b940a18a1d236a103470d8e1d0f1617bc03d8521091a17b40cc82bd04ee0c142be86e50bae175400585cb236a386c037862d14922944529c1f1129129460968a5109321b32524ca0d137242cc3638af4943b01ec00380df143a175415e86be943b002c0cc807b000e037c15e8277060a14840a1857d143a292447788f10cfe2392524c07b0afa0c1452485ed0bde1484372834f00de172c0968a5312c229543648721145d29560cc8e7503e6389a529c1990d8e39d471381f312aa19fc4af4a49938a270c33f89b8943b002c0cc807b000e037c15e8277060a14840a185ed0bde15f4372834f00de29245288949138a294c4e386c31439294e2e5872094a304b473f82d91c8d29262f685ef0a421b940cc88d311e2236c3638a1d9fc207e476b46af9cca39b42958e7e8afb01ec00381990622162c2be8af704ed15f62be85ed0016161c1f685ef00f612342c5806f0cfa1a3c37f8a1d14921abc09f833302851abe0cc82eb0d5d292e472836f11c129262f7807b0afa12342c386ff00de0c442c5867d0d1e066450e85ed00160fb417281430d5f38bc70d86af0f1707c446946af83e225544af89490a0242cc3c5906d0c221aba520c07f136928764ad89e900fe23a2416c05b20e91d260398075129d1c0e2f386228d13066410141b98bce17b40cc882d04050406316820280df0c342e585630bce17b40cc8203256e07fc316835304520d7411f824b04ee19f4381864b0b1215ec344806f143a288444f897906061b6c22f86fb024e21bc171883d2232199c32c8721144501be186905703324adc101862d03fe0d4c11f824b06ba09dc33e87030bda179c32585890af6102c344818b00f6001c06f85ef236207a412e85d50b96158c005806f0db624fc50688a512fe289c22f872b020226bc0da81b9027e1d246118a168e93164423c84f70e9220820dcc5ef236217b417191191c5d04064bf88a50016082408080fd142e02bc09f891d08f2023c694406f8bde46c42e58007001617b4093812d02560b8c4498903223201bc0c080fd03711a2647488f1110a2354476868908be2974437883d0fc501ee2f385ed033216042c181a900f62904101482d905a192a0dcc127033204b475f8e2f133624b40dc8fee9483192c186882d849607fa3d0c1cd12591dae2c9844d26811a2636086c705ca236a0d4c5d70b96171203dca410b0a234c2c0894f00ea222c524857912b617b42f385830ca2002c03d83f707b23bcc4a8927f128608546b380a911ee04fc0958e5080f706642f6800b1512179c2c185810ca22924520894f14861614469807b0af2256c248825d0ac63c2c7a88f7f07f606a43d187a11012400c41684b71f8a12a406c8a651f7a22b4344876b0b2211f2524c5851482234c2c189610af216044a7800b0bda2a2412e85d70b9612dc2e285ef0bda06641ff83f900f63a847c08a530dd60b243728f849483002c2c285810af2160c2f68a890bae172c2b185c5095207dc2f685e70ca229044708a47833207c4521cea507ee3ada520c1990bda179c32882ff147a01fc4f481f11d823adc296852b15ea053251ec07f13dd28e60f88e1a946b23c431a88e0946342cc0a68949024e272e19991cc934708c495848af847a02fa435c027095a0102432d02925ea169c0c3486382da041a422c13f06120b92403c117020d1fd67e282651d6d1f8623083c7878e0e2a3dfc5ad0716118420b47a989162ca4247477b89560102070c36b01c11dd61e280608e6f142c27446ed86a60332366ce7105b2390231fc63f11761d344e1463f8c7e22bc0ef874d12bd18fe458874d12f9177e4d089a3001d177631593428083010424545d99392272c2f945d3860a03a2050c5e5242a1394050404180822ec220bc041082d1716020935c8b7f01049a3455f8082431a2a2c04118f514a60208ad8890f01047be447b808243121f1c04115c90e9e020935686eb010478e43638082441a1b0c04116190d7e020909086b701043f042ed80824a3a174c04125550b9e02092688537010492f429780821dea12ac0411849089602091a6840f010489c41f5808215120f6c0412221065e02090fe832b) (ReplayFast.packedGroup 6 0x3c545608f0a8b1b01bc00385e70bda227c328858d01ca175c2e5800b0bda2a2476f85c509523b6c77083f716cd163603782d704ca10a44c2453d80de17bc00585ed0a7a163444f81b9060e28c42bc86e5028638e471482d904ca2612518c06f143b001c072489f80de1e3e003857c8b1b01bc2f385ed03e225144b082650d0a3b8c4aa85810ca115f62c080e48a7b14f403780071e4212dc072453d80de001c2f3800b0bda039425b85810af238d4328814308530c1c0dc42ff927e1b6c468407b842a0734492406f8852002c17f857b0bda1e3c0379119060a15f42f786dd066a0b8c09f85cb262901be03782ff0af610a42e5853f00f628742c6889f14621b1c4748a39025214f448a4a3985fe15ec03d889f14621b1c21488e9001614fc0a1806f0f1e19f451e862d0db528c621482ff0af601bc29f807b143a163400581430bde46c42e589bd11b628c451c840b147b07dc5254a39833228e2518c9bd000e002c095853d12051636005814311e6288c4e3812d0d8e163250ec07b08520bfc2bd853f113e1b1436189bc913f01bc005842905fe15ec29f81430bde46c40cc858d113e26f40fb81f11c36102c767489f833207c416b8e9e8b1b06642c6407b801610a417f857b0a7e050c037857d033223c44e28a21025a01ec51786c90b1b07c4713407b8afa01ec50682ff0af6288400584290a7e050c2f791b1138a23c409686cd08f2285c0378073114a175c2ea85cb248e1c8429184ed06a61506082811701a114f61a0872080df0bfc2bd84290f1e19f42be806f12c2150429e453f801614fa2a0c06f0afa258421488d306060bfc2bd895b0bde1e3c33e8563001617b436091190dba1a74182833510e20b8c3c68a31027d14f6005853d129214fe1828c708a7b256c46986c70d3a21c43c690b285ff10a42be806f00f6175c00385e70bda0e3c2c6865105fe227c4a7896111a6252403a888b0a7a18bc520895c8a7b14f43e783f70a823d8c7a882dd0a7e390a2a0c2d905ae39d429f8fc88a7b14f42a08a1d146a0b5c72883f71cc128d679b83f71ea128761ff83f91e660b5c726489f8afa10a444f8a3d11e1227e17f85ed0bce01bc2be86510332227c4da8a1d03ee126c16c81f11d31287617f889f136a10a4470807b0afa01bc2f685e70ca2163450e85d70a8228d431889eb0e92225c520c2510ce528d6525812912124a143a48897014e077c4b7489f8bda179c037857d0ca2001c214807b0b1a0e3c31a8a550c6a01ec2be8429000e01bc2f685e70ca2163417f838f0936227c523853f05ba292a50ec5ef0bda1b7c3c386350936287403f88f2943b1b1444fc07f11b51e1e4da89f10d8a07dc24dc19903e23b3a17fc5ed0bce01bc2be8651000e10a403d858d071e126c175853f113e0bfc4708a35148d0bfe44f830509360b94198833506a615f403d84290b1a0bac09d81270f1e19f42eb856305fe05343c38791143a2904517891d12fe4ad4044808f019a2292520c6350db528764f8890912de4ad4044808f019a225a44fc30509360b941978335063215f403d84290b1a0bac09d853b024e01bc2ea85cb0ac62584469894712c623dc18185a3257a039c07984ed12ad126e18285ed0bce01bc2be865100f610a42c6878f0cfa175c36086d90a820b8c1a983330662126c4b088d312c623dc4a1869d10ce418436886591481126e182857d00f610a42c6854105c60cc41a98319209614f436080070bce037c2f6806f0ca20e3c2eb81f7148e23844f7899f12de062c17f856b0e921c9c1158873112e412406882a300aa24c2214c5ef0afa01ec3c7867d00de158c2f6830f0b1215fc0a880d308520b8c17583350db910a62f6800b07da179c3288007071e17bc372842914922522214c5ef091a17b42f38651000e0e3c2148a5f12c110a62f685e70ca2002c1f685ef091a001c1c781990852227c5238a3913d110a617b85ed00160fb42f7848d0bce001c1c7894f12b622b44aa8e2f1c3a1b1c281836f0dee252c433886d0ffe203c24d847912ae184c3068e5b073e25442c9844d07b210a23c7c57d00de01ec2b185e70bda06643c7830f0b1215fc0a880d304ee19441a8829f057e0aec1718a1d12c2256c45689551292257c363850305ee170e33f85c2943b17b42f786e500160fb424685e7000e0e3c0cc8a5b14be287444f886d148e1ddc4f289e9117e24c47178e1b0a06073408a4a5f8bda002c1f6819913de288452381f91c35296e2f38007071e29264da8a65148d28762f6800b07da0bcc44f8a470df21b1c4f4489f8bda002c1f6819903f218d470d89e88f1f06642be806f00f6175c2f780070bce17b406f82bd04ee0d64182878f0dca15ec328889f12c227bc52d86330ce6289a44fc00700de17b40cc807b01be0af413b83050bde15f43c786e50af6150452482ef06b20d3c2eb85cb0ac6227c438878d029a1d2452f807f136a225c09480d1143a242252fc5d70b962524445812901a223dc50ec1170301227e2f685e700de15f40cc807b000e037c15e8277060a17bc3c786e50af619443608a4906b2175c2b5889f14be253a44fc5d70c6a18c433989ea8f1f292450e819900f6001c06f82bd04ee0c141778359069e15f403785e700161e3c7f3889e8f1f292450e819900f6001c06f82bd04ee0c141778359069e15f4037800b0f1e)) (q (ReplayFast.packedGroup 6 0xb64713442980de161446b85810af2179c2f684b70852194225bc06f0b0a235c2c089890d1201fc4a241cb8bde002c2f6819902861b9470d410180de06640e5862d020207cc1018944820301bc0038563039607cc08082650c5a01bc2f780070bce002c2f6819904061b840d489610c5e25742c584b7071e1a6c1ff8f8107da15fc07244b78c5a1b841ff81990c5a080c2c288d30bda002c544874911160d1c85f84b71f01162e13481ca835301bc003858a820301bc00381010352162e2c1857d8b160392080c1cb00de07cc08089448ac716242be410183320402169c98511ae265c2f7800b0bda26440a186e5025a1b1c72542698c5a07e41fc86e084cf14c416e89bc8353072c03780070bce002c2f681a901ca054c2c4857f03720e3c1f6826707f20ffc799426783e6253a0d4c1a90d8215e42c285810bda002c54481cb0bae172c25b85c50952099c37589ef144209a47a781f30a5e258471f878b028509a61fa852b1e69099e79d8f551eba0fd429589e8835317b40058a8904ce06a425b8f54835306a42bc8491039617bc2f684b71e763db40f9864484cf09a413381cb03e615e42c285810bda002c54484910bae172c2b185ef0b8a12a41698f611e9e3cd4322c6e5003a0b240f291ff23650b4e7a982d30c773b6c3068f3885a707cc00e83f5170a46cc31d88e10fce1cac0c5814d1fda1e340f289a303c5072e2f385ed0332072c2c4858b05a61636325865104964cfa17dc7b90f0604c2169c1cb0b1217b4005857f07da17bc2c2848d0bce001c1c7806f0b161a6c0cc82d302a2080c37d82650fea3f5473981f10a5a256a169c06f0332080c51c41cb80de001c07281cb0c8a0b4c03782fb0b0215e42c68429147116364c889970bde002c2f689850dca050c09686c71ce9072e17d864505a6179c2f681cb0b0215e4328858d085317bc2f683070fb21b7419a84288b1b01bc17d864505a617b40e585791322002c4cb85ef130a1b940a1812d0d8e433c2c641cb8c8a0b4c03782fb132e072c2f785e70bda066434d8a5b131a20e412381ff0fc60d3c3c7864b1312186430d8995130e088433f836f12ca3bdc10b8f928f1f01bc2f791b10af6102c3c7483980de0bec51c47e38332091c3f1481f83321f8e18381fe8f1f26442f7800b0bda2614372814314a2387217dc2d300de17bc2f3922d05f60b4c03785d70b96002c2f681990f1e287454485810b8a1bec13287f51f1e07c41fb86e08f1f01bc00385e70bda15f432546fb83e228d437042fb8c8a0b4c0e5824f05f61bec160907500aa22940cc807500e627bc4b0864704051bee03786af800e037217dc1cb049e1914169806f0c32186c35789db0fc60bec43687770df61e3c4f646fb8bae01d44519351007e015446582ab02290bee17d8563000e179c00585ed217a15ac37d8a0b0d82099454485810af20e2c4f68a1f0d8e270c3ec83070ca228d23f1c645039613fc2838a0b1196160416089ed20ea015403a88a28f170c1c3ec46af8ac61abc28285090a0222f44e782c10b0241d44e4805500ea2252322c1cb00de158c46b864505a623c430c861b11de237c28286af855a207c34090ae8c8b01bc46b81cb0bde179c00585ed03320b4c47886450c9619342c091b10af6102c123869b11ca23a40ff8685060e1b940a188db0d5e1b1c16b8f6c8c8b01bc46b82d311e20bf447681cb0ac6002c2f68a1d15121604470864508ae0d3c1ac835720ea42fc3c5883910d21bec1328a348f171f8c11088d48c8b01bc46b82d311e2072c00380dd01ca12dc160857911d219143ec88db0d8e3d8c1328fe08c8b17bc2f686e50dba0cd414d878a839701bc00381cb0b06039229ec3150332191416ac24b04010b4e003858300de03920e5c06f0a7a28c42c0857905a60b544cb88d712520c0c0c581c90396227c52587d9060e28e2525c06f132e1c9c2b185ef0bda1b0436e86f9066a21cc82482130442259244fc06f11ae0d4c1ac87d90853227c17142d585a628c42bc85810bda14f42b185e705aa07240e5819d085219444b088d3129e1c9c17e818b14be292c1ac87d90d821be44399049042601d44a182431115297e4ad89610bde17b44b186dd0d860bac7b1812704ca1b6a525c2fd0bae0cd4339822112ba250c22b821721e11f660058c7085ab07c4214892285a728c42bc853d00de17bc00585ed0dca050c1698929127e23444968939025a1b1c725826514950b4e03781c903960b4c51c819d05aa2522169c1cb039215e4037856314be265c46b898506061f6416882d294bf16040e481cb14be0b5452a81b712d50b560058579028617b42f786e50ac60bc4169826505ae0b6425b8e7e85a7002c0a185ed0bde1b9416982d50e4e1f6447486c70df230fc29947d98e4e062c3ec8869206615ac16e814c85ab23c4510818b025a42cc5f7904e85a70b4c16a8e4a94bf0d3c0dc4a5b800e179c206838e94ab08fc1104a4b83320bfc09382d703e224b44918a49860e0b8c1a981fe8b1b01bc4cb85ef001617b42bc89911472163451ec581085128e60f88944913f01bc4c482df00fe06e44a2458d8dca26140a186c71c7114f6037853d0b1a287444f84b71dcd227e16b85ed00162a242c685d70b9612dc2e284a91dee3c64787852d254d16360378007001617b42c68ee304ca039425484911512) (q (ReplayFast.packedGroup 6 0x24dc54284fd15b6044c35487730eee25043c888210b5216dc1f7893911ea2c34292832502cd2ca649d8933115624ac0cc85af0b62250408288f50cae03ac6ec8dc7050e2b6a56cc58f115624ac0038063125e2b6428385af0b6204544a088f515f21dcc19380eb019a1e44044816a95c72c7415f82c312521aec2f382b9058a2c545714b1d94f20afc16189290d76001c15c82c50a1e14640318ad8962b118c589c4650c452c366fe8daf04ca374a582c26519fd2be6444800700ba24cc455892b0016041447a80b101d62bde0488c7c95b322ac0cc8109150a2ace64b8c9b04ca329a53cc2c3058a22ac53c8ad91266173c15c892b0bce0d741a882210e4624944a0866115ee188c497847315652bde4928933001617b42388469077a222405983eb012635646a782871b292bd62e788ab125606641a88109126e2a1456d86a90e46250253cc6bd057e0b0c49482c511560ae449586bb00de17bc0cc818715c629e48148109126e2a1456d86a9128216a42478a7115e70a1c574cdd10992375253cc6bd0d760b0c16282b9057e24a4571893300de061c455892b06ba0d442d885af020a23d44a080eb14f224bc30b893b0cae38346ec8ae5850e371a53cc03f0bce002c1d4804d0c46222453c911495c722ac495806f0332061c0c885b50b5a25040828a7d126e2b763548adb9bba36dc1328e1095b3119c2318ad191122b3e026892e95970a241428cca9583273423888989573013c45e4787929e1e1c4f74ab787b21252559c04d11112abe499892f072624da554c04b00a22252552c5af0db92a8e16c8ccc95431bac0c34a99800e179c8ca4a9582523672549c925033a250a543c92b00a22672542c92b01de24da540c9510726255a53eca7d134e03ac4884a7d81da03bc47f48df91be239c1c988e294f716c453cc221016d29de055908494eb0d441104a719b7e372c2648dc294df22ac0da88b094cb0b442d182d705b2296e0b3911b0e29292e395823b0fad28c62ce85a314351a0e34182ad0d65287603785cd1462296c51885a70b9e01bc2e681910b6a16b45258a1d14ca29bc085864494df17bc00585ed0532041c3c782b7052a0cbc4b581450dce0b5c16c8e80943b28746ee8a6b821629a60838a5f865e4762525ca310b5a16d42e7806f0b9a06442d3841b01ce00e414c8a5f14ca292c6b08a1d0592088c3af897701e6259a532c215042e365252fca3100de173452dc35f0f4d28c62f789cf146240a452d8a5f0b5605ec0ba848f0532299414289a7134226a45348e5d0a5a3eaa534c4cb083e3f5a532c9cf14be05ec51890290f19297e5189029139e002c05b878f0f1628c400589cf016e1e3c14c820b0162090c52d80890b1e0a1447f903b063e0b5c16c81690f3221fc38a89b1067e088252dca3114a340a451e4a31939e002c2d285b10b5e02c405b8243041628c452589c9143b17bc00585ed0dce051450e4a4b81ce0a642f7800b0bda0a144d488ff136240ec16486c9025e1b9c0a28e809463002c4e785b1016e02c412185af0b4a17bc2f68a3113921b9a3c5c78b1be528f63098f4a946316c42d2800b108a05145188a1d1c263a0427182d71fba14b44de484580160bac1988844946316c42d2800b028a099c50e8da505b2138c4de852b1cdd273e11189ce943b3dbc1338e48939f273c3098a311af635846ca84e7042e2872518c9cf0c2608544b884251f663d9c2738a1d8c8a0a644f6c28512cd273e30990291af608541118971084a3eca4e4c3310441268e88d9034907317bc41c4991877a061a477c5ef0946122a474c2b711470cec14a489f934e0e4c4ce48398a261434245478f820e476c085478d8c2637ca3c5c6131b951bee2f7848b0b4a1232375c5ef09c240a42d3848e8c8b372c2ebc60d1c190dde0f8801906ed1636026804b130e1874494458b9456283434189968afb001c00589bd0256240a2b1c5e708d241ea25bc0070246037a25ac5e70a360b046774429821206645058a0311862694077913487eb091c83a41cb93f60e4c4ed41539f4e060a080c00b02ea04fc05b813d0a9a0cc404cc30b05c901be2f6806f0b06179c2c08153039619440058a89092204042eb85cb03320fd47458eb70b8a12a45218ea51d82184c04c8eac87eb01bc25a8153039617b4005806f15121604080819903ee253c1ff83f91d410b564e3866112d5054e03784a902a5072e03785831479054e2f6800b00de2a242c285830af204042f781430dca072c0d489bc80df01bc003857d00de001c0a980e485a7066416a41a9833210a20a9c5ef0bce0404003800b0bda06642c4857f071e0fb424681a91d463a4c750815102a638640dc82d70a5a19444f492e9148506a60d482d30bde15fc24685ed001616241f685e7000e0e3c037869b020206640a88153037219447608ecd1c3e290c5b342d38bda002c2bf858907da179c08081990b1a3ada0d4c5ef0afe12342f6800b0b120fb42f3806f0d3604040cc81a91d763ad424c83ff13c906a62f7857f091a179c2c4806f0d3606a4080819907ea27bc4f489e50d0a3b140a8852d1c4506a60d4810100de17bc00585ed03320b4c25b85890afe0fb44c8848d02a2054c96f8e1a896f01bc1698a1c88534d340cc8e9f05ae389a169c10100de17bc00585ed033215e42c28429130a0b4c0a186e505ae) (ReplayFast.packedGroup 6 0x111a5bac5a708892ce62528b7709120e7c5ba838f091a00142f48b389713184c71c4b858c964bcc3274b7da56a432c9544b75894a2dd259cc3ed16712dde1c38b758bca12322f1c3e707d2178c002838e96d717e480792d7058645548ab4b678a1a061a5b2c30b01d12d862d4855696b74aa4877886096af0b0c0744b518cee12bc2454a73860629ca22bc7250cb2115c8454b4f831615dc616856a968b13fc1b790688e670c5c83543cb87961cca596c6b9030d2cae18f8168965313942444b1d8c8619ca3d7c7af0fbd2c5634f8714961b1a3435f4b058b0e190c8b2841895bb07c40fb8e1e8d07023c11780be822703ac15281128a0314043414ad98b424342162c2c50a3a410255cc33303092ace2db818095531604545c469030d29de28e82c50d7d29be35487148ccf115c333442f8b3210ba457c72b0642195c362859f1005218622f88ae907707c40fb8eac8fb703b4089477996a6352a365c305066203a2320d0032022218412c847f0d0a1b2a0c9d1ed0bfe19040c98b7c8d77107c10b901c8a4b119c9a84239a5de139421c843709122a241ba404585860afc15c82c50bde1aec29280450472173c2e685a70b6a16cc2d687ad091e1de441d88b7150e185c3ed483b907629f445480f3118920ee0cc883b14de012c45a88cd15ba2312537c199114e227456e888e907700fc037819906ba29dc067835f107607340da8db7130223763548976907706645388da91b763724132898e8fb700fc037819906ba22dc4d889a7135629f4025889114ee033c4b3835f0cb229c40e68db48ef308e42e686bb057201142f785ad0b4e123c16287ad0b6a001c16182bf0ef2018c1e78a6e8ef306643bc82630fb62a2c64c4779833222dc4c18a7d15651af628c8463030d0d5658981868473011403785e705861af458a818683a32aa455c8882808b011400382c3058a0d7411c81d10c2e018c068426386aa464c65441d185720afc16186bb0a4a098c3bc829f06ae0d741a881d08f5708ec119895c83a301bc0cc822114f62b640da897b0476114458281d10f5620ec335862d0e16080446e4b05836a25940cc81ff15252b660cc89831356259c11d814910861ec40e8819d03fe251a3bcc2630a4a1aec003819905860afc15c82c5053e0d741a88779130626843ed80630c2e26ac11d81cf0f5620ec0a4822112cd1de611c804500de1af40c382630d76001c16182bf05720b141ae83510ef2018c1e78ad895ef25c44fc865914012bd66ac825305a92b66110806f030e2b64005932c9167001c00588b294df01bc0038a6e95c7026c9a74ad980de17bc00385b10b56123c537c4bb01c51eb608285b102111de60678cbd159632640bd81048473011403786bd030e098c29286bb000e002c0cc82c3057e0ae4162805d047232f43ed898315b22b2c8429333193108e6571823886ab2b2c1458cd88473149415c908506aa0ae4292908514f60b14161858d000e0174022806f0d7a061c13186bb03320afc14f835706ba29bc30b82391306259c0498c8f18fe099464142398472066456c81b512da141c08a87790f5a07fc54981d094df29ec537897b036a26aa53dc9a1036a25c2537c19914de260c4b3865b104129be0cc8ad9036a208432b89810b5e16dc0848a7d15ee23ea2c6ca6f116d098e29282c305720b1453d8263116e2304441804f117a185c4648ae3210a29bc2c64ae380160d741a890f28b1b4214415865b0126353a131c04500de1af40c38a7b0b1a149435d82b9058a012c55488911132185c4508ae30b5e16c413188a7020a221c842865701d620ac0da8dc695c7012c44885ef001606648148109113a03bc56d86a9114e16a42db848f016229c484281b5105529ee1ae8045007e03422c6c03f008a149403782bf05720b141ae88b50b1a01444478987019e14640c38a7b0c2e264a53dc98b116a260c1ae835104c604244c780ef044225940da865b1b8d098e005835d06a229ea022c525057e0b141318045116a1634028888f08e2261a131c2c30bce2bd413184730c45098e16282bf058629e413182b9130614941ae835115c52bd616282bf058629e413182b9130614941ae835108e22b8e1108ad9911e262c0058965016606d40498c8094f3001c02e847100c520ae458804b1119011616282c30a4a0d741a88221057229e441585cf0d76002c2f681990e462b8c1d4847108d20ef405983eb15b2220c56088a7111a01146ac866104a63c945bb8e8c95b3012c4608ad911612b8e2f3800b0bda188c1d1847308d62aa405983eb118222c44418ad981264d3a53cc8b7150e012c2388890905729bc0da8051009625b4238888c84c7173c29286bb03320d443ed8723105606d41ae835104c608844c0482b8572098c4d847db997a33241328cb284c71c9435d81990a4a0ae4162829f06ba0d441108821105625c44d088c1064608b40da818d197a332413187da90571c9429286bb00de0ae416283570cc2195c458896712f60c9c23986170cda22344b6870b0a0e25fc17e882a8a4b1aec037800703320b0c15f82b9058a0d741a8892914f22b8c49985250b9e2bd417482210e4624944a08661104332e45828cd48a4b0b0c57189330d762c7453c82c51156063415f8929057224ac037800b0bda066414f835d030e163c56c861712761cac2288b290212)))) (q (q (ReplayFast.packedGroup 6 0xcd405b80b1048603a22e9c36b06ce13ba24eca4f0c4e17f437e864d08d619d434a849d0d72453c2bd8186893b189c2fe86fd0c9a19d434a8c3f057e19bc2e9854d051a0dac1b2836706d2293c1f886270bfa1bf432686750d2a30fc15f862d0cfa1b0430b866f044e174c29085a90dbe0b244a6849d18ae27543bf8c7302b2241c487891f122613e41b98958893b16a436f82c90a420d9c1b4849d0d762b1c80692cf1af512762d486df0d960b24290836706d2127442e900d050a4b3c4b482191f6521761b48367044e356410a89728ba723ac976871b0ba5127629085a90dbe0b244f983dd0ff61d1c810428d949e189c2fe86fd0c9a11ac1f886750d2a30fc15f86c1093a217436f88eb05920c14290857b0d72186430b866f20a62ffc0c38c6518ce002436581ed01d2002c1d1858f0b5616942a48319016e042c4e880d30f4e0a324ffc4cd0516269a4f9cdeb1bfe40546e9428d821611dc4ea877f051a29c48978dc08eff38b43078e36851b4b440ac877f11fe244449088f525c60a8c354828c93ab348c6a18d0f01ea35124e8c00b016e018c06689d10b1a230441f934e93a329f456881d1193632a464a8ca522b6326241fc83f147628cc04d8a368d77345c68d8d0f0d7634524acc56f093e42a4379485d949e189c2fe86fd0c9a11ac33a8695187e25642bd885c92b3189c2fe86fd0c9a0afc4ac449d8c4e17f437e864d0cea1a5461f82bf093a23ac4acd2ed066a254e18289d4893b17f433a86270be601bc005849d097a122c0048a4f0dfa19342358695187e254c36f830512b20b8c407904b06620ccc81480b70d72042c0c3854913be27446ea8e031b46456c6e149d189a627424efcf1b139e3f024acc54d0272061c28e80de92a719d431385fd149e1bf4326846b0d2a21762d48b2c901f15ec2d3885c8e3337cc6ff84211a3916f63548bcf0e31127631385fd0dfa193433a8695187e0afc139849d11d64bb419a89d4893b254c27a8a4f0c4e17f437e864d08d619d434a862d0af6061c2d2849d140617ca24ec46b09ea15ec0c385490b4a16f433e86c109fe2564379886d101e12741b6841092b3185c5c94953987e09cc4ac8a4f0c4e17f437e864d08d619d434a867d0d82277c2bd81870a1e254a4efc8eb22864bb24acc6270bfa1bf432686750d2a30fc15f895911d61c6c4eac66f01d1256631385fd0dfa19d433e86c10b4a254e2f98a03142e31a44ab494d929a27544ac8a19140a0c042b784ff180525364a684f912a60e4c4e8cfa90c1a3bfa4a9c9ff13e631a44a9494d93a2277c4a684f718d30c042b78c0298cf189c37e867518ce15342d486df060a412a633c2bf114623aa632c6750c060e1c83c80090c4e18ac880445b846e116c335404980921424631d0db0221318661a8c5f8a8e061a62dc53b0952122262cc01f238d1bc60fb8d3a8d170b5c2ffc2650d1640122e2c5ff081247b4378907f240a118c2e24c5786ce36fc3058dc6817b0fdc05e45858aa201ac59b83e90bd210dc218848d091e2f1c2858585030d1bfe37e86ff082930ae1dc8c2a972b045c5ca4b2f81622cbc0594c53802a44fa3f2c7530fca021c1bf814725c11c663548718989f17342ea8c76989b0e4c0488d7a972b001402f4b038d0a1b6a57fc59b18992bee5818afb0ade15c457f4afb96062bec2bb8b94960715b42b985751605161e34685830975103e2c3840e989b1c94845468f86221a3a207c643081d2e86392818916892be61948ba095a304345688af8968b11542b68b4490071c944014719864e1c625e7cbcf09ad312e36b92828d1f0afc347827698930cb438a4c478b9e176c2754c458b5e23aa621c46b030d31062018186987f19d42fe92dc987b169c2d580b691d719d431388ea987310c48b84c37886e10c41ba4c35891e1234618c4e1094a061a617c46308e202c2616c43307d530ae2fc83a50f7e0e8a613c3a526b60e8a5f7c5f917dd0e1630184ab0cee0e1c1c29078984b045c0824c238bca122a5f6c517030d0a7614e8bed0745308603783a525ea48fc0c34c1d89b6061a60dc5a50ab9305e365833d0279305616c9198982744540678c0f88da193a0e9c1d3035d30362d58c0d0ab6057c03480ad0af60faa606c5ab23b9027e01580bb013e1ce2605c157097a042a604c48f180f122c2bcd02925ea169c2bc9295030d301615280ef0221300e87286f698030cc414d43e3860a0f8a5ffc5a708c2061a5fec5190d7d2fde2d68416972317e43f0c02314da45945c891030a1616042d687e1030d2fd61fb90a497e70d3c1ac821e97e30ffc0fb863c97df455c37183b917db16b45e54beb82b2132c82e4be386ca003c2f3929520f12f6e132801903e2401a5ecc241210607725eac42507ee0f6a5e9c2b3052a0d3c13b41ad804a06b25e7c81510f52f2e013838b20f211842e24bc987a2017a584cb0901c52f1e09f8ab902852f161ac835d04ed2f0e1d681cd21812efe6ff84e51f492ef625787bc976f47a406f4bb38abe12325d8c0c301612eb681492f503212eae009873e95670d045594b158b362c52537c59b14dd2ea63c88166974f03f40c24205840a4d2c0ff4ba58e4e0c7c6f2468388ba1a0a5d1c057024910be227842e8ecf06342b887669743168c04d8661246d2e7616081dc8fa71144815428d8e2a1f4c1464b97874a) (q (ReplayFast.packedGroup 6 0xb5c406899883c3124451885ef0bda06643608c4910f221ec819906d093e372c6db88ed03c209ec53286df13761ba43458e110d1a270c2b8c4fb0d65127e248819901d603cc14288c51d1e03644c7826504c23cac25784b901aa49c477c88e701ea2d0c2ba814c83c30b245188c4910fe1e6443d877711021c9419281890332372c6db88ed02d609ec0938089042a00d40e4841912ca2b6c1309049097207ac6f3920703c110661988bf305c5072618280d905c60cc44bb88311161044636089111242106414c88ff064e29bc43d8777022222a427e8c0482232484088890d083225cc3c289110d820a6447f832714de220435487250bde17b40cc851701b223f415081c9050a15c47478c291e0a09941308865093e412436e88eb045207ac185918883930a6447f82a103322f946e58db704c2412410681eb039223ec47b88f5058230022b8c911053223fc3548199050a132c747857104ca12bc24f478585922444360829911fe0c9c537887f0d521c942cd8c3b1bba29f4454851713a23d2c26584c10ae24744935918503ea39247ab85210dae112c3c28a9d12392746774806f25ea40a40c38a1d086e3d5a4b9c9110d82248420c829911fe0c9c53788810d52044448687250bde001c00585ed03321b7c481897314fa22a406c88fd05e20a841298c3b1dd23a74824822903d6072447b88f50a7a2e7402a8919047a221a432c06f10c925ce005800712060a6447f8ddd04a60b5c47e880da466369220cc111121a248439289110b3617bc003800b0bda1b04073878f0216041c47d8279056e145c195891f0dbe1b9c4818b0d0a42246c34f84fb162a21ec440906d102a135c20c8ee9042e3d9a20cc19908fe202c3e48257055a0bc43598c1104ca41241068e8e8223248448885ef0bda1244245841902221b9c48a84790ae229a414c45719222042c47f86a91ebe140678d82851c09106649089110bde17b436086df123a1064022891f021623fc19386a914de21e443d88690eee140433e86850be623f2280c91f11fe247427b84910bde179c24f869b0d3a233c0698c051151106648e8491122217bc2f38695123619fc34f8419093e297c085449f9ed63cac14c8e11050a23fa20cc10711520a6453e8e108223244427b89210e4a166c003800b0d821b5c481832112e6246c34f8b1510f221ec43f880d20da1ddc28088fd0832041c454829914fa0ac40884419862201bc0cc82bd01a609dc467867d0dfa062c2b88829093e112c1fd836d083224224b9c9210016001c36b89031222066402289d10d5225cc47f49d183321a3c47e800b000e1b5c48185ef0922122c48889d1021623fc1298ddd1ebe29f426588a91e96275653682c493a3002c00386d712060664022897385320a543c78107069e0d4c47d8a770dfa08040ef88f692d310cc111495989ee172c4e949538ae215b4470494d838e1c0a49fc1cd1a9d08ee4b28925127e08ec119897b0a7a250a49fc96b2262249249ac963121f077c4c0481389b220543ca47dd90261f72476ca31065a296a31ac6330c6a289a464c46700c1229657b886da3f2198432d8a288cd736441ff8d688be7066457e45cb89fe13e4501457d8ae615d4478412d8afa04b40948914861b1cac3948a24857f1c5c368859b12210a3619f83310dbd003637e8c3f001a0c3415f8647037217f433a828d20a113ce4ea8d4a857f0a3433a85fd0c4e0afc2f944538b560ccc09d8182869716bc8a142bf8dfa189c2fe864b0cea1a5435c85cb126a30fc006905706960c3415f862d0cfa002c279862308d2061c2c785d304aa19ac059894d08a627f451388a5135e25fc04987df836a196c6a7466b83324ada2e9c6e50b521b7a229c6c10fbe21bc41e84531132423c4fc44538d821f7c437883d10da1ddc4648453047619aa229c8ed14262284504818b08a6174a464d12b01a607b409a82290cd623245098919055e20c2335c4510cd51f7e52e87df14e6281c48788e4926b11845ff819111d50d2e33a85fd0dfa1a5435c8627051a0d2c2f984f38dfa189c2fe864b00de188c23482e7188a061a1a5c28d0cea17f437e86270c5a19f436085f3126624dc49f8935127611442cc85d30fbe0d2c279886e8b97189c33a85ca929b469448fc32f0529095619882548d772b5435d4913868202da487c1392255241e6408cc7084e33022e9c4f70ba5238e0ab84bd14fa03cc45b485d91e6235457c88e28fbf15bc37945d38e4e15bc2e9477f8b4648c438945278b462d12146cc3f001a0c34146824b0a4e07fa2e9c7df10d21bca293c275187d0a3637e86270bfa192c33a86950d720d941b4800d187e0a34293862307a210442e5c5cb0af6453a293c00d20ae30fa146c6270c9642dc1b2836708d20f52006c6750dfa189c527828d06d20dac00685270682174c396c72d0dc9174e0068a4f051a0da41b585270682189c2fe86fd0c9a19d434a8c3f057e254a293c6270dfa19d436f88eb0af616ac09d8558801b19d42fe86fd0d2a293c313864d08d60a341b3836b0a4e30fc15f85d3001a4694337c32f0525174e31386fd0cea042c2e986df0cde0f8a2e9c33b18ce1c8a293c50f093a445c475449d8af616940c3400d987e19d42fe86fd0d2a0afc52786270c9a0a3400685d309390036006846b06d20d94932400d801a23ac9768527060a) (ReplayFast.packedGroup 6 0x1e3c0858107056e247c14a86df0dce0d3c1a985ff1d2a13dc4c0869f12fa29dc37e8f45040207cc4a141c981e217bc2f681c909b21e3c085810712ee0adc48f86e70bfe13de76e82171e8d136650d85ef000e17b40cc8299134e1a8426b8a15074a130402285190dba2c34536868f2082038a26bcdd105163b72260c3a50a3221921f9c67d0d1a1a4406a8a17131e239c15082fd0f9a1a7213fd1cf1a85072630780f082cb0aec2f940f1822228c436080f11dd205940858ddd14fa0724079827f118a286c624887b20da0fcc4e88a3c893f066400c8e9c87e713d428e86b51429072607881650216377408889a711c6072472491d11ebe132c7a583a50a3627420e4c11101e205940858ddd03921b044d889a711c617bc09381e111b204ac4d486d70bfe26bc7a58577099613044088f5f08964d4c0fa41e180de47920e4c9a711c617bc2f686e7133617fc7a584cb1ebe47442458e490252067e06a88d882cb03c42f785ed0532041c15b891f0dce041c2ff81319e96184c77440f18222067c0b280f114d60b242f7848b14621b0414c81e1136226944d388e3189221fc3cc8131256a07242658479135217fc5788f0483932bc478d413194621b0414c89b1189221e443489a7134a17bc245813124f23c6a098c2c90d8211e412d89a90f8e1f0c36b87831fda26bc0988b5d0ad503c62f7819f0916044403780070bce09e408585010c8a03ac0798285118a03c407a81591df2354c1c7907907e211a428d912f030e3c442a4843b0b7103c60888a310d8205941648279021619140798a1b189221fc3cc8199050a3a3c078832503124ad400c873f2046400c10c820f034209620b2c19f022228c40cc86c102ca09e4192810b039244341568db71b9615c416b820b1376271c4dc84f7189221ec40a84d9007a006481143cd943a37fa156c0f305ae26ea0e4c11102ca09e4085800b027a07244dd80f30c890726129864501d603cc46280d3131d05962f685ef0dbe1b9c0cf8199055a059475e81c9079a3f1c37e8bdb1f9d0f360cc8ebd03e6494473390070a9a0f320e4c2ad02ca3c440cc8ebd033e17b42f786e7000e179c12e82651f9e3fc443286131f4905960cf85ed0bde1b9c24f8521022228c436084d7039217140b287c704ae0fcc0cc825d0bda17bc373800701c6184c75885ff874a146c43243f3946217b42f786e70a4205943e3825b063e095c178825d10661ee436f86e90312001c2f381990d82097c13283f30bfe00347f8820310ca07c47d88963007a4d9c47645ff831231e40f881e3169a08348ac928887e707cc855863d0c72183410683f3206105964048741090211fc01c8035007a13dc40981648b8b17bc0cf85ed0dce148436f86e903323a3c5ed8f2b001a3c8c84683f923ea20ca26bc199079a153450e8e8f1c6e005416b8ccb1336201c14c43cd800e179c0cc80190036004c65d8ea9071e41e41e68196893f17bc2458f1b0c263eac1d283c110c90ab62f685ef0dce04443608555055a002c0cc849f05ae266c4e3825b05320cb43e180e70f1e15c47f68e8f1716007479185c51df1127e0cc80191c490ab62f685ef0dce155408881990d8207247128e37055a0a0c10a88ed1b4a1e3c4c042ad8bda17bc3738555033e122c7378e370a42044451886c11a5a177472e82ad16561e6443f8c4913620a643c78981042e39e2156c9c7259e23b20e4ca3105ae266c4e3825b05320cb462487c701ce1e3c43f874112d61e6404a816a833f044451885ef0bda1b040e4819f0dbe127c4d889a7189221ec43f888120c241b43cc899b14ca238c06c898305e20cb4392818905ae4ad404482ad053e0b048429049041e08ea156c0d91306145c0058199161a03544d6813d09f60ab471282650d65127e2f685ef033e1b9c29086df0392124408886c10532039c3c78107056e145c14a8b0d06320d3c1a9849f09ae15c616b89c712d6085c10a877e89af1ba40cc8e8f05ae1a2c79586fd1e4608040f98948893f28c40c4819911da059c50d8981138e28b43ca87910e5213ec836881509ae11fc40587c904ae0bc415687d70d6608341328e8e833f29ac16481c9022228c40c486c1053226c44d38725065a312443f88810f32078447180d91306067c95a8af1093d14ce06a813e893f02240cc8e8f1c6e097c13082e1209208a4107821f12cd067e0e482990222269c47180d91306145c0cc819f1d1e099479584af09723c6c07a8ef8833f04440ac8299134e238c4d8832d14620624360860d2076082c106819e883307d48c241a184be0984401419f8532002c0cc825b0fde1f0c7f6819f12560b0482081e500aa06840578d40833f002c0cc82a9033e200c6a082ef05f202bc95b894683c328c414c89b1189221fc3cc832d1b9623b40b581270112085420c8966839304445188189033209e4192810b03c2286c0798dcb17d236dc13d849f0ae2049c3bb896303d614cc0f78adb0fae0d344cc879121b2072410a816a8a6706646db81f303d62fa4360867d0bfe28bc18085330de91dde0cc8a488bff06646db830b0dfa0b8c704835303e6451a2b8c2c9143612445188da502ce47443c987951c0a21a483685ff0cfa1ddc346857114591dde2f785ed0d821b7451781390d3a23ca2ffc1991b6e17bc2f68e1115b6404c2ff85211661127e00589c704a6))) (q (ReplayFast.packedGroup 6 0x29c2345c2210446090c058463d808a18e600381990c43145435c8b088bef461441c81f48b8b238c53e88a88a6b14d415b8587820e0a622b5c8fb01da22c229ac8a301e111f608e83f3896a1892088c0f10222083e08588e9020d07262f3862508de48ea095c1c90256350a0e4c2152099056e0448219044625da095c2171ab904460e48111137624440c480f1001606643608299134e056c50a812b0da6285c10783f304a6263c16b823b027a0c3c0698277118a036c33e82a514060034322856f04060a1c5d2895703d636a21f9c6c10222056c50a80f102561b4c10782fd9bba18446dd420f9376285c17b8299134e24442f785e701d6231453b867d041e0fcc501869b0ade034c37b88e710e204a490f420f92220a644d380eb118a26ec00582850512094c1568e37131e034c09e412b8532269c4dd8911001628440a2812b08fa0bf20adc299134e072408889bb122203c4005820f02b61b4c5088145025611f6097927482b71ab414c89a7137617bc2f38a1708fa263c34b82530d02056a23eca1712220a644d380eb118a1ab44dd85ef0bce002c06c834514061a5409e88e70cfe04a493a8e46841f1ab40e4811113762444078800b05fa1b4c23e820f068a04f454a88e6841f285c35685ef0bce083c4c7447d8532269c4dd89110016094c4c78345027a239c094823a868b17bc2f38199061e430c13b42fd8532269c4dd8911001628440a2812b025e08ee6cd82871b490726488811113760c7c0c485e706a20d7414f8045142a0724462823b131e0acc15d8a7d126e0d1417e82f305ee255c50b853d0c410d16116822112ed0bf628487290e2108ee14c825d039223140228a15022226ec07885ef0bce269c53e825302561b4c50b820f8d2e4a020e4c045142a04444dd80f10bde179c15b82bd134e263c129812b0da6285c34b86811bb6056e773828b1ed504ae4dd8911001628440a2812f1c9236741458e28822303c436a8a17022204ac14c8a7d118a056c02282bd0475056e08880f10daa285c095829914fa231433e85f3131e1a0453b8a148257044448880f1066a1b64508812b0b2e1b5450b85690d82056c50a80450526269c53e8325118a083c4c782fd05420722107c00b060a034c9b0415b8222244407883350db2284409585970daa285c2b486c10532269c53e8325054e23140ad81c905fa0c0c4c780d311cd072639381890dee219c4398791209205a41148089041e07220adc72703120af4160898f126e0bf437b886710e61e448248169045a08cc044897702b6255a147c0d301aa1a6a11dca150d02263a088c91101e20cd436c8a1102561b5450b82990476269c33e8111051d04ae093812b05c60c24473428f864a165c2b486c102ce1e4c3ca886910321f4437b86f30a6a0d14046828e847703c44888299134e044436a8a170db20cd40058ddb0476263c2f98305008a0b8c50a813f0cfe036c501423b9bb636ec36a8a1700de001c12e8681142a213c5d686131ba1044619286d914221b5450b8569066a06240cc86c10222372c13d823b08fa263c17e856b04ca18346da456b8e4e1bdc7058873042e41244bb8229044111f62f98045057a285402488c48477165c50b8569059219f411d898f060a0b8c093816704b21e4c3e188691fda1bdc18081e4847719f450b8727031217bc2f3825d05fa1a5c37b804510ce21cc3c8904902d608a41068089039303a45f98976822317bc36c848f0daa285c1648199050e36a46e181111b920994802898f0f8e17cc404804508fa19fc50a41118bde1b642478dc3033236a436a82c900de179c088825d0d361a5c28a8bad2651044612c87c70f8620247f6847d25ee12440068dc481e303c411d811114360a6435389a68223044411d8a1b065a072451885ef0bda1b04073878f0216041c4bb82b7123e1b7c4dd82d703be059c4ab87990a7a21fc50986590e2d13664c0869f12f9116e4e3869f138508ee0e480f10476116c35282990a9a140402285ef0bda06644d88287051213644cc85f30d1e1a4436e848b098229c226cc1991b5217bc00385ed04ba09946e48b51109e29c44ea84c122ae038c2c386dc88b703c411d82990a9a14040e485ef0bda066436f868f08b626c44e382531331116e35280f0847707240788111146217bc2f681990d82039c3c7810b020e0adc48f82950dbe0c641a783530ad61bf410084d90b8a116c347823b1309116e2e2818904ba08ec4b5894904560be422d86d1100621fc1548799125a4a8483a80551125116e4b582d50cb226dc8be89c084771c940c482d702ce1e5c3c88799107a21fc38b85f70476250c416861912da25ec0fb845a8bef077c330865912a245f44ae45c5926a271a26cc4d90ae21a7c48789c68ae3270c0ef897c8ad7042c08382b7052a0d4c18c891f0f1e039c0e480f1022228c40c4819914ee2f4c27b880703ba15c4392869f138625f449e82d70ad515c60c489c7130228b44a082d70e5215ae1168ba9226113de4cc869f13290726078860f039113664b1869f12bd07260e480f1022201bc2f785ed09b20a6427b83a520521534280804509822ff435e89d50dba1bf421b88e31bae02346e9454d8d3e1a8c4d84501945a1aa44d644f7853217bc0038dd109ae133447189b11e861a7c24589ad01b217dc53b44d9839203c42f785ed0332) (q (ReplayFast.packedGroup 6 0x153600580b30a9917de19c91d88a9b4bd400585ed1b2a3ecc793821512ee25c41c9842112da17dc7e545018a9a140450a47d18bce1dfc024800724764a340848bc90b9e066434187d1030a0d441a981dc8a9b153450d86a1134d1a0e19e86828fa3179c00584c301650ec60cc88c5117a0ec4456476b927a22244558931127214243b5463f800e002c31f407f8c6a01fc46947cd9b020fdc6b347858bce1dfe238861e8c6b1dfc03986348eff221403b88e08efb224412988928ed7063c3b54777844e27e44d589c11326094c6ac471b927624ac49689290e56052a388c31722f113ee2f785ed026e13ea31ac07f112d10be31a842e80ff1d2403f888a8df311a431146f5848e1c0a379c88b009a22b2377c199049a01540ee46b3a5ea066406280c320ea080c35946d78332234c46f883a8d9f01142f3835920ea188a35ac66d04051ace0cc8937124624cc1d8892e848b091411046a581660e0a34ec0490b9e4c52317c0070232042415980e289f704d4372442f92ba18bc4b0442d833222744458899112a0ec61c9883a841f215435b41cb900220f421683f90d9d04467a584cb1ebd03c634e8577244101262f380f10222012497a81cb041e0ec402282990f161714162803f09f60f443118055085e0cfc93e86a4885f135421746ad92ce03cc47d46a58016066412081dd1762087a341c2410441199e3568d0e8b87170c47d8093110d17de23483ea8b87026c048888c8a6b06646e38db5039a329227dc473000e43f2217c42f11f62414443891909f6242c32d8393012635da27dc22f0896001c00585ed0d821184113890925de1b4c36c891d120615cc31782f70df221bc3a5883d017e0864333442f8896002c2f681890b3a03cc4b389ab133a224439584f9011e1a0c3b0874b0ffe208c21789a108c2089c4cf92ef0ae61b4c4d7442f8cb610ba1d8c53509f6083c0e5804925ea176c08882990b8a07241609041007e016c02a83b101e6267444884d108ca31344d044d18bce187a1d8c4d10bce23fc48d8905054e187c225846512160e4c1d845358092173c29a80f08a8b24ac07988f48a6b135419f872289f7083c0e5804925ea1e2a26bcdcb042a347226ac00b015e119c05b420f841e03c2268c4fb09f2276a261c4630c3d072e078820f00924bd4225811101e217bc14c853508ee4744935918509161b4c36c81cb0b8a134c26884c301aa135426b8e3d11fe266c09488d889ab0664360828911fe26bc4cd872711b204a45a7821d1cb1072e35581ca863f179c2f6846108ca192a0e5c299001623fc4cd81cb134249f42338967112202bc0478ad4839723fc18f84d515aa026c0e544d591fe16740058089185e05ac4ce879509f20e4c40a84d48a6b012497a85450221072e048896711220cfc0d3c243043d012608885ef0a6a042c02481a7074a072c9a983290c2210a22a2c611065110a62f79353074a0ca432280070bce145c83c85ef26a6066401c86131d623eac7bc8f4b010200741428fa5133a26941b7847920010ca653884291e0a132c78d41cb834e0e9429a810b022203c403785ef001617b40c381910b521c6c24785450d1602dc1948a71039610a626684d31dfd072e0e589de8653002c03780f10322061c38d868b016e17b42d485450bde123c0d383a50a6a042c0888329079a28744ef84cb1f490ca62f780f100de061c2d4848f0322069c1d28535021604441e588ff065226821e5c28705162ba2194c00b00de03c40c881870e361a2c05b85ed0b5215142f7848f034e0e9429a810b02223564143899d12ce0f2c1c9809b13fe35ca0d3c0490a6a042c08880f100de002c2f6851b0bee2eb40c381910b521c6c2a2868b016e069c47f89a112ce026c9a783cb03ea27fc2698d7283eb28746c341a7834e03cc4858d59050a0a2493881cb89963c120d3ca7115e61912024c0f100de01241d283c11759012629a81110b8a042c0d381f5034e1a9402480f10a6a04442e2810b08520ca453881cb1b7d10a6352804901e214d408885c5021637746e88ae90397072c93590e286530a1c6f981cb24fa25f410b8e0c83eb1a8c3c541a7834e461447781f4834f14d445b86a5135a0ac408884fd11fe1674024899d0bce189430f824f038e03c42e2810b033229c41e585cd034e268493e89670e46111c1948351011207740b5803f0dde1e520d3c2b103320e4c2278dd11b5a1d3413281a7002a1df21e5c06f030e064435940498d4a03c429a81110b8a042c03780070d8217dc02486d30db216a40c384f50a260f2c1e98429116e26b44d289af13360ac417b856f0b8510a62f785e70d2a29c437482630d6a1b5c5058429141a1a8c0e686811be62bbc6f346d78dd2411424c82871bcd1ad66ed82871c21012608885350b8a03c408585f714e21a940378007001617b436b854507da144c1e583d307e21ad437486f308f2231c0248a1e8de7282c46180498d460a9c02446b594e206644d489a5205a11e412e8db11bda378435a8ca08daf29c43228ae9050e26a487186d68dd338141438dd48daf29c403780070332268435981870a260f2c1e989a5205a11e412e8db11bee37b46f08ca107b21ad600e8bc28d67268447f800b0e361a2c4b380b701361ab610b8d1a8d17002c34546a581e214d408885c5021601bc2f7863d175a061c2d4848f0f4e) (ReplayFast.packedGroup 6 0x272c2f785ed110f4c5436f4881800e017c43dc5e70332134443cc04526d521ce2328871830e143c312486f80be179c70a4865809201bc2f385ed0dfa0034527864d0a16310a411c06f000e066415d873303ba2f143488bb6882b001c20a84c301b91c8e2d89314882b0c44003805f082a1c8c41190550e652156142828716d9208e0cc888911a201cc49182030c8e01d449847238622179c95c441589a20c4620a80070622012407f80dd10460c44024841501fe01bc2f785ed205a1c8c0aa91e722f51c8e02484150b6205bc39187ee90470c44024841501fe17b4005806f032a16c4286818708d20fac00386af026e48948f4476b846208f4446469392a2257432b896289870114024882322a90c461888049082a03fc2f6800b00de06542d8850d030e11a41f585ef000e066426180b302f20b4c5e28bb7101e48948de44c38092105407f806f032a16c4003819903064a141a78351098609dc0aa869301bd0c4602485b100de14340c3846908de17c42f785e70bda06643b58bc510aa192c32783110409215602485b100de10540b7876b23421c8c911476b809201bc2d8850d030e2ef41de92a2882b01242d8806f032a066420a835306b20d740c0876b04ee2ef48f14823800e0664348868f09f6037a3b5c007009216c420a835303020d743b587230fde26fa3b5c06f009214341e881868ab301242d885ef0bda05fc1c18ab92321105602485b100de14340c381950bde002c2f682d3016605fc1c18ab90dce154c1de8c4685a70cf4110412192662d7c3b540db886a0e8a024c04901b60484169806f030e10542ac480f800e0b8c184830501b91d961588c630b911cce2f38cee882b179c3c284148ab30124169806f02421d945c085ed0bde2acc36f8181069e0d4c37388230ab249ac2908733224e203c0aa819903fe01fa399cab303020ce419e835300de061c00585ed07d61ccc58e88a510aa21bc4328e7890df001c163850110d3145406f48659e4e3ecc7068fd705ae4b3a42acf671bb23d6c4ff8ee48ab301243b28ab30bde04842f68b810dce0b4c037818711de1562418c9a112ce19844d848238bda17bc0248765156604845c086e702fe0b4c03781870be24a542ee907c903305b4223476585a601bc09081871032146c3b2481990321d963b282d300de04840c380db0bde001c00585ed0332037406f84b304ee17cc1a7831115d6050a40cc76505a601bc09081870a2e12dc409c51d0bce0fca36bc18f0dad1d9602487ef00920d043b246d7831a220a124c00b049208fc05945f7850a044228fc4b30a3d174600380de88a7179c20ac109247e147423e42c78a3a17dc280412181b60b4c02485ef001617b42da85ab0b6e204c81483ef0dba0ccc18582e3026a17440ba918b0242088c45286b2824301bc128853d00fe190c20a40db85a6012403785e70bda0d441ae804501b60adc16384530a36061c2da85b702ea1db436b87ef0a02087c35988a50ce614f43218121182601fa359cf27139e3f2a229c0db05822062163c0db06ae0d44169804900de475c4098187023e06020e8c1d111122b3c45540db808a179c06d804906a20d5c8eb88131f3a0ad431280db00920d441ab91d710263e7415982d300de061c0038ec881b7114c169804900de208c06d86fd001a1b5c28985b7030d036e41191d105a6012403782c70d66144c06d8187097605d41c0835d06ae06640ff8701a1f201fa359c3510092001c41880de858f208c359804505a601240378007058e1c0476481869067190c91d4823808a179c31286b38092001c15d86b306a21d963b2804888a70d74169867308a60d5c1a8804900de17bc2f688230e161b5c27d91d70e59208e229835706a2012441182b510661fbc8eb88131f3920ce2f385ef008a0aec34c82d3009201bc2db81870a26187a418c7650fdd208e022923a9033011440ac5e70c49204e2f785ed0b5616dc373470182e20a62229c2d308a601141ae867324751a764c789830c6b0f2c1944453800e4152169c4530c6a11ac239806f05a61a7429e870b062e01fa34ec45308e6119434e84c300910b4e229846508e61a7402484c308a618d434e80490e02204c235847305a601fa3e9c2c103911b5e1ab83510bde17b436f86dd02760b8a31ac66d08a503ee0cc80fa898717bc2f686df06661b5a229c69d0b9e012400385e70332130c022863508e2114c34786230dde09340ee80c302a61ace3f780dc87630ec446044538d3a0124261863508ce11b423880450bde179c2f686df0dba192c229933b0d651b5e2f7800b0bda1b7c36e813b08a6475c0598359044118d6024869d098601142ed85e70bda18d436b87d30c9a1bf435f47d38bde17b432486df0dba0ccc09d8a4c8daf18d423480490bce1b5c34186228daf012497a869d0c6a11842348199040610b42e7806f001602cc3e980730dae1fbc0aa834f03051f4e452896312ae25744a8894b1286166c11e8a8101261f4a31ac0490d3a130c02285db03321afc4068203102601fe31a807f129d204e03785ef0bda1fbc0aa870106121b7a408c3f50c4520362f385ed264d1ffe34780dc8fdf17bc2f68137026a1b9a3e8c31701b91e1619c829489871a7402487d10bee14043c284c30ffe1fbc45247ff88c613422a6c0ad0445130e2f387ef098615323f7c6832475)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x143c2888625061b076c58442f3813626da0f5c00b018a02dc038819903d634cc09581f1128507ae0f0800b018a02dc03886d3061a1b644a188fb12e2259c2d0832503120bcc0cc82d71a4634845dc816904f607ac8ac46d985ae085c691430d92d6197c4db412f83c2002c06280b700e21b643768825025e0c34369cd2b1a9e0b5c4b5834d837e266a097c00b018a02dc03885e70bda06646998d5d02563494471894311f604bc0f989791ab61b4c326430d91c60c344a881df12e10c36186834d12ba077c4bd434d8cb6250c47d897d12ce0bcc11b81890b420c941538253069a216c4b28799116205a4069812911a9238e4e0896b0cb626da412c8a51a5635746a788251b291bb641180488db30124411806f009207841a380c50b86134425dc50d08e2061a1a3c0490bde17b42d28c1883c30314038834709761bb436c800b016e078447146ed89760d1c0628071009216bc102830b114a01bc0aa86ec901f002c05b89711216230407586668ddb002c05b88e289770d1c024806f097616bc10288a50616190c38544bb868e12ec024806f000e179c37681870a1a092a376c46b0db3450c45244bb818a012400585ed06b60fac1f785490db21bb4452846b09390d1e00580c5016e01242f6819909760d1c1ad83ef0a921bb424e846d080a170c6c88d2b1aba34f45b88d928ddb144408291e2868f12ec1a383a30016031405b804900de001c2f38ab10b8611b4376820504951bb600580b707462ac42e1830b0dda0b8a380c9651316026c47e44bb8016031405b807100de179c2f684bb0e021c2c327880f11c7443c03f480f80de0552380c00b018a02dc2f683eb09760b8c1a885f3066a012403785ef0dba489447144bb80e20d3c1ac8357061201fc06680c90092203c8aa805503910d1e03880c509760d641858309068e1c0225dc0490a1a002c06280b700de17b4171835106a617cc474890505ce0e04554852909761bac4764905818a01c403781550e0123b68c586b291d301bc471c00711bf05540724701801602dc38048d3850a2bc2468c2870512371a451c8ff1342026c4b344b7830e142c25b48819ab204ac4b845598a2215623f7c5e70fde0fd2396c3a30e261cb440683ad042e3512406c2171a8d1cb64ec865b1399105602f84148e27085c6404647842e34c22f8c2171aa1174e55d8d4e89871b44389891b0d4223fa1a3c0490a1a0d1a125c4170821081602485ef0bda16945524071849608140cc82030c920d1c26185e700e1130e0cc8203040a19242f785ed0fc6091c2e986df231a07fa1a3c04900de17bc2f6846905ce2a940c3424b8332080c102864711460122102c2050a7a092c0dc881f069e17b42f7872d0dbd08160cc8203018a012425e85f10bde001c2f3800b0bda1b04325880d170a0c541a38205015e0d4c12388810b5a16942d786e7114a1c0c17183a9027e130c46880d50df60e3c46985c38b86242c44c808f12e1234e6c98d691a7a2e6c6c548d1800e017491d8379107d130e444893108b2130a41fc105001602bc0cc8535107e1c4469e483f8b8620fc48580eb13412206024806f1102061c451c50f0a1a1342440c199040620342f785f10bda179c3258315040a220402448879202224c047896a9103091c1ae9155039121f610c89708e2324fc64644c3914a23d44448933124a2504498893b0b461b4404d81cb10f90a7610183470c95031614e80c50092130c3888881000e01bc2d882e90bb611c41d1855309d122062f6800b000e01bc2d882e908da0fac927922501fe2eda3b2c13701bd1c46062829d009216c40378467030e1c44927872389be111a388c0490b620a7406284670986155422242e9830e144417444c389861c8c02444c38bda130c02485b100de17bc37387110eca061a43dc04509a11d9614e847308e2179c3b281ed0fdf011430f47658bce11cc238824d0c450ba606680cb049a0ba2388c4c30fde001c06280490bda17bc37383332216156628580de8987031402485b10bde17b40c1928506661b9a20ac4fb01c50d1e0cc8315256d0c46288850b2059031602480c50a1a179c287861f053a0c440608007009216c4062851100de0ba42ed850b033219cc0ed800d16110c4614e8049018a1434287834709a1031614e80490b6201bc0c3847108e60314061887a853b0a7402485b100de1054288818701fe0c442f3800b0c3e072423283a30d0613ac0598558853b01242d8806f082a14440c380ff0bde001c00585ed03321c8c261868f053a493c0c08b81165e0d3c3738433244a45e4072429d8332012420a80ff0622144439184c30d1e001c1628061008a01bc2f785e70bda1fbc072868d03b207b4373855325fa0a7425d44c3a44601242d885ef0bda2acc5c086de882b01242d885ef0bda066420a871109861a3c4e588868e230c44003805f082a13ee2f38b8d1c291056816841509f60c5c18880490b6201bc2df87110e161d94411c04522a91d962f3866d0c3d1c4602484150e2216c427d85bf0a1604d418881990cfa1bf43468203177a134423283a309d6039c0b682230c7d1c4620a871109f514264558509127913ee20a80490b6217bc2f684fb110e0ccc40746f58dea2202357c2470c4514262848764882b10543578311000e017c41185e70332228c3478624914701242d884150d5e) (ReplayFast.packedGroup 6 0x1bc0c3886509aa1f5c238846d08e6119c4b7897b12e20e8c31987df8fbe1fd47d784251f3d1fd621384211f851f7e0cc877f1a751f5e26a89430332191c8dd846912e2170c1d1877f1a7a34e420f8d368eff1dfc0f98d748eff07cc5698d908e170314024806f000e002c11182410daa08841988347030e30bc06d80c3203e017a380c2d720451bb60c4818d11510b8e171858b0cfe2652373c00701be039415e85f28d0b0ba402f4553891a478a25bc5ef0bce0664217886b146a290c3fa826507ee3e3a1bcc3ff22490b8e342858a83c3250c17c89648393251c0ce89828243119426840fb809201bc2f380fb06f2078415a81c9024208140c3850d0c4904860e481e106ba0d4411080fb056a01241bc80c500de179c00581210c4a06549964155931619844b2412183c20d5c037870b01f60ad40248379106603140f0835d06a2088400580af01f60ad415b800700ba07241ab8049251605541bc806f0bce1b0431281950a1a170c0c385a5068e0b8c0938121096e20ac18082f30e2219744cc44b7991a183464041c983c203ec15a804906f207220f0c04901f64a2c0f0828d86a60a520f0c0fb00e2012403785ef000e179c2f68199051a03a419783470dbe1b9c38581e10aa612dc37683a308c2119432746ed85ce11bc327455382aa012403780070906154c46f44b78bb613a20f0c1870b7e0782151c5a302d50a3607d834f052905560cc8bd281f70554037804901f60a342d68071054612dc36cc46700fd0a8e02480fb054616b40378195061b179c439806f032a1c0a151c155000e06641518b9d20aa0772151c0fb00de01240ca835d0db10556146806f009203ec0ca80c500160a8c18685250daa02bc0aa86d9a2aa1cca0aac0490b5a01bc0ca85e706ae01140aa861f0ee2119422246d58332090453a81dc861b0124151800700de03ec0ca81990bce0c34233805f058211948aa861e8da70854746465f91ee023c4454647928617c6446807712dd0c362d681870a16144418642a3809203ec2d6806f032a179c151850f06a90a8e037804901f6065440a428d809203ec2d6806f032a001c0cc8461030e142c28881eb96122e3407140fb80e20314024806f0bde001c2f3800b0bda066407d82230d1602c41a7835106620cfc14683470dce1c2c097818708f607862888b08825f11cc60740fb80e203140058199016e04bc09381e103d603ec4a188fb12e2259c4468189064a168411a81690f2201cc46a85f10546259417c82a10fae2f445e08265177517c6082842383e2130a07dc1eb03c204bc00580c5016e01c418082f308460b7c2f880fb147117c600580b706020bcc00381050be226844c185f30576197c02e87111255108e00580b706020bcc09e823308460a8c08285f0884726140ef894485470c3c07d41eb83c204bc3b6800b018a02dc038804900de07ac09e834709760e8c44082a300de12ec0cc896712d6094c4b2830f171a09da151c06f09760e8c11981bf15690a7e10b8d688467251c0ef899a83d7002c06280b7025e078409382df03d60a7c0228423054603ec15d8105046617c449589a10cbe06dc6a745f1801602dc0958667101e0a1432f8d4e8467002c06280b7020a130c038894311f625c44b3823312fa22c42d0872903de216a261c1991a6234cc18089ed1a19108e00580c5016e07840cc8a9103d601140f0812f0016031405b807105e6250c47d897112ce08cc4be8a9305f2168439482c110b622c2179c12b04ca0bca151c00b018a02dc0388965131623f44c18945132a0c040c483250b4208ac39492890f2207bc3eb41eb83c204bc093800b018a02dc03885f303da093412881eb05460bcc18082651326262c4c187df12510c060cc86471a790bce2f88d928547250c47d897112ce2594492897b03120c942d082a105f2292c3c8816883d70664699812b152625920f0c12f0eda002c06280b700e2012403785c311460784095888111f625c41d18325097616bc1028347061608cc15182f30be607b43808251054221b40f542f38016031405b85c306ba43e20f0c0c51146170c097800b016e001c0cc81e10592094c09e8701178a0c3c07d827705762d5406441e1818a228c2e1812f001602dc03881e111f625c44b5832505be0bcc11982a303d60a7c15085f30e010a8e4a182f905460594380423380e2250c1148233046e07b4492897b03b64452179c0c512e225ac2e1876d009201bc213842505e6081425d83a31f410bce06285c3001602dc36a910f11490a8e4a185c3001602dc03780070bce17b40cc830105f225fc38091a1178a03ec5aa8c1283d7031447d85a1031201243608803069626020f0c0c51146170c097876d00e2012403781990d82086419181e103d6242c47b822b05e623d40da82a3183e3c347468421084607bc7808803074624842d784ba85e701c406288f70b860124360824d03da0a7c02282c10576246c45487010e52063417c87d720c2130c1a5892083d7086406288a30b8604bc00580b700e2179c04d895103d60bcc0f680452476076c3bf80ce85e708642e18199049a2f144998701036a067474641eb818a179c88a825103da01140ed86251266015c0da8105118203ac6e341e185e62402097c00b018a02dc024806f000e179c0cc81e1068e04bc0f585c308e6445425d81870a16)) (q (ReplayFast.packedGroup 6 0x29dc2878108924f00ac52b4919848e2d5a487cb330299243600881af036207a412e8c1492133bec2958ef0920b2a2428981868e7b07cc39e4901850e0b5c57848f7803e418a393c06b06b51a1e39387290d0d23b61fb8b270e691ed639d87450f6a206e3f5881a91d316c407f818091c7144424e48df86622d92466c46d093922fe4938925001d1b2e16080552081168615d86ca82d316840b448bd80ce02da457c46d019522a6291813d028a15fc5b048818876061a43ac875104b00e441248759066343c0178c7c906700d4019883290e700e401a8d1690db493c0bf85b5205121963068ee090b7216c7b085311e9d216e296852f1eb120ce0158c98904b00cc0168c80901f183477848038c1a3e1a3fac02f0e890bee14282fa8fbf183475347db8c4a4cf430f429f8fb60a7c6a247db842a086477a45378a6e061a3ebc5b502a5121e28984868ecf195c81b45038a061d9a3d5c18917491dfe1a98c1685ef0bdc457408b854a022a39bc2f710e91c2e2598ff084d317e413442f385e60c02378c227110108ee378823a8b7b166c2de4031802e00c22c9c593156d027e009809e8dff0edc5f146f988d62c12032c5cf00c91bc6073927485c7124417140f1860603c2369c4fd0fb50a8e19682a28da311ac58e46638922256232acc4f081d18ce19c8ba68aab14545864527864e29ba240c5a7248111461858c4a881f15ec5ff43cf8a262aa21e3c5b726290bee1448ef8841b143c0c341e7800e03ee93f805e80e31bb445488bd11862aac4668527117d016615282b113590126024807100b203ec2e688650a1e179c28685db03474ce430f41a185ae0bec0f340c580be13ea02cc0c50346022410681a100b211cc11185c2868f278c4848091112d081647b89510122222a02cc0fb00e2016452781a1041a068c04480c500de061c1a383551482170a02cc1a1041a068c044805901f60314024806f0bce002c2f6846b093a061c2948205068e103c134911506aa170a134d165079e09a20d0c20d034602240d0805900e20314024806f0d820f1c0c385af0446249447d897112f622944c087ab08a248d436843c7841a173c24041a380b2012403781a3078d12ee2f38b12878f068407d8071018a012400583c7090216942d7834711d612ec05b854986621a2a25dc1990446250c4528d3d03e63642240c1a100b203ec03880c5009201bc2f3818710ca1be42f3800b090230bc31144818bda002c1f5806f0446250c4b8896f12f618cc3ef83a30976191a1e3c1a100e20314037800b078e061c239846b0162088c32343c7834203ec03880c50092002c0cc85cf0b4a16bc47591df128602dc11b4355866228fa11bc1f10de1068600580c50416083405b81a1009201bc2f68237030e1694102852906aa01242d780fb0b4a23ac03880070bce2f9c20943558dfe03ea134c68d0c4908de00580c50416083405b81a100b203ec03885e70b9e219411b846b0df108de00585ed07d6001c2f383c70825083602c804900de068e2f381950b5a0d520d0c219011203ec024806f001617b410a81a10b5a16942d7852911d63c3478f808d0d65068610a85f1043203ec03880c500de061c4328f1f03e623dc32f809b08ce254202cc0fb00e20314024806f001617b436081c7046e082c13485cf0b1e16b42d285af068e02dc29488eb05924cdc45281a10b8609340678059074617c410a8f1f1e1a3c040f9842112a1068609583011b22353c5e681f3042608340f289630f6606840d14269846e082c07d8071018a012425e806f001617b40c3886509aa04ac2a4826906b614a429085550cc60c0432a8d911b161204695466380160d6c0958049097a08642f8821516a638cc78f8481890242645c545f1843206643694269818a08dc105806f030e135407d807110ca012400385e7033209a40ca846708c20e2c209865f043207c40fb8eca88270c040f8894f0f9a0fe41ff8d6484d315240628237041601bc0c384d501f601c4432804908260ea425d84690b860c04134865b12a22b0403b89e284d336441348d82882715240628237041601bc0c384d501f601c443283a30e16104c3ef86330be2082c2e1809b08da2422209c0c500e203ec11b806f030e21942a4870b0416104c2e1821908da278c31982151e3d104e062807101f608dc037818710ca1524385820b09aa104c23689e30c66353410b8d90882701bc0c3804901f601c443285490e6e198c20984748e6f0e8c00385e720f22a6439b470b8746082c26a88f712a2026c32d8aad269d19a61d68b5a8a93031411b820b00de061c26a80fb00e2219400385e70a9219a4385861b08ca11cc1c583a30b860c043bf894f12a219ac10b934e8eff1dfc4f1807711311c2e10584d5123225744f5870b08ce01dc450470b93f2026c180919d0efd19a610584d5237611ac234846d13f225741d185c30be31dfc180454980e201bc0c38049001617b41ad85290a922ffc3344549801617b41f5846708ca2574450807713d508de038804900de002c2f6870b046e0d6c294854900de061c00585ed0a52250c3eb897117fe119c2f847d780de061c00585ed08360fac334c469074613a211bc0c50e1623ec038894301f6012436087d70b9e163c2d685a50b5e25c44758981065a4cdc4bd88a5046e114433447d780e21c2c4a180fb018a) (q (ReplayFast.packedGroup 6 0x13660f989770af215fc26c888185ba39223edc0490c06036c2d385ef00de156c245890512d2061c9a9851501f507ce30180db0afe012403785ef000e179c2d2855b090601044e781f3090206544ba8969030e4d4c28780fa83f31a8477440fb800e179c31280fb0da907ce2bf8603009216942bc893f01b6002c2f683eb05ce07e44c086c512fe0b344a186930a1e278c0f9823e8d27179c30f86430fb507e603786030b4a036c49f85790afe17bc024855b0bce001c2418041139e002c2f683eb05ce07e403786030b4a238c024855b000e120c5db41f980920e8c518800b0bda0fac0cc85db080a11ac2368881040608fc1d681f912ba222c111869301122d6a2bcc603009216a4562857f0bde180c03780490b52156c2f380070af2120c02089cf140e002c06d85ed07d6148c90482dd1a4a170c23682e8940f01bc02485a90ab6120c24090e1032a25d64b7897506de25b22bcc60300de01242d4855b01b617bc00585ed091615e451889d707d643844bb8905072a25b2482c00b0bda118c48249d78092180c037855b0bde122c2bc8a31127e036c0cc83e1079e23bc4f18881047e080c0fc8a80910301240cc89e3047e080c5b1485b92e225dc1c9896c8c0701241758603137a24fc06d85ed00160fb41f7857f03e2256c1668a210d8a288c3a8c5b31321180e02482eb0afe036c44086030572216c3a8499180921c72440c5ed00160fbc0249343086e04ac111897912d61b2438e898090b714bc3098ee08c07036c15c857f00920bac71e8a311e86105e29789bc857317bc00585ed1766123a06dc57f00920bac2f782b91322216c51c80db0f52105c1338e3c882f17bc246850b009201bc1af93210256088c4c089790d9225aa06dc2b91472216c4c8857f00920bac0378881137a28c45228195082e036c51f44178afe216c44082b9147201bc522819513ae264402482eb137a28c45208a4b0c06001c2f38417030e273c28584df003a281c14c836f135218440e18f5f14ce3922522c99100920bac15c8a39137a28c4520806f0781290615c8a3910b626442bf804905d617bc2d6848f110226f4518843d147f04ac11189789473012403785a70ab9216e4c8804900de3d0442d86eb0aba29224c8ca45057201bc2f7804913221ea42d6855d14812646024815f1482216a15cc0490572057c42d8a4b0c26264242dc04902be0bac71f8a3f10b626f24c8c57f00920bac0378a4b110226f451883a3205214341de81870c22287215cc57f00920bac2f782b9091a28e45248991136e26f429883d91c7a26d437583cf074526462f7848f091a142c024806f14621bac4c883a2949715fc02482eb04ce38a2524c04905d617bc76f8f41147e48546e982991eae0a2c4cd4a458c263b7a51cc2b9147228fc520c57f00920bac1338750947f15fc16e8e3e94730ae402482eb137a184c2bf8edf0a6238a215cc04900de15742d485a50dd61bec15c8edf0c263d0215cc04905d60ae44dd8a310c1e28e251dc04905d627144ee839314611a7e4db8a010d8a27f215cc57f00920bac51c8a3b136e280436286a90d3e27f44d089fb0572155251dc3990c223b7251cca1d1dd128de1948299143a0f2c4d44a2f80de001c2f39079071e1434545493f809206a2440c52b0a6239023bcc61314611d463098e288c0715fc02482eb0332385c1338e968bcb0cdc345457f809240921ddc153020d08fe11f82d905ae39d211fcf6305ba390a110c171030d080611f8221069e08021dbc3350e410ed630184ab0ea206541c3439f8c5243aa1c4c4331101009e01384ad0ef20e241dd8027076e12b427084e507120e3c1da839f0bca30d40c3857f127d1de601384ad18460e3a252c219042e3522121c3b70485106610b877887d311cc059438d80d6154459b83e90bd60e321f3cb531b150e862528c31083231843d483a0876f12841db8adf070d090e5178c3907ce14dc21b8242945f101c2f4848b094212941d283b525b2061a1c0c58108d20e041db8c5f091115ee51784ad0af6169c83e45818af6160424440a7814e4772519cd8b1b1e1c3c6c64a3194620b5c16e8f4c946338f416c8e5e945f12b424445e38152017a203c5e309c2136c2038431073e30c429b8b768bc745c427084db080e30c429b85e287cf30e429b83e68b0b0ef4034c0690a6e061c8d883e8871b10e42c2402380460eec517917307120e342f291b0944f0ed45138386945f0ed49758a2788c245c2512d1a30696463a50fc3b90bf2068a50ccb0701c928361dc8384941301248764407880e3102502c62900d60d841f549ff8c52102c202849d0a51038602480e093f301a461642439672061a029d09500ce110c058824300a527ce26f818690371fec40d43c1a5ea0f041d2467b802a19ea1bdc3ff06f524fe072893f01bd265600d83ff132914de2a1853693c7102c202818693a32d244e7c2dd05b238ea4e5c2d911a526fe0158376932b48048e449938032004c65a49738c2238aa4acc01d002e32da49fc2bd1489074e0e980e886f7006c1bd4939874640a42738a8a87830f040c34935a3e61eca0d2c1f107ee069462e479d803637346e2925b1b811a9e29582d916760b6429590a10d4e44820d2c0190f721ecc3ab87e90f3a0214906804f03490e5e1cb8745157914165eb930e841f141410749298d7e) (ReplayFast.packedGroup 6 0x41c923810490130f84094804902ae041c0828705248e088c35d87e18fb6010402482d705b239a471c8d2f042e10944b847db8082012416b82d91cf51aee02482eb136e25ac16a809b0af334ac6c182671b2d0f86094804905d601bc003800b0af215fc1f088bb136e240c3ed89bd0aba1c1437589bb01da088c4b5809b0d7516f62de899a8fb7012417589b7001615fc00389030fb625ac04d852110120a644cd80eb0fc2099c68b4809936e25ac04d80491aaa085c6cb47db8a42002c02482eb0afe001c48180410bde179c0cc820b0c06266c07587e10fb636e46e68d1f006a21ac380801d1bd11f8611d80408fb7010402482eb0bde179c0cc82671b8221cc6d7870110d600746ef43e18af215fc09483e10c621f6c30185ef0a42123c246850b0082012403782d705b239a46978e39050a268447f83d9084202444cf8a31112211b455047db8c6215fc020804905ae0b646978e39050a0a64451463180820b5c020804905b2369a1f0c5790afe04a41f08ad50c621c144fb89150446026c4bc4705809201bc60d463195aa010402490291462088c2c3842710f9161e02482d91c1d0f862bc8129009201bc2c3855d0dd616941f08a308ad715ac4bb43e18af215fc094804100920b5c16c8e691a5e38e410a842107c225c4301c209175d161e2bc857f118e24540758299135115fe2f78ad7249e123a2bcc12902be493c0be8339067a158c279804905d6001c00588bb1376266c4b580ef042a199a0afc4f30092057c02082eb000e002c2b189bd120615e42bf85310a5e37dc4e58d7e8aff15fc2968d8f02b2381a2bfcd8902b238022bcc04905d6057c4de84f3008215e46d388d31a5d15e62bc8d291396368a2bcc52b1b42234c693456389e6010402485e705ae0b640d48da71a5e0a0c00e801513a232c43f0877889e701240af804105d638bc4de84c185ae47aa094c04100920bac037800b0bda0fbc094855b161e16ac814810709e6130419489bb134e0b5c11d44c189e6012400585ed02522c3c1f7806f0ab616ac083804107c21302279c049001617b40948b0f07de01bc2ad85ab0b0d136606685c28983012400585ed161e40a41f785210446012417584c1042e25c44b58a31084e2b52260c04100920bac1d88e0f05b208544b5449d80be09340664497808201247948e331e023c5c6e382d917d50f8653e82850b8a2a7a1e7c04109e636346b680811a390ec60248d771b2e362c68d8d4f05b24b3a0cbc8a50b863232094c5ed00160fbc1f585430252065c003806f030e11b402f819913c6080c1d18bb7090612bc0a983b1020e0f3c54d834f06b20d5c5f9829303ba170c53e81d118f90f3e003846d00be066423585e7178a21e42b1412980de001c2518bb681b7227c4d04041808204ac094860300de0124020820b03e6156c06d83cf11de0e221e7c1290c0601bc0248041041607cc2ad80db0bda002c1f580b3073711b4477818683e7002c61e41298082082c30180db009201bc003800b0b4a156c09483e103e602dc05988cd09ba06041a782e7a0d615620f9c12b008104a606d860300de01242d2855b0906010404b81870bde4d4c0038bb6812f17b44fc812a8083036c02482eb001617b40cc8129012e01041f581f30a1e27fc24b41f3825201241758603012e002c06d85ed00820fac4e181f30ac612720f9c0410c06025c00580db0bda0fac17383a300de01242d2855b05d604a44b584dd158a0a644e3899b0d423ba47a5849f007a408a020c04905d604a4301809700de16942ad8483137217bc2f38007008225ac06d8481032a25a44da89b3030e0dbc26d8edb0c263cc204bc04905d604a44b5860301b601bc2f781f3012e169c4b4855b06e74d540c3409780920bac09483cf138e07cc4dd80db001617b40cc83eb136e025c1b9839b0982185c4e086571e723a6c00e9022898306642048497840625240f881f71d310dce04b83a90016036c2f683eb07e2180c0f984c1025215fc02482eb033238f474a921b0f721fa49068f310812136204bc12900920bac4db800b01b617b41f589bb079e271c2cd87250c0607cc260896b0afe17bc00385e7033226cc27c8393089e30cc71e8edd1d2a486c3dc87e9101215e483c848b13723cc46068f4306e6125c4819023065a025c01c90d08af30fc42488515252e480c7a18f31080614da1e7c60303e6130402482eb025226ec4b580db00de17bc00585ed033216a4870855b07d626dc24583cf0a2a26cc4f1839309b320ec1cfc203129107ce02482eb025225ac30181f3073316a456241f380920bac09489bb12d6180c06d806f0bde116c0f985a712d2156c0c3883926a603ea0f9ca511dd104a630180db0afe002c2f6857903e60e7c1f589d70b560e64094878f0532140444041298016036c2f683eb0afe012409486170c62190c14884d88c6340a402482eb0d3e0124518823f0d8a28ec50b423f94360e4c4f041298c06002c06d85ed07d6275c2d58543205215fc02485e703321a2c1a7833720d64bc426c864d047e04a43628a290c62258a094c10b142e26bc478891d06520f2c0948e4889b3011400381990d1e15540724399809207cc1cf9029146225c41cc8976873f07cc2bc860301b615fc024806f0bde179c2d384810ab6122c3ed89810d8a25fc26c85150d1a061c3828465073d)))) (q (q (ReplayFast.packedGroup 6 0x60c0ca85e716262b0c0944183825216b401882c7020a060c1a9835100de0654003819903ba017c23381a8858f04a403781950062001c163846708ca017c38182b520ea0d4c98b42c7825216b403781a98e46061a096c223006204a4037812d058e13cc0d482cd05a31f5c08342cd8b5a27cc22042c78252012403785ef02be1ea460e8440835304b40948b8f00920bac09481a900820a1411385ef0f52158a113c299133503b64dd80ed120506a60948a3900920bac318896b137a085468b8d0b0a62347a0bfc8bb13660134449412d825a04a423185e7000e11841c584671472010402482eb0bde089c0d49215053205fc11d899b12ce0ab621383e684cf18343ed41a989e604b409484630bce001c230838b08ce28e402482eb02fe10b4133417f8082012417582d7083226d2096c0310252119c003846300be11942e785e70332060c1a8835326d500c609481a90b6a05fc31980ff1842089c0d49285025216d40bf80ff0c6630848ee812d00de001c2f3800b0bda10141568193030e0fb428b851b058e04741f890791cba39540188cae855b012400585ed08ca4bbc29082ad1c6638e41f38e3704321eea156c04905d608544b5897b1302194c3ed41a984460ab409681290082012403785ef080a132c1f3842711f606a49a9815f030e10c43bc41a980820b4402481a907ce0f5c00585ed02fa064c1f681f112f2250c2cb82cd12fe125440e80190e9e0a0c0b344cb80920bac4b58215043238ca202c12d008201241758d2f1a460b64265896a855b04b402482eb044610144b582ad1a46132e10b8d2a855b088c02482eb080a25ac0948887042a119c279815f055910162f78129009204b41118405055a118c230842d0f5212f423b85e7000e0e2c4e883e71472043402082d903520b442138d2f003a25e447d896f006a159c3cd8285228110b602485e7000e0e2c4e883e700821b3416c81a9084e34bc00e896d12de00d4309874506de2e645184405809204a41f3804102be16cc2b1842701ce1844202442785b208546974405808223ec532898087cf010402491ea825b0124175804105ae0f9c094812d055a119c23185e7000e11841c589b5080a1066111896b110e0a7c1fb857e880b04a409683e702fe18cc07f8c21044d0f9e096804105ae04a402482eb00de17bc00385e7080a11dc9a982b9030e1204232846312d20e2c4da89c1136625ac14f836f1372120c4dd84f908324a141f38659138d106602082d700920bac094806f025a17bc2029353030e118c4d982b9090226d42f38007071625a44b5829f06de26e424189bb09f211944e084671126002c48188870b3a0c0431181c70e7a0ff44254405825a04a4037817d030e144428d8b9687cf04b402082d700920bac942817f0c66271c07385bc825b010416b812900920bac2d685a70b6a057c4dd89bd025a236c111896b073e11e406a89b8873f10641f342ad80de061c22085110a360e920c9c5a7085905f6024806f001617b42e7855b25dd057e2f7926e8253064c0be8049025228c402082d9171104a615681290dd640a42d884e702bd0ab60be804105ae0ab4024812902fa010416c8d2f1cd210943ed42ad809204a40be804103260ab427982d9073e34ba156c06f009204a42ae819313ee05f402085ef091a123c1568d2f1c720e7e10a822312e10ab6024800700161b243638a0113fa491c39785df04a6262a0c9c17d05ae0102094c17d0252010400585ed03320fac1f78193055a10b4202820312a20b5c56e42ad832617b400583ef02fa010402485430b5216ac2d28a01121640a44fa8a31044625c43ed84190996132453241938bda002c1f783eb02fa04a40248007073e238c21690290b9a150c2d485ab14620ab415b82230fb6229414c823f052a0d4c8bf8193100e0f5211fc23f0cc2216a156c04100920bac0858631084e269c11d82ad1221109e020804909960b5c36643e1800e002c4ab894701e623e21cfc5ed00160fac0be804908d6101423483a31462088c1cf8199040605f44a187db084e08da1cfc199040605f43ed84270cb608dc4ae417d82520124175800b0bda06644db817d07d60fbc111896b0af217fc216840507c20e7a2ffc04905d604a44db817d001617b41f583ef044625ac2bc89bb2052148402080070a8616a42d589c705aa240c04d8d770762362c07384c915f110b6024806f0bde156c9a9818687c307a4814800b0bda0fac0cc846d080a11a41f0842c8af3002c0cc88e30a2227fc2368203112625241f0c093046d05f611183e100de01242ae85a902521c142ff800b05d6001c0be8903136e25ac16a809b15610f8602483e1264215e22bfc4a51b0515e602482eb0016001c0be890304461aea2aac04905d626f402085ef0e2e40d436182870d42271471789c30aaa12321f0c22300920bac2f7848f09e6099e4b582170af105f602482eb136e04a4020887907c213cc133886d249e05f44dd833913360a141e5871884cf01241758879137a04a41f09285138e26dc07f80fd205226ec4cd8e5b0d5215fc133875d1fb915fe69684211ccd099e133852f1f810f862f7857f01fe123a094c04905d6001c005812907c2202443982230fc226dc481896b05aa21e44de8f090af3012417582150af121e6024806f0b5615723f0c1290fc121ce024928510d7) (q (ReplayFast.packedGroup 6 0xb520a9c0a702060124175808b137600c402085ef02a6266c0c489c70d5206842d5817b091e26f411d8e130a5e38120d0c04905d6022c4dd80a702a6266c0188189138e1aa4814810302161e2a0c4c049001616dc38f833f016d054e018812902f60a62086c04900161c845628912814f012417581531336040c04589bb0062046c4e386a9014e10ec2da815f09e6042c1e640a780920bac04589bb02a6266c08d89c70d520434018806f03120e240c381a1014d062602482eb1336040c045804100de17bc28e85150212122c11d8e131c0a156c20b411b8b661c72086c04905d6054c4e1810d1172022c4dd899b0d4600c40378189021602b44b581a102360e220d0c08b00920bac2f78a390f520684279419383323a3c10b8ed083130124175808b1376054c4cd86a302061912086c04905d6022c4dd899b0d46040c08681090c89054e081804905d6022c4dd80310082001c005819902a602b40548339053225ac449927301fa08bc4e388bb0e4a0cac14a9317008a0acc496805d1386116c4c2804b059e098465d41538116054c0b5d1450531054e02482eb011626ec0058007120616740818031011217bc2f3831906a20cec19b816b138e25ac26a80af0f3221fc14c810703261bbc24789bd02a6146c0c1c51d0c49054e018804900de0e241af84f31cb6060c10b84c9057e39ac2988fbe82070124175804101ce040c14282268253002c2f280b68207039c02482eb011626ec018806f001617b4081812902a606241f5839b165d062604585ef01ce040c0a9804905d626ec018806f000e002c1c49353117603bc11341538062022c02482eb137617b49a18328825317b49a1800b08760fbc2a1832882070124175808b137600c403785ef000e002c27987a9091e157443c81f312061a2c07983371335022e018804100920bac03780070bce002c2f6812912d6022c2e685ad0b4a16c429489030d1602c41a883371336040c07380eb050a22e427986cb1746189487b882282070124175808b0b4a26f42e685ed00de002c294810309e6138c6cd8dcd0a623702081c04905d6022c2d789c70062022400580070b62240c151879910fe1e5c400879520da1e4c3fe85ad025225ac34583530b9e26dc0818657138219cc316833713361c941a7832d031216944de858f008201bc143827b0e2a1b0c4e287070da219f44da86b1089a0f642b389c30856100456c8617075626ca081c04905d604a44b5808b0b5a16c4345833713360d442d789c70016001c481832d0b4a26f42e685ed00de14a42c78031011201042aa8f0910fe0a143cc82a281170124175812912d600c403785e70116061c081847308e2030c096c6d50c45040e02482eb020626dc094896b158a271c0188089000e002c59780b1112605e434180ff048a24b445d89c10096195c5ad410380de022c0c3804905d604a4053c96b08ce11942308893136a179c2f6819900ee2e14100894881170124175812912d61444287850d01f6012417580070016144445d812912d62b144e3810313360c9c04585ef0a1600c403785ed165e478c053848d0d1615741a782e707d5040e02482eb025225ac19b8103025a1a2a094c0310112012417580070016082c09492470206271c48181a909ea144428788bb13860ac414c80e705462a5c3ca412d8a1e01bc0ca85e7262e1892094c20b00620124175806f025222e4288812d035216c447481870682054a0d4c06f001602dc26a85ad030d04b602482eb069904a602482eb13360c8c1058031008201bc0868129020a1eb40bc9293138e022c0c3812d02a6157414381a1937a060e024817d042e3f8c2988e7882fb085c7e5408b81ce010402482eb00de13d426f84dd0a16143c286855b145e270c4d989bd0d42022c0c1817d1caa3e6c2978f88830739747dd852f1f5505f615283ad10a9022e0458ef9075a3c12094c04905d6266c0208007001604a407582850512240c55989c70cba3c9a0a9c04905d6271c105803100de04b42ae89bd1e120b5432c89b708ca2702096c00b0bda27e4219846d016504a61918041033206fc6cd8da91b8e084409681991b5204340208007001617b412e82651b9204a407184f30b8e157a096c2a5031a245c0f786090a0904a6003825d095e038a076c5ef000e179c3bd403180920bac003800b0062060c076924f025222ec481812d133603ac111896b0cce086410a9218825b060c14c41298306010431882d7055a0f9c142822301f103b60c180310252054c2da822301da0b3431840ed825204b40a98223086e057c2da81830062012417580ed12d6199c10c8215092d054e0c1812d006204a4020804905d617bc00385e70016054c37681a902fa11dc15c848b0a421204482838b05a222ec4dd8903136a03b44d984fd0b3a11541b88d9f1b7a344c5ee8215034224041ba4371830601041b88049072a34546fa90171b7d0dd62ba931285a300c40a981830c620b1c30182cd8ad60ab6020804905ae0ab2076c007001603b445d417d825206a4096817d088d0b1e53e85c5118906a60188153030604b4094804905d601bc2f780070bce002c21883a504460dd40c386bd25b6122c38e82990a020f3c0d488bb12d629f426b41a98446060c01886310fb608642b54183806204a4168812d025201bc2d68183086227ca0c1c12900de) (ReplayFast.packedGroup 6 0x36dc2628281039a24bc47a83af0b824342028c937118a01444e9420180de17bc0af837283f30b1c64e8c990b1a32640188127025a32a44958967134e23fc26782af04262cf436941a182ca001c03180f90bce0744312862303420b1c6528609195106862328045006201bc003819902ea07ca0b2c00700c606840e880f9074a179c381846502ca18940fc82c7193a184c64c41f9808a01bc00381990b6a07ce310818682cb1c0c23280f9074a052c0b241a181f20e940248467019e0d4c1ac82e502cb111c0b1c0310016169c2da814481f301bc2f385ad01f221c425d80f981f2179c00387bf0b5a01bc14c81630a22061c0b281f3034107be52384b712890686160904108c2119401881990342034c0a7930b05821bbc02485e70bda0664327829103b203a418c81a903de291c51a8a4312ba2514445826104be20ba0f9c06f0b5a061c018800b0bda10c4294855109d507be4cf89890dc227ac44b82a105f220ba0d4c5ed0bce193c21790388343118416086ef000e039482b807e82cb01bc2d68511030e00c4024800b01aa2f1c24184eb0862155a0b1c0f90bce001c3df85ad00620124037800b0bda06640b1818708ca1184233805f17b21fbc30f864f008a07741a98359030a0b9438481450b8e00c40c2800b028a179c2f6864f009213b439085510f0e10bc3e688870f9e291c32f897482c703e42d6806f000e176c287850b01c60ba415d805f0e65054e4b688b1009a223207cc29901f1047e45987630ae2257a07cc11f0bce16b40378153030e143c07c8e1482ab2a1c45b412d84c604b465e40f980de16b40a981870a2203e41058049000e178c0aa81630e3a0d0a0b1c5e700de061c28785110c3e001c031803f0a1613d40448031024e17bc19a816302ca19f434a86f900e2016408a877321b21e4442b86b7145a4ad448d416380de0c440c3415580de16b40a981870a22001c031811f03b2178c01f850b0a1e13d404480310092179c005872101d20bbc0d0830506160c2409f815508ee15441258afb02c6230c171807082c700c4093805902c61e2408988d8834301bc2d68153030e144400385e30062427c0aa817b0aa210fa0b1c0070016246c94d884712390556024806f0bda13bc9a18556823f01142f3811f0c49054e2d681a0825b098c5658c98823f06a402280f9041616b403780070bce0aec30f808b030e142c07140f9809204b44b6811f01f206a4458829912ce05540a98351008a0aec0c0897d12ca25ac939825303f226020aac5ad00de0c320a9c049033207741a98359049a0b94446896b009a2a8c65e414b830219ba07cc12d12da02240188127000e00fc0a585e3116223ec28380f902270c9407581630225052e01f812d011216b4037851103de061c4b5829908ca1184233896712f625bc446872b047a21840c7874b029601d44b280d311a9047e309811e825b047c30980ab023e0e440a981a901f6074458040fb8332090407d804503b9047e2f6811f025a05540f9934302a6047c096815503e617b49a180ab0352330436a81d083e714842d6841b009201bc2ab817b1dba3c1c94f8efc82f7136c1af4155815a00c40bd909e825b047c2d6806f000e002c4b681550532259c0d488b103e60d7c21a86ff025907ce6df8cc101d6013447d80a9111906a62d6806f0a220d7c2784155823e012403781550a2207bc1af896b16163b720aac11f0b5a012400385e70332178c45884d5035223ec5fb812d1dba36fc7838e8501d607c48f7412d8a16012403780070bce17b49a184db0496155c4ba897912123bba08fc5ad009201bc00385e7001617b40aa812d26860d7c21a84db0dfe047c94a850f0a220edc2ab82990bc605ec4b388fb049625f4458898101d61a844ba8de6825b055401f812d011216b401881270092001c0a9896b12da07bc45885e30a0e06a447d850f12fa0ac41db8981256a16ec3ca4181809206020f7c5ad006201bc0038511030e06a4230846702e604d4030888d11aa0b0414d874882a716b400380ab02a6017a0aac5ad02aa06862ed843509e1055614c85ad009201bc2f681870a2205549a184db023e155c0bd896d1162259c1318051009a2494446824d20ea06061a8835705c905ee02480ad1089055603785ad030e142c288850f025a05ec4b580ab02a905ee2f7806f0b5a061c28584ef091a001c01881390ab104b614c812c82f341940c3412d8592047c2d6812d02a71444278412d8592047c0bc85ad00de001c2f3819902f6061c1c4846508c2119c1c5805f025a0a140a98e951e6206947a0412d800e017c2f3812d12cd05ee164811f02f2143c285817b01f6259a0bdc155015602a445880eb11f505e60248dd105b237d20aac0070829054e66882851939047e2d68031009201bc00385ed26860d7c26d85570a220a6484f80ad0152178c4b688b112ce2234026826282070b0441640a7a51a042408f86ee808305544cc40318082099c01840418062010416b83e68117002c23283e8806300c402482eb011626ec08180a72052054c38e89c702f204a44cd810b0d521e2a0bcc04905d6054c38e89c7011626ec0bc845b0d5201143c2899a82f301240a9871d0116029c81482eb136e00c40bd8179030206263d38f268303271c16a8657048a27020bdc04902a61c7417580a7136e040c7068181067a))) (q (ReplayFast.packedGroup 6 0x118c024800b01f202ac28d818702c616d40c0884512222e8c4bb889d015e06d40478d5281f328440188049001606640a1853f0fb2263c183830b12ae285c0ce86c31db1025e03a806f009a065438680970c3a1404055851b00b64b22055ca11134e012405589bb0d923dbc79782851c2502ae5088595134e0c9c0188127009204d416388451222372c0b38977042e268a04bc46300620124037800b0332050c3ec813f03020d642da81dd07a6061a03ac06f009a06543868463000e169c35e81870a02146c28980df006204e409b89bb058e24445328ddc809b03e4026875101560b04377829900ea1f8c04b8131113a279c03b895682631f8c16086ef026227c4453807712c504c63f182c10dde0e940188131029604e403f414b8bde123c0b241319122267c03b8946812f02ac03a87e30ea203e414c804d05821bbc1d28031009201bc0058461012e061c20785b502be04fc42280d301aa02bc098814b02ca22444d488ff12ce269404784791465059619486a90bee175a0a5c329136224844c083cb01e6135a098c9d3113a269c50d8a03131e28444ab891108ba172c1508565046a21da04bc04d012e02aa03ac07502c60134055806f08c2061c04bc51d024612d203ac7510bde03e414c804d01560b0437783a5000e179c1c5814b00ea1244331848b0652025c2b6818b02622254448845506de1aa41938c5102c9062e19489b113c20f2c1b78f3d050a379a098c5ef074a124424583290cc604c44cd89b3064e062a098c18f0cc611642b687250b3620a443f85ef074a124424583290642062c4ce852705b204c20c5c59b0e4a1f2c3f68459031e15b41b7818b0a0205920c5c2c5007e0eca0b2c60d15fd025e3a885ef01f20a641d2849109160ca43318163009a02ac16086ef009201bc2f385ed0bb2267c44b89b513e21174354818f0fe210a44f481870aae0e244b4896f09ae0a1404b40758296179c003838b02c61d442f78299009a02ac16086ef00de17b403a85d9133e225c4da89e513e211743548327031e145c06c80d5030e2624470846504a60a8417889eb1e7a3ba46ee823d003601cc59a903080eb052c02680ab05821bbc3a88031024e01d444a88a71126226c27c84550e4a166c06c80d5111e2214178818b0aea1eba03ac04d0ea2059450780d500ea23ca0b2c14b01f20a6402683a5009205942ba8183033e236c2be88e502621cbc12988d6833f034c06a89b9131a094c0984183833e26920b2c299009a05944d280d500ea23620b2c14b0b36063c0b180f90532013405583a5006201bc00586a9064e10a40c3846502ca26cc4e089b909f2035422b813d0a9a25aa0b2c13104a6059406980d5131905960b280d920ae255403988e482cb01d446b41318d5204c20a5c1630ea203e414c804d01560b043778031024e01bc44e89a71436279c4dd818f0e4a0c9c0a58a030a2e03640c3898f01aa119415082f111ce284c2ba823d14c1052e44e89e70062049c0cc807712ae091c101905703fe4cfc18a862d131e239c5818a1681570134037800701de05940a582b702c602aa0b2c8150ea203e402680ef074a00c4024806f000e179c00582c514ee0184311867d16a218dc2338b87030e163c2d385b502c6211409f80cd103e03541c4930102ca05f419483cb133a26c44d2899f174223fa0bec9d31436280c4888ba113cd05960cc81a307c203ec0f88e8e81f728747ab817d13d903be2f381828157061c4649040809b059402685b3066a03ea026c165029602ac02680ef01f20e94018804900de179c00585ed034217342d385b5027e0b1c0f383890fc6068c28086190d7e18dc980864f052206a43078dee83cf03bc13580aa83470f346e541a181f203bc23383a500de061c2238165029603e4164804d01560664077824d03ba0e9400385e3058e18e42808df31b9636dc01e817f83e200648ea4165809a02ac0cc80ef049a077423381650062012403780070bce002c2f68163030e05fc074826b0bc6051409e865506c60c5c31c8651034505fe0bf80ef08ce058c02680ab033209340ee80f9074a00c414c81e7068605cc223417f82c6264207dc0490e4103be02680ab000e017c83a835300920d6417281630412093c114873307ea03ec07c83a500de179c2f681990e4203bc0fc8bc50d1e2f2c33e86b90c9a061c23081a90f0e05fc0968cfd194633ac26989a682ff0e94024815302fe1f3c1fe81a113c2274c4ee899d06461aa439b41a183321bcc1d6883a82ff001c005817e81df001c02f800b01de04b40a9817f000e017c09686d705e206840ef86f2834327844e989d90cb2214a077c6d712ce267445b899b136222444d5845d05560c7417886592061013605580f90092001c1a88045056a060415d81630e42140443d82450342017c0fc804d025a336468482d9133501360a980ef133a22dc026889081df1b5c07788c51106232c45c822f042103be077804d045e274c4ed89b304230bc442840ef913a1df40778ddc83f3001c02f8983130e22d4447804d0259068605581db0a49059607c85ef0916059428a8045095e1afa0b2c0f90bde123c018855102be0e942f392a50c3d02ae14c80f902ca068405482c70dda02ac2338089000e018c1d28031024e179c0cc862503f2055410080510652163437483cb054a13f45f48df31bba) (q (ReplayFast.packedGroup 6 0x27e0cc868f00620124037800700161c1c18b830b027a050c2d5884f030d01360568121000e027c05481990ffe027c0bc80ad024202a4026803100de043c344831f030e143c1d2819c821f043c04f8179015a04840548045009a01bc0c3850f02c5043e04f84610db1027e056812101520114026841b0062012403780070bce002c2f681830b5a1efc287818708ca1184233805f036a0654218835f09ca155c08d82230c4641d41fa83530c9e0b94148814503521e1c0ab81bb02a6043c04f41bb99be0fdc67941b5815a0484003806f030616b4054850f030e119c02f84650d9d06560c185ad0152143c0ca8823095e13a20cac031015a0484003806f030616b4054850f030e119c02f8465008a01342f785e70c4641d42748353091a0a5409b8104830702b409080a9008a01340b1c1070f0a0422090c0a90a3a0134018804900de179c00585ed024216b407f818708ca11840ca813d02c60c7c327830b0305058e005804d024203fc0188195027e04f403780a90a3a16b40c3846108ca011434484510352253408b81630062049c003819901ca1b9c07c867d06a6077417f41958062053c0248195052202a406981210bce17bc06a869b10450656054806f0a3a04842d6818708c211942f385ed0332193c35781fe8243013408b812082cb251c4a4894f04a628d203bc88f128a01dc4c4412181521474037819902c6048434780d302f2061c2308467063e05920bcc04d0062002c0bc416381521474026803100de002c06a8163030e05e60b885a7027d058e0cc846108ce058c0b2c20300fd058e2308465015201242f385ed063e1a34875412181521474018806f000e03940a781630242061a0b1c04d006201240b8816302160cbc172412180de02a4018800701ca053c02485e70bde048434d8709008a17b423284611022193a090ca770151043e10b82150cd5027e04f8d4c8153065405680070152018c0ed8121009a02a41e185cd0bb600c440c810e811f0b8c047898c821f013400380ad0152018c090803f09ea039c01880490016041c082850b09ba491c98b891f0632051432a80e30062049c0cc8bd30cfa01c4087874d0ee628b448d87910b46059a054c16502f202b402691150152041440a81a1856a1cca0b2c1210b9a176c056804d0062001c0d0851109be017c0da81650e6506d60568814834304842e685db015a013401883a5032a06764318446832b0484056804d0bce11f20bcc0ad09a1059615a88190209048602685e7015a01bc018812102e205e2090c0ad00de05940c081630242061a0b2c0ad00de179c0b2816302f10596056806f0bce05942d6817883230d4c1ac82e48307207c1a982e482cb013448f810a815b0134018806f032a118c056818702e229ac0b140ad809a00c403781950a36041c0b7923f015a057e159829481f3012418282e4815b144c28d902c811f0b8c2c58681141501d60248f6b05b23f9202dc98f130a26344b284f71332265c171831d0ade1cda026c299009a01bc0ca8049011e016c2e685190e3a140202dc08f00ea0134231806f032a01240058191030e14042d385b502be058c022884500b613342e286ad024a015c057839e80b701bc02684630322065404785010c2e061c0b185b50092169c422815f00b601d405689ab1362259c32c85351c0629b42648df0815b058c2da80490b4e21140af86a91302288c0da83291b9a370c6e38437087a14ac252408f80b601d4026846300de065404786bd0402169c2da81630c8a01240058031027e0c241728353108a171435680d313aa064c098881f0391023e02d807500de01340ca808f015a173441c816501e70f4c0a540ad811e016c026846300de06540c385b5015a0b1c0dd8dca815b01bc0268463030e058c024800b0b6a00c42d3813f06120b941a98845011e01d42f785e70332034c06a8699103e02b43568adb12c902b602d807500de01340ca81990c8a06d407983e11d1e067447e408f80ea01342318031009201bc00580ad0342061c2d385b502be058c07c89a9027e211447f8057028e259c05788910306023c23c8d8c83430f4c02640ad80b626b403a804d08c601bc0ca8031024e012405688b701f2061c2898839134a052c2e285231362062c4cd819f1352195409b895311b20bd4487419f8d9211e47ee418b8062001c09a80de829706646e58db7039a32a207cc06f009a06542da82c70c8902b6026846300de146c09281870302058a02dc04d08c601bc0ca80f9125618740a585010c8a02b40c385b502c60b1c0c0805b024902b6037804d032a03e4495861d0296140432289b100ea26b42e6851b012e22dc2e28185015202b44488967045e186c4d5865908be48720a5c463009201bc2d98191012e1c8207cc075009a118c0378195009203e42da8523030e052c322883900de05961e081318bee0ca207cc07500de01340ca80310092002c07c85a70b66058c09f830905ca0d4c098864502971404354861d128104c616381030a8903e603a804d08c601bc0ca80490d7a061c28d85c50c8a14043518721127a025e0cc835106a6025a03ac04d00de065402480750236286a04bc3d303b901d6037804d032a269c024870d00ea025c49b80f90a021af430b85b502c6284c4228977036a19646e382891dc903e6037804d032a025c49b8075134e) (ReplayFast.packedGroup 6 0x40a401d8071013200c4024806f030e04842e881370c8a02ac098899b136226940cf89a8815702ac50d414b812200ec018806f02e2114c0c3409b812200ec018806f0136052c0b88bed0211052e04880610076026c28086450122018401d809b0a0201243978071013201bc0038167030e052c28b87d10e0d059e01880490bde05e42d58175091e057c0fa8a1d1eae272c7e9415f809a40a402483291dd23cbc16c89ba829701bc2f780070bce1c2c0c341139be63c141428f4a812300ec0388061006201bc14a82b501220a640b88187017f144c40a409b8b6216fa048c04900de17bc2f3835705661a64383403b80e202640308031009201bc2f785e7001604f418b8707017e061c0a585bf0d32057c2f3806f0092002c0188099027a0c5c38385ef0d32052c51785110a1a13d433e804d007602440b18167013627ec3508a008137044c044809b044603120b3c91b0d422482089c31b0062049c0b488590225058e4e186a1138d044e018812702c6232c089803f09f5058e15386b6812301bc024800b0062026409e83170e0e19f40268127134222dc4d6899b136223fc2cf805901222cac89d8794812323fc02689a10112024445181a7112100ee082806f0092002c0188099027a0c5c38386ed009a0e8c33e82910152148401d8163134222dc4d6899b136226944ce859f0e521724190844f109a215c41490610ada1d9c4cf8643135500ee02485ef0bce06646e58ee91d1e3cbc7828ef905b200ec00e91090e7d058e02683a3147a0a143c6414b8cfa013401881270092001c005816b0216140409082c71c2637746e582d9138622e44dd899b120626dc2e48599050221640b341218a36048c40940bf80de0124005803100e2026409e83170e0e02a403085ef0bce169404b80d301aa1a6204cc049013102a60188049001604fc0a2831705c901c6030804d006201bc0058199069e0d441a980a9017e01c40c3817901a207fc04b85a5028a237c19780b70f5a03342e184c301e604540fa8d52822b031413f82890ccd03ce0f88946812f041c14c809681a300c400585a9066a0512062c98112fa1a844b340978f5a05e41638501034501c60378049069e1c1c25984f5017e02a40378049069e1c1c33e835300c217bc00385e70d32025c03880cd018901c60548031069e018403780490e0e02fc33e835306320134093800b011202c445e80d1066e0cfc01f869300e2016408a877321b21e4442b86b713f605a448d4097809a00c441c850d012e041c09088bd066e0cfc163850101e61422090c031020e013481483530092001c00580cd16aa048419f833b066a170c16381451a3e34546878d1d1a32344429082d9202904860838299058e14040a58508817f02a403783530062001c0bb8173030e02fc090809716a90486030812100de01241a7803102ee061c054851f0e0d048605f806f006205dc0c3817301520d4c003850d023f033402f40bf80de01241a78341067a00c40bb8187067201840b7833302e602a4383835306a206640ee80cf017e143440a40bf8332077427a867d009a001c8148501102a144c41c80df267e22cc3228a85023e20ac0258193113a073419440a980de0d440308031015205dc0c3851b02461ccc07740a980de01241a7870700c202a409180bf030d04064528ab0817f04840bc806f00920d3c383835306a2013401880070016045c06a84af020204f409f82c911be0cbc05f412182f201bc024834f0e0e0d4c1a8804d006217bc00385e700161a6437d80d30efe045c080813d027e0b241f180bf866a14842d285012052277c35981a30de24b8c07d8fed2146354a054c35306a201bc0cc81dd0152061c28d80ee81530d4c1a880310bde179c00585cd2082027c34c80d5027a04fc2d2832f0215027e018800b01a604f409f83e3024101860268031009201bc0038199008a1a3c04f868d01521c2403085190c2e061c37d8179017e038c03280cb058a05c40948353032a060c1118c2b20b622942e186f107e234f46cb8d8b1b0607c49214129806205c4024800b025102fe03081990d1e027c34680a900de0124384861d0c2e001c13480e3008a0f1401f861d00de14640c381790df618b402680310092015c05681630b6216dc3c2817102ee0b9407482230eee08a437888a50cca1acc4208843107a1a743b487b10efa063c22f80bf0e360aa40e7828714f6024c4b34163815a05e4022804d009201bc2f385ed033210440c18b8506a61bc42e182e5052a1c7c3bb88a516b61df4447412985ca0a540a281218b4a042a030c06f024214740c38179013e1a3437d858f000e179c83c804d0746012405487090cfa066434780450062058c0ce80610c46094429e864301d205dc0ca910f0252045c277817d0652076c0f383cb01b626c40da870f1d65079e27781790332068c1f081f120cd076e194817903323abc0da83cb143a3f2a0dac1c9125506560188049001606520cec06f0a3a061c0bc861903b2060a0cac3351151060e03785e70bda06640ff926682f30134018800b0bda2e7a0b1c06f024214740c3804d00620b1403280cb009a00c403281710746088c2e1932f009a00c40328a828243027c34681990d1e40b2087c04d074604b406d8c9c815b0134018800b02ea02c2054c09f006201bc0058317061604f40a185ab1659))))) (q (q (q (ReplayFast.packedGroup 6 0xf5435f80ed09de185c0248007014e0b9407c830901b9029e04b804d066a0ccc19888a5014e16e204cc05900ba185c0378519030e025c02680310092002c81484e70b6216942d78299108a04fc45280b706120b941a980cf0b8620fc68d88f5125603ac455405d800e017403780590a32061c04b804d006202640ba88bd0182272204cc09700920264172835321f1029e0bc86f10f5a0164026803100de1484062854707620b1c4518ae50d6502661ac90f8812f0164022803b009a00c40378007001617b404b83ef028a0264053863d030e05dc0ba85b70b620a4c81480cd00c6185c05f40cd80b2025c04c863d0062002c0a2806f030e05d4003861d0939029e04c80310016025c0a2805900de001c0b881870a32143c02f80a700c50266018800b012e05140268059008a01bc00381990132187430c907507ea090412680b3019a05c40f940cd809a17b400583ef07461bc41a98031028a08241c18185114a1acc46880cc813300c40058097028a17b402683ef00b2011401d804900de02640c3817102ee05d42db85b1052640a405f8617222a074409689b11352266c06d86c919e102fe02682230de2229435988d1134222dc4d789b1133624ac4d58967031a0abc11882f6813318f402c40978062025c09b800700b201bc2d58869030d025e0378059008a02fc026800b012e1a2c05b806f00b203140188107008a0a4c163813d205200ec2f780070bce17340bc85a90a8e1afc0d180990d360c3c06f907920b6459430b88af114a170c68d40df8de200ec024806f0bce17b420881b90ca21e1c06682871b820fe46e240cd8466259a04cc031020e01640228293009a1a2c814800b016e1bc4163813d013200ec024806f0bce17b424886910d3a053c25c841101d206e411486510f0e033414388b7135e26c447f899b055615cc36287aa819b01246e1879d1b79025e018806f00b20314083800b027a0134814804506a6025c05888bd00c20cdc19f82c7019a17340bc85470d7e068c06f86910d3a12e401d804900de179c2f68199082219443c38673085e36cc0f8816481bf05e401d804d0062012403785e70bda01948b284110ca21e1c339842f1bf20fdc6f140cd80de016402280be812f012404b85a90e39025e0378059018a01348148223012d03162d2820c812f0d4c02684d901320164018806f012e357c378854b1659025e02c8045006201bc04b854b017f18e40c34097868601341a983190a42016401d8031024e0124003800b017e353c6cb8d771b060b6434f841d1206271c0b4879910fe40d480a82991b16041c2418096817f013402c803b0092001c45286190c2e018c06681d11926321c644841f0d3d02a602681991a7a0c0469c8d37083e25c204cc059008a19f404c85150d7d026633e8059008a001c0cc8b08812f00c403785ef091a151c106848a8123263c340807480c3066418992b680b300ec018804900de17bc00385e7033201640a7809100c204dc04c80970d2a038c5848bc505660d440ff8105017e0b1c054926d0a0102fe2d28b66812f0264018805900c204dc037851308f6121c04b81868133179c04c86248157013401880cb22be22f204cc03100b2018409b8091029e00ec02685ef000e179c0cc8099049a4adc06688bd015611ec34a80e305762c22055c049020e158416380a90732140204cc03100b2018409b8091029e0134003800b033202c402f81a117b21ccc08285c306ba0aec0ff80e308f60b1c6888d0d0c7e09940fc40618092018401880910016148c0a2406180c200c4048800b028a026403781710892061c0558295251a498405f862e815701bc0c3803b0bde001c2f38199021248fc285869503d5018601880910016051404c8059029e00ec026806f0532026c0c38185018a40a447785010156018412480a904520d740988345116e26b44cd89b11352260c0c687d480c30a640cc80e903fe0184054811120ce04c44cd8bdb00e9031602685ef0a16154a054c0490332384c6ee8db705b2294a04dc2990062002c0a285ed009a0fbc2d8850102ce068a04cc03100b200ec037800706a20d4c0bb8173068a061c06680e30a2621ba048c03100b2053c02680490016066409a813905ca21141a98335065e02dc0ff8105019a170c26180f3022a35846a982851a390166018804900de001c06e8059030e01c407c853f066a05dc2d2809680e300c40058b5880b3001c06f849101ba06642e68559252a144c25984a309622f4c2298b8d03322f4c12e8031009201bc00582770be60d3c0a187210a42155c280815f00b2384c6ee84c71c09016602680591e7a3de417d80da80b3002c02685ed07d60fc402c8f5f1ed63d2c24f8b7e80b30134142808101b63eaa01dc049007601c402c872080c317bc00385e704de1c2a02cc5b70b5202a201dc07101320184026803100de00ec048809b024216c451781870a1a14441d1814b01ce05b411180590f4e4caa02cc049018a04ac14f805902c60a1c16c8f290432355202cc04d009201bc4d088b7135a26c44d2899d1062113c02c87290b3e140c1b788d9133e0c5c14886490c861c1c4a389ab0cfa08ac107414b809a16c42f78031000e478c3b2848c8243026c2f78061012200ec0388099091614040a5815f024205e40b383cc8243052c04880610a02026c2f7848b009a) (ReplayFast.packedGroup 6 0x1e5c944404f80ae042c15b804d205200ec2e7804900160664027816b0f1e49141a980b7114a2e740308d3d1aee1c44557404f809a40a401d80070bce002c2f681990ce211cc2358b9d01620fac1c58baf0b8602a403d8925111a216c4b6804f190d01ee0269029053e15fc0318aaf0e221c4c038c41f075a2732031c80d1aed018602685e70b86016e377862280af00ec0268031009205b407e80ff2052045c03086710a46088c452805b00ae3c9c6ca8fb3042a216a02dc223009a40a40c485010c3a016c3034061806205bc0b6821f022e06645ce804d01fe40a407e803b0092148c02d80611aa6353c6aa8d470e1e2294500846f047d0186018816d01fa03fc08b8199173a05bc10f80490a46016c0269029000e18540308f27198e3c047468501002a046453b80e916a209cc0a78f1701ca13248b5405b80b601840318215130223744b340638332340403d8ed080c30134814803b001617b44528831043211bc235898112e225dc42d83eb084a1aa47d2405b809a40a401d800b0bda016c452883108de11ac1f586f1050e35ec10b885a80b706646468d951a7a35740e682871255015e02690292315014601d80c7000e0764573403b806201bc028806100c6023c01d810b023a088201dc057044601bc03180510246061c0bc804d00c240a402b80310016016c04c813f0a8e00ec19489f512ee2b8c488403b811e0184037806300a2048c0c3800b00b600c404c813f0b5201342a3809114ee19f40bc902900ae1bc4290807100ba049c01d809b0db618b433988a50d660ec414388a28137013446c88cf050e0a1442e409980de018c0288123030e016c0388179011e0134030902900ae00c409380490bde04ec2db848f0fb21bc4177809114ee19f404c8329013e00ec04d86c30ad203c437b88d910ce4184293409b809a018481485ef091e0ca40bc808f135228dc14382851bfd00ee0478057007626bc04d897e813f023c02b89b11302026e143828509ad0266030803b0062049c50b88e71436284436180f0812305e4047804d00c240a402b85010d66068c41880fb0262056c6a9405b80de018c0288123030e00ec01885ef0bce034c0a780d50d36016c09a85b70b5629dc04d405b80b600c4024800b01a216a484e405b8bce00ec2f7869b00c2122c0bc808f00a2013401881990b7229dc09c805b0a02057c07d8ada811f0a64028811700c501d611b84131285018e0308051006201bc0318517030e01d40b8810b056e247c06a807080eb145c06a9041030201c2031c05100c601d48208125102501d62f385ef0076014403182c50d2a0a64030819906a2060415e82c10122023c2808d051daa01d43d08f2a80c701842f7848b00ae014401d804d0062012403785e70016066404c851b030e05e40b8878f02160adc48f816b00e222a41a78353015607fc03180d3173a170c34a808f00b634fc1798a928133014403785e701320d4c1ac835d0252061c28e83f28133179c028803b006201bc2f78199173a205428e8a77030e1a6c0b8809e80c7014401d85ef0bce29dc069869a80c3014401d803100de17bc2f3800b033214440c385b10b4a051409f818100ba1784069806101321a6c0318b9d208224a4312406380c6026603780510a22061c2d285b1012f00c4005853280c7013403083a300de014428881870b4a16c4018800b028a01740c0813f0bc217bc2468c2509dd018603780510a22061c2d285b1009200c40058145108a017402b804d00c22a3c2e1406180de0144288818702f2015c2d285b1009200c40058145108a018427386f1030204fc069805d0bc200ec2f785e70152035440f80f30d3629dc0478d51050e3662030c051006201bc28881870b62002c2d2814500ba040c0c0813f0bde001c06a9041174612343ba84ee80af01440268031009201bc00580570a22061c2d885a5117a21140a2405780a20134018806f00c2146c0c380ad00ae0192030c051007601bc2f785e700c6018428e818700e20a3c53b4061809a00c4005809700c205cc05b4061812e0cdc19f8060812f018c028809100c20adc3c2816a80c3140403040918062012400585230e4216a40a24061807600c488f809700c601442f785e700c226ec50a809101b21a54501867f00e9024650a85ef0bce1a5c04840618062447c031804d20520144037800b033210a40c3817900e205d405681a300c2034c0a286cb0a8e151409881c920cd025e026902913fa285c4ee89af012e28aa031c05900c5025e1c986a30225018e0c08051009a00c4037800b016e02cc0ba86ef01de061a02cc05d009a0cc4169868a80a301bc003819900b2011404b8051013207ca028c05100b2187404b805d000e066402c804500a2047c0ee405d80920642028c09700b20134037800b00a2061c28a818b00c602dc02e4063831600c402488450272174202ec05900de01440c3850f012e011448f8109000e01740318ab9058e043c06581d080a3001c02e8063009a025c02c80450bce247c3d6862300a20d5488a81d1025a2684448896701261c4c6464051812e0164022891f0f5a05e4003805d00c601341d18031009201bc0ba88bd108a03142a382c7021e068c028863502a9017604b805900de14640c3805d0133013401881750a9222f202ec09900de016428c8187012e011448f87ad00ba)) (q (ReplayFast.packedGroup 6 0x1f34566820480af17b42f383f10c9e012c005804d07d60114027803b000e11c4061838b148e088c4a1404b808a010401d85cf00620124037800b033218b410181a90e120a44185834f00fe04f40618184808b00ec2e7804d0062012403785e7001617b40478075008a188c7c5847108d20fac025822300b22b14058817305a629541ac864f0e1206a43c381bb148e015a025c00b009a17b401d85e700ea0114311846907d611c40478091009e173c0248925016620ac378805b0095011603a808f00761b540388471008901c6027897b008200ec2e7804d0062049c024800b00e2223405981850e4223ec2e188a516fa260203ac08f0122013c01d804d001617b4237847308d6018c1f589710166054c378804b0c1a241a031c03b08e60134018800b044609140b980b080ab0104026800b0d4a2292027c04f0076002c105804d0166030c2e7810d0116023c03a404f8416010401d85cf009a0124095804f011e018c0258091012e17c404c847100f6170c0e68ab91e520b6402a4099811e010401d85cf009a026402285c300e20612022c03b0bce11cc126861f008a41d204cc03b0bce188c23981d080f7010401d85cf009a002c2f6847108d2170c1f5818500e201ea04bc09100c62ac2048c03b009a4672031c04d041600ec2e7804900b60864027804d0076001c2f3800b0bda11bc23583eb0716018a047c0410076176c82082c50fa5013e026803b001617b40cc9103011e11cc235866d07d642fc101804f0432104a047c03b07a201042ed85cf0092179c311808f0d961c7403a408f80760134881820b0b9e0124027805b8e3a2292027c04d041600ec09580410b9e012455885c31572015402782d91e51015602689b70126224a027c2151561012e0208049191a331c68189cb19490106026803b00b611ac01884731642013c003846f00be0664111804b0082074402a866d00ef080c323405584321c4a020c04b009a00c401d805b08e62c8400585ed08d60fac23783a304461bc402a804f000e017c1279075056a0aec0c088310082094c57a89b680970134018803b00b611cc590800b0bda11ac1f5846f0746088c3788055009e001c02f85e70716012403785ef0332023c0258619049e41d415a82bb0cda0d5c0c087090f0e01dc34b866b0efa02ec410404b809a00c401d805b08e62c84111800b0bda11ac1f5804f000e11bc02f83a303a232346768cf50096108444c408f8076016c0cc86b480f7012c444405b809e015402d8075809a17b401d846d08e20e8c2f381990c46187c126804503ba030c11188a500c204bc0248007033201d40d4868f0522037203acf1f0c263eba030c03b08da179c2f681990539016e02a804f0076112c02680310092002c2f686d71642088c452805b0dea11a41de83d107d61bc40308ab10b86012c0b7889911122234453888311420524116859f06560abc41b903120c20bbc38b82e50596224a025c04d009625c4492882b19da108467a404b809a024c46089330096085466340618076013c02d86f507a206641fa824706ae07fa02dc04d00622c841118055114a013c02d80610446012400385e7033201d402f861f191a331c66a8d03008a085416c81dd00ba25aa03ac03b077a0f446768613198d01c601d800706a20d4c5e4907480ab00ec2e780490e420d0402a40618332016c0e3804d00622c841118049114a01846cb8d3d1aba0b643cf4061809a00c459080610be207c405d888a80c3088c05d888c80b701340188b210446013c01d85e70bda066402d81d100ae11a4327823703e202ec2f8888c80b7013c01d8a79009a00c4590822300b605bc02a819680b7088c01d85cf009a01240cc8721114a32346638cb919aa340c16c821512d62a4c07c896480af22b4445804b12450156027804910d5013e01d804f08da015c026800b0162088c2e185db00de24e423580610201013e02b804f00b600ec1e8805480c300ec2e7899080ab013401d847500aa1c0a02dc00b009a17b41f5803b000e179c0cc846f08e60e2c058866d0446080c2e18074809f015c027805b001601342f6803b08d60fac030847308de176c869800b009a02c41d1804904464c842e18ab1001601342f683eb0746088c37885e7000e0e2c418806312e225d49a782871ad9018e02683a30afe018c3898071053d018601d85cf009201bc8fd809680b7015c01d8031000e179c005807b08d2018483c840300b614ca030c0610446015c026803b00f611b42e185db00de24e4234804f0062002c0cc808f028a016c4ff8203046e250c4a5888b12ba1cb40318669053d023e2f3819900ba2e74311407b80c2088c02b804d0062001c2f3800b0bda06641f5805b028a04fc02e80d501924cfc1c785c30c9e104c323405b80c2088c01d804f00ae173c026804900de155c84b9321114a016c2e18ab080b700ec2f3847109a2011402d406180ae00ec2e7804d0062012403785ef000e179c00585ed0332110c5908c2f021a1a2c02c846d069e051409e83eb07162e14101870901a603542ab81a90d3607bc3c3404f80ae042c027803b08de11a4238800b185e0adc0cc8061051a2e72030c04d2052002c2f683eb0446170c054803b0b9e01240308711248a2292030c04d0b8600ec2258031024e001c00588bf1262222449d893311ea24dc32d85990396) (q (ReplayFast.packedGroup 6 0x4c6674125815a00840808041002204946158129002e0162094c6111a11049e009801b19cd04964e581008247184408ec01300363392080c0e9015a0084078c0f10082006c65f40f180260102056c041015a004400c8c2b003636aa056c0ad01e20104056810107ae005408e802319b104761eb8041015a040400a802321cd0406078801d0c7502b602080ad01d30f5c07540ad803202b400d8eaa81bb46dc74140ad815a0a2416c903b0432006c75340598c223e6a027c3a9009d01060208b1100b2038406e80e900b219e402080350c1a011202cc059008200d43a287fb07ae184430690971fc6040420d91232389016608e805882430484804411d823a0104306861113963f8a090c1b123c206ca08fc26d21010476065804080b303ec02040279632009c02c40fb8c22175a074c0e922ad0376308804080ff146c1dd40459f2a1ed47ef4041a63e0f5c0228055020e0104010822510ea038433c87450f6a1fec6a68bd51e3d0116020807f008a008401491531a890116020804500fe1d143fd83d701ba2c6484b81010772106c71591231df503760148dbc80ff010403f802110ea425c20d83d7020203746aa8d231aa64c0c6a740dd8056043a03fc0450e8a1fac03f8b19212e0ea420d8fff0a42023e1be8b2880ff37346878dcb05b246ac98288d0808b01040108825008a00a477d82fb23550116020802101ce21d42fd807f051246ac6aa80e710ea0094022407f9e5e03ec7934045a35644f4666825d011e06ca010c36700420114007404180820384112807f1b8a08746e5407f808203841eb80550cf203747458e8300fe34c206ec04101c203747918d531ff23c9a06ec21d01b903a620380e8823308e484b4117894230c208ac01b1325044e12085a08223006c3f2410f998e182466540ed8cee03b403bcc0909b601da086cb6b143e45f41ae86be82134c3479740fd81fa371a083cef90207182477a40f99e4603763048f1e812b318429d8c34804f13941c08026808303e406e8103238a139453690970082106c04a8d311d2232cc298802b1ffd025604a8d551e5a249c666409585ae14c489192131ffe1fdc3c090030266401404a8d50820703e41eb810189ca4bd484b8b75088a2ca40b8901b020e0adc06a8295065e050207cc0dd01f203f408080331519040607e80fb01ff182479740fd8c12372a07dc2d9260a46ac1448d5281f303746e38f291a9e4bfc79340f387ee46b2076c53b094d037607880ed01e61394536915701b903ce0768b190752425c20d84e522ae2fd479c40ed81da03c69918e9c81db3b94076926301df08641bb40dda63203749318219034903b66a180331b7503ae8ab80e98dc6138494891bb088a11941da8b6a81cb10d48b84007800e478a03bc4e100ed038e0f883f70f49037e3098fa0800f05b400340dd8c123cf206dc2d70e821c043e3908881b3006406940d7805e3242069c0d30e821e8c1bb81b70e69034e0e081bd126a3172068c02f191501be0379103078a2e541359150819f18343098f74819b0f6c7fa837e819718443068f6680ab038433c85f90772015425584a116d60e84338917d0dc501b6036800e811719e404540c98c223e0a063c367141102463a28090818b0d9c02440c38c560da450480e1013103060f88ff2817f006c69a40ad80363aa2055c7410f720b5c81040a9892211e450c400b80163f7a053c02f006a3212052c60d013f18447ca409b805e00d42494099a47249ac33c854f0c56138451285830dca0d2c36e4097895e0032048c7fb1f6d023e1fb81e92225022e29c873080ff00cc3da407b8ff20f7a03bc187077a00fa03ac1f10cf5014e24c8396800f001c0294073800e3162038c007217101be00390e880c7001c86a4061800e058202fc007238d0176003909480b7001c06b400f800e003a011c4ad00450166013836509ca15ec84b4057877217e42558a0d0dc612041c34055944e081a028c4e50081013e0179180807f00fc1d2404d87ee0d22025ce790c1a38da024c00725f1011601081d72206470c3ba80a5221d010633b8c071fd500fe0bd83a2807713946039214805300a461540319cce1824731400b842a4722003c04f00760664003803108e619b40318076800f011401d8051009a002c236800701660b4c05840078446011401d83d1000e11b402f846b00a2013c02085cf009a01240cc897b111a012c18c834f03fe250c03988d501a625940f0803f114a015492285c3084500fe027888d031e1dac022803f0076173c225804d16b640c42e182a10c66259a025c04d007611ac236804f111a25ec022803f0082173c02481850e42170c4528b5a8063015c022804f0076179c2f68199009625bc5c280310186088a018c6e10332080c02680310092002c03f829113de01640588135026e26d44f486c709350166370804f12de010401d85cf009a06645668347046d015e022804f008200ec2e7804d0092179c00585ed03320fc41f5805700c2080c23a864b170a0efc18a80b30de207fc1a9805d04120614390896b12ce170c4528587050a353a02bc3f10096002c02685ed07d6011401f803b0062049c02485e70c9e015c23a807f07920a44523896112a2222c4ae8059011202c44308135026e1d844a4895b102e164a02cc04f1286002c02685ed07e20fac020803b0b9e) (ReplayFast.packedGroup 6 0x478a008c5110baa1a12007cb91001e3d4c0078011008a0044007803e8023004400c801d05ae036c027c1c3038240ea00cc00f019200460278051003a00440f88b47122e1ee412e80191645014600880f5001e3702027c00f1ddd011630680211d7100fe0108e868033124447b4011801e00047df8001214d003e5c88bfb001e00044328f5a801f2fec010800f0002006c1fb91ad002218340de88ed1d8500460008e8907ee07c4592839c801f00044078f86800b006c05e4001802213940009257233e00fc007836d000a004430686111632340408e83f7009d003e00884e522ae0294002c005002213940009029087a0f0400d83a5075212a45948521001d00161eb8005000200442728aa70032425c1af841b18b6471431d8efb1dea4c0c77c403f81d2004201dce8f1e2223b477c40238036003a00cc0550045004600c80110181006630880188047000456480e50772455c01f8057012a12141c24019a532004601180fb0076008c0008019008a017c0088285007218348d58fe2808b015c3068e791f2a42d400e80171da2008468040198032467c00c805501c219e401c860d1f2a006c022403b8c22008e00c80010076372c788802300be0144008803f1df201cc665802d01e5008e00c8dcb1e22001479782d91c6e14c402b80231df1015e02b803e8077459c002803b00b500fe0008ac9007d00ee000805f00220a2403b8609198e00ec794407780e6000202dc001000a01dc144801915920a6426082eb17060264047808b00fe00fe07283b922ae1b8c08b916f00b600fa04cc001159219dc02b807f0116023c21c9257074613842c2408f9e1a1c3c789408b8982466c3e38ff7225a18241eb8cc71e1203c203fcef50e1e3bea03bd321023640a2034c01b26b1016e206810c80332b2400c800080a303b4000404b8c524d0a01dc02d2355006621c934300322b842f4806880473edc3fb87fb0f02400c998400f87ee3fec7db40058cf200040458076800300042e980510003030c02d80010046030c00780052389003e04f920e800b154403585eb0231000603f8001000a3ba47b7812b006a085409640058002184494c4001809600040618005003602842728367007640a41d2800f21ea0ea41f2808e8097008c17e86451202459a000c02300fe012c31d80991f363be4000901681332404081404b9b7a379c4808dce8047039c04f80230132012a060d3251ecd026603f8023013203047b38ee91ede0b740958fe8818300cc00d80c126221f02060c1251e4d026677c8f3d13963e6a011c0e7013e4714019807f0132034c3088ee500463baa04cc07f01ce027c00d8098813f030c2a8838d013e20d42c08c370911027e061806b071a154426d84e1178e16240c3843108d20e8a04cc29f01ce0a6411182eb013e2744291924f16f62dcc3548b7880ff030c03f809900c1027e111829f022a03744b9409981860014300809880ff030c31590b1000b001402d80eb0009016e2038243074a40a421b8296803310c48ce4005800a00640944023843204b200cc09f000b001403f85d2800b01fc00c80050022008c02d8eb91da2030401d8db48183008c75c835b25fe3b4a02dc07f00320014060805b01de00ec91e40ef803201fc060800500b600ec6e3405b8046016c6fd40c180320044141807f1e4e006400892ff00320014061835b1e5201fe3068a8d003201fc06080ef0c1200ec6db40c1800a03bc008803301820d6c98440ef804640ba02dc4e506ce016a03fc60d003203bc07f86091b9600ee00284e500764bd458c90970bd210dc08c855100fe14da07fc0ef003200140118367072218246ff8bbf00b700ec97a909701fe111459485b500b5023e3f4808e81ff121481492f516e9006600c80ff0253032c77240ff8032027e306931c80330064036c06d24563a32036c60d24950066061806d0032174c07f809f003a405c00e8129025f01c4719412985b604a46e384e504fa2d447924129a5f63c9a04fc09f1de903fe79486111fc5006600c80518c1a2a3200cc0c301fe006403881290c1a18248e2827d1b9601447954129803a4c1a00cc0c300e203fc036801913a204a485187b9202e314c65f80e91b7903fe061806d025e007403880ff219e38e207fc2190e0200d407f412f8c1a3bea077c03301dd04b616e9022825300cc4e89304824b0b5c98240d385ae4bea061c023233d030616c930480db030c011812d00460d9c060812509ca474403640c1a07e04a406980c11e1904b600d80191d4104a66a480d91a7104966d780d31b8103c683b91028083006c0944023804601041eb8054808303c40108040822b3cf471d8f391db60a2c10d40dd85f6056458d40418082006c01380d90fbd009e00c8e828047008c06e83d7004e0084078c041024603c2080c01b002632fa06ec10101b9000610a800105ae40ec13c901b02ae472c3af4101804603a62728a6c81bb008c1eb8027022a0102056d14d01b9008e0748023004202b402080bf8036004c6424023820202fc1eb8022817f01040568019017d04060568041002204042568b4a8203040463f801d1909040600a80171a6902b60568021024a01040088101185618446f38017195104960568021024904ae00d8f3c824b01040088c2b0256049402086111e7a005c66c412b824a01040098cbc8253)))) (q (q (ReplayFast.packedGroup 6 0x18340128fa900c6008406e808d19f2005c38080711cd5002e00186130062004c010800b004a030c7988f7b0bf6075c486901700c6358a009c60d0016030c0678f391f2e338401782d90026010c80b8f8d009635a2018c0030062008401280630c2600f46ab84bf03d200d201ec02500c602040058041003600f2020c02500c60392018c003006200940ae81e900c62c4401ac01b169900c630680030062006c005802500c63d946ae8f6900e2126401a8a591c8900c6001800b004a030c018403d8c1a383c80b8d1a8063183430980630bf600c401a802f191900c6018801b00e21d043a290f510161fac58f8e768063018c01e803104ba06cc0f4801b23a900f616c8fb4806309643e387c31fda408405f8740800b1cfc39d82d921b9000e001860d1eb6002c0618f870036013c7ec4003806200140ae81e904ea009406193490c221834001852b007a3ce47db83f7013100f608e804e8007183413a934902ba07a4302800b0186049c7b48613004a2d3401e83f7000604440e087b303c500f600580c3014a35ba018d1fd000a18340ae81e904ea181400580c32692013400d8fcd1c42009416c803100ae01748ea803d005e33a2018c2d9004a00c487a88050f06010202bc0c723a901367998f8519b60b64017801323a9010604a8030800b17ec0058041009a184c0028f6d1e923d747aa852b001e006c7db8cd70fea1fea002c613009a01040028f43001e334c01780591e9d00160028e20809b01040058613009a015c7ed801b009d015e03a800b004a006c1fb807900fa0b6429580bd104e015c3fb407d801600947dc800f00ba341c73f802f249a43d203cc079202e02f46bc87fb001e03a464740798c223f9203ac00b004a3e8c7e8800f003633dc80b802f1b0a1d0402e90f5006101360208613009a47f4005801b00ea013e16c804f05b246ac0df902280eb0fdc00d8fad001e46b40178cfa809b01d4002c4990016006c00283f7009a14ac80c80352566396c6be809b1be901d60128075007200bc03e80791bd6003c64f4079801607040e1903b05920b5c03c803080eb006c24c91490e8a1cfc3a0807507f60ff440587eb10921dbc80190f50c2242b423f920b0d0e164427c80a7050a41c407b91f0814f2f7c3ee407d806a031c0078d7080eb039c00d849922921d141fd83fd10161fac4248611215a11fc9058687097a16441d484f9074a31543ee405987ee474a020c00b0186184c02c8f311e7e3ccc79a800f0a56333c020807480b3184c01280c300b201f47bb800f00ba338c0538e5280fb030c012807d1ee6003c02e8cdd1c9e029e01780c080fb029416c80a70a5619043fb87b7017a2dbc0f2807d03821cfa053c00b004a030c7b8800f00ba336c70e80b0814b030c00580251ef6003c02e8ce7024e395c017918680b3184c00580c300b23e647bb8d6b001e405c0098ce280b3184c06188030186016416c80a50a5619043fb87b7017a40840f28d6300fa003c053873e814b35947b89017001e004c66d40598186002c02c409b80f205b403380d3015a0b9405b80af06a60cbc233854080f31124033816d00fe05442ab85a5100e01e2030c1110f65002e005809b0bf6018204dc00b0cf200041b580c30c2618349a580df1eea3ebc00d809b103607043a2409b803647243a3881a8017002c065405d86ce0172046c03501a1002e93d87a7014a02ac0548367004a030c005805d011a1804062812301e600bc3088d0510be32ba046c0ab0f4e02a400d80f3005e02340e081c323710236656808d195d002e01287a70156029405483670186048c005809b0c021d143a086110ff61ee487a804901d634146cc8e7d042a40847db82c9010503ae24c804c801702a4091861101ae1d043dc860d0c22002c58840a581860292055c0c3004a1e9c0528021003618443068fcb00c601c406b8b1101564712001c01b0222000a074c02f14c5039625f81d717c102b605085fb004a0cc4056811304aa06ba067c0c3019d035e01a80d681bb085c98d40db85da074a069c34f04e202b2064c0010f4d031e01a802f1911030e5f787a68183004c8c340bd8a560f72058c641005e2eaa03bc00100ed009e00d8026815b02841d3403b833600ea054c3d7001d02860ea811e813f18ac063409da392409c5f8409982221fca041c5210056000c3a987390eb602ec028809d07b2055c04181470281016e3c0900320220b6c29792ad04b6016c0994095a52e02a4956409188121dc2047c219084a0142045c3f7022101fe0b6813c80f70b6402240798b4e019203bc0151d6901d6017913280a300ac028407385b21c3c03d405b84f2302a028c0130355010e5ae80130e8500fe305860f1da100ee5f780d9020e005401d8043007e3cba021c6090d4e3ca201dc10707ae003c056805100b600ec0f883f70085016e00a83670c12016c792805f89324aca02dc049043a3c7a028c3d7001e043a023c219137d00560008ec717de014403a801500023bc41fb81f111da010e8d68047008629fa028c3d7001e00046618cdd12b2014202bc1e9200644da02ac275024101461fb919718ba06dc476401f80360242007c00f00230d9c00f805d003e000453683c5220601bc2d68c270bb60042007c00f238901160f881e4807f14ac1fb8023237e01e200cc06700022c8481480b102ea) (q (ReplayFast.packedGroup 5 0x8648b6800d013a1ee422e80bb0eae1fa4043837f0aee0c0c27f8bb5029900a671980112226331a013c063162e265410c812e802f009c001810680270b5c0fb8013002d009e5f78042803f0b6416e8e288033035c020400d80360de2005c06700fd00263ac83dc800f0f5c0078cb3000e00a465f400787ae003c1fb836d0202331c1b38009198a001c92e9183009a12f40249029199a106c0398cca800f0f5c295852d199a001c65540098c5a402c2488499009a181401c4007a33e001c58b8009006e01b4005800900da006c59f400b8e8a1fec05a83f7167d001e003919f00120e443138067001611dc00c83f70036014c0268675001a1bf40ae81ad04ea07f4864891905c205cc01a813d0dbe148406a833b23060414194400b8012028c02a4007a33e01b40048007001601345a0802700a6182c0708f168017002c00cc06d167e0022005c00d09220fdc90180690fce14847f692ed05920112003c03f001100060008367003201941d1902908e2001a004c00906ce0124026800100da189c008801f00d61db4025841b005e2c5c08088750016071490b401f801201b4008810106ce01240268001233e00ec2fa803d00be01dc6618025014201740408b1700560fdc889801f0062077c041403d801201b40088cbf1d06009402e8b17011e3bd2005ccbf053e0142004c03d1dfe0024742860100da3bb400d804f009a1264012800b233e0fdc917837f019a1f9c3f587551fda1f2402b81e90366097412b86ab1e09015e20d808503c602e4049820b00c22c5a027c04f0016467a027c00d0dfa19d40368eed1dfe189c1fb81ad04ea057425990c903f607f4161891903da00d436f8521222e0f1c19d918302160ca201ec00901463a12004c06d1dda002477f87270f7a467c24880e304ca025c026400980da3bb43608009233e1dc41f881f100ae0da43d2826500920132004c06d1dda189c360807d009a013c2fe8675092201a4071852104ba4bb41648009007901f60368eed04ca1264071406d8122022c8cf806d00fa00ec997407d80064c7a036c07d00d9022e1c8804281030b7c17080da80fb00a40214079817632f203ac001008501563058f1680871e9c021404d809a3c92011c3f7004646fc8c14039804a0152019c03300722c5a030c0670165015e2488499009f3c0c0068f06809b1824795404380863c043078f268087182c99740419aa600ac665400381b2000c8b1403d83e2011404587b2806b23ac19a92ec80632bb486b91d4805f2a9c5028361081624e200bcb5d03ee0ffc030401384ba245a001c0c90005002e01280708007030c00588030016000c3068f5b0c26) (ReplayFast.packedGroup 3 0x4c7c0078b69000e00ac019800d1985003e044800503e2005c00e80431c66011c7f98cab001b01bc07e400780864c7c00281f1002e2d1c07a827d0f6e03f4026805b013e0422002c0752296009400b8043000a467c003800d162e017490b80230a5a4712003c0750086452c002800f233e32f40038cc2801b005c002919f07ee010c00d8bf8800b4c7c0218025002e003407c8063162e00140158021198e182400c40058c02006c002807500c62c5c78b812500e238c2002c01b000a417c084809f00990036021802500c62c5c00b80130252086401080790019004e0fb801707fe010c0318b1700360e4400980270052))) (q (ReplayFast.packedGroup 2 0x2c5c8cf800d07ee1f12000c1f1003a00048cf83f7232e0114164800f001611240a385210011003e8cf80fd00b200b4006c03b1979000621c8000800f001400b8043001a001c58b9345009617741d48109003e01143dc87e906f603e2006c19b233e471400a83f7157d001e03a8089000a07c400b801d0086) (q (ReplayFast.packedGroup 1 0x4240068ee5008e32f2006c07b05b21ee40bf8c53106600bc662400b800e010c00b80050022000458b81f12226043a004c043002e001400380110002) (ReplayFast.packedGroup 0 0x6005c0218005000e00440008b170012002c1f883ff0ee2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38528 : (runProg 6 (evenMask 217) (s38528,get4 s38528 0) p38528).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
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
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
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
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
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
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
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
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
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
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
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
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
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
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 54] [63] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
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
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h6 h9 h21 h50 h51 h57 h67 h70 h73 h74 h83 h85 h89 h116 h119 h123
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
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u21 (R u6 (R u1 Z200 1) 6) 21)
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
  have good : Claims4 f s38528 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3684,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1143 u85 85),Z4646,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1945,(R Z6342 u123 123),Z1945,Z1945⟩,⟨(R u113 Z2555 113),Z7376,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u6 (R Z268 u5 5) 6),Z3886,(R u6 (R Z268 u5 5) 6),(R u6 (R Z268 u5 5) 6)⟩,⟨Z1371,Z4906,Z1371,Z1371⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6735 u83 83),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2959,(R Z7488 u123 123),Z2959,Z2959⟩⟩,⟨⟨Z548,Z4210,Z548,Z548⟩,⟨(R u32 Z1534 32),Z5173,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2254 48),(R (R Z6879 u119 119) u123 123),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3191,(R (R Z7601 u83 83) u119 119),Z3191,Z3191⟩⟩,⟨⟨Z773,Z4418,Z773,Z773⟩,⟨Z1749,Z5603,Z1749,Z1749⟩,⟨(R u112 Z2385 112),Z7147,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3446,Z7745,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z4702,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨Z1990,(R (R Z6434 u83 83) u119 119),Z1990,Z1990⟩,⟨(R u116 (R Z2676 u115 115) 116),(R Z7407 u119 119),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨(R Z323 u5 5),Z4034,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u32 Z1414 32),Z5003,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2164,Z6772,Z2164,Z2164⟩,⟨Z3006,Z7523,Z3006,Z3006⟩⟩,⟨⟨(R u74 Z605 74),Z4250,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1576 32),Z5231,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2295,Z7068,Z2295,Z2295⟩,⟨(R Z3260 u123 123),(R Z7624 u83 83),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z900,Z4482,Z900,Z900⟩,⟨(R Z1812 u115 115),Z5974,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2410 48),Z7299,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3493,(R Z7772 u119 119),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z146,Z3831,Z146,Z146⟩,⟨(R u96 Z1232 96),Z4754,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2025,(R Z6530 u89 89),Z2025,Z2025⟩,⟨Z2768,(R Z7437 u89 89),Z2768,Z2768⟩⟩,⟨⟨Z385,Z4090,Z385,Z385⟩,⟨(R u96 Z1456 96),Z5070,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2198,(R Z6809 u83 83),Z2198,Z2198⟩,⟨Z3105,Z7547,Z3105,Z3105⟩⟩,⟨⟨(R Z667 u73 73),Z4310,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1608 96),Z5267,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2331,(R Z7093 u123 123),Z2331,Z2331⟩,⟨Z3325,(R Z7697 u89 89),Z3325,Z3325⟩⟩,⟨⟨(R u51 Z955 51),Z4538,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R u116 Z1852 116),(R Z6127 u89 89),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u48 Z2464 48),(R Z7324 u83 83),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3553,(R Z7801 u123 123),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3870,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1312,Z4805,Z1312,Z1312⟩,⟨(R u112 Z2058 112),Z6602,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2807,Z7463,Z2807,Z2807⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4154,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1508,Z5122,Z1508,Z1508⟩,⟨Z2226,(R Z6844 u119 119),Z2226,Z2226⟩,⟨Z3154,(R (R Z7581 u83 83) u89 89),Z3154,Z3154⟩⟩,⟨⟨Z740,Z4362,Z740,Z740⟩,⟨(R u96 Z1655 96),Z5422,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2347,(R (R Z7126 u89 89) u123 123),Z2347,Z2347⟩,⟨Z3392,(R Z7717 u89 89),Z3392,Z3392⟩⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4586,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1899,Z6262,Z1899,Z1899⟩,⟨(R u112 Z2487 112),Z7355,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3619,Z7847,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3704,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1147 u70 70),Z4658,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1956,Z6362,Z1956,Z1956⟩,⟨(R u51 (R u49 Z2586 49) 51),(R Z7390 u123 123),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩⟩,⟨⟨Z300,Z3986,Z300,Z300⟩,⟨Z1376,Z4923,Z1376,Z1376⟩,⟨(R Z2131 u73 73),Z6740,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7494 u83 83),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4218,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1548 96),Z5184,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2261 48),(R Z6883 u123 123),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3208,(R Z7605 u83 83),Z3208,Z3208⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4434,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1760,Z5733,Z1760,Z1760⟩,⟨(R u112 Z2389 112),Z7151,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3452,(R Z7752 u123 123),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1201,Z4718,Z1201,Z1201⟩,⟨Z1998,(R (R Z6441 u83 83) u123 123),Z1998,Z1998⟩,⟨(R u113 Z2713 113),(R (R Z7412 u83 83) u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z335,Z4054,Z335,Z335⟩,⟨(R u32 Z1424 32),Z5042,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u74 Z2169 74),(R Z6777 u123 123),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3018,(R Z7529 u123 123),Z3018,Z3018⟩⟩,⟨⟨Z621,Z4262,Z621,Z621⟩,⟨(R u32 Z1580 32),Z5242,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2306,Z7075,Z2306,Z2306⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7629 u83 83) u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4494,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1818,Z5994,Z1818,Z1818⟩,⟨(R u112 Z2430 112),(R Z7307 u83 83),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3505,(R Z7778 u119 119),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z152,Z3849,Z152,Z152⟩,⟨(R u96 Z1241 96),Z4762,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2029 u119 119),Z6550,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2780,(R (R Z7442 u89 89) u123 123),Z2780,Z2780⟩⟩,⟨⟨(R Z400 u70 70),Z4106,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨Z1466,Z5083,Z1466,Z1466⟩,⟨Z2203,(R Z6815 u83 83),Z2203,Z2203⟩,⟨Z3121,Z7551,Z3121,Z3121⟩⟩,⟨⟨(R u6 Z679 6),Z4326,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u32 Z1636 32),Z5281,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2335,(R Z7099 u83 83),Z2335,Z2335⟩,⟨Z3333,(R Z7702 u89 89),Z3333,Z3333⟩⟩,⟨⟨Z990,Z4554,Z990,Z990⟩,⟨Z1857,Z6142,Z1857,Z1857⟩,⟨(R u48 Z2471 48),(R Z7329 u83 83),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3561,Z7811,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3874,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1325,Z4812,Z1325,Z1325⟩,⟨(R u112 Z2067 112),(R Z6622 u123 123),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2865 u52 52),Z7467,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z517,Z4170,Z517,Z517⟩,⟨(R Z1516 u85 85),Z5139,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R Z2236 u123 123),Z6848,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3158,(R (R (R Z7586 u83 83) u89 89) u123 123),Z3158,Z3158⟩⟩,⟨⟨Z748,Z4376,Z748,Z748⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5468,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2351 48),(R Z7133 u119 119),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3397,(R (R Z7729 u89 89) u119 119),Z3397,Z3397⟩⟩,⟨⟨Z1095,Z4602,Z1095,Z1095⟩,⟨Z1919,(R Z6287 u123 123),Z1919,Z1919⟩,⟨(R u113 Z2515 113),Z7361,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨Z35,Z3715,Z35,Z35⟩,⟨(R u21 Z1152 21),Z4674,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z1972 u70 70),(R Z6393 u123 123),(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7395 u123 123),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z309,Z4002,Z309,Z309⟩,⟨Z1385,Z4932,Z1385,Z1385⟩,⟨Z2136,(R Z6746 u123 123),Z2136,Z2136⟩,⟨Z2988,(R Z7500 u83 83),Z2988,Z2988⟩⟩,⟨⟨(R Z588 u10 10),Z4230,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1558 96),Z5203,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2275 112),(R Z7057 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3228,(R (R Z7610 u83 83) u123 123),Z3228,Z3228⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4450,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1765,Z5746,Z1765,Z1765⟩,⟨(R u48 Z2402 48),(R Z7163 u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3460,Z7762,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3813,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u32 Z1210 32),Z4733,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2004,(R Z6494 u89 89),Z2004,Z2004⟩,⟨Z2749,(R Z7416 u83 83),Z2749,Z2749⟩⟩,⟨⟨(R Z348 u67 67),Z4066,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1432 32),Z5060,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2177 74),Z6792,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R Z3074 u52 52),(R Z7537 u123 123),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4278,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1600 96),Z5258,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2315,(R Z7082 u83 83),Z2315,Z2315⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7688 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z933,Z4510,Z933,Z933⟩,⟨(R Z1843 u52 52),(R Z6015 u119 119),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2434 112),Z7313,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3515,(R Z7789 u123 123),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z161,Z3860,Z161,Z161⟩,⟨(R u96 Z1247 96),Z4772,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2038 48),(R Z6561 u123 123),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2785,Z7448,Z2785,Z2785⟩⟩,⟨⟨(R Z405 u70 70),Z4126,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u21 Z1477 21),Z5096,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2208,(R Z6830 u89 89),Z2208,Z2208⟩,⟨Z3133,(R (R Z7562 u119 119) u123 123),Z3133,Z3133⟩⟩,⟨⟨(R u74 Z704 74),Z4338,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1644 96),Z5298,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2339,(R Z7104 u83 83),Z2339,Z2339⟩,⟨Z3341,(R Z7707 u89 89),Z3341,Z3341⟩⟩,⟨⟨(R Z1015 u52 52),Z4564,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u116 Z1863 116),Z6159,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u112 Z2475 112),(R Z7344 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3575,Z7816,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3878,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u74 Z1350 74),Z4850,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2074 112),Z6650,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u116 Z2885 116),Z7473,(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨Z529,Z4182,Z529,Z529⟩,⟨(R u32 Z1520 32),Z5145,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2240 u123 123),Z6855,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3176,(R Z7590 u83 83),Z3176,Z3176⟩⟩,⟨⟨Z763,Z4390,Z763,Z763⟩,⟨Z1725,Z5501,Z1725,Z1725⟩,⟨(R u48 Z2361 48),Z7137,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3430,Z7733,Z3430,Z3430⟩⟩,⟨⟨(R u21 (R u6 Z1101 6) 21),Z4618,(R u21 (R u6 Z1101 6) 21),(R u21 (R u6 Z1101 6) 21)⟩,⟨Z1924,Z6310,Z1924,Z1924⟩,⟨(R u113 Z2520 113),(R Z7366 u119 119),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3735,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u21 Z1164 21),Z4688,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z1976 u70 70),(R Z6415 u83 83),(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R u116 Z2672 116),Z7401,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z319,Z4018,Z319,Z319⟩,⟨(R (R (R Z1410 u83 83) u89 89) u123 123),Z4971,(R (R (R Z1410 u83 83) u89 89) u123 123),(R (R (R Z1410 u83 83) u89 89) u123 123)⟩,⟨Z2144,(R Z6766 u83 83),Z2144,Z2144⟩,⟨Z2996,(R Z7517 u89 89),Z2996,Z2996⟩⟩,⟨⟨(R u74 Z594 74),Z4238,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1572,Z5221,Z1572,Z1572⟩,⟨(R u112 Z2285 112),Z7061,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3236,(R Z7615 u83 83),Z3236,Z3236⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4466,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u51 Z1782 51),Z5895,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u48 Z2406 48),(R Z7170 u123 123),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3465,Z7767,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3827,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u32 Z1218 32),Z4742,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2016,(R Z6514 u89 89),Z2016,Z2016⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7422 u83 83),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z353,Z4078,Z353,Z353⟩,⟨(R u96 Z1446 96),Z5065,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u74 Z2182 74),(R Z6802 u119 119),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R u116 Z3092 116),(R Z7542 u119 119),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z654,Z4294,Z654,Z654⟩,⟨(R u96 Z1604 96),Z5263,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2327,Z7087,Z2327,Z2327⟩,⟨Z3319,(R (R Z7693 u89 89) u119 119),Z3319,Z3319⟩⟩,⟨⟨Z944,Z4526,Z944,Z944⟩,⟨(R u116 Z1847 116),Z6111,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2453,Z7319,Z2453,Z2453⟩,⟨Z3524,Z7795,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z186,Z3864,Z186,Z186⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4783,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2045 48),Z6574,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2796,Z7453,Z2796,Z2796⟩⟩,⟨⟨(R u74 Z501 74),Z4142,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u21 Z1484 21),Z5104,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2214,(R (R Z6837 u89 89) u123 123),Z2214,Z2214⟩,⟨Z3147,(R Z7566 u123 123),Z3147,Z3147⟩⟩,⟨⟨Z735,Z4348,Z735,Z735⟩,⟨(R u96 Z1649 96),Z5306,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2343,(R Z7120 u89 89),Z2343,Z2343⟩,⟨Z3380,(R Z7711 u89 89),Z3380,Z3380⟩⟩,⟨⟨(R u116 Z1034 116),Z4574,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1873,(R Z6250 u89 89),Z1873,Z1873⟩,⟨(R u112 Z2480 112),(R (R Z7349 u89 89) u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3615,(R Z7829 u119 119),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u6 Z264 6),Z3882,(R u6 Z264 6),(R u6 Z264 6)⟩,⟨Z1360,Z4870,Z1360,Z1360⟩,⟨Z2084,(R Z6703 u123 123),Z2084,Z2084⟩,⟨(R u113 Z2936 113),(R (R Z7484 u119 119) u123 123),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z536 u9 9),Z4196,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1530 32),Z5157,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2247 48),(R Z6865 u119 119),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3182,(R (R Z7595 u83 83) u123 123),Z3182,Z3182⟩⟩,⟨⟨Z767,Z4402,Z767,Z767⟩,⟨(R Z1734 u33 33),Z5536,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2375 112),Z7142,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3436,(R Z7739 u123 123),Z3436,Z3436⟩⟩,⟨⟨(R u6 Z1114 6),Z4634,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R u6 Z1934 6),Z6324,(R u6 Z1934 6),(R u6 Z1934 6)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z7372,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3697,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R (R Z1144 u70 70) u85 85),Z4650,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨Z1951,Z6346,Z1951,Z1951⟩,⟨(R u113 Z2556 113),(R Z7379 u119 119),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u6 (R Z269 u5 5) 6),Z3974,(R u6 (R Z269 u5 5) 6),(R u6 (R Z269 u5 5) 6)⟩,⟨Z1372,Z4910,Z1372,Z1372⟩,⟨Z2110,(R Z6737 u89 89),Z2110,Z2110⟩,⟨Z2962,(R Z7491 u83 83),Z2962,Z2962⟩⟩,⟨⟨Z557,Z4212,Z557,Z557⟩,⟨(R u32 Z1535 32),Z5176,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2255 48),(R Z6880 u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3201,(R Z7602 u83 83),Z3201,Z3201⟩⟩,⟨⟨Z774,Z4422,Z774,Z774⟩,⟨Z1751,Z5662,Z1751,Z1751⟩,⟨(R u112 Z2386 112),(R Z7148 u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3447,(R Z7746 u123 123),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z4706,(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨Z1992,(R (R Z6435 u83 83) u119 119),Z1992,Z1992⟩,⟨(R u116 (R Z2677 u115 115) 116),Z7408,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨(R Z326 u5 5),Z4038,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u32 Z1418 32),Z5005,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u74 Z2166 74),Z6774,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3009,Z7524,Z3009,Z3009⟩⟩,⟨⟨(R u74 Z606 74),Z4254,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1577 32),Z5235,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2302,(R Z7069 u83 83),Z2302,Z2302⟩,⟨(R (R Z3262 u119 119) u123 123),(R (R Z7625 u83 83) u123 123),(R (R Z3262 u119 119) u123 123),(R (R Z3262 u119 119) u123 123)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4484,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z5978 u83 83),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2411 48),Z7300,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3495,Z7773,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z147,Z3832,Z147,Z147⟩,⟨(R u96 Z1235 96),Z4756,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2026 u119 119),Z6534,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2774,(R Z7439 u89 89),Z2774,Z2774⟩⟩,⟨⟨Z386,Z4094,Z386,Z386⟩,⟨(R u96 Z1457 96),Z5071,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2199,(R Z6811 u83 83),Z2199,Z2199⟩,⟨Z3108,(R Z7548 u119 119),Z3108,Z3108⟩⟩,⟨⟨(R Z669 u73 73),Z4314,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1624,Z5272,Z1624,Z1624⟩,⟨Z2332,(R (R Z7096 u83 83) u89 89),Z2332,Z2332⟩,⟨Z3326,(R Z7698 u89 89),Z3326,Z3326⟩⟩,⟨⟨(R u51 Z956 51),Z4542,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1853,Z6130,Z1853,Z1853⟩,⟨(R u48 Z2466 48),(R Z7325 u83 83),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3557,(R Z7808 u119 119),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3871,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1314,Z4807,Z1314,Z1314⟩,⟨(R u112 Z2061 112),Z6610,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2840,(R Z7464 u119 119),Z2840,Z2840⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4158,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5132,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2228,Z6845,Z2228,Z2228⟩,⟨Z3155,(R (R Z7583 u83 83) u89 89),Z3155,Z3155⟩⟩,⟨⟨Z745,Z4366,Z745,Z745⟩,⟨(R u96 Z1658 96),Z5454,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2348,Z7128,Z2348,Z2348⟩,⟨Z3393,(R Z7726 u89 89),Z3393,Z3393⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4590,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1906,(R Z6278 u119 119),Z1906,Z1906⟩,⟨(R u113 Z2507 113),Z7357,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3620,(R (R Z7851 u119 119) u123 123),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3706,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1148,Z4662,Z1148,Z1148⟩,⟨Z1958,Z6370,Z1958,Z1958⟩,⟨(R u51 (R u49 Z2587 49) 51),(R Z7392 u119 119),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩⟩,⟨⟨Z305,Z3990,Z305,Z305⟩,⟨Z1380,Z4924,Z1380,Z1380⟩,⟨(R Z2133 u73 73),Z6741,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7496 u83 83),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4222,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1549 96),Z5185,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2269 112),Z7053,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3210,(R Z7607 u83 83),Z3210,Z3210⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4438,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1761,Z5743,Z1761,Z1761⟩,⟨(R u112 Z2390 112),(R Z7154 u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3454,Z7753,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u32 Z1203 32),Z4722,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1999,(R (R Z6442 u83 83) u123 123),Z1999,Z1999⟩,⟨(R u113 Z2724 113),(R Z7413 u83 83),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z336,Z4058,Z336,Z336⟩,⟨(R u32 Z1425 32),Z5055,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2170,(R Z6780 u83 83),Z2170,Z2170⟩,⟨(R u51 Z3019 51),Z7530,(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z622,Z4266,Z622,Z622⟩,⟨(R u32 Z1581 32),Z5247,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2312,(R Z7078 u119 119),Z2312,Z2312⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7630 u83 83) u123 123),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z920,Z4498,Z920,Z920⟩,⟨Z1820,Z5998,Z1820,Z1820⟩,⟨(R u112 Z2431 112),Z7310,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3510,(R Z7780 u123 123),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z158,Z3854,Z158,Z158⟩,⟨(R u96 Z1242 96),Z4763,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2030,(R Z6554 u119 119),Z2030,Z2030⟩,⟨Z2781,(R Z7443 u89 89),Z2781,Z2781⟩⟩,⟨⟨(R Z401 u70 70),Z4110,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1473,Z5091,Z1473,Z1473⟩,⟨Z2204,(R (R Z6816 u83 83) u123 123),Z2204,Z2204⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7557 u119 119),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u6 Z680 6),Z4330,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u32 Z1639 32),Z5286,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2336,(R Z7100 u83 83),Z2336,Z2336⟩,⟨Z3335,(R (R Z7703 u89 89) u123 123),Z3335,Z3335⟩⟩,⟨⟨Z991,Z4556,Z991,Z991⟩,⟨(R u116 Z1858 116),Z6150,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u112 Z2472 112),(R (R Z7330 u83 83) u123 123),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3564,(R (R Z7813 u119 119) u123 123),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3875,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1330 u10 10),Z4817,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2070 112),Z6626,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2866 u52 52),(R Z7470 u119 119),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z518,Z4172,Z518,Z518⟩,⟨(R (R Z1517 u85 85) u89 89),Z5141,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2237,Z6851,Z2237,Z2237⟩,⟨Z3163,(R (R Z7587 u83 83) u89 89),Z3163,Z3163⟩⟩,⟨⟨Z749,Z4378,Z749,Z749⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5473,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2352 48),Z7134,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3399,(R (R Z7730 u89 89) u123 123),Z3399,Z3399⟩⟩,⟨⟨(R u21 Z1096 21),Z4606,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1920,(R Z6298 u83 83),Z1920,Z1920⟩,⟨(R u113 Z2516 113),Z7362,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3716,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u21 Z1159 21),Z4678,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R Z1973 u70 70),Z6398,(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z7397 u123 123),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z310,Z4006,Z310,Z310⟩,⟨(R (R Z1407 u83 83) u89 89),Z4955,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2138,Z6747,Z2138,Z2138⟩,⟨Z2991,(R Z7512 u89 89),Z2991,Z2991⟩⟩,⟨⟨Z590,Z4232,Z590,Z590⟩,⟨(R u96 Z1559 96),Z5211,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2279 112),Z7058,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3233,(R Z7611 u83 83),Z3233,Z3233⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4454,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1770,Z5777,Z1770,Z1770⟩,⟨(R u48 Z2403 48),(R Z7167 u119 119),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3462,(R Z7763 u119 119),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3816,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u32 Z1212 32),Z4734,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2007,(R Z6497 u89 89),Z2007,Z2007⟩,⟨Z2750,(R (R Z7419 u83 83) u119 119),Z2750,Z2750⟩⟩,⟨⟨(R Z349 u67 67),Z4068,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1440 96),Z5061,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u74 Z2178 74),(R Z6793 u83 83),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3075,Z7538,Z3075,Z3075⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4282,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1601 96),Z5259,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2318,(R Z7084 u89 89),Z2318,Z2318⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7689 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z934,Z4514,Z934,Z934⟩,⟨(R Z1844 u52 52),(R Z6022 u123 123),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2435 112),Z7315,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3517,(R (R Z7792 u119 119) u123 123),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z180,Z3861,Z180,Z180⟩,⟨Z1255,Z4773,Z1255,Z1255⟩,⟨(R u48 Z2039 48),Z6566,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u51 Z2792 51),Z7450,(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨(R u74 Z497 74),Z4130,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u21 Z1480 21),Z5097,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2209,(R Z6832 u89 89),Z2209,Z2209⟩,⟨Z3134,(R Z7563 u119 119),Z3134,Z3134⟩⟩,⟨⟨(R u74 Z716 74),Z4340,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u96 Z1645 96),Z5303,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2340,(R (R Z7105 u83 83) u123 123),Z2340,Z2340⟩,⟨Z3372,(R (R Z7708 u89 89) u119 119),Z3372,Z3372⟩⟩,⟨⟨(R u116 Z1028 116),Z4566,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u116 Z1864 116),Z6166,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u112 Z2476 112),(R Z7345 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3579,(R Z7817 u123 123),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3879,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u74 Z1352 74),Z4854,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u112 Z2076 112),Z6686,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2890 u119 119),Z7480,(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z531,Z4186,Z531,Z531⟩,⟨(R u32 Z1521 32),Z5146,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2241 u123 123),Z6858,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3179,(R Z7592 u83 83),Z3179,Z3179⟩⟩,⟨⟨Z764,Z4392,Z764,Z764⟩,⟨Z1727,Z5521,Z1727,Z1727⟩,⟨(R u48 Z2362 48),Z7138,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3432,Z7734,Z3432,Z3432⟩⟩,⟨⟨(R u21 Z1102 21),Z4624,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1927,Z6314,Z1927,Z1927⟩,⟨(R (R u113 Z2521 113) u115 115),(R Z7368 u123 123),(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3738,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1167,Z4690,Z1167,Z1167⟩,⟨Z1977,(R Z6418 u83 83),Z1977,Z1977⟩,⟨(R u116 Z2673 116),Z7403,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z320,Z4022,Z320,Z320⟩,⟨(R (R Z1411 u83 83) u123 123),Z4979,(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,⟨(R Z2159 u10 10),(R Z6768 u89 89),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2997,(R (R Z7518 u89 89) u119 119),Z2997,Z2997⟩⟩,⟨⟨(R u74 Z595 74),Z4242,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u32 Z1573 32),Z5223,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2286 112),(R Z7064 u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3253,(R (R Z7616 u83 83) u123 123),Z3253,Z3253⟩⟩,⟨⟨Z883,Z4470,Z883,Z883⟩,⟨Z1783,Z5951,Z1783,Z1783⟩,⟨(R u48 Z2407 48),(R Z7294 u83 83),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3467,(R Z7768 u123 123),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3828,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u32 Z1219 32),Z4743,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2018,(R (R Z6525 u89 89) u123 123),Z2018,Z2018⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7434 u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R u6 Z354 6),Z4080,(R u6 Z354 6),(R u6 Z354 6)⟩,⟨(R u96 Z1450 96),Z5066,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2183,(R Z6804 u123 123),Z2183,Z2183⟩,⟨(R u116 Z3093 116),Z7543,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z660,Z4298,Z660,Z660⟩,⟨(R u96 Z1605 96),Z5264,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2328,Z7090,Z2328,Z2328⟩,⟨Z3321,(R Z7694 u89 89),Z3321,Z3321⟩⟩,⟨⟨(R u51 Z945 51),Z4530,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1848,Z6115,Z1848,Z1848⟩,⟨(R u48 Z2456 48),(R (R Z7321 u83 83) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3525,(R Z7796 u123 123),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z187,Z3866,Z187,Z187⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4799,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2047 48),Z6582,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2797,Z7454,Z2797,Z2797⟩⟩,⟨⟨(R u74 Z504 74),Z4146,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1485,Z5106,Z1485,Z1485⟩,⟨Z2217,Z6840,Z2217,Z2217⟩,⟨Z3151,(R (R Z7578 u83 83) u89 89),Z3151,Z3151⟩⟩,⟨⟨Z736,Z4350,Z736,Z736⟩,⟨(R u96 Z1650 96),Z5308,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2344,(R Z7123 u89 89),Z2344,Z2344⟩,⟨Z3384,(R (R Z7714 u89 89) u119 119),Z3384,Z3384⟩⟩,⟨⟨(R u116 Z1035 116),Z4578,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6254,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2481 112),(R Z7350 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3616,Z7831,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u6 Z265 6),Z3883,(R u6 Z265 6),(R u6 Z265 6)⟩,⟨Z1362,Z4877,Z1362,Z1362⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6710 u123 123),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z2942 u89 89) u123 123),(R Z7485 u119 119),(R (R Z2942 u89 89) u123 123),(R (R Z2942 u89 89) u123 123)⟩⟩,⟨⟨(R Z538 u9 9),Z4198,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1531 32),Z5158,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2248 48),Z6868,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3184,(R Z7596 u83 83),Z3184,Z3184⟩⟩,⟨⟨Z768,Z4406,Z768,Z768⟩,⟨(R (R Z1735 u33 33) u50 50),Z5541,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2376 112),(R Z7143 u123 123),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3437,Z7740,Z3437,Z3437⟩⟩,⟨⟨Z1134,Z4638,Z1134,Z1134⟩,⟨(R u6 Z1937 6),Z6330,(R u6 Z1937 6),(R u6 Z1937 6)⟩,⟨(R u116 (R u113 Z2552 113) 116),(R Z7373 u119 119),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3701,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1145 u70 70) u85 85),Z4652,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z1953,(R Z6350 u83 83),Z1953,Z1953⟩,⟨(R u113 Z2557 113),(R Z7381 u123 123),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u6 (R Z270 u5 5) 6),Z3978,(R u6 (R Z270 u5 5) 6),(R u6 (R Z270 u5 5) 6)⟩,⟨Z1374,Z4912,Z1374,Z1374⟩,⟨Z2121,Z6738,Z2121,Z2121⟩,⟨Z2965,(R Z7492 u83 83),Z2965,Z2965⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4214,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1546 96),Z5178,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2259 48),(R Z6881 u123 123),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3205,(R (R Z7603 u83 83) u123 123),Z3205,Z3205⟩⟩,⟨⟨Z775,Z4426,Z775,Z775⟩,⟨Z1756,Z5712,Z1756,Z1756⟩,⟨(R u112 Z2387 112),Z7149,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3449,Z7747,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3760,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R (R Z1198 u85 85) u119 119),Z4710,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1993,(R (R Z6436 u83 83) u119 119),Z1993,Z1993⟩,⟨(R u116 (R Z2678 u115 115) 116),(R Z7409 u123 123),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨Z330,Z4042,Z330,Z330⟩,⟨(R u32 Z1419 32),Z5006,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2167,(R Z6775 u119 119),Z2167,Z2167⟩,⟨(R u51 Z3016 51),Z7526,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z616,Z4258,Z616,Z616⟩,⟨(R u32 Z1578 32),Z5236,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2304,(R Z7071 u89 89),Z2304,Z2304⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7627 u83 83) u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4486,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z5986 u89 89),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2428 112),(R Z7305 u123 123),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3496,(R Z7774 u123 123),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z149,Z3842,Z149,Z149⟩,⟨(R u96 Z1236 96),Z4757,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2027 u119 119),Z6538,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2775,(R (R Z7440 u89 89) u119 119),Z2775,Z2775⟩⟩,⟨⟨Z389,Z4098,Z389,Z389⟩,⟨(R u96 Z1458 96),Z5072,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2200,(R Z6813 u83 83),Z2200,Z2200⟩,⟨Z3109,Z7549,Z3109,Z3109⟩⟩,⟨⟨(R Z670 u73 73),Z4318,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1632 32),Z5277,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2333,(R Z7097 u83 83),Z2333,Z2333⟩,⟨Z3327,(R Z7700 u89 89),Z3327,Z3327⟩⟩,⟨⟨(R Z957 u17 17),Z4546,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u116 Z1854 116),Z6134,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u48 Z2467 48),(R Z7327 u83 83),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3559,Z7809,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3872,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1316,Z4808,Z1316,Z1316⟩,⟨(R u112 Z2064 112),(R Z6614 u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2862 u52 52),Z7465,(R Z2862 u52 52),(R Z2862 u52 52)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4162,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5133,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2230,(R Z6846 u123 123),Z2230,Z2230⟩,⟨Z3156,(R (R (R Z7584 u83 83) u89 89) u119 119),Z3156,Z3156⟩⟩,⟨⟨Z746,Z4370,Z746,Z746⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5455,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2349 48),Z7129,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3394,(R (R Z7727 u89 89) u119 119),Z3394,Z3394⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4594,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1912,(R Z6285 u123 123),Z1912,Z1912⟩,⟨(R u113 Z2508 113),(R Z7358 u119 119),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3632,(R Z7852 u123 123),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3708,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 Z1149 21),Z4666,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1967,Z6374,Z1967,Z1967⟩,⟨(R u51 (R u49 Z2588 49) 51),(R (R Z7393 u119 119) u123 123),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩⟩,⟨⟨Z306,Z3994,Z306,Z306⟩,⟨Z1382,Z4926,Z1382,Z1382⟩,⟨(R Z2134 u73 73),(R Z6744 u119 119),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z2984,(R (R Z7497 u83 83) u119 119),Z2984,Z2984⟩⟩,⟨⟨Z565,Z4226,Z565,Z565⟩,⟨(R u96 Z1556 96),Z5186,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2273 112),Z7054,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3211,(R (R Z7608 u83 83) u119 119),Z3211,Z3211⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4442,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1762,Z5744,Z1762,Z1762⟩,⟨Z2399,(R Z7156 u123 123),Z2399,Z2399⟩,⟨Z3456,(R Z7759 u119 119),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3764,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u32 Z1206 32),Z4726,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2001,(R (R Z6444 u83 83) u123 123),Z2001,Z2001⟩,⟨Z2734,(R Z7414 u83 83),Z2734,Z2734⟩⟩,⟨⟨Z346,Z4062,Z346,Z346⟩,⟨(R u32 Z1426 32),Z5057,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2171 74),Z6788,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3052,Z7534,Z3052,Z3052⟩⟩,⟨⟨Z628,Z4270,Z628,Z628⟩,⟨(R u32 Z1582 32),Z5249,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2313,(R Z7080 u123 123),Z2313,Z2313⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7631 u83 83),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z931,Z4502,Z931,Z931⟩,⟨Z1822,Z6002,Z1822,Z1822⟩,⟨(R u112 Z2432 112),Z7311,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3512,Z7781,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z159,Z3858,Z159,Z159⟩,⟨(R u96 Z1244 96),Z4767,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2032 48),(R Z6556 u119 119),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2782,Z7445,Z2782,Z2782⟩⟩,⟨⟨(R Z403 u70 70),Z4118,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u21 Z1474 21),Z5093,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2205,(R Z6817 u83 83),Z2205,Z2205⟩,⟨(R (R Z3131 u53 53) u57 57),Z7558,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z694 u10 10),Z4332,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1642 32),Z5288,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2337,(R Z7102 u83 83),Z2337,Z2337⟩,⟨Z3337,(R Z7704 u89 89),Z3337,Z3337⟩⟩,⟨⟨Z992,Z4558,Z992,Z992⟩,⟨Z1859,(R Z6153 u119 119),Z1859,Z1859⟩,⟨(R u112 Z2473 112),(R Z7331 u83 83),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3566,(R Z7814 u119 119),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z3876,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u74 Z1347 74),Z4822,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2071 112),(R Z6638 u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u116 Z2878 116),Z7471,(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨Z519,Z4174,Z519,Z519⟩,⟨(R (R Z1518 u85 85) u89 89),Z5143,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R Z2238 u123 123),(R Z6852 u119 119),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3165,(R Z7588 u83 83),Z3165,Z3165⟩⟩,⟨⟨Z761,Z4382,Z761,Z761⟩,⟨Z1712,Z5476,Z1712,Z1712⟩,⟨(R u48 Z2359 48),(R Z7135 u123 123),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3424,(R Z7731 u89 89),Z3424,Z3424⟩⟩,⟨⟨(R u21 (R u6 Z1098 6) 21),Z4610,(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,⟨Z1922,(R Z6306 u89 89),Z1922,Z1922⟩,⟨(R u113 Z2517 113),Z7363,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3719,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1160 21),Z4682,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z1974 u70 70),(R Z6410 u83 83),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R u116 Z2670 116),(R Z7398 u83 83),(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨Z317,Z4010,Z317,Z317⟩,⟨(R (R (R Z1408 u83 83) u89 89) u123 123),Z4957,(R (R (R Z1408 u83 83) u89 89) u123 123),(R (R (R Z1408 u83 83) u89 89) u123 123)⟩,⟨Z2139,Z6764,Z2139,Z2139⟩,⟨Z2993,(R Z7513 u89 89),Z2993,Z2993⟩⟩,⟨⟨(R Z591 u10 10),Z4234,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1560 96),Z5213,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2280 112),Z7059,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3234,(R Z7613 u83 83),Z3234,Z3234⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4458,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u51 Z1773 51),Z5800,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2404 48),(R (R Z7168 u119 119) u123 123),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3463,(R (R Z7764 u119 119) u123 123),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3823,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u32 Z1215 32),Z4736,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2010,(R Z6498 u89 89),Z2010,Z2010⟩,⟨Z2754,(R Z7420 u83 83),Z2754,Z2754⟩⟩,⟨⟨(R Z351 u67 67),Z4070,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1444 96),Z5062,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2180 74),Z6796,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R Z3077 u52 52),Z7539,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z647,Z4286,Z647,Z647⟩,⟨(R u96 Z1602 96),Z5261,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2319,Z7085,Z2319,Z2319⟩,⟨Z3317,(R Z7690 u89 89),Z3317,Z3317⟩⟩,⟨⟨Z941,Z4518,Z941,Z941⟩,⟨Z1845,Z6026,Z1845,Z1845⟩,⟨(R u112 Z2436 112),(R Z7316 u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3521,(R Z7793 u119 119),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z184,Z3862,Z184,Z184⟩,⟨(R (R Z1275 u9 9) u17 17),Z4775,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2041 48),Z6569,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u51 Z2794 51),(R Z7451 u123 123),(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨(R u74 Z498 74),Z4134,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u21 Z1481 21),Z5100,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2211,(R (R Z6835 u89 89) u119 119),Z2211,Z2211⟩,⟨Z3135,(R Z7564 u123 123),Z3135,Z3135⟩⟩,⟨⟨(R Z721 u70 70),Z4342,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u96 Z1646 96),Z5304,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2341,(R Z7106 u83 83),Z2341,Z2341⟩,⟨Z3375,(R Z7709 u89 89),Z3375,Z3375⟩⟩,⟨⟨(R u116 Z1030 116),Z4568,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1866,(R Z6242 u83 83),Z1866,Z1866⟩,⟨(R u112 Z2477 112),(R Z7346 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3613,Z7824,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3880,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u74 Z1353 74),Z4863,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2079,(R (R Z6694 u119 119) u123 123),Z2079,Z2079⟩,⟨(R u113 Z2924 113),Z7482,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z532,Z4190,Z532,Z532⟩,⟨(R u32 Z1522 32),Z5147,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2242,(R Z6859 u119 119),Z2242,Z2242⟩,⟨Z3180,(R (R Z7593 u83 83) u119 119),Z3180,Z3180⟩⟩,⟨⟨Z765,Z4394,Z765,Z765⟩,⟨Z1730,Z5524,Z1730,Z1730⟩,⟨(R u48 Z2363 48),Z7140,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3433,(R Z7737 u119 119),Z3433,Z3433⟩⟩,⟨⟨(R u21 (R u6 Z1103 6) 21),Z4626,(R u21 (R u6 Z1103 6) 21),(R u21 (R u6 Z1103 6) 21)⟩,⟨Z1930,Z6318,Z1930,Z1930⟩,⟨(R u116 (R u113 Z2549 113) 116),Z7369,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3741,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1173,Z4694,Z1173,Z1173⟩,⟨Z1988,(R Z6430 u83 83),Z1988,Z1988⟩,⟨(R u116 Z2674 116),Z7404,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R Z321 u5 5),Z4026,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨(R (R (R Z1412 u83 83) u89 89) u123 123),Z4985,(R (R (R Z1412 u83 83) u89 89) u123 123),(R (R (R Z1412 u83 83) u89 89) u123 123)⟩,⟨(R Z2161 u10 10),Z6770,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u51 Z3004 51),(R (R Z7520 u89 89) u123 123),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z600,Z4246,Z600,Z600⟩,⟨(R u32 Z1574 32),Z5227,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2287 112),(R Z7066 u123 123),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R (R Z3258 u119 119) u123 123),(R Z7617 u83 83),(R (R Z3258 u119 119) u123 123),(R (R Z3258 u119 119) u123 123)⟩⟩,⟨⟨Z894,Z4474,Z894,Z894⟩,⟨(R u51 Z1785 51),Z5958,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u48 Z2408 48),(R Z7296 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3488,Z7769,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3829,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u32 Z1221 32),Z4751,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2021,(R (R Z6526 u89 89) u123 123),Z2021,Z2021⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7435 u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R u6 Z357 6),Z4082,(R u6 Z357 6),(R u6 Z357 6)⟩,⟨(R u96 Z1451 96),Z5068,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2189,(R (R Z6807 u83 83) u89 89),Z2189,Z2189⟩,⟨(R u116 Z3098 116),(R Z7544 u123 123),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R Z665 u73 73),Z4302,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1606 96),Z5265,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2329,(R Z7091 u119 119),Z2329,Z2329⟩,⟨Z3322,(R (R Z7695 u89 89) u123 123),Z3322,Z3322⟩⟩,⟨⟨(R u51 Z946 51),Z4534,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R u116 Z1850 116),(R Z6118 u83 83),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u48 Z2461 48),(R Z7322 u83 83),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3536,Z7798,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3868,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1307,Z4802,Z1307,Z1307⟩,⟨(R u48 Z2048 48),(R Z6586 u119 119),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u51 Z2805 51),(R Z7459 u123 123),(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4148,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u21 Z1486 21),Z5107,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2219,Z6841,Z2219,Z2219⟩,⟨Z3152,(R (R Z7579 u83 83) u89 89),Z3152,Z3152⟩⟩,⟨⟨Z737,Z4354,Z737,Z737⟩,⟨(R u96 Z1652 96),Z5368,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2345,(R (R Z7124 u89 89) u119 119),Z2345,Z2345⟩,⟨Z3385,(R Z7715 u89 89),Z3385,Z3385⟩⟩,⟨⟨(R Z1036 u83 83),Z4582,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6255,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2483 112),(R (R Z7351 u89 89) u123 123),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3617,(R Z7832 u123 123),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u6 Z266 6),Z3884,(R u6 Z266 6),(R u6 Z266 6)⟩,⟨Z1363,Z4889,Z1363,Z1363⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6732,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2946,(R Z7486 u123 123),Z2946,Z2946⟩⟩,⟨⟨Z544,Z4202,Z544,Z544⟩,⟨(R u32 Z1532 32),Z5160,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2249 48),(R Z6876 u123 123),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3189,(R Z7597 u83 83),Z3189,Z3189⟩⟩,⟨⟨Z771,Z4410,Z771,Z771⟩,⟨(R (R Z1736 u33 33) u50 50),Z5560,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2377 112),Z7144,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3439,Z7741,Z3439,Z3439⟩⟩,⟨⟨Z1139,Z4642,Z1139,Z1139⟩,⟨(R u6 Z1942 6),(R Z6334 u119 119),(R u6 Z1942 6),(R u6 Z1942 6)⟩,⟨(R u113 Z2553 113),Z7374,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3703,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1146 u70 70) u85 85),Z4654,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨Z1955,(R Z6358 u89 89),Z1955,Z1955⟩,⟨(R u113 Z2558 113),Z7382,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u6 (R Z272 u5 5) 6),Z3982,(R u6 (R Z272 u5 5) 6),(R u6 (R Z272 u5 5) 6)⟩,⟨Z1375,Z4916,Z1375,Z1375⟩,⟨Z2130,Z6739,Z2130,Z2130⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7493 u83 83),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4216,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1547 96),Z5183,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2260 48),Z6882,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3207,(R Z7604 u83 83),Z3207,Z3207⟩⟩,⟨⟨Z777,Z4430,Z777,Z777⟩,⟨Z1759,Z5720,Z1759,Z1759⟩,⟨(R u112 Z2388 112),(R Z7150 u123 123),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3451,(R Z7750 u119 119),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3761,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z4714,(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨Z1996,(R Z6438 u83 83),Z1996,Z1996⟩,⟨(R u113 Z2712 113),Z7410,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z334,Z4046,Z334,Z334⟩,⟨(R u32 Z1420 32),Z5007,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2168,Z6776,Z2168,Z2168⟩,⟨(R u51 Z3017 51),(R Z7527 u119 119),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z618,Z4260,Z618,Z618⟩,⟨(R u32 Z1579 32),Z5241,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2305,Z7074,Z2305,Z2305⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7628 u83 83) u119 119) u123 123),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4490,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5990,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2429 112),Z7306,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3500,Z7775,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z151,Z3847,Z151,Z151⟩,⟨(R u96 Z1238 96),Z4760,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2028 u119 119),Z6542,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2776,(R Z7441 u89 89),Z2776,Z2776⟩⟩,⟨⟨Z398,Z4102,Z398,Z398⟩,⟨Z1463,Z5077,Z1463,Z1463⟩,⟨Z2202,(R (R Z6814 u83 83) u119 119),Z2202,Z2202⟩,⟨Z3115,(R Z7550 u123 123),Z3115,Z3115⟩⟩,⟨⟨Z671,Z4322,Z671,Z671⟩,⟨(R u32 Z1633 32),Z5280,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2334,(R Z7098 u83 83),Z2334,Z2334⟩,⟨Z3328,(R (R Z7701 u89 89) u119 119),Z3328,Z3328⟩⟩,⟨⟨Z989,Z4550,Z989,Z989⟩,⟨(R u116 Z1856 116),Z6138,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u48 Z2468 48),(R (R Z7328 u83 83) u119 119),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3560,(R Z7810 u123 123),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3873,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1322,Z4811,Z1322,Z1322⟩,⟨(R u112 Z2065 112),Z6618,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2864,(R Z7466 u123 123),Z2864,Z2864⟩⟩,⟨⟨Z512,Z4166,Z512,Z512⟩,⟨(R Z1515 u89 89),Z5138,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2233,Z6847,Z2233,Z2233⟩,⟨Z3157,(R (R Z7585 u83 83) u89 89),Z3157,Z3157⟩⟩,⟨⟨Z747,Z4374,Z747,Z747⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5459,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2350 48),Z7132,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3395,(R (R (R Z7728 u89 89) u119 119) u123 123),Z3395,Z3395⟩⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4598,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1918,(R Z6286 u123 123),Z1918,Z1918⟩,⟨(R u113 Z2510 113),(R Z7360 u123 123),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z3710,(R (R (R u65 Z34 65) u67 67) u73 73),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨(R u21 Z1151 21),Z4670,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1971,Z6382,Z1971,Z1971⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z7394 u119 119),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z308,Z3998,Z308,Z308⟩,⟨Z1383,Z4929,Z1383,Z1383⟩,⟨(R Z2135 u73 73),Z6745,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2985,(R (R Z7499 u83 83) u123 123),Z2985,Z2985⟩⟩,⟨⟨(R Z587 u10 10),Z4228,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u96 Z1557 96),Z5197,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2274 112),(R Z7055 u83 83),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3222,(R Z7609 u83 83),Z3222,Z3222⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4446,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1763,Z5745,Z1763,Z1763⟩,⟨Z2401,Z7157,Z2401,Z2401⟩,⟨Z3458,Z7760,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3810,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u32 Z1209 32),Z4730,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2002,(R Z6446 u83 83),Z2002,Z2002⟩,⟨Z2748,(R Z7415 u83 83),Z2748,Z2748⟩⟩,⟨⟨(R Z347 u67 67),Z4064,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1430 32),Z5058,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2172 74),(R Z6791 u123 123),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R Z3073 u52 52),(R Z7535 u119 119),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z634,Z4274,Z634,Z634⟩,⟨(R u96 Z1599 96),Z5253,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2314,Z7081,Z2314,Z2314⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7632 u83 83) u123 123),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z932,Z4506,Z932,Z932⟩,⟨Z1825,(R Z6014 u119 119),Z1825,Z1825⟩,⟨(R u112 Z2433 112),Z7312,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3514,(R Z7787 u119 119),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z160,Z3859,Z160,Z160⟩,⟨(R u96 Z1245 96),Z4769,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2035 48),Z6558,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2783,Z7446,Z2783,Z2783⟩⟩,⟨⟨Z404,Z4122,Z404,Z404⟩,⟨Z1476,Z5094,Z1476,Z1476⟩,⟨Z2206,(R Z6829 u89 89),Z2206,Z2206⟩,⟨Z3132,Z7560,Z3132,Z3132⟩⟩,⟨⟨(R u74 Z703 74),Z4334,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1643 96),Z5293,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2338,(R (R Z7103 u83 83) u119 119),Z2338,Z2338⟩,⟨Z3339,(R Z7705 u89 89),Z3339,Z3339⟩⟩,⟨⟨(R Z1014 u52 52),Z4562,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 Z1860 116),(R Z6154 u119 119),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u112 Z2474 112),(R Z7343 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3572,(R Z7815 u123 123),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3877,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u74 Z1349 74),Z4843,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u112 Z2073 112),(R Z6646 u123 123),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u116 Z2879 116),(R Z7472 u123 123),(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨Z522,Z4178,Z522,Z522⟩,⟨Z1519,Z5144,Z1519,Z1519⟩,⟨(R Z2239 u123 123),(R Z6854 u123 123),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3175,(R Z7589 u83 83),Z3175,Z3175⟩⟩,⟨⟨Z762,Z4386,Z762,Z762⟩,⟨Z1723,Z5479,Z1723,Z1723⟩,⟨(R u48 Z2360 48),Z7136,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3427,(R (R Z7732 u89 89) u123 123),Z3427,Z3427⟩⟩,⟨⟨(R u21 Z1100 21),Z4614,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1923,(R Z6307 u89 89),Z1923,Z1923⟩,⟨(R u113 Z2519 113),Z7365,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3733,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1161 21),Z4686,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R Z1975 u70 70),(R Z6414 u83 83),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R u116 Z2671 116),(R Z7400 u89 89),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z318,Z4014,Z318,Z318⟩,⟨(R (R Z1409 u89 89) u123 123),Z4961,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨Z2141,Z6765,Z2141,Z2141⟩,⟨Z2994,(R Z7514 u89 89),Z2994,Z2994⟩⟩,⟨⟨(R u74 Z593 74),Z4236,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1561 96),Z5217,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2281 112),Z7060,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3235,(R (R Z7614 u83 83) u119 119),Z3235,Z3235⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4462,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u51 Z1775 51),Z5883,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u48 Z2405 48),(R Z7169 u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3464,(R Z7765 u119 119),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3826,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u32 Z1216 32),Z4737,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2014,(R Z6502 u89 89),Z2014,Z2014⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z7421 u83 83) u123 123),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R Z352 u67 67),Z4074,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1445 96),Z5064,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u74 Z2181 74),Z6799,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R Z3078 u52 52),Z7541,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z648,Z4290,Z648,Z648⟩,⟨(R u96 Z1603 96),Z5262,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2326,Z7086,Z2326,Z2326⟩,⟨Z3318,(R Z7692 u89 89),Z3318,Z3318⟩⟩,⟨⟨(R u51 Z943 51),Z4522,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1846,Z6110,Z1846,Z1846⟩,⟨(R u112 Z2437 112),(R Z7318 u123 123),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3522,(R Z7794 u123 123),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z185,Z3863,Z185,Z185⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4779,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2044 48),Z6570,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2795,Z7452,Z2795,Z2795⟩⟩,⟨⟨(R u74 Z500 74),Z4138,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u21 Z1483 21),Z5101,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2212,(R Z6836 u89 89),Z2212,Z2212⟩,⟨Z3141,Z7565,Z3141,Z3141⟩⟩,⟨⟨Z724,Z4346,Z724,Z724⟩,⟨(R u96 Z1648 96),Z5305,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2342,(R Z7119 u89 89),Z2342,Z2342⟩,⟨Z3378,(R (R Z7710 u89 89) u123 123),Z3378,Z3378⟩⟩,⟨⟨(R u116 Z1031 116),Z4570,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1871,(R Z6243 u83 83),Z1871,Z1871⟩,⟨(R u112 Z2478 112),(R Z7348 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3614,(R (R Z7828 u119 119) u123 123),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3881,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1355 u89 89),Z4868,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2083,(R (R Z6696 u119 119) u123 123),Z2083,Z2083⟩,⟨(R u113 Z2927 113),(R Z7483 u119 119),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z533 u9 9),Z4194,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1523 32),Z5152,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2243 48),Z6860,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3181,(R Z7594 u83 83),Z3181,Z3181⟩⟩,⟨⟨Z766,Z4398,Z766,Z766⟩,⟨(R (R Z1733 u33 33) u50 50),Z5531,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2364 48),(R Z7141 u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3434,Z7738,Z3434,Z3434⟩⟩,⟨⟨(R u21 (R u6 Z1105 6) 21),Z4630,(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨(R u6 Z1931 6),Z6322,(R u6 Z1931 6),(R u6 Z1931 6)⟩,⟨(R u116 (R u113 Z2550 113) 116),Z7370,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3756,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R Z1195 u83 83) u85 85),Z4698,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z1989,(R (R Z6433 u83 83) u119 119),Z1989,Z1989⟩,⟨(R u116 (R Z2675 u115 115) 116),Z7406,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨(R Z322 u5 5),Z4030,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨Z1413,Z4996,Z1413,Z1413⟩,⟨(R Z2162 u10 10),Z6771,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3005,(R Z7521 u89 89),Z3005,Z3005⟩⟩,⟨⟨Z601,Z4248,Z601,Z601⟩,⟨(R u32 Z1575 32),Z5230,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2292,Z7067,Z2292,Z2292⟩,⟨(R (R Z3259 u119 119) u123 123),(R (R Z7623 u83 83) u119 119),(R (R Z3259 u119 119) u123 123),(R (R Z3259 u119 119) u123 123)⟩⟩,⟨⟨Z897,Z4478,Z897,Z897⟩,⟨Z1796,Z5970,Z1796,Z1796⟩,⟨(R u48 Z2409 48),Z7297,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3491,Z7771,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,⟨(R u96 Z1229 96),Z4753,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2024 u119 119),(R Z6529 u89 89),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2764,(R Z7436 u89 89),Z2764,Z2764⟩⟩,⟨⟨Z378,Z4086,Z378,Z378⟩,⟨(R u96 Z1452 96),Z5069,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2192,(R Z6808 u83 83),Z2192,Z2192⟩,⟨(R Z3101 u123 123),Z7545,(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨(R Z666 u73 73),Z4306,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1607 96),Z5266,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2330,Z7092,Z2330,Z2330⟩,⟨Z3323,(R Z7696 u89 89),Z3323,Z3323⟩⟩,⟨⟨(R u51 Z954 51),Z4536,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1851,(R Z6126 u89 89),Z1851,Z1851⟩,⟨(R u48 Z2462 48),(R Z7323 u83 83),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3540,(R Z7799 u119 119),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3869,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1309,Z4804,Z1309,Z1309⟩,⟨(R u48 Z2050 48),(R Z6594 u123 123),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u51 Z2806 51),Z7460,(R u51 Z2806 51),(R u51 Z2806 51)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4150,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨Z1502,Z5110,Z1502,Z1502⟩,⟨Z2224,Z6843,Z2224,Z2224⟩,⟨Z3153,(R (R Z7580 u83 83) u89 89),Z3153,Z3153⟩⟩,⟨⟨Z739,Z4358,Z739,Z739⟩,⟨(R u96 Z1653 96),Z5416,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2346,(R Z7125 u89 89),Z2346,Z2346⟩,⟨Z3388,(R (R Z7716 u89 89) u123 123),Z3388,Z3388⟩⟩,⟨⟨(R u21 Z1044 21),Z4584,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6261,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2485 112),Z7354,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3618,(R (R Z7844 u119 119) u123 123),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u6 Z267 6),Z3885,(R u6 Z267 6),(R u6 Z267 6)⟩,⟨Z1368,Z4904,Z1368,Z1368⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6734,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2958,Z7487,Z2958,Z2958⟩⟩,⟨⟨Z545,Z4206,Z545,Z545⟩,⟨(R u32 Z1533 32),Z5163,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2253 48),(R Z6878 u119 119),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3190,(R Z7598 u83 83),Z3190,Z3190⟩⟩,⟨⟨Z772,Z4414,Z772,Z772⟩,⟨(R (R Z1737 u33 33) u50 50),Z5592,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2378 112),Z7145,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3445,Z7743,Z3445,Z3445⟩⟩,⟨⟨(R (R Z1142 u70 70) u85 85),Z4644,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u6 Z1943 6),Z6338,(R u6 Z1943 6),(R u6 Z1943 6)⟩,⟨(R u113 Z2554 113),(R Z7375 u123 123),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3680⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38528 ok38528)
