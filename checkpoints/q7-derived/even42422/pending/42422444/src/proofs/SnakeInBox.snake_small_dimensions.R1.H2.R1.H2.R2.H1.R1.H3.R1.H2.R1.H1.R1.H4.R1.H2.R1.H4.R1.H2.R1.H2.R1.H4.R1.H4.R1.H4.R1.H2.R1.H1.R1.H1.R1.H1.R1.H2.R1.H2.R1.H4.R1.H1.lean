import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s34334 : Store4 := (node (node (node (node (node (node (lf 2113570) (lf 3490121) (lf 16509747220) (lf 2113570)) (node (lf 1378133375302656034) (lf 7600815248872875294748) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 14899871951) (lf 9372026969911710318676) (lf 14899871951) (lf 14899871951)) (node (lf 1657395039200673840) (lf 801715503818293256) (lf 1657395039200673840) (lf 1657395039200673840))) (node (node (lf 1252047977422454807) (lf 3539321) (lf 1044932977064558618) (lf 1252047977422454807)) (node (lf 1515577) (lf 9297915704756752678942) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 1318924) (lf 1761367) (lf 1761367)) (node (lf 9372063017957968363702) (lf 1107967979624251404) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1318945) (lf 5756068777307456864272) (lf 7748515307749944885286) (lf 1318945)) (node (lf 4228309039) (lf 7600878305864728363048) (lf 4228309039) (lf 4228309039)) (node (lf 1126021967399051474) (lf 10805755926) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 9445881521099733975230) (lf 1126034055449444364) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 128105521160359) (lf 9371927853336512643088) (lf 9224480031222948347974) (lf 128105521160359)) (node (lf 1035945575865450695) (lf 8855392018564662329398) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 876579) (lf 1157540566243360838) (lf 876579) (lf 876579)) (node (lf 3359007) (lf 82465117093908) (lf 3359007) (lf 3359007)))) (node (node (node (lf 109962438312073) (lf 3342675) (lf 6125057705276382412822) (lf 109962438312073)) (node (lf 64324987412501) (lf 7379508363183486566428) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027448465) (lf 10805583884) (lf 14027448465) (lf 14027448465)) (node (lf 16309182643) (lf 8560090965708674318344) (lf 16309182643) (lf 16309182643))) (node (node (lf 84626873552489231146975240) (lf 3506559) (lf 1107994367903711258) (lf 84626873552489231146975240)) (node (lf 12416622745) (lf 9371756724247253647390) (lf 12416622745) (lf 12416622745)) (node (lf 135804250415303) (lf 141298250317838) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302812229816) (lf 1044925280483049484) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1315075283132653602) (lf 8043483056850111528976) (lf 7748515314347014651954) (lf 1315075283132653602)) (node (lf 516157) (lf 8855392010868080934952) (lf 516157) (lf 516157)) (node (lf 14832853149) (lf 2105370) (lf 14832853149) (lf 14832853149)) (node (lf 3227907) (lf 1107967979624251406) (lf 3227907) (lf 3227907))) (node (node (lf 12483674284) (lf 7895918115857467949080) (lf 137455329034356) (lf 12483674284)) (node (lf 57729259970569) (lf 9298059835337991585850) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 1157560358258262098) (lf 16577798375) (lf 16577798375)) (node (lf 3522857) (lf 115454224056340) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1216014783430770703) (lf 3228003) (lf 9002902903167637831702) (lf 1216014783430770703)) (node (lf 1098981675319574692) (lf 8043618171436002656284) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1089990970954121427) (lf 882794046778015752) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 136905641074869) (lf 137448081276936) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1270064576834273307) (lf 1134992876326117404) (lf 1126035154961088538) (lf 1270064576834273307)) (node (lf 16845873339) (lf 9297996769550045495326) (lf 16845873339) (lf 16845873339)) (node (lf 5973401625) (lf 88520752545812) (lf 5973401625) (lf 5973401625)) (node (lf 13946306040904549089338) (lf 945853783786012684) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 100617059377319) (lf 6715371526736136437776) (lf 9224416969833048768562) (lf 100617059377319)) (node (lf 1548449) (lf 9298059828740921819182) (lf 1548449) (lf 1548449)) (node (lf 14967070927) (lf 1157560355171254308) (lf 14967070927) (lf 14967070927)) (node (lf 3178765) (lf 1107976775717404686) (lf 3178765) (lf 3178765))) (node (node (lf 34637770711055) (lf 7379517368183718068248) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107668906181) (lf 9298276008120105762874) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789404873) (lf 1157562559563251828) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375413) (lf 801731996492808212) (lf 3375413) (lf 3375413)))) (node (node (node (lf 936845490254913672) (lf 3539313) (lf 11006148634) (lf 936845490254913672)) (node (lf 101717107859607) (lf 9150566931048665137180) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327672045637) (lf 90162369667084) (lf 64327672045637) (lf 64327672045637)) (node (lf 1684412239320891446) (lf 108856348934156) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 17044242358287) (lf 981883680853491747) (lf 9002956954059747770404) (lf 17044242358287)) (node (lf 8389107741) (lf 8855401012569777553438) (lf 8389107741) (lf 8389107741)) (node (lf 16711884953) (lf 127554154201108) (lf 16711884953) (lf 16711884953)) (node (lf 14020102025499227619388) (lf 1098987168514752524) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 57728185999399) (lf 7822230214356251344912) (lf 134153572876356) (lf 57728185999399)) (node (lf 125907840344261) (lf 8043618184630142189620) (lf 125907840344261) (lf 125907840344261)) (node (lf 106390194915959185433296928) (lf 17248436274) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3326231) (lf 1126007667169984526) (lf 3326231) (lf 3326231))) (node (node (lf 7583703081) (lf 6420178592157042720796) (lf 7583703081) (lf 7583703081)) (node (lf 6241755205) (lf 9371900864724097204300) (lf 6241755205) (lf 6241755205)) (node (lf 1007723) (lf 1044909887320080392) (lf 1007723) (lf 1007723)) (node (lf 3522881) (lf 1098986069003108372) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 40134926016521) (lf 3244363) (lf 1126035154961088532) (lf 40134926016521)) (node (lf 133603213615283) (lf 9371702679952213475356) (lf 133603213615283) (lf 133603213615283)) (node (lf 5436465229) (lf 9371927891819419615318) (lf 5436465229) (lf 5436465229)) (node (lf 16175145169) (lf 9127018504) (lf 16175145169) (lf 16175145169))) (node (node (lf 118208171548823) (lf 3277179) (lf 1125997771565187098) (lf 118208171548823)) (node (lf 8120639543) (lf 6862972508620426952734) (lf 8120639543) (lf 8120639543)) (node (lf 65427317907539) (lf 135250735710220) (lf 65427317907539) (lf 65427317907539)) (node (lf 9372058511608756486326) (lf 97859890528268) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 270353) (lf 6862873421732043227152) (lf 108862791794726) (lf 270353)) (node (lf 8523341871) (lf 9371765736944066543656) (lf 8523341871) (lf 8523341871)) (node (lf 6241869909) (lf 90170758299674) (lf 6241869909) (lf 6241869909)) (node (lf 1056895) (lf 107756703088654) (lf 1056895) (lf 1056895))) (node (node (lf 101716168319113) (lf 9372080975723843518480) (lf 134154512400466) (lf 101716168319113)) (node (lf 126458200178887) (lf 8043744286519220420662) (lf 126458200178887) (lf 126458200178887)) (node (lf 1990887) (lf 17248600134) (lf 1990887) (lf 1990887)) (node (lf 3195173) (lf 882787994900283412) (lf 3195173) (lf 3195173)))) (node (node (node (lf 42334217707533) (lf 3473749) (lf 7231871356900223533078) (lf 42334217707533)) (node (lf 64324987297813) (lf 8855247889082935050268) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948553) (lf 137449759055994) (lf 16174948553) (lf 16174948553)) (node (lf 68727597867061) (lf 9076680864566774104072) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 119307280507017) (lf 711647908310794256) (lf 1098993765584617498) (lf 119307280507017)) (node (lf 16711622809) (lf 8043600158137004769310) (lf 16711622809) (lf 16711622809)) (node (lf 122609976631447) (lf 97865192325134) (lf 122609976631447) (lf 122609976631447)) (node (lf 69827377979499) (lf 1125990074983677964) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 125906229469349) (lf 6198817656675055681552) (lf 9224254840246463135794) (lf 125906229469349)) (node (lf 499761) (lf 9298239969427482083368) (lf 499761) (lf 499761)) (node (lf 14832738461) (lf 137449758998554) (lf 14832738461) (lf 14832738461)) (node (lf 3293443) (lf 97859890528270) (lf 3293443) (lf 3293443))) (node (node (lf 1351112876781576228) (lf 6641584554839210524696) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 99135754527527676485861384) (lf 9298086856935755857978) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577781927) (lf 15570313320) (lf 16577781927) (lf 16577781927)) (node (lf 3506477) (lf 135247849275412) (lf 3506477) (lf 3506477)))) (node (node (node (lf 44531361898509) (lf 3178857) (lf 9002956946363166375958) (lf 44531361898509)) (node (lf 65424767508519) (lf 9371783744745506291740) (lf 65424767508519) (lf 65424767508519)) (node (lf 133055538446547) (lf 1044923633363648520) (lf 133055538446547) (lf 133055538446547)) (node (lf 9298276040563618513076) (lf 82464848592908) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 51129237069845) (lf 927828389891694622) (lf 7305712384087305895972) (lf 51129237069845)) (node (lf 16845856947) (lf 9298059819944828796958) (lf 16845856947) (lf 16845856947)) (node (lf 8120901705) (lf 8657256468) (lf 8120901705) (lf 8120901705)) (node (lf 139105067229371) (lf 1107983372787269644) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1035927981531660455) (lf 9150341744470226436112) (lf 9224471013028577312818) (lf 1035927981531660455)) (node (lf 2105529) (lf 9298086850338686091310) (lf 2105529) (lf 2105529)) (node (lf 17114587351) (lf 882796797234806822) (lf 17114587351) (lf 17114587351)) (node (lf 3244303) (lf 945853783786012686) (lf 3244303) (lf 3244303))) (node (node (lf 11879702695) (lf 9150404799263056248856) (lf 11879702695) (lf 11879702695)) (node (lf 8560262142083443769480) (lf 8855365006862502707272) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108608430249) (lf 747672307484426248) (lf 128108608430249) (lf 128108608430249)) (node (lf 3408183) (lf 1125991174495322132) (lf 3408183) (lf 3408183)))) (node (node (node (lf 46732801155093) (lf 3342709) (lf 801731996492808218) (lf 46732801155093)) (node (lf 135802505322675) (lf 9372026939125384740892) (lf 135802505322675) (lf 135802505322675)) (node (lf 102762974726248130400632852) (lf 91270269943820) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775538359) (lf 134148203380748) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 52228882915343) (lf 1135009369000722467) (lf 9003056033251550101540) (lf 52228882915343)) (node (lf 12685058221) (lf 9371927861033094037534) (lf 12685058221) (lf 12685058221)) (node (lf 67626206978075) (lf 134151224066068) (lf 67626206978075) (lf 67626206978075)) (node (lf 16980599029) (lf 14093533196) (lf 16980599029) (lf 16980599029))) (node (node (lf 57727112224777) (lf 7600959357463881646096) (lf 9224480030123436720196) (lf 57727112224777)) (node (lf 125358017413317) (lf 9150512901047276126260) (lf 125358017413317) (lf 125358017413317)) (node (lf 2105567) (lf 891820489163980868) (lf 2105567) (lf 2105567)) (node (lf 3473689) (lf 1107994367903711246) (lf 3473689) (lf 3473689))) (node (node (lf 11879702673) (lf 7379409283991684235292) (lf 11879702673) (lf 11879702673)) (node (lf 14832738501) (lf 8855392031758801862734) (lf 14832738501) (lf 14832738501)) (node (lf 16980517037) (lf 74768535683080) (lf 16980517037) (lf 16980517037)) (node (lf 3260741) (lf 1044943972181000212) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1188989886728962057) (lf 3457357) (lf 882787994900316182) (lf 1188989886728962057)) (node (lf 133053122248883) (lf 6862972507520915324956) (lf 133053122248883) (lf 133053122248883)) (node (lf 7583965261) (lf 9298239996915272777818) (lf 7583965261) (lf 7583965261)) (node (lf 16846332147) (lf 7748371176069194350600) (lf 16846332147) (lf 16846332147))) (node (node (lf 117658348617879) (lf 3416479) (lf 13153894426) (lf 117658348617879)) (node (lf 3825541145) (lf 8043564129339985739806) (lf 3825541145) (lf 3825541145)) (node (lf 65426781003799) (lf 10804690958) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955258445950943288) (lf 213004) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1319057) (lf 9371630615761105649680) (lf 9224317884044176670758) (lf 1319057)) (node (lf 12819325087) (lf 7600959370658021179432) (lf 12819325087) (lf 12819325087)) (node (lf 8389369941) (lf 107762944606234) (lf 8389369941) (lf 8389369941)) (node (lf 2105599) (lf 163854) (lf 2105599) (lf 2105599))) (node (node (lf 8560081976655523119240) (lf 7526974227183351070744) (lf 9224480037820018114642) (lf 8560081976655523119240)) (node (lf 57729259987013) (lf 9371909859828724056118) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 1044950573076250706) (lf 15638241477) (lf 15638241477)) (node (lf 3162407) (lf 1098960780235292692) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1207006484530069517) (lf 3408225) (lf 97866601611286) (lf 1207006484530069517)) (node (lf 101716973740197) (lf 8043600157037493141532) (lf 101716973740197) (lf 101716973740197)) (node (lf 50033618231379) (lf 88519813005320) (lf 50033618231379) (lf 50033618231379)) (node (lf 1675407239156768820) (lf 9076689871766028861448) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 7969822190145161576584) (lf 981863889644052496) (lf 1099005860212703258) (lf 7969822190145161576584)) (node (lf 34638576115739) (lf 7379535385880762466334) (lf 34638576115739) (lf 34638576115739)) (node (lf 135804653068487) (lf 127554154201102) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727732002875) (lf 945847186716147724) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 125355869667493) (lf 7379409277394614468624) (lf 9002902918560800620594) (lf 125355869667493)) (node (lf 96718788214909369626001440) (lf 7822230229749414133804) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604059) (lf 945846092506480676) (lf 8523604059) (lf 8523604059)) (node (lf 3416479) (lf 213006) (lf 3416479) (lf 3416479))) (node (node (lf 1450157) (lf 8855193843688383250456) (lf 1450157) (lf 1450157)) (node (lf 110514274869385) (lf 9298122885732774887482) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642313) (lf 1157560359734657128) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440943) (lf 882795691481792532) (lf 3440943) (lf 3440943)))) (node (node (node (lf 44533509398537) (lf 3342697) (lf 135249997512726) (lf 44533509398537)) (node (lf 65424633258007) (lf 8043699236229295472668) (lf 65424633258007) (lf 65424633258007)) (node (lf 48933972369429) (lf 1157559253780561928) (lf 48933972369429) (lf 48933972369429)) (node (lf 9298276040562678857908) (lf 127550328258572) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 85837127663781805736280076) (lf 1144001175226703902) (lf 7305793448880598712356) (lf 85837127663781805736280076)) (node (lf 4094124077) (lf 8043708244528061857822) (lf 4094124077) (lf 4094124077)) (node (lf 14564384969) (lf 97867339808788) (lf 14564384969) (lf 14564384969)) (node (lf 1144052860663513274) (lf 1044942872669356044) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 1384489) (lf 7379481334988652527632) (lf 9224263857341322543172) (lf 1384489)) (node (lf 9445588753034933305504) (lf 9298140893534214635566) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587295) (lf 1157540564095877158) (lf 17114587295) (lf 17114587295)) (node (lf 3457297) (lf 1107983372787269646) (lf 3457297) (lf 3457297))) (node (node (lf 3288719405) (lf 7896134288639582126104) (lf 3288719405) (lf 3288719405)) (node (lf 7181393997) (lf 9150566955237920948296) (lf 7181393997) (lf 7181393997)) (node (lf 132506789159081) (lf 1098953083653816328) (lf 132506789159081) (lf 132506789159081)) (node (lf 3391803) (lf 1044932977064558612) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1243039680132481045) (lf 3277175) (lf 1044926379994693658) (lf 1243039680132481045)) (node (lf 105015642742935) (lf 6715371534432717832222) (lf 105015642742935) (lf 105015642742935)) (node (lf 134705007206611) (lf 108856349040652) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775440087) (lf 747680004065902604) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 86441664234464075638292494) (lf 1144026463994478627) (lf 135250937036836) (lf 86441664234464075638292494)) (node (lf 16980091053) (lf 9372080983420424912926) (lf 16980091053) (lf 16980091053)) (node (lf 8255135827) (lf 137449758998548) (lf 8255135827) (lf 8255135827)) (node (lf 2089087) (lf 15570108428) (lf 2089087) (lf 2089087))) (node (node (lf 89464347826477860678582280) (lf 8855364976076177129488) (lf 127556637229126) (lf 89464347826477860678582280)) (node (lf 1468220762757857351) (lf 9372026952319524274228) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105565) (lf 1157552660737228868) (lf 2105565) (lf 2105565)) (node (lf 3195163) (lf 15570108430) (lf 3195163) (lf 3195163))) (node (node (lf 16174686381) (lf 7895918118056491204636) (lf 16174686381) (lf 16174686381)) (node (lf 5436465167) (lf 9298140911126400680014) (lf 5436465167) (lf 5436465167)) (node (lf 16980222125) (lf 891787497707831304) (lf 16980222125) (lf 16980222125)) (node (lf 3211591) (lf 14093533204) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 110512261243017) (lf 3195219) (lf 10066542614) (lf 110512261243017)) (node (lf 31339638579237) (lf 8043564128240474112028) (lf 31339638579237) (lf 31339638579237)) (node (lf 7583965201) (lf 9372063014101892137072) (lf 7583965201) (lf 7583965201)) (node (lf 16577880275) (lf 91268592222216) (lf 16577880275) (lf 16577880275))) (node (node (lf 1253401) (lf 3539325) (lf 945864778902454298) (lf 1253401)) (node (lf 12416639145) (lf 6862999530218191224862) (lf 12416639145) (lf 12416639145)) (node (lf 65426780905495) (lf 17247191054) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775554793) (lf 801730896981164044) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1351717) (lf 6641530507245635469328) (lf 137450094542886) (lf 1351717)) (node (lf 17114325175) (lf 7822347321140702724136) (lf 17114325175) (lf 17114325175)) (node (lf 8389369885) (lf 127550328414234) (lf 8389369885) (lf 8389369885)) (node (lf 3162371) (lf 738672804676943886) (lf 3162371) (lf 3162371))) (node (node (lf 12550791341) (lf 6420178589958019465240) (lf 9076897090125446414440) (lf 12550791341)) (node (lf 48933166964745) (lf 9372026953419035902006) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876133) (lf 1098993768604794962) (lf 1876133) (lf 1876133)) (node (lf 3326247) (lf 91262015455252) (lf 3326247) (lf 3326247)))) (node (node (node (lf 43433863553039) (lf 3514795) (lf 107762206408726) (lf 43433863553039)) (node (lf 846777897163571364) (lf 7379535384781250838556) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 185823505596499) (lf 141296371187720) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104664576181) (lf 9003056017858387312648) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 50031738724379) (lf 711654505380560924) (lf 16509747226) (lf 50031738724379)) (node (lf 11584834534455804051482) (lf 7896044219945569435678) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 8191327264458147414166) (lf 134151224066062) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69827243499579) (lf 1107976775717404684) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 30239724216359) (lf 8855148803294062952464) (lf 9002956961756329164850) (lf 30239724216359)) (node (lf 1564833) (lf 9372080991117006307372) (lf 1564833) (lf 1564833)) (node (lf 8523604047) (lf 11006148641) (lf 8523604047) (lf 8523604047)) (node (lf 3547567) (lf 11006148622) (lf 3547567) (lf 3547567))) (node (node (lf 11879686309) (lf 9297942723055982067736) (lf 11879686309) (lf 11879686309)) (node (lf 119310502125705) (lf 9298140900131284402234) (lf 119310502125705) (lf 119310502125705)) (node (lf 1621361844068098088) (lf 17248993398) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3195187) (lf 11006148628) (lf 3195187) (lf 3195187)))) (node (node (node (lf 82209907429036952849055752) (lf 3441009) (lf 882795691481792538) (lf 82209907429036952849055752)) (node (lf 93696104730989123407855654) (lf 8043735265026314502172) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135158341) (lf 88520752545804) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528440148023) (lf 90162369560588) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 120958896832669) (lf 1144008871808172067) (lf 108862657576996) (lf 120958896832669)) (node (lf 4094074909) (lf 8043735266125826129950) (lf 4094074909) (lf 4094074909)) (node (lf 16711885013) (lf 108862456250388) (lf 16711885013) (lf 16711885013)) (node (lf 2072701) (lf 1126007667169984524) (lf 2072701) (lf 2072701))) (node (node (lf 57727112241189) (lf 8855220860888101011472) (lf 9224317900536851087428) (lf 57727112241189)) (node (lf 178125984563269) (lf 7379517383576880857140) (lf 178125984563269) (lf 178125984563269)) (node (lf 761937) (lf 882803394304573490) (lf 761937) (lf 761937)) (node (lf 3277077) (lf 1044942872669356046) (lf 3277077) (lf 3277077))) (node (node (lf 3288703017) (lf 9372026936926361485336) (lf 3288703017) (lf 3288703017)) (node (lf 181426532859980) (lf 9372026963314640552008) (lf 181426532859980) (lf 181426532859980)) (node (lf 8855486620552901755048) (lf 675614712372772872) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3408193) (lf 1125997771565187092) (lf 3408193) (lf 3408193)))) (node (node (node (lf 47830836387863) (lf 3424633) (lf 1125991174495322138) (lf 47830836387863)) (node (lf 9076653869361651925142) (lf 7822176178857304195102) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269854716114) (lf 141301337702412) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204310323383) (lf 945838390622994444) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 122056529404054) (lf 1080983764853276707) (lf 7748434242956652068902) (lf 122056529404054)) (node (lf 4228341815) (lf 9297942731852075089960) (lf 4228341815) (lf 4228341815)) (node (lf 138003542139091) (lf 1157515274254319638) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204578889919) (lf 16375513100) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 92919941079177) (lf 8855391997673941401616) (lf 135253218738246) (lf 92919941079177)) (node (lf 179226167328839) (lf 9297996782744185028662) (lf 179226167328839) (lf 179226167328839)) (node (lf 1777825) (lf 1157560357318737988) (lf 1777825) (lf 1777825)) (node (lf 3391773) (lf 16509747214) (lf 3391773) (lf 3391773))) (node (node (lf 8855234388183685070992) (lf 9297870667660967264284) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12322848423588720590862) (lf 9372026966613175435342) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 138554572898476) (lf 1107960283042840584) (lf 138554572898476) (lf 138554572898476)) (node (lf 3375433) (lf 1099005860212703252) (lf 3375433) (lf 3375433)))))) (node (node (node (node (node (lf 1122313) (lf 3539273) (lf 16778215444) (lf 1122313)) (node (lf 1378133375436873762) (lf 7822176177757792567324) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 122059751022790) (lf 9372081013107238862932) (lf 122059751022790) (lf 122059751022790)) (node (lf 1657395039200477232) (lf 891787497707880456) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 1252047979033067543) (lf 3187075) (lf 11945787418) (lf 1252047979033067543)) (node (lf 3825655861) (lf 6862963501421172195358) (lf 3825655861) (lf 3825655861)) (node (lf 48934106587159) (lf 2105356) (lf 48934106587159) (lf 48934106587159)) (node (lf 9372063017957968232630) (lf 1125982378402168844) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 270367) (lf 5829855753602429288464) (lf 107763280150566) (lf 270367)) (node (lf 4228309023) (lf 7896026211044618059816) (lf 4228309023) (lf 4228309023)) (node (lf 137453853442267) (lf 17248206870) (lf 137453853442267) (lf 137453853442267)) (node (lf 1153061709118423230) (lf 82464848642062) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 128104447402121) (lf 9298239956233342550032) (lf 127557442535506) (lf 128104447402121)) (node (lf 117661570236615) (lf 9150539923744552026166) (lf 117661570236615) (lf 117661570236615)) (node (lf 23757406242) (lf 1044943976006484038) (lf 23757406242) (lf 23757406242)) (node (lf 3408159) (lf 738672804676943892) (lf 3408159) (lf 3408159)))) (node (node (node (lf 900812294652559497) (lf 3375445) (lf 7748371183765775745046) (lf 900812294652559497)) (node (lf 64325255864357) (lf 7600869292068403839004) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027432137) (lf 141302814277665) (lf 14027432137) (lf 14027432137)) (node (lf 9224480056519836713138) (lf 97865662087176) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84628054252200188107210772) (lf 3539327) (lf 1126008766681628698) (lf 84628054252200188107210772)) (node (lf 16711622837) (lf 6863008537417445982238) (lf 16711622837) (lf 16711622837)) (node (lf 119311441649815) (lf 91270269943822) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445854497302006923448) (lf 11006148620) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1315079681179164706) (lf 8855139796094808195088) (lf 8560172053591711318066) (lf 1315079681179164706)) (node (lf 516153) (lf 9298113868637915480104) (lf 516153) (lf 516153)) (node (lf 14832804045) (lf 134151224066074) (lf 14832804045) (lf 14832804045)) (node (lf 3252619) (lf 1125982378402168846) (lf 3252619) (lf 3252619))) (node (node (lf 1417261) (lf 8043492068447412797464) (lf 137455463252086) (lf 1417261)) (node (lf 57729796874249) (lf 9371846811632964010042) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 1126015366369067090) (lf 15638257863) (lf 15638257863)) (node (lf 3375405) (lf 127550328356884) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1187857) (lf 3260771) (lf 9076689879462610255894) (lf 1187857)) (node (lf 1098981675520925860) (lf 8855274910680699322396) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 119861130461395) (lf 891801246032773128) (lf 119861130461395) (lf 119861130461395)) (node (lf 139104664461525) (lf 9076897037348888281096) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1270064576834289691) (lf 1144000075715076124) (lf 7748380198661611896868) (lf 1270064576834289691)) (node (lf 12819325107) (lf 9371783745845017919518) (lf 12819325107) (lf 12819325107)) (node (lf 5973385289) (lf 141297310679060) (lf 5973385289) (lf 5973385289)) (node (lf 140204713140467) (lf 1044932977064558604) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 127005875314855) (lf 7379454313390888255504) (lf 134152364916786) (lf 127005875314855)) (node (lf 2105533) (lf 8043708253324154880046) (lf 2105533) (lf 2105533)) (node (lf 17114587355) (lf 1157562554194542628) (lf 17114587355) (lf 17114587355)) (node (lf 3195149) (lf 1125991174495322126) (lf 3195149) (lf 3195149))) (node (node (lf 11142112670088899641358) (lf 7600878297068635340824) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 128106595131529) (lf 9372062984415078187066) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404841) (lf 74768132964360) (lf 132506789404841) (lf 132506789404841)) (node (lf 3391797) (lf 891803990382395412) (lf 3391797) (lf 3391797)))) (node (node (node (lf 936845490254913672) (lf 3178869) (lf 1098968476816801818) (lf 936845490254913672)) (node (lf 135802102669463) (lf 9298140883638609985564) (lf 135802102669463) (lf 135802102669463)) (node (lf 51132995510293) (lf 90170758299660) (lf 51132995510293) (lf 51132995510293)) (node (lf 1684415537855774774) (lf 115454224007180) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 34636696870935) (lf 981884780365135907) (lf 9076743930354720194596) (lf 34636696870935)) (node (lf 12685107381) (lf 8855419026968287068190) (lf 12685107381) (lf 12685107381)) (node (lf 1794139) (lf 141302814277652) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 1107994367903711244) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 57727112241161) (lf 7379517363785671557136) (lf 135253084520516) (lf 57727112241161)) (node (lf 125908377215173) (lf 9150485879449511854132) (lf 125908377215173) (lf 125908377215173)) (node (lf 1827037) (lf 1157559256599134258) (lf 1827037) (lf 1827037)) (node (lf 3375385) (lf 1044943972181000206) (lf 3375385) (lf 3375385))) (node (node (lf 7583703057) (lf 6641539521041959993372) (lf 7583703057) (lf 7583703057)) (node (lf 5167947789) (lf 9372026965513663807564) (lf 5167947789) (lf 5167947789)) (node (lf 16980517093) (lf 9126920200) (lf 16980517093) (lf 16980517093)) (node (lf 3547567) (lf 1107993268392067092) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 40134926082057) (lf 3293515) (lf 738672804676976662) (lf 40134926082057)) (node (lf 133603213631667) (lf 6862963500321660567580) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436465225) (lf 9372026971011221946454) (lf 5436465225) (lf 5436465225)) (node (lf 16175145137) (lf 1098953083653931016) (lf 16175145137) (lf 16175145137))) (node (node (lf 118209782161559) (lf 3342715) (lf 891820483057057818) (lf 118209782161559)) (node (lf 3825639465) (lf 7379481342685233922078) (lf 3825639465) (lf 3825639465)) (node (lf 52232641470487) (lf 141303753916428) (lf 52232641470487) (lf 52232641470487)) (node (lf 2039929) (lf 108856348983308) (lf 2039929) (lf 2039929))) (node (node (lf 1319071) (lf 7600743184681767469072) (lf 9076689888258703278118) (lf 1319071)) (node (lf 8523341855) (lf 8043618178033072422952) (lf 8523341855) (lf 8523341855)) (node (lf 6241869901) (lf 90168610816026) (lf 6241869901) (lf 6241869901)) (node (lf 1056893) (lf 108856348934158) (lf 1056893) (lf 1056893))) (node (node (lf 128104447385737) (lf 5829873772398985314328) (lf 135254024044626) (lf 128104447385737)) (node (lf 1646665) (lf 8855401025763917086774) (lf 1646665) (lf 1646665)) (node (lf 16242229476) (lf 1107994370789785670) (lf 16242229476) (lf 16242229476)) (node (lf 3260709) (lf 891795194289242132) (lf 3260709) (lf 3260709)))) (node (node (node (lf 42334217805837) (lf 3539287) (lf 91269531746326) (lf 42334217805837)) (node (lf 93089501971846011145191444) (lf 9150395794262824747036) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14027399313) (lf 88519812939784) (lf 14027399313) (lf 14027399313)) (node (lf 66528305913909) (lf 9224254817156718952456) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 828750302635278472) (lf 783705503086960656) (lf 1108000964973576218) (lf 828750302635278472)) (node (lf 1531963) (lf 8855256897381701435422) (lf 1531963) (lf 1531963)) (node (lf 135804116164807) (lf 107762944606222) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827377979483) (lf 801731996492808204) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 125906229502117) (lf 6346391609265000529936) (lf 7748524321546269409330) (lf 125906229502117)) (node (lf 466993) (lf 9372026945722454507560) (lf 466993) (lf 466993)) (node (lf 16980353181) (lf 747687708901818404) (lf 16980353181) (lf 16980353181)) (node (lf 3318163) (lf 107756703137806) (lf 3318163) (lf 3318163))) (node (node (lf 1351112876781576204) (lf 6715371531134182948888) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 114912455614661) (lf 9371873833230728282170) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 17248878696) (lf 15503777959) (lf 15503777959)) (node (lf 3522861) (lf 137447140966420) (lf 3522861) (lf 3522861)))) (node (node (node (lf 26939175854089) (lf 3211625) (lf 9224317875248083648534) (lf 26939175854089)) (node (lf 34638307680295) (lf 8043681221830785957916) (lf 34638307680295) (lf 34638307680295)) (node (lf 1744981) (lf 1157552656710696968) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618382004) (lf 90162369511436) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 33537051025421) (lf 963857187447529502) (lf 7748434241857140441124) (lf 33537051025421)) (node (lf 1126004373065261234) (lf 7600977379558972555294) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 5973286937) (lf 90170758299668) (lf 5973286937) (lf 5973286937)) (node (lf 139105067032763) (lf 1125997771565187084) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 126455515512999) (lf 9371702673355143708688) (lf 9224480020227832070194) (lf 126455515512999)) (node (lf 1450145) (lf 9371873826633658515502) (lf 1450145) (lf 1450145)) (node (lf 14967038111) (lf 1157532867514368038) (lf 14967038111) (lf 14967038111)) (node (lf 3375377) (lf 1044932977064558606) (lf 3375377) (lf 3375377))) (node (node (lf 12819226791) (lf 9371765728147973521432) (lf 12819226791) (lf 12819226791)) (node (lf 8560262142083443753096) (lf 9150512912042392404040) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108474212521) (lf 891787497707765768) (lf 128108474212521) (lf 128108474212521)) (node (lf 3424567) (lf 882803388063301652) (lf 3424567) (lf 3424567)))) (node (node (node (lf 46732801187861) (lf 3162487) (lf 882796790993436698) (lf 46732801187861)) (node (lf 100617327796375) (lf 9372062967922403770396) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726248130400518164) (lf 91268122460172) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204444672231) (lf 135247849226252) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 52231030431771) (lf 1144016568389681187) (lf 9076843009546522525732) (lf 52231030431771)) (node (lf 12685058205) (lf 9298239963929923944478) (lf 12685058205) (lf 12685058205)) (node (lf 6376087635) (lf 141303619682324) (lf 6376087635) (lf 6376087635)) (node (lf 139105067245789) (lf 1098993765584617484) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 89462576903014139050622984) (lf 8043681215233716191248) (lf 115462009143366) (lf 89462576903014139050622984)) (node (lf 125358554284229) (lf 8855392017465150701620) (lf 125358554284229) (lf 125358554284229)) (node (lf 1826977) (lf 945863684692525124) (lf 1826977) (lf 1826977)) (node (lf 3490073) (lf 1126008766681628686) (lf 3490073) (lf 3490073))) (node (node (lf 16174686383) (lf 7526983236581629083676) (lf 16174686383) (lf 16174686383)) (node (lf 120960239378628) (lf 8043744299713359953998) (lf 120960239378628) (lf 120960239378628)) (node (lf 16174915757) (lf 747672307484491784) (lf 16174915757) (lf 16174915757)) (node (lf 3293509) (lf 13288128532) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 92919001391241) (lf 3490125) (lf 891795194289274902) (lf 92919001391241)) (node (lf 133053390684339) (lf 7527055294175667142684) (lf 133053390684339) (lf 133053390684339)) (node (lf 5436448785) (lf 9372026973210245202010) (lf 5436448785) (lf 5436448785)) (node (lf 16443662547) (lf 90169080578056) (lf 16443662547) (lf 16443662547))) (node (node (lf 963870386419859607) (lf 3441021) (lf 1098986069003108378) (lf 963870386419859607)) (node (lf 8120639529) (lf 8855220868584682405918) (lf 8120639529) (lf 8120639529)) (node (lf 65427317907527) (lf 17247141902) (lf 65427317907527) (lf 65427317907527)) (node (lf 113643749955258445950812216) (lf 134148203429900) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 303139) (lf 5829873768000938803216) (lf 127554489745446) (lf 303139)) (node (lf 17114325179) (lf 8855337967672552390696) (lf 17114325179) (lf 17114325179)) (node (lf 6241820701) (lf 108862456250394) (lf 6241820701) (lf 6241820701)) (node (lf 2105597) (lf 134148203380750) (lf 2105597) (lf 2105597))) (node (node (lf 8560118005452542083208) (lf 7895909108658213191704) (lf 134155988795496) (lf 8560118005452542083208)) (node (lf 40136939708425) (lf 9150566945342316298294) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 1157552661676752978) (lf 15638241445) (lf 15638241445)) (node (lf 3211559) (lf 1107967979624251412) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1207006484530167821) (lf 3440993) (lf 9224173760060007530518) (lf 1207006484530167821)) (node (lf 103915996995749) (lf 8855256896282189807644) (lf 103915996995749) (lf 103915996995749)) (node (lf 1522266157846528083) (lf 141296371138568) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1675405039931916340) (lf 8560235080896750436360) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 972878685320454280) (lf 702645107102547992) (lf 1108013059601661978) (lf 972878685320454280)) (node (lf 67624193450035) (lf 7527109338470707314718) (lf 67624193450035) (lf 67624193450035)) (node (lf 122609976533143) (lf 141302814277646) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727731871803) (lf 1044926379994693644) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 125356406538405) (lf 7526983229984559317008) (lf 9224263847445717893170) (lf 125356406538405)) (node (lf 1564861) (lf 8043618180232095678508) (lf 1564861) (lf 1564861)) (node (lf 6376087583) (lf 1157540563961659428) (lf 6376087583) (lf 6376087583)) (node (lf 3449251) (lf 134148203429902) (lf 3449251) (lf 3449251))) (node (node (lf 12684992677) (lf 9297915701458217795608) (lf 12684992677) (lf 12684992677)) (node (lf 128107132035271) (lf 9371909862027747311674) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642281) (lf 1157562558757945448) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457327) (lf 891802890870751252) (lf 3457327) (lf 3457327)))) (node (node (node (lf 82208726765350394861289480) (lf 3285391) (lf 137449020801046) (lf 82208726765350394861289480)) (node (lf 65425170161703) (lf 7822347314543632957468) (lf 65425170161703) (lf 65425170161703)) (node (lf 51132995625029) (lf 10804641804) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023543) (lf 134148203331596) (lf 2023543) (lf 2023543))) (node (node (lf 85837127663781805736230924) (lf 981877083783626787) (lf 7748515306650433257508) (lf 85837127663781805736230924)) (node (lf 4094124061) (lf 8855364983772758523934) (lf 4094124061) (lf 4094124061)) (node (lf 16711885015) (lf 141299189956628) (lf 16711885015) (lf 16711885015)) (node (lf 1144052860663316666) (lf 13153894412) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 26940786663461) (lf 7527055287578597376016) (lf 115461874925636) (lf 26940786663461)) (node (lf 1613893) (lf 9371927869829187059758) (lf 1613893) (lf 1613893)) (node (lf 778333) (lf 1044926383820439590) (lf 778333) (lf 778333)) (node (lf 3490065) (lf 1125997771565187086) (lf 3490065) (lf 3490065))) (node (node (lf 3288719401) (lf 8043744270026546003992) (lf 3288719401) (lf 3288719401)) (node (lf 7181393999) (lf 9298140907827865796680) (lf 7181393999) (lf 7181393999)) (node (lf 136904835670185) (lf 1107960283042775048) (lf 136904835670185) (lf 136904835670185)) (node (lf 3473723) (lf 11945787412) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1243039680132513813) (lf 3309943) (lf 11140382746) (lf 1243039680132513813)) (node (lf 135801968320663) (lf 6862945487022662680606) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704470319301) (lf 108862456250380) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775440055) (lf 801723200399654924) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 86441664369572614550798358) (lf 963883575726948387) (lf 137449960325156) (lf 86441664369572614550798358)) (node (lf 16980091037) (lf 7379481348182792060968) (lf 16980091037) (lf 16980091037)) (node (lf 6107586587) (lf 88520752578582) (lf 6107586587) (lf 6107586587)) (node (lf 115457138711704186634616894) (lf 1099005860212703244) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 89464347826477860678565896) (lf 9150512881256066826256) (lf 9003056051943247773766) (lf 89464347826477860678565896)) (node (lf 1468220762757857351) (lf 9298276004821570879540) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1810593) (lf 13154656324) (lf 1810593) (lf 1810593)) (node (lf 3244315) (lf 1099005860212703246) (lf 3244315) (lf 3244315))) (node (node (lf 11879653521) (lf 8043492070646436053020) (lf 11879653521) (lf 11879653521)) (node (lf 6375989319) (lf 9371927887421373104206) (lf 6375989319) (lf 6375989319)) (node (lf 138554573095116) (lf 1044909887320129544) (lf 138554573095116) (lf 138554573095116)) (node (lf 3260743) (lf 1098993765584617492) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 92369178460297) (lf 3227987) (lf 1098960780235325462) (lf 92369178460297)) (node (lf 33538661834789) (lf 9297942725255005323292) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027448525) (lf 9372081028500401651824) (lf 14027448525) (lf 14027448525)) (node (lf 16577880243) (lf 7231925392399170682888) (lf 16577880243) (lf 16577880243))) (node (node (lf 13745439023113) (lf 3359103) (lf 1044943972181000218) (lf 13745439023113)) (node (lf 12416639129) (lf 7822230222052832739358) (lf 12416639129) (lf 12416639129)) (node (lf 103367511432038939215052822) (lf 90162369667086) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775456441) (lf 882795691481792524) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 29140078370853) (lf 6862891436130552741904) (lf 9076897053841562697766) (lf 29140078370853)) (node (lf 12819226783) (lf 8855364989270316662824) (lf 12819226783) (lf 12819226783)) (node (lf 14832853205) (lf 127552006717466) (lf 14832853205) (lf 14832853205)) (node (lf 3187075) (lf 801723200399654926) (lf 3187075) (lf 3187075))) (node (node (lf 1433773) (lf 6641539518842936737816) (lf 9224471042715391262824) (lf 1433773)) (node (lf 57729259986953) (lf 9372062982216054931510) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 1098993766457311314) (lf 16443547845) (lf 16443547845)) (node (lf 3375401) (lf 97859890528276) (lf 3375401) (lf 3375401)))) (node (node (node (lf 43433863667727) (lf 3539297) (lf 9002893895968383074326) (lf 43433863667727)) (node (lf 9002857885867424759972) (lf 7527109337371195686940) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 120410953392339) (lf 738678858701897736) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028053) (lf 9076842994153359736840) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 50031738740763) (lf 837755296490479644) (lf 16778215450) (lf 50031738740763)) (node (lf 11585104751533025091634) (lf 8043618172535514284062) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9076798002144061571222) (lf 141303619682318) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13946306041455445885018) (lf 1125991174495322124) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 1324083581899038754) (lf 9150296708473952649232) (lf 9224317890641246437426) (lf 1324083581899038754)) (node (lf 2105535) (lf 7379517380278345973806) (lf 2105535) (lf 2105535)) (node (lf 6375989279) (lf 17248321572) (lf 6375989279) (lf 6375989279)) (node (lf 3178761) (lf 1107975676205760526) (lf 3178761) (lf 3178761))) (node (node (lf 12684992677) (lf 6715425574329711493144) (lf 12684992677) (lf 12684992677)) (node (lf 128106595147913) (lf 9371927876426256826426) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621357445551554600) (lf 16778215457) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3277107) (lf 1098968476816801812) (lf 3277107) (lf 3277107)))) (node (node (node (lf 96767761850504) (lf 3457393) (lf 891802890870751258) (lf 96767761850504)) (node (lf 93696104730988573316399126) (lf 8855392004271011168284) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 46734814781461) (lf 141297310679052) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826975031351) (lf 91262015406092) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 120958896832669) (lf 927837185984806947) (lf 9002902910864219226148) (lf 120958896832669)) (node (lf 8389107765) (lf 8855392005370522796062) (lf 8389107765) (lf 8389107765)) (node (lf 14564368537) (lf 141300532297748) (lf 14564368537) (lf 14564368537)) (node (lf 68727732084797) (lf 945864778902454284) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 26940786663433) (lf 9150368766067990708240) (lf 127556503011396) (lf 26940786663433)) (node (lf 178126521434181) (lf 7896026217641687826484) (lf 178126521434181) (lf 178126521434181)) (node (lf 729169) (lf 1157540564901183538) (lf 729169) (lf 729169)) (node (lf 3326229) (lf 13153894414) (lf 3326229) (lf 3326229))) (node (node (lf 3288702993) (lf 9372080980121890029592) (lf 3288702993) (lf 3288702993)) (node (lf 181426532859982) (lf 9298276015816687157320) (lf 181426532859982) (lf 181426532859982)) (node (lf 9150634525732254580904) (lf 801715503818194952) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3440961) (lf 891820483057057812) (lf 3440961) (lf 3440961)))) (node (node (node (lf 47832447000599) (lf 3449251) (lf 882803388063301658) (lf 47832447000599)) (node (lf 9076626847213796245654) (lf 7895963155152276619294) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098997070630109380) (lf 127550328414220) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 140204310192311) (lf 1044917583901540364) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 999903581619609750) (lf 1117012562409111587) (lf 97867675353126) (lf 999903581619609750)) (node (lf 4228341807) (lf 7822230227550390878248) (lf 4228341807) (lf 4228341807)) (node (lf 138003676356819) (lf 747686058896179222) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578693311) (lf 16509747212) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 128104447402149) (lf 9298113855443775946768) (lf 137452242026566) (lf 128104447402149)) (node (lf 118211393167559) (lf 9371846809433940754486) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105553) (lf 1126007669787672644) (lf 2105553) (lf 2105553)) (node (lf 3440925) (lf 16778215438) (lf 3440925) (lf 3440925))) (node (node (lf 1466419) (lf 9371657643955939688476) (lf 1466419) (lf 1466419)) (node (lf 122059751022790) (lf 9372062995410194464846) (lf 122059751022790) (lf 122059751022790)) (node (lf 138553767592108) (lf 1125974681820758024) (lf 138553767592108) (lf 138553767592108)) (node (lf 3408201) (lf 1108013059601661972) (lf 3408201) (lf 3408201)))))) (node (node (node (node (node (lf 22541666230281) (lf 3162443) (lf 1108019656671526932) (lf 22541666230281)) (node (lf 102816619602099) (lf 8043537106642709839900) (lf 102816619602099) (lf 102816619602099)) (node (lf 14899863750) (lf 9150566962934502342742) (lf 14899863750) (lf 14899863750)) (node (lf 13577380161131920359472) (lf 945830694041632776) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 1252047979033116695) (lf 3219847) (lf 1098976173398310938) (lf 1252047979033116695)) (node (lf 3825655849) (lf 7527046288075924013086) (lf 3825655849) (lf 3825655849)) (node (lf 65426915254343) (lf 134151224066060) (lf 65426915254343) (lf 65426915254343)) (node (lf 9150697582724241866934) (lf 90162369609740) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 270365) (lf 6420151563962208682000) (lf 9224254833649393369126) (lf 270365)) (node (lf 8523341879) (lf 8855256902879259574312) (lf 8523341879) (lf 8523341879)) (node (lf 137453719216338) (lf 1157560354231730198) (lf 137453719216338) (lf 137453719216338)) (node (lf 1153061708849987774) (lf 90162369560590) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 97318121808009) (lf 9372026932528314974224) (lf 9003056058540317540434) (lf 97318121808009)) (node (lf 126457663258823) (lf 9298113876334496874550) (lf 126457663258823) (lf 126457663258823)) (node (lf 1892581) (lf 1157552660871446598) (lf 1892581) (lf 1892581)) (node (lf 3490079) (lf 747680004065902612) (lf 3490079) (lf 3490079)))) (node (node (node (lf 24740957921293) (lf 3391829) (lf 8560027923010472411158) (lf 24740957921293)) (node (lf 33538661720085) (lf 7822230220953321111580) (lf 33538661720085) (lf 33538661720085)) (node (lf 16174948557) (lf 2105377) (lf 16174948557) (lf 16174948557)) (node (lf 2007157) (lf 9002812823478508863496) (lf 2007157) (lf 2007157))) (node (node (lf 84628054252200188107210760) (lf 684626310546522128) (lf 1044950569250865178) (lf 84628054252200188107210760)) (node (lf 12416524441) (lf 7379517371482252951582) (lf 12416524441) (lf 12416524441)) (node (lf 122609976631495) (lf 91268122460174) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445854496202495295672) (lf 1098968476816801804) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1315079681447600162) (lf 9297861653864642740240) (lf 107764085456946) (lf 1315079681447600162)) (node (lf 516145) (lf 9298140890235679752232) (lf 516145) (lf 516145)) (node (lf 16980353237) (lf 141303619682330) (lf 16980353237) (lf 16980353237)) (node (lf 3260675) (lf 90162369609742) (lf 3260675) (lf 3260675))) (node (node (lf 33538124849165) (lf 8855148807692109463576) (lf 33538124849165) (lf 33538124849165)) (node (lf 99135164195684672269221896) (lf 8043699252721969889338) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257831) (lf 1157562557281550418) (lf 15638257831) (lf 15638257831)) (node (lf 3391789) (lf 213012) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9346855575561) (lf 3309923) (lf 8560235088593331830806) (lf 9346855575561)) (node (lf 1499191) (lf 9150422815860589019164) (lf 1499191) (lf 1499191)) (node (lf 133055269994707) (lf 945844441561317384) (lf 133055269994707) (lf 133055269994707)) (node (lf 139104664330421) (lf 9224470989938833129480) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 15944730714125) (lf 783713199668355102) (lf 91270471270436) (lf 15944730714125)) (node (lf 138001528610995) (lf 7600959365160463040542) (lf 138001528610995) (lf 138001528610995)) (node (lf 8120901717) (lf 2214805524) (lf 8120901717) (lf 8120901717)) (node (lf 140204713140443) (lf 11945787404) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 127005875364007) (lf 7600815242275805528080) (lf 135251876560946) (lf 127005875364007)) (node (lf 1515697) (lf 8855364992568851546158) (lf 1515697) (lf 1515697)) (node (lf 14967070879) (lf 801732003941990438) (lf 14967070879) (lf 14967070879)) (node (lf 3244301) (lf 882803388063301646) (lf 3244301) (lf 3244301))) (node (node (lf 1360121175547961382) (lf 7896026202248525037592) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 8560262142083443769540) (lf 9372080998813587701818) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835915977) (lf 675614712372756488) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506485) (lf 11140382740) (lf 3506485) (lf 3506485)))) (node (node (node (lf 29139004497941) (lf 3277173) (lf 1107975676205760538) (lf 29139004497941)) (node (lf 105015642841255) (lf 9371927859933582409756) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327672045589) (lf 141298250317836) (lf 64327672045589) (lf 64327672045589)) (node (lf 140204444672243) (lf 127550328307724) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 52228882915351) (lf 1144014369366392867) (lf 9224317882944665042980) (lf 52228882915351)) (node (lf 12685107373) (lf 9150566932148176764958) (lf 12685107373) (lf 12685107373)) (node (lf 51133398278171) (lf 1318932) (lf 51133398278171) (lf 51133398278171)) (node (lf 14020102025499227422780) (lf 1126008766681628684) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 57727649128485) (lf 9371765723749927010320) (lf 137452107808836) (lf 57727649128485)) (node (lf 1026937276964864197) (lf 9371864822732938641460) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1827033) (lf 1107983375673507890) (lf 1827033) (lf 1827033)) (node (lf 3408153) (lf 13288128526) (lf 3408153) (lf 3408153))) (node (node (lf 11879702701) (lf 6715326497336932417564) (lf 11879702701) (lf 11879702701)) (node (lf 12249052440094493409292) (lf 9372062994310682837068) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16175112365) (lf 1107960283042791432) (lf 16175112365) (lf 16175112365)) (node (lf 3178821) (lf 1126007667169984532) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1188972293469110281) (lf 3342667) (lf 747680004065935382) (lf 1188972293469110281)) (node (lf 102266796671155) (lf 8043555121041219354652) (lf 102266796671155) (lf 102266796671155)) (node (lf 7583965263) (lf 9372081014206750490710) (lf 7583965263) (lf 7583965263)) (node (lf 1153054011328954544) (lf 1107960283042889736) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 118209782210711) (lf 3375485) (lf 945863679390810138) (lf 118209782210711)) (node (lf 3825639449) (lf 7600842271570151194654) (lf 3825639449) (lf 3825639449)) (node (lf 65426781003847) (lf 137449758998540) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440393833) (lf 115454224056332) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1319069) (lf 7895891089861657165840) (lf 9224263840848648126502) (lf 1319069)) (node (lf 12819325111) (lf 9297996775047603634216) (lf 12819325111) (lf 12819325111)) (node (lf 8389369947) (lf 91270269943834) (lf 8389369947) (lf 8389369947)) (node (lf 1056889) (lf 115454224007182) (lf 1056889) (lf 1056889))) (node (node (lf 6789194545579406164104) (lf 6198808653873847435288) (lf 137453047332946) (lf 6789194545579406164104)) (node (lf 44535120453701) (lf 9150548930943806783542) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908965) (lf 1126008769299300422) (lf 1908965) (lf 1908965)) (node (lf 3309861) (lf 945838390622994452) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1206988891270283277) (lf 3318163) (lf 9002758787979561713686) (lf 1206988891270283277)) (node (lf 93091568025198314593337380) (lf 6863008536317934354460) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16174948497) (lf 141296371073032) (lf 16174948497) (lf 16174948497)) (node (lf 68727329169461) (lf 108860778528776) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 972865490711134344) (lf 927820693310300176) (lf 1126015363751493658) (lf 972865490711134344)) (node (lf 33539064487963) (lf 9150404802561591132190) (lf 33539064487963) (lf 33539064487963)) (node (lf 118211661586583) (lf 108862456250382) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827377979451) (lf 882796790993436684) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 98967590600869) (lf 6420178585559972954128) (lf 8560181060790966075442) (lf 98967590600869)) (node (lf 1056825) (lf 9372080988917983051816) (lf 1056825) (lf 1056825)) (node (lf 1826911) (lf 801730904430362660) (lf 1826911) (lf 1826911)) (node (lf 3326211) (lf 115454224056334) (lf 3326211) (lf 3326211))) (node (node (lf 11068316686594672459788) (lf 7379454317788934766616) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 119310502125765) (lf 8043735281518988918842) (lf 119310502125765) (lf 119310502125765)) (node (lf 1108013067185733798) (lf 1157559260223012968) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3359023) (lf 747687700647411732) (lf 3359023) (lf 3359023)))) (node (node (node (lf 26939175837705) (lf 3260777) (lf 127553416003606) (lf 26939175837705)) (node (lf 30239992635415) (lf 9298059818845317169180) (lf 30239992635415) (lf 30239992635415)) (node (lf 48933972369477) (lf 10805641224) (lf 48933972369477) (lf 48933972369477)) (node (lf 9150688575524852891828) (lf 91262015356940) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 51129237069837) (lf 981871586225446942) (lf 97867541135396) (lf 51129237069837)) (node (lf 1548349) (lf 8043699237328807100446) (lf 1548349) (lf 1548349)) (node (lf 8120901657) (lf 141298250317844) (lf 8120901657) (lf 8120901657)) (node (lf 140204578660539) (lf 891820483057057804) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 126456052383911) (lf 6420241635954756255760) (lf 108864805060676) (lf 126456052383911)) (node (lf 2105521) (lf 9298113871936450363438) (lf 2105521) (lf 2105521)) (node (lf 17114587343) (lf 891803996489564198) (lf 17114587343) (lf 17114587343)) (node (lf 3408145) (lf 11945787406) (lf 3408145) (lf 3408145))) (node (node (lf 104465417232550) (lf 8043618169236979400728) (lf 104465417232550) (lf 104465417232550)) (node (lf 6107553869) (lf 9298086864632337252424) (lf 6107553869) (lf 6107553869)) (node (lf 136905372803273) (lf 945830694041518088) (lf 136905372803273) (lf 136905372803273)) (node (lf 3473719) (lf 891810587452260372) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1243022086335823893) (lf 3211639) (lf 891803990382395418) (lf 1243022086335823893)) (node (lf 135801968418983) (lf 9372080982320913285148) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311307530437) (lf 141298384551948) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204444672215) (lf 137447140917260) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 52228882882575) (lf 981894675969933347) (lf 9224416962136467374116) (lf 52228882882575)) (node (lf 16980091061) (lf 9372026940224896368670) (lf 16980091061) (lf 16980091061)) (node (lf 6376087579) (lf 135250735710228) (lf 6376087579) (lf 6376087579)) (node (lf 16980598973) (lf 1108000964973576204) (lf 16980598973) (lf 16980598973))) (node (node (lf 89464347826477860678582308) (lf 7600977371862391160848) (lf 9002956972751445442630) (lf 89464347826477860678582308)) (node (lf 125358554316997) (lf 9150539922645040398388) (lf 125358554316997) (lf 125358554316997)) (node (lf 1810649) (lf 1157540566109143108) (lf 1810649) (lf 1810649)) (node (lf 3522841) (lf 14093533198) (lf 3522841) (lf 3522841))) (node (node (lf 11879686313) (lf 7600770212876601507868) (lf 11879686313) (lf 11879686313)) (node (lf 1695823) (lf 9298122896727891165262) (lf 1695823) (lf 1695823)) (node (lf 16980418765) (lf 801715503818244104) (lf 16980418765) (lf 16980418765)) (node (lf 3342661) (lf 1098987168514752532) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 110511187435657) (lf 3490127) (lf 945838390623027222) (lf 110511187435657)) (node (lf 133053390700723) (lf 7600842270470639566876) (lf 133053390700723) (lf 133053390700723)) (node (lf 7583965257) (lf 9298276025712291807322) (lf 7583965257) (lf 7583965257)) (node (lf 16443662515) (lf 7231871349203642138632) (lf 16443662515) (lf 16443662515))) (node (node (lf 117659959230615) (lf 3473789) (lf 1107993268392067098) (lf 117659959230615)) (node (lf 8120639513) (lf 9150368773764572102686) (lf 8120639513) (lf 8120639513)) (node (lf 52232641372183) (lf 88520752545806) (lf 52232641372183) (lf 52232641372183)) (node (lf 113643749955258445145505848) (lf 135247849275404) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 319523) (lf 6198808649475800924176) (lf 134151559610406) (lf 319523)) (node (lf 12819292335) (lf 9298059825442386935848) (lf 12819292335) (lf 12819292335)) (node (lf 8389369933) (lf 115459526115354) (lf 8389369933) (lf 8389369933)) (node (lf 2105593) (lf 135247849226254) (lf 2105593) (lf 2105593))) (node (node (lf 8560118009301034123400) (lf 8043483061248158040088) (lf 135255500439656) (lf 8560118009301034123400)) (node (lf 57729796874311) (lf 9298140897932261146678) (lf 57729796874311) (lf 57729796874311)) (node (lf 2007269) (lf 14094180434) (lf 2007269) (lf 2007269)) (node (lf 3260711) (lf 1125982378402168852) (lf 3260711) (lf 3260711)))) (node (node (node (lf 25840603766799) (lf 3473761) (lf 7748515298953851863062) (lf 25840603766799)) (node (lf 134702322573477) (lf 9297978754052024352796) (lf 134702322573477) (lf 134702322573477)) (node (lf 185823237144659) (lf 725162012505718792) (lf 185823237144659) (lf 185823237144659)) (node (lf 1675407238955171892) (lf 115457848393736) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 32437673631771) (lf 711652306357305368) (lf 1126027458379579418) (lf 32437673631771)) (node (lf 67624193450011) (lf 7600896314765679738910) (lf 67624193450011) (lf 67624193450011)) (node (lf 135804116066455) (lf 270350) (lf 135804116066455) (lf 135804116066455)) (node (lf 69827243630683) (lf 11140382732) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 125356406571173) (lf 7600770206279531741200) (lf 8560235103986494619698) (lf 125356406571173)) (node (lf 1564857) (lf 8043708252224643252268) (lf 1564857) (lf 1564857)) (node (lf 8523604055) (lf 1044925284308811812) (lf 8523604055) (lf 8523604055)) (node (lf 3482023) (lf 747687700647411726) (lf 3482023) (lf 3482023))) (node (node (lf 1417381) (lf 7600842268271616311320) (lf 1417381) (lf 1417381)) (node (lf 114912455614601) (lf 8855419042361449857082) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129453998121) (lf 17248977012) (lf 62129453998121) (lf 62129453998121)) (node (lf 3506479) (lf 945846087204503572) (lf 3506479) (lf 3506479)))) (node (node (node (lf 82209907429036952849072140) (lf 3375473) (lf 747687700647411738) (lf 82209907429036952849072140)) (node (lf 65424633159703) (lf 8043708243428550230044) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327672045651) (lf 10804690956) (lf 64327672045651) (lf 64327672045651)) (node (lf 69827109511255) (lf 82464848642060) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12617777309) (lf 1144006672784883747) (lf 107763145932836) (lf 12617777309)) (node (lf 8389107771) (lf 9150512888952648220702) (lf 8389107771) (lf 8389107771)) (node (lf 14564384921) (lf 107762944606228) (lf 14564384921) (lf 14564384921)) (node (lf 1135045111048782010) (lf 1098986069003108364) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 31338833174565) (lf 7600842263873569800208) (lf 9002956971651933814852) (lf 31338833174565)) (node (lf 46734412161093) (lf 9372026949020989390894) (lf 46734412161093) (lf 46734412161093)) (node (lf 778329) (lf 17248337958) (lf 778329) (lf 778329)) (node (lf 3522833) (lf 891820483057057806) (lf 3522833) (lf 3522833))) (node (node (lf 3288719377) (lf 8855401009271242670104) (lf 3288719377) (lf 3288719377)) (node (lf 181425459019852) (lf 9371927884122838220872) (lf 181425459019852) (lf 181425459019852)) (node (lf 9150666052579048063176) (lf 1125974681820692488) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3350935) (lf 1098976173398310932) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1237015) (lf 3342711) (lf 1098969576328445978) (lf 1237015)) (node (lf 7010591510958326464662) (lf 7379454321087469649950) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834406084) (lf 108860308766732) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775308983) (lf 882787994900283404) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 86441664369572614550765582) (lf 981897974504865827) (lf 9224471005331995918372) (lf 86441664369572614550765582)) (node (lf 9298010295745849426076) (lf 7600842277067709333544) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 67626072694811) (lf 738678859641421846) (lf 67626072694811) (lf 67626072694811)) (node (lf 14093889002893577273406) (lf 1108013059601661964) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 97318121824421) (lf 9298086833846011674640) (lf 9224416980828165046342) (lf 97318121824421)) (node (lf 179225630408775) (lf 9372080995515052818484) (lf 179225630408775) (lf 179225630408775)) (node (lf 1777873) (lf 17248583748) (lf 1777873) (lf 1777873)) (node (lf 3277083) (lf 1108013059601661966) (lf 3277083) (lf 3277083))) (node (node (lf 16174686377) (lf 8855148809891132719132) (lf 16174686377) (lf 16174686377)) (node (lf 5302181903) (lf 9150666037728258162766) (lf 5302181903) (lf 5302181903)) (node (lf 138554573095084) (lf 9126969352) (lf 138554573095084) (lf 138554573095084)) (node (lf 3293511) (lf 1126015363751493652) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 109961364504713) (lf 3277139) (lf 1107967979624284182) (lf 109961364504713)) (node (lf 29140480991253) (lf 6715425576528734748700) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027448521) (lf 9372081032898448162936) (lf 14027448521) (lf 14027448521)) (node (lf 16846315731) (lf 7305712368694143107080) (lf 16846315731) (lf 16846315731))) (node (node (lf 31337759285257) (lf 3383707) (lf 13288128538) (lf 31337759285257)) (node (lf 16711622839) (lf 7896017198347805163550) (lf 16711622839) (lf 16711622839)) (node (lf 119311441748167) (lf 90170758299662) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905641238745) (lf 891802890870751244) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10773132750418941878306) (lf 7379400270195359711248) (lf 9224480013630762303526) (lf 10773132750418941878306)) (node (lf 17114325167) (lf 9150512894450206359592) (lf 17114325167) (lf 17114325167)) (node (lf 14832853197) (lf 141302814277658) (lf 14832853197) (lf 14832853197)) (node (lf 3195139) (lf 882787994900283406) (lf 3195139) (lf 3195139))) (node (node (lf 1532077) (lf 6862900447727854010392) (lf 9224480049914646020200) (lf 1532077)) (node (lf 57729796874309) (lf 9372080996614564446262) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 1157559258746617938) (lf 16443547813) (lf 16443547813)) (node (lf 3424553) (lf 107756703137812) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1216014782356914191) (lf 3162467) (lf 9076680872263355498518) (lf 1216014782356914191)) (node (lf 1098981675520925874) (lf 7600896313666168111132) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 133605092925651) (lf 747686057956655112) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104933028021) (lf 9224416946743304585224) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1270046982769180699) (lf 927827290380066844) (lf 1108019656671526938) (lf 1270046982769180699)) (node (lf 12685107379) (lf 8855274911780210950174) (lf 12685107379) (lf 12685107379)) (node (lf 9076798002144061472918) (lf 135250735710222) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13946306041455445884986) (lf 882803388063301644) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 1324087979945549858) (lf 9297870661063897497616) (lf 127555295051826) (lf 1324087979945549858)) (node (lf 1548473) (lf 8043618181331607306286) (lf 1548473) (lf 1548473)) (node (lf 8523603999) (lf 1098968479837356068) (lf 8523603999) (lf 8523603999)) (node (lf 3211529) (lf 882796790993436686) (lf 3211529) (lf 3211529))) (node (node (lf 1433647) (lf 7822230218754297856024) (lf 1433647) (lf 1433647)) (node (lf 128107132035269) (lf 9298239979323086733370) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621361843598065704) (lf 16778535034) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3309875) (lf 1107975676205760532) (lf 3309875) (lf 3309875)))) (node (node (node (lf 114359947894920) (lf 3482023) (lf 945846087204503578) (lf 114359947894920)) (node (lf 101717107957927) (lf 8043744272225569259548) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327135158293) (lf 10804740108) (lf 64327135158293) (lf 64327135158293)) (node (lf 1684415537923154006) (lf 97859890479116) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 120958896832669) (lf 963865983540641827) (lf 9224263839749136498724) (lf 120958896832669)) (node (lf 4094009373) (lf 9371900839435329765406) (lf 4094009373) (lf 4094009373)) (node (lf 16711885001) (lf 115459526115348) (lf 16711885001) (lf 16711885001)) (node (lf 68727731888189) (lf 1044943972181000204) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 57727649128487) (lf 9297942718657935556624) (lf 9003056050843736145988) (lf 57727649128487)) (node (lf 178126521466949) (lf 9371765743541136310324) (lf 178126521466949) (lf 178126521466949)) (node (lf 1056857) (lf 1044932980890206258) (lf 1056857) (lf 1056857)) (node (lf 3211543) (lf 1098986069003108366) (lf 3211543) (lf 3211543))) (node (node (lf 7583703085) (lf 6198817663272125448220) (lf 7583703085) (lf 7583703085)) (node (lf 1679437) (lf 9372062992111659581512) (lf 1679437) (lf 1679437)) (node (lf 9150666052579047833768) (lf 882780298318823432) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3473729) (lf 1044942872669356052) (lf 3473729) (lf 3473729)))) (node (node (node (lf 47832447049751) (lf 3473785) (lf 891810587452260378) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 8043537107742221467678) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269653364932) (lf 127552006717452) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 135805189939383) (lf 10066509836) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 122058542678175) (lf 1135026961187029027) (lf 9002812839971183280166) (lf 122058542678175)) (node (lf 4228341791) (lf 9150395800859894513704) (lf 4228341791) (lf 4228341791)) (node (lf 1126021967399051474) (lf 882794047717539862) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 1153061709118619870) (lf 16778215436) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 97318121824393) (lf 9150566924451595370512) (lf 9076897071433748742214) (lf 97318121824393)) (node (lf 127007486189767) (lf 7896134305132256542774) (lf 127007486189767) (lf 127007486189767)) (node (lf 1712289) (lf 1157562556342026308) (lf 1712289) (lf 1712289)) (node (lf 3473693) (lf 1126034055449444366) (lf 3473693) (lf 3473693))) (node (node (lf 32439284441139) (lf 6641584557038233780252) (lf 32439284441139) (lf 32439284441139)) (node (lf 122059751022790) (lf 9372081009808703979598) (lf 122059751022790) (lf 122059751022790)) (node (lf 1974385) (lf 82472499068936) (lf 1974385) (lf 1974385)) (node (lf 3424585) (lf 1126027458379579412) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 40133852274697) (lf 3195211) (lf 1126034055449444372) (lf 40133852274697)) (node (lf 133602945179827) (lf 9297915703657241051164) (lf 133602945179827) (lf 133602945179827)) (node (lf 1712209) (lf 9298140915524447191126) (lf 1712209) (lf 1712209)) (node (lf 13577380161131920359472) (lf 1044909887320178696) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 100615985504407) (lf 3244411) (lf 1107983372787269658) (lf 100615985504407)) (node (lf 3825655833) (lf 8043555122140730982430) (lf 3825655833) (lf 3825655833)) (node (lf 65426915254295) (lf 141303619682316) (lf 65426915254295) (lf 65426915254295)) (node (lf 9372063017957162926262) (lf 91262015455244) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 270361) (lf 6715299469142098378768) (lf 8560181054193896308774) (lf 270361)) (node (lf 4228243487) (lf 9297978760649094119464) (lf 4228243487) (lf 4228243487)) (node (lf 137453853434066) (lf 1125988427595989014) (lf 137453853434066) (lf 137453853434066)) (node (lf 2105473) (lf 97859890479118) (lf 2105473) (lf 2105473))) (node (node (lf 128104984289445) (lf 9372062961325334003728) (lf 9224416987425234813010) (lf 128104984289445)) (node (lf 126458200129735) (lf 9371900852629469298742) (lf 126458200129735) (lf 126458200129735)) (node (lf 1990885) (lf 13288874054) (lf 1990885) (lf 1990885)) (node (lf 3178789) (lf 801723200399654932) (lf 3178789) (lf 3178789)))) (node (node (node (lf 42333143965709) (lf 3424597) (lf 90170020102166) (lf 42333143965709)) (node (lf 64325524299813) (lf 8043591149838238384156) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027432081) (lf 134151224172660) (lf 14027432081) (lf 14027432081)) (node (lf 68727597867093) (lf 9224173752363426136072) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 84628054252200188107194376) (lf 702640709056036880) (lf 14093533210) (lf 84628054252200188107194376)) (node (lf 16711622825) (lf 7600878300367170224158) (lf 16711622825) (lf 16711622825)) (node (lf 135804653068499) (lf 97867339808782) (lf 135804653068499) (lf 135804653068499)) (node (lf 2056315) (lf 1107975676205760524) (lf 2056315) (lf 2056315))) (node (node (lf 99517413531813) (lf 9371648630159615164432) (lf 9002893911361545863218) (lf 99517413531813)) (node (lf 499769) (lf 9371927866530652176424) (lf 499769) (lf 499769)) (node (lf 16980353229) (lf 135250735710234) (lf 16980353229) (lf 16980353229)) (node (lf 3285391) (lf 91262015455246) (lf 3285391) (lf 3285391))) (node (node (lf 11068316686594672459788) (lf 9297870665461944008728) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 99135754527527676485877768) (lf 8043708259921224646714) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577781959) (lf 15570575464) (lf 16577781959) (lf 16577781959)) (node (lf 3457325) (lf 134148203429908) (lf 3457325) (lf 3457325)))) (node (node (node (lf 26939175854093) (lf 3342691) (lf 115458787917846) (lf 26939175854093)) (node (lf 31339772796967) (lf 9297996768450533867548) (lf 31339772796967) (lf 31339772796967)) (node (lf 133055538430163) (lf 1157540562082611208) (lf 133055538430163) (lf 133055538430163)) (node (lf 9298276040563618513108) (lf 1342291980) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 33537051025429) (lf 837756396002107422) (lf 9224119724561060380708) (lf 33537051025429)) (node (lf 16845889723) (lf 8043681222930297585694) (lf 16845889723) (lf 16845889723)) (node (lf 5973385241) (lf 10804740116) (lf 5973385241) (lf 5973385241)) (node (lf 139105067229403) (lf 1098976173398310924) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 100067236446375) (lf 8855193839290336739344) (lf 137450899849266) (lf 100067236446375)) (node (lf 1515681) (lf 9150512897748741242926) (lf 1515681) (lf 1515681)) (node (lf 14967038159) (lf 1157522971909570598) (lf 14967038159) (lf 14967038159)) (node (lf 3211535) (lf 891810587452260366) (lf 3211535) (lf 3211535))) (node (node (lf 1360121175547961358) (lf 8855256894083166552088) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 7969930299079227113608) (lf 9371864833728054919240) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835915945) (lf 738665108095467528) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359031) (lf 1107976775717404692) (lf 3359031) (lf 3359031)))) (node (node (node (lf 46731190542357) (lf 3309941) (lf 1125990074983677978) (lf 46731190542357)) (node (lf 105015642841239) (lf 9298239962830412316700) (lf 105015642841239) (lf 105015642841239)) (node (lf 64327135043605) (lf 91262015512588) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775538391) (lf 163852) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 34636696870927) (lf 981886979388424227) (lf 127554355527716) (lf 34636696870927)) (node (lf 16980091067) (lf 9298140884738121613342) (lf 16980091067) (lf 16980091067)) (node (lf 6241869851) (lf 2105364) (lf 6241869851) (lf 6241869851)) (node (lf 14020102025498824769596) (lf 1044950569250865164) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 57728185999397) (lf 8043618164838932889616) (lf 9224471022924181962820) (lf 57728185999397)) (node (lf 116561924391109) (lf 8043708256622689763380) (lf 116561924391109) (lf 116561924391109)) (node (lf 1827025) (lf 1157562555134066738) (lf 1827025) (lf 1827025)) (node (lf 3424537) (lf 1098987168514752526) (lf 3424537) (lf 3424537))) (node (node (lf 11879702697) (lf 6862900449926877265948) (lf 11879702697) (lf 11879702697)) (node (lf 14027432133) (lf 9372081008709192351820) (lf 14027432133) (lf 14027432133)) (node (lf 16980517069) (lf 675614712372822024) (lf 16980517069) (lf 16980517069)) (node (lf 3195205) (lf 945864778902454292) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1188989886728896521) (lf 3391821) (lf 801723200399687702) (lf 1188989886728896521)) (node (lf 1089973376620331187) (lf 9297933718055750565916) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 5436465169) (lf 9150666044325327929434) (lf 5436465169) (lf 5436465169)) (node (lf 16577896691) (lf 1125974681820807176) (lf 16577896691) (lf 16577896691))) (node (node (lf 100066162573463) (lf 3391869) (lf 1044942872669356058) (lf 100066162573463)) (node (lf 8120639541) (lf 7895990176750040891422) (lf 8120639541) (lf 8120639541)) (node (lf 47834326425623) (lf 141304022384652) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445950943320) (lf 127550328356876) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1319065) (lf 8043465042451602014224) (lf 115459861659686) (lf 1319065)) (node (lf 12819325103) (lf 9371783751342576058408) (lf 12819325103) (lf 12819325103)) (node (lf 6241869853) (lf 97867339808794) (lf 6241869853) (lf 6241869853)) (node (lf 1056881) (lf 127550328307726) (lf 1056881) (lf 1056881))) (node (node (lf 8560118009301034123428) (lf 6862891440528599253016) (lf 9224471030620763357266) (lf 8560118009301034123428)) (node (lf 48933166964805) (lf 9298122883533751631926) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443580645) (lf 1126008767151816774) (lf 16443580645) (lf 16443580645)) (node (lf 3326245) (lf 10066509844) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1207006483456327693) (lf 3375457) (lf 9224119716864478986262) (lf 1207006483456327693)) (node (lf 93091568025198314593222676) (lf 7527091322972686172188) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728595) (lf 88519812956168) (lf 1728595) (lf 1728595)) (node (lf 1675407239156768852) (lf 9002902895471056437256) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 972878685320454294) (lf 963849490866135056) (lf 15570108442) (lf 972878685320454294)) (node (lf 67624059232307) (lf 9371765731446508404766) (lf 67624059232307) (lf 67624059232307)) (node (lf 135804116164759) (lf 115459526115342) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727732002907) (lf 891803990382395404) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 1026919682631073957) (lf 6862900443329807499280) (lf 108863597101106) (lf 1026919682631073957)) (node (lf 1056817) (lf 7527055302971760164908) (lf 1056817) (lf 1056817)) (node (lf 6376087639) (lf 1157522971775352868) (lf 6376087639) (lf 6376087639)) (node (lf 3350935) (lf 127550328356878) (lf 3350935) (lf 3350935))) (node (node (lf 11879686309) (lf 7895963151853741735960) (lf 11879686309) (lf 11879686309)) (node (lf 128106595147973) (lf 8043744288718243676218) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 1108013062487457896) (lf 1908841) (lf 1908841)) (node (lf 3408175) (lf 801730896981164052) (lf 3408175) (lf 3408175)))) (node (node (node (lf 44531361882121) (lf 3309929) (lf 134150485868566) (lf 44531361882121)) (node (lf 65424633258023) (lf 7896125283639350624284) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327403610195) (lf 1098966828892192776) (lf 64327403610195) (lf 64327403610195)) (node (lf 9298262528114529304756) (lf 115454223958028) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 85837127663781805736280084) (lf 1134993975837745182) (lf 9224173767756588924964) (lf 85837127663781805736280084)) (node (lf 4094124085) (lf 7896134291938117009438) (lf 4094124085) (lf 4094124085)) (node (lf 14564384981) (lf 91270269943828) (lf 14564384981) (lf 14564384981)) (node (lf 1144052860663513306) (lf 945863679390810124) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 126456052433063) (lf 7600833256674315042832) (lf 9002902928456405270596) (lf 126456052433063)) (node (lf 2105505) (lf 9150566940944269787182) (lf 2105505) (lf 2105505)) (node (lf 14966972575) (lf 945847192018108454) (lf 14966972575) (lf 14966972575)) (node (lf 3440913) (lf 1098976173398310926) (lf 3440913) (lf 3440913))) (node (node (lf 1450033) (lf 8855337958876459368472) (lf 1450033) (lf 1450033)) (node (lf 7181295693) (lf 9298113886230101524552) (lf 7181295693) (lf 7181295693)) (node (lf 136905372803241) (lf 1044909887320064008) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359035) (lf 945853783786012692) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1243039678521868309) (lf 3252619) (lf 945847186716147738) (lf 1243039678521868309)) (node (lf 135801968418967) (lf 6420223629252828135454) (lf 135801968418967) (lf 135801968418967)) (node (lf 121510330785989) (lf 97867339808780) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204444672183) (lf 738672804676943884) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 86440483642843358226989070) (lf 981896874993221667) (lf 134151425392676) (lf 86440483642843358226989070)) (node (lf 12684992669) (lf 9372062969021915398174) (lf 12684992669) (lf 12684992669)) (node (lf 67626341195803) (lf 141303753916436) (lf 67626341195803) (lf 67626341195803)) (node (lf 9445872513900345000124) (lf 1126015363751493644) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 89464347790445215167578120) (lf 8043708236831480463376) (lf 9224317901636362715206) (lf 89464347790445215167578120)) (node (lf 1630279) (lf 8043744285419708792884) (lf 1630279) (lf 1630279)) (node (lf 1810641) (lf 1044942876494856260) (lf 1810641) (lf 1810641)) (node (lf 3162395) (lf 1098993765584617486) (lf 3162395) (lf 3162395))) (node (node (lf 11879686289) (lf 7822131141761518780444) (lf 11879686289) (lf 11879686289)) (node (lf 5436465223) (lf 9371909873022863589454) (lf 5436465223) (lf 5436465223)) (node (lf 16980418733) (lf 882780298318872584) (lf 16980418733) (lf 16980418733)) (node (lf 3162439) (lf 1126008766681628692) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 110512261177481) (lf 3162451) (lf 1044917583901573142) (lf 110512261177481)) (node (lf 1482805) (lf 7822203199355556839452) (lf 1482805) (lf 1482805)) (node (lf 5436416017) (lf 9372063002007264231514) (lf 5436416017) (lf 5436416017)) (node (lf 16846348531) (lf 7748380183268449107976) (lf 16846348531) (lf 16846348531))) (node (node (lf 117659959279767) (lf 3506557) (lf 1126007667169984538) (lf 117659959279767)) (node (lf 12416639157) (lf 6715425577628246376478) (lf 12416639157) (lf 12416639157)) (node (lf 65427317907479) (lf 10804740110) (lf 65427317907479) (lf 65427317907479)) (node (lf 113643749955257345633878072) (lf 747687700647411724) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 417827) (lf 6420169578360718196752) (lf 135251071254566) (lf 417827)) (node (lf 12819292319) (lf 9371846801737359360040) (lf 12819292319) (lf 12819292319)) (node (lf 6241755165) (lf 141301337702426) (lf 6241755165) (lf 6241755165)) (node (lf 2105585) (lf 137447140917262) (lf 2105585) (lf 2105585))) (node (node (lf 8560118009301034107016) (lf 6198817661073102192664) (lf 137454523727976) (lf 8560118009301034107016)) (node (lf 44535120453641) (lf 9298239977124063477814) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876165) (lf 17248698450) (lf 1876165) (lf 1876165)) (node (lf 3309863) (lf 90162369609748) (lf 3309863) (lf 3309863)))) (node (node (node (lf 43432789811215) (lf 3490145) (lf 8560172038198548529174) (lf 43432789811215)) (node (lf 134702859460773) (lf 9371765730346996776988) (lf 134702859460773) (lf 134702859460773)) (node (lf 185823505580115) (lf 88519813054472) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104664576213) (lf 127552476479496) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 50029859676187) (lf 981868287690563608) (lf 16375513114) (lf 50029859676187)) (node (lf 67623924949019) (lf 7822257243650597011486) (lf 67623924949019) (lf 67623924949019)) (node (lf 9076798002144061571270) (lf 2105358) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827243630651) (lf 1098969576328445964) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 1368103) (lf 8043492064049366286352) (lf 115460666966066) (lf 1368103)) (node (lf 1564849) (lf 9372026947921477763116) (lf 1564849) (lf 1564849)) (node (lf 6376054815) (lf 1157552658589745188) (lf 6376054815) (lf 6376054815)) (node (lf 3514795) (lf 945846087204503566) (lf 3514795) (lf 3514795))) (node (node (lf 1548461) (lf 7895990173451506008088) (lf 1548461) (lf 1548461)) (node (lf 128107668906183) (lf 9150566947541339553850) (lf 128107668906183) (lf 128107668906183)) (node (lf 66527500509225) (lf 16510099574) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162419) (lf 1044925280483049492) (lf 3162419) (lf 3162419)))) (node (node (node (lf 82209907429036952849072136) (lf 3408241) (lf 801730896981164058) (lf 82209907429036952849072136)) (node (lf 93694038668630720082395158) (lf 8855364982673246896156) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51132995624981) (lf 17247141900) (lf 51132995624981) (lf 51132995624981)) (node (lf 69827109511223) (lf 1744994316) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14765260957) (lf 981879282806915107) (lf 9002893903664964468772) (lf 14765260957)) (node (lf 4094074925) (lf 9371873817837565493278) (lf 4094074925) (lf 4094074925)) (node (lf 14564368585) (lf 141300398063636) (lf 14564368585) (lf 14564368585)) (node (lf 1144052310303523002) (lf 1107993268392067084) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 22542605918217) (lf 8043564121643404345360) (lf 9076743947946906239044) (lf 22542605918217)) (node (lf 1459212463857270853) (lf 9372080992216517935150) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 761945) (lf 1107976778603741222) (lf 761945) (lf 761945)) (node (lf 3178773) (lf 945863679390810126) (lf 3178773) (lf 3178773))) (node (node (lf 7583703087) (lf 9298239960631389061144) (lf 7583703087) (lf 7583703087)) (node (lf 181426532761676) (lf 9298239987019668127816) (lf 181426532761676) (lf 181426532761676)) (node (lf 9150666052579048063144) (lf 74768132980744) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3375425) (lf 1107983372787269652) (lf 3375425) (lf 3375425)))) (node (node (node (lf 30238650343447) (lf 3408249) (lf 1107976775717404698) (lf 30238650343447)) (node (lf 9076653869361651925158) (lf 7600815249972386922526) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 990910679573217476) (lf 115459526115340) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 135805995245751) (lf 891795194289242124) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 104464343359638) (lf 981902372551442467) (lf 7231925408891845099558) (lf 104464343359638)) (node (lf 1564735) (lf 7822203205952626606120) (lf 1564735) (lf 1564735)) (node (lf 8255135771) (lf 738672810918182934) (lf 8255135771) (lf 8255135771)) (node (lf 14093889002893308837950) (lf 1126027458379579404) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 101716168335525) (lf 9371873810140984098832) (lf 134153707094086) (lf 101716168335525)) (node (lf 179226167279687) (lf 8043618185729653817398) (lf 179226167279687) (lf 179226167279687)) (node (lf 2105561) (lf 1157559257807093828) (lf 2105561) (lf 2105561)) (node (lf 3293467) (lf 16375513102) (lf 3293467) (lf 3293467))) (node (node (lf 16174686353) (lf 9150296715071022415900) (lf 16174686353) (lf 16174686353)) (node (lf 6375989263) (lf 9298239990318203011150) (lf 6375989263) (lf 6375989263)) (node (lf 131956697825452) (lf 1098953083653881864) (lf 131956697825452) (lf 131956697825452)) (node (lf 3342663) (lf 15570108436) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 109962438246537) (lf 3293523) (lf 1125982378402201622) (lf 109962438246537)) (node (lf 64324987412517) (lf 6862999529118679597084) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948559) (lf 88519813898248) (lf 16174948559) (lf 16174948559)) (node (lf 16846315699) (lf 7748434226463977652232) (lf 16846315699) (lf 16846315699))) (node (node (lf 48929945329673) (lf 3473791) (lf 1098987168514752538) (lf 48929945329673)) (node (lf 12416622761) (lf 8043591150937750011934) (lf 12416622761) (lf 12416622761)) (node (lf 119311441748119) (lf 90168610816014) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445854497302812360920) (lf 945846087204503564) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10773132750418941878306) (lf 7600761199080276983824) (lf 7305793456577180106802) (lf 10773132750418941878306)) (node (lf 17114325151) (lf 9298086847040151207976) (lf 17114325151) (lf 17114325151)) (node (lf 16980353243) (lf 1318938) (lf 16980353243) (lf 16980353243)) (node (lf 3219847) (lf 10066509838) (lf 3219847) (lf 3219847))) (node (node (lf 1532079) (lf 7600770210677578252312) (lf 135256305746036) (lf 1532079)) (node (lf 57730333745221) (lf 8043681238323460374586) (lf 57730333745221) (lf 57730333745221)) (node (lf 15369543845) (lf 1108000967859552338) (lf 15369543845) (lf 15369543845)) (node (lf 3457321) (lf 108856348983316) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1216014783430656015) (lf 3195235) (lf 108861718052886) (lf 1216014783430656015)) (node (lf 1098979476296319140) (lf 7822257242551085383708) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 133605361361107) (lf 801729253485199368) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905641205973) (lf 134149546344456) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1270064574955225115) (lf 981870486713819164) (lf 1126034055449444378) (lf 1270064574955225115)) (node (lf 138001394393267) (lf 9150422816960100646942) (lf 138001394393267) (lf 138001394393267)) (node (lf 8120901719) (lf 137449758998542) (lf 8120901719) (lf 8120901719)) (node (lf 13946297033705294348346) (lf 891810587452260364) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1324087980348203042) (lf 9371657637358869921808) (lf 9003056040948131495986) (lf 1324087980348203042)) (node (lf 1548465) (lf 7600959373956556062766) (lf 1548465) (lf 1548465)) (node (lf 14967070935) (lf 1157559255659610148) (lf 14967070935) (lf 14967070935)) (node (lf 3326217) (lf 11140382734) (lf 3326217) (lf 3326217))) (node (node (lf 26941189316623) (lf 7896017195049270280216) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912455598217) (lf 9372026955618059157562) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803303) (lf 17249026170) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326259) (lf 1125990074983677972) (lf 3326259) (lf 3326259)))) (node (node (node (lf 114361021759633) (lf 3506545) (lf 1044925280483049498) (lf 114361021759633)) (node (lf 101717107957911) (lf 8855419025868775440412) (lf 101717107957911) (lf 101717107957911)) (node (lf 48933972254741) (lf 17247191052) (lf 48933972254741) (lf 48933972254741)) (node (lf 1684415537923153974) (lf 107756703088652) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1302559) (lf 981880382318559267) (lf 115459727441956) (lf 1302559)) (node (lf 8389107757) (lf 8043744273325080887326) (lf 8389107757) (lf 8389107757)) (node (lf 14564270233) (lf 141301337702420) (lf 14564270233) (lf 14564270233)) (node (lf 14020102025499227619420) (lf 13288128524) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 31338833174537) (lf 9371729694952907980816) (lf 9224416979728653418564) (lf 31338833174537)) (node (lf 117111747322053) (lf 7822257255745224917044) (lf 117111747322053) (lf 117111747322053)) (node (lf 1056849) (lf 11946696754) (lf 1056849) (lf 1056849)) (node (lf 3277079) (lf 1107993268392067086) (lf 3277079) (lf 3277079))) (node (node (lf 3288670225) (lf 6346391615862070296604) (lf 3288670225) (lf 3288670225)) (node (lf 5436448837) (lf 9372081006510169096264) (lf 5436448837) (lf 5436448837)) (node (lf 9150666052578913616040) (lf 891787497707782152) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3506497) (lf 13153894420) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1252030385236410391) (lf 3506553) (lf 945853783786012698) (lf 1252030385236410391)) (node (lf 9076653868811560468630) (lf 8855193846986918133790) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269854716100) (lf 141302814277644) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 9372063017957968363734) (lf 1098960780235292684) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 999903581619609750) (lf 1144034160575987747) (lf 9224173768856100552742) (lf 999903581619609750)) (node (lf 8523341883) (lf 7379517376979811090472) (lf 8523341883) (lf 8523341883)) (node (lf 122060556427474) (lf 1157552657650221078) (lf 122060556427474) (lf 122060556427474)) (node (lf 1153061709118619838) (lf 1108019656671526924) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 101716168335497) (lf 9298140877041540218896) (lf 9224471024023693590598) (lf 101716168335497)) (node (lf 127008023060679) (lf 9298086854736732602422) (lf 127008023060679) (lf 127008023060679)) (node (lf 9445732885817342951584) (lf 945864784204152902) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3490077) (lf 1126035154961088526) (lf 3490077) (lf 3490077))) (node (node (lf 1378131176279400482) (lf 6862945485923151052828) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 13960339654) (lf 9298239993616737894484) (lf 13960339654) (lf 13960339654)) (node (lf 1657395039200673872) (lf 738665108095582216) (lf 1657395039200673872) (lf 1657395039200673872)) (node (lf 3457353) (lf 16375513108) (lf 3457353) (lf 3457353)))))))
set_option maxRecDepth 524288 in
private def p34334 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd241a1859904762d743148d632447488c69f5299a5260d241a18621042a084494c859904854a6638b8713033a17d2949c7110e2e2e6438a8b9b0b622dec3899299253617d42f9929f06be4a4a952c87b11254a4e3898711173a1c545cd8b870c4e4a4a94fc7110e2e2e6438a8b9b0b662c241a48343253e4a8e0938242a5374a64388871517361c4c5ce85770ae2165c23a8b870c4e367494d8d76a5431ce43b6529f8e221c545cd8713173a2d743148d9d0aee15c423a8d77170e4a6e22d8ceaa5331c4438b8b990e2a2e6c2d88b7b0b662c242d787130af615dc2ca85f525360f1494e861525314a7638a8713069a0d242c586490b56049c0c752998aee15c423b87110e2a2e6c38b8b990b662c24389834906864a64328529b8e2e1c4c2ca85f30bea1c445cc8715173616c45bd85b316120d241a1835f0c8e194430a9299824e08e2677ccef0d1a338a3f2c5830fca4a5e441883ca52b16642fa4a3781ba28da949cd25190e1c442b88343069e036c51b80c519d54a461a1833b0e3e0b2a911c21d19d5476e2ce861523b5207621c87258002207442987248e77220c39d47998f32488c1bb528f895a0e22946c22902494a2e388854d0afd148629080daa5130c4407e52878b9e1a92507d28705aa0b44507528794160b7c5234301897e1c3414483010cb20cc434a926b0fb54a1619d856901f94a0e08680d8a5032b1427f527f807200dc4cc527d8c22162a93cc4d708f11a1e2a092790d0d49ee1af852307d549e628d851d06d949de4cf803513692cfe3ec83308d0f1074343857e958b110c222861d0a052a2e5628039006e2a2a562cac5006a2cfa931d263066149d60938196a4e7183c3404687875a0ff2341c6830b121a1a7e3c24d1f8d49c630d8212a4df1ce441d526d828209d2935c73310f149a63ec926791221e92294c10d0a52036a412c891104920de39b88370ac1499616f88138a2a06b41f287a91072204a141c2830cb60cc491f92638fae226e44e889a8ebb22143ae526189e6439292fc8910f85497626e86a28ee721bc3b9525b8b220daa92cc2c504ca495e30f8214a4ab174c3524c6583da0ba40938c6398ca318c1a85253821e490c2bb8350a4a3185c2c5524f824e0ba411d524d8b1a162a925c2e903da0d42055c10f015503de08580f6a4930d7c1e552478216043c4cb52458c3e162a058c10f09be02c2921c10f01612026085831101ed1e4e4048792a4831dbc40d44838916120c2b047cf913a1f3a37bc7090a721bda91fc7090ded48f6198885b10ba1f7291dc89110ad221e4378886a47316742c552378c36162a91ad1cd027520fe41f8582a4671e543afc8530ebd48c62bd834f069a017a8fdc61923f548be41687f4a45b1c843b9522b87da4762397c72f0fd948a63978798a44f1e64912c37924471cbc3fb4747910a1d1a3ddc4ad012d1c9e3dd872724431c94000521f8ae215a427f521d891a486e1bc843924331fc4404c88510311dbe43788088e3f1c4c388876f0da61b3c2c385890c22185c30e861f0e3d485e1ae91ed8fca1c6c38cc71900011c7e155871e972704548f64b8f88f22e1a5c1c1990be9207e2b484008e3f04dc19d834904ee045438a8d611b2e36d46dc824f04061ee43de871f0e5621b440f8b83171e12042468d89070e0ebc8dd8dab0d1a2e4a5c7cd971b721c5c38a87130aee15a433084350d1a189c6d58b8f0baa0ebc25b4b839b2e36d438a87110aee15c423a8d7508b210d45c18655170d4856397878ea427187c908c2c90da1483e8e88816a3f31c5c38991f8a38f00048e381248eaf220c3ab476f8ae215a43b784fe81830314060520d849e1234682520b8c52189c100920996b210da903c82d103d210e42185828c5b18b4902c583086e210e421920390a620728fcc1b50be947362c18793110a20fa682c43904062d6640f882d0f791dbe09b87130e22187436882ab05921dbc2c591fb1ac22d648e691f9049e34128fcc11523f204542cc858d1a7636ac900c15902792d6609b833b069209dc2bd8577068636e46c485950b2e16642c6824f1b6a08ec6ba83c51a7636ac10f839116b147fe08a824f23bf160c8ef8202a3fb0fb41c451fb8e2a1c441a4833b0cfe1a042578274a3f31e4c38f87b904051dbe30e87130e221dbc36851f7833a04d28fac0c500e547ce8d887b8a3e3067409841ff83fe1ee438f8793027934161268d04a3df11cc32351ed849e080a8f5c8430b0547a63db91e791061e1a8f2c7150e260d241a182390c91478e10f82008edf161415584e30e2e1c4c69091e307ba339c2fa81a31906031406080330ede1d064418740a36746cc40451e38b0a478638b87130be5477e42191dd90a61eea390c86f0e41476e38a8713046a19228ecd1b907b5202e416880a8e470f64404872323af1c8400051b9a37220228ead1bd100d474e1ec835d100a474644187e4a39f1c5438884ab0cfd47362bd8569095a10041c4413f827e47068e08792a397160c42287298e561ca400051c98002471e3c388830e3147161bc91c38fe2470638f871d8e3a00028dfc83f237b22143f851bb9a4213cc6cb51b98e4621064208582a36f19fc13784b8a36b12b422451b390de21028d8c8850f2546be08a813ea35b16a434051ab822e07fa8d4c415234f07842da8604a34b0d341a48141031d) (ReplayFast.packedGroup 6 0x1c5460c8765259627641478713183618a443b874d020a1c1c2bb834f06921a5c1d2806b0166300400180ef01e226145cc8b5500b12e6638b87110826105c0958bd906be4ad25aac7170e22076c0ea8b3703362d52078c013002a2c5a077c34f06921c4438b871518321d9496589d90aee0e94057828f0e26306c314870710ee1a4c3ec878305c204142bd834d018a0124605808901162bb408e830301de0cc402387fa809320c43c187130e221c5c60d8519020a1c5460c87070af60d3c1a68659023a021c57685370ac203c402487fb80be26121d2c7110e2a1c5c60c828f0e26306c314870710ee1a4c34b87652596276410b8c5719d61c4c38a864b069e0d242bb80b30006194c41887fb0e221c5c60d8519020a3064383856917320d4c2cd847319be4b341af8bd9162e004c4c284170ac20e94244836f096e302a966c7110e2e04ac1b48027002a26125ccc59517314b2e1478105099a019405152c9820e146403292ac99df33bc67552c78e2a1c442d4826d0c361a023cfc85d0f3d48ee083923aa4e71c543889272a58b1c5438984730c26191a3b3c87b0ecd4b0e3ed8330a583314404d8ceaa57f16442ea5269a4d20cc295ec107014e016495dc76710f61d3a95cc4f718251f1e44e87c6a56f0d3c1a48577015d4ad62bd857107d54ace43f92b190721daa957c1d70c0d358e2da8d62a55b0b84069478f8c521e3a8d9c28f0d2d2c5e38b8711162e16c48d94b178e2e1c4458b8bd8a5570d341a49274a5531c5c389858d0be94a9e2b092a58ece21ec41947358e6a1d4294fc855253b22743c0529ba54a209a91dc0a7171e034a8f2c7b910db22144364d2f8226045c69751c98e2a1c441a4833b04ea09dc30785a7096a19fa0ffc11503fd46fe08991c9024546ce2db8b2a962f16cc58b4d638012312a6a5c7170e2a17743888c1913b22cac5ec85b70016312a5f2c349068608e25f1c3c306d12f861ae929902451ce639c8754978f18542c5437186e22e6e8df858297331c5438985770ae21924325861308ed2d9691d87a491e308bc92f8764907b164c38b87150b4a05ec2eb471b907a160a1abc58323660f5a095cb9116ca085c38987170bf2068c38888f10e2a2f945f38be30af615dc2b8812b0c4e2f845cc91e10b0a161c2c6859708ea1c6c34685b1178e0f148e78d7906ae350238dcd370e3635c25ccc7130e2e06d42fc412b96ca1c4c38b85f90e2223c438a8be517c62e6409585f296cb1c4c38b85f90e2223c438a8be517ce2f8c5b28b910c5206d45ccc7130e2e17e40d18d3f23c216342cb8dad1aee16c42d98359253204825c8c7170e2616542f94b8f8ef222443b24b878e6a216a577c6250485177e38b87151b5a34fc0c585dd8bbe16142ee4859823a01dc14387170e2a1c4c38887070ae20d3c1a188590c4a2e1c5788aed15de16c439580dd13f52e1e03a8569069e0cec07f4add8d2e0ea4550c87d0ca321743ff464b8ca2161c325485980ea047403b8b870ad20d3c19d885901fe0e2c38b87150e261c441a4834315e22bb45778add0b62189c0348c511b5a2a842c685df0316090a5c3c7170e2215a41a7833b082a03fc57648598aee15c423f87170e2215ec2b4834f069a0cec42c80ff15da078c02f893e90b30d4c2b4834f067603fc38b87150e221c1c5768aef0b620ea430387fd10f621625bdc3a906a611fa5aec7390f412c260c58130946f184c2c5496586be11fa472c37706b61cbe8e887ee823b1c4438a8b9b0e262e742bb85711ac604742cb858d0b2a36b4313847f170d0476388871517361c5c38985770ae217cc08e872f098a13245c38b7b06be11da3f5c1e30832181a3c7c2db0dcd1cbe08e87110ae20d3c1a1872f146e358c388871517361c5c5cc8713173a1c1c2bb834f0692146417086e70e56223c1958293052a1cc458489cb10ae02cc3038019082a2dea397c7110e2a2e6c3898b9d0aee15c43128627171d1cae17085190d2e1b9c2adc877087b2244447411d8e2e1c4c6b187110e2a2e6c5cc8b9d0e0e15c41a78343023a2c2414981e10e5e10f434b887710f21cc4399888f10b2181c2ac86e705c228da21ec55b02321c5c38985f30bea1c4438a8b9b0aee15c425f84c509922e445c38b7b087a0d7c23f91e5033a08522adc72f0e221c5c5cc811d1612078438a8b9b0526358c3838577069e0d2439586970ab6133430389cb10b202cc39980030f3a05ca397c7130e221c545cd8b9d06920d0c312862916ba47e4121472b8e221c5c5cc81e10e2a2e6c1498d630e0e15ec1a7834d10f221f4399873510b21e7c30381730832000c03189648e371c6c1ae435786ae1c6e3f692150249047638b87130be60f742fa81a31ac61c44472871502a21e3c30986470c92162c2258473042e049c39785a51a7604743c3878d0e361cac3c887eb06ba04f46a5472f9a6e35c4397811ca5331e34911c82d0fd51e3e38887170e2617d41a4834324464a8c5ae472f8f1e1cbc1ae529389c6120422452238e221c545cd8713173a18a46da4d638e221c545cd871717321c4c2bd85770b5e16cc2d88b0916f64a4c6b185950c2617d42f98647253a0d7c1e24d63a5321c4438a8b9b0e262e7438b8b990b662c241a4929b0bea493c5ae86291ac647e4388871517361c4c5ce8b5d0c52488a94dd2990e221c545cd8713173a)) (q (ReplayFast.packedGroup 6 0x18c4c2871318360b8428c81050e0e15dc2b48625258a1b9c4478731106221dc34986530976302c248849718f2311c02785608093011c03a87130e221c5c60d82e10a321c5460c87070af615dc2b8856906920cec00184c5180201243e189d9099a0a5406780ef0c4a0344095927b07d62f6423988590dce1cac4478b170e6221dc3498653097609f46058143092212641c38d8081a3041438987110e2e306c28c82e1000613146008049097e1e0c06840ef820a1c4c3888717183614641708003098a300402484bf01a203bc3d2812a81df1c4c3888717183614641708003098a300402487c313b21c5460c84cd052a033c2bb857100ca2dc41a4834308fe090c08284bf01a215ec1a7834d06be03ba25fc7110e2e000c2628c010f8627643898c1b0a320b8402487151832133414a80cf00ca2dc402387070aee15c42b4834906861dfc39b8897097e189423f823d0ab604ac1af8bd910b21b9410286a70ef1156e38987110e2e306c28c82e10006131460080490f86276438a8c19099a0a5406785770ae212fc312806516e20d241a1824308fe167c1ee91e0897f1dfc39b88970e221c5c25f40cf820a033a024c04700ea1c5c38885770ad20d3c1a4833b01f62bb405a80b7177e012460944c5808e01d438987110e2e306c17085190e2a306438385770ae215a41a783490676189c26287d901f62bb405b8c130a0613fc353842f0dc6224c399882708d2019c2ad47d98e221c5438b8c190e26306c023807505c214642bb834f0692156c2628105052a019c067c0a7171e033a3e1c04700ea4ada024c0490ab702bc4ec40498e221c5c19d8569008e01d41a780fb15da1c4c60d871518321c1c2bb8571099a0a5403c80771816047421d84bb0a02194c33e86770d4e162c02486250c5211d45b8859f040a2f92024c2e10a321b8c2ad8692808f1c4c388871718360b8428c871518321c1c1a48343008e1cc444780490f1e1b9c5778b7080931c4c38b85990be61c5c388871318361c5460c82e1008e1cc444785190e0e1b9c3138c010c4a01242bb857112c91e9638b87110f0715ec1a7834d004e1fea1d2c59f06d903c62cf836a809304640238731111e1f0c38987110e2e306c17085190e2a30643838049074a03c45b88629051e1b8c11681fb0d4e1c4c3888717183615c42b4834306760b2c3bccbbf0d66140c60943a58e2e1c4438a8c19162e177463f80c51a3903c608c80470e621e943888717024e2cdc38987110e2e306c170857b069e0d3402f8985004a076c0d34049809215ec1a6834f0e221c5c3898c1b0a32041402387310ef24ab438a8c1905c21f0c08c80f116e203be3fd87170e22010c01280ef166d03c6314828f045d03be093801e8093011c39887110e2e1e0c31280ef074a1c4438b857b069a0d3c03189850e26306c28c8105008e1cc43bc87830c4a03bc9568027025603c4600857700924922077c7170e2203c4600857b069a0d3c0318985101e1c4c60d85190aee15c4077847f06a60d7c095802708260f923c1c7170e22011c398888f097f1c4c60d82e10a321c1c37340ef8e221c5c1a783490aee02cc4ec806516e215ec1a68063130a2f646a580ef024e009459b43a597b21c4438b857b069a0d3c03189850aee0d240598c33000e2762078c7110e2e223c3898c1b05c2146438a8c190e0e189c37340ef8e221c5c2bd834d069e018c4c28577069230b400380b313b1012641e87110e2e15ec1a6834f00c6261402387310ef21c4c60d82e10a3204142b8856900920d7c095802701a231b438f8c8f0a064ae2024c593107a1c4438b857b069a0d3c0318985008e1cc444787131836146438a8c190e0e15dc1e385a30bae01240128b37024e1e3c5b840498aee15c41a7834918b602cc23b847f095a476c8e48094808f1c4c388871718360b84082871518321c1c2bd85770ae20d3c1a6876510ee011c5b8804913b2133414a80a50146000c033806318022614002800716562f640788119024e2cdc01283a5079603bc23f43a583b60d4c1af812b0826204a078c707069a0d241a18243032e03be31285af0d2d01262bb834f069202bc43b87110e2a1c5c60c87070af60d3c1a680ef181612fc1d2898500c603c40098015165617741498c7f19c61a540628048874b1c4438a8717183203bc605878305260e9459547838e221c5c0778c0b0fb2041438987110e2e306c170870716aa0cc441883a5069e0d242bb80b30086007c38887150e2e306425f87131836146408287070af615a43c18aed0a6e1584209840f02562fe495a83b107f91e0e38b87110ad20d3c043811d05f24a245df43a5869e0d242bb80b30e221c5438b8c19097e20c43898c1b0a320414383801917b2105c2b08537250a2bb2077c7110e2e1f643898c1b05c2041438a8c190e0e02240458aed023a0a2418183310e221c5c2bd834f069a2d543fd40478fb21e0c3b287130e221c5c60d82e1020a1c5460c87070af60d3c1a6828f259627640778555097e13246058bd9256e02240458aed023a0c0c198805f130a0e9438b87110aee0d2419281df008e2cac07a801915da022492143a58e221c5c38a8c1901de13245ec84bf181615543b292cb13b20a3c3ec87830e26306c17081050e0e316c044808b15da0474181833101ea077c0258b2b003230b2077c7110e2e) (ReplayFast.packedGroup 6 0x1c441a7857106920d0c06e824314da01945ba40138e261c4438a8c1d0026104400980ed009e0f0c26287110e2648c44c480030c0e21843f187a110b6217443e8715183a1c1c2ef8b2d0032062c4ed84cd08ca1a5a303c0470e0e181a2efc171026e03fa262c7130e22011c1a7857b069a1312027c01301da011c38987110e0e0d3c2bd834d009e1814262c4190913017c4c4404f802600546d680ed00061c4c3888715183a0d241a1885b10c221743f187a1009e276c00c8b2d052605cc08c812b99c6090c1148b74809f1da443e8c231b0a1c4c3888715183a1c1c2bb8569052a133434a80a50ca6126403a804e81db011c389871103c2078c59680171311004e00180150e261c4438a8c1d008e1c1c5ef8415099203b44ed812b1b5a338c24183a9100220e442f86052352078c59680131311120e00a87130e2215dc2b8835308ce120a095c7110e2603b44ed87150e2e17740c18013131203fe2bd8569069a0cec09540ed81da01d438987110e2a30745ef84c9008e105400187170e0e041c14a80a50ed61db441c87e310fe200c34b83a906a603fc2ee818b08cb005438987110e2a30742bb857106920d0c121847f16ea18ac60140ff8e261c4438a8c1d0e0e0a545ef84c9000603b403a8107014a011c20a876d0fc620ec1a78569067603fc2b0846501fa2bc2232ccb301d2347207fc0470e261c445ef841500061c5460e84c900ea041c14a80a50eda1f8c40183a906a61c1c3b5883910fe1a5c00a85770ae2118424140ed8e261c445ef8003002a0d3c2b4833b01fe2bc495b89db08ca36b465980ed19fd11963888713256e276c5ef80030e2e1c542ee818b09121c4c3888715183a0a5400a80470e0e15dc2b883490686090c5ba8465129633ac1a98069090512263888713256e276c2b4833b069e03fc5788bdf000600542ef8cf901da3282232c7130e2215a419d834f01fe2bc41148cc3192603b607681030e261c4438a8c1d0992011c2d88415002a1c1c2bb85710ad20a5403c8c0d097a194c34a887910fa21fc43d885d107220cc3ff876b0ac20ea4053846506a6120e23f8c028257100c0e687130e222ff45ab8039196d036641c875280c7078c20c8054809f12f46064015868600543898711069e15c42b4833b01ba29b4954819d01fa2f14262812b1a4100561a785710686036400a857b0aee223c388871314da1c5460e804717be16c439840158e221c4c53681050c4a1c5460e80470e0e0d3c2bb834906a61f0c00a8bdf082a16c42648ce31b26013c001894b07520c8c195828905260a543fc88010ffa2e7459689db113a20e443d8013015e1e0443f874f131201d404580870d1e01646068af1018a1224079404f808e1c4c3888715183a16c41a7857b0aee0d341a480b31896276c003806313110056388871314da15ec2bb8015009e0f2200ac7130e221c5460e801508230a4c14a8b2d0032276a00ac3b100061f0c31287130e221c5460e80470e0e15dc2b4801513b6133420885b3165a005c4c481e30832120c3498653096e30343488be706be300c0338cdf12ca336a348c1050a2e009c02c87550ea21f8c42e883b0ed2158424b80a48907011c20c81e30e261c4438a8c1d099a041443c887f10f620e43a7876b00b2029c013806717ce0d7c60144118e261c4438a8c1d002a276c26683b100061f0c0828625008e1c1c2bb856919c6364c34b806710f221fc601887b10720d7c419876b17ce0294208851700ea120c25c8c0c802b0ec400187c3020a165431287130e221c5460e80470e0e005400c8989165a078c20c85b31b2636144b28db10d22183c43c864710f60d7c3a78be7004e01624b2c7130e2215dc2b48653091a12dc606494b882a16c42648adc911f013c1e248598c1e163c413c5a10b1517262e4858a9027358c5ef47a58a324ab43d286e6901f12b404847fb8e2e1c4c2fc47d987620da23e1c59b25891e9644b877f90721dfa3c1c7170e2a168c2eb47798c1e162a39bc59b0b151cce3998a65149202ec4fd473382562b0c05b8bba8e6331fc68e80c519c5156e38987110da5131638987110ae215a428184ff0c3a1b42027c04f097f1c5c38980ef8b2a17d2067d23d0c0d013e1a7857b069a017c2b8834301b6011c38a87130e2215a41a4819d080203bc0da8b910b2a0fac06792c5031e13fc36984c5009e156c25f8a6b0b6628222adc0470e2a1c444c385b3129513161d8801e897f15c42b484ff069e4a14388804f028604ac62f8c99008a30e20a1c0470e2a1c445e185b3161d04ae05c80b515d1033e2d18385075e033a077c5690af6066c200834d069216ac1c2814b019e0ec41d781b5032d034615b8d04819f15ec2b883eb1721013e2b4857109fa15ec1a6834f00be1c4463f8c4b1966364c6d9804509e22602023c7170e2215c41a78343008e0374534404987620072023c7110e2e15ec1a7834d06920d0c19d804700ea01240319253130a2764027812b004e30b404d8c56809f1c4438a871718320d3419d83430692011c03a804924a627642bd834f00c626143898c1b009e033c313862918022dc493d8bd91a96001c616802525462cda067c04f0e221c5c1a6833b06860d2402380750092494c96089d8809f15ec2b883eb0b2e1c4438a871718320d3419d83430692011c03a804924a6276414a84cd069e))) (q (q (ReplayFast.packedGroup 6 0x15c4281844706c604a208ec11d0af615a41fd86a71296161c2b8850312ca111c2248363090204a65d58587026e04541bc87f10fea221441688070f2e27ec4b48151025204f4535c2450421259609b8b2714d5252e5d48965129636fc027c7130e22013a4a5cb9d2521223e447895312952ea64b28b9d01b604dc8fd8d9709e215c42b486a709fa15ec1fd8ba912962eae58e8cb697531a9c1a1833b05952e764b280db246d252e3898711129525964b2811d8e3e36fc09b833b069209dc94885710e3e15a4281811d173335841278db892cb259406d8add8c42162a4b2cadd0e3e15a42b885010aee12dc6df8b2712c92b769488b5701b6162c30a85690ae214042bb84b70e2a36fc56e8db91b562c3c6da868d18092e3e8de87b896f3470c1ba4b7589320de2094c34d069204a40c743638af615dc1b183c496e3186c8db868096af1c4c3889212952b2a5401b895a96ab2b5c01a897696731c543898bdb0d562f4259bc68d0cc125a638b8969166e16dc2d98bc8966f1c5c38a8bf50b6a2f2a59ac3790cc21fcc438c85310e1049608981249113214c4444b2b89fe1b3a593cb0f1b7125a638b871512d12c761fa8d88962f15a42bd84031b7e36245878a6987ea29a2587cd89091a365a578c11704051e1e2c192970f0d2bbe0898be095db085c3244add89e213dc68b49578e2a1c440238c170b662c9a08ec95712a61c4c08e89570d5a2e52536c7170e26011c60886ad176929ae6aa8d972376045440e4a698e261c445f68bef0d562faa4b2c7130e2225944a98bb30d562ec2532cd97091e340a524c4f3243928268d887e693f734744edc5e109ee0f6a4b2c7130e2225945d749d99aaa35841268d02931348943df498784d6025a4c2c65723bd1ac635886b70025210e421843892db473409e496996362c742d88b1092cb301c3568c08908f211c2c149578e2604745bb86ab16f1254e35c86b30025252e4478bf30d5a2fc2447c7130e222e9c5d586ab1751216e69084f71b7d036e38885890e26036c368819d10b521f64a9896d007624ca1a7c1152469036e2b885690a060d3c942834d0af6017c19d80db196e0fd46908dbf1b1213dc2d581cd10f321e449b803b12ad21e601b80391521036e2b4857b080215c4281834f250a0d0c06d834d00be1c4c3888d21190632dc6df84f717e229545f9896f15a21ab40128035174e2cd40cc8b4290b7161438b87130be91d2654589688e43038402080010e421d22409c10500ce0a440534643800e076c01292bc8c6f18dc321858a90071c3c8d347ff83de017a3fdc5430e091fe62a484b680c310b40fb80608f87108c28e857e8c0b1c3c30247a18856017a3ccc1d70c051e0632285250ddd1db638982a30c7a1a823b5c61b08911da617086e48eab16342a8831f0e0a1c0c3a9c617104d1d462c88be28e63022c14d84108d23165c1b4468f8b2e0db2303c4d10a8e10742bf45df820a0b7401280d2898b087c1148fcc8913000491680bc89070a5426684658ac24a94051441189aa02ba027c6170da1005e3cc813c802b165c1b540138e261c4438a8c1d008e0d341a48013009e005c00a80ff196616c42d98bdf165a04ae1d8819681ff1c5c38a85a301db0ebc95f40198b4e03fa00ac015002e32ec0278464802f013c009801700320eec1d780150e261c441a785770ae20d241a182430166119423f8b7513b610446754019802e013c00980150e261c4438a8c1d008e15dc2b8834d06920d0c121812b16ea16cc5968197031e0ec400c80ed08fe276c208c0691805005e02787130e221c5460e804717be16c400b8411025700546d68d370e261c441a483430255104602387130e222f7c20a8715183a1324009836f0b620e9c400883910fe013c00a87170e0e0d241a185a30baa1644121846523662dd200bc7130e222f7c1a7857b069a000c0308989008a005a06ec59923f1013e3898711069e15ec1a684890026005438987110e2a3074023834f0aee15c41a1804f01ba29b424183b1077611fc2088c031b5a33ac643806b0b6600945ba8b2d024e2ce2241c7130e220d0c2b8834f009e0374536804700861c5460e8bdf003e16c40c5873088231c4c3888715183a00542bb857108fe300c208834906861174241862b1ada35c45ba868d047a35e431085a7239d10466758cd719de11642d38cdf01ff18648e740178e221c4c1a783490aee02cc4ed80150e2a30740238007002e31442418c32809f1c44389834f069215dc05989db0232004c00a80470ae20d0c06e841114da019c0328c0316ea11fc2cf804f004a009c59c8be7024e0d7c59687831025013e1a987130e221c5460e804706920cec6168017000a2f7c596835f18ca1fea009c7130e220d3c2bd8577069a0d240098061131202cc4ed8411009e131407f83c8898b1c44389857b069a0d3c009806113121c5460e804717be16c42628cb31896011463f44c58e221c4c2bd834d069e004c030898901ff20f407f441198ae30cc0228c92802f133420c81e3021216c4003805907521d543f1880280271c4438980470e2a307400985b117be16cc5968017131210440bc80fe8823011c38887130e2a307400985b117be16cc596801913b616bc1a68349031e013c076c0150e261c4438a8c1d06920d0c6778ceb048633349638b75043e334a027c0150e26) (ReplayFast.packedGroup 6 0x134c3504c0989c610e2602c5910b15300e10f91aa98030e2c225836a97fb19842db813c97f30e441bb4bf58cc2197438483051143228437a4bf3848a2fc60a8814c97df13cc21b845d1fb52fb6346863297d722742c14be786ee2f9690c843497c7026c5f0c0830ebe48825efc72917b71ef48d54bd980d210d25e8c22123552f2e361858a9793161c09a4bc58b3e04d25e1c52b05e64a0a018c04500612efe1fa91c497770e2c1bb4bb387260dda4a5c94b07092ec622c845d1f612ebe86b845b1f752eae0b48120975309140a74b9d82a204825b8c48123f92d9e2798385070e0fb424083db24822192595d2070f192c9e1c58358963b11741108b17886a2c3e5ac91aa8dd7184437586d49107116c4414a69808a475c3a2803094cb46ac8f4812493f7187c13582148e6f184439b498590da19824b4c4590869228641b88a092cb094459b494b87da0f5a44ed207086922461eb838b07ba0da2447c71d110b46f41bb4883886a483c1ae487b8c2248e2437c21702492196279843890c70fd41bc485d8c06216e5c3883085070c141414643882e190a241c10709051e9608287a48e571c2c3954853822e482a425c11524191d563888754909349fc93b4813898e204a3ccc70f0f311da638587688f1f1c343c748458e1e4aba41cc715250d20b614f924a902b0a6493647e38e2a495234bc70d0d2d1a56386869481a7041406946f38e121bca37ac7090de9014e08480528d271c3434946e18e161b82090c1130241048e0898122823f044c08f40598212016202ac10900a9180638786008bff1c3c2ff40a7820e029a051c1070145028608380a0814b041c05246e38e161b8a373c70b0dcd1b7e38586de8dcb1c2c37246038e1e180a3d5c7e30f55200641c88148fab20e4400478590721e12000c7d500011efe3ea87be8ec31f543b0475b8faa1d6a39fc7d50e7d1dde41687769023217440847b390ba1eca3d3c85d0f4d1ff643d87fc8f9721ec3e547d191221f4241ec85310c91dd642987748eb3214c3ac474590de1d1241dc88510951cf6442873c906b220c4314833910621222c1c8450b05158641d8560906320d42b0482f906615823efc8310ac11f76417856086631f7c198472d8fba0cc2000c72d000103ce08180f280af042402b4807822e478a100c117040104f608a813c8277045409d40f5820603d2401c41510051fee38887fa8f031c4c3c047ff8e2a49723fac1110ffd1e8608887a08823043c20840638212018a3f5c70f0fd51fc6089928c8a43043429047e182164a22211c42324f51f6e14f924e80bb044402e405b8222016a02fc11100bd035e08680d681ab043406a40fb821603ea306c7170c1902ce08780b2815b043c05640af821e02ba352c7150d491c1638887048d471c5435146a18e2a1a8234fc7150d3d03e608580f881fb042c07e47038e221c0a380c7110e011bfe38886fe8dfb1c4437e46ef8e261bba030c11100c11cc608787308faf0bbc29447ad82e21e7619887db0ee321ec3ce471f8db21b5235ac3310ac249bc3f046b18fae0cc22b3c3310fc61f82202c11524010ffe24686b4823b10142b383fe81a3140c223404f81a2013c06d811d0baf187492641298c42493208ec57b0ad20fec0948cb7163a36fc08e85710a0504a62b885690a06013c06d80d10c42162c2c8858f0aee15c40944363913a1eb2094c47f088d034638987110ae215a406881290c2e2caa094c71f1b1103460688d88802f045400b40d19b7e036c02780d10252175c139883d24e615c42b484fd0af6100c1b18343069208ec6b08d97196e36d469d84f107ea087c5b345d78ae215a427e8dbf0aee15a425c857b080632dc5328a68825336fc0688129009d080e08b8245040504a62f08d551b2e045427881290902210a094c11501b61c5c38a87110cfe1a0c2c382450bae05444b6411d86860cec165888e81a315c42b484fd0aee12dc0948db8809f3624358811d0e2a1c4406d86190cfe12bc240871301a2013c36782ab09c6340c6908cb7163a03841bc80c30fe222143b840d1823a036c35880d10c321c543888681048a36fc6b08cb7022e178458e91df2372254c1ed40d1823a03449638d548d63047406880db0e2a1c4c38885770ad20d8c3588617009e1b3c340867f0556138c1228481097209cc6a38d51022e3412358c7f5023a0d8c6df8d97196e1ac42408b1d0d6b13c490d46b19ac2365c08b8dbf0e2a1c44341824504e61ad453289530d62210a3fac0d11aa91ad66df8d611b2e299408b8d0523be1ad4357801286c7036c38a87110aee15a45b8411d823a15ec2b483fb01b61c541a483431b5636fc6dc8b571ac21c7c30e858b196e2c7406e85951a7636d411d868d06c51c7e6dc8b0f1b2e32dc58e91bb2435047608e8d61022e36e435387150e2215c42b483430676178428182cb1a42216c15b8bbb130a2eda1b1c21f16d104761b1862101a2355435385770ae215a438f821504d612f408e471f8c42036c2bb85710ad2140c22484bd04d6067c0a743638aee15a425b8db90d4e15c42b484fd02532c5c65b40d181a21c7c6df411d8a061122068cd890d4e252c2c38137022a036c38a8711023a1a0433f8245090204a48fd8d971ac2216c0688d20825315dc4a585870e2a1c4406d811d0cfe15a4340826f097212042bd83fb0d4e)) (q (ReplayFast.packedGroup 6 0x254c4ab43618e2e1c4c2bd85710bf217d41b083ea9273067c00949358e2e1c54389893512a61aac5de8bc10b662c3249ac71314da24d42d98b250d5a2c2a49ac7150e2630543568bb6925b10fc6ba85e1126a1a9c38a87110ae215a4496868d17ba140c59c492d81ba3504089858324460d641f18c8a887f165c00987170e2610fc2fa8199125910fe2cb86a70026036c38b87130ae215a42c585f5033224e427e843f06d524d649d85e1126a044c420871b0ede474449e893f1aee165c8f083dd07b124fe64383588dbb1b742fc493d89ee3492496c9530e261c44496493b8b2a1a9c00980db0e261c442b88569097e162c0cc861309fa24e44a9892c92731c4c3888b9f17aa1ab45e9493581ba34fa496cba30d562e82429cbe506f11e661228c028cbb1a3432e4783a5320492383c435043e2c3a36ec1a302411b0600987170e261c442fc85f30332161c368455b80261c5c38987110d9e156c2c38b82808f222436040138026036c38b87130af615c406e858b0b2e16541f585f90346320c6ba8d3b1b6a0f8c02381210f1a488c673835c8db70f8c44146778fca0d6a300c5990b15011e0278151245a011a2ffc43d0fbd15de6b185bc87ef13c421c43f1832e0ec420083848677271c03c8aaa808f1e0c6d54013984a013c06d87150e221c1c2b88569067609140a78d5507e2186c30f86151b7236fc6da82490bc2188427e8d9709e2094c1fb804700262d4c60b81d70db61a342b388610c010fde1248657060a045438b87150e261c1c5a78c15181e04e40eb86db0ace21843cc8601082a48f21f8cd55048a1c543888b9913b212d4341433b809e1c5c38a85710ad20cec32980190c2e186c3078d971b7e13f46b08db509e2045c1fb85770bfe0c2433b86ad07e234146078535083248e491f46778612194c38b8713172a304433b8419180e1e6429a8855113648fa2ffc7150e22004c60b86290c4e48248d54577809e0cec00c8d970c2e36fc27885710ad213f43888577246226022bbc04f067600646cb86171b7e13c42bb861b1ac2183c6da85710ad213f438a83f1246225f22bbc571003215a430b84fd0e2648c44bf43f78e2a1c4c3888b53169e2d441f8c6ad10a50cee61287170e26161c2fa85f3009e036c38a87110e0e15ec2b885691b72100465b9231249e04dc0a7814b070a0e24240833b00ea4a3c045808d04d6365c6b086dd0aee2554496895d12b624144ac895f07e20fdc18584cd126a17fc2d7868d1b6a0fac211864b07624aaa49ac11710aa217c44d88370dea14343568d048aef1c4c38b857b0ad2100465b9231249e04dc02780db029e0e2419d80750116023436e8c250e2a1c44383893507e20fdc01d8903127224fc49d893d06120a542668576926b161c38987170be617d42bd8569080232dc918924f026e013c06d814f07120cec03a808b011a1b741358d61022e068c1ee87150e2225c449a8973121625dc0eb8295099a2a343b180a514d2320a546c30b151915de0eb879910aa217c430889b0aed1b7638b871110921b7401c8b550612075401a8ad30832180c42a8a8d86c6071236ecc250e2e1c5436e83f1152a00dc14a84cd1526078c301885f256202940228c828dbb1c5c38a87130e221c1c5a58b4516922d1c20c81e30c06215442f886111362a3414a84cd0a7a0c2c2bbc567106e1b7437a433b8aee15a41a4833b04f2188425d524f8b0e1c4c38b85f30bea15ec0d1804f0ae20fac06e80ff1b56355469d922d24970484921c789236204f291ec83f107616f28e0d1c102793ec68d88fb0a4731e645c3889ea46b05e40a5522d81b648b2673c46719cd48b60ac815102963552912c3911975486e397837499770dd465d87ee990f486c64347838b1a1e0a90dc3dd07c635dc2cb91e0a4330a74351521380be01740f98020a41b146c281520b863603f21c0c4d7099e0e02900c68d0b712ea60de8ba8971f2e3c8d551fd813200828fdc43d167d47e62488434a3d3112c2718446a3c709140a651bba24a46ec8b051df849e04f28edc2550279473e24091cd889611128e4c33f068a08f28ddc235042546e61288af0a36f48843ba80bea3670ba40f28350a3531b643184c7998f231dc1a84d179a2e34541a851a78d1a16f286bc4590c693f6e12791aa8c631a343184fbb89b602ba3cac8710f29364e2d28d929f63091409e4c5b8922316a6d8c48d06ed36b620f83849b2705ec0a54d89a4c61bd26c2c29f0329360624083829af3109c3fa4d6d886a358e1c58d5189020e1a6a5c2291cb5351e256928f070e10741c38cc3076e334a4a5d1d719661dbc4a54d218c3a111c222849d19a5347636a86d106321fea681c50906b9224614e86a084ff0fd4448427b84fe0cd413d489191220dd267fc39106b133e632c85bc99df0aac5c94ceb837a46ba671c1630279337e2c883af06d1252e1c5894a99b7138c2408cc299af0a9c3504cd389f213ec2bf4ccd88e61112661c61d089132ee8e88358996747b41ac4ca1a48210da64cc45d0869324e3088c6d8b1e162a632c2511805317e1e1925a98b709540424c5787620daa628c3ab0709312e2d183af070930e60ab81209867106c1b44c198b463062616c255235d308e3c28330983b22744394c1b8c3e301260cc3af070d2e6e5cd837698270f74225836c981b17642ea82a71817) (q (ReplayFast.packedGroup 6 0x154407e48ad934206d40d0819f115923161c98cba915b268463788ad02ee067445548ad98de26840ce88ad115605d40bc805a915722ac0a548ad833a31bc4d088a5022e1664098813502ea0b8c120830d06222e8c08e88a91e9922ae2c28130915322ac46488c5115122ae46d88ab007622b246dc035118a236a679c17b0b2604c40cd8d9299cf06d42cc85f699a7164c3a947798b3a1de2668c1e900bd330622c89d0996f1ab435c88fc991f150c36687009917181c2a380f1099e0d423e1c53f0f85321e1f18358990706d42cc85fa98ff152c90548c5807200dc4624c6f822e045487d4c59883e1832623c135053e04c24aec43712ba2fb261fc3a106b1309626784bc982f01140074c15885218325f9c17917e530462cc89a0981f44b41c99122980f148c1a84bf382620ba40994bdd896a02525eac9a1036616645ea8b0d8b3206cc19f8333034204d409881cd05da05ec5864bd585c604d23e9c1a90f4e1f4a5e9c58502992f0620d84008e7f1cfc3f6454d8a9a1c125dec2a5011d2e8e2d5814e9743026c0084b8389e22e0a5ccc39106b52e562d28c928f3b044c08a800505221e740b54b918306052a0fbc42d03ee017a426c87110991f0e26887c297070f6c920843891a30a7490c86a50cd224ea467c8cf0d5a23425b1c387083a10025abc5ab0711023618b808d0a9603ea5aac54501f92d4618b854f023a100407d85ab083a02341c349a18226045c86642e583da0b9412048bd88ce0d6a459c17b0b4a176a453c4370eb62082452c117114a04546a289a116a630fc086811118de334465388b31a1d229645386c1022604544528b55192a2d445ab48a5868e042c086834106960ce408988a516a6332c6848c9d18c6038406288b8914f15ac088810b021a15f40878115199e328c6868c69018a229c45c804501c200dc61e8cfb117a0074048837b07f92d5e67a8c3516a704440878b5296ab31a43608c5896a304440868115008a229c45a86c11982031467948b59a1a031466748b3818a011445348a58222043c4598cc7186e325c62e809b008a2292459c10d021e22d46298c2f1922031404d88b2916b042c08680e1117222d461580c5186122d6085810f01c222d45a8809b18a91b06085810f0d812d4e0bc801a96a3044408580e1008a22a24e8c9d106b92d3e16485009353169c4d44b4b87ba0d724e8d20f086d268608b81131a592436088810b021e2744486803713412d1e3108444968b17d42fb82ed0a4e1bba59cc41f03d61832592c5ab07092c3e2c28b0d8bf62bf62fa8afb884a1832569c54b01f12b0e04283790ec21fda55cc6cd04292aae30f8212952b46c48de83770cb204f2107c235041d2a4e30f8210951b045412691c0950f0a7444886a50cd219cc9264a838cea2242536c4d30d45298e267843b0975291e17482e5067a0ccc10982788fc712bc30c8444854f0a9c3f149fda4ce06aa4ecc4e1055202ca1b0c1630b7a0d8409e49c789a2137c04a45cb89c202ba2e4c5cb0b9126a625a838893271384352498193522bec03389fc92ff1474291844692fb1d1c3ae804116e20212009c013236525de0098d4692e7004c690482d8026334a3e1c0130f85181e00986068d0f004c343457f802620b21a8c0130afd09060098350847f090419e823e92e312341b947118e222b9a4b6c0b7148d257e1ae922310cd2576903886692b70d6c4abd2990245254e3af807e927f14f418586b48fcb1f941ae493d93e201dc4c9493991361bd2496ca51159a02d45d2486f93be2a1c05c8a82908710ec27f481f907621b42de8bf30cc11f9608987e48f0f04544b6471794e22c0c03c89aa8e2b09348d54713896a09da388cbb9016a298a360c26b011d15ee8f381228ae3044c3c381228ad313cc21b455b87160d6a25fc45906b510fe8f583f1a3ba46aa1b8d22306b50d360d1886e86931244421423b95722a8c03d899c82871aac561412b8caa0dc207fc6530de5013e30e858a802715ec027881f0025036e0ac813a8027004c1c580db070900660bc81308027006400980ff009d037611481228027004c6d540198e2e1c4c2bd8571003216341f585f28033004c06e8d371ae204ac1ac91d10032044c38d412b87c631fa00cc5e1125a36ca009c01301b61c5c38a87130e2215ec2b885af0476013c06e8019097e156c49c812b06920fac2f985870cfe1a0424091a5028636946be8c8f08b20f8c1ac920f08690d260958939047612fc2ad80dd0b5e036c38b87130b2e17d42c581a30c3634bc1a481431ace350c10f91c68693037402780db0af615a41a6834907e104ae49c823b097e156c02780dd0b5e036c2bd8571069a0d2436083eb0b2e162c3078dc1087e04ac0a146c18b5e004c06d87170e2a1c4c38885f31722161c6e08681234a050a25fc04f0032487a1a1d209040108ee1a1823b085e15c42b484ff0ab50d86914885086870d846df423b86c236fc2d78715069a0d241a186c11b4212fc6ce868d009e03745ab892d1a6608ec6ad821f16c60ec4623819702d22bf225fc0130e261c4430884bf03321b42360c61d127a36d430e87110e261b4415580db0c021b045ab858b07ba165c69d8d751ac20d643f687bf100d24f606d893b8b2a162a49ac245042e0842496c57b0ae20fac3604143926a050a1b0c92d0026066c1b041438286) (ReplayFast.packedGroup 6 0x347c0888967021e27341a383410ae60d2c193832905ba032c16c80c705c22ccc5b08bb90bd22ed469e8003000a001c08f8b0b173e189409387db0dde065c30f85c89a7b04444b38419021e27342bc8059257a036426384cd10be2eb453086050b5e494a08fcb3316c204444b3810f139a22941a3834b000600140038b0b173e1ca4093878d032e047c2e486391a7917fe37384130bfd033e0f18419019d4b7608681111242290468f81db03c628342f48a5ea5b715ac19c8702a5b3179c560485b8832216c3f552d18216347c91692d7176e02dc4c7863b156e019c96c4bb79a3e4b5c4c7922d0c4a042c0868bb70e664b4431d863d147e287c03492d989ee33c2968c10b021a279c18585330222246c4c78579068e043c4b68ac10a1a1b7c446889511362e1c37986530d4616bc3f58a430b9e173496889fea5af48b43128d1f0af20d1c088810b021a043c05c80bb1226262c5db87330d7214c417f92d713f20b54370888d112a226c5c386f30ca61a8c2d787eb13ea173c2e692d113b94b5e085810f021a262c31d863d13de278c571c06919e1297e085810d14be02d4571496b9a3e15e41a386a324fe044408785cf0b9a008c96b8c4d000a002c4b552d78216043450280b514f94b4e96792d2a5ab001414880590196159a969c579068e1a8c0888967021e27342e785cd16164b46011800518994b3e2be834b0d3218325dbc56b06721c04335923894c3347c5308bb68e23347c085810d0e214b3617f86f296bf15e41a383410ae6019c032823d08f22d7a5e5c1bd03412dde8f9813c954747d43ab871894c3042c0868a60945b347c085810d16ee2a8c05b8a2c903f1a3440f45ed8bda2f2a965c5a90b15153636a86d30c2e15325a1c34b06722d0a963c48101214b160da8242968707340d04ad187ea47624b7c11102162b444b7803516854b0630c84ab08914afe0f1860290bb078c20c885c95d308542c5844904d63692359c005003630da0a1c1430d661ab4574414382862aea95dc10d0216043c4c584c1099a27c433689f6a5534a8439c92a881d703ac20c81e30d6a0cc406480cd01b24ac403180e1014503ae0f180eaa50f078c266829505c24aec075c0eb01d2039419880d925624a1a95dc2e10a3210640f184cd052a1ad42b080e701c61ce403180c509054ae60858abb021a0c2c18187330cde2dda955d2b101b2132c95552ad8af2042c148828d14fa2a7c32082a6914715e41a3810b1146226437986530d42189431d92ac8cdb15ac19c866d0e094ade085810d05f20bfc55492a58cde1cca6d5c29103be00141988dab01b24a92448c10b016a044449b82d30af20d1c3b686a311224a1457385af0c4a1b8c44a8b870fd519be2b583390cde1c1295ac56b06724abe38292990e054ab63718ae6a557001c20b92a9814e4a9606280589b5700140ef8dab014d4a6630b86d48ed7186c10a867b0ed54a5e3208a58a5230444087801ca51b0444085892f03c62af2944c10b021a2afc05b8a4492db042c086896c931f042c086810f131e02dc4ce528780c603140514ae58ace21843014a6194c202d45725285816a1464573527f8216043408789a3016a26525d3c401174d308e03b8287184603d293dc10b021a1ae435687109583042c08686ab12db25b456052778ad615f420052738c360852937c29704f93e0e92787f706e91bae28e86ea9ae3120469b4bb19ae23e0a5d7cbb1175d1c963928436a4db0af41094bd5a47e2f528dbc105020646da931c773017d2e6e1c88b9aa4bb0a8492ac4db0165494e15186410d49493e08a8000a47f0e1c20e8388a47b038403f52398c1e24ea918c6170dad48b630886e90da9487e41d8788a41f01cc05c8200a4130ec41c345518aa21c028f0c45917d946ce1ac83cf06e94696236925aa25b116c21b4f058eb21e2a6e0c5a1180936fe30886e90daa1b4418e87fa9b73168c1d785910bb12e2e15583428e270d1c0858339021e023c389809095c30aac10049d58216043c5c58ae100ee27524cfc10b021e267c03d8ace9b6b05442ed4db38222043c00d4dad843a0802407c10b021e203a6d5c767258531b62d28c6c9b4b15e42b585a90b5612f2615c61504211c9e3938af095ff04440878151000a008c61549ad8216043c53a807713592706088810f15fe270400289629b430e841c88c429b3b187c15f86d09b2f0a6c0a64d93884233426bec29f052e0532697c3a10d1a0d6c69785bc9087146c29f88429aef13d421c4d7587760e123fac01b004210ac3fa4d719e0a03847cb4d6784220b8c10a4d63852a133405292bb00ad358601a830701e920be1ef83e1105d356e14c81e702820652349c2950d2503ee2a880fa9aab18846aa82151a8f202418880fd0952351a6aac621062e023407e8d478a8a11226a1c4f5086d350626b84cf070d34fe2d585050a06150425283889a77158c2b78400837706ec0dc82409a6f10d4907835a9a670c642a4867b0e091e0617687809a5f488c4274c8b86f6322c1b4852301e134b660a8dad0c1934960f58b39182a2c92690c5a924a1343e39d800e9a0b123c21a4c6f8eb61fb2608c52b25052f4e2cf813293432f4c09948ad934206d445689a1182204c25eac3cb070d22b663788ad039607244d088a502ee2f541204cfb9e9a32ee1fa912e91b706d40d048c9863e))))) (q (q (q (ReplayFast.packedGroup 6 0x1306069810d00a6290438882d50e16042c4f982fd021e26542bc834702021d3406c843d06621b8414a86250d42298216cc10b021a014c15ac9f3022224842b5857d006e100452a41ad8e2206b4069c6a70ad60ce4085810d1a3e1c4402980d3148106b6086805314820b54385811f021627cc17e810f132a347c2bc834702021b9444688971132226c2b38287052a0a345188a61144e19bc399853d0de620dc32984c7252e1a8208fc10d00a6290408589f305fa043c4ca81111242347c080834b0abe15642098419081e24b452f8a550bd6179c3888a0f023e1b9444c856705220a545028a610b9e316208fcd1f0ad6042c08683390d4e034e35680cb8e061cca029cd1f114a044408580cb24fe02d449b811f035a034c19182b505f64adc53084cd05b21c4494287691126225444c87670e6a130405392a9014a0314207872100a5130668f80cb016a042c088893724fe047c0d680d306460ad416c92850e221da444b92ab158e22545c382fb15220be45548003000a29f46ad85af0ba21fac52f42d99a3e032c93f80b5023e06b4069810b021a0bfc39982fb15220be45548111126e0b4c16c8a5f098221bc2f7856b0672155e38187050cf24942260c419004a06ac3d4926701b2215c02c8605000600142d78d5b14f90b662b5857d06960ce42f1860d0e061d4c38241ad8222042c68f80cb016a24dc387870b14be2b9c2f38acd004e308208fc1110216347c06580b5126e15ac086833903b6078c4378a5f0bd24abc088810b1a3e032c05a893703c6297c08681db10de17ac56680270bd21c4436981431919034e0858d1f019602d4169927f020204341a0857301a615542ab84c1098e13342658adf15b22984563866d255a1ccc2b388a30d4e49ec31d86ee81a7042c68f80cb016a49fc08680d3050e0a541468aa914c22a7c337873301d61c44942927b0ed2225c446889b023e14d456f867512d6224452f411f8222042c68f80cb016a24dc080883708321bcc52f865312d503ae2bc83410ae61db431e92310ddd034e088810b1a3e032c05a893705a649fc080872d167e0cc45c392ab01a636ac68f80cb016a042c53e8ac70afa0d2c3018a5f0ba21832069c1110216347c06580b5126e0b4c0868413083224b452f85eb10de00944fe40cb9a3e04440858101021a15f41a5810f157627344b380cb01a6047c0d68a610e1a13342ef922d25b61ccc18580eb05b22ed22efc10f139a06b453084cd0e1a047c065811112ce042c55d8d1f020204341a085730bbe2ed494381e3083203ac5dc830b01ce038c18383030dde1ccc6b18b3d145a1b0c0018005000e2c2c5cf85c91ab5177e0858abb1a3e15ac086857d06960ce42ef830b0e66183438187050c531684313c6172499177e08789cd035a2984266811f01a6032c0888967020215f41a582d985b215762d7860c865b146437342d98e1a1cac34b8bb9110217a42b381db166506b608f80d3019604444b3810f139a347c2bc834702024ae40d68c270d4a16bc0678bb5107217345858023000a313a0d6cd1f2572047c06980cb0222259c08789cd02162aec080810d245a4b6c399870925a62ed40f180eb0ace155c2638899175a1b9c31d8bb8823f034c065811112ce043c4e6810b1576347c080810d065a0a1c14a828d145a29845b0866f0e6614f408f863d0c821c445d68519098e019c37387a5112e00940138837166624b420c85eb1769047e08789cd052a29841438a2d0af22a1a069c10f139a15e431280d3050e0a545168a8714c1034e1a085730c4a047c5dc86ef021e27342bc856b068e0ce4069806700ca2eb45b0847f08f208f42cb861d042a330c2c586d70cfa1c12069c11112ce034c59981db0196043c4e68d1f020206b42ae8557099a177c530877f25720cc20d6c3410ae6189408f8bb90dde04444b380d3166600940ed810f139a347c2bc810b021a15f43218b9f035a156428b8513257a24b45d68003000a0d7c58583cb08ea18742e441ad8222259c08789cd01a62ccc3218b9f004a076c31280cb02162aec68f85790202177c91d877b0efe00143b38b0b01460a9c0718a610e1a0cc208fc11f14c2189c5d6862916c2043c4e6829505b204444b380d3166600940ed86250196347c2bc8347068215cc121847f02320d7c0d68b9f25561ea208fc6250222259c0698b3303b6047c5da870b0196043c4e68d1f0af20d1c08086a5257220e42e68b0b173e0a44955833085b31894088896701a62ccc0ed811f176a009408789cd0af20d1c5d282d914c21a9441c85cd15fe2c2a16cc11112ce104c0698b33004a076c3128579068e0d042b986290c4e2d845d6824308fe04641a9926481a7189408889670af20d1c1a080d30e220b640ef81e316162ed441c8a610c524a8c5b042d981a61c44088896702162aec2b5857d023e2ed42f58ba50826009c16c873500aa00dc5d342d98222259c0698711023e2ed42f58ba5004e043c4e6834706821df496492c516c1047e28c870b019604444b3810f139a042c55d8d1f0af20d1c080810d250e106453086a5257216bc3f5885f10c22e1c06c856725aa0a1c5858a2d054e19bc5cf8733099614f441840d3819604444b3810f139a17a42f88bb5174a009c28b811f0efa034c16c806516c10b661a383412589047e08889670832078c5c386028197) (ReplayFast.packedGroup 6 0x4042d785d101fd050e003841701d34aa42b040d38096042c08689e70a1e044449780531a3e263c14a84cd0e1a040406980e90b5e03ac07fc85b157903ae2b583390b861c14313870281d3042c08689e7022224bc2be834b01d2183455e40e98ad60d1c080834b067210642b092a90e0a1c0c0018617032a065c2d4860081a7347c276804a814315f41a5860c80a7012c68f8579068e04440858101021a043c02980b70a1e02e4497899d157e034c07482a70d4a20e455885af01422af494684cb0e1e1fac42f92ab106e0a1c29892a5145903a6069804b1a3e014c05b810b01722afc2be834b01d24a342e7860c81d318940298d1f009602e405b810b157e4b444b682e10a1e1b9c44a8b87111a226c086922d25b61ccc560853101a604444978579068e03a419186f30ca61a8c2d785cf0142181455e40e98c4a014c68f804b017202dc0858abf25a225b4170850f0dce226444b810d245a4b6c399870901a604042b380e9060a28b2074c10b021e2674088892f0af20d1c9558ab10ba61a8c33988d081a7012c68f8053016e042c05c8abf021e2674088892f0a1e0434539800501a6189491692db25a21ccc4b68ac105c21b9c449876710262adc3208a9900ca33c2069cd1f0096014c05c810f021602dc4ce8111125e00140ef8abf0af20d1c08686a10d4a168405080d300b20094013886f156617c4926896d0cca19a43338617028608ec0498d0681a7042c088892f068e15e435280a10b5e043c4ce800503be15cc3a780d90ece1ff442f88130c0a2adc55e85cd1562132c5bd40a18832105c55e85cd1561014e0258d1f0af20d1c088810d01d22edc06986a500a603ac4c7891b014203fc20c84171486173451c40ff8222043448d89ff000a077c07f805681430444086891b13fe00140ef82910216279c1a385790d4a16bc080834101c200dc0738a3d035a290c38787eb019e217c43092b116ba02840b98119044a090c50f41ad8b4215ac088857d021e17340118403186a047e25a838681ff0444086891b13fe00140ef810b13ce14cc1a385790d4a16bc0808573021e1d3c06c87390ffa217c3028a430b9a008c51c8c1f09960ea42b083530a1211fc51f40eb868e15e40258bb70d4a16bc06986531a3e0444085810d021e02ec489898b01d6277400280ff13ea17340118c4c81ff042c087810d1a3e012c05d898b0222244c00281df05222294080870f08321fac42a885f10c2226c06c8b5d00b205cc91091d70eb21d1407f92bb0e661ae496640ffa5620a4441b80a70a1614248fa811b0065014e68f804b01d20d1c2bc8bb70d4a16bc02982a701fe2294088810b020204344c7891b13ce290c51c85330e1e10643f584cb000e217c3ea88370752142c284921681ff0d1c2bc804b176e1a942d78d1f114a04440858101021a043c05d8913131627d44f4870f08321fac265800710be2e1c3ea83a900021fb407588310a16340a075c04b1a3e042c08685310a5e1ccc33689f081d3042c0869289017627da069c04b0af20d1c5db86a080a7012c2bc8347021a014c5228bb71071014e0258d1f0af20d1c085810d017627dc96b88388097347c2bc8347022204340298a41124203ac0ef81e3140a297c0258a611072173c96786a28097014c0758d1f021a2904088892103c6297c02592dd0e22076c50685eb14a2145420985e503be28140ea8a1906560cbc08589f3021e26541a381010672133406980a500ea01dc03c80e51462297441b8141102a225c13e878f144e081c33e858a81a7014c07592dd0e220434088892103b6283468f8a4103c6297c2f58a510a2a0ca43b2843d01a61b92026c0e101d24a9c052404b821a0444490804d0096314a075c10b021a014c15a810d00a6290468f810b114a03ac35392db0e661adc8e540eb821a014c520810f132a044449088a501d6001450287290f1a03fc16882cf141a04845138127193903fe087810d00a6265407f8111124203ac0028a05000e292c08f8a61052a1c34520810b13e6000c17e8579068e04042be834b06621ac43c2889b035a0b6436185c9079206540cb85ab0c010b6608680531482042c4f982fd021e265468f834702020ce439992310dae14f430f80f5184601d413c8a30835b04340298a41021627cc17e8d1f25b61ccc29e86f4823f043c0868053132a15e4153922d0c7a18ec5138ae314b103ae07f811f021a014c520810b13e60bf408889210af20d1c080805701b203ac16c8a610d4206b43b6922d144e30a4167833085b3043408880531242047c02b80d901fe290408589f305fa043c4ca85790ad60d1c08083390e1a0a546b1833100ea01dc03c82d1059e28c452e8a0d144e09e413e84bb0bde081c57440eb821a04440298921023e015c3a5889b01b2290408589f305fa043c4ca8d1f0ca603ac5308d6300ee01e40728a3114ba1bcc33d873281d703fc08680531482042c4f982fd020206b4260833105a20b3c5068a270bde03ac33282d8898304340298a411a3e042c38787091852297c39986c30bc60b66335858a835b043c0868053132a0a1c1468a31144e19bc07540ff823e04340298a411a3e042c4f982fd0222248438881ad0aa61454288892d14b2034c95a87330da60b642ef80570e96130444d80fe8bbf043c0868995022224844528007149632cc2afc35f1af5)) (q (ReplayFast.packedGroup 6 0x15e42b581010afa0ce406980e910de0b4407f850d0a1614244fc89eb13de179c4fa80cf0b5e16c44f487030e0a0d7c2f685a7078903fe44c810b020204342b086e500a227e2074c10d0222042c489810101d21584209841913d617ac4fa40e98216043407f40d380a6347c025804d0172042c087810d0176262c14a811112261c3408080e910de034c07fc50d0a1627e42f889ea81a7347c086810b0096013405d810100a61c3405c81111226043c4c5829501d221bc0508733099a15ac1a3834b0672034c4fc805110622e1c2f485ef13ea078c42d80eb0d6a16bc4ee82cf0e061c144f186c3024e162c2d4818e81d30b440ed856681a7014c68f804b009a02e4085810f021a02ec4c58295099a0444489870d02020b543728567112e078c0ed883713ea21bc20985eb13d502860298d1f0096013405c810b021e043405d898b052a133408889130e1a040435c853105fe02844fc850d05aa1b9444b8899106e159c209841903b627ac4fa85eb10dd028602682ff009614c435c80531a3e02e4085810f021a02ec4c582950222244c38681010142142c4f585e70be227d443781e305a23622050cd1f0096013405c80bb00a20bfc29886b900a6042c087810d1316133438681011141014608681110216244c209841913d6179c4fa404d80a61c340258d1f0222042c080810d131e133414a80a10c4a48b402680b70a1e24bc96d87330a62014400384170286034c41b832903b6225c373886f0bd225b2028c04b0216043468f80a10b2a48b402680b725b61ccc2988111125e143c3128053131e133438688a502022ac40288413106e13dc27983cd07a221fc6d18ab50d26184c095858b06fa3632028c04b1a3e013405b810b021a028491692db0e6614c4287862500a6263c14a84cd0e1a15f41a58ab300a2034c2f3896d0aba1caa069c10b022224bc0808abd251a106407440cb904a1d92028c10b15662ac4088892f099a1c3445285790afa000c0028a730e5232cc07f80cb079621dc1af8825156e019c235404d814248b468f804b131e2294088810d123601340038a3900a2142c28484e9147632cc2af8a3e80a3012c68f810b021a279c45281111236263c0268729000e0014050922d25b61ccc18585330c4a014c14a84cd0e1a040402880cb10fe220441b85670826106451d8a430bd6179c50740cb909e0a54266870d02021a5c42e85ba80a30434088891b1a3e012c4c7804d000e28e400289ff0216279c050922d25b61ccc185853300a61334386810103c6076c0ea80511486282c50887dd106e17442f487c7112e25b43c780ca809b042c0868d1f014248b496d87330096279c299811112361894029898f052a1334386810101a606b4521804d0652076c50585eb0bd228ec2ff896c809b0434080898f0222246c08589e70a6606b4521830b009a104c0b992d9147506b60f184190099034e68f84e700950286088810d0096347c06980b71236263c1a08573035a1434285850909ca25b451f86ef0142001411289fe8143347c02581ad01a602dc086850b1476142451f8111123602845218053047600dc93b8a3c844b043451d8111123622940038225147232cc2e4835f0c3a35aa11dc111021a246c20c81e30af215cc02b80d910be1fac2d8847f06be28e2112c111021a246c2bc857d0006001c9248a38835b0444086804b1a3e034c05b891b0142290c2998053131e1334386810110b9032e0258d1f00a6263c14a88a5068e0d2c00181951ab61ca409b8a2d0f7a01dc1008256814304340258d1f01a602dc2998053131e1334386856b0216040419c8225035a27fc0508561106220dc39c8811112e0ad450582a71476179c11d80cb12d90ad6112810d068e0d042f4896d0f1e4a8c50f42a78222043448d85790afa076c014805907ca000c0038353147217441e5423b844a04342f585e7141e1b944b640a18096347c06980b7021a06b44ff81111236105c51c85d1014106b668f804b016e0894088810d123614cc029898f052a1334386856b0216040419c81ad082628ec2f3896d0476032e35386ab019508ee05b810d0222246c080898f0a6608940d684131476179c4b685eb141e00140ef81730dca038c449876701490896086850d0a1625b42f38a3a835b00140ef804d809a158439c805682e70444086891b020215642098a3b0bd6179c507896d0ace226437240d39a3e012c088810b021a24bc4f380d30e6606b40b9841308322acc55e85eb0bce21bc36980251919034e08580d314e6044449780530096347c2b58339044a104c20c8ab3157a1c1438185e7253108964c7810b022224bc00281df021a279c2878295099a1c342b58101068215cc19c92a9113221842b084ef0ed225b437786c301d62af4050924d0b421c12075c5b30fd5034e0858111125e347c086857d0696034c94681db10de17ac5598413035a03ac30640d38096042c08689e70a1e044449780531a3e263c14a84cd0e1a040406987330a62050c55880ff02e606b42098419081e2acc55e8ab50bd6179c59c886f12da2a2416e86e5061247ea0d6cd1f0096042c086873302e614c44f3850f00a6263c266870d0af215ac1a38101068215cc19c810f106e225c3b4896d0dde48c436b861f0c3a2d7c241807504f212ec11d4173868215cc35386ef158103fe0858111125e) (q (ReplayFast.packedGroup 6 0x85c327413f849a04fa59ec22121b52cce3db883517d9234622d88d09617161c2c284b50d092bfe0ac89f28f4b09843d24ae985562bc2573c24d17bd2b8e171823c95b321fc3424727849a1c9a566c3a119652a8655083a6958f088421f4ac18452119c497c3e3125d2afe2c68edc957b026c0384abb87422e8255bc5950b1a3dca55ac5950b1a45ca3bbc77715e12ace10f87329563030c03e8af095531dd40614aa38922094460e8b36953f481c43943b989420ee41c34a9d90421fb454b4a99a446481c54bcd6d06b52a462488bea94e7165c5394a898b2e397a528c45b14a12a1e22e843695070a743524a7d8902218a539c5952125298e1e9843893bb165c4ee4a6187ea1c8252fc105020e01b252cc04d2566029252ac5950b1a4612528c5950b1a3fe226fd1c309bd292e22c8568925f24bc8fa4a458b32165c74d4a438b3a166c82c49f781c227da520c4670e6528fe2ca858d1de528f64df81590f22479c4f94a3ba0c6167c8494a3988b23412518c11304522a8a516d1f504021d5c3db4a1f80361e840104a1988b611647344a118b2e39d2507c5952035283610e8e6894171634759417182e22d744304a0588b22e624ffc57b23e626fa3bbc0c30eee1ef24fec7bd04011c56110871493f3490c4f949f7893202124f9c21d024527c60ab89e9a486048a4f3c9bf1f35279634585bc8e3f138c38f863493c3056409149dd8b2a16348ae49bf82b226fa4e6c9cd1fc216447fc49cd8b1e166c7ee49bf849a04f24ddc2170245267604c80709337052c0a78299032d264e0ac80dc8bd305a42f4498f84e605324bbc21d087d25b6782807091171efc445496b82d246fa4b3cb2b01b924fe90a80dc8ce7123c339492d87ba24b2451c459114524de1c983748e4b13cc39242fb85f6007a497cc6f06b900460b4809b07420c8439f8010925b0e2c1b3491b88b2116c7f648d1a3da0c82459c4f30002208421948a386b61cbc26fc48f06ed02ae05580af09be007a44dc5412419225e2408b56912312b41c3488182b2055c6f0487f85461a9243bc3a102d2256a437c4cf08fd217e0a881228ab3040c2ac485d847e090c164885b852e0ea233bc3910ced20e65ac84348f071e0c1ae482584a2319440ed1e5166d205618688149027161c2c28812902b0c3c5d142e78d960b9a409c49d1a821112173c2e70ddd20460b48d2e8ffb21a45f647dd84c22ef40a647db8ac6159423f47d58ade15d423f47a582fe05323cec7ed06b51e565ad8a9700f226ea3c7c54501f11df63be8a9d00ee26fa3bfc29b015d1df603e807b13351dee222877b08911d163a28f13043a3d3a3bdc51b08fd1da624e83b708251d3e3f6835c87e3048c1f8878a8e9b20f4319474ba42a1efc3794745843e08a47834739843e1bca399d1e723a220d4091835b0b6e18ca395c4f307b11c463c687bd0de7048c0a891e323551b9e13682108dc309ac10846d38226472a361c15700211ae615583288d6f0edc25183868d571e340914697a4d206aa349c1590cdd19ce000882110c919be12a813d0f2a2cda2b0ccb908ce32422aec5610aba3dba2b0c4590ac119b610f8fda8cd30e441ad872f1b61199e90d835a8ccb0b2419446438592084a31ec51b06a118ee8f387b7100d17fe1c583868be30eec1c345ed895611122f5c4f30e4515ee10f871488fb46ac0ab857b0f6d11ee23e856d08f517a6091862b0b79179e0ac85e5843e048a2f1ca0906b50f461e887248b9f087c2e745df822a174e27885e12409173e0ac839112b5173624082450d161a122e5c39302ae256a2e4c501009515862338f0c8abf20846a1455d88b2116c78945598e1224fa21fc117087d0a0e38482828aaf1c3c42d4551822e2072299c1090f3914c62d189768a5f166419140eb83b603aa287c117000114362cf8c8a8a0f044c394422588360892282c61319990136266804c89df106495f41938c4211220c8c193068a06421e0c3c1234913a629f8a6289cb164c459420f8c2a083a260c5190ed10146189805089071364929446b8b4635d218fc31f0aa103ee18f80fa882716ac1c344038552264a1f2c4d315050f3615485ca87970c4c64743a98c420852197c59f06d10ca63108212864b11646d8848d17c90c8e0da813486430e841ad42fb854a02ba16cc42100bd0ad62d5858a854f35f4108423b85c6090a112c56f0aea10741b483670b3611e20d6c31503ce07320b9c5070ac614120a1c45d240904ae24c837681ff16a4139814e81d3186c137821081a7185432640cf899216c434a40a1854208f2029c2e70d921bba028c6cd0a861c0a026c2950d29012e085810d1a3e0284399804b00a213b402640518d4e4b6a026c10b021a347c050873300a6012c02680b9021e02ec4c584cd0222244c386856b02020ce4067832105f22794074805113f21b9444b8837081e27b42a6870280a3014c3868d1f0096013405c80bb0216043c086898b099a033c19080a10e660be44f282fb13c203a407f87ab064a0444489856b02020ce40288831170e034c4f580eb10de17bc2ab40eb805206aa069c10b021a179c2f880d313e903a6085810d0a1a142c4fc89eb0ad60ce438187050cf217b2069c10d0222042c48980eb13ba05045a140cf8216043468f80a10e66014c025804d0172043c05d898b052a133408889130e1a) (ReplayFast.packedGroup 6 0x79c0f285650ac6235c4698345067e073c0899283117e009416e81a70f52036402c8003000a02cc45b43f98ac60cfc9414055881e073c089811500720c240e287b50f660364400889f00aa0fe437b8025091a235c0d78f3688a3115c22888369b1f10b402f470185860b2438048ab835e07244554d6d8c26111a683c31503d6090226ec4dd0d3d322e308864f0c8e137415186a28cef044c33b4c078bee17cc17885250ddd2de61cd8b7882cb059409147c38f860daa1ecc3e307b11aee27885e10d750a7614b829d0c911cae43292410e551f0e1b687c3088d2f7e2a0835096b7151c2004ab186d60da42678c0694870e448d9495792ae0d6251dc45b1ffd234622d8fd29117163c5e347c58b4e48e2141c53505051f0608a88d08e4b05140d645578212155a299c1df0a651b9e5218a3a8d6f163c8f643b98b4e0ee22f8c6190dcd1036206884488a7168c35b42ad8b4617c208fc5a7023d029e64580a683ff04d40ff8130845f06f446d40a788a6029c156822f038e045c6ad8d070e490ab605385ab17be08bc6ad91a2845f029c2d5811724721c948f9845909023be420983e32349071e308813f8b2a0ad2053c0a7027e356c88b413f95620adc155888b022e356c392871d08b611648d88ffb201240144df8dbf11b63ef2053c1170b4e029c392845924724452053cab1055a0ac44458117049a2b9c392871d08b61164226875d23622d6c4df8a8d027e338c0b0815d045e1f043e283632562071c053923c96b7169c91c9192923748e48cd445388a6356c8bc48f18c2224ea229c50f1042114c52585a9247245da37ac6e90d9d114e08b8f650e3a46c43ae850f1042038444584f315621c94525912d055a11342298fe91f860934573807f19c62a3414888f088a73d942298617022e222c392844b0a1e2084525871d2362246c37a9107156a1ba45ad8ae68deb26fc884445391161bd408b84f3236e35b48868d8f08a60f8c77251758fea068209fc117027d2ac62798ab09adb441c6b69174941328241904c17874205a460b518182b2492a885c3bb0bb5222e645888a9e83093424781172442154491a87269917045c339488b9ab6222a5d3c58d0b4a11ac2f883bb0306151c2ed84d30975222e4458ba70b4a322c7a0858f24fa442c28786f5176e4022885cbdf1efd1bd608b86f49e83222c5d38c8b0b4a143c54e8bb708b240126b1c5a503060532645cd5b174e16944458075191645f42c784f324fa045c8c082b723c5322e445811708b246125d3cba71116322c6ad858f0b4649f408b8d63223a13d415b86631e81358e2c785a324fa045c39382b70e4a116c8044c8b9ab62e9c2c7888b2216358c2258ae70e4e085c15b924923012e9e9448c8b08b2168c5d35289991611644458d5b1ac7045c8c24c8b9116356c08b872508b64012637c5930b15222e314888a9237045c48d872491174a3444585a117be322c637858f238531be94b8c6e97bf045c6b1488b89e6322c944858f0c1e31bc225845b17be222c10b8ae71f914a266379289252f116c803528989e64a22445c5e10b1e0adc445528d89e6322c42c917f25130adc5584ae7822e2b9a0c5c18b02654a1e22c821f0e962a725a5c459174d173622c821f0c6610d42e691aa94cb46ac53287bd0346488c5a54d439236350a942cbb72005222e3078bdf23da085c36c820111161afa93fc6e90bf535d61148d74a4f71ba45875277836a1ba42fa526988b249961c88be6a4a711645f352498c2234f2921c48f022e47141e9855090bf085c42f52358ebe02ec04251e5a3ca1982478c8f1014d005e1c88159002d48c634585da9073123441c8b92a457133c34246bd8e121c2c35e521b891a10d28fdc0c51f7d47ce2798550a3db183c34c8646a3c7410c3318f68a387183c96551a5871632ca8c2c7252141436e2f090ba9edf17848d04f05822a044c82a4e9b8bc2451a6d5c5490df936362c486e9245a1b4458783370ff535d62338bec83ff085c0a881fe9adb0adc3934d638bc230d25a5cb4b0bf5356e2488251022e48842a8875f23ba021405d91b8891709442488b1688a7045c5468727242e32cc2a8815d02c20ac4156839d0916114a5ccc6e9173248b269ec6e90c9d341e22c919e92fb03844be4d03844224ba041c09b01052d665ac8b92986b160c9038c34991f13fc0254c3590ca13cc61a49fd991e27f2666c21d23561efc5db4ca18bc24392647c1170e51322e22c8c6f822e1c9262dc4f319421caa62cc7bf15391c9e08b87269563045c8eb92210aa21dcc8ee8ab0989f17848014a9788b22a5a61ac48124560e22614c4592409172619c857306820b2c2e44c27847a0c8a611c5e11f9130862f0905292db25b4091479382b210d43c9813c983f15243814c1d849e462a5aec25116b92aa60708c1d24411bd627a82b70cc70384554922081cb124462d8c2d04aa35dc33180e301c2039409e86f503a6227c3d981c688a7114c22686b4983b1d7c0424bf3892220e48dc417996a605e25f2c60f17bf1a643264bbd8136085c0384bb98f7e2f425dbc45b15392276248889c976b116444e4bad8d3219fa5d3c50f15392e9627b83d882f32fcc91a81790032053409981e5062a35f41204b9f9afa004a5ccc6cf16f70c4c3824b618c9e191c536c2a314d92d7e08a91ca96bb4074126907696b7)))) (q (q (ReplayFast.packedGroup 6 0x664118812d0312238446b811500b622c406a88bf004a019472d40ab80b222b403080ab046605b60cf819b02d72f2410940f7841a22b206cc2bd04660832055c059062a018402188ad114a0904046c2310a5d01864568113022a018479a80ab03520234135826d032623dc78c8f3b09223cda055c113022a018479a80ab008622b445288cd01b23c6413581c3011e0af412087dd0542038e2c4821081b3018408988ad1e4a233464f81151e6a326c055808700b2010c45280e301b20904140825d11c601dc45b82a905420a9447d88e111a603dc16782d711ce066446b40f78226045c08a872d167e4b0c3cf925f0f9605b4116868d04b103660308113115a3c9446681151e6a160415e88e7016a22fc17782f305d60ca479b80d90e5601f424888e304da3cea06cc8ad07ba17ec2c3926c80c302ac02188ad114a044c06c806104ba09b412082bd11ce03dc10382ed0daa1bfc47f8cb721e503de45680430156229406c806104ba090402c814111a609b4135808711c20a2c07b88ad057a239c1668113022e233408182fd02d62cfc3e88055057622fc35382f30dfe32dc47f416b9a16038467b406181b202ac0438059008622b44528113022e238c0d488cd02060c0c0e282bd0332090446b828102de1f343e487c70f3e1e9c92f806111c20b5c35881a70456342c062853280c30a041818113022a0a84151829f116e23ec46980770e1a05ac0b68291000616cc458806111f1071606c81a9119a02ac02181c391ce22b44528113042a08342c4861b0c3e1bfc47f8d7d04820bac17688bf196e02d483341a98156010c45688a5022606a44738215041a162430d861f063e23fc6be824105d60bb445f8cb71d5247ec83341a9915a02ac47180590086229408982bd101231fc464824111ee23fc04a865b05521a0c87840d98156016402181cc816303147d640ab80b222b4089811506660b0c18d831503960c7447388cd1e0a23fc05a88bf24ae304465b90c6810f021c45881db11ae066c02c408780b202ac47c81dd0336235a02cc8df00b2075c0ea88f9015622c202cc8df0162010c45688a50226045402c88b1010e233401a81c30f621dc43e580d9057a0b0c120828102de238c14c829b11a622dc002816a82df0a044568117022a095c12c807d00ee194c47b88b7055223ec32b88ff0a921c0206cc8df022a02c402c88b1010e233401a81c30f5e1f441b181090086229408b88e700aa22fc0798c1111fa1c2c16a86b10502036412040f385de068206cc11711be02c404388cd022a0164458803503861ebc3e888e700aa22fc3d887cb06c6042419980d911c605bc4738c1111fa1c2c16a86b105120a1c47d83cd116d036646f80b100b222c404388cd006a22b4089811504ca236c79a408791be02c402c88b10212010c06c8115038a232447f870911ce22b445281170f621ebc1b187cb0fa203cc0d4831701ee03f4120808704de159416688b70d620aec14a828d196e23ec3b688e083531ec43e580f30f66227c46488ff11c605bc07c8ad30a9e23dc47a865b0ded05be47188ad022e045403a825704b6085414482870ca6185447d88b709c21a82079c8ad022e045419a828101ee01d412f840e81b302c402188ad114a045c08a82bd0586202412080fd00ea0a0412f854f11c623d412b80390f9a1ecc0e140b186120c1c47f88c91199016646f811500b20712055c0431b1d018e45688a50c3e0b2436b81a10daa084c10a82f1052e0c64120405980860d8c42a805f080e10b430188f880ab02d416982b8808704540e7833f00b2237c02188b103de018c46688c911fe0c2402a406391be04541838055838a235c08987af24ce015445f82dd0351015646b8113250614ac47e82df0351010e02c88df067e073c08a804311a607b40fa88d711f201544668035060e070c3da80d900c6009401488bf0a5223ba021c33701e603dc1a280f30156054402c88df039e044c08a88cd006a0c1c0e187b50f6203643b880431e6a015c0b7816b0296105c2d782930b5223b43ff88fa8157001405888b68087016446f8115039e233401a830703860d8c0a88109067e06bc46b88ab194a010c471828508ae1ac2021c8d700b2237c08a81cf119a00d418381c306c603cc0a88109008622b465280ab040a238416b83f985161ac2055c8d700b2237c466830711ce0b4405540f382a2016446f833f039e22b4089811503ca0fe479a81af11ae01544668ca501e50fe602c88df006a015446641e584d6051a079c45701e5015602c88df066e22b46aa88c901fa23fc296854f0a960fe447a88f700aa22fa079c0750212045401a830703860a443da8363116e1e1435880f5050a14dc471808b11ed016619b88ad03d607a40f381e511f2235c387805901fa233407988ff0e0a1c0c30d82c911ce0bf4168821504de02aa079c33700b207940f488b103ce234c0f588f90e1e03f446688d70392044c08a830b033e239c16880ab00ea03cc09690c481e70cfc0e780f30a67035445f40ab9162234c29988b7068a02aa058c003001202c447640f38a7a0c2c08488ad022600940d387a324ce4a7459f80f3050a02d4471820511cd115e16f82dd083323f460888be852322b40898117022a0014148853302d60b5c168879b11c2239c3e38205081f095c471405983d222c40f588f90832) (ReplayFast.packedGroup 6 0x58c6954419808629a217ec11102160bf2207c0f707f3169c91b4363808632ca18fc6130af215ac32384450ce212f218dc0430e510c660219216862f368462483931b050bf654582fd12a200ec49842fd8222042c3a442f589c60aac025418b8b26062a179c61b04210bc60f6819485df20d486b42eb8a4611e216ac17704622682169c5910bb50b3e2a384ba859b0e4447242b987c6474a057c25b015d0a566c980228527150c0c94291829a079c0a7428b8e0a1fec2a4819285030a8402a425b89aa136c22242598c3646b40d4825789a621fa116c593161108ae267852506a103e618b809501f1083e17686ee83e707bc8b784f7213107be27984f1214507ae2c285f283b710941f541d78b3e04c20e1c4f3017d06be0d78185830a04c20bcc5ab02f106ce2388d6c834f0e447c1419b8f5606aa0b7c45d114e47d20b6c6e9245a1b442a1851b09fd05ae43691b1237a12341278bfd1b6104b62d1858a822b18845f19221048a1d645de821082271df43ca406380c6023627984f722b1018e84b84f12119010e456808d0086138c164806302da04540b5808d0086138c45682c90c3e1b5c18e8113042a04b43b5870482db023402184e3115a0b2430f86d7022a05b44528215063209040d7819b034104560b5808d008622b4164816f022608c455541138226045478284f3218505be456808d0592216c332416b82da22b4046861f059222940b581cb0392090412e821482db22b4046861f0086138c16486d505da49b20b5c8ad0086138c04682c900c7018c079c1b1034102ae055906709e24172055c4f724c102360898043011a02aa058c11d16a2153c9058ba2815743cc27b9060811b22b404688ad114a03cc05882bd0586090402d80ab0dde045e11a852e8157010c27188ad022a149405540b1915a02c40d9823302d502c645680f3022e010c27181150dde06d429280b1015701840554149862a236a096c4490952129c13e4117915a08d430a821281e706d44568117057a08cc17a816d01e5045e02188ad114a04540588599252a045c0f58d0704820b0c1d480aa822f22b445281a105860904071c1f5026102c645688a500b6090416181cb034102ae055911109ee41ba055c4f109e641e2030c621088d010e456806105860af445280ab0482010c1648173016208c402a8299033a04b2055c0ab115a018416480430a0622b403080ab016206bc02182c90a3e16642fd851d0a0502c608981150162431206cc4af022d02c605588ad00c20b0c07e80b100c2014402140b180c2067c05840d584ba1f740b780e2816302ac456806105920b0c15e8043114a035406c8ba30b560974281814b048234ec0f980b081ab02ac456806105920b0c15e8043114a09ac04781e5054a035206cc1a701b202ac456806105920b0c15e8043114a12e425e862104da17c42d4868102920a8c06ac24103e603520d3c0ab115a01841648043025f15b428140d9815622b40898987035203642008421083a104c0eb81131196237445780351e71036645681a9130e044c5ab81a6815722b403082c905860af402188a50226158c2a085430a8a14fc0e1812f01b201540558d3f130e06a412e82410392069e0d381d7a04e43c424c90d88157018402185410a8a14fc0e1812f0155036645681c3008614fc03082050a8215140978113022a036414f81d7028e43120ebc19f00c107562cb858b0b4a2c3a06cc061008615042a2853f038604bc45682c3057a229412080d903aa072405541d5828e02aa06cc54503ce07cc06c412f915a18842b282c3057a229408a812f046208d4120877b035e016c2cf813103ce07cc4548f3e825f22b4310856505860af4452811500aa067409782990482079c0f988a902ea3cfa097c12f0b3a167c3bd41c3808622b403082c902e506a630d826d0b521a220d3c113119623cc46e803b1e71045e137809681ef0ea493783288157044c08a90c480c3010c05581a70226045486288ad0156072c0e488a500c2090412e8215041a16246be4061808622b4030833d0156072c02188ad114a09ac13681410ff6070c00988ad05da0bac1668043015603dc0d381131b3a07540eb8bb1022e06a446041178226045c0ed88c311aa236447580b503b20bf43e982b883b7044c35688bb20c2031473780c501c2392a0ebc8cf118d075608990f2838722b40e181c58c3e49b20e1c8ad065205cc02141a991d202d483041a7915a05b44568061115a08c411988a5062a0904009819b83ce06262cc813082df097c150808e81ef02ac0218545241502ae02188ad114a018405581a1010e0a5c17481b1048102c608980b081b3044c2a080b081ab044c2818d3b016322a479c40ab915a018418b833311b622b408981150a42018413282671e6a3c1474b902101c202c445c408786522aac0b940618752085430f817280b705d44554059859e0fe202ac6210421010e45680610156036405588e300c2021c02c8043115a229408b811500b6239c10782f901aa08c4120831b063a233447f81030e1203dc45b828700ee015412b40f78e12040c47188e705f222b408b811501ee23ec144865704b201563e487c70fa21ac402a82d5083103de27092730d41035605580f700b7018402c8043115a22941618199048208c40968177054a22dc02188a5115a0b0c120806100b2)) (q (ReplayFast.packedGroup 6 0x22b6240836691571ed409d40938126357a454cc5d18ee229e27983668db7324465586db195d2296689887d99b20314639445790fa115c6a942d38fe621c459b40359a9a0b4c61e40058222042c0028945006a29da43ec15702c634d23dac31b0f2d00e6088810b021a1ed443e8039165e00945094039806a00e45654885a406160a1e2d1bd0a650d9e43c8438862f03043b98662840708748fa40938406024c4078d86840715f42bc83670126203c10183c525220c5c1d244b786362f6a101c203096e216e2b585730a0512de25b85d7012515460cf8d1c896f07ec1a3810b0672043c2d285a1096d080e1b3809303f60d1c08583410672043c02582cb198612bc10184b70126187422385790ae61694649847e8407024c1b3880f0af215f41e292910126203c1b3831706720d040fd804b0596330c24082ab06ee1fcc8ee810b021e080c04744e5910a1ee225bc277011d0d9e1b3838b074b042c08780010fee4b1c1bb4367812607ec1a3811102160ce40878091011e007424084af048a09dc1b38cbd063600043de88730fee46ac3308377096e1a2c27283a486cf042c087808f0122091424083f510b60aac02584e310860d9c1ee855090b712044c48af09083227c5e8471389021c722a8c3f510c647541ea44b79922087464e43438b4a3012169c39b1aa505ee1a383410b3e03c42398c26812705ec2a881fb05a612dc6a783431b3215e41a3810b021a0d042b9834b0672043c23c823d19ba08843898d1518f20c6c062924f0f7a28943fb8bd108ce09146b5809301e212045dd47138aa207ec16984b71a9e15cc1a1857908f20d041a3823d19ba366411087131a621d0c0a88db28e871eac06e47139a6231141a3810d0696043c09b8157031a2602363c157237d192e44f88068aa3042c087808f0122091424085510636138c3de8ae9009512de085810f04e6023a1d2cc2f073632c2169c17b06de0b4a1a1c17b06de0b4c2ca810b021e07ec2e4808f012219f493e42d38af215ac085810f096e02420bdc2d302f615e42b5810b021e023c04884b70cfa48e2169c17b03f61c4c0e385c882f705ec0fd8579068e042c1a08573021e11e411e864b19b233a466382d30e2602442d58841090233b41a18b4b19a90d0e5a98c310b560e94078859f07ca0f741c5813519c2068c40f8c9118aa1d0c01842d399d207ec1a08347047a332c10f834308b20b4c66a43e5875e496a169c10f022201246188ce9043e07ec0858713011e02442d5824507ca0fc40a8816919c20ebc16946b38b2236d2325c1fb06820d1c11e85730af211e40bd856b0222043c3258d23044211744b089bd0d8e342427f804b055608043db91e70246054435946c7822225840868a2518ba00940da8b308c9705ec36382210c96216c447c4f3086e21e6000882090b715cc2b5810d021e01a427984ff13291b1e0fd8341068e08f42b9857908f2042c086834308ba192c4f186c7017627f2363c56b021a15cc27f8a268c9703146424343821604345128a9b016e02d41a1417b8216043c6bf817b09fb091404744758222043402280c5123105ee66e887910b6210423a889f2356085c2b9857908ee15ac1a391ab15e208741558d3100961674099817b0d46192c32686c709f911d66b581fb0af20d1c088810d068215cc6cc847519ba08f45e8822108ce1ef4512896124460d740138c7690f33374087885b108207ec0858091090221e444785c8913f0c6c3de488f8b3616ac93e48799b3e16ac2bc83471b321a845e887b90f6e21b48f38b371b220ebc2c884e50bb634c40a880dc8b9315ac2e4485b83f61c4a3cec0010f3921561f187a28fff042c08787fe8f6b044408587b510aa216c015892b0076253242dc1110216043448b803b12252156085810d005200dc01389de8f6b215401387b490ab0444086894f0056247a423c6170c012106085810f096a024241fc48f0932367a08acc2f022a32423e9c56b0afa0ff408587cb121a2df403b8ace862f1f4c18b8d68901327244e286551395200612682551ac91ffe137808e8fbb1a341b047d3862e35bc1cd8c408fa32cdc3e6c8710b051f2e1fa8d868f9315ac2b98339009603dc27f47c780f601f44cc47b58216043450a803513d90dd61ba80010fed0016088810f136a25540028af48f67042c4cf8aa68f630444085887912dd1ebe1fa83748f570c6c3c647a98ad615cc0ce8c8e8f4f082c2c54489868e0d041a58339193a342467a8ccb18c6038406284888f47119c18c479f8222043c1b186710716479c5ce80228087010c8e04115808604523cdc04316f11e560218c348ba7010c2e9478580862b323bec04315211dc60218c288693010c1a4476d80862aa23b5c04315a11d2602191c68e5b010c53044df8086137a2f5c0430bd51cae02188b28ce7010c33947298086223a391c0431735050e021814287a3010c1e847218086472a38ec043177d1c6e02192048e33010c8ec470380862faa37fc0430e451bde021894a86af010c1ab46b180862f82356c04317c51a0e021871c8ce3010c38c46638086475a32dc043244118b602188468b07010c8f5458180861c6a2a5c043108114de02185828a67010c41f400180860002296c0430e4114ae02191c48913010c2444529808618b2290c0430cc5134e1c98362894f1d1464e445782d2) (q (ReplayFast.packedGroup 6 0x942bc83470682001430d8035033a00cc2d384ab0326141413a824306521b346e0852084eb00942d3859f248900ce0028035007200940ce8005006a09d4019850506820b245a18665036a217213ac005006a06740128347068209d417a82430b3e48dc33e806e85eb10ec012802d0b361cdc18f867d0d960ea213ac005006a19940cec035000a15ac2b984ff007100d60028035246e06742d38d1f1b0e196c9018d950a16123c6bb8dbc833b00d4002861b10b601840c9844b090212ac0ce867d0422085c6c3852b0cb60fd4798875918a647d4648419da46e001204ec5a9246d001600280358b2e0092002c02d068e0ce42ac82750a1615e42b580050b9249442d384b905ea328c64b8cad195e3d0465340058ab215ac2b980050a06013c2d38035005a009418d87bd068e0ce413a850b08e6210c17a8ca31922329c38a8cb8806b156430c8025000a15ac2b985031b82013c2d3857d069618341a3834106d6027401a9277184d00d61a381110696043c0c7801a800b0ce41a0804b0596013c2d380250c3215f41a58dc10ab207342b58401055600b41a3819d0ac20d7c239817b2522063c24481890f960bf4626803502ae00122b0c619088d067602585590c320ce41a082cb004a013c2d38347088e11cc11e819d004a37041a381110696043c09a818f06d2006c04e45598ad60d042b983391a42156220cc4ab16ad0bd63e5856b0afa1004285810f0f661f4c03e8079138506a61c8836282b70f7418c40258ae615f41f58024817b2a3c03b89b6804b00946b9402b8a16196c3ba802a8067185c0d4826d157100a6247852a804b347c0ad850b005a0d1c085810d0672043c64083e30052009464880c50f4627ac4c88cb900f201dc43d8a4f145e369445440258a16038401281b50ffd00ae07080bd05ea1e9a014c6710e8200043f6802919220d7406285610066068c32640298a16042c08680e1004a27ac20c80c518621e7c66540258222042c086802913d6009449940298222042c086802b0052244a326c59524fd1486352867e82b71ec40ad85210c99209e27b8cbe8a43142c64684f70a42314a326cc5d02b7056c3d888270c9922a633e827c904f0f8c1a3834106960ce441388a91a52345c2f084f10dfd22a645488b38a1622cc43e8da29167142c2798520915332fc65785e10bd5209e2b585730a06209a43ec4f70a41209e030880f88960c620adc7b11a2235ec27b815a900312441b347ff8222042c0868a8513be009c49547b18556216c02547a781c2498c3314501809615ac2b985008e0321e489646e78bc22e0a360c3ed0e311ad624783668c9b15ac1a08573067215661658503009514f60de88aa8a1700b468044fda42a18b227ac3e3063111d61c5879c881300043f643c7a3ea1d6432d43a5871603c21cbc9c900f22e320c4c02d194632546588ca7197227fc64e415b805a3444655852119f902de01685790ad6494405b409f82b6115c0168347067209d40c489ad013e35746a283a110023564185c6170b4e082a04fc02d068e0ce413a8457013e354c1288d570742185c2d38d490417165c2c541898222043c0c4409f8222042c126809f14e2250401b8b00831327044a080071355057e0da818882b70d1c088834b021e00740ca41018b4600b42bc856b0b2230643a980b7809e12ea04fc02d068e04440858339021e07ec1268275135629c44a08079000e2c0c1bd89c0813b15e42be83c91b820f1a049c61f05920852037c2c9075100b6037802d07164a44626406f805a024c3608111021a043c04e806f0012002c36d890080df00b41a580930d820d1c001806f031a02dc04e86da80df024c360809d000600b41c58c69199e22d405b809f1a9a0e4c3388d490e821d5c19780f107ba112c017800700dd027604e8d1e8193186c41340b7822204340878915000e263204fc10b021e024c047880f0d8215ac1a38573069606340ca85a30b26491428087a70095027604f880f016e0272063c245008502de01680930ad60444085810d0ae6043c004800b1202240c05b80b5121e2d3c484409f805a024c2b58111021604342b9810f013a00240af800b02b6240448180b7016a243c48482c90a02036438089110a7a0c2c43e8709005a04041cc839719ca032406386b4813b1ed4085810f09fa04f2016c0930d82042c08783a5101e0244240802d195e325c651924f10420d9c6bb84e3197e00e6164804a805b042c0878093074a023c122809109021ffc40780390d8200b46868d151a4e331c9278367104221d402184e3086a19840ab804b0896116c22e868b0416081469186e70c9900b6049810f02160e940488481101e00b466e836709c613d402582c919e100b6085810f074a0244240880f115200e4085810f0126023c04887ff101e15ac088810d0ae60114062891312022474338809d013e0dec39d8741123e003c016802f0812076427f804b12421c04102850b124e11d416b8558874b0e946c34039874a024c36081110216043c01c8d4d1886023c122801b02a2010a3d4c4f506cd1b6e45a8c688073043c085809301221204407856b022215f42b984ff0f52012c164819f11664a44024837b07d600e436d8c5280730d1c1a0834b067200e43d88c7909e23232459c10f02160244240880f186e229c62248b188962d1a457c1570245) (ReplayFast.packedGroup 6 0x5ea06ccd5501b111961358ba2881b254c32d4307820e144c033846482e3200c00485b502e10c0e206803b060e12e207ac3030a7603d2003c007050e132c05245018a821002207c40f0a023e122bfc21d0442418a2bec4f70bc21c622bcc24f13f115ce12784b68ad70c340cf40b7816e1e222b0c2c702210cb6170832c8ab307d42e88c14819f16c455080ce8a6302cc089829b0a8e025a290c4e105521a82286c2e3061e0442285c5a5111508ae2d5814b029a2f4c0eb831504550f161e28db0808f011c2c1450184a23f1a25dd115043e43ea25cd29f01e9129e88981692189122670d83911c39115e607844187360e8488f440f849a093c7c943bd82ae22aa07cc0f901f90e5e5d790d321c2119c7da437f845239721becfa7043a42121a8c351043a08a489f43519ff2087c7e8434b9fb2087c80343478776047a1a0d0a909e242fa19dc5ab16ae48fc2a081128313150428d846d02260624619419d818a1e9a01cc091012e136c01c417f8b464a3c256819d05c905f60be817f02210ce619c8e25045237b219cc21f043a37da18fc41b05fb0ef41b442f58a8e0da420d820885cb111444d84488577184c239800484f313c438c427587ea214a002c0050889098e10a8211102a0b8c088424182c634ba002c0050f8508ae0028b9e8413001455841f3800a08aa0ddc005037506e6002850c833f00141724013800a004a0cec0050a6106660028972832b0014416418d800a181a0c4c0050d0d05ee002928a822b00142bf4113800a0d42088c0050481043e00285850712150491f8445102618f2086c63f09b2100c35282630129042e1228481166d0406137927281a306e40fa81d6817b0d7403cd1d10b0101de00285a70a3611dc255923f17be0e22025c09100730a6c0594025800a0ec42568383070e16142c4802506d646d44bf841b08da2f7a01ac3f507ad00b62cd91c2804b16141be8368800b142c01685790ad60d042b98339000a00d425e80250a06012c16581930072362c0f988011afd00e6285856b0ae6009428180050af200b401a84bd06720d0402582cb032620fc01c8d291a2a01962788366807315ac2b980250a0600142bc802d006a12f419c834100960b2c0c9850b107e0aac4598039006a15ac2b980250a0600142bc802d097a0ce41a0804b0596064c15588b3104d00e619c8341004a15ac2b9850300960b2c0028579005a00d425e850b0216043408789d315be297403b8b89040a2dbc0328c9080571d8c3e782ba804b00d4002850b004a349c68984990a560fd464b4025805a009405e80050a160d1c19c80390d0646f4015812b01a201e41c5817b04fa01ba015cc89197a33b4062802a80f3009405e850b00721a0c8de807908961264095838b01a205ec5a988630229034601c850b093200d40168025017a1a0c8de807908e600142bc856b097a0d1c08583410672043c121866504f2044c43184a6817b01e42258035000a142c05e8d8b1afe344c248872a817b0014285883f0d06196c8de9203086a218c65740798a1600142bc802d0ad600d425e8079013e012c1648039107e1a0c05e80b7a37a218a04fc61d088101e601a80050af200b42b584bd0ae64a0201cc0351a2622940158cac806b00d40128341067200e402582cb02020d0401a83390072012c165810f004a0444024802d000a0d1c13c834b00f2167c04f81950b562e8c15a80b70712066459c86c9252902f6002850b194e32f464b8d5b195d027e012859f23e101e619c8341006a012c165802d000a0d1c13c810f004a0444024850b0af215ac1a5819700f216242d58275017a12ec1bf844708e6062404f8c4c80f3043c012811100920d1c1a58197068200d419c804b059600b40028279029a09d405e8597016d00e62b585730a0613fc30e8079007102f6068819e80f300cc01240398ad615cc28184ff0c3a0094002802d007213a403c858506fe0daa01cc03900f3082c01240398afa0d2c3068339005a00141a3803504f202f40878025022201242d58195039a01e40ce8038806b009401a859f031a162c01a80250b3e187c3108501041247da0c6c005005a16ac3e48025006a167c1a3810f022201242d5834b0b4606548f84035821e00940888049000a00b42bc856b068e0d2c01a84bb063e063417e82f501a30344285431f8ad600b42bc8005006a12ec2be840116ad0bf62b5802d0af212ec0878025022201241a3834b067209f40c6819f05eb306413ac457189230ec0ac8c3c833f142c085810f0e2d0346068807d00f6491a068c50b0216043c4d7807714f501e62bc83470d4601e45c68b030b66369a03cc579068e1a8c19c856b0e0a042c03c8aaf155a19546db40798af20d1c351850b021e01e41cb8809135616cc6d740bd8a16042c08780d10676275201cc50b0216043c01c80bc833b142c085810d021e067403e807b248e262c09c86da833b0014285810b021a043c49e86db04aa36da068c50b0216043c4ea807d00f6269201cc50b0216043c3e34035806a1884012856b068e0d042b98039048611cc0684039804a1884019810f02220124002802d068e0d2c19c832900aa09f42d5819f133500d601c8025000a0d1c1a080350e6e090c33240358af20d1c012862100661a8c0168341067216142d5840f04fa1b2c02a91ef048500ce2d18c04800b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xba430886e90c8e0a8c0f881110b1616fc306857503c61a8a003c8b701c618442ca86e90c8e0a8c31286a70be608e42d786b70d3a13fc0098089000e162c09685a50b8a0c4c18386d50da205ec3aa831d0ff6044c6bc82f7080e0c3c3fc84bd085e01d43eb8171050e041401b8067065a0f2c02b81df09820cac14288950012241a02bc1cf134e275c02b89b8806f144c17081cf060611a44118829253a2e1c0f08aeb172e03d401b8982860715542618ac917ae0c0c5a042e18a2604140ef82e109820a14371888d0aaa130c94e8963154a358459d432d803e27620efc70b05c2130444a8899170e159c0f081d303be256202bc53b0605002639a8b8700ae078400489ce862315143f04307916e18442ca86e90c8e0a8c46f80e2850f0cb4260888d112a4a745c381e1050d05c61838311149a24945338a1b02e228d220dc54916f50cb65e78bff170a25ec0b88b4c850f2fa456d8b81050e25e2188c6df11b2154c52d8a53142e0c0c4f74307911a225494e8b87060e07860f08604860f295c51989f512460a1e01b80f4839f2f345bf8b4912ea05c45fb417b8daa150c36840898b8e23c2009c41b0f6205ec37a40078c221654374864704721a7435b85af0be622dc07182e905461894353830f0b1604b42d285c5062613fc2ab86d10dea004c3eb866b0a7e101c21384bd00ea146404483110222073c003832d16462cb458a8b07140e26cc38484c3050e2c7c29c8306865b23641968a02800f224c44a8767170e181458989b1128e001c58245578b5e1a9c3aa831d0a92044c25e8407084e01d43eb85198a32154c2ab8857087a1b7c58f853b1501155e2ab853b128a1fac58d455794fe211453745198ada2804588894516362c6458f85190986155a2b6c6eb0ada2ca457c830315011bae53c8af706062c822b6c56d11b222a444684c3253a29d45798d61128515b60818109125113fe30888488627081468e830d04ed0c3e2ca86e901c6184432388b705460c4c4704013861e004a189c611088a22dc30885950dd2191c15180e30be60ba446e811106261bec36a86eb09fd08e637485950be622dc308864705461be43518c8b0ada08e20f6c1ed24e915b616486e90b2a22dc30886470df229b415186a30aca15b436a8b4709fd08e645b80e305d218442ca86e90c8e0a8c11c83ea91c31b4446fc2e90362158237cc6e90b2a22dc07182e90c22191c15188dd0222078e37c82c70da105c60f1817091bb06c407148d98a221b7a454c70b0a2222a21f5c56d0aea0faa454c7df087a1b7a424c5630a3a2e6218ec31d002505c6142813902e119ae28e853f02250f2e424890b120600ec482423981e208e2071c5950c22162c2ca86e90bea184432385bf01c61b54368866b0795038e164864d116e18442ca86e90c8e17d417185bf0546038c11c4425a0860fd479040e3884a038c30643cb879636322f8c5f104da16a4454412f8a7e04bc25e48d783f60bfc110821f1cb123569119207152d234e1508fba919f0f8c66047d3848a1f4a2acc15f0ab2339a1abc3e306ad23362d5814a8c87187c32145d58b460ebc2c885d509b20f9218fc3af063d03be37480ee8577166c15d428d851a3e4481d845b20910a361468f8d08ce40d2465c16906a10a3622e84591f11032e034828d08d2032c051405f80be008a270c7091b110aa627082a90d45129e46584a71c31232e0ab81591c6d231e7e78fd508b23f2a461cfb51fe6087c7e742ff9d4a283476340598e120bfc49c80589183188413588a904211cbe67f872f17f122fe1148bed02b224fc43448bb872222f245cc4dd0d3e11b41b548b78c22165469e48b582b227a237ac6110de9209e4d484b50b4e18643f185d1236a062441348b380aa22a628683a8914b11cc6b6489b8d0a1a041898c1e8a1b0a440a78d7d0a1921ee2958319079e1c8242dc4ad00722d1a429c46f022516d62da8bec84b3087490740518be209b410a805104b120fe2c3882d872218fc5fc431f8b220e1c1c2831f0b221e7a167c387059e0e12413cd4102fe2f5240ac59b08e60daa404c3cf0a65200e1c991b306e60f6c24084e306b6112c2214107893e02a404a4081820e040c04041c3820a040c0e142798bc209e23ffc09513b21a123eec9e50d091f4e10b8c2a81031a0c3ae80808f9f11642e947cb891a2cd41bc88530c562e3a3b0cb37010a1d8443a47c98a7e140a0c3c18702611f1e1c8872885ab097416a44db8306136a3e1c5a7095611242a0c445071248fc2a0851b1a82044a3d9c21d2272116c89346e38dc64a6c23447b18a82106c089479f8a8e0822267c591055a317c3ec846b099e148c2a3831f02251dfe1d785a309560e1a3b1c6590c651cae186813502660a640cf471789b248aa38ac5a117591c1643c84348db708845998fda89b716940a583c30ea2007c2138cd0850302bc26d877f05010e961c887ae840f167c09a8131042e054455e8ba108960e92102c205040e3472365c5e109ee1bfa364c5ab02991a961278ce28d43153c04841b9964a104c20d81b88d0f09cc07f867da416025a216c42d084e17e232ac3a1049e1f7231fc481239a0d6a31ec3f52449181e1c9815712ad0dc604a84030d090d8667183610f2e18ac1b845d1895a043a2e4c6330b6b20d42c045b38bc21c8a087c587021e112225cc389247e) (ReplayFast.packedGroup 6 0xb7c75888d510ce17320b2c1ab0b1a0e3423d84e502b216140a8814d1d5e39c42e88eb102ca2a5a272c47b097f087c8df41ab88f6087c2c6838d0722059425f88bb06b6112c2728715048a06ac0ac8e5a8e2b087c2c38c0307e21ee40ac91bd0e2a3ac2272c47b0b1a0e341c8816506b6112c45d84bf0b0e1d942728481088a398a272c4e518051d9623d858d071a0e440b2835b089612fc10f824502ce06ae0918789237a20ec2de868b0d1a06ac2c385850d0a11147764715888a06ae2408bf882cf16145f8416588f6087c2c6838d0fda488c90a87bf024604940b28807180605640b382d105f206ac933871518d6319c59f447b8b1a0e342c285870c0216545228ea508f60e4428b45b19176396228bc58700021ca43f684bf06b6473c74f447b8b0a161c3008a451d3a11ec2c285870c02043c74f85951d4a11640008a9c88f716142c386010b1a0e345228e9d0b2a3a94240847b1d2e16c428b88d51d3e0b7c7538b3710ea2ee472c45b1848a093c1268ea7080639ba28bc8670f7a3a9472c88d708ce2f443198bed048a09343458ea7161639ba23dc5850b0e18042c6838d148a3a742ca8ea50b2e07ec28b886710e61d9474f845912d2205c8e884bf07162c9472c823f08f6235c58e8633048a16c45d18b3916d5145e2c285870c023a742ca8ea52446481c46a85171d3e1d9416f88751d4e1efc12888d723551d9e45e8e588ecb174408782df1cde12044b28ea68eab087c3634735843e1c7e18d87158b0a1c42372c14d02a246fa28bc5851d3a3a947378a970ba23a7a265c5e116bd0b7622c8229110615dc69b896902aa055c40b875723ce20d403980710fe2435c28b82dd099602943b2843d0ba61b92386c25b0ef51c2e0708ac28e13043c12a84810df72cdc37cc31b10e5100e5ee840316151b8e0ac80428d2f1fdc41f469582b209544f445c78b2a165c76a44958b2a374200dc021003607a43d0448586660cfc15f85c688c3123422e870487bf0fd41ff408581c2123c04243db871a3b0c74785870426085c10a8245064e165c76886db0b0a196c34187492406068c52581a11dce39440de85d112fa39ea1c6c89f07190f5e46a8536871b1eac36d83271806087c10082f918fa31ec092812303b20b44142869685bf12ac08740818db61a7475983270b2e3b4463e8c7b0b0e14ac18d80011f061b4c2408493090a219c040838d0bc211143ef8ef7089610f433282170e9218d416f86e486e739ec34e8104821b0c9c36d85870b0a0dcc3f184af021a1a14122826f020a0e3e10f84b686e7165c768804d9cf6013474743278b0e16142c686011d410a3e2c68ee6820f041c3bd41058b1a3b0a040c3e108c21d3a026c0010fee2dd432d87750fda203418d88670db6161c4ed804d236614ac1c7838d09021254224844509c6112c1ea86e307c2040c41787df24d610f437580810d29040e0818105017d0206193828f0dca18d2026c001101a276c3fb8b750636219c36d858707b60f5c27184e709da0f7c22484470902112c1b98081071e1b8c41787df24d610f4375804d0d2a0a2435846eb8c6618bc16d86e48dc71c2c386862e8db728fc4ee83e30b0e161436d8ab506c60c64000838b089620341c283ed07aa138c2238a5114a91b6e4ee83e30db51b7e2f091968db72adc4ee83f50e3a0c6400086db101a2954218c43107a91b6e2c3871d239e0c62351c7ab18711a7613586488d1f116c27989d08cd7085c8d482048c93161c2c2848989120842085c58504c6042c087405d884e01721b0c587042e29ac1b0463b8c761312323c17d029500f62c3829b05420842013c0bf004e00f2302c59d146d17762c2826d04c50a9e34687cd0cbd098e1488587054e098a0e2c1c51526097408845c78c3e085436a821305da0a5c08843ad875a12741c34559859215622e2c5e10e4115de06e8b2b19310a961528d968adb13cc27b913a8ad71a34248825123ca31922acc5870e3e10da289c24f0a2514e60ac853913e5155e27e89f28aab259c54345538b2a458229cc5070f1914762798a868a37117427f4519849e0564289cb771805144612789f089ff196c3ac8abc89b30f7462d41f189e207c2264d1df049e054432f868b0bb9131e2d586f6898b087c1bc44c18c92193c26c9218894f1a342bb8b368913143410a433b8a36350419d44698b5648241d884410f3e0e12220c22518a110ae1f1878486f305a4091427588b209d20b6c16d000d05c6312817080af0de402b440f8232129a065c4c701950a063108280880f117436d40cf882a033a1e5c44109110de603a8b5c86070c0c5e241ed853e07b2196c60f0e290cae2c78be4863f0a642b5431d8a3a1ec2173c51f05cd0c3e2d28b90860b2cdc5f6868d240218c432e85bd082a144418284c306f2160429c86a911410c1e69288cc8607167c34787810bf50bfe2ac832e85ef168c18f42e1a102093483842878856017211cc21d1e7107c644284388113088404441e384521eca0f0d04f216e4584053918883bf093c128902a839f103c7eb8fd11f5e3e1c3498fc0819f13240674171918e1174233912081eb09341278a5881c700dc89884c52191022610e90ee80cf235c17f837f1d31015e806824f203900de01b821d043e3fb201bcb3d1f65004e0ca8cc28013086410d84e0800f038c0038595116e)) (q (ReplayFast.packedGroup 6 0x4641bd82810336165408c8587051e091410882e304860d1414f8240851f0a3c59b436188961614131810b048a0a3e43587330452174472a8e470eda395a0cfc105021a00441b985d10b2a16bc2e38e7f051e3adc204858504c6097422585d106ba0d6c1ee838b070a067c0a888cd1b261044011419f8b0a0e142ca826304ca174427484a50b2e0d840cf87d5100a07cc8f38121034617e459c82bd0c8d0d862c38213042e048c90a81e91e0234cc36b41e98bc218b20cfc585070a098c12e82650ba213a425285970b2a161c3ea81f306c2291c0cf8fbb0222191c0f4802286c30fb42fc8b390c8e121478089db1d250a3e22585d10b0e161409b815923b61a543cb821724460154109835b061a0e2c13e8385068a00f414c824185b2008a008c44b06e6120408685d10b2e1654082801102b20d8412085c71cfe374450491da848304143498a1104823712008c44b021a17442cb8105051e3b5c7408dd3002239aa147c10d0ba2112c2ca8105051e04142cb810d06e2042c439886b244620d45f682291cbe0c846e1437186e23ab21b9c10f02190dc64088dc886c33b5c77f8dd307420d8443b428f8b8e39fc6e880111cd107763da91da8337161c109821501ee0a5c199824282cf09bc201412b88b2124438241058b1a043408287b11ded04160b2810505920f6a086c04d00a204341478abf0db604ac2c6837310f228e2095c58d0b2e3b42086c04d0256059c086819b04da165c76b419b8c9204320b3c1dd00a201340b2859502ce07740958051009a05941b88ec103363bb21b8c3910b0e161422c8a0511461f9c41d83711d9239cc4c7827302a216f43458d710d090dc634e819b1d010776095804d02ca3afc771819b84da1922095c051009a05940958ebf1db616542cb869d1dc23b3473b868d08b212448fc881910da066a095c051009a04ac2e381dd021a1a342468649048a2cdc3e88b3510e60c969038a628257014402681650b2a0e440b383251d821a7473c868d0722126409587f310e2066e1ca866082cf0e447638eeb0d3a137c73f4051809a05942c3858500a2066c2ca81670db63b1c7708eff07221a7473f8499090e1cbc472878d109e0f742258445088e14fc25e857504b613441ce815102d212541b8814a873b161c09181210b76085c0d185fd04260b9c2fc4167833601440b38ee30b1a3bd41c884870a6e00043c241678b1a066c026816502ce0dcc1ce8ebf0722121c4338d751cb9121e2c3922f244618fc1bb448386b610f624088b0873b1a7473e437382ca0dca0b3c58d009a05940b381051dba1924122865b0ebe3a3c4fb8e5082cf066c026868d073a12641c88bf90fde1fcc41988710b7a2cdc1228166873b1a340cd804d02ca31d46388ebf0da6000443a86710c92091459b865f0902125c2438b4708960c648e888350c5e0d6c28a86a9073a1f7c21e86ea872b0914324437199a2008a16ec2291cbd066e2cb8ed280a3013402885f1021b05942cb8ebc80a301340b280510be2041475f83910f390146225804d0b1a161c2228481088e16540b28051020a1f1c75f40518b0e0142026c10d009a165c2ca8eaf1d5a3adc72d84091175043602682dd021a10142ca8ee102b21e448f380dd1cc1043602682dd080a1e5c9179223021a20fc02682dd080a1e448f381590b8e0374544410d85ba0134086819b03bb165c767419b809a0b7445a8217080a1e5c9038165033634145088793091a165c75e80e91dad066e02682dd080a171c45a918105ae1e4441981590c5616f42dc839503ba180c0cd8860821b101491487850c59013636d858d0b2e3b44026828f08b2223c747404d8b1a165c02640818726373a026cedd1da201341fa8e50809b0594082810d1dea020402642dd8f42282c122858702ca041410882170db618942c2858d0b2e3b7476882dd06e22d1c22584830b961a146e78ef504aa041c73d43718b1a3b742c684810b2e3b441b884671cc90dc62c6859710f63b4216ec58d0b2e3b4476e82450db61894147837105ba39ec51c924f10410b76768807505ba39923e6c2a304850dc62c385850902123c2468e7b06e23bd23d0c2450f42161c0b28eab042a0b243d9cebb0f63178436947a1848a05940ac87a10f661ec43f38cff1012069a3d9c5871d7e085410882c9042e3b9409191e70bc216023d8c83b237a161c2c2839117f216f4240868b152a1a1477d47a1848a05942cb81590b0e3af43cfc21108f7085c8df438d92d22a7c59b41ab821e0b7c24087d11d4d059623d81650b8e087c2c6838d0b2e06ac75685cd82b246fa0d5c47b02ca1cd42e341658ce2479c2c6838d08f605940d585950b9a3adc12285850b0e18040a6815111ae048a3c2c7ed0fee290a2e6c2450b0e16140ac824f049a3bfc73f84031dc20e44927872910a212043ee41ab82ca16540d585cd1dc217440878e7f09021d962ca87159ca61db474945cd82ca16542c685cd071906ae0b2858d071a16540d58ee10b9b0e4472984e587ea0dd20d5c1650b2a3bac23d8585199a39a20b2c47b0b1a0e3410f81ab02ca300c3dc87b710da1ccc520844b08b2398c2c3844509022cdc73082df1cd505962c6838d08f613940ac8151043e1614122814d02ca290472d4165835616341c6847b09ca05642c28151048a053475785870f6e205c0b282511d72) (ReplayFast.packedGroup 6 0x85410886cd04ae1a020b0c03d148a017c2c285870c02031c74f81651d3216542c681671d4e05745da886682bb00f4193805f148a16142c38601018e3a7c0b28e9923c2085c10882450719042e01e8a4500be16142c38601018e3a7c4b48817106a00f4522805f0b0a161c30080c71d3e11640b28e99021604362e98ea88217161c16482130daa085c082c6d921ad031e01e85850b0e18040638e97007a041475381651d321a74737805f064e392c74280e10c9209143b084810932043c74e4105807a05942f88e98818f059401e85850b0e180474c81051cde031c06c8ea6818f00f452285850b0e18040828e6f00be042c12280c708ce3962063c165007a3a642c38211042e174474e805f148a0c9c5f680c710cd042e2c285870c0200f40828e6f0ba23a740b28e9900be29141938199090222c401e832700be16142c386010d1a059474c810b054e197c2f0886b1d5220d433282170c65042e2c285870c0200f45228327020a39bc2e88e9d00be06642498c61018e1a343cb88670a6e04f48d7862f0c6617840b0815d06120b6c2704105807a16142c3860100be29141a98595064e01d40828ea704aa042c0d58e9d021a043c2b7886e8357095424c819985a62fe2086c165007a3a6402f8595064e161c08781ab09d212942f081f31d52199436a82bd10b9042e12a807502ca00f474c805f148a0c9c2c38445090219bc59b87d102a2058c4398dc7245e2fe474e8023033217847544105807a291419385850b0e180416f8e9d0722145c02f40c7a44616c202fc03d0b2a161c2c286011d4900f60b2810d020a1654120803d1d8e16542ee8eb702b2031c2ca85dd1d6e05642c3879e807b09042cb8105021a059413185dd007a3ab40ac87431cbd00f608681050b5e1654120816504c6059c14c803d05be39e201ec10d020a09040b282630532165416e8159063a0b9c16f810b05be0ee416e82d900ea16bc08c85870b0a1e248d88405048a085410882e310fe1a147318243117a0d1401e829f0716008c02f431d851e214416c83a106421eac2f442e785320b740ac85950b5e161c2c28dcd09562d1c17387892362101412282110e2e2b62173c0dd1b850a3e90a9229051d0b762ee82df1d610b663f387ed2362485414742998bba161446a878d0f2e219c29b828f1a96116439990d7102e10dc35785591d750a3e2c38159080a0a0649a812284c7165c75e826305be3b042cb8ebd0b0a0a0421a848108ea0e1a140c5971d7a205c1bf873284c7161c22584590bda3b02120c165048216542cb8ec71d7a098c2338e5c84c705941208ec9020a1654763810d0b2e098c76085d1021e120425285af10261a7c3468ebd0232161c11f8e5d045229045b6886b0b0213a43ea81f30cba2dcc37886a90d9e3b2a131cebd1d8e161446a8ec71d7a1164433837f17d909062ca8105021a1614008824102b20a042e38eff1d6e1a741318e7f048a124450c91f91a6e20642db8984850304141208159002204342cb828105323ab472f869d08ba39d444e828e8533161422c88d5051f1a342c3886710e618cc10b82290422396c122869d166e124472a42818b0a3b5c73582291482205c2048a96848300442cb8105021a161412082811dae39ac06e88d50f190a062cb8585051e0a0434e85971d5a397c22e88be851f0a3c73a84910aee397a147c585050323542c385850f1a213c4398123126a129a120c10d002216542c28eff04823adc34e82631cfe091424887648483171c08685950b0a0904122813d0f2e286454c42418b0e085410882e3042e048c3c692230b8e1654082810d0232161450c824306b60d1401e829f07160a3c16c838480230044774410b81ba398a008c105021a0dcc0088efb0b0e111c24e85d10b0a09040a8816902b2042c12282631b92008c0ca87b2821712742ca8281032a042c3d94281890217442ca80230df63742011c585076a0e142108023007a1042120c10d020a004477d8587088e165412084f90502042e2e28f010df2042a140c10506e6004477d8587088e090427c8299090216543d98281027a3c0491481e8853304342e88585048a098c3d982551d0617840cf42419df6090414c8eb5021a174412a8e7c853309040868373094a1274089810500223bec2c38447090217442ca82810b8e39fc75b91db0d2a492c3cb8791042e068c91191e710660154109830d05ce09f4216803d05320a3c1ac83dd07390a3e2e3838b0742008c24a4281966e21ac43a91e72452037409e8e5a848304341b984a5093a044c08280111df6161c22384810b0a098c1228241063a107c140810b10d6479c41a85950b0e140c335821305ce1b72140c10d0ba2165438a8e7e848316140868263048a0dcc252849d0226041477d84810ba21654592838b076a0a041208e7e85031a34085884d0b7909066e886ad1cd1067e2c0862d23ce48a4091813d0337085c1228054802304142ca810d0ba2112c008819b1dfe0a047358229033e173475c419f8b2a3bfc11485971dae067c1c5895b02a2006c466419f8b0a0e140cf82951199067e2ca8eff02a21d0a0cdc10d00220dcc2e8844b0902165c082819f033639d43498ead021621ac41a82dd17d9066e346844b090216141b0819b070a0e2c1ad87e70fd220ec41e85bd17da05646a5419b890217441b0844b0b2a))) (q (q (ReplayFast.packedGroup 6 0x12f603790870c3a0e44478858b217a121e243821f0f1a2782083c107064a116c7d443258e420f4418c41078bae42aa00bc5ff20e6041c19284bd0126005c847908b20f6056432285132125005e32c848d11e2197412780170b1e3e8a32ed08124d2421232cd09b20fa056428988f1213d12f682c905f20b6123425e4325820e418432c908b091a024c83d824f0c8a424c336821f0f961ef4192843e8cb316340498c9305de123413a824f0cab163c7d384590e0d09d6246908504ea3ca2177d09f20fa11641774645885e1844003816d08960aac41c41078c12041c8479059211a0564478909300de144c83d41078c12041c47880930356147e84c90a5215241fc0ac8391043e147a0d5c04f03560e3c0ac8391090e1e5c42791df234e42121c7d0b1071e42020d5d09b213e146483e4199a136427c2f3907c820f417482f905b0c3a23c483181ab201601bc82b824f0caa06646ff8481020d0e3e127838e8c13175c85345ff8bfe1824322906520ee42548598093210e173447890bc8b9b05642e646458c8a41c482a906b012641a432488f120e9192622c821f23c22a6443346458c8a423c82c8159012641ec28988f12125191632280930c9205644788659049e0fc410f837c8cb3421422c88bf1f35192647890b10c92116462c4649a10219b48584645a0be024c82b840711e2418a203c4071f2d18262ff860920ca41dc85590b30c3a024c8438165203a28f47d446098bfe1824478864520e241bc83a861d0b161744806806f20d2015c63287b910da2cdc240810e8c8b23c430486450126191e323824f043e0fc40ac90a5009e174457390168c8f420483f804f0ba2403c34a82291f35191685890a902b218742c585d120361a5410b8055151a4212304d05520ba417c30e858b0ba21654805870920c517fe64985ff0c12425431fd0bd08b213d474a4609a122324c30485fe8c5f316433646098c06182483a845909ea3a1a304d24d0b1a42dc22c860905df093c10f866d14ca1edc36c82ee8c13116430f84f51d11180e831845909ea3a122ffc33d214d17f612787868bf3055c3c3432f842e27c204ac44b000d023e0478c7f0129025e4d484b5012e153c34341b983720cba184c48d061117b62cd8bc6813b177404e45e38c3609b424445cd88b2087c54c86aa8b970fb444b44b182a2057a220c5a707621102054c0210152059a220c387088212c410440c98b2203222e3c48d0e0916de10e8b16860b048c3c4878b23ce46f441d886d107a0c122bbc45d045203742bb89e90f1619643a6408389220954041923323b516c63c3862d048a48544dd8c2a8b1f087422d8b168ac72a6429b45598f6a477a2a1c2c902d914fe0ab85568a47184c636451fa34e487c09145178c42301224ec58f146d0da625584a5093a166c239838d06d2044a28ac62102c913a631084e88a1b1f6c90641ff836a07fa281c0550e560ca2274c5a318dd0a6630c829889c3163c09644df8896138c17d44d184e6358a25ec3910e462f9c92985e10896418c00390668953171483341b389f206ca253c665059201bc3228d1c8423143410844a394c614da250cb7106cd125e09e83910bc5110e10e896c85f712b4221401d85f6007224ac39109c911de7b883f522e111d673e8edf09323bea11cc2391e210ff6913813c85fb151c17e83fc81f303e404844478896223a21acb57085b48fc1cec4010a020e72210c54324190eae33f8a830d110a9e256928f07060a9c2c483ab0a8a214c2224411895a012a204c0b3015a0a6c3dd43db9c2e38cc0ac8e10812f12d404b418d8b3611cc282818d06c90a7e310829e8783158c2b28478860706d418143bf8072153c2a282a6876b03e419a80b28097012c04b439d8892110c30987da872b2f146238ae2863b094418e438d8b36184c5b0851f11490dfe1d8801486e712cc2cd844104110dc62b7857508f20da61d5836a85470a8c6054361875e20521acc5a319250cf62d185d6867716342d1860918190c9e1f383bf0d210c7640e8bd086131c0c60083c485fb128c08942eb84a212da174c1b517890b9e239800685cb187423784f9088d0b762cb83c105b60f9c17e42db8c3a044c0ca84a908910b4e11f861d10ba01bc19e82ed06250af62258004854f46d4256858907110a7e2d584450676112214cc5a9258212ac19d844484c7116c7d542578a4611da120c45b063102f623380bc83c3232c19c4187830e04420bac17502ee04420b3c36b05d60da20b2c5d1095a4a3c02782e482c31234431415d83c2450a086c2bd05d20682085c1c900bf0af40884023807a16540b285870b0a180474c80c71d3e008c085805f1d3a123c2468e6f1d4e09bc08080e90d0a0b8c3e6405f82ba00f42c285870c02291401185ff021a017a0aec03d148a017c2c285870c02031c74f8a4b1d09043640b91d10ecd042e011803d148a017c2c285870c02031c74f810b1d3a25a440b91d1070e0e2c3b3410b807a291402f85850b0e18040638e9f08b249941934023807a291402f85850b0e18040638e9f08b20c9c240802324ca3a72011c481007a291402f85850b0e18040638e9f08b20c9c0b0810b12d2206440b91b123a220d4190815d1b8e3a9c086803d02ca3a642ee8e97094214fc2ca858d0b0e059c122867b027a054401181130a3e48420b3c5870b0a) (ReplayFast.packedGroup 6 0x317c22585de80cb185432a402180ae00448308021049201942178623041501962cd8065063e05ac2f082af06120d5a157c4f102b205540a98d191a3642047d1909b049e212c10e83ff091a0abc1598b1707de0fcc228833082d7422485190b5049e12340b5815907fa20645318532863f166c17a831f1c0e383c1b08e00863f055c18f85e1071e16042c185f91066480c2f783f7071633e21c7d0810af23e8a18fd0890bb242d2032c2f7063e0194246838f0732380a1c7c15703e20d5e83e85791f3d0c7e84490a3049e12341ab8e0f18be112c2db8faa8493015c0109061002209242f684cb216a05641c74253876217ba124c02120c2015c008831f0916092412985e109e20e642898e0a8733181c62f4253a17e428c2308faa8493122c0ab84070bc207a42c185f9069e4854901824904a630e409182d703a20e6411483f7091a427a1ccc4f10bc23e9c6648cc51f3e0cc41ff848d078a0fbc1f984330732115441b448b899e122c7058e0f0bc213c4289c1431bd1122e1d784070bc2160c90185ee880f055c1c7d0bf0aee3eaa18fc5ed0021008683080570022008418f838f080e14cc31691b1242a1efc23e824f027a05647d18bd1216111f6840908513263e6a1c7d0610022015c010831f0a2642b485290a903d20564323431f8022015c83080210bda0c7c85690a520fe0d862f081590bf90c7e2e3801080430d8418f802107860e3a010c47d0bc2160c41e81e9245248542c8838f18be112c245824f027a05442ed85210041122e8428f9b045203743198151246111f684490bf049e3eac86d8ac6863f122c856907f0bc20c7a1abc15706ad0e3e23e85e1071e38047058de9049e2b1a1c7c5e102ae145c0f485f9242a093c1c7451782ae3e9c2bc908488fb42247078fab049e15fc23e43618c8a17841b08517213214dc4058533237a164413f8f2c8cab178414043618c8a178426783610a2e3814854815703d2191e90a80dd1f410d86267861506c20a0470246458a2e42b22ead06320ce13c42f081431f2d03b66dc80ed0baa335a317c48d06cd171e2cd8a368a271884105438d88e61414452838d0f91122e3098c04815315fc25b40578022418402b80a9091642ca288c62d242a03747d4448b8e6e42f40ac820b0c3e12fc843438f81ba3e6a054c01120c2015c05487370416187c245838f02b21444289866120f91446842909f02d61a0a245c0110416187c2cb906100ae02a439b82f50916056432c86548917381c840851121610bd690483b105ea0e12054c05720c20044054820b0c3a187c85290a90a3241fa054c7370021015e8308011015218bc2c88c93183642f4843821f0d8e38341e184b7237e191c02b40a9802241840548644850318b490a8157050217e2054c42f0b22324c60d865d0cbe0f0c62f844b0cd2093c2e38513043e054458b848b0152123480945c78b8e427a334c65d20fa4214330c4611f35197e70481572106144c32a465d899e195470481570cb315dc2898f9a8cab4214705864982ae1562322c62f0c8a38141e185911926306c854907f049e087c57389e9202a191e0a880a88c8b324c60d90a920fe144610f85108c7f1874105436986d21412317c591009d181e22585d283e317840f846039f5617fe22d83248bdf163c1c345d98f6a1a922e6c6151275163e24083f683e312340f844bd8bc21dc224bc159090b18b490a89f31f5100d61f1803486af0d5c84440518a3e0142203c5e1216a42240ac83578af23eaa008c01102f50c7e12789771f4109d679683f506ae3a320d5c1a3034105ee86d8720802f4a3c3dd84ad0a9e2d8a008c017048a09d40089095211e4164835815911e2424c289831f20f50136027861d02ca12f413d401184ea005c1228011009a419483b90b302b223c485e8459092e42841ae85cd210d01360088275002e05ec47881ab20ea41c422c804d20d21924334906c809b116430f82c90426085c0268e86835705ec47881ab048a1b8a1aec245063f187c164821305df085c45a41aba16211641c78023848a187c16492450426085c01183e306ba1e0c3f381a3236233ac0d0417ba0aa417c478906308b2101c82b861f0592084c10b8e85009b47841f1895e802309d400b82450022419483b90ab216618740ac804f116a04f410b87970cca48bc911827b107e0594850401184ea005c122906111e20044837907520e20134834821f18061edc5208f98809b013c25e906d009a3c9c1f1863c8023005c13a906111e20c7c008827b02f60bbc854417b8ba206aa008c01704ea4184478831f0b0e09141648213042e00441f1817b116a42920bdc5870592084c10b801704ea091425e88b50b0e0b241098217048a426c30389e91c0e05442c382c90426217419f86ed090a287c0bd84f904b61cc423f8ac48a3f0f8c37f91e90fc912f6164858702ca03dc68e83150bde068218fc04f21524914177c6470a3d0afe10b86b8853b416c74283e3035109d600b8609212209d414e863e84eb0afc649831f048a163492290730b1a0bbc246865504e90c7e83982bf1926163492290b708b218bc841430d88b20c9215fc603053b16342eb8611000e1ba40b6830d053a09dc15f81110c1603bc2f9831f08461762083c61f2499005e2ff80172142419483b9095020e42cc25e90ab064a112c22c80072179)) (q (ReplayFast.packedGroup 6 0x8c01a831f20fe0bbc82e431f8c3617742c543098c4e1ec485642ef8f8a42a4170c21f05030c6c388406b80d60a042e29096850301ac011803505c20bbc25483090c320a042c5430980ca4272177c5f100450b8607a803480f70c6c10e871080d7008c01a806b04da01ec83d42b38a56336c38c407ba0b2348403d871f20b101ae07a80231a4209b414c806b213a0a06140829d87221b4c1ba83cf06c509b6136809280d703d40354035806a429a108c61f04d608444fd42818b2a0a0201ac17b004600d4832814b210e187447890bd0e6a162a01ac03500464244478814b0c3a162c159829d05020b6684e839109ca3cc214ec29d20bd0ace478814b0c3a0594830901921060abc85b4281a1621cd4840414b8c3a0b24332806f24b235f408ac275029604540d0427583921544028c6ed022100d63048051006a09d48464035a12201443049061004649343098621006a0a02157c21f05d500d62f0909d0a6e202c79880351d210a0684490db217e094e10f85810b06479c8ee86f280a3429c011906100a2127485e8129210e087c1298245096d094e24e90bd0252421c10f86e481a7060c885407b843a3e72028d061004649343098621216e420c10f805121060bac80c40518ed2005e256928f002e0ab45a88410804741cc008c0d300a2008c03d82af05660044129906102b20a042f090890f5627cc7d5428184a605642c091e70502155c2f28fa6850314dc4058533237a41f42cb827f1e51094e85890b50bc213c40a18fa28023034c15982af00f60144011801105b20b8412985e1041642242c382f50f560bba129c2d90a66160c8d892030502094c9049089096a26fc80f428182b20a042ab8de90b02479c1bc84c506f90bbe85f84c51c1d0b8606982af0566175216cd05f216242d4840821f0bc2160421f85830e7609141709203202e094c5ee811f1c0e02641c586c28567008c1478010855f008c0b980108333091404940d380a2008c008807b03324174852907f02b20a3c85685e101a50a3e30b820a850316048f3847c83330044034802282e7183c10540fb89560eb491f8195258101f60498665048a0cba03dc0110046186c105405180460044028817a80d3186410540518b224942011c01100460144157807b01f601a416c807d0566132c0ac9089217e428c22c821f03322bba03ec07d050101a682c9097211e41ec2f0815900d103ee91c801080fb13c42f085330b0646c4901912d00fa3e8c4f38f8080fb26a41f6827880f70abc0118051085e05cc008828f20b2018c84b908f0bc205642c091e700f626ec074407b8bc2160c90185332362186c808840507ee091403d807d09021a2434280fb079a268a147c0510046173414742d9885e419c05584bd20c50abe0118051085e004416c8063212e178415782ef21250abe157909685df050c7ce42d98046014400882d9051f0a0427885e10a6e481c896828e85b3180c157c5e10a6e152c90388870ba60fdc22584810d6e0cb436c86f10d750a3e3b88fa685030c3485f4051804600440289059211a425c30c85e10502423c0ac828f20f61e1c122824d20221f8c257844908421a22147c0510022008c82c8281211e056484b85e10c5a1e1c90a824513760bca140c0f5211905ae10e91aa81a716048f389f31f410146011801101a6014426590ac80a3008c00886192472162c03284a902d60a042f08050850342fc84490a3050242d20b5c16b0bc20aba0b5d0a3216a0a3c0b542af8c320142069c0d301ea09d685690990bc209d2144c10104de226a07ac6192499034e2c687c5025a48dc30c907f20ba42b485485e1043e160c2c091dd23ce15ec4579015068e3812032c4ab0c32150496040238022019401182890c4e423c0ac80d320f648e425f909280d3155c7ce402380d20044032828901ea0abc01182d883330e440cc83cf0ccd0b6615982d908b242da16cd0b72106173c84e41998cee0662159c30d21610abe003844b064903d630b858b2472008c18690b102b203d43418fb10805008e049835d004611648584289a0b20c942258459000e418a032c01100d20194846905d214a0a24154d099072213947964289a14a056430b92390b1642a4144907f13fe087c80a83f1048a100a144d0a501a7024c164824505de49c2032c0690022034c032908f049241ec29c8f9c80cb004403480d300ca013c91c90af049242dc84e908305030e44243419989fa0662124c35d012505ae16c869681eb42145468a0e81a74164035d05f0c2e162c16f829c80d3189c00840658022015e16f804e8043165c17a4011a0e6004402b8021218241942f08065210e01a424b90b280d3430484385e100d242ac278806b1c1a317c225871a80d7421c86081570bc21212034c5af2182178403490bd043e01ac7068c5f08963ea42e4862d158e0a243ad8071099a03d2035c1570ae101a686085e108e6317c7d4853f1c19019602b802121821784832801100ca42f403490b302b21442034c5e100d242ac0b584f10bc2055c31685830bf2485444482450246085c10682ab0a521afa034cfa9045201a470683c318be112c31685c9242a1a2c359812280d318841404065a18217842cd8615057642ac0b984f100ca42cc7d481590ba618b422592150246085c035806901a6193c1548bc313290196032816b9c1a) (q (ReplayFast.packedGroup 6 0x40120e1d19906ba38e20e0c65b240606ac3ba81c30636213c3cb91430a3a223c7e8815901b646fc0e081bf0446089c31585bd0b7210543878ae48357223c22583e4834b0c6c3cb8597026e1144447844b18ae103c09e83cd237d06760ac91de833305640cc813c80bb196c901805d02aa02948bb851d1f9a087c1ff91be82ab0c6c3cb861f0592024c10980e5848a085c8d78749037a06aa02ec65b24061d7c18d87bd0f2e165c3a9805d111e112c62f800701ca14747e6866d043e1b1c71840e5a26245f41ae8e2e80bb165c3a9831b10e61e5c30f8c1b080603941648093111e40fc68e824504ce097c22586ed008646bc0888c5f02a206f40d8805c805718440b640278056454c0158ed300563d6c0158155034a029432d9203004e067428e915d0a72449a0cecfcb1fba3f8406fc159097d009e000880d014a13cc34187470cb6480c3ba858d0ea6223c4328481004e0a340ce88011fc5009e15685a308a60e2402583ed01be009c1ea41a58cb6480c228803d034a14741248fdc834b09248ae41558cb6480c447844b000e2fbc8a740e7982e1cfc61f40bf8592024c1b08212817706ac3a44087845205ba01ec61f0a8500ae04381a5005602ec7318ec1043a14e43638ee71b9a168c1dd82ad08d6151c01e88f10ea60cec20040bb87c60d8c18c844b0002203432d877506361e3405d810307aa102c7f880c51582118c05f853b01cd02ee1f1831908960d8c338874106361e3427684e701760314560802f0212105c073c0070986366c0f188310ca2039a05dc6830e8e0c6c3de8f0d1f9e001c7f988c3100e300c8df8721017604e41e98040805706947748087034a07ec0158ff1158205548c441a58cb6480c04384f3034a44b473341a58002203432d92030636121a0aac2c92459039e36389e1074d02962238006810f029407384f31db62b041f1808722d9039e2798fe6814b196c90186710eae0904052821d01ce17fc76d40e7a3ea112c22d8467000e45b2052cfe71cc2292c1f18fed010f025418c402b8916187c32d92030056021c7278a4b059205b472940878ce21d5c30f84e3062e0aac043821723ea05b42ae402b89c61a9c3808ee90cb61dd4338875709c606740628317017e0aac0738087042e1b1c3a491bf23ea01b40d2815508be00ac052448b9fe2196c901861f0916292c164816d1cd1122e000880d0cb6480c18d84e3090f0f8c1b183d507160fb46c084a28483121c75f912b1f9a0f8c12044878cb6480c243912d0c3e3b6c56082c902da45b2243c61f1fce292c164816d1fd91216126876c88fb01141cd816308c3343c33844518b46041a1cbc44b000e0e5a219d15510b2455a213c33501f9108617383508823486c6008db083f3010c0cd91be80bb163430585f700ba07e20f5c5890b0a001c374844b06320f7432681eb034616fc5768748879b085c1e64407849e3da2201c5a122f10ffe0ac8fe887fb1ba412143cd848a2a4a1e2c5391fe10cbe19790b8878742e42d3909c86630b640118367214e0df483985a906610e6610f8bec85b30b640bd41e58dc2217c0f2438f85b202a42e290b4868f109c90942d980460d9c16c832f8b5241ca16cc02301524184197836705b20d1c1be83790b0a420c85c90911f4a087417390b7047e1a3445c811d1e620fd45b4437d86f242721a3c589059201bc3328297068e16a433c906b0da20aec1768242868f01bc33282970592162468e82ed068e49640a280f302210d1e1a3906a85b30b641bcc5ab20e50d9e19790610492420c29c8fa486c3085c12288b4865f02a485743058452056445f91cf060902a601180a9065d0d760ab91de865f168485c85a3213a0cbc85340a982f6008c2d29073004602a42d090b88153008c83085a10b4a02a41a390831f4a0d5e127821d096d02a601185a120c216942c4909106ae420c127835d01523e921aec585000e1ba42258fa5043a29921abc66506830d0437482d2868f199415d82d286830b2468e806e851f0eb4947802501621042108c38b07ba1a42011c02302f501ae1528196806b126438e4023806a0a3c1089061006a008c03583410e6e0b841a3427fa45e202c13f4347a17a42a484f832d1e6501ae011803520c208441a0835300d6013a1a0c63f055241f4843907f091a1c747944211806a0a3c01a82f720c208441a082a92106165c02790b92032429c2b590ae82fb072c0be4211a0c200d417b8211215e0d0410f896b004238221a0c737216d0846011821121050cb6246871c8553187c10541ef8c3a059201ac035212101ae38f821f14e500d60bd806b006a189c7988495215d00d6011803500d60aa4830832d03de0d0491c909e868333041f18e8a865b10bc3e285e3068e4a1c85f83410bc20cb21a3d0890f9e4212154c06b20c2008c136909d004600d40e382a880d700d40358331a1720cbe246871d1e61045630f82c901264964555825d022901ae830909d00d64242196c7190b960d9a18fc5e1061309e429b83ed240e163c5ab41b7841a06dc5a242ef88b63e92035c06b21b61b4a13acbb7043a1d2a0f6c3e30ded01ae01a802305de07b40358023038e42da0f6c2c90126496430f8aab04ba09d446681a1021a05f40f642ef820e324c154d0b700d74a1c8414035806a01ac846905d0612429417782a8812f09cc04b42ef80d6) (ReplayFast.packedGroup 6 0x4e403b8025076209ec08182bb047e1d141bf846f08da035c34f801d03ee05fc0f180c5144228745158a29049e091c067417f9e263c3c4ff8f0281f703ec7b241538012009c30e80af02a63d547848f4500ee08747af824f15ce46ac78e87b702fe479c57f8f5882a702bc0d38009004e04e40a98f4d043a06940df41e39ca228f472441bf95ce3c7a0d2c21d0c3a46d425684fb088a03e42258099125e39440ac844282a70024013861d027201dc78a8f0f1e0e093c0ac823907e104e67a38f0b0a723d8a081cf511e963c6c0ac81dc815f00240138137020606940498665052e0b2430e80ae8207009c09b866501260a5c081824306660cfc0e6810c820721640e040e580721112004c1030012009c30e80010fee03940a983f510c61ebc2408445089604e47fb839b1be9054e34191b102a606fc0ab81e3137e14e48008feb104e3e3a0f1c31b0f1a27cc7fb41bf82a61a0c8d88e37137e14e46f88de7104e37e2072c683236200043fb81030012009c0df836f07ea1ebc07281570f361b1c09e8217048a2a4c210845681cb000440683f50c3a1fdc43184810892138c1ea83dd0f5e0e2c1b780e51c421a441e541bf801204dc0818191004e06fc0ab831b0f1a1a0c39e81e3227a3f4c06e91430576449460b8ec483c7055c30e8d55049245c47fb885b209a038404d899704b610220dfc1030012388c1248e3682070024013861d034e040c34191b107ea1c742408445089604e46fa81570bae477c2d090008207069c00480270c3a196c38e8775090211242718103249e20341fa861d0e3a120422484e307aa0f7418d878d0d0646c41b785af023a078c0ab83bd18721b1c09e81bf03460b5c14183010bae16342fb85fb0b7e1b145fd41e381ca388a0d3c02703c60cf41a040fb8c3a00ca004c0fb004e187434191b1001207ac1fa871d0902111422581a702723fdc4df8f8e82730c6c3c686830e8e196c8ee8759043a27cc03984b7040202d409c8040834f18740f5871d0902112427d84f9088a112c32d875901f2096c16d8203034e14e41938fde84073fdc1018ef083d71a0c8d8861d02a607ac158807722e226fc29c8f8a80ef01dc25585a724110ac634191b1232a26fc29c8f9283d7054c32d87590c3a07ac3f1844b05623fac1018ede8563009403b41eba32a14e480041538d0646c412791df096e056410e8ff6825b08744ce80f88013196c8ee87750a1e203430e86a70b5e04b41fa871d09ca12041c584450892138c08183d507ba1d440f5800902a6168442c87530ef61b6c3cc871682a7196c8ee905102a615ec573821d200907ae32d87750c3a120422484e3020613ec27c84450d4e002407c825b08fe21640a9cc9303d6458a004c6832362196c8ee850f10ea093c5c991df092612dc158815102a6002400f835d83ee1322096c35d025a0b4e2d085d6825b196c8ee812d20a212142bd8481055a100c649917c825b16bc32d91dd0c3a093c1698c030db604b21aec61d02fe0d0616984030bad0b4e12784b704ff08747f540fb804e03ec111827f07ea1874927871d09ca2034240838b0892138c1ea83dd05a61a4489242d387220f8c761427f87ea1874927871d101a120422484e307aa0f743a8912504830f8c762422381ca009a0d3c3f5034d065624c82551585063e193846d032903ee01381e30446063c12086832362187489e815904fe169c07d807684ff40c48ed9144848318742568025088a112c0008ec5224a0f8c3a7418f804e187409b86650592024c14b80af844e090407b8337015e063a120c2df07f1063e0c78a1e844f199430e80d9095a111425382d28447009c89780e58cca024c16486832362039203bd2c109560ee403b844483c7009c19e81370bae168489781c18cca18741a041558776168c5b341078b4e1e5205fd14d0ea238b2013c0bf1eda009c0aa80bf0c5244dc1e29182804f055401380bf0cb61a0c12484e50ebe46c41c581070592024c0808245208a04f4070807f02a247f40e041078b42041a0d5c27f0a6d05560aa80bf0cb647748c59137049e300c8c48611226e093c5c98c03055605b48c440bf804e02fc0d581e3111e112c00380df9ee23d3406f8f7683c7009c05f81ab038709247b841ab8c5213cc3178f78817f009c18d80010f1a20340aa80bf07ea139427980a507160f541ee83d108960d54003819d224a456c2f39160833b165c1b240bf804e000440687f707ea058427284f3014a0e2c1ea83dd07a2112c1aa86290b1a0d948b140a589e61daa02ec7d9014a315a013c05d004e45ac05f830b03560c6c3cb819d226d070609b815707b506768c1819d231506ae18584cf226e462c3248e34817f114430f80bf23050176013805d0b2e0c6c32d87bd2406070418581ab03c6088c32d920306361ef4447844b18ae070c28e8e5d0cda087c77a896b1ba5070e18d879703863b1a111c61102da0aac7628b931df5078e1248ef08383223c22580071dc21474730405d804e01740e0830b03c6088c0d58f771ee23d3428c8f7884471844003816d08960aac279843710361dcc0608f1083c713cc228803d1ee23ddc0ac85551e21070602e8f64834b09247b140a58896136202ec0270b2e0c6c3cb87bd00ba0c2c0d281ab014a0704447844b18ae070c336821f237e1b1c0ac8e3a8387070c0ac853923be))))) (q (q (q (ReplayFast.packedGroup 6 0x11b4153804a802f03ec029801705be348200bc0fb00a6005c2d5827a802f03ec0298017038e043c7a685ab0c3a082c08785ab03de40c404f84810b560c6c34188732286451440f8b37071609145928ba307da06f42968330821f16ac30e810f041616ac0f7809f09023c7c7bb8f39104a3de2087c5ab03de013c198810f0902070c2d582d3204d070e2d5831b0eda09440e1401781f6014c0e38017227a005c07d81e300a5027e2d58b57247e100428087db013d078e2d581ef048104fe2b2840080a70c0407d85ab002e04fc302813f00b616ac2cc81b50b1634b42fa85f70a4e014c58686ee827f078c309813e86033a6c39041e386361ef43c685ab0e4217848d0873921e5070e87881e3233d04b62d3884681f703ec09686190b4e180207dc1ed0c3a04b407d81c30c0103ee0f680fb06020b9c881430183da03ec18d91170f7a445488180cf03be2f447e240fb83da04b4180859d06a61ba407d8007190611c40ed4301a22a3ad41f187a31f8909ee30e8600843314dc9118891251e0e2c1f6835b09be1c62096c1ed025a015e2d38056819f0094067412da18a04b410c801706d2440a10cc01703da04b4889861d043243dc0e1820a8433445c30e831b0f7a219c88a821f100e300c31882ab0db21b440ef824511921eea096c12d1e7d073e8da87bb11920c44368412da18a43ec0e7827b03da445c180865b0eb20cc410c861d236a111427d844b025a3f1210cc0010fda187422284490896138c18c832106b60f841f1839f2056196c3af825105d603843d3807f043a086c10c923a8603001c21d801c839f09ec0e790fd0ce20c047e041cf84f607b400b8355090212b41b0831b0ce21ef418081cf18050d8688d902d04a21db419843558c3a19c4222844b06320f8c5598eb684f7005c88941ed831a1c8200bc01719e6005c2c985a3009e07b413d84e9002d09ee13d82f721ed07b613d80170b26168c56e90ff0bc207b4755427b802e33cc00b85930b46013c13d8355000220342d1836111224a3c1d783ed20d6276c882436185ee40a21aac27b00021fb440685a306aa0d848178ebb11220f8c59343618b46276c1f6928f205509ee1b082f7220a3cf413d906a86c303d432d91dd0002203434180170b460d541b08f431c9a0f8c141436186c209ec88e436184a246e44be822f855608ba1aad0791d0e17840f6434b853e22cc24082450ed9005e2d7833d002d00862d5802086831844253433b8b3e0e520adc35302b5045613681148513186c144431387660cea182c4ad077d0c061148a4085af16943134141828206b2085c1cb0215071692c81c48563165493b428f8c321f0a07ac5a101e90a0e2f08ba4849316a42f142238b52263a004c119001102b629880ac84070a5c18940ed8446005c10180ed0b560a3c89e85ab06d2092487682e1233509262d58369071e15f41f684190483090481290eb21d23edc128884084830d441404203840612b407685ab0869080e00b8223227a465c1c7904d056e21f47b841e3843e1c42076d113002f005c0f1877f0b4603b20f1cc19002f168c1248223002e0e3c79f818d03c61b4c86341e3a1f60adc43e902a831b178488c4017802e1dfc0c640178ed2168c1c7801703c63ce40f185a321e60a0c12082b710fa409a0f1c1e30406186430982b11ea63dfc79182af1ef90ac67a682b70c963dda0f1c5a30406184c15882d7228e0c6c3c687bd03c50b5e12082b710fa0b4e170904e8483178412086f681a7168c06942b1850644a417091668507449415b887d207109ee15b887c849312b42168388844704a488985ab1166091414f88c109020e3c826876d1ee1080e2d1924c8253168c09441f7a0a61db47bd41eba47e4a3c60c839c831b16ac0c641e38de608741a5418d983203b662584a51a762f04200841f031a03b20e1c5ab21f5070600390ee837f002486f419581c206520b6c61100120e5c0b6843705562d620d3c44b1715069638d8c130dfd0666447833082ff087422d887682e317ac609888e82b7231c0b8845b2271054e46891368207490c39040fb800e1ba4225815b0be5037e774918915823fc206ec001101a0f8c1ec91e9063102be246848f207901f622c888e80ef0fd4192800109ca1c744068355086100260048330804f108c2f9401da45a106c37a400980120074111802706361e5c07d8f1f1e9a28f47b84027844600240578026803b002406e8027003a01dc30e807d02061f8c7ad847301bd040e08182bb0e8a054c0bf8f750a723d420bfc6710eae297c2b98ca91e960c147a741539e0e15cc78a41398c3a165c19382e5000a11b416d41039e123d141ab8f5e80fb007400480010fda009c03e87e308960d6c1c88f7080fb002403e40dd8012070c03bc009004e04dc03b80af85a601f67bc8f1106ae3d3203bc0d9038100760048027003a01dc0ab8003015e033c03e831b0f1a1e5c07d89f306361e340ab80dd0d061cf47a781031e363d2c2558abb0a0a3d1207dcf031e0e26fc78740cf8c3a46d425684fb088a03e401c9255066a2d52057c33d00ef3c2c18d879700ee3d8c0cc85391e8d01de0ab831b0f1a03747b38797027a01f442c8407225d00760048027003a377c6eb80771bb60cf44408de1147a376441385791bc901de124833d1bc1007600480270c3a04dc0a980af01f6) (ReplayFast.packedGroup 6 0x449486a819f00760624083403b80763cf47af80251ec100ee0cf818902aa459415b81bf018609e4316915b007648a406d9102837f1dcc2a5419f802245647ab9121220217840129157002e40d40b6c6c11351005e1268016814f01f405385ab01bd05762f0879481bf06243ca40a78022025e2e2915880fb057404b80df00fa0ee430b85a7249a185c2d3816d219a029c813415da1aa025e03e86170b4e493404b800921f6057406f809700fa029c00483b90c2e169c815816d896a26a469d84b911e20eaa0aec0970012440a04bc0df00fa05b42d381ef0b4e025c94385a7002248e40ae416d80fa4494690871f043e154a06fc01121be01f400481cf002244dc00885a711e2348439a918880fb037c235807d055a12cc20085a311e20c4a06fc0df033e13cc0df90cd03ee13cc0fc8011218a05b487841f989e6071c0fbd0ef119e3a8a0dfc009037e43ec2d581ef89e623c48a188cf1d8906fe00484f3037e07bc88a84591496087c40b8733222507be004800708963ad41f189d0837f16ac94384f311e23be41f18a3b13a1067e89290d5001213cc0cf916122c6456c10f895d08ba3f7a06fc01121be07a40df80de839f004488740df8022037a0dfc011039e06fc0e390c2839f002400881c7221d01f6008807d055a11ac2d183bb059e15d45ad407d839e00440f781f7226e01f48a141f783de00440fb84f3014e05748289027209a116410f895c83ef004486f815d208e0abc8c541efa1aa44940f491612072458c2b5915a83d300448a941cf8022073c00490d5001243340049027014e437a0e7c1cf038e43ea0e7c0110056071c00382ab221e40ac88b844b17e5067e0e39102831317848b240d38b1a034a0b2c3e30d9505262338d02827f112c3ce40538b56014c5ab41339b560a4c37e40cf913e2e4a048c21d056e27f203fc76d175214b202bc1930a1a2d1a029d23f027e2f52026cad30f1e330a012c5e1056e47fa00bc0e1056e13dc3bb4011804a015c0128011002e04dc02680531aaa187425680cf236a02445a384f9022e096c23f40538cca024c1648231029209f2026c0250022005c09b805300fe4144026914480ff02b403f9030815b093c08740538b32187425691b509f603e412d8053019e1dea029c33d0c3a1ba40568052821f16640ff40ad84061302029c61d039d00ce09982f10269009614780250022045c00880250c42014c2cf8033000a140c3c0809f836a0bfc0af929503ea2bea024c3b10fb20d1c0244053802e004401281ef00a640e403f916280a71c842f090032342215477e4025821e00942d3861902ca0712012c19f004a014c89280531d36067c25682190b120622029c19f0ba2005c00887210252070a012c5d1095a009404f85890892014c002409f804a12b491f928f013e0eb469d854f015a02420c4c449031211120cfc10f038901e603c835a8253093c0ff410f8602005c026801080ff1ed403f404d8b32013203fc4b123b5013657382170645004600b801100123ce400b8011021e01340048137044e409a026c28f002e0044087836701c21a0c3ae831b0f2e002409b90f104aa30b48ed807f037a0544164804d013206842d187f503ed043e0088057002e0044087800921e2435486680090ae60aec0448fb8821f005c008810f0012187481384ad1d4611141f1880e821f005c008800921e20cf400b801104aa002483080e103ee0c6c34187970f7a1d748668c2d23b646e403f81bd02a20aac04c917480230a3c0f5824102520e3409482410022188400b81e9033e052c81384ad236a2d1c271844b021e43520cfc621033e12b48da8b4709c6112c12e82650dbe05640fc42658b6205648af82b91ded09762f0810f0b6205648ad419f9842067a0f4c1e903c5067e2d8819f02b240da120c0110252188427041f784aa0c6c3cb8e1319c6439a094c12903d71c840e1c5e1234504a600b8129002207ac0f181e9038607120f5c1eb03c507be6aa81ee83d7005c09480111aaa07a40f581ef8c4212b4386809083d3095400081e906361e5c202919683d7308481c819f8c42067c28f81591cf504a609480118602005c00881e30a72009e62787208023009c00886130c4a019636d858a80230c0400880170b4e009c03281e38e42052e2f090f280cb1c842f091a30a324682013c5a30dbe1c82008c0650296005c09b8027060200440e24027895a174491f8891251e14042008d3b05f6153c3dd8091053609dc19983370dde34b4013414b829612b40f5414b82960716610872082970c04008801681ef1c84076c5e11ef500465738011043e3dbc39040118e4e04dc87982b70021027e2568025075a03e420484270165005e07b85ab013e005c310893a818f097413281c502220bb4102409f81ee005c04f85ab0532052a04fc01701ee18842d58601002e03dc2d58515053e12043108489048a0b640fb80ed0532082c2c580c703de0d2c04f81e283df027c0f741f78bc207da0f7cf5f0fa23d720f1d03d0fa240ea07bc28f03da078c07b80cf2205078e0f6801701ee12b45a383410c423554048825b06a61dea07bc1ed002e199404982c9042e03dc18a81a111b6068c3a490c4809b013404941c3895a2d1c31091b5241a009418241898896138c087c7190b020fb48e8855b070503ee31080dc813f0f8c26340538312)) (q (ReplayFast.packedGroup 6 0x223c1c5844b002905be7519061005a43bc7dc808902dd07061fa827921e506fe12889f681ff185c6e085a904e603fc111829100d6023a0dcc7f7101a1fb44014079872614cc8de8377239e01e20d3c5a50bad067e0308c250325065e22584590381060e000880d0566276c879417f89e618ba0bdc5a90c3209cc25787fe81d3168414480e902021a6c34c823a82f311b4009416d904210420aec39101d5056e1cd872881d719c439491d109050196928891a808f13c408d403b808e0bdc01380090e42178401d919d0a72402201dc5e10c9200240fd80d31c7a05642ac4027804e445c01387210b56011c0e182e10e6e467a013c04705ee019401d80eb004d028e2f08f4280cb01fc013c02701460194018821d0213117418d84b70e0a219c3b140658146019401d80eb06b24452075c21d12d6444a051cfc500cb01fc02382f70b560b84032804706a616ac4e6927d1ff101962d5803b006207ec069816900ca087c31d874b07e20aac410885110d209148d386310d920a441c586d9032e104c5928335090230242a640658b56011c39b8ffe80771c840328047006207ec0698e19043a07ec06985ab05ee1d2c0ae803b1c6d01960fd80d31be9011e032800900620dbc075815b02da17fc8048325089a17fc0ab85e109e216042fc85370b060d3c39d91e7049609341239207111222bc61c83f7043607f40e880470d7a14d424d882b2542159c0518109001905b60fd80d30bfe37e20adc649001207ec06986d30253178472040eb80ca002407591690bc207ec0698e2902ae155c7f140eb80ca192403281fb01a600242e28e2a80cb04a405480650062056c07585e10bfe3f220adc129015201940188359064a116488a41298152440a08dc4a10e3102a6032803102b6046c07585e10152143c8f987ed0902104c1c58c871df9046e018801d01520d6428791f30fda1204209838b190e3be2075c0310b461e54054406580ca03ac08d8031222605fc7e2411b80ca440a075c1fb01a601940188e150bfe37aa032c03102b60074094811b0b5603ac03286df0c22464a094c03102b600740fd80d3025205762f08e3f038e39020adc031023616ac1708189038e458208dc5ab023504a62d5803102370dbc3ca815481d7141c4b580010ce21e34427821b0fda1cec00740e79e26071c78b400f82d20e845d58c3f001e16ec0758b6509dd033622d85628063004401890de81970044219403180620044004808b811a1b4a018c08b05ee00c2045c0110196022c00485c5230d032e045800900221c8429c85e11fe9022e04581ce814f0f8c073408b8b5600441708721011a071c8c4403183f600c203fc5ab00f500c60f4836f02aa073c00b80a700223db42d5808b05c2141c287878d0f7a1a0c33887ed0de61cf43a0812907c601146438031063200bc1c5811b019a104c592800d019612041f6807e82530044774408b802238d2024c0490115005e06980172105034e069815d02b6005c2cf82f506de04a41e1415d802e0cc40bd415b81a6005c0ad859f06f20bd20adc36f002e05561be802282a71c8419285e104c5034e069801702a60bbc19241538022429a069c0172121028622d85d280bb16ac13a4049855a358c33a80d2807711743fe4021a4f649f200ec5ab250d005e00e803b002e133c2cb802100ba3a6c00490cd05d2027c17680490dd20282010c0110b2e11a487d401d8076005c27983b1002200742cb844105ea0dac02e87d90b12112c1ee8437103620843b787bf07aa0fb41c18843064e0824259854900420ba44698048804300840e18d5b1841008600486d719de43c200ec02109e6133c1d880110b2e11041b5805d0fb2112c0c683dd086e444c88b832710361dbc1ea83ed0706082442184b3003a40ac55191148077004489b801102a6005c1d881b90b3e110401d4153802e008426780112306443c1e290de818700442098b250a8e0894200407d8bfe400a00bc017018601f2083cec702b613d2061c0111d8a054c27a407d802e4492012c011226d005e00b807d09e6030c01285a7108e041c3bc85e12342233c77e4025802e030c297807d004a05540ae80110a5e1664279816d0252467c4678efa82db178410b80db0ae6468a0aec217002213cc0c680db222a233c75a415596be13cc37f83e31d69036e00381a70055030e00b802500fa030c2d3884709e6036c2f0877922ce3b64297821702de3f9206dc017004a01f408380c3a20602b48b1407d802e01f42d38847002202ae390808d8bc2463203ec025002e004401dd10f021e30748874025802e16640bc4017802201f401d80170ada023401280ab0bc22d7c87d40ab800220848968fd8804b004487c84cb2275005e01d807d011a005c01285a702ba169c2ff888f08b248e48034025811a00943d885e116be4312012c03b00fa023400b8025111e116c7df4025802e13cc01288ad05590096012831b0f2e17fc80491df02b23ff2012cebb07c6274422d8fc8802f004406180ab21863cdc8728ca1002e408c012816d21c5030e06187b10b4e0044777923907c6463c3d18ff481871ec40089111232215cc10e8ff4811b01f401d808d0b5605742798efd07c6274422d9002811b0234053c01121bd02363d880112319022e00882ad077611ac5d38d6303060c3c04582948077004403e808d014e) (q (ReplayFast.packedGroup 6 0x3b02048c0011042450c52591248113389470f8a4b1c35021600e9137001a00740009143010a2034006836f03de010407f9146810b00043fb882102c214747eb407f82c2451203dc0412341019609b833100460b6419790a71e620f7c85d405d879e0dd2028c3f50002203444784f308960f5449684e4803b171400e404187ea276a016c4f70181007600e9003003a3dec00e800d2176009e10e831b096e09143c689f30a6e05440a381bd0e5a00fc610401d803a3c4400e807b0b4a08748df8de302d23dc200ec331005a0074006800106361fdc02080270b123fc4431848101ca330c2a28b5501f20cd412d80b2804f3fc430e817b004a098413887bd048a300c57882ab004e34740d181a103920142020c00d005a08748df8151007f1a0c3a3865b0eb20c6c3de84b7040209140a381bd011e026403680b507ea0102016c331001a196c3af802d0b5200fc80081bf1f1d00fe2d4821d06361e344f981510d061d1c1b784b7048a051c0de872d07ea1c7401f8475008a37f2016c07b11e20172013c78d004e18443748d1c804f3fcc0d38120803b003400e8331005a01942d485a5004e0c6c3de816b048a087432d87590f1a27cc0a88147011e026403680b9018a18bc77d406586361ef43c680010fee01ec379821f004a09cc4788161200900b618d87bd04022bc410e8245004a16a42d28027a00212347fb815b1be900960a7808f054a02cc2b284d50cf90076006801d066200043fb80250b52040c0b09050804b196c3af831b0f7a1e3403d86f303fa02147c7401d801a0c6c08187bd1b5a3e3a006c01d001a009486e905b09ee432415b8fb3062e3a7200ec00d002200748658025063e433a00ec00d004a16ac018800f8296011c879400d801a003c7a38025226641f427b85e119761c62007c00d1fd6003c09b809102a9003e006802522f50036006800f004a3d4c2f0801106123d22006c00d0022003c89b400d863e003c012800d05ee44a476583e30b563a6c37b400d804a003c8a080171c4e3b2c7ec804502d2004489d865b009625ac341920307161cf4209800d09022f62007c5ab004a04dc007802d0062009c186850700021e343de8a9d0de6112c10b832b003a4682016c02d0b56004401281ff0152007627885e10235003e018802d004a01fc00e80890b8a16ac09b802706360004338878d0f7a213c3f6873b0de6086c00786db00c9022606985c51c8101fe2e29164805b00942d58137004e1c842f0807f05c200b4803405390d20414532404b808a118201bc0110b223064625837116b5009601b912f006e00947a68011226e014c16b805306b2420c00b88a709022d5c20980b1076e012c8a29125228604ac8184053802e0044029912103f244d470f80a71d81014e841801700a612044534025806e433401285ab0e6e420c7629143010e3f4a033c21d047d00de01b90d900ce00440fc85ab21aa000441087ed152e071c87740679f7200440fc80d300ce16ac39b80ff21de0224709851b204d019e2d58737011243c400881f90b561cdc08490ee80bb0b847ff4037806e086401b80110d4e019c02e8f091e1a0074073405d806201747ad4067806e04dc06b821f00ce16bc01386db0ea5019e10e821f01a6071c19c83511fc2029c03340d78b560a0201bc223006e035c2d2873705c245da06bc27f01ae08ea01bc0370446035c13f824b01c618441a18e2d12d645c2071c24101c6091a125cdf112d63fa42d2873705c23fb201bc037044508ee6e5896b1db900de30e834301ae08ec01b42479c5e25ac8b9423ba2e208744b58e2c806f37c47f4896b05ce00da06bc0d704763b7a11fc0070056112c1558a2c84770cc47f5821d01c645dc11d916a81c70cc48b5808789e6021a06bc3310576038c11f8f651dbe0aec06b81390b2e348482082eb22f9035e7f580c5023a0aec26d813905ca165c690804d01ae22e44f18a231456038423b868d084909062d2807a8447088c76f423b89e6036a113c7bd15c200aa111c223229a0cc413f8feb012a24ba111d1771dbe0cc47f58ac12299086609b830b004d082600890d88407126418e41ff806244820f0c3e309a5048609081e1024902a609b80a9225107e601890ca83ef13c48bf41efa25e40c433990828137026c20641e98c2a12220cec3e90339074e2b7857508f107462d58114839f00042af418f88b61df20c1c5ab060e07d4696416f89e60c5a00fc16f003e060c86a8f391d460f8c18c843d0e39060e0b7801f030601bc33282bb10ba0436199833f021a0bb40e6826d0409060e0a58f3907ea05bc0c19060819f026c358843d09fd016631086e104d60ea46b38d4701aa0aec121401fa19a05bc0f186a71a723ce41fa850f06361fdc43a8797031e43540dc8e13039e03d40d390f1218a093c2b980cf23be3e0c43191af02a2074c1c58493003e01641ae41cf874a439a0c7d0cd02de078c30e818f068637047dc90c521e215cc15d8088831f3ce40b781e3219a143c3fb83f50c3a439c431879b0902384c661818f0889065e38e92930e3105be0f190df02de065c19241c18aca151c2a7804a82df437c0b781c1204e123c79c83f50dce43cc04982450e1641820e0cf39039e43c413780930381073e24681610fe6480c432906082df437c86690d51e720fd483084f3243a43c40b790c51f06) (ReplayFast.packedGroup 6 0x45416481450049006e00e801b1ed900760068249003600748c54025869a068200ec01d003600941fa808d00ca1c6427b918c804b003432982c90126031c0e480f2803b007400d808a803b006c00681d122d5006e00d800d003a0094013803500d209240508f14806b07c47bd4027801a09b40134025803a009400d80371ed602847854025803a00dc076801b001a009418485ab07ae00d2012c00d049200dc00e80ed009200947b44049803a00dc076801d0036063c1a484f11e2d00de00e800d03a23d9200ec00d0492007401b8027038602940324037865a0072013c00d0c3e024c1648213018e085c0e480ba803b007401380370b5245e201bc01d004e00dc0064027801a074412481ea803b00742d58589001a04dc0aa803f004e40fc048826b00d500fe2798800803b0074006803f0092358c135807f207d00fe00e801b001a04dc01f8071022a45ec81f809104d6160c2448155240618546a14071801a04dc0c181d10b9a05540388c210f2901c6135869d0f4a1194038810b036d00fe01f8037822a00da01fc1d1063e04ac2e691a0803b00fc00e85ab001a009c01b401d807e003408a8037001a045400e81c4807f1244044803f0b56023a01fc03f0112006c0068099111604ac0fb880080ff124403f4099892201fc5d186c902a20604085847b041900fe044803f001902462f0917a807f173401f408f826e45ec3d4815481131244006809300ff04dc122876d02a901a61248f7e806b3c8c7be826b03d1006e01a801b22a5014e1358092803700d47ad8053003600d4034806300ca0004317880d008245a2034c00d059227ec057871c806b006c03480ab001a092416489fb1eda462c01a904680d71b8410a806b09fa0792035c26b02160a84047406980360034124806500d203dc16489fb0ce63c7a034c06b0b2e01a40f5406b85520b242c289fb00d21c74247905080a70924006402586123dfa00dc025003600de2e2917a804b003400d802500a6142c01b4025801a027400d802500a7454c2d5813701be0552012c01b0156006c0f580250036165c234800d0b56173401f8c2120a6413c27881431f1d00fe24888010d06000418d8705107621b43c6862d0bc214248cb8dbb1c82468427585e90d1a113c1d18bf4804b16ac006846504d61a740e4808f0d9211a4035401d8b5609ac012401b803645340e8800c8037006c006916b026e0aa42d4801d004f0b244fd903e803b0554000882110ca12448bc401b801a187c2d5820a80271fb43fb882c801b003400f8005802603dc00680050026006c7ad81a71ee20e4409f861d088a12043e3401b80263d3400980f70036004c00e800d00ca3db40138b95004e001c2258f7107220d6c3f492030ad1009e01385a51ac616341228f77043e11643a58052804f3ddc7b88459043e1ccc40b8a4a8037004c0028f5a802700fc0138013001a0dbc67d801b1d361b4a00dc1a7003500fe00980052249009e009800d000a0074032836f19f6449400d830f037a00043fb807f09a21cb4818401b86ea0e4489e401380360034002801d004e000c18d829d01121ef43c68012804f0c6c3de878d004e16a491c803e804f0c6c3de878d004e1694291803f8e724582013c71d09020c6c43380270cb61d6439081891fbe001c10e82d9089647d476940278e4206248b1915b22c2187410f91cd17d9006e0068005003a00fc2d4831b00021e343fb809100ca009c00d403f801a00fc18d80010e221fdc10e923901233fc40b09000807f00fc006831b0e22087403b88c2807f003400e8005007e3f7c013c21d00ca0c6c113802680e305340be814e807f0c6c3c680651fbe006e32d8759043a27cc25b8151048a051c01f81bd00361cb404c828d00e1004e7fb80130b4a1ce2044c65b0eb21e3410e8a5f13e61d240ec87bd0f1a04dc379820123561694168828505f236a43d640139ffe148c7fb4005800a004c7a6406980020222009c069000a0074006836f19f60c041ba852b0716120400a846d064e004a034c00d000a0fd4032859703563a6c690913714924512002c00d014e0074048800505ce03da002c59709b601a40548f77043e094c2c0843f0b12479c41a8245000a048c092844b02a2068c31a81470db207240ea40a981da3dc47bc8f7702723c7c1018f10814f0034048801d07ea136c03482d90a1e0c6c33884e5101a21a43de87570716029c00a869108960f741ea82591ffe3fdc1cc9000814f166c239836b07161392048c0911eda003400e809109b6165c03284f3034a32d47b885e101da34847bc848d0872206440d91bd10da1dbc05383f307de02a47bb823901b502a610f868d12ba11542278bf4814f25c410883d48123003404883f500ca0c6c000867109ca1ef4406875707160054348844b07ba0f5412c8ff08123014403240898fee05b2034c5a900d102161fa819680ff01fc89b401d801a0194042801d1e99021600e800d010a022400087f707ea388c49b912481130aec00087f7101a0fd40208e230f36022489d914102c2169491c914a811318441a1913c810b003400e80850112000440683f50082388c04881b9225102461fa879b00021fb440687f71006069c8914089810a00740068001101a388c1fa80410f36451c89e861d0685021600e800d010a000441087ed011202448908393190e)))) (q (q (ReplayFast.packedGroup 6 0x7d411b833703ce03bc16588da80b301342ce806b00160164032804d00c201a41f191470d96420a034c00b1d8901860da800700c201fa032c00b00b24492030c1b5056206cc0ed864c80b30184174821700b2057c0a8800b1d8a22ac0de88db055605bc841406180ca01340058061057644aa030c00b009a01842ce82e90576085c83f8f49078e3004272406185763b02019c6cb20fd00760da8599002e004400e82e90066075a026c59900d6013402bc00b1fa50136026806100ae01b4005806880db1664035c1b500e101a6083912680cb0ba410b805880af018402b801122ee01340328ef90c3a06d4087824f22c20f8c0d484d300d2390c116919880cb493c7b7862c80c7167c0da82e90676311c586823c80c3015c110805982be054403240578016450c026800b1d8a015642a9124809b002c0da815f0676054403040339b0a0d148e48032801704dc0058599059206d446d9257035a04c201bc2c504d2495a013c2c504ce495a005c11700aa002c01b804d004d00b627888ce804f00b47468fa1215a009c854404d82a6223c22c845b14320594803402d809a1c842f0802c80ab16640da81af045a04d40358b44806f015401b805700c606d42cc82e900b2075a02bc13700ae018e32d92030e4217848b3851d1fc900de02a81b50b32002c09b803705d2075c02b8059988e08cc0a880590586018629e88da806f018c7ce8037212501560058061012e002c00e805480c304dc04b80578b3206d417481d7168a03446c2404d9cc605947fa4035844a0fea016d18f10aa3bba00ec5a30b3e0ebc1f28cdf02ce0f045e0838080271664047400b806a002c2cf8503022e18840da86010606057c5a280d10b862bea005c0110016004c745908b1f3e0074332823507c61e8c84f402787c6178405e401d8026004400590a30bc2422c74583e31f3e02f408b909e802700d40058027022e004c026801d01d60e44858401d8c4200b41c890b5003a3cba026c621212e0074795402d8c4a015c24083770fde474445e8c871cad009e013800b0c42436c03c8e08804f4244005c0350022002c3108117004e00b48bf8ee10bc20372016c011005a21540b28fee805b171477240278b8a4542005c035001618840168117009a01840268621004e0224000839100ae1fdc53e8f72804f009c779404d9eba01348b34061804e3fe2016c02d022e004a016c00b005a045c7ff402d801600b492787f7101a045c02b8ef909020f8c5d982831c8900b692787f70cb61d6433187730c4207ec76980730902218c8dd8f61055600b2005c00b006b0b24037802582be050446d400b8016009431280130c4a015c240803500da01841f183f50d9648947fe403588ce132c27a82cd1ded0096312805709021c7404840138022164c0c5809b035e08cc118811105860ea4133826900ae04bc01a400b8132002c310807500de19941228217002602041f1808b004a23141fa8f0e81170f8c6f9863d1bad02066e180251cc9004e3108467000203ac4978013010101d6312862100ea015c240806d07c61b2c045406d9cca16cc736400b813202740378665048a085c0058def1cbe3f7423e8f0880170c6c32d87970eb23b4c09e8073018a0224240806d0e3a002c6ee409d8c4a015c24084cb1c56056c8af40998136026403a8e6707c61b2c801407588ce132c07584f500e9026e2c982c900de491446d872502bd02667ef8ed30cb61d6403984810e3a3d6a048c4cb1ec1023e08881bb0309022e0138ffc8113196c39480858eb21204039c0c5168e064c22584e300e60afc18b40619e2e16cc787403580c21f6c01a407f8c9a0fac12b407587263752038c15f026a054410b806480bf0b0c02f406b8c1a2bec2b7820f19050196341865b23624774032406999a6009c8c94025804a338a032c13b045e080202cc1bb030d01568c68f6d22d6429c026c3f50af901260258eca808300441b8403d85ca0b7201dc331217500d6008819e803f046401d40058232001200dc01b21be0034862801f006a00f402090dd1f66416c2f081cf08b643442cd81708083001c225888f20b500f601a801b03c63ee41ac90e7007a005c8668e1306361f040b1879721aa477c18590f0806b00d47dc90ef08ba066201bd24f10422a1a01ac5c521ea3efc22e888f20c1009e0008012804b48a4009401d8bc2021200dc011001d003600e800d0036082486f401d8036007a006c42f001a006c007c01f21b1003600685ab0036074400790de8037006c00e800d004a03da00ec00d0036355400e80270c42009401b8987090202dc01a40379842021200ec01b001a17c400d8037004e0034032831b0f1a0074000880d0082468a01bc02700360044006849907ea218c08e87f30ebe00dc099849900ea00440068d5500ca03844fb8ad7159e091432b812f00aa2b540308641054500de008811d093201d40069259009a019414580e113ee2b5c56782450cae015456a8a6d172a0a8a01ac62104d603540f2810b0751009e0138035001a006c008917b0bc2004407d8ede806b00d4006801b0022453402c903e806b006c0068035002217c48bc40358036009c00682d9002245ec2f08011229a038443e8001055620341d483290506091410b83dd0eda12045a38505089645dc7f585b5013602fc8b8402586361e3400ec06f0cca) (ReplayFast.packedGroup 6 0x3fc4279866302fe1dbc1ea83f51f8a348478a401d80460074001815f004e00740118cf30006165c02d81b500420132011c00f00320fa41f38003002a443c839888f08961174027401d801e00641f483e7000600540028331001a442488780170592012a00ac2db093e0102007c03b0007436c62780130006002c002800f02ae1b1c9278043042e0874114880d048a3a6c61580ed00f645da001c00300320f7400a8c23003a178483c401d802603143388741005e011405140158bc23aea001c00d19e6001400c83e70026000c0af809f05d21e0417680f102ea0f2413889c6800b165c0028015031a003467982b50306027c0da82e90c722d1200ac005000f17840114005807600641f380130006001400380c3218a0bdc078809f05d2005492e81f301f1001e002801906be001c012801d001a08ac17481270099007600e90c4804b001404982c9004a006a002c0110232001432180930592043412f802a802b12cc00a838324ba1a8200cc59706da00c400c818d0606003200cc0190062112c17f800d0662223c88740198062004400c910905fe003200cc03105fe0cc400680171e7e3ad400c8fc48063002c023844b0062023444790da806300c409b8597002211cc60380350b5a036400f8e9a806b00c42e086908063165c0058013006218dc2fd81a30d46006a018c6910b2e162c018842903a6187460340318d22165c2c580350072187431080311d3500e6005801324f214942fd81a30d46003a01ac0350016165c0088389078207cc2fd81a300361a8c00940358d22135c0098003083a0704089846f006a0dec01c83b501f901362cc8c47026a33cc8e4823d0dda0132016c39300ba134a009c0130059006632d80850e39004e00c80130016063200cc00d036a166400c8064809b2bf4641402d8026436c009804d184203b42f080691d3600340c6801b005a45ec1fa81950386186c035818901920162035c013053a19cc36f80f5011900b6009804d18421784006818d002200b4046916509e6200418681c30f8a4682026c0130bc200340c6804d22f60044016808d00fa4592026c013001a01a474d85e1031a006c03586df02b2400c8df804d04524682035c01321b603b438980130bc2400c00980691d3603b42f080e90e3a19c40e1848d0eae02340398efc80b3016436f4069801a004c00f818c80cb004c094401780924312009c013002e06d42cc8c468027005c0098065001638640da859911b62c341168185026a07340108315012608f2009c065002e002c16082c700263862032c01700ca019e0bb815e80cb005c01bc05b006e014646d805b03962c3408840378582158200bc017008e003400d80490592187c19892570426043414b8037002200ae0158242806f187c1648f3f22264424025910f006e16b4105815d220500de16492570c3e084c14b810d01b200dc81581110e5a06c45e5404b8ce605fc8158101222d005e00b800d1c3200247094017802e003c2c680490592491430f85a124ae084c0868205052e0ff2024c0090009009e30f802713f61b841718174808318740bc8444802f114400b403b8016011a00fc00b008e007c018c5e1001643cc8bd803103860d5c80140318062023407a86df001617848798539200500c600585e1006245942f0803b00a203b2018c5e100f9007e2f0800b0062008c8b290f3003e1f1418691a0805b1c84011c2f7007a008c2c485a70dbe007c02c8e9a80470bdc01e80230762012c020801f026e002c0c8802d1ffa37ec8048fd91e2e17341438e6d09ba401c022868d129100b617b803d00460ec40258041003e0e2c3a1802d0b36162c30a8e2700923d4a025c15902ae38f2016c02d1c8a3df40ac804b1e0101062cb923700ce008c1d8804123421d547204041a2923f640328e268047165c011811f007a0bdc91b86df20063a6c51e8c20804700f417b80110b2e0bd42c580690082008c8c891871fea463c11488bf0d2a112c825819d070e0bf41c240238016000441080231aa22192034c03d003e0bdc0088615229644ec7ec8e272282058c041903306e60e1a032c1570e8500a601483d30d69011e004801a807b002c00d402d801643a4004919a800b001487d803d00ca00442d387c5221e12ec00b8e19005a440c1859119031a011a016c7c5222a0044887845910ee444c3149119005a3ad2033c5a702e501960f6910900ca443c8398067222a3ad40438fc480cf41cc7e280671d69019601e861700ca440c2cb82e720e644547e28eb5057a28c2032c069007a03d4889839109ca3cfa01ec119001a43ec00f8119001a1c840c68fc5222e087401e81df096d00f6884911700d6443c032803d220501ae246871d1e7d013e0039114807b165c027803d0b59019610e806480d3443c03b8f3e80cb41cc75a8ac1125e025488a405982b2015e0218935237d013602187d3237d00ce363819b0085002e036805700b2019402685a310b20bdc005803300d202b422d804d11e2070c2b14069809a23c40c4810f049e01a2019c00b009a168c478801110b20bdc019806b015a4642035c0ad009a216477683e30d9642aa019c04d0c4a02b4065400b809a168c478800b00220bdc74d8033019a011c894403380163b04890913b07c600ca034c11b09e245a2032c00b00b2005c0268137036a16740af81351b0a)) (q (ReplayFast.packedGroup 4 0x14007800b002b00340338036801f002c007808d0312003402d81b50576165c18182e919e62bec5a2400f80063084005848f24861c7400685e100123d4a005c00b000e000c014902a8017001c0c68007000640ac0039103000e443c00382e70016018c00b400b800e004c0378665048a085c0678fc480130b54028805b00bd001e01e801f0bc200240038fd9007a004c00581570d8e085c021824503ba002417981c28017178401e8009000e000c7ca40078016006c00a85e1000e003c004808d22f619cc86d40158012000c61040078012001c00485e1002a17fc8b24015801e0024046400f802a003c009815700650056009821d0d8d003e0048e9a800b00b400940038006178400790db0312400c77e83e3000a45ec008868f0119003e00a800f0032012416480930c86040412f8205021a0ff2007c015000600740fd80610046003c75a90731f8a052488a4023800601840da804c803b166400a8003036a018400e90fb248a0b2404981310e4a236a00ec00300a63b148a180551fa5006600690c4802b00540048018802b002c2f0801f0006004c8798e9b0312055c00a803301190066005803b0295005600981570012178402b830d0c2a4682007c003220500160f08012800700641f483e70006005400283dd0b2e003c00e8fa51fd6) (q (ReplayFast.packedGroup 2 0xe0038005221200248878003205600040969117007e41ca000c007031a002400285e122f646342d5800100164a140c4400b801a17840098003184219c439d865b0eb206d41039002801300142f0801122f600440028007221200440028013001a016c0d38599036a00248b88edf004210ac031914c800b) (ReplayFast.packedGroup 1 0xe42000400a8001000a001c00991090006431400b82c908a22aac889821712d5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34334 : (runProg 6 (evenMask 217) (s34334,get4 s34334 0) p34334).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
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
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 12] [15] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6659 := (m.poolC false [51, 54] [63] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h37 h50 h51 h55 h57 h69 h74 h85 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s34334 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),Z3658,(R (R (R Z7288 u55 55) u74 74) u119 119),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5080,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R (R (R Z2027 u71 71) u101 101) u119 119),Z5849,(R (R (R Z2027 u71 71) u101 101) u119 119),(R (R (R Z2027 u71 71) u101 101) u119 119)⟩,⟨(R (R Z2862 u54 54) u55 55),(R Z6782 u77 77),(R (R Z2862 u54 54) u55 55),(R (R Z2862 u54 54) u55 55)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3864,(R Z7438 u77 77),(R (R Z534 u3 3) u9 9)⟩,⟨Z1413,Z5206,Z1413,Z1413⟩,⟨Z2189,(R (R (R Z6086 u55 55) u70 70) u119 119),Z2189,Z2189⟩,⟨Z3047,(R Z6930 u70 70),Z3047,Z3047⟩⟩,⟨⟨Z777,Z4733,Z7590,Z777⟩,⟨(R u32 Z1577 32),Z5355,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2344 u77 77),(R (R Z6278 u55 55) u119 119),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3260,(R Z7035 u70 70),Z3260,Z3260⟩⟩,⟨⟨Z1024,Z4897,Z7796,Z1024⟩,⟨(R Z1812 u97 97),Z5689,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u49 Z2501 49),Z6576,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3460,(R (R Z7173 u74 74) u77 77),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3706,Z7307,(R (R Z191 u66 66) u67 67)⟩,⟨Z1317,Z5117,Z1317,Z1317⟩,⟨(R u112 Z2065 112),(R Z5879 u70 70),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2939 113),Z6833,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z586,Z3885,(R Z7459 u77 77),Z586⟩,⟨(R u96 Z1451 96),Z5246,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2223,(R Z6116 u71 71),Z2223,Z2223⟩,⟨Z3101,(R Z6953 u70 70),Z3101,Z3101⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4763,Z7690,(R (R Z906 u2 2) u50 50)⟩,⟨(R u32 Z1627 32),Z5399,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2378 112),(R (R (R Z6336 u55 55) u77 77) u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3321,(R Z7066 u71 71),Z3321,Z3321⟩⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4931,(R (R Z7850 u55 55) u119 119),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1834,Z5715,Z1834,Z1834⟩,⟨(R u113 Z2603 113),Z6648,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3515,(R (R Z7195 u74 74) u77 77),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3769,Z7367,(R (R Z326 u3 3) u5 5)⟩,⟨(R Z1358 u74 74),Z5143,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2130 u97 97),Z5990,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2988,(R (R Z6880 u55 55) u119 119),Z2988,Z2988⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4181,(R Z7488 u77 77),(R (R Z643 u5 5) u9 9)⟩,⟨(R u85 Z1501 85),Z5266,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2249 48),(R Z6170 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3131 u57 57),(R Z6985 u70 70),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z967,Z4787,Z7722,Z967⟩,⟨(R u96 Z1650 96),Z5549,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2429 112),Z6396,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3372,(R Z7105 u71 71),Z3372,Z3372⟩⟩,⟨⟨Z1165,Z4992,Z1165,Z1165⟩,⟨Z1858,Z5750,Z1858,Z1858⟩,⟨Z2660,Z6708,Z2660,Z2660⟩,⟨Z3563,(R Z7216 u74 74),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z404 u71 71),Z3832,(R (R (R Z7407 u55 55) u77 77) u119 119),(R Z404 u71 71)⟩,⟨Z1394,Z5184,Z1394,Z1394⟩,⟨Z2153,(R Z6045 u70 70),Z2153,Z2153⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6908 u70 70) u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z735,Z4449,Z7549,Z735⟩,⟨(R u32 Z1535 32),Z5299,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2287 112),(R Z6210 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3180 u54 54),(R Z7006 u70 70),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z998,Z4831,(R (R Z7763 u55 55) u119 119),Z998⟩,⟨Z1750,Z5603,Z1750,Z1750⟩,⟨(R u48 Z2471 48),(R (R Z6520 u55 55) u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3430,(R Z7136 u71 71),Z3430,Z3430⟩⟩,⟨⟨(R u32 Z1219 32),Z5059,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u37 Z1929 37),Z5801,(R u37 Z1929 37),(R u37 Z1929 37)⟩,⟨(R u49 (R u37 Z2698 37) 49),(R Z6742 u71 71),(R u49 (R u37 Z2698 37) 49),(R u49 (R u37 Z2698 37) 49)⟩,⟨Z3619,(R Z7254 u74 74),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3665,(R Z7292 u74 74),Z160⟩,⟨Z1287,Z5087,Z1287,Z1287⟩,⟨(R u48 Z2032 48),Z5856,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u118 Z2878 118),(R (R (R Z6789 u55 55) u77 77) u119 119),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z545,Z3870,(R Z7443 u77 77),Z545⟩,⟨(R u32 Z1420 32),Z5224,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2201,(R Z6094 u70 70),Z2201,Z2201⟩,⟨Z3051,(R (R Z6935 u70 70) u77 77),Z3051,Z3051⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4740,(R (R Z7601 u55 55) u119 119),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1581 32),Z5362,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2349 48),(R Z6294 u77 77),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7043 u71 71) u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1029,Z4903,(R (R Z7827 u55 55) u119 119),Z1029⟩,⟨(R (R Z1817 u67 67) u97 97),Z5693,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u113 Z2512 113),(R (R Z6588 u55 55) u119 119),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3489,(R Z7178 u74 74),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z263,Z3712,Z7322,Z263⟩,⟨Z1327,Z5123,Z1327,Z1327⟩,⟨(R u112 Z2073 112),Z5951,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2959,Z6846,Z2959,Z2959⟩⟩,⟨⟨Z600,Z3981,(R Z7471 u77 77),Z600⟩,⟨(R u96 Z1458 96),Z5253,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2228,(R Z6127 u71 71),Z2228,Z2228⟩,⟨Z3107,(R Z6958 u70 70),Z3107,Z3107⟩⟩,⟨⟨Z924,Z4768,Z7696,Z924⟩,⟨(R u32 Z1633 32),Z5413,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2389 112),(R Z6346 u77 77),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3325,(R (R Z7071 u71 71) u77 77),Z3325,Z3325⟩⟩,⟨⟨(R (R Z1117 u21 21) u54 54),Z4939,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨Z1844,Z5730,Z1844,Z1844⟩,⟨(R u113 Z2616 113),(R (R Z6659 u55 55) u119 119),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3533,(R (R Z7200 u74 74) u77 77),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z357,Z3793,Z7380,Z357⟩,⟨Z1369,Z5147,Z1369,Z1369⟩,⟨(R (R Z2135 u73 73) u97 97),Z6006,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2994,(R (R Z6885 u70 70) u71 71),Z2994,Z2994⟩⟩,⟨⟨Z678,Z4221,Z7513,Z678⟩,⟨(R u85 Z1510 85),Z5275,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u48 Z2259 48),(R (R Z6175 u74 74) u77 77),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3138,(R Z6990 u70 70),Z3138,Z3138⟩⟩,⟨⟨(R Z984 u81 81),Z4796,Z7731,(R Z984 u81 81)⟩,⟨(R u96 Z1654 96),Z5564,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2433 112),Z6410,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3385,(R Z7121 u71 71),Z3385,Z3385⟩⟩,⟨⟨(R u85 Z1175 85),Z4999,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1869,Z5764,Z1869,Z1869⟩,⟨Z2664,(R Z6718 u70 70),Z2664,Z2664⟩,⟨Z3574,(R Z7226 u74 74),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z475,Z3849,(R Z7412 u77 77),Z475⟩,⟨Z1399,Z5189,Z1399,Z1399⟩,⟨Z2159,(R Z6050 u70 70),Z2159,Z2159⟩,⟨Z3029,(R (R Z6914 u70 70) u74 74),Z3029,Z3029⟩⟩,⟨⟨Z739,Z4545,Z7554,Z739⟩,⟨(R u96 Z1556 96),Z5306,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2305,(R Z6222 u74 74),Z2305,Z2305⟩,⟨(R u118 Z3189 118),(R (R (R Z7018 u55 55) u70 70) u119 119),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z1005,Z4860,Z7768,Z1005⟩,⟨(R (R Z1761 u66 66) u97 97),Z5629,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2475 112),Z6534,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3436,(R Z7143 u71 71),Z3436,Z3436⟩⟩,⟨⟨(R u96 Z1235 96),Z5063,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u118 Z1967 118),Z5819,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 Z2775 118),(R (R Z6749 u74 74) u77 77),(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3637,(R Z7259 u74 74),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3675,(R Z7297 u77 77),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z1304 u73 73) u81 81),Z5104,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u48 Z2044 48),Z5864,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2924 113),Z6799,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3875,(R (R (R Z7449 u55 55) u77 77) u119 119),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1430 32),Z5230,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2205,(R (R Z6102 u71 71) u74 74),Z2205,Z2205⟩,⟨Z3074,(R (R (R (R Z6942 u55 55) u70 70) u77 77) u119 119),Z3074,Z3074⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4750,Z7617,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1601 96),Z5374,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2360 48),(R Z6310 u77 77),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R (R Z7049 u55 55) u71 71) u74 74) u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1038,Z4912,Z7832,Z1038⟩,⟨Z1821,Z5697,Z1821,Z1821⟩,⟨(R u113 Z2551 113),Z6630,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3498,(R Z7185 u74 74),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3759,(R (R Z7349 u55 55) u119 119),(R (R Z270 u2 2) u5 5)⟩,⟨Z1335,Z5133,Z1335,Z1335⟩,⟨Z2084,(R Z5962 u74 74),Z2084,Z2084⟩,⟨(R (R Z2968 u50 50) u57 57),Z6854,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z616,Z4029,(R Z7476 u77 77),Z616⟩,⟨Z1478,Z5258,Z1478,Z1478⟩,⟨Z2232,(R Z6146 u71 71),Z2232,Z2232⟩,⟨Z3114,(R Z6964 u70 70),Z3114,Z3114⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4774,Z7702,(R (R Z932 u66 66) u81 81)⟩,⟨(R u32 Z1642 32),Z5436,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2404 48),Z6374,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3331,(R (R (R (R Z7078 u55 55) u71 71) u77 77) u119 119),Z3331,Z3331⟩⟩,⟨⟨(R u118 (R u85 Z1125 85) 118),Z4948,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z1848,Z5741,Z1848,Z1848⟩,⟨Z2645,Z6668,Z2645,Z2645⟩,⟨Z3539,(R Z7205 u74 74),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z372,Z3800,(R (R Z7393 u55 55) u119 119),Z372⟩,⟨Z1376,Z5160,Z1376,Z1376⟩,⟨Z2140,Z6020,Z2140,Z2140⟩,⟨Z2998,(R (R Z6895 u70 70) u71 71),Z2998,Z2998⟩⟩,⟨⟨Z695,Z4249,Z7522,Z695⟩,⟨(R u32 Z1521 32),Z5287,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2273 112),(R Z6190 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3153 u117 117),(R Z6995 u70 70),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z989,Z4816,Z7740,Z989⟩,⟨(R u96 Z1658 96),Z5579,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2437 112),Z6424,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3395,(R Z7126 u71 71),Z3395,Z3395⟩⟩,⟨⟨(R u32 Z1203 32),Z5030,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u37 Z1879 37),Z5780,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2673,(R Z6728 u70 70),Z2673,Z2673⟩,⟨Z3591,(R Z7242 u74 74),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z3855,(R Z7417 u77 77),(R (R Z483 u2 2) u9 9)⟩,⟨Z1403,Z5196,Z1403,Z1403⟩,⟨Z2168,(R Z6065 u70 70),Z2168,Z2168⟩,⟨Z3033,(R Z6919 u70 70),Z3033,Z3033⟩⟩,⟨⟨Z746,Z4617,(R (R Z7562 u55 55) u119 119),Z746⟩,⟨(R u96 Z1560 96),Z5312,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u37 Z2312 37),(R Z6230 u74 74),(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3211,(R (R (R Z7023 u55 55) u70 70) u119 119),Z3211,Z3211⟩⟩,⟨⟨Z1014,Z4879,(R (R Z7783 u55 55) u119 119),Z1014⟩,⟨(R (R Z1786 u33 33) u51 51),Z5649,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2479 112),Z6548,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3443,(R (R (R Z7159 u55 55) u71 71) u119 119),Z3443,Z3443⟩⟩,⟨⟨(R u96 Z1242 96),Z5067,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u37 Z1981 37),Z5830,(R u37 Z1981 37),(R u37 Z1981 37)⟩,⟨(R u118 Z2780 118),(R Z6755 u74 74),(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3644,(R (R (R Z7274 u55 55) u74 74) u119 119),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z3699,(R (R (R Z7303 u55 55) u77 77) u119 119),Z187⟩,⟨Z1309,Z5110,Z1309,Z1309⟩,⟨(R u48 Z2050 48),Z5870,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2933 113),(R (R Z6814 u55 55) u119 119),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z565,Z3879,(R Z7454 u77 77),Z565⟩,⟨(R u96 Z1444 96),Z5236,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2209,(R (R Z6112 u71 71) u77 77),Z2209,Z2209⟩,⟨Z3080,(R Z6948 u70 70),Z3080,Z3080⟩⟩,⟨⟨Z883,Z4755,(R (R Z7629 u55 55) u119 119),Z883⟩,⟨(R u96 Z1605 96),Z5390,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2364 48),(R Z6325 u77 77),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3317,(R Z7054 u71 71),Z3317,Z3317⟩⟩,⟨⟨(R u85 Z1070 85),Z4923,Z7840,(R u85 Z1070 85)⟩,⟨Z1827,Z5704,Z1827,Z1827⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6642,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3506,(R (R Z7189 u74 74) u77 77),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z310,Z3763,(R (R Z7358 u55 55) u119 119),Z310⟩,⟨(R Z1354 u74 74),Z5138,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z5972 u77 77),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2979,Z6871,Z2979,Z2979⟩⟩,⟨⟨Z628,Z4121,(R (R (R Z7484 u55 55) u77 77) u119 119),Z628⟩,⟨(R Z1487 u21 21),Z5262,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨Z2237,(R Z6158 u71 71),Z2237,Z2237⟩,⟨Z3121,(R Z6969 u70 70),Z3121,Z3121⟩⟩,⟨⟨Z941,Z4780,Z7715,Z941⟩,⟨(R u96 Z1646 96),Z5508,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2409 48),(R (R Z6385 u55 55) u119 119),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3339,(R (R (R Z7091 u55 55) u71 71) u119 119),Z3339,Z3339⟩⟩,⟨⟨(R u118 Z1134 118),Z4977,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1853,Z5745,Z1853,Z1853⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6696 u55 55) u119 119),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3555,(R (R (R Z7211 u55 55) u74 74) u119 119),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z379,Z3828,(R Z7401 u77 77),Z379⟩,⟨Z1382,Z5173,Z1382,Z1382⟩,⟨Z2144,(R Z6038 u70 70),Z2144,Z2144⟩,⟨Z3009,(R (R Z6903 u70 70) u74 74),Z3009,Z3009⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4365,(R (R Z7535 u55 55) u119 119),(R (R Z720 u74 74) u77 77)⟩,⟨(R u32 Z1531 32),Z5293,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2280 112),(R Z6198 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3158,(R Z7000 u70 70),Z3158,Z3158⟩⟩,⟨⟨Z993,Z4822,Z7753,Z993⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5588,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2462 48),Z6494,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3417,(R Z7131 u71 71),Z3417,Z3417⟩⟩,⟨⟨(R u32 Z1212 32),Z5053,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u37 (R (R Z1896 u5 5) u33 33) 37),Z5785,(R u37 (R (R Z1896 u5 5) u33 33) 37),(R u37 (R (R Z1896 u5 5) u33 33) 37)⟩,⟨Z2677,(R Z6732 u71 71),Z2677,Z2677⟩,⟨Z3615,(R Z7247 u74 74),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z519,Z3860,(R Z7422 u77 77),Z519⟩,⟨Z1409,Z5201,Z1409,Z1409⟩,⟨(R Z2185 u74 74),(R Z6076 u70 70),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3043,(R Z6925 u70 70),Z3043,Z3043⟩⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z4693,Z7581,(R (R Z772 u71 71) u77 77)⟩,⟨(R u32 Z1573 32),Z5338,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2327,Z6240,Z2327,Z2327⟩,⟨Z3250,(R (R (R Z7031 u55 55) u70 70) u119 119),Z3250,Z3250⟩⟩,⟨⟨Z1018,Z4885,(R (R Z7792 u55 55) u119 119),Z1018⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5661,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2483 112),Z6564,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3452,(R (R (R Z7168 u55 55) u71 71) u119 119),Z3452,Z3452⟩⟩,⟨⟨Z1250,Z5071,Z1250,Z1250⟩,⟨(R Z2002 u55 55),Z5834,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z6762 u74 74),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,⟨Z3652,(R Z7280 u74 74),Z3652,Z3652⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3660,(R (R (R Z7289 u55 55) u74 74) u119 119),Z141⟩,⟨(R (R Z1280 u9 9) u57 57),Z5081,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R (R Z2028 u71 71) u119 119),Z5852,(R (R Z2028 u71 71) u119 119),(R (R Z2028 u71 71) u119 119)⟩,⟨(R (R Z2864 u54 54) u55 55),(R Z6784 u77 77),(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3866,(R (R (R Z7440 u55 55) u77 77) u119 119),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1414 32),Z5211,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2193,(R (R (R Z6088 u55 55) u70 70) u119 119),Z2193,Z2193⟩,⟨Z3048,(R Z6931 u70 70),Z3048,Z3048⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4734,(R (R Z7593 u55 55) u119 119),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1578 32),Z5357,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R (R Z2345 u77 77) u101 101),(R (R Z6280 u55 55) u119 119),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨(R Z3261 u119 119),(R (R Z7037 u71 71) u74 74),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z1025,Z4899,(R (R Z7819 u55 55) u119 119),Z1025⟩,⟨(R (R Z1813 u67 67) u97 97),Z5690,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z6578,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3462,(R Z7174 u74 74),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3707,Z7313,(R Z193 u66 66)⟩,⟨Z1322,Z5119,Z1322,Z1322⟩,⟨(R u112 Z2067 112),Z5930,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2942,(R (R Z6835 u55 55) u119 119),Z2942,Z2942⟩⟩,⟨⟨Z588,Z3886,(R Z7460 u77 77),Z588⟩,⟨(R u96 Z1452 96),Z5247,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2224,(R Z6118 u71 71),Z2224,Z2224⟩,⟨Z3103,(R (R (R Z6955 u55 55) u70 70) u119 119),Z3103,Z3103⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4764,Z7691,(R (R Z907 u2 2) u50 50)⟩,⟨(R u32 Z1628 32),Z5401,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2385 112),(R Z6338 u77 77),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3322,(R Z7067 u71 71),Z3322,Z3322⟩⟩,⟨⟨Z1095,Z4932,(R (R Z7851 u55 55) u119 119),Z1095⟩,⟨Z1837,Z5716,Z1837,Z1837⟩,⟨(R u113 Z2604 113),Z6650,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3527,(R (R Z7196 u74 74) u77 77),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z353,Z3771,Z7368,Z353⟩,⟨(R Z1359 u74 74),Z5144,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5994,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2989,Z6881,Z2989,Z2989⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4185,Z7494,(R (R Z644 u5 5) u9 9)⟩,⟨(R u85 Z1503 85),Z5267,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u48 Z2253 48),(R Z6172 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3132,(R Z6986 u70 70),Z3132,Z3132⟩⟩,⟨⟨Z971,Z4789,(R (R Z7727 u55 55) u119 119),Z971⟩,⟨(R u96 Z1651 96),Z5561,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2430 112),Z6400,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3373,(R Z7106 u71 71),Z3373,Z3373⟩⟩,⟨⟨(R Z1169 u21 21),Z4994,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1860,Z5751,Z1860,Z1860⟩,⟨Z2661,(R (R Z6714 u70 70) u74 74),Z2661,Z2661⟩,⟨Z3564,(R Z7218 u74 74),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z405 u70 70),Z3842,(R Z7408 u77 77),(R Z405 u70 70)⟩,⟨Z1396,Z5185,Z1396,Z1396⟩,⟨Z2154,(R Z6046 u70 70),Z2154,Z2154⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z6910 u70 70) u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z736,Z4493,Z7550,Z736⟩,⟨(R u96 Z1546 96),Z5303,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2295,(R Z6212 u74 74),Z2295,Z2295⟩,⟨Z3181,(R Z7007 u70 70),Z3181,Z3181⟩⟩,⟨⟨Z999,Z4839,(R (R Z7764 u55 55) u119 119),Z999⟩,⟨Z1752,Z5614,Z1752,Z1752⟩,⟨(R u112 Z2472 112),Z6524,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3432,(R Z7139 u71 71),Z3432,Z3432⟩⟩,⟨⟨(R u32 Z1221 32),Z5060,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u37 Z1931 37),Z5813,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨(R u118 Z2771 118),(R (R (R Z6744 u55 55) u71 71) u119 119),(R u118 Z2771 118),(R u118 Z2771 118)⟩,⟨Z3620,(R Z7255 u74 74),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3668,(R Z7293 u77 77),Z161⟩,⟨Z1293,Z5091,Z1293,Z1293⟩,⟨(R u48 Z2035 48),Z5859,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u118 Z2879 118),(R Z6790 u77 77),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z548,Z3872,(R Z7444 u77 77),Z548⟩,⟨(R u32 Z1424 32),Z5225,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2202,(R Z6096 u70 70),Z2202,Z2202⟩,⟨Z3052,(R (R Z6937 u70 70) u77 77),Z3052,Z3052⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4743,Z7603,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1582 32),Z5368,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2350 48),(R Z6295 u77 77),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7044 u71 71) u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1031,Z4904,(R (R Z7828 u55 55) u119 119),Z1031⟩,⟨Z1818,Z5694,Z1818,Z1818⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z6594,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,⟨Z3493,(R Z7179 u74 74),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z267,Z3724,(R (R Z7328 u55 55) u119 119),Z267⟩,⟨Z1328,Z5124,Z1328,Z1328⟩,⟨(R u112 Z2074 112),(R Z5954 u70 70),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2962,Z6847,Z2962,Z2962⟩⟩,⟨⟨(R Z612 u74 74),Z3993,(R Z7472 u77 77),(R Z612 u74 74)⟩,⟨Z1466,Z5254,Z1466,Z1466⟩,⟨Z2229,(R Z6130 u71 71),Z2229,Z2229⟩,⟨Z3108,(R Z6960 u70 70),Z3108,Z3108⟩⟩,⟨⟨Z927,Z4769,Z7698,Z927⟩,⟨(R u32 Z1636 32),Z5414,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2390 112),Z6350,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3326,(R (R Z7072 u71 71) u77 77),Z3326,Z3326⟩⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z4940,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z1845,Z5731,Z1845,Z1845⟩,⟨(R u113 Z2617 113),(R (R Z6660 u55 55) u119 119),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3534,(R (R Z7201 u74 74) u77 77),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z359,Z3794,Z7382,Z359⟩,⟨Z1371,Z5152,Z1371,Z1371⟩,⟨Z2136,Z6008,Z2136,Z2136⟩,⟨Z2995,(R (R Z6887 u70 70) u71 71),Z2995,Z2995⟩⟩,⟨⟨Z679,Z4229,Z7515,Z679⟩,⟨(R Z1515 u77 77),Z5277,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u48 Z2260 48),(R Z6178 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3141,(R Z6991 u70 70),Z3141,Z3141⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z4798,Z7732,(R (R Z985 u67 67) u81 81)⟩,⟨(R u96 Z1655 96),Z5565,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2434 112),Z6412,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3392,(R Z7122 u71 71),Z3392,Z3392⟩⟩,⟨⟨(R u85 Z1185 85),Z5001,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1870,Z5765,Z1870,Z1870⟩,⟨Z2670,(R Z6722 u70 70),Z2670,Z2670⟩,⟨Z3575,(R Z7238 u74 74),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z478,Z3850,(R Z7413 u77 77),Z478⟩,⟨Z1400,Z5191,Z1400,Z1400⟩,⟨Z2162,(R Z6051 u70 70),Z2162,Z2162⟩,⟨Z3030,(R (R Z6915 u70 70) u74 74),Z3030,Z3030⟩⟩,⟨⟨Z740,Z4549,Z7555,Z740⟩,⟨(R u96 Z1557 96),Z5308,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u37 Z2306 37),(R Z6224 u74 74),(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨Z3190,(R Z7019 u70 70),Z3190,Z3190⟩⟩,⟨⟨Z1010,Z4863,(R (R Z7778 u55 55) u119 119),Z1010⟩,⟨(R (R Z1762 u66 66) u97 97),Z5634,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2476 112),Z6542,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3437,(R Z7144 u71 71),Z3437,Z3437⟩⟩,⟨⟨(R u96 Z1236 96),Z5064,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z1972 u70 70) u101 101),Z5823,(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨(R u118 Z2776 118),(R Z6751 u74 74),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3639,(R (R (R Z7261 u55 55) u74 74) u119 119),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z3677,(R Z7298 u77 77),Z184⟩,⟨(R (R Z1305 u73 73) u81 81),Z5106,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u48 Z2045 48),Z5865,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2927 113),(R (R Z6802 u55 55) u119 119),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z561 u73 73),Z3876,(R Z7450 u77 77),(R Z561 u73 73)⟩,⟨(R u32 Z1431 32),Z5231,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2206,(R (R Z6104 u71 71) u74 74),Z2206,Z2206⟩,⟨Z3075,(R (R Z6943 u70 70) u77 77),Z3075,Z3075⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4751,(R (R Z7619 u55 55) u119 119),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1602 96),Z5378,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2361 48),(R Z6314 u77 77),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7050 u71 71) u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1039,Z4915,(R (R Z7837 u55 55) u119 119),Z1039⟩,⟨Z1822,Z5699,Z1822,Z1822⟩,⟨(R u113 Z2552 113),Z6632,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3500,(R Z7186 u74 74),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3760,Z7352,(R (R Z272 u2 2) u5 5)⟩,⟨Z1338,Z5134,Z1338,Z1338⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z5964 u74 74),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6863,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z617 u74 74),Z4049,(R Z7477 u77 77),(R Z617 u74 74)⟩,⟨Z1479,Z5259,Z1479,Z1479⟩,⟨Z2233,(R Z6148 u71 71),Z2233,Z2233⟩,⟨Z3115,(R Z6965 u70 70),Z3115,Z3115⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4775,Z7704,(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1643 96),Z5459,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2405 48),Z6376,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3333,(R (R Z7079 u71 71) u77 77),Z3333,Z3333⟩⟩,⟨⟨(R u85 Z1126 85),Z4950,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1850,Z5742,Z1850,Z1850⟩,⟨Z2646,Z6672,Z2646,Z2646⟩,⟨Z3540,(R Z7206 u74 74),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z374,Z3823,(R (R Z7394 u55 55) u119 119),Z374⟩,⟨Z1378,Z5165,Z1378,Z1378⟩,⟨Z2141,(R (R Z6030 u70 70) u71 71),Z2141,Z2141⟩,⟨Z2999,(R (R Z6898 u70 70) u71 71),Z2999,Z2999⟩⟩,⟨⟨Z697,Z4293,Z7524,Z697⟩,⟨(R u32 Z1522 32),Z5288,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2274 112),(R Z6192 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3155 u117 117),(R (R (R Z6997 u55 55) u70 70) u119 119),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z990,Z4817,(R (R Z7750 u55 55) u119 119),Z990⟩,⟨Z1712,Z5580,Z1712,Z1712⟩,⟨(R u48 Z2456 48),Z6426,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3397,(R Z7127 u71 71),Z3397,Z3397⟩⟩,⟨⟨(R u32 Z1206 32),Z5042,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u37 Z1885 37),Z5781,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2674,(R Z6729 u70 70),Z2674,Z2674⟩,⟨Z3594,(R (R (R Z7244 u55 55) u74 74) u119 119),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z3856,(R (R (R Z7419 u55 55) u77 77) u119 119),(R (R Z484 u2 2) u9 9)⟩,⟨Z1406,Z5197,Z1406,Z1406⟩,⟨Z2170,(R Z6066 u70 70),Z2170,Z2170⟩,⟨Z3034,(R Z6921 u70 70),Z3034,Z3034⟩⟩,⟨⟨Z747,Z4625,(R (R Z7563 u55 55) u119 119),Z747⟩,⟨(R u96 Z1561 96),Z5330,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u37 Z2313 37),(R Z6234 u77 77),(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3234,(R Z7024 u70 70),Z3234,Z3234⟩⟩,⟨⟨Z1015,Z4880,Z7784,Z1015⟩,⟨(R (R Z1787 u3 3) u33 33),Z5650,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2480 112),(R (R Z6554 u55 55) u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3445,(R Z7160 u71 71),Z3445,Z3445⟩⟩,⟨⟨(R u96 Z1244 96),Z5068,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u37 Z1988 37),Z5831,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨(R u118 (R Z2781 u117 117) 118),(R Z6758 u74 74),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩,⟨Z3647,(R Z7275 u74 74),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3701,(R Z7304 u77 77),(R (R Z188 u66 66) u67 67)⟩,⟨Z1312,Z5113,Z1312,Z1312⟩,⟨(R u112 Z2058 112),Z5871,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2934 113),Z6829,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z567,Z3880,(R Z7455 u77 77),Z567⟩,⟨(R u96 Z1445 96),Z5240,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2214,(R Z6113 u71 71),Z2214,Z2214⟩,⟨Z3087,(R Z6949 u70 70),Z3087,Z3087⟩⟩,⟨⟨Z894,Z4757,Z7630,Z894⟩,⟨(R u96 Z1606 96),Z5393,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2375 112),(R Z6327 u77 77),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3318,(R Z7057 u71 71),Z3318,Z3318⟩⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),Z4924,Z7841,(R u85 (R u69 Z1071 69) 85)⟩,⟨Z1828,Z5706,Z1828,Z1828⟩,⟨(R u113 Z2556 113),Z6643,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3508,(R (R Z7191 u74 74) u77 77),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z320,Z3764,Z7359,Z320⟩,⟨Z1355,Z5139,Z1355,Z1355⟩,⟨Z2110,Z5974,Z2110,Z2110⟩,⟨Z2984,Z6872,Z2984,Z2984⟩⟩,⟨⟨Z634,Z4145,(R (R (R Z7485 u55 55) u77 77) u119 119),Z634⟩,⟨(R Z1488 u21 21),Z5263,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2238,(R Z6160 u71 71),Z2238,Z2238⟩,⟨(R Z3126 u57 57),(R Z6970 u70 70),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4781,Z7717,(R (R Z959 u3 3) u51 51)⟩,⟨(R u96 Z1647 96),Z5522,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2410 48),(R (R Z6388 u55 55) u119 119),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3351,(R Z7093 u71 71),Z3351,Z3351⟩⟩,⟨⟨(R u118 Z1139 118),Z4979,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1854,Z5746,Z1854,Z1854⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6697 u55 55) u119 119),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3559,(R Z7212 u74 74),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u71 71),Z3829,(R Z7402 u77 77),(R (R Z400 u70 70) u71 71)⟩,⟨Z1386,Z5174,Z1386,Z1386⟩,⟨Z2145,(R Z6040 u70 70),Z2145,Z2145⟩,⟨Z3018,(R (R Z6904 u70 70) u74 74),Z3018,Z3018⟩⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z4389,Z7536,(R (R Z721 u70 70) u77 77)⟩,⟨(R u32 Z1532 32),Z5294,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2281 112),(R Z6200 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3165,(R Z7002 u70 70),Z3165,Z3165⟩⟩,⟨⟨Z995,Z4823,(R (R Z7755 u55 55) u119 119),Z995⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5592,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2465 48),Z6508,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3420,(R (R (R Z7133 u55 55) u71 71) u119 119),Z3420,Z3420⟩⟩,⟨⟨(R u32 Z1215 32),Z5056,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u37 (R (R Z1897 u5 5) u33 33) 37),Z5786,(R u37 (R (R Z1897 u5 5) u33 33) 37),(R u37 (R (R Z1897 u5 5) u33 33) 37)⟩,⟨Z2678,(R Z6737 u71 71),Z2678,Z2678⟩,⟨Z3616,(R Z7248 u74 74),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z522,Z3861,(R Z7434 u77 77),Z522⟩,⟨Z1410,Z5202,Z1410,Z1410⟩,⟨(R Z2186 u74 74),(R Z6077 u70 70),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3044,(R Z6926 u70 70),Z3044,Z3044⟩⟩,⟨⟨(R Z773 u77 77),Z4697,(R (R Z7584 u55 55) u119 119),(R Z773 u77 77)⟩,⟨(R u32 Z1574 32),Z5345,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2333,Z6242,Z2333,Z2333⟩,⟨Z3253,(R (R (R Z7032 u55 55) u70 70) u119 119),Z3253,Z3253⟩⟩,⟨⟨Z1019,Z4887,(R (R Z7793 u55 55) u119 119),Z1019⟩,⟨Z1796,Z5671,Z1796,Z1796⟩,⟨(R u112 Z2484 112),Z6566,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3454,(R (R (R Z7169 u55 55) u71 71) u119 119),Z3454,Z3454⟩⟩,⟨⟨Z1254,Z5072,Z1254,Z1254⟩,⟨(R (R Z2024 u101 101) u119 119),Z5836,(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨(R u118 (R Z2785 u117 117) 118),(R Z6763 u74 74),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩,⟨Z3653,(R Z7281 u74 74),Z3653,Z3653⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z3661,(R Z7290 u74 74),Z158⟩,⟨Z1281,Z5083,Z1281,Z1281⟩,⟨(R (R (R Z2029 u71 71) u101 101) u119 119),Z5854,(R (R (R Z2029 u71 71) u101 101) u119 119),(R (R (R Z2029 u71 71) u101 101) u119 119)⟩,⟨(R Z2865 u55 55),(R Z6786 u77 77),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3868,(R Z7441 u77 77),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1418 32),Z5213,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2197,(R Z6090 u70 70),Z2197,Z2197⟩,⟨Z3049,(R (R Z6932 u70 70) u77 77),Z3049,Z3049⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4737,Z7596,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1579 32),Z5359,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R Z2346 u77 77) u101 101),Z6288,(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨(R Z3262 u119 119),(R (R Z7039 u71 71) u74 74),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z1027,Z4900,Z7820,Z1027⟩,⟨(R (R Z1814 u67 67) u97 97),Z5691,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u113 Z2506 113),Z6580,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3465,(R Z7175 u74 74),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z261,Z3708,Z7314,Z261⟩,⟨Z1324,Z5120,Z1324,Z1324⟩,⟨(R u112 Z2070 112),(R (R Z5938 u55 55) u119 119),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2946,Z6836,Z2946,Z2946⟩⟩,⟨⟨Z590,Z3973,(R Z7468 u77 77),Z590⟩,⟨(R u96 Z1456 96),Z5248,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2226,(R Z6119 u71 71),Z2226,Z2226⟩,⟨Z3104,(R Z6956 u70 70),Z3104,Z3104⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4766,(R (R Z7693 u55 55) u119 119),(R (R Z908 u2 2) u50 50)⟩,⟨(R u32 Z1629 32),Z5410,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2386 112),(R Z6340 u77 77),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3323,(R (R Z7068 u71 71) u77 77),Z3323,Z3323⟩⟩,⟨⟨Z1112,Z4933,Z1112,Z1112⟩,⟨Z1840,Z5720,Z1840,Z1840⟩,⟨(R u113 Z2605 113),Z6652,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3528,(R (R (R (R Z7198 u55 55) u74 74) u77 77) u119 119),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z354,Z3773,Z7377,Z354⟩,⟨Z1360,Z5145,Z1360,Z1360⟩,⟨(R (R Z2133 u73 73) u97 97),Z6002,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2991,Z6882,Z2991,Z2991⟩⟩,⟨⟨Z676,Z4197,(R (R Z7497 u55 55) u119 119),Z676⟩,⟨Z1505,Z5269,Z1505,Z1505⟩,⟨(R u48 Z2254 48),(R (R Z6173 u74 74) u77 77),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3134,(R (R (R Z6988 u55 55) u70 70) u119 119),Z3134,Z3134⟩⟩,⟨⟨Z980,Z4791,(R (R Z7728 u55 55) u119 119),Z980⟩,⟨(R u96 Z1652 96),Z5562,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2431 112),Z6406,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3375,(R Z7118 u71 71),Z3375,Z3375⟩⟩,⟨⟨(R (R Z1170 u21 21) u55 55),Z4996,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨Z1865,Z5752,Z1865,Z1865⟩,⟨Z2662,(R Z6715 u70 70),Z2662,Z2662⟩,⟨Z3569,(R (R (R Z7223 u55 55) u74 74) u119 119),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z471,Z3847,(R Z7409 u77 77),Z471⟩,⟨Z1397,Z5186,Z1397,Z1397⟩,⟨Z2155,(R Z6048 u70 70),Z2155,Z2155⟩,⟨Z3026,(R (R Z6911 u70 70) u74 74),Z3026,Z3026⟩⟩,⟨⟨Z737,Z4509,Z7551,Z737⟩,⟨(R u96 Z1547 96),Z5304,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2302,(R (R (R Z6218 u55 55) u74 74) u119 119),Z2302,Z2302⟩,⟨(R Z3182 u54 54),(R Z7008 u70 70),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z1002,Z4848,(R (R Z7765 u55 55) u119 119),Z1002⟩,⟨(R Z1759 u97 97),Z5624,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2473 112),Z6526,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3433,(R (R (R Z7141 u55 55) u71 71) u119 119),Z3433,Z3433⟩⟩,⟨⟨(R u96 Z1229 96),Z5061,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z1950 u54 54),Z5815,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 Z2773 118),(R Z6746 u71 71),(R u118 Z2773 118),(R u118 Z2773 118)⟩,⟨Z3632,(R Z7256 u74 74),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3670,(R Z7294 u77 77),(R (R Z162 u2 2) u3 3)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5097,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u48 Z2038 48),Z5862,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2891 u119 119),(R Z6791 u77 77),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z557,Z3873,(R Z7446 u77 77),Z557⟩,⟨(R u32 Z1425 32),Z5227,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2203,(R Z6098 u70 70),Z2203,Z2203⟩,⟨Z3054,(R (R Z6939 u70 70) u77 77),Z3054,Z3054⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4745,Z7604,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1599 96),Z5371,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2351 48),(R Z6298 u77 77),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7046 u71 71) u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1036,Z4905,(R (R Z7829 u55 55) u119 119),Z1036⟩,⟨Z1819,Z5695,Z1819,Z1819⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6598,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3495,(R Z7181 u74 74),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3756,Z7329,(R (R Z268 u2 2) u5 5)⟩,⟨Z1329,Z5127,Z1329,Z1329⟩,⟨(R u112 Z2076 112),(R Z5956 u70 70),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2965,(R (R Z6852 u55 55) u119 119),Z2965,Z2965⟩⟩,⟨⟨(R Z613 u74 74),Z4017,(R Z7473 u77 77),(R Z613 u74 74)⟩,⟨Z1472,Z5255,Z1472,Z1472⟩,⟨Z2230,(R Z6134 u71 71),Z2230,Z2230⟩,⟨Z3109,(R Z6961 u70 70),Z3109,Z3109⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4770,Z7699,(R (R Z930 u66 66) u81 81)⟩,⟨(R u32 Z1638 32),Z5417,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2401,Z6358,Z2401,Z2401⟩,⟨Z3327,(R (R Z7075 u71 71) u77 77),Z3327,Z3327⟩⟩,⟨⟨(R Z1121 u54 54),Z4942,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1846,Z5733,Z1846,Z1846⟩,⟨(R Z2626 u119 119),Z6664,(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3536,(R Z7202 u74 74),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z365,Z3797,(R (R Z7384 u55 55) u119 119),Z365⟩,⟨Z1374,Z5155,Z1374,Z1374⟩,⟨Z2138,(R (R Z6014 u55 55) u119 119),Z2138,Z2138⟩,⟨Z2996,(R (R Z6888 u70 70) u71 71),Z2996,Z2996⟩⟩,⟨⟨Z680,Z4233,(R (R Z7518 u55 55) u119 119),Z680⟩,⟨Z1519,Z5280,Z1519,Z1519⟩,⟨(R u48 Z2261 48),(R Z6180 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3147,(R Z6992 u70 70),Z3147,Z3147⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z4799,(R (R Z7737 u55 55) u119 119),(R (R Z986 u67 67) u81 81)⟩,⟨(R u96 Z1656 96),Z5570,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2435 112),Z6414,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3393,(R (R (R Z7124 u55 55) u71 71) u119 119),Z3393,Z3393⟩⟩,⟨⟨(R (R Z1199 u71 71) u119 119),Z5007,(R (R Z1199 u71 71) u119 119),(R (R Z1199 u71 71) u119 119)⟩,⟨(R u37 Z1873 37),Z5766,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2671,(R Z6724 u70 70),Z2671,Z2671⟩,⟨Z3577,(R Z7239 u74 74),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R (R Z480 u2 2) u9 9),Z3852,(R Z7414 u77 77),(R (R Z480 u2 2) u9 9)⟩,⟨Z1401,Z5192,Z1401,Z1401⟩,⟨Z2164,(R Z6052 u70 70),Z2164,Z2164⟩,⟨Z3031,(R (R Z6916 u70 70) u74 74),Z3031,Z3031⟩⟩,⟨⟨Z742,Z4569,Z7556,Z742⟩,⟨(R u96 Z1558 96),Z5309,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u37 Z2310 37),(R Z6226 u74 74),(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨(R u118 Z3193 118),(R Z7020 u70 70),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z1011,Z4868,Z7779,Z1011⟩,⟨(R (R Z1763 u66 66) u97 97),Z5635,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2477 112),Z6544,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3439,(R (R (R Z7154 u55 55) u71 71) u119 119),Z3439,Z3439⟩⟩,⟨⟨(R u96 Z1238 96),Z5065,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1977,Z5826,Z1977,Z1977⟩,⟨(R u118 Z2777 118),(R Z6753 u74 74),(R u118 Z2777 118),(R u118 Z2777 118)⟩,⟨Z3641,(R Z7262 u74 74),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z3686,(R Z7300 u77 77),Z185⟩,⟨(R (R Z1306 u73 73) u81 81),Z5107,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u48 Z2047 48),Z5866,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2928 113),Z6808,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3877,(R Z7451 u77 77),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1432 32),Z5232,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2207,(R Z6106 u71 71),Z2207,Z2207⟩,⟨Z3077,(R (R Z6944 u70 70) u77 77),Z3077,Z3077⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4752,(R (R Z7627 u55 55) u119 119),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1603 96),Z5380,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2362 48),(R Z6322 u77 77),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7051 u71 71) u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1040,Z4916,(R (R Z7838 u55 55) u119 119),Z1040⟩,⟨Z1824,Z5700,Z1824,Z1824⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R Z6638 u55 55) u119 119),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3503,(R Z7187 u74 74),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z308,Z3761,Z7355,Z308⟩,⟨Z1342,Z5136,Z1342,Z1342⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5966,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6865 u55 55) u119 119),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z621,Z4053,(R Z7478 u77 77),Z621⟩,⟨Z1482,Z5260,Z1482,Z1482⟩,⟨Z2235,(R (R (R Z6153 u55 55) u71 71) u119 119),Z2235,Z2235⟩,⟨Z3119,(R (R (R Z6967 u55 55) u70 70) u119 119),Z3119,Z3119⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4776,Z7712,(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1644 96),Z5483,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2407 48),Z6378,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3335,(R Z7082 u71 71),Z3335,Z3335⟩⟩,⟨⟨(R u118 (R u85 Z1128 85) 118),Z4971,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z1851,Z5743,Z1851,Z1851⟩,⟨Z2647,(R (R Z6692 u55 55) u119 119),Z2647,Z2647⟩,⟨Z3542,(R Z7208 u74 74),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z377,Z3826,(R Z7398 u77 77),Z377⟩,⟨Z1380,Z5167,Z1380,Z1380⟩,⟨Z2142,(R (R Z6034 u70 70) u74 74),Z2142,Z2142⟩,⟨Z3005,(R (R Z6901 u70 70) u74 74),Z3005,Z3005⟩⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u77 77),Z4309,(R (R Z7527 u55 55) u119 119),(R (R (R Z718 u70 70) u74 74) u77 77)⟩,⟨(R u32 Z1523 32),Z5289,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2275 112),(R Z6194 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3156 u117 117),(R Z6998 u70 70),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z991,Z4818,Z7751,Z991⟩,⟨Z1723,Z5583,Z1723,Z1723⟩,⟨(R u48 Z2457 48),(R (R Z6436 u55 55) u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3399,(R Z7128 u71 71),Z3399,Z3399⟩⟩,⟨⟨(R u32 Z1209 32),Z5043,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u37 (R (R Z1893 u5 5) u33 33) 37),Z5782,(R u37 (R (R Z1893 u5 5) u33 33) 37),(R u37 (R (R Z1893 u5 5) u33 33) 37)⟩,⟨Z2675,(R Z6730 u70 70),Z2675,Z2675⟩,⟨Z3613,(R Z7245 u74 74),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z512,Z3857,(R Z7420 u77 77),Z512⟩,⟨Z1407,Z5198,Z1407,Z1407⟩,⟨Z2183,(R Z6067 u70 70),Z2183,Z2183⟩,⟨Z3035,(R Z6922 u70 70),Z3035,Z3035⟩⟩,⟨⟨Z749,Z4629,Z7565,Z749⟩,⟨Z1570,Z5332,Z1570,Z1570⟩,⟨Z2314,Z6238,Z2314,Z2314⟩,⟨(R Z3235 u55 55),(R Z7025 u70 70),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z1016,Z4881,Z7786,Z1016⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5652,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2481 112),(R (R Z6556 u55 55) u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3446,(R Z7161 u71 71),Z3446,Z3446⟩⟩,⟨⟨(R u96 Z1245 96),Z5069,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u37 Z1990 37),Z5832,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨(R u118 (R Z2782 u117 117) 118),(R (R (R Z6760 u55 55) u74 74) u119 119),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩,⟨Z3649,(R Z7277 u74 74),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3703,(R Z7305 u77 77),(R (R Z189 u66 66) u67 67)⟩,⟨Z1315,Z5115,Z1315,Z1315⟩,⟨(R u112 Z2061 112),Z5872,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2936 113),Z6830,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z579,Z3881,(R (R (R Z7457 u55 55) u77 77) u119 119),Z579⟩,⟨(R u96 Z1446 96),Z5241,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2217,(R Z6114 u71 71),Z2217,Z2217⟩,⟨Z3092,(R Z6950 u70 70),Z3092,Z3092⟩⟩,⟨⟨(R Z904 u2 2),Z4758,Z7632,(R Z904 u2 2)⟩,⟨(R u96 Z1607 96),Z5394,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2376 112),(R Z6328 u77 77),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3319,(R Z7058 u71 71),Z3319,Z3319⟩⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),Z4926,Z7842,(R u85 (R u69 Z1076 69) 85)⟩,⟨Z1830,Z5707,Z1830,Z1830⟩,⟨(R u113 Z2557 113),Z6644,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3510,(R (R Z7192 u74 74) u77 77),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3765,Z7360,(R (R Z322 u3 3) u5 5)⟩,⟨(R Z1356 u74 74),Z5140,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2112,Z5978,Z2112,Z2112⟩,⟨Z2985,Z6873,Z2985,Z2985⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4157,(R Z7486 u77 77),(R (R Z639 u5 5) u9 9)⟩,⟨(R u85 Z1497 85),Z5264,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2240,(R Z6162 u71 71),Z2240,Z2240⟩,⟨(R Z3127 u57 57),(R Z6982 u70 70),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4782,(R (R Z7719 u55 55) u119 119),(R (R Z960 u3 3) u51 51)⟩,⟨(R u96 Z1648 96),Z5537,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2411 48),Z6390,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3352,(R Z7097 u71 71),Z3352,Z3352⟩⟩,⟨⟨Z1148,Z4984,Z1148,Z1148⟩,⟨Z1856,Z5748,Z1856,Z1856⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6698 u55 55) u119 119),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3560,(R Z7213 u74 74),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),Z3830,(R Z7404 u77 77),(R (R Z401 u70 70) u71 71)⟩,⟨Z1388,Z5178,Z1388,Z1388⟩,⟨Z2146,(R (R Z6042 u70 70) u77 77),Z2146,Z2146⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z6906 u70 70) u74 74),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z4397,Z7538,(R (R Z723 u70 70) u74 74)⟩,⟨(R u32 Z1533 32),Z5297,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2285 112),(R Z6206 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3168,(R Z7003 u70 70),Z3168,Z3168⟩⟩,⟨⟨Z996,Z4824,Z7756,Z996⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5597,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2466 48),Z6510,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3424,(R Z7134 u71 71),Z3424,Z3424⟩⟩,⟨⟨(R u32 Z1216 32),Z5057,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1924,Z5787,Z1924,Z1924⟩,⟨Z2679,(R Z6738 u71 71),Z2679,Z2679⟩,⟨Z3617,(R Z7251 u74 74),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z531,Z3862,(R Z7435 u77 77),Z531⟩,⟨Z1411,Z5203,Z1411,Z1411⟩,⟨(R Z2187 u74 74),(R Z6079 u70 70),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3045,(R (R (R Z6928 u55 55) u70 70) u119 119),Z3045,Z3045⟩⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z4701,Z7585,(R (R Z774 u71 71) u77 77)⟩,⟨(R u32 Z1575 32),Z5349,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2342 u101 101),Z6254,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨(R Z3258 u119 119),(R (R (R Z7033 u55 55) u70 70) u119 119),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z1021,Z4895,Z7794,Z1021⟩,⟨Z1797,Z5681,Z1797,Z1797⟩,⟨(R u112 Z2485 112),Z6568,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3455,(R Z7171 u71 71),Z3455,Z3455⟩⟩,⟨⟨Z1255,Z5075,Z1255,Z1255⟩,⟨(R (R Z2025 u71 71) u101 101),Z5837,(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,⟨Z2840,(R (R Z6775 u55 55) u119 119),Z2840,Z2840⟩,⟨Z3654,(R Z7282 u74 74),Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z3663,(R Z7291 u74 74),Z159⟩,⟨Z1284,Z5086,Z1284,Z1284⟩,⟨Z2030,Z5855,Z2030,Z2030⟩,⟨(R Z2866 u54 54),(R Z6787 u77 77),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z544,Z3869,(R Z7442 u77 77),Z544⟩,⟨(R u32 Z1419 32),Z5217,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2199,(R Z6092 u70 70),Z2199,Z2199⟩,⟨Z3050,(R (R Z6933 u70 70) u77 77),Z3050,Z3050⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4739,Z7599,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1580 32),Z5361,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R (R Z2347 u77 77) u101 101),Z6290,(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3264,(R (R Z7042 u71 71) u74 74),Z3264,Z3264⟩⟩,⟨⟨Z1028,Z4902,Z7822,Z1028⟩,⟨(R (R Z1815 u67 67) u97 97),Z5692,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u113 Z2508 113),(R (R Z6586 u55 55) u119 119),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3488,(R Z7177 u74 74),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z262,Z3710,(R (R Z7316 u55 55) u119 119),Z262⟩,⟨Z1325,Z5122,Z1325,Z1325⟩,⟨(R u112 Z2071 112),Z5943,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2958,Z6838,Z2958,Z2958⟩⟩,⟨⟨Z591,Z3977,(R (R (R Z7470 u55 55) u77 77) u119 119),Z591⟩,⟨(R u96 Z1457 96),Z5250,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2227,(R Z6126 u71 71),Z2227,Z2227⟩,⟨Z3105,(R Z6957 u70 70),Z3105,Z3105⟩⟩,⟨⟨Z920,Z4767,Z7694,Z920⟩,⟨(R u32 Z1632 32),Z5411,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2388 112),(R Z6342 u77 77),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3324,(R (R Z7069 u71 71) u77 77),Z3324,Z3324⟩⟩,⟨⟨(R Z1116 u21 21),Z4935,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1843,Z5727,Z1843,Z1843⟩,⟨(R u113 Z2615 113),(R (R Z6658 u55 55) u119 119),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3531,(R (R Z7199 u74 74) u77 77),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z356,Z3774,(R (R Z7379 u55 55) u119 119),Z356⟩,⟨Z1362,Z5146,Z1362,Z1362⟩,⟨(R (R Z2134 u73 73) u97 97),Z6004,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2993,(R (R (R Z6884 u70 70) u71 71) u74 74),Z2993,Z2993⟩⟩,⟨⟨Z677,Z4209,Z7500,Z677⟩,⟨(R u85 Z1507 85),Z5272,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2255 48),(R (R Z6174 u74 74) u77 77),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3137,(R Z6989 u70 70),Z3137,Z3137⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4795,(R (R Z7729 u55 55) u119 119),(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1653 96),Z5563,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2432 112),Z6408,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3384,(R Z7119 u71 71),Z3384,Z3384⟩⟩,⟨⟨(R (R Z1172 u21 21) u55 55),Z4998,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨Z1866,Z5760,Z1866,Z1866⟩,⟨Z2663,(R Z6717 u70 70),Z2663,Z2663⟩,⟨Z3572,(R Z7225 u74 74),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z472,Z3848,(R Z7410 u77 77),Z472⟩,⟨Z1398,Z5188,Z1398,Z1398⟩,⟨Z2156,(R Z6049 u70 70),Z2156,Z2156⟩,⟨Z3028,(R (R (R (R Z6913 u55 55) u70 70) u74 74) u119 119),Z3028,Z3028⟩⟩,⟨⟨Z738,Z4533,(R (R Z7553 u55 55) u119 119),Z738⟩,⟨(R u96 Z1549 96),Z5305,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u37 Z2304 37),(R (R (R Z6220 u55 55) u74 74) u119 119),(R u37 Z2304 37),(R u37 Z2304 37)⟩,⟨(R Z3184 u54 54),(R Z7016 u70 70),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z1004,Z4854,Z7767,Z1004⟩,⟨(R (R Z1760 u66 66) u97 97),Z5627,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2474 112),Z6532,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3434,(R Z7142 u71 71),Z3434,Z3434⟩⟩,⟨⟨(R u96 Z1232 96),Z5062,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u118 Z1962 118),Z5816,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2774 118),(R Z6748 u74 74),(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3633,(R Z7258 u74 74),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3672,(R Z7296 u77 77),(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1302 u81 81),Z5100,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u48 Z2039 48),Z5863,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2921 113),(R Z6792 u77 77),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3874,(R Z7447 u77 77),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1426 32),Z5229,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2204,(R Z6100 u70 70),Z2204,Z2204⟩,⟨Z3073,(R (R Z6940 u70 70) u77 77),Z3073,Z3073⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4746,(R (R Z7614 u55 55) u119 119),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1600 96),Z5372,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2352 48),(R Z6306 u77 77),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7047 u71 71) u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1037,Z4910,Z7831,Z1037⟩,⟨Z1820,Z5696,Z1820,Z1820⟩,⟨(R u113 Z2550 113),Z6599,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3496,(R (R (R Z7184 u55 55) u74 74) u119 119),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3758,Z7331,(R (R Z269 u2 2) u5 5)⟩,⟨Z1333,Z5129,Z1333,Z1333⟩,⟨Z2083,(R Z5958 u71 71),Z2083,Z2083⟩,⟨(R (R Z2967 u50 50) u57 57),Z6853,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z614 u74 74),Z4025,(R (R (R Z7475 u55 55) u77 77) u119 119),(R Z614 u74 74)⟩,⟨Z1473,Z5257,Z1473,Z1473⟩,⟨Z2231,(R Z6142 u71 71),Z2231,Z2231⟩,⟨Z3113,(R Z6962 u70 70),Z3113,Z3113⟩⟩,⟨⟨(R Z931 u81 81),Z4773,(R (R Z7701 u55 55) u119 119),(R Z931 u81 81)⟩,⟨(R u32 Z1640 32),Z5422,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2402 48),Z6360,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3328,(R (R Z7076 u71 71) u77 77),Z3328,Z3328⟩⟩,⟨⟨(R u85 Z1122 85),Z4946,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1847,Z5738,Z1847,Z1847⟩,⟨Z2628,Z6666,Z2628,Z2628⟩,⟨Z3538,(R Z7204 u74 74),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z366,Z3799,(R (R Z7392 u55 55) u119 119),Z366⟩,⟨Z1375,Z5159,Z1375,Z1375⟩,⟨Z2139,Z6018,Z2139,Z2139⟩,⟨Z2997,(R (R Z6894 u70 70) u71 71),Z2997,Z2997⟩⟩,⟨⟨Z694,Z4245,Z7521,Z694⟩,⟨(R u32 Z1520 32),Z5286,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2269 112),(R Z6182 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3152 u117 117),(R Z6994 u70 70),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z4805,Z7738,(R (R Z988 u67 67) u81 81)⟩,⟨(R u96 Z1657 96),Z5578,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2436 112),Z6422,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3394,(R Z7125 u71 71),Z3394,Z3394⟩⟩,⟨⟨Z1201,Z5017,Z1201,Z1201⟩,⟨(R u37 Z1874 37),Z5772,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨Z2672,(R Z6725 u70 70),Z2672,Z2672⟩,⟨Z3589,(R Z7241 u74 74),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u9 9),Z3854,(R Z7416 u77 77),(R (R Z481 u2 2) u9 9)⟩,⟨Z1402,Z5194,Z1402,Z1402⟩,⟨Z2167,(R Z6058 u70 70),Z2167,Z2167⟩,⟨Z3032,(R Z6918 u70 70),Z3032,Z3032⟩⟩,⟨⟨Z745,Z4601,(R (R Z7561 u55 55) u119 119),Z745⟩,⟨(R u96 Z1559 96),Z5311,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2311,(R Z6228 u74 74),Z2311,Z2311⟩,⟨Z3207,(R Z7021 u70 70),Z3207,Z3207⟩⟩,⟨⟨Z1012,Z4878,Z7781,Z1012⟩,⟨Z1765,Z5638,Z1765,Z1765⟩,⟨(R u112 Z2478 112),Z6546,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3441,(R Z7155 u71 71),Z3441,Z3441⟩⟩,⟨⟨(R u96 Z1241 96),Z5066,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u37 Z1978 37),Z5827,(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨(R u118 Z2778 118),(R Z6754 u74 74),(R u118 Z2778 118),(R u118 Z2778 118)⟩,⟨Z3642,(R Z7264 u74 74),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z3697,(R Z7301 u77 77),Z186⟩,⟨Z1307,Z5108,Z1307,Z1307⟩,⟨(R u48 Z2048 48),Z5867,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2930 113),Z6811,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3878,(R Z7452 u77 77),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1440 96),Z5235,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2208,(R (R Z6110 u71 71) u77 77),Z2208,Z2208⟩,⟨Z3078,(R Z6946 u70 70),Z3078,Z3078⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4754,(R (R Z7628 u55 55) u119 119),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1604 96),Z5381,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2363 48),(R Z6324 u77 77),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7052 u71 71) u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1041,Z4921,(R (R Z7839 u55 55) u119 119),Z1041⟩,⟨Z1825,Z5703,Z1825,Z1825⟩,⟨(R u118 (R u113 Z2554 113) 118),(R (R Z6640 u55 55) u119 119),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3505,(R (R Z7188 u74 74) u77 77),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z309,Z3762,Z7356,Z309⟩,⟨Z1351,Z5137,Z1351,Z1351⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z5970 u77 77),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2978,(R (R Z6870 u55 55) u119 119),Z2978,Z2978⟩⟩,⟨⟨Z622,Z4101,(R (R (R Z7483 u55 55) u77 77) u119 119),Z622⟩,⟨Z1485,Z5261,Z1485,Z1485⟩,⟨Z2236,(R (R (R Z6156 u55 55) u71 71) u119 119),Z2236,Z2236⟩,⟨Z3120,(R Z6968 u70 70),Z3120,Z3120⟩⟩,⟨⟨Z936,Z4779,(R (R Z7714 u55 55) u119 119),Z936⟩,⟨(R u96 Z1645 96),Z5505,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2408 48),Z6380,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3337,(R Z7088 u71 71),Z3337,Z3337⟩⟩,⟨⟨(R u118 (R u85 Z1130 85) 118),Z4973,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨Z1852,Z5744,Z1852,Z1852⟩,⟨Z2648,(R (R Z6694 u55 55) u119 119),Z2648,Z2648⟩,⟨Z3553,(R Z7209 u74 74),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z378,Z3827,(R Z7400 u77 77),Z378⟩,⟨Z1381,Z5168,Z1381,Z1381⟩,⟨Z2143,(R (R Z6036 u70 70) u74 74),Z2143,Z2143⟩,⟨Z3006,(R (R (R Z6902 u70 70) u74 74) u77 77),Z3006,Z3006⟩⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u77 77),Z4349,Z7528,(R (R (R Z719 u70 70) u74 74) u77 77)⟩,⟨(R u32 Z1530 32),Z5291,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2279 112),(R Z6196 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3157 u117 117),(R Z6999 u70 70),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z992,Z4821,Z7752,Z992⟩,⟨(R (R Z1733 u33 33) u50 50),Z5586,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2461 48),Z6442,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3412,(R Z7130 u71 71),Z3412,Z3412⟩⟩,⟨⟨(R u32 Z1210 32),Z5052,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u37 (R (R Z1894 u5 5) u33 33) 37),Z5784,(R u37 (R (R Z1894 u5 5) u33 33) 37),(R u37 (R (R Z1894 u5 5) u33 33) 37)⟩,⟨Z2676,(R (R Z6731 u71 71) u74 74),Z2676,Z2676⟩,⟨Z3614,(R Z7246 u74 74),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z518,Z3859,(R Z7421 u77 77),Z518⟩,⟨Z1408,Z5200,Z1408,Z1408⟩,⟨(R Z2184 u74 74),(R Z6074 u70 70),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3041,(R Z6923 u70 70),Z3041,Z3041⟩⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z4673,Z7578,(R (R Z771 u71 71) u77 77)⟩,⟨Z1572,Z5333,Z1572,Z1572⟩,⟨(R u37 Z2315 37),Z6239,(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨(R Z3236 u55 55),(R Z7026 u70 70),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z1017,Z4882,(R (R Z7791 u55 55) u119 119),Z1017⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5658,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2482 112),Z6560,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3447,(R (R (R Z7167 u55 55) u71 71) u119 119),Z3447,Z3447⟩⟩,⟨⟨(R u96 Z1247 96),Z5070,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u37 Z1992 37),Z5833,(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨(R u118 (R Z2783 u117 117) 118),(R Z6761 u74 74),(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩,⟨Z3651,(R (R (R Z7279 u55 55) u74 74) u119 119),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3704,(R Z7306 u77 77),(R (R Z190 u66 66) u67 67)⟩,⟨Z1316,Z5116,Z1316,Z1316⟩,⟨(R u112 Z2064 112),Z5875,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2937 113),Z6832,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z580,Z3884,(R Z7458 u77 77),Z580⟩,⟨(R u96 Z1450 96),Z5242,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2219,(R Z6115 u71 71),Z2219,Z2219⟩,⟨Z3099,(R Z6952 u70 70),Z3099,Z3099⟩⟩,⟨⟨(R Z905 u50 50),Z4760,Z7688,(R Z905 u50 50)⟩,⟨(R u96 Z1608 96),Z5395,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2377 112),(R (R (R Z6334 u55 55) u77 77) u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3320,(R (R (R Z7064 u55 55) u71 71) u119 119),Z3320,Z3320⟩⟩,⟨⟨(R u85 (R u69 Z1082 69) 85),Z4929,(R (R Z7849 u55 55) u119 119),(R u85 (R u69 Z1082 69) 85)⟩,⟨Z1832,Z5712,Z1832,Z1832⟩,⟨(R u113 Z2558 113),Z6646,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3512,(R (R Z7193 u74 74) u77 77),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3767,(R (R Z7366 u55 55) u119 119),(R (R Z323 u3 3) u5 5)⟩,⟨(R Z1357 u74 74),Z5141,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2115,Z5986,Z2115,Z2115⟩,⟨Z2986,(R (R Z6878 u55 55) u119 119),Z2986,Z2986⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4169,(R Z7487 u77 77),(R (R Z640 u5 5) u9 9)⟩,⟨Z1499,Z5265,Z1499,Z1499⟩,⟨(R u48 Z2248 48),(R Z6166 u71 71),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3130 u57 57),(R Z6983 u70 70),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4783,Z7720,(R (R Z962 u3 3) u51 51)⟩,⟨(R u96 Z1649 96),Z5543,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2428 112),Z6392,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3359,(R (R (R Z7103 u55 55) u71 71) u119 119),Z3359,Z3359⟩⟩,⟨⟨Z1154,Z4985,Z1154,Z1154⟩,⟨Z1857,Z5749,Z1857,Z1857⟩,⟨Z2659,(R (R Z6700 u55 55) u119 119),Z2659,Z2659⟩,⟨Z3561,(R Z7214 u74 74),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z3831,(R Z7405 u77 77),(R (R Z403 u70 70) u71 71)⟩,⟨Z1389,Z5183,Z1389,Z1389⟩,⟨Z2151,(R (R Z6044 u70 70) u77 77),Z2151,Z2151⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z6907 u70 70) u74 74),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z724,Z4401,(R (R Z7548 u55 55) u119 119),Z724⟩,⟨(R u32 Z1534 32),Z5298,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2286 112),(R Z6208 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3179 u54 54),(R (R (R Z7005 u55 55) u70 70) u119 119),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z997,Z4825,Z7758,Z997⟩,⟨Z1749,Z5601,Z1749,Z1749⟩,⟨(R u48 Z2468 48),(R (R Z6518 u55 55) u119 119),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3427,(R Z7135 u71 71),Z3427,Z3427⟩⟩,⟨⟨(R u32 Z1218 32),Z5058,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u37 Z1925 37),Z5788,(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨Z2680,(R Z6739 u71 71),Z2680,Z2680⟩,⟨Z3618,(R (R (R Z7253 u55 55) u74 74) u119 119),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z533 u3 3) u9 9),Z3863,(R Z7437 u77 77),(R (R Z533 u3 3) u9 9)⟩,⟨Z1412,Z5204,Z1412,Z1412⟩,⟨(R Z2188 u74 74),(R Z6080 u70 70),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3046,(R Z6929 u70 70),Z3046,Z3046⟩⟩,⟨⟨(R Z775 u71 71),Z4705,Z7587,(R Z775 u71 71)⟩,⟨(R u32 Z1576 32),Z5353,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R (R Z2343 u77 77) u101 101),Z6272,(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨(R Z3259 u119 119),(R Z7034 u70 70),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z1023,Z4896,Z7795,Z1023⟩,⟨Z1799,Z5685,Z1799,Z1799⟩,⟨(R u112 Z2487 112),Z6574,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3456,(R Z7172 u71 71),Z3456,Z3456⟩⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z5077,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R (R (R Z2026 u71 71) u101 101) u119 119),Z5848,(R (R (R Z2026 u71 71) u101 101) u119 119),(R (R (R Z2026 u71 71) u101 101) u119 119)⟩,⟨(R (R Z2861 u54 54) u55 55),(R Z6779 u77 77),(R (R Z2861 u54 54) u55 55),(R (R Z2861 u54 54) u55 55)⟩,⟨Z3656,(R (R (R Z7287 u55 55) u74 74) u119 119),Z3656,Z3656⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34334 ok34334)
