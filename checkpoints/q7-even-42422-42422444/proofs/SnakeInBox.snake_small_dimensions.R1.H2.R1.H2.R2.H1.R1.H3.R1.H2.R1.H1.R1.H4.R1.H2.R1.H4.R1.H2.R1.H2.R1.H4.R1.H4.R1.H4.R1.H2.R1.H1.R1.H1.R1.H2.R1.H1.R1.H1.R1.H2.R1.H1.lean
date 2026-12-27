import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s18691 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 134151559610406) (lf 548875) (lf 548875)) (lf 17114325179) (lf 132506789388457) (lf 3424599)) (node (node (lf 50029859676187) (lf 8781695112063214223410) (lf 50029859676187) (lf 50029859676187)) (lf 129757137731789) (lf 1974385) (lf 1080949679992627228)) (node (lf 129754989985965) (lf 1761367) (lf 136905775554777) (lf 1144046255204073539)) (node (lf 135802102669479) (lf 138003407790235) (lf 3178765) (lf 134150485868566))) (node (node (node (lf 1207006483456327690) (lf 1933420) (lf 1207006483456327690) (lf 1207006483456327690)) (lf 614467) (lf 7449960523) (lf 3342697)) (node (node (lf 14832607389) (lf 129755928952906) (lf 14832607389) (lf 14832607389)) (lf 122609439695047) (lf 16577880243) (lf 900814488306475052)) (node (lf 1071961176664227982) (lf 135804116164807) (lf 139105067229403) (lf 9076473702282449567758)) (node (lf 3825639449) (lf 14832804045) (lf 3490077) (lf 8781541974282720559126))) (node (node (node (lf 927837191354318991) (lf 134153975529546) (lf 927837191354318991) (lf 927837191354318991)) (lf 7047028807) (lf 13429734148749316948012) (lf 3228023)) (node (node (lf 999903581552427150) (lf 137454792163436) (lf 999903581552427150) (lf 999903581552427150)) (lf 7583965261) (lf 139104664461525) (lf 837769590745808950)) (node (lf 1466419) (lf 5973385289) (lf 139104127525053) (lf 9002812826777043746830)) (node (lf 138001394393243) (lf 14967038159) (lf 3195187) (lf 1261594))) (node (node (node (lf 47830836387863) (lf 137454926381166) (lf 47830836387863) (lf 47830836387863)) (lf 120410416455883) (lf 69826572574767) (lf 3506557)) (node (node (lf 335911) (lf 9076843030437243453514) (lf 335911) (lf 335911)) (lf 120410953392339) (lf 1684415537855774774) (lf 1144024264971190339)) (node (lf 134702591025331) (lf 67626072694859) (lf 3162371) (lf 9003083042754686468110)) (node (lf 16980091067) (lf 1925349) (lf 3162443) (lf 9076870025646728658970)))) (node (node (node (node (lf 145138219417616) (lf 1458226) (lf 145138219417616) (lf 145138219417616)) (lf 12819226783) (lf 132506789159081) (lf 3408225)) (node (node (lf 120407194837147) (lf 9224471013028577312818) (lf 120407194837147) (lf 120407194837147)) (lf 43435743043599) (lf 132507192107185) (lf 810734798842003486)) (node (lf 61027123585063) (lf 65426780905495) (lf 1121531563521802424) (lf 7896134291938117009438)) (node (lf 135801968418967) (lf 9224362949183415074970) (lf 3244303) (lf 8781451902290172985366))) (node (node (node (lf 25840603766799) (lf 2048122) (lf 25840603766799) (lf 25840603766799)) (lf 12027664488512367419458) (lf 16846266603) (lf 3211631)) (node (node (lf 52228882915351) (lf 137452510462026) (lf 52228882915351) (lf 52228882915351)) (lf 122609439694991) (lf 2007157) (lf 1144008871808360492)) (node (lf 7583703085) (lf 122609976533143) (lf 138004481663163) (lf 91268994875406)) (node (lf 12416639129) (lf 14832738461) (lf 3260709) (lf 9076707893861119770646))) (node (node (node (lf 13960085649) (lf 137453047332946) (lf 13960085649) (lf 13960085649)) (lf 127557309112518) (lf 139104127590605) (lf 3342711)) (node (node (lf 1368103) (lf 137455463252086) (lf 1368103) (lf 1368103)) (lf 14027448521) (lf 9298276040563618513076) (lf 1144014369366499382)) (node (lf 168229171806259) (lf 16711885015) (lf 1139548160517701820) (lf 115458251046926)) (node (lf 138001260109979) (lf 14966972575) (lf 3408183) (lf 127553684439066))) (node (node (node (lf 118209782161559) (lf 108863597101106) (lf 118209782161559) (lf 118209782161559)) (lf 119860593524939) (lf 13503521126143666798638) (lf 783705504496336912)) (node (node (lf 128104984289447) (lf 9224435013918372233320) (lf 128104984289447) (lf 128104984289447)) (lf 133055538430163) (lf 136905775308983) (lf 1080977167783411779)) (node (lf 16443220149) (lf 104576584825608357357895706) (lf 3252619) (lf 9224470993237368012814)) (node (lf 12684992669) (lf 15906709733) (lf 3342667) (lf 127554489745446)))) (node (node (node (node (lf 122891) (lf 129754318340146) (lf 122891) (lf 122891)) (lf 1564861) (lf 1080992018976014504) (lf 3195235)) (node (node (lf 119857371906203) (lf 127556637229126) (lf 119857371906203) (lf 119857371906203)) (lf 100949364581849158054887438) (lf 1085498367650955440) (lf 927828389891956766)) (node (lf 131403519221927) (lf 135804250415315) (lf 69827377979483) (lf 9371927876426256826426)) (node (lf 7010591510958326464662) (lf 8389369941) (lf 3326231) (lf 111060741341206))) (node (node (node (lf 9961593097067841052682) (lf 130855172161606) (lf 9961593097067841052682) (lf 9961593097067841052682)) (lf 118211393167559) (lf 16846250187) (lf 3375473)) (node (node (lf 105014032031887) (lf 134154512400466) (lf 105014032031887) (lf 105014032031887)) (lf 131405532684431) (lf 1675407239156768820) (lf 927837185984978990)) (node (lf 11879702673) (lf 8191327264458147414166) (lf 9372076526007534436538) (lf 111060204470286)) (node (lf 12416524441) (lf 8523604055) (lf 3211559) (lf 9076861016248450646038))) (node (node (node (lf 1745049) (lf 135255500439656) (lf 1745049) (lf 1745049)) (lf 58829979639883) (lf 8855504637150434525356) (lf 3187075)) (node (node (lf 161631833538599) (lf 8781695123058330501190) (lf 161631833538599) (lf 161631833538599)) (lf 16174948557) (lf 9298276040562678857908) (lf 963872580610580538)) (node (lf 133053122248883) (lf 14564368537) (lf 14093884496544365527102) (lf 135249460641806)) (node (lf 1126004372998078618) (lf 1827037) (lf 3375425) (lf 135250265948186))) (node (node (node (lf 117659959230615) (lf 130853829984306) (lf 117659959230615) (lf 117659959230615)) (lf 1679437) (lf 132507191861423) (lf 1116971880478695440)) (node (node (lf 127555698237606) (lf 9076870070726705397868) (lf 127555698237606) (lf 127555698237606)) (lf 1531274456747122770) (lf 1144050661371822262) (lf 1117009263874179139)) (node (lf 30239992635415) (lf 138003542139083) (lf 3326211) (lf 91269531746326)) (node (lf 4228341791) (lf 1908841) (lf 3195219) (lf 135251071254566)))) (node (node (node (node (lf 5033287691) (lf 1622086) (lf 5033287691) (lf 5033287691)) (lf 1548465) (lf 7449976939) (lf 3342691)) (node (node (lf 6241361947) (lf 135253218738246) (lf 6241361947) (lf 6241361947)) (lf 114912858300559) (lf 16443662547) (lf 1134993975838007326)) (node (lf 855780697969049742) (lf 135804250415255) (lf 13946306041455445884986) (lf 82472901722126)) (node (lf 9076653869361651826838) (lf 14832853205) (lf 3490073) (lf 135249997512726))) (node (node (node (lf 113811198828687) (lf 115462277578826) (lf 113811198828687) (lf 113811198828687)) (lf 14362984647) (lf 68727060930637) (lf 3309941)) (node (node (lf 855771350710796430) (lf 134155988795496) (lf 855771350710796430) (lf 855771350710796430)) (lf 8781650092566125265038) (lf 139104933028069) (lf 1116988373153112110)) (node (lf 16174686381) (lf 9076798001593970114710) (lf 14020088509751603462204) (lf 134149948997646)) (node (lf 67623924949019) (lf 14967070935) (lf 3326247) (lf 9224470997635414523926))) (node (node (node (lf 14295670941) (lf 135255768875116) (lf 14295670941) (lf 14295670941)) (lf 99739700883462732043010058) (lf 1957999) (lf 3309947)) (node (node (lf 12215189671) (lf 9003083073541012045894) (lf 12215189671) (lf 12215189671)) (lf 16174948497) (lf 66528440148023) (lf 927851479636181059)) (node (lf 3825639475) (lf 9150562459341049888920) (lf 1148555360443678910) (lf 9003056021156922195982)) (node (lf 8389107741) (lf 1810641) (lf 3211591) (lf 129752707727386))) (node (node (node (lf 1261056277933662230) (lf 9002902918560800620594) (lf 1261056277933662230) (lf 1261056277933662230)) (lf 130306960629963) (lf 1144046262788374702) (lf 837753098071392280)) (node (node (lf 499757) (lf 9224480052113669275756) (lf 499757) (lf 499757)) (lf 14832804051) (lf 2039929) (lf 1117012562409111619)) (node (lf 93696104730989123407757334) (lf 122610245001371) (lf 3178761) (lf 111060741341206)) (node (lf 8523341855) (lf 1621357445551554600) (lf 3342675) (lf 115459861659686))))) (node (node (node (node (node (lf 17314627594) (lf 135251071254566) (lf 17314627594) (lf 17314627594)) (lf 12819292335) (lf 136904835899561) (lf 3391835)) (node (node (lf 50031738707979) (lf 9224416969833048768562) (lf 50031738707979) (lf 50031738707979)) (lf 1695823) (lf 62129856946281) (lf 1116978477548462108)) (node (lf 15839232173) (lf 65426781003847) (lf 136905641238713) (lf 1135043453861691459)) (node (lf 105015642841255) (lf 9224371956933029675210) (lf 3244301) (lf 135249997512726))) (node (node (node (lf 1207006484530069514) (lf 1949806) (lf 1207006484530069514) (lf 1207006484530069514)) (lf 680003) (lf 8255266891) (lf 3457387)) (node (node (lf 120958896808090) (lf 130855440597066) (lf 120958896808090) (lf 120958896808090)) (lf 131405532717255) (lf 16846315731) (lf 918828887084392492)) (node (lf 3288719405) (lf 118211661586583) (lf 139105067229371) (lf 9224047654872394416142)) (node (lf 8120639513) (lf 16980353237) (lf 3490079) (lf 8560199059796312801302))) (node (node (node (lf 113261375897743) (lf 135253487173706) (lf 113261375897743) (lf 113261375897743)) (lf 128107132035271) (lf 13429788191944845393964) (lf 3252619)) (node (node (lf 19596148776) (lf 134156391448686) (lf 19596148776) (lf 19596148776)) (lf 7583965257) (lf 139104664330421) (lf 954863182198366262)) (node (lf 32439284441139) (lf 8120901657) (lf 1139548161054703836) (lf 9076599803072016171022)) (node (lf 105015911276699) (lf 17114587351) (lf 3277107) (lf 108861986488346))) (node (node (node (lf 47832447000599) (lf 135256305746036) (lf 47832447000599) (lf 47832447000599)) (lf 129206509478091) (lf 62129856700463) (lf 3359103)) (node (node (lf 7046766631) (lf 8781713139655863271498) (lf 7046766631) (lf 7046766631)) (lf 133605361377491) (lf 140204444672243) (lf 1080976068271767619)) (node (lf 12685058227) (lf 50033349713947) (lf 3195139) (lf 9076870019049658892302)) (node (lf 12685058221) (lf 1990885) (lf 3195211) (lf 97867675353126)))) (node (node (node (node (lf 145140366901264) (lf 108863597101106) (lf 145140366901264) (lf 145140366901264)) (lf 17114325167) (lf 136904835670185) (lf 3440993)) (node (node (lf 120409073885339) (lf 9224480020227832070194) (lf 120409073885339) (lf 120409073885339)) (lf 61028197556239) (lf 1085498367919587536) (lf 837756396606275614)) (node (lf 61026049777679) (lf 103366625961301253300994070) (lf 1121531562716496056) (lf 9150512888952648220702)) (node (lf 105015642742935) (lf 9224371956382669815962) (lf 3211543) (lf 9076599807470062682134))) (node (node (node (lf 43432789811215) (lf 111063962566726) (lf 43432789811215) (lf 43432789811215)) (lf 1468216364308684866) (lf 15906726091) (lf 3244399)) (node (node (lf 10551960982613777367054) (lf 127557442535506) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 131405532717199) (lf 68727597867093) (lf 837765192699297838)) (node (lf 7583703057) (lf 135804653068439) (lf 9372081034555501134042) (lf 91268994875406)) (node (lf 16711622839) (lf 16980353181) (lf 3309861) (lf 9224281846451064619030))) (node (node (node (lf 1286297) (lf 129757942218856) (lf 1286297) (lf 1286297)) (lf 127557845983430) (lf 139104127393965) (lf 3424633)) (node (node (lf 30239724216359) (lf 8560199086184591867974) (lf 30239724216359) (lf 30239724216359)) (lf 16174948559) (lf 9298276040563618382004) (lf 900822184887869498)) (node (lf 102816619602099) (lf 14564384921) (lf 1139544861982818492) (lf 127552879132686)) (node (lf 1126004373065261234) (lf 17114587295) (lf 3506487) (lf 129752707727386))) (node (node (node (lf 118209782210711) (lf 111062620389426) (lf 118209782210711) (lf 118209782210711)) (lf 128656686547147) (lf 13503584176538449985582) (lf 810727102260609040)) (node (node (lf 128105521160359) (lf 9076870068527682142312) (lf 128105521160359) (lf 128105521160359)) (lf 133055538446547) (lf 140204310421687) (lf 1117005965339246659)) (node (lf 1499191) (lf 121510733439179) (lf 3260675) (lf 9224480000436622770190)) (node (lf 16980091053) (lf 16443580645) (lf 3440973) (lf 129753513033766)))) (node (node (node (node (lf 221195) (lf 130853829984306) (lf 221195) (lf 221195)) (lf 1564857) (lf 1117020815994978472) (lf 3228003)) (node (node (lf 981886983952629915) (lf 129755660517446) (lf 981886983952629915) (lf 981886983952629915)) (lf 100949364644899552838074382) (lf 1085497268139327664) (lf 954849988058832926)) (node (lf 105015105872015) (lf 119311441748119) (lf 68727732002875) (lf 9372081014206750490710)) (node (lf 9076653869361651925158) (lf 6241820701) (lf 3375385) (lf 115458787917846))) (node (node (node (lf 9961593105863934074890) (lf 134153707094086) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 117661570236615) (lf 1126030764565946570) (lf 3457393)) (node (node (lf 122606218076303) (lf 135254024044626) (lf 122606218076303) (lf 122606218076303)) (lf 8781650092566125297862) (lf 1675405039931916340) (lf 963865983540813870)) (node (lf 16174686383) (lf 9076798002144061571222) (lf 2072701) (lf 127552879132686)) (node (lf 16711622825) (lf 6376054815) (lf 3227943) (lf 9224434968838395494422))) (node (node (node (lf 14295670937) (lf 137454523727976) (lf 14295670937) (lf 14295670937)) (lf 50033081278475) (lf 9298240007368015970476) (lf 3219847)) (node (node (lf 100617059377319) (lf 9003056051943247773766) (lf 100617059377319) (lf 100617059377319)) (lf 14027432081) (lf 2023543) (lf 1080966172667043898)) (node (lf 133053390684339) (lf 16711885001) (lf 140204578889967) (lf 137448483930126)) (node (lf 4094124085) (lf 1827033) (lf 3440961) (lf 137449289236506))) (node (node (node (lf 963870386419859607) (lf 134152364916786) (lf 963870386419859607) (lf 963870386419859607)) (lf 7315497035) (lf 140203773485263) (lf 1134986279256612880)) (node (node (lf 127555698294953) (lf 9224444023316650246252) (lf 127555698294953) (lf 127555698294953)) (lf 1531287651155116117) (lf 1117028513516011702) (lf 1144030862041055299)) (node (lf 65424633258023) (lf 121510733373595) (lf 3350935) (lf 97866601611286)) (node (lf 8523341883) (lf 66528037642313) (lf 3227987) (lf 137450094542886)))) (node (node (node (node (lf 5033385995) (lf 1654858) (lf 5033385995) (lf 5033385995)) (lf 1515697) (lf 8255283307) (lf 3178857)) (node (node (lf 1279072875734867994) (lf 137452242026566) (lf 1279072875734867994) (lf 1279072875734867994)) (lf 131405666967751) (lf 16443662515) (lf 1144001175226966046)) (node (lf 1071961176731410598) (lf 122609976631495) (lf 13946297033705294348346) (lf 7453160223793056235534)) (node (lf 9076653868811560468630) (lf 14832853197) (lf 3244315) (lf 137449020801046))) (node (node (node (lf 95668115996815) (lf 127556905664586) (lf 95668115996815) (lf 95668115996815)) (lf 1646665) (lf 68727060930605) (lf 3342709)) (node (node (lf 999886538786652302) (lf 135255500439656) (lf 999886538786652302) (lf 999886538786652302)) (lf 8781650092016033906830) (lf 136905641205973) (lf 1135002771931029550)) (node (lf 11879653521) (lf 1777753) (lf 139105067245757) (lf 135249460641806)) (node (lf 11585104751533025091610) (lf 14967070927) (lf 3359023) (lf 9224480004834669281302))) (node (node (node (lf 116560313417880) (lf 137454792163436) (lf 116560313417880) (lf 116560313417880)) (lf 99740291179273090748661770) (lf 69826572574827) (lf 3342715)) (node (node (lf 12215238823) (lf 9076870049835984470086) (lf 12215238823) (lf 12215238823)) (lf 1522263958689046594) (lf 1684415537923154006) (lf 954873077803057219)) (node (lf 4094074931) (lf 1794139) (lf 1148555360443547838) (lf 9076842997451894620174)) (node (lf 12685107381) (lf 1777873) (lf 3260743) (lf 130852219371546))) (node (node (node (lf 14563877015) (lf 8560199075189475590194) (lf 14563877015) (lf 14563877015)) (lf 120960239378634) (lf 1080995317913600174) (lf 1116976278525206552)) (node (node (lf 892973) (lf 9076897093423981297774) (lf 892973) (lf 892973)) (lf 16443416787) (lf 66528440393833) (lf 1144034160575987779)) (node (lf 101717107957927) (lf 138003407855819) (lf 3211529) (lf 127553416003606)) (node (lf 12819325111) (lf 1621361843598065704) (lf 3391829) (lf 127554489745446))))) (node (node (node (node (node (lf 4899151889) (lf 137450094542886) (lf 4899151889) (lf 4899151889)) (lf 12819292319) (lf 136905372803273) (lf 3318163)) (node (node (lf 10404368998033204142090) (lf 9224434984231558283314) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 44535523106831) (lf 13577312605488510795824) (lf 1144000075715338268)) (node (lf 1433647) (lf 47834326425623) (lf 136904835801273) (lf 1144050653250650179)) (node (lf 100617327796375) (lf 9224371956933029675162) (lf 3293453) (lf 137449020801046))) (node (node (node (lf 1207006484530167818) (lf 1998964) (lf 1207006484530167818) (lf 1207006484530167818)) (lf 1630279) (lf 13355992209000642732106) (lf 3178861)) (node (node (lf 1302559) (lf 134153975529546) (lf 1302559) (lf 1302559)) (lf 113813078204559) (lf 16846315699) (lf 1080958476085649452)) (node (lf 3288719401) (lf 135804116164759) (lf 139105067032763) (lf 84671925010446)) (node (lf 12416639157) (lf 14832803997) (lf 3178789) (lf 8781559988681230073878))) (node (node (node (lf 139279) (lf 137452510462026) (lf 139279) (lf 139279)) (lf 128107668906183) (lf 139104396091621) (lf 3277175)) (node (node (lf 19596214312) (lf 135256305746036) (lf 19596214312) (lf 19596214312)) (lf 7583965201) (lf 134705544077493) (lf 1116992771199623222)) (node (lf 168228903354419) (lf 14564384981) (lf 1139548161054703804) (lf 9224173755661961019406)) (node (lf 138001528610995) (lf 14967038111) (lf 3309875) (lf 111061009776666))) (node (node (node (lf 1252047977422454807) (lf 137455329034356) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 129207314800843) (lf 69826438094895) (lf 3383707)) (node (node (lf 7046766631) (lf 9224434997425697816650) (lf 7046766631) (lf 7046766631)) (lf 119861130461395) (lf 136905775538359) (lf 1135019264605519939)) (node (lf 134702859460787) (lf 67626072694811) (lf 3219847) (lf 9224443971639603740686)) (node (lf 12685058205) (lf 1990891) (lf 3244363) (lf 1359910)))) (node (node (node (node (lf 145140367032336) (lf 111062620389426) (lf 145140367032336) (lf 145140367032336)) (lf 17114325151) (lf 1117024664621449416) (lf 3514795)) (node (node (lf 120409073901723) (lf 111063962566726) (lf 120409073901723) (lf 120409073901723)) (lf 61028197523471) (lf 1085498367919587504) (lf 900806791725080606)) (node (lf 11142328850567662002190) (lf 103367511432038939215151126) (lf 1121530463204868280) (lf 9371873817837565493278)) (node (lf 135802505322663) (lf 6241869909) (lf 3277079) (lf 9224173760060007530518))) (node (node (node (lf 43433863553039) (lf 127556637229126) (lf 43433863553039) (lf 43433863553039)) (lf 1468220762355195970) (lf 16846282987) (lf 3260783)) (node (node (lf 87421577519247) (lf 129756465823826) (lf 87421577519247) (lf 87421577519247)) (lf 131406606491847) (lf 66528305913909) (lf 900815587818102830)) (node (lf 11879702701) (lf 135804116066455) (lf 9372081034555501134010) (lf 97866064740366)) (node (lf 12416622761) (lf 1826911) (lf 3326245) (lf 9076843001849941131286))) (node (node (node (lf 14295474329) (lf 130857453863016) (lf 14295474329) (lf 14295474329)) (lf 127557846040777) (lf 9298240007368016167116) (lf 3449251)) (node (node (lf 161631296618535) (lf 8781560015069509140550) (lf 161631296618535) (lf 161631296618535)) (lf 14027448465) (lf 9150688575524852891828) (lf 918836583665786938)) (node (lf 133602945179827) (lf 14564368585) (lf 2089087) (lf 130851414065166)) (node (lf 1126004373065261210) (lf 761937) (lf 3359035) (lf 130852219371546))) (node (node (node (lf 100066162573463) (lf 127555295051826) (lf 100066162573463) (lf 100066162573463)) (lf 128657491853515) (lf 132507192090831) (lf 837748700024881168)) (node (node (lf 101166882300070) (lf 9224471042715391262824) (lf 101166882300070) (lf 101166882300070)) (lf 1744981) (lf 140204310192311) (lf 1144027563506122819)) (node (lf 31339772796967) (lf 138003542139091) (lf 3293443) (lf 84672461881366)) (node (lf 16980091037) (lf 16443613413) (lf 3359055) (lf 130853024677926)))) (node (node (node (node (lf 614411) (lf 135251876560946) (lf 614411) (lf 614411)) (lf 1564849) (lf 1117024664621220008) (lf 3260771)) (node (node (lf 119859250954395) (lf 130855172161606) (lf 119859250954395) (lf 119859250954395)) (lf 114912858300615) (lf 16577896691) (lf 1080950779504255006)) (node (lf 131404458746023) (lf 135804250415303) (lf 69827243499579) (lf 82472901722126)) (node (lf 9076653869361651925142) (lf 8389369933) (lf 3424537) (lf 130851950936086))) (node (node (node (lf 9961593105864873598986) (lf 135253218738246) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 13826064583) (lf 1941613) (lf 3482023)) (node (node (lf 105014031999119) (lf 129757942218856) (lf 105014031999119) (lf 105014031999119)) (lf 8781587041621250719886) (lf 1675407238955171892) (lf 981880382318731310)) (node (lf 11879686313) (lf 9076770979996205891734) (lf 68727732084845) (lf 129751902421006)) (node (lf 16711622809) (lf 6375989279) (lf 3260711) (lf 9224443976037650251798))) (node (node (node (lf 1482909) (lf 130857722298476) (lf 1482909) (lf 1482909)) (lf 58829174300683) (lf 9298226494919463764140) (lf 3244411)) (node (node (lf 100067236446375) (lf 9076843028238220197958) (lf 100067236446375) (lf 100067236446375)) (lf 16174948553) (lf 69827109511255) (lf 1116994970222878778)) (node (lf 133053390700723) (lf 14564270233) (lf 140204578824415) (lf 8707773007988211138574)) (node (lf 4094074925) (lf 1827025) (lf 3473729) (lf 108861986488346))) (node (node (node (lf 117659959279767) (lf 135251876560946) (lf 117659959279767) (lf 117659959279767)) (lf 12249124504285802504266) (lf 140203773255855) (lf 1143993478645571600)) (node (node (lf 1417261) (lf 9076897092324469669996) (lf 1417261) (lf 1417261)) (lf 14564368595) (lf 1144050661371592886) (lf 1135024762163740739)) (node (lf 65424633258007) (lf 122610245066955) (lf 3449251) (lf 1228822)) (node (lf 4228309039) (lf 1621361844068098120) (lf 3277139) (lf 97867675353126)))) (node (node (node (node (lf 3020038155) (lf 1720402) (lf 3020038155) (lf 3020038155)) (lf 104466222612656) (lf 7315742795) (lf 3211625)) (node (node (lf 12684861595) (lf 115462277578826) (lf 12684861595) (lf 12684861595)) (lf 114912858267791) (lf 16846348531) (lf 837761894164414504)) (node (lf 1071953480082833550) (lf 135804653068499) (lf 13946306040904549089338) (lf 8781325797102559870990)) (node (lf 3825655861) (lf 16980353243) (lf 3277083) (lf 7453376400973216923670))) (node (node (node (lf 113260302041231) (lf 129755928952906) (lf 113260302041231) (lf 113260302041231)) (lf 5436416071) (lf 62129722466349) (lf 3162487)) (node (node (lf 999903581552459926) (lf 130857722298476) (lf 999903581552459926) (lf 999903581552459926)) (lf 5436465225) (lf 136905641205941) (lf 1144009971319988270)) (node (lf 16174686377) (lf 8120901719) (lf 139105067180221) (lf 137448483930126)) (node (lf 103916399648923) (lf 17114587355) (lf 3457327) (lf 91269800181786))) (node (node (node (lf 1237015) (lf 134156391448686) (lf 1237015) (lf 1237015)) (lf 99740291233316286277107722) (lf 62129856929871) (lf 3391869)) (node (node (lf 1384489) (lf 9076897071433748742214) (lf 1384489) (lf 1384489)) (lf 1522266157712302146) (lf 1684415537923153974) (lf 1080973869248479299)) (node (lf 7852171315) (lf 51133398278171) (lf 1148555359906676926) (lf 9224416950041839468558)) (node (lf 12685107373) (lf 122060556402896) (lf 3293511) (lf 134150754304026))) (node (node (node (lf 118759605084310) (lf 8781560004074392862770) (lf 118759605084310) (lf 118759605084310)) (lf 129756332400842) (lf 1144046262788145326) (lf 1143997876692082712)) (node (node (lf 12617908397) (lf 9224471046013926146158) (lf 12617908397) (lf 12617908397)) (lf 16443449557) (lf 13872496543863466033208) (lf 1117024657037197379)) (node (lf 135802102669491) (lf 120410684874907) (lf 3293449) (lf 129752439291926)) (node (lf 12819325103) (lf 136905372803301) (lf 3424597) (lf 129753513033766))))) (node (node (node (node (node (lf 4899282961) (lf 9076870032243798425638) (lf 4899282961) (lf 4899282961)) (lf 17114325175) (lf 136905372803241) (lf 3375457)) (node (node (lf 10404369013426501148682) (lf 9224443991430813040690) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 61028197556295) (lf 132507192107241) (lf 783713201077731358)) (node (lf 61026184060967) (lf 65426781003799) (lf 1121531563521933528) (lf 1144052852273938499)) (node (lf 135801968418983) (lf 9224371956933029609626) (lf 3211535) (lf 7453286328980669349910))) (node (node (node (lf 1171471) (lf 2015350) (lf 1171471) (lf 1171471)) (lf 47834058006599) (lf 16040960235) (lf 3342701)) (node (node (lf 17044242358287) (lf 135253487173706) (lf 17044242358287) (lf 17044242358287)) (lf 131406606491851) (lf 16309182643) (lf 1135001672419401772)) (node (lf 7583703087) (lf 135804653068487) (lf 140204578791611) (lf 9002704740385986658318)) (node (lf 12416639145) (lf 16980353229) (lf 3195173) (lf 9002920917566147346454))) (node (node (node (lf 114361021636750) (lf 130855977467986) (lf 114361021636750) (lf 114361021636750)) (lf 118761216090310) (lf 139104396091597) (lf 3309943)) (node (node (lf 19596214316) (lf 137455329034356) (lf 19596214316) (lf 19596214316)) (lf 14027448525) (lf 9298276040563618513108) (lf 1135007169977540662)) (node (lf 168229171789875) (lf 14564384969) (lf 1139548161054572732) (lf 108861181181966)) (node (lf 138001528610971) (lf 17114587343) (lf 3326259) (lf 115459056353306))) (node (node (node (lf 1252047979033116695) (lf 137455463252086) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 1053962173398221003) (lf 13503584177088541573166) (lf 711647910458277904)) (node (node (lf 860201) (lf 9224444004624952574026) (lf 860201) (lf 860201)) (lf 133055269994707) (lf 140204444672215) (lf 1144026463994478659)) (node (lf 16443154611) (lf 67626072629275) (lf 3227907) (lf 9076897040647423164430)) (node (lf 16980091061) (lf 16242262244) (lf 3293515) (lf 111061815083046)))) (node (node (node (node (lf 145140367032344) (lf 127555295051826) (lf 145140367032344) (lf 145140367032344)) (lf 1441185969646010416) (lf 1117024664621449384) (lf 3162467)) (node (node (lf 102265185861787) (lf 115462009143366) (lf 102265185861787) (lf 102265185861787)) (lf 100948774286038799349235726) (lf 1085498367919390896) (lf 918821190502998046)) (node (lf 97318524477583) (lf 119311441748167) (lf 2056315) (lf 9371783759039157452854)) (node (lf 135801968320663) (lf 6241820749) (lf 3293463) (lf 108861718052886))) (node (node (node (lf 9961448981879765196810) (lf 129755660517446) (lf 9961448981879765196810) (lf 9961448981879765196810)) (lf 1468220762757849154) (lf 16040943819) (lf 3285391)) (node (node (lf 122606218076311) (lf 130855977467986) (lf 122606218076311) (lf 122606218076311)) (lf 122609439662223) (lf 68727329169461) (lf 918829986596020270)) (node (lf 11879702697) (lf 9076798002144061571270) (lf 9298289549712696230074) (lf 1163278)) (node (lf 16711622837) (lf 6376087631) (lf 3162407) (lf 9224416954439885979670))) (node (node (node (lf 1482905) (lf 134155988795496) (lf 1482905) (lf 1482905)) (lf 1663051) (lf 9298240007368016167084) (lf 3506553)) (node (node (lf 161631833489447) (lf 9076707920249398837318) (lf 161631833489447) (lf 161631833489447)) (lf 14027432137) (lf 9298262528114529304756) (lf 954865381221621818)) (node (lf 102266796671155) (lf 16711885013) (lf 69827243729007) (lf 134149948997646)) (node (lf 1126003273486450842) (lf 1585318752055656528) (lf 3350935) (lf 134150754304026))) (node (node (node (lf 117658348617879) (lf 129754318340146) (lf 117658348617879) (lf 117658348617879)) (lf 128657491869899) (lf 132507192090799) (lf 954842291477438480)) (node (node (lf 127555161366694) (lf 9224480049914646020200) (lf 127555161366694) (lf 127555161366694)) (lf 12544308438262711230546) (lf 1144050661371822294) (lf 1080980466318344259)) (node (lf 34638307680295) (lf 121510733439131) (lf 3318163) (lf 91269531746326)) (node (lf 4228341807) (lf 134156258181349) (lf 3408207) (lf 134151559610406)))) (node (node (node (node (lf 1812062219) (lf 137450899849266) (lf 1812062219) (lf 1812062219)) (lf 1548473) (lf 1925227) (lf 3309923)) (node (node (lf 119859250970779) (lf 134153707094086) (lf 119859250970779) (lf 119859250970779)) (lf 131405666967755) (lf 16846332147) (lf 1116979577060089886)) (node (lf 131403384938639) (lf 119311441649815) (lf 13946306041455445885018) (lf 6567716508253387145230)) (node (lf 9076626847213796245654) (lf 8389369885) (lf 3473689) (lf 134150485868566))) (node (node (node (lf 113811198713999) (lf 137452242026566) (lf 113811198713999) (lf 113811198713999)) (lf 14362935495) (lf 62129722712109) (lf 3178869)) (node (node (lf 122606218043535) (lf 130857453863016) (lf 122606218043535) (lf 122606218043535)) (lf 8781650092566125297806) (lf 139104664576213) (lf 1080959575597277230)) (node (lf 11879686289) (lf 9076798002144061472918) (lf 14020088513050675216444) (lf 130851414065166)) (node (lf 1531963) (lf 8523603999) (lf 3309863) (lf 9076897045045469675542))) (node (node (node (lf 1745053) (lf 134156257230956) (lf 1745053) (lf 1745053)) (lf 58829979607051) (lf 9298240007367613317292) (lf 3277179)) (node (node (lf 11678318759) (lf 9076861042636729712710) (lf 11678318759) (lf 11678318759)) (lf 14027399313) (lf 69827109511223) (lf 1144016568389754938)) (node (lf 1482805) (lf 16711884953) (lf 1148555360443678942) (lf 9224281842053018107918)) (node (lf 8389107765) (lf 1810649) (lf 3162439) (lf 115459056353306))) (node (node (node (lf 1253401) (lf 137450899849266) (lf 1253401) (lf 1253401)) (lf 130306155323595) (lf 1144046262788374734) (lf 783709902542848024)) (node (node (lf 401453) (lf 9224471044914414518380) (lf 401453) (lf 401453)) (lf 134705007206611) (lf 1144050111280234678) (lf 1144031961552699459)) (node (lf 65424633159703) (lf 138003676356819) (lf 3482023) (lf 108861718052886)) (node (lf 8523341879) (lf 1621361844068098088) (lf 3293523) (lf 108862791794726)))) (node (node (node (node (lf 3020136465) (lf 1900648) (lf 3020136465) (lf 3020136465)) (lf 581699) (lf 8255299691) (lf 3309929)) (node (node (lf 14832345243) (lf 127556905664586) (lf 14832345243) (lf 14832345243)) (lf 131405666967695) (lf 16577880275) (lf 783720897659125804)) (node (lf 1071961176731410574) (lf 122609976631447) (lf 140204713140443) (lf 9002686725987477143566)) (node (lf 3825639465) (lf 14832853149) (lf 3293467) (lf 8560181045397803286550))) (node (node (node (lf 113261375783055) (lf 130855440597066) (lf 113261375783055) (lf 113261375783055)) (lf 5973286983) (lf 68726792233005) (lf 3211639)) (node (node (lf 999903581552459918) (lf 135255768875116) (lf 999903581552459918) (lf 999903581552459918)) (lf 5436448841) (lf 136905641074869) (lf 1144013269854871604)) (node (lf 16174686353) (lf 5973401625) (lf 139104664527037) (lf 8560090969007209201678)) (node (lf 138001394393267) (lf 14967070879) (lf 3162419) (lf 97866870046746))) (node (node (node (lf 30238650343447) (lf 135255903092846) (lf 30238650343447) (lf 30238650343447)) (lf 99740291233317385788735498) (lf 69826572574799) (lf 3416479)) (node (node (lf 3288670247) (lf 9003056054142271029322) (lf 3288670247) (lf 3288670247)) (lf 1522266157846519874) (lf 1684412239320891446) (lf 1117002666804314179)) (node (lf 12416622771) (lf 52232909905947) (lf 1148553160883421374) (lf 9224434964440348983310)) (node (lf 12685107357) (lf 23757406274) (lf 3342663) (lf 137449289236506))) (node (node (node (lf 1269787) (lf 9076707909254282559538) (lf 1269787) (lf 1269787)) (lf 129757137707210) (lf 1144045712696787118) (lf 783712101566103580)) (node (node (lf 15839133869) (lf 9224480053213180903534) (lf 15839133869) (lf 15839133869)) (lf 1098999269854716114) (lf 136905775554793) (lf 1135039055815114819)) (node (lf 101717107859607) (lf 138003407855771) (lf 3326217) (lf 130851950936086)) (node (lf 12819325087) (lf 132506789388489) (lf 3359063) (lf 130853024677926))))))
set_option maxRecDepth 524288 in
private def p18691 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28a60218a27807a28960988048944717dc16f4a2187aa0cca12dc28704b5287e181822e943b02c40898042943705ac06c4a1982e6033a50bc177019d28561bf89ca942705d40a44a11817a010a507c1e3025a0872506c4fb07f5282e0b98144896313ec2584a0981ba0332503c139091d281626f8a038c8a16d2500c06d06960cba4ffc16b019d27f6181822c93f70b2c11a49f9920a18324fbc23b060208da4fac301045d27ce1ad89cb060226ca4f8c32312d208dc1648237139609141bb49ef8b8615aa4f6c4a305d20b9c187837693d7243c06149e98a5e14b4103824a93cf14c429581e10a952796069841493c7079c2a549e1835614224efc29b0337090c11a41978336084c0cb49dd89460ba24edc31b05ee0f7232fc1050cbd276617c82e893af0d6c18089ca86ef0db41bb83dc93ab14bc2a582110abd274e0bb892493a3189426849cf874614ba4e6c5a51369272e25182ea93930a244e3c5dd045d2716075817f01b1270e165848e9383177411649bf822226f607480d69377027c04849b9892e25fa4dbc175134d26d607080c293670a1c11749b182ee03424d7c58b00cd178e2f1825e935b104420681b313570d2428449a986b60b7a4d3c15d0289269607089409347090411644b389f612ca30ec61d07bd26862b785c50289251e056803a9237036c06b80b1038f069c0ca41c18382071c10e4023808a008a329c2cb0ca5197e2a6847e8ca704f4249465181ce030a326c0dd01ad190e08b80d68c6f051431ac91b018d18be0c289728c57184431984de8b7b16f41074623894a07240a9461d8bee0b6a30dc27304b5185e2a684da8c1b0d8c16f4605851208ba2e7c223128d08a610f8228845b087c116425b8442096a12cc22104b1097e110825e8b4718342d140038b9e000a2e3c5cf0b8d16462e785908aff173c2bf459f8c0a167a2c7c6050b1d161630285848afb18142be44258c6a10922dec6350b79180632686008bfb19342fe46038cbe180a2cec62f0b39160e32185828c17194c30e457b8ca615ea304c6510c6d181e328861a884b188c21243df8c2e0f7a1e7c60b079d175630483ce8ae3181c1e7420f8baa083a001c57100050b6e11182da85bf088c16f422f843e08ba257c41f0c55075e0eb84ae92d70b3c4b545d18ba2083a4cfc0ad0079263e1588238926302b404b49038846106c41e462b8832216a15dc21f060624c215ac3df120618aa090c2bb07aa0ad208ec11d042a04822c4c0170b11199620f898e8b7719942dd49539216169a498c3611261179e28e89530bcd15a620f854f0ad1267627d84de93370df413746458c5e191232bc62f0cad2666028806e8457087c11546558c8618aa2b4c51d0ad219522b6c0030ada16da4cbc3df000615b430b4995830a01d24a3c51d128e0b7a4c9c0ad00e9176610f822f0ac7000c2ec86530ac5185630a82de932316c4067498f8a9e11aa4c6c04b00d9244e05680428c53194c31446198c320f7a2c4c0a7006a000c4898588896f12dc26083e684970ef42af424984920f6c125498b83da15224c4c2cf07360f72261c4c3130f0e8c2a34985884e11fa29cc33f00c201e2257c391095e14e24c1c49905f60ba22dcc5b9019d260624a897f87d60f9a2d0c60d0b4125f624a83e692f7126448345958c9a16522e9c5d3041d15d62ba820e8b3318342cc4979884e11da034c06900f925de270863f8b8218ce329863e8c1f06e448a456b8ad6000a2bbc3e5098d134630783de88af15dc319445388ae0f8422944cb89a20f8c265465d8cbe19724bac3ed09320f9a4b9c4a5039205524b8c2df0beb000c2fa862f0ad524f605680908af319442bc45b98b7224f41164969864608e22bac5750ba50bce1e7896905e50466101812f01a604624b7c1df03f60872080c12d020125b616a849292d70e8413d464b85ca0b9c2518386886710cc1f345758aea192a4b4c6090bf7197c2fd46638cca198a2c5c6530b1517ce04385f30b37190c2cd4967837220224b2c3d70499258e0e2818312c312940aa495f893a0f9a4aec42912b70fa41f34959874e152a4abc4a507cd25560fe81cc817307fc05c49538c0a19624a8c0350b66253e3218588929b0c8417545cd8cca17324a5c42d07cd25262a984f6928f17cc4a2c6430ca9250e25083e68bff19942ff45ed8cca17b2312c6510c4925062d880cc8c2318441ef493f8b6a1636317858c8bbb18142ee45678ace000a2b7c0030adb15bc2b645738ae616e249ec5730bbd24ee11189308b0f194c2c34939864601d22b2c56501a124de2ee86050b6d24d62b180029267088c1818931845e0b7c497c5d90ca617c22b0c561000516b62b985ac85bb088c16e490d8006243406345f78c0a17da30ac61507bd24b61ef82dd0c2b1854495c62f0be916c61ef85b10ca61842494c22305be05242fb86050b89249e08580d0924b038c067492382e624561ef8915029115962d885650b820522490c9010b81247e0b98148923b18541ef491b8b7e169632885a49233245c48a83de922f05740a345818ca2160248ac6150b8718bc2e149138c86159a2f2c5e504bd244630285e684bb09742f2c5690bc9178e48585e2921f000c486c5a50ca21582485c6530bb115a62b486138c260f7a484c3e5120f0c8c175490585060c0411c49038c86184a480c6530b61) (ReplayFast.packedGroup 6 0x16ac2e28145818a037450d814496d306140a84b67830e05425b0cb610e6d2d96070800e96c707ec0e64ad595aa13ca30ec3030c392d86210873096bf091418b823696bb0e641d0826c9407038c5014b5b96b217e43064b598036000a501c177019e280c4ce4b5782ba282a5aac31305ea0b9a151c2a3159f09bc567826a96a708bc5a8c283135209ba550c37b15422a9c1374b4f87320f7212ec3630036097237ec15d0df92c4e071815d01891d7e211873c8eab1d7c211841b0ea91d7e3ab841d0ebd26264c4826e85ff28c417f45e58842179230ec2230c3929be20f8a6e911b07ec446433980320ce229bc21f00050b16216895e82570b1409540f1872e14da077c0f1043603ba582c42d160929fe2138a7e9503109c5404aa188622a8254dc01b1535252624e894895471274551406b840a01aa106c20d16250c7e10f831e950706d45414a9186922a425a6c4a702a92d2e253815293170eac4c54a97952e0fea5a4c35b06020baa5a3c2cd008d0e2e243840e87130e2c1e883888b670c24116446b8216249c20c846b0caa16ca5a2c18f01b52d0e250818902a12d061ce85468a4707842918546967f0ef42ae4b3d8a9625742a34b3b865a08da59cc0d302352cde24e895c966b109c58e4b339242033a598c28315312cbe213848708f1253624f894c93a3109c4ad448585562c2a095c12b090918062a784e08b3318a423344bd883627421e7c59900f10c361e786010619100e0c384a102a212840c3842d0aa613c40d780d9080612f41f34403830e12842a984f112920d24286842d08060f9a596c4a102a9179e210801b03720d9c54d854f0bcd2cae57a83dc965306f40a94add849a0b5416784528b372c7c56e40858b360212593c39f014501ae03583c501792c9609b80489647005c0014b21831e2b1258fc237059208e258ec49514bd2c6e0f5812d01f92c6655a83650be52c5e13682c704dd1796110828b0bc92c562f4825e96270f2c2ad4b1187ca0f8426381af099d2c3e21889e6954f0b1c2518a7d0946272c55382e8961b0bd418982e4961710bc137492d844624b2584c0fb01852c1e18385ce960b154c23b45cf883e173a581c2a5007912ee17384bb09dd2c0627f84c893a314d44e8453783b214da57fc49b02a127be4f7814895fb0bb402d45278a4e15720d6c4a5037e14b201bc2cd006d06960d681a4956b0d9416f488d843a06f40ca410382a2076c0aa40ff81fe086408143398512176212dc42104b50cd619c83d306690c7e110888c8173129c55a8155017207fc05f831f15f92ad62538205156a02fc57ec3bf05d52bee1f28af981b603640a8815503fa04bc0d68af782ca087257ac34d068a08da579c31b04712bc61e883d9056d130e0f384c295df0a941354aed847211ec23e842d09d927ee56389fb092125b64b689fb09252bae11a8239068e09320d2c1a501b12ba6218895e95cf10bc155826a8a0f0d242834ae58af20032571c30505b50b461688a3495c3062c06d448b8596122a56fc1a901b12b76126823695b708341e580be95b30e742a44ad7859a012256ac2070ab925961678965050104c60d580d8806f04c401b8046947f082c51f4ad3878e2b46103855a959f08d411c898987722622566c2d300911106241844095970f145194ac9868a0cda563c2d509212b1608b80da95870cb4038427f858e0ada13ec27f07b209f2560c3c70ab928fe1e38a3e957f06c40364abd89f62ab41fd4abb863a0baa55cc37b13952ade04e808e93130d1c4c444e5835628f428684e514bd2ad6102806b078a03024e6c305127516be07080cd139a16ba559c4a705cd16e610f85b89563113c22881e7074e151a557c2cb08e204cc2484aad8bba187a555c2d509152aa61e280ba8b23019c11785910bbd2a9e1a28aa587820f72551c55309dd194e23c847f0ca6035a550c37b04d92a7e2528152953b07fc1df808d01792a6e211836704bd2a6611085e4952f2404485822d09b2033a54ac4a502a129060b88a40952710c41364a9189d22782547c3490a152a3621689b89517078c0ee82170422054c0ca4a89864a127c173412982521212276c3c3040e13b42ad4a87868e0d540384a85865a08e2541c3570a1927761bd89dc9503121c53f820b08ed29fe243847a94fb0e6c1d082e894f7121c22841d181d6060406c41cf839e08440e84229860608a253cc0110add29de10f89148cc70a941374661894e0baa2a8c6630aa116861bf8090813719842d0809a94eb03741fd45b9861205dc2dc46fd82e20512312c4fb09061bf2019c5870065178631285e094e716940624a718036097a15ac2b50cc929be52484da94db2474535c5c3028929a62d889268b9f153c2e74615860e1852533c37d04d9299617d82e68c5705d431544db8a9e136a4e8c9d10885298e07180cc94c30c1c4ce4a5f87da0f9a52ec16b02ae054252dc42707cd296627d84da94af17741154a55832a0362529c10b0199294600b856e949f16940614a4d809200ea4fbc9f707f5292e1b082de9493191448e4a4782e22452011c011004529162d38901019d290e30583fa948315b40674a3f88ea157a51ec1ab0a1528ee0ef80a294730e641c34a3781d6036251ac133091d28ce10480be94630d341a28232945f128c1bf82e8945b158c11543f789f60fda515c23b0821)) (q (ReplayFast.packedGroup 6 0x318625381ff18c1321e1ad8982951f0d4c4f0454b8cc2319c1a283c1066d15162a2854b06da0e8c633450b8a162a3c642c34f05cd320e0c38c8085e317f41784c8181b204bc06d4c7f821e035a63ec11101ae04f45764c7b8a8a2b6463b85488abf11e4156855a8497157c12583c30cc12d9e0fe8ae0953f12845b34603827601222eac34507460f7213ec20500e202ea13dc2c704f609f41d3844e837f06fc54f43698baa180c1b441e983d203f20c8c0d70321316e16c8c5a979f29e45e74c798296319c02c809498ef0bdc62c4069835201a263ac0e5048216e2639c2230add2be624d8af88c5b19942a7862c82fb05f40af815098e304545704c6f8936054a034c34b00d131b60c18185017931ae59582b898d3060c06a4c67894e0ba262bcb5d18ad319616584711469195e1cd8261070d18b628e86570c5917c62f8806698c70cd41998347046931861028154977300ec5dc803e98bf074c62f43ab894e0542051c3ab0145317e0cf85d098bb061406a4c5b827e011a62cc49905d127361f489cc930f0fa42438451089a07ac4c34c57868a2a925bdc42d16f528b61208a2c98ab0ee41ee4c539046042c3f240c781f6031a628c0111831313e085881297ff0b245ff4bdd84422f725e9c22117a5313610f856e96b308845ac4c4b843e28b25ebcbd710792a862188aa094570fac5154bd7883a2f5a624c49f16cd0e2e1f4838a988f15242654c45827a25b2621c4970852297a620c2d5140d17c62c585f105bd30fe21889b897a313fc5514b01854a08e2515c49516012736243840c84af01dc0394255921624041158a2b01990946182825104aa095c4e642518bb209444b84bb188622f425c2c431176117360ab8b84837717340dd4c3d884e204a61dc18d0226036a61cc413027a123a16dc30305b530de1558a7e8eaf1d942108756986b10bc4be4c338606173a618c11714fd30be215842f091d30b641b841f106124ee1828361050e24ea615c2870575145e2a7851691fb108c47e48878842108c4434a7186c629c2614c13b008d309e1e18556981f10ac60749f986c617e42f489f914e13096210877e984710844094c2188461e1260fc4870821196e32d851c945703745154c03883e300a60ecbcd090e2fc260dc49712b930662b68926982f05cc4934c0d87be17dc306836300363032424c7f3083e1fb2423c849083e211a60ac83908462122609c39d089923ce47988649823211420f883e91e7108c42048e59206216a471c8e30846108447948e391ca107c471472580321c92607c29505420f7413c837304d930361808b310471179600c85e48f6b1ed4211841f0f491ed63d584210f69291652280c2981728f42664c098abe14aa2bac57509f9239e20c88e697ef05ac5fb4be9885a2fa2603c017014e30142b54bcb802e029c5e5856a828b16b40a24bc7978e13ba602c58d00cd300e48e86450c013006218826e97ff0f641ea82cf070a09a25f0c16b17c12ff624a84ff09992fee27f84ee929712944a54bf98486123a5fbc3010c01283e0d28a0e97eb08042af4bf3874e0a025f8c2b1022e2bb45624bef899e131c5f6c1af151d0a8e21782a297d710c45f4c4a307cd2f9e196898e97b3038c5ec4be587c60cb42794be3841611d45604be1836e05225efc171134127be0b889ee97bb108430c4bbf977e0fb41f4884e978310745e04bdb864225225ecc56d14a50a76157829d07b9167e2cf814897af108442a4327864e2f56156823897a710841ef4bd1870209b215ac41f05692f3e2db80ce979b0ac408b8643174b2e9401f4bcb8b3a021a5e4c5f70c8d17ce2f982dc8143028402d4bc789e6081c560498995de0a9411a898904712c5600d828917462c525e2c1ab0a192f0e0ff80bc93d7038c4f54253860a087c4cb83df0bba17dc5c8825305bd2ede5db88209783106441f4bbf90960fac42b4bbd907a0fa441d4563843e158c5c64bbb8b0a16aa5d9c0a717652ee61e480bc93eb0a0c4fa45f5843e17d25a3c13b168d2ede1f6882492431bf44908ba08063161c018459f810e167c2e24bb58b8a051a2c4c21f051a042c2c44bb38612019a5d8c38104dd2ebe1f1850109dd2eb60708bab948a03125d4c017132d183e20d860e94a3087c5284b97972e20825d0c0e317412e9e06d81a701ad2e9609d8b98935f26bc2e04ba3843e2c8a5d0c171019d2e7e0c080da973b055c0624b9b8bbe17e45a9492f860a24bc5c64b05960a0ff45514b9981ae036c0d380f2972f1064411497782ea25da5cac18f01b124be49782de8cb7171c32d4b93860a087c5ad4437886e0fe2159c3d107b20aca5c8c305045d2e3e10480bc8beb17d45714b8d860a08b25c5c17b01b52e261e883d7066128e61dd8a388e4b006c3924b87864608da3afc75f0e612e1606e80c497071cc420e873496d70f8c5b54b8182ea26dc31fc63f133929562ef822c8437085410d80e914a92bce1508af2838f036c0e380d696fb07ec5be4b7f87c62dfa315c4fb0c55193632680c496ff0c3c57a82e6957f036c09780f2954b09bc58b8aa482ff05fc55f80d896fb07f406d4b7b8aa614aa5bcc3e307c211dc222852a96ef0efc05d4b7587c21224088847a96e7151c2294a6b861e091411b45a9818a29ac2d44b71841615725b7c15d02892db606b8a3508292dae2a984f09437) (ReplayFast.packedGroup 6 0x312290c39d0a41021600b8084945b087c5164201884208022f1c21f0bc5254600b8950965b0d4c66a4af787aa32ba4c3c427130d145e1108b5a83b3087c48e409b83b2026a1e5c41f0a2d0f160c383ca83f30fac1e240ab83f202aa560c2cf00912a4624a8bfa950b093c64c46578776195a51dc3eb17f9270615882348a4b078429245d187363392278c34d16810976110825c878b03ac281840e877f0b5c614405382a2014c03641c5894a0714604433189ee13c45c48331078a0d241ee43b781f626d2077c0f301de069c06d439781f61cd2055c3b7015507fe1a382d707b9046e29e852c81e3086408d409b81e20e5c04d41bb8376174205fc3bf03fe023405f43c387862fd231ac39b18a9185611186148bc70a3420f8c91045d165e190823289eb18d448b447593823402220c4190881102e62481871521080614385e31365070e0c484a1165a08041f341bd86de0be4172404f830a02b40bf806d037a013c0e1821d0b2e043c09d803a809f013c0a741bd813a06f4047420996762a14196818f168a2e5403a840b041213d423a8ac0831b06340c0821c82c3058457b408b82ce31bc53282fb1306016c045839f1475254608589508cb7196c5094d0988620dec133462d883e18b2683c3210542331c11b4c9d893e0baa52bc24114ae340259cc12f04062ce2560ca85065a327456084f49a0b0df4533826907ca0a8414a82e905d603041a283a507b92e3e10f89968bff00f45c7803e8b2703ec139802284eb0e3c13a45518bfe164a13ac2bf04e907ce0f9855118bd14962928ad8990b129c0c28c8497570d1c1a489cc86630f541ed83309547038c5d544e595462cd452d84e512912cae24f8b2a9957088c6554d0395220eaa680c21f07bd32160a88a9199fa2d32272c3e907c60f845488c8509c933f60ed8b7d190233f267fc163037d022e170808b00b5182630484b299fb069410e4cfb86f6260a67cc3e107ca133267bc2c905ae00f267ac29904d533ce1be82e49207108c4814cc1855a330257fc16715fd33c661d8c8104392b860898ae099df063c4a44ced922627d44c94ceb877e33ac1c2838900720e6c1354ceb877e28ca018c011008a00c449a4ce9814a0c0403a4c8389422a7e0be8a9f030e320c0aa8ccd01b52cae190852785d611ce1738239163e0eec1cc8b2a84030f9411c84f7078e0804239852699cf107c1ef4ce587760b1c1ee4ce386a614225fcc41317f2103a521c2231269165e08780d488bb127c17482e706d60c441ee414d89f6290c308414b829605344f4445782e6249219ec23700de01ec12642cd80760b3402140c18122030404a422d88462192115c0570129068e0e0852e8257039c12080c50b4e242c2bd860b045a08ac007800d07f20fec19e81a300f2117409584570b2d33661f1837d19b20baa670c32308b5337e1b789d88c1318242684cdd99ba1ea419188ce99bb0c84192879c99b70bec5174cd987c60f841be8c5705d1116e1f1845b05d5335e3308c5718cd12f61108273097932ee09e81a7043931b62a9842d08f114c62188cba87970f2c106862318d907160e28531040e055266ac3db069208dc15c4cd38422086408f4101820204b4108811e96370eec15b420b8416156a228c44d16361142668c34707b9333e0f0821c94cb12645324ac7827a1024563457781a610421abc3e10aed06d60da835700f903060ff80c096830e8416783dc964b0b4c5924b3d81f620ba55dc49f1575148659e8521168133360ed81fd043925e6243897897ab277c53583dd06362f524d6c3e11359332e10f8c9113f90b36166860299932c5c19182a3054a0a841728b5d18d525de4bb8a12983f0fa460f4cc786a60b241ee47a7815a01b23c3c7a702ba1e1a662c78b02ba1eda661c24307b9330614d83dc997f08844cb4cbd8356064a13ec27d017d32ee1b8826c9973057442b4cb781f61f2a3ecc0810fb131e61bf897318f2188a028c18f064a2a240288070996b0eec11c49519362029c4a84cb3815a01ba5f1c09103be072a51cc969120e0c8c4f88b5f077628e458f836f07b92dc61df83c50cc124fe0b880d1127e019a2ccc18f065a1662534c41f14d1166611c823701b603642cc859b081632745f184f48b330f4c1a98c9d09ea11d45b84483890616643084a3985ce28e41754cb189462572481c3611531239648188e5083a21125d7c431131124de49b822e8973154c5518baf09720f741b88b7a96ff05540a88b7d03b608725a7c49f06420bac190849f08b529d600c800288b708e41dd8b1f05ce2dfc5a743f78c8e187c27d8a7508b60fdc1fa80dd0476036411b816b0602267253ac4fb0c8e187c52c84dd060205ac11b80d9047629d2596c189165932be0598a28995b108454c401f803e00225ddcbbb004528fe51f852a97af2f045eb4cab99222e42654c2871535329e2158280994b029c651c54f0d35021605380850acd32861f68a5a993f16b430c4c9d893a13ca64dc15d0b51186e00a841d0c35326620e88e2992f15e42b0456d843e15b40664c958516324e2108a7092e3088c4b84c919216184252ac21f14a9193e07084fd921e03121e7c343034613f41e7864e991f038406645298a5226e252ac00314a93236524899c99170d6c54c4c89851a08ba5bdc49d16f52ab612083fb155a08b257ec07715f9))) (q (q (ReplayFast.packedGroup 6 0xe34269800506d20dc4194831707ba08d41b4831f03fe090c28380450ce10e361118005170a1f5c18f88b106e210c41b484fb1156262417f8749008e1e4c1948317198608d2023c00100ba029c5548693095a12ac34489e30d310016111831f11620da415188af000222b41b8830105060f0414a82a5046231ac1ee874906920d2c18b83150f2622cc1c68a91000a011c3fc817712a211ac3eb854d0702325a023c2a316da088c3a488b101d2011c022866f095a12ac33589e30ce500161118749115e1b7c33d8391082a03741c987f901d2011c00286708727294c0bb8a048723088c4578401146a035c35c810b0ff10e3611188af115a122c31288aa86e3088c1b884a310390dc6218836906e20e34295852f025200821c6c3a70a610da6111821f111e088410f8aa1105504a61518128863f09d467d802085df17fc0248a25042a2842000c001013209d4010831b1a2610ac62a82ef04d50bc6178842b181e09aa178c42b04f209dc31a8aa485df0a5427942c38642207215ec8770a9e21c2149c7dd1186231c652874e8523073c355428f89460db44ec42758442206a094c321078502a663389dd039e259c3454099843e2062000cd150001017e1c683688043088c40e400186960d141a4834706760f4c21a82210446087c180831f111e10ac18983110f1e226427687d504ea345c1ad82e306f60bc4013826b051e11645d5889107220ed405480010dbe1b6c36c84fb0526225c2f785ed07da131c2fd8631088e112c17786dd0d420f340944001843e1f5405482710442000404c84fb0cf61bc4375805f05260af426f85ed0c8e0e4c2c280050041026610f87d50442225c1f684c7088e14fc593809907e60b0c37886eb0d060a442f6839281331a0437486ef01320af417943b5843e1a5c34684fb07e6225c34a83ed088e131a1c8c21f0faa1e3c111888f0002029403580bd158a31843fb886912ce05dc2cf428f843e226c111888f06222264189878f06960d141a3833b07a60c0444a8c270a9e1bb437986e10cfa0af4147869b00d602f43648c6102ea21a2147c221043e0ed402f828f0c0217b43208571128a0e441e542f1843e0c7c111888f04ea345c1bd889b09da1f54188889906261e3c5bb8747014e0bc444a8c2719450bc618f82751a2e13b410f8223111e0c4c5bb87d50f1e1d1c05383490d2e0b8c18888991756224427d8ca1112d09d610f84ed0faa088c447831111320c4c3c7831f068a0d241a3833b07a610d41108d1b0d860bc45d582ab11222ddc3a380a70d261a3c34b868d071e09d427d85eb0bfa0bba178c21f063e088c447834513ba226c1888899068e0cec1108895184e153c37386f30dc209d41c782f10bd51b0e1e9831f09da346c215826c89db087c111888f06222264189878f063e10ac1a28349068e0c045178cd914ce0df444d8cd718b221a444b81750d8613b4362889109f6267438286f90c9214542e38a128d8b104c06e8c9a8d87087c36286c309f612ac44886c7088e103268dc21f0446223c189831104c2152c68d82ab043e2254111888f062222641a28d1d0946226c6138967039e153c36b4d1d843e088c174888e9a37087c3ea8223111e0c4c3c7831111320d241ed8747057202ec0538bab0d2e224427d88971a3312646504d17885609ba68ac223061e2072513ca27122532fe20e8cbe95a3038407387fa89d713ac5684c4588123112279c37509e5344e13c827707b9259e41489670f812bee1ee82810772099a1fac6330c1613ec52c83f50a9a120423b43f981ca0fe20a9c3eb09362bec4df817b030608740b0815303c2133a05bcae7090a0aac1cd8913008602dc1c248e786061812471ca8511c6106c4734d1196ba0d341ee4bc396e22f0a1f1c3e3180e2d245e541ab85f606aa241c54f0905343e1a78ab294bb297406249f787c616ac30f8647018a29744fb4cb5865232d25f2c4230c312a0e56185b68a7b062454140a182c60be405041ad8a7a06b24a9cb3b12a6268a556c0e715592b0e11080190add2a0e5618a8317c934361808a6483570f8c17483ed07d6054c29281aa9a17055c2d4454582c232420dfc54503ce06fa672c1c90c460e0402a809499ab13b466a455f87c2087463e811101ae32ec2af4cd595a608e2667c16316510aee14482ba921f0c0c5cd450b860a019a274c90f136906ae25382e70756132c0d584e90a152e265c48150995f07f46674ca7874225ac653826e81db069c0764adf842a2b7a53dc42707d229ea64cc2fb07dd325e1f183e113cd061e0c38b7e949313ec52484dc96ff32041f18b7f034a0542648c1bf152a05ec10e4c55962e09b413c83dc98a70aa41ee4c4986022c0261cc2a707b92ee664b800e95bf04ec5dc41b183622b7a241c419090529d653a8bdc832b036c5d38b99042a065259fc013167d30a60ae8832966705cc5994a71883a29c2606c30702ea019a314cc0d104511a63148468981b088c2108c0c9813243c59d4b339666269a5fec17317592d66110841d0c312cfe07d890c93f32d644fc4a919872103227fcc530e5d13ce1b583dc840f13fc54884f3040e2cfa5fdc15d16752fd624b8ca089931324267834f147927de27d89f713392e2667e8154952f0904072860b152d0e4e1c9857081db04bc06980ec96b7043c0c68cf09683063c03a4b3b81ce) (ReplayFast.packedGroup 6 0xb401080290132088c15180590586001c35d8001052a0a8401586b30d5e0e5433080b906d609942798687076a344419d834f06a20ecc2ab86ad0d7219dc15f86bc805b00844b3829080570084190832305c22aa42ab86b518d61a1c35e83a50a2219fc04087de8003008401486bb000e016404c82c305460004015832106360c8c1708aa90aae00dc35a86bd0d6e01842888c5b0ea600b43ef402b8002008401486bb01320a8c02c80210d5e00dc35b802b0d3e10fc410403780b200843578439104100ae6208232800302640008238805302640148001047200a42158001000e026414a82a11a2208da014c02918ca208404c82a304c100a604c82a3023a08e401480d90406040408f8133027e2082003c05901320b0c15189dd000e0dd41b583bf006e10ac132882104ea00ac08e8239046a00a418780d907ba080c16a811f025a04fa015c0990546016416189dd000e0dac1ba83bf006e10ac13a826512d2208405d80210d5e1ac434386bb087e10e434f86b7140e0b6416a866900560c2a13ac0210a4a2b6466981e70d562d2c4b3403780b200dc13542618042016409f810104e900de02c800701320b0c4ee829509e60c3c5598967006d01863ca879b0a9e1e6201bc05913ba001c1ba809905460dac14a84f3061e0ed42ab82c3077e0c3c559833b0042016411181cf0d9e1aac36686d10dae0e3c51983b10d1629ac5968237155e1b541aa826109aa19e416080610619001e02c89dd01320b0c0108c6712ce073c355836904ce00dc172866d005208c434e80070d950c5e24f845d06ea0ba2078c1fd01e2073214bc29718710afe26a8061057e0c3209fc059027e0c5c21d843f0dc50c5e02c86e5087a1bfa13ac6af0d7610e435b421f8532314a09fc0590d4e0c7c3514021843e20640108275075a11640828059062e13fc57782a516020f842158235007e00a4555813f080a2fe218bc021075a116408280d700522b1c11b42c386fa299c134890906e1008613a83ad08b2041402c82c308c211943748099054a13fc01080d700520f3422d8beb04c20df453389091a090b0e161809907ca09d41d68459020a0164577831709fe008415080db0946129c53384eb12ce0f4a161c3ad08b2041416184ff0132035c014852700410b0e13a8059043e0fcc1618275043e10c440c83ad08b20a945808c2707190b0e13a822301320b0c58043f395de20621e9c1cf0dad0eb611083ad10350f362538526862f0c5c08284ff01ae00a411c43bf854a2c044b48292875b0c5c411434d869a0d1c55943a1885e09ac136829709e5016602c827487270e6c1d082e486930f741a4834f0c950cfe09d8acc8617087c3a387530546165c3a685570ea2153c35e40ff969a040c4aa405980b203fc11c809885ff153c32d426192ce073c36941a187ca09ba02cc39307920f1c15383ad05fe098407f821f112a087c111888f193a226402c8ab90a9e226a02cc21f0446223c17286fb0dee1a6c02c8685012202043ea40598446087c02c804d0d7e19f40d08061067e14e42a8830a87270bfc13080ff0446087c44783bf0726344a1dfc2ff043e224c111888f04c20b1c07f8ab9193a0bac172889b113212641d088970a860f7429a834f0dea1c0c26c84d50d8e13ac38343b5893e341c5e3439385ea0b9217fc261004203fc150823709e20b9207fc0990546208c07f82ff0726153c41443938132088c40e8321104d03fe10f80ff10320bfc11182a30586309a1c8c49912fd03fe1c886a9000203fa1c8c00101f620821b4c3e505d10c7e21c86a48053088c40e802901320c8c3ba42bd89e60f7453e82688053026411182c3104e0bfc414805d04ea00a409e82bd063e0cdc1e883d5077230bc552431f80ba00a415e8335027a09d4000821f07b60d1c1a48c2f092610041f38499094e225c43481750d890af609e827500020a8c56389c3046900a6014802081530f441ea83d307822bea014c09905fe0c7c613805d04ea0c6c01480a906fa09941b582bc81530f9418d805d04ea02a4174836904c60dc61528d0486d309a4194c4f1046902a618d805d04ea0bfc05483d9052a0af61b482938bfe07fc11a40a986360c3c02e827507ba02a415286030bfd02a602e8aa905fe000463b82e9052617541d280a90a9e1a6c37d87070d0a14d43ec4029863e026418d830f05fe309c02e827513120dc414a83dd09e62d1c19482bd00510ca61948a66805309d427983dd18ee0bfc613805d00022aa414980a90a9e1a6c33a86bd00520e5c07f86a8815301745548001117a1f6c3a68535014e02a42ea869886e309d44c4805d05fe266c1b4caa9057a0da41df8234857b04bc59c811f023a2df45a689670dae1b040ba82bc86d30da41b8854f071b1c0423186ec86e31f6c016874c86d31ac433486bd0d0e153c015874c86530ea4060431f84ea0c5e1518098805b029c3488667005a1a1a0d7c1af13550bfe0028274808f011c4f3400586d20c7c000843105460dc400284a306360c841bd8b0f008f0f0c4ea400586e20da411182a308620c7c00088af116200145c287d7062e22cc1968ae913120bfc3c98aa90e92029c02386970d22139c34d845f08ca1a54343813307fa123218bc369086226241c684d3044600145c287d706e210c40008749062e1e4c55480a70d2e0d245108afa862f)) (q (ReplayFast.packedGroup 6 0x5ac01b469b814a02b43ba81710af70c142c845618572003c5c282a510310cf6311833d12e50ae60078bb1170a0e042b082b90adb004439742b985060ae4163ca2d103d0ae614185d906060b1c11284310ada0a0411083d105722dec413456d88620fa44af8826801f003c3e0453d82e214f22b0c72f10320044356455799ca2022212c5f70bba0c0c5a9420f82ee0c2401b41c5814a01ca0b6c283126503e60b98560801f0714107801301f21abc064843118e614dc26a85ab0b6e187c487857b02da2b442b680cf03ea207c4048b3b02b2003a0b6c013086214dc4878827093a05b2107caa1103a004c35b416d92ba10c44af8537171e2e6c5cb830105562c1207cc72f0d7e1aec35780130a1e093c404881f08d61a6c07185ab0aae030c2b68461161207d40b6812301f2109410746bf8d7e1cba360c46b0b550f4e0b583d28d3b038c34e89248d7f1aec009881f01c6155c34ec69d09f91aee39781bf8d7620242a885c5037e127424b86bd904e2d5c41241bf8d7a2a344e88825037e208235ec95d172e141a35dc013094a1aac070846b13a216ac58488208d732a540ab845c8d6f038435046b581c60162359c61310991a760ab869c8d6301ec01646af90322ebc00986ad85461aae41181290e5d1aa6399812910991a9e0ae845c8d4b08ec50646a3949e1232350cc730d3f13f42db8157019e1a760b58a948d37005c2924613802e0b022d8cab9008e0c6c1878d128747184c06741c5954220720dfc15d0b61011e4ee8ab909460dec2188046825303843098a5281532fac55c831b06f625344ee8431038a12dc0df85d508920a5468440478152253402383a30a5e04a4295469788421a5a34cc0e1143108064c1820114c91a5e14383df153217744f9469581e60352349c1b101e50806180835b04011a460ba84648d1f0c0c4b8468d991604fa33ac67505bd1a2e5118d008d13121c2274687830a2e22342c9c91a011a0e27d80e707f51a060ba867f82ba0b8233ec16b1a0519ee18085268cf3128c130467782ae13f233ac92b092519ce08789bc8ce300640ecc1d9153119be0ae866d88d6286a21ec90307be0a0c2fb843d047119ae4e08bf1188a190a334c15d0289199e23585c48cb717644eb8a988c9f100463646418c1226ca31ac01908c1008625281850041051624984ab0b860512318c301134518ae6608c7c8357059c0d54541850608ec119414f8a46053a0a9c9df072229ac1e689db02a5109e4df8427090e0fa44e28c71064608741c9854108991896180816b0a710fe60ba856086870f741218290824f0a1c48140599202242c2a9842d019e03340b58105129227d423f400f81c6090459d800f07f20fec1a1812700b118662d684aa8c13242c23943958216028a19ec16b07290cb62358bb4864f0a1c655427d865a2f9c3048b1f064e01ec13e833c8c2f108c230461388d616da308c3210799183e17d8a888c130cb42cd45fd82ae2d0a000c00117c917ee000860889d3000427445ef80022ee2241c00109050f8e00083e289fb000427e45ed800229222f5c001134916c60008b3e8b3f00042d84575800230222b8c00114e915be000862a8ad7000464645698002339a018c00100610536000814c8acf0004534456180022682042c0010109155e0008bce8aa3000453c454580022f2a128c00104a1150e0008bde8a7f0004523453d8002314229cc001180514c600089ee8a4b00045ec45118002301a283c001175113c600089ea89db000430744eb80022432273c0011645137e0008a40856b000415a44dd800229ba26cc0010ad11356000893489a300042b044c38002159a256c0010ad512ae00086188927000448e448d80021342245c0010c250f7e00083de88e70004308446b800215ba001c00100051196000891488c7000449144618002265a222c3e1088a0b2c1bb852a88bf0c944a443b188460ec222ec0010c9d112e00086190b5a038452e83ac888f29fc5698b2e887f126c650443d8602292a13dc48707d203844da80cd01ea041453d827b14fd10ee4b48323053608dc543824c87fb04141fe443980022462202c10501ba0ff6597838b0a9a13e426e43f386460afa1e9c15715450a461488236878f12944ae43bf81c60c2a1d9c17302ba038c2d443b182e60c2a1d6c0e106150e560ab8bac871f2dfc4ab438d80da2b2c038437192c615120c3c18712850db600080d701b204140b582b5120a300a1b4cc1f151e0e2a0b0c16118dd070e196853d03850cee55e89fc863f0c0c1208abd13450c360008c9f076d0c2e000899085c3000453642c18002306215fc49908e625ea148c099046909d61908a6484cb129c130c32308e6241a119c9cd12f213e430b422386da31da110c26d162e2fca0ecc90512e103a610e80e9033104fe19182e4826705cc0b887a8823b0ee4668410197c6025a05dc20d08f1028e000894081330c3c14e408182e200da030c3c70aad01660ae815b0ae900de49b80ce805b09f4037402b893e0ba462b8c9c805324ac0ec402196d233f44b040018442000440d400789de2f1427b400583da028a000c223103a016404c8007004200040028ab880432c0415282e104d100060038099054600041d1802119a615242a3842b096d008600384c300b20264161802d16960eac0f08b628003016404c82c30052) (q (ReplayFast.packedGroup 6 0x4c1e9447f86061a2a012c025103d0f4e3e0862307a625ca19ec33d1012009440f8015076d0cf6007880d01c20cf43e080130d41117e2de810c87c71084411434380ae24f20c4cc79101104a618d834281371084320405984a2094a012c059001e04a403f881b0a1e0054012846b013504a602c833d101102160568a2680b3016404287c1001e206c00d86970252062400d8cbf1041062623585c5094610a41f489d112be204c42f8173134e310c42e408590320164251852706421f04042801b0312038423585b71012286441341898f820624042405980b220721e1c52b078614ba042c085001e0164415883901c2128c4f88cb10a4e1de441e832102e2210c59983ad10822a345e0408580b2003c4068839105612941e380e113e220f43bc85270642210c0bb80fb148901661f187c105ce006c1b180850a6e145c3478b590602115c02c845d98862f4445f4457803614dc2f481c31045021617383e30f82115c00d808488af18a440c445182ba13d2014c30300521832221c303060a1e62094c01302510f8e00787c110360624404434999561dd200fc72f00220d24007801f0a1e206c012834900220f8c40f882101c6149427e882302ba2fd441243e38692154404dc5c507c62082012c4d10b02000c313841d04e603ec22184eb004a057404d43e388520fa460d895f0d790da665f88108693202400f833d0f810c765eb8634823304641b442e7801e206a13dcbd7095509761b1801b03e70a1c65640638036018a0e1c287192506fe27d8aac8313006c094c0e108d61a7a00fc01f0e5d00d62ee89a2803f005c00f800f0006177c01a8189025206fc1448605145a0c04532845d02ba22e20dfc4d512020384067816b09be28640df4129802e135448080030bbe003c1f880e10252286406784df02d606fc14486050cb60c0420e8a6508ba05745df8be9118506fe3c884bb08be229a0c4c0350282005c26a8901003e128c00781bf01c204a450c81f30312070c216826107ce11740ae825d17422494230816b083a2f6c3d88c43198909765df843519320b9c18083210d5a1eb20e1c4d51202038450c846b0b56070c5fd8461083a2cac47d8c4311e1070e59588ea8313005c26a890101c22864094814108d616ac147807f04ba10b40c48bfb14c62494230810502d610740e18553058a31b44a48b6b08fe0c7416583488387070c62188d68313128c46a818908ad097646888db17422fec3d0860f11b107ce26a890101c2286409481410946003c0f9826108ba057412e8ba119ba29943c3425d91c209d446f41f38946003c228825d119a06261928a89058a139464c4085951a016622e815d104900d600b801f001e0164042803505120b1a042c01709aa240425180e10252033c0b586b910d621c414489d10cb610744374059802e1354480801f001e09ec09480591016038433c8189101e24940f9816b17b5016600b827b00fe02e41db8059010a13c44a5845d02ae2a545a5816b036e0f8c3bd44f1802e1aa213dc8090946206451c80170d562fa422e8157152a2d2c0b581b707c61dd20f9c815142e1dca01ac01709aa00d40f9887b04f62a5c43f44bb8252228a22bc017095a170c251879f11a21ab437e8553058a0c0425d88d288a31e745d088ca84bb233c22b88ca84b31de437e884083e70edc41d4189989e298c440408599c224e44a5816b0d65016600b880b076e20b200fc81d0e5e007c007801714a22e8c26a85ab0b8a177c2f4818904b207cc19c828911ce32541808a71104e0974042805901c622d2042c01701090976621825d08a201644a480e302d6269c45c4451916e2c4c461425d90e21ad443641f3801e09740f9427b90f61ad443e4035802e13542c3828d0216162429286130bb200d432287a284bb005c26a825d107e09ec02c41f38a1e210c0f9880c84b3003c00f8017174617a42ef881b0512239c1b18c9509e229c412c841704e2209c4118821090e0fa42288c6c8c8b05ac67441f394a2191c2e285b7002e0c0c347835f03e513c61b18b1483132e8c2f485df10360ce44738c9506020c1441188270eea06244a443b788d616dc34e427d80361182042c085000617a464a885484f7038c41d425d8a4a20ea0e1c8790d32237200fc00f003e070c44e8749115a09cc1db41c390362084042c27304b9007e00f881c80c71084230401f8e5e003c0098551095a000c2d585b70c3e24ac2f4881910360d8c64a8063188602140e1801f05bd070e256892b00fe03240e182df060209ec0ae8ad109f909ee438886d04fa08dc07186a510e9070e45c88731186038c13e8a19118902166218429010a1a9c13d8870810b09ec46140638026000c2f4881b192a0d8c256892b0aa20f1c322882505be070c00fc01309a215e42a885b7103e1dd40718085124a13c4031801e83870f1c0e18823103e209c4a580e313ed19165fa8822872b10841ca425d883a09720f9c173182e286448f8a0b09c2037c0f942338c8a08ca356c1710a21011e21882a3137232c4023469b808a09040728ae509a100de0708a44801f003c5c2838117622a9c01b881c876f03ec5dd83b681031dd44108081104515863e182b985461f32040c419195500de15c800f170a2ec41c0856119ca0a0c40480e10d3602441d4821f006e1dd41828080806f01ec659806d0602) (ReplayFast.packedGroup 6 0x1e1429c877e81df05ec0c182e7043a079c0a540938fca047c2538b2b01262e240b583cd0602099409680ef0f0630942b5878081df04b408f87e5079a129c5c480ef165631e412787c1012605ac180846d16c20bea096c11f0fca03bc1e68c790f82129c5c4816b06020994026812c81df059404987e5023e013412783cd094e2e240c1831b061e03bc118823481df0adc13f8af1059603ba0b2c11f094e024c127804d09e1024e08f87e5079a0c3c2538b89009a024c0b28371044618aa0b2c43f1656129c5c483cd061e28f40bd818319aa05f410c816512da2d2c0f084c909960f8417b842682fb2cac63d821d0abe131c63e82f71981024e3f2811f009a024c4a583ef1296129c5c4817b03060f341878cff051e08746608b7481271f9408f84a7171205ec0c18b2b009a024c52d855f04ca2cac25383cd17120c3c545821902f6058c0348b99169602846578add07f1024e08f87e5094e2e24595809302fa1c940b583cd060206aa17dc7510ad61d3a14dc0190e5d06ae001824f11ca209c2b58001118d05f608f87e5094e2e240bd8183079a0c6c1878265199e087463e829b06dd001e55984a702fa299417a850d15aa001a0b3c2fb14ca0c3c25381ab15fe059c60543f9846e08d41878cc086d30d54016411f9656047c22f84e506d212cc62184550e690da61fc80190966310c1b443f98966310c18e84b318862fa431a845b060219e420e877d10b211141fc44b3901213d433c8523097a0c04292871d084212ca292c52508421d845c087628a4b19a439c45238cf22fa438a845b06021cec5c08738863b093c18e44f5958613ae069882489cb013440f44bd8946149a22fc45f0e5d12e62a785ec896719a438f44b185c2057439c447788de1182238c42310a5117e08f845f1586126412783df11ca105c52f445f88be18d4237c423102d117e56185c50b560064230842316de219208fc72b0fea047c22f832114ca2b0c5e98ac30b8a0c8440089a702d625243ff445f8e52047c22f80190ae2000c5ac87ff17ea1ff222fc04d023e1fec3fa88030032128c56184610b8a18e420b880102ba245c4d389b7096612c40db82ed0a6614b43b8816b145e2b6c49c43f982ea14443e0418988462012026c3f1009a1f9422f83f903121f04397880908db0f34681830102d614421fcc3f908bf27c43ba43f987f2115600a84c30b06164c39743f9996211143e08b2b00360fe44dc841704f90fe665c83f90cde23d2222c735003219bc66d8856884f330423b4409854616c2203c4a308890ed615183b4880312e461a41a780221a6a074c1a701d10d9e1678ca6825f04bc56f4357999225a2054c2a301510bfe2158c5485cf258c648417d894205f215fc49f09c90826104821b89320cf42938129861e04a2104cb2b08461dbc3f886810fdd07760de83dc82d3321c54c40d382ba286a049c81f009b034c3f2804d01261f020a9c42306ce0bfa09ac46b0ad102be0ba84ec8127024c1918239050608240578bd5084e0be409f835b049e239400d8a98815f0a0c4148809104e179c4114093812612640574115884620a2049c52706022cac10d801b049e024c5ea89d111ca02bc1f5839118ee0bdc1ad839d06ae2c442678169043a045406b80db080e2cc457640af80361002049c01b026a20a2026ca6b009a0b9c4ef8bd507a20dba026c72f049e054c1918ce104c208e411b8b1f057e0f9457882b7163602bc09f893900de062c026896b0126148c0e581dd08aa20a4412882101f612f20a9c0191052054c24c840190120ffe337882482a7149c1808019165604d6404882710461dd40ba860108d6191a069c0d3103d04b639985110ef5034e069811f8e521fcc00c861681a72cac6818cd5023e340c5358b2b079a129c0a9845f01a5047e08f87c1026a1cf4681816b079a0c04595812c826b0f341808d0302d61444595824f094e28e43c2877f0a721e0a08fcd03079a05ac1808b2b023e1cf4096c73b0a721cda08fcd03030605ec1e6831b14d62cac12784a7147200640968235023e0adc165839108be105406e80e90cee2ca2096c3cd063629ac12784a71472090c1b7411f846a0adc16584eb135903be0778cd3023e04b45b940ef81ae03bc10c813516e508c6278824d07b20ffc06b80ef026a086411843ff849a0f64669811f025a08c62a38adc81a7034c11883ff08e227921ffc23101ae0ffc200846d07cd0ffe4d6847881a708d406983ff08120f9c23780d681a72bb423b80d307c2103a275c18302f613aa278c3ef086513ae1f5841101d2059459442e786460b9c11c43b79472127c1918b1f12d22c6c15b813f015e24e403781a9009a064c0fd809286df0f741b783b688bf14244f08a3687a705d429c43b7813e030219ec36f18ed0b9e1918a6b037a33020adc3010ce9048e5e4860c804b009417383b7003e009c19e815b02460f4a0adc15b0ee90cf619e881c8247006c0914259802a11820adc0e3076e003c02e84df174216d42e1845f02b60964274c0130f8109661bf898304b112ee3188a6482b7056c22fc3b701c6005426f43b7876e20221e9c7c102df0dfc1a18a2e82b70cf400788388247038c27e846b02b2056c2d585b717a6030c53180cf024605bc22f433d85ce005419e86a709d2118441280fb0842125c4108bb714b6208a1dbc025076e))))) (q (q (q (ReplayFast.packedGroup 6 0x7e59581ef003e08c4099810b04c21e12099c001056a159c09f8132856b00043d5813f864604fa118c53d03df07bc15a823104c21dba118c2b503de2cac13082b70f06107c1b6848d01ba1694062815d0f02260c1be8230856f0ad41308aa103de1e12130c32304c22c7c5c3896907ca0a841ab837d06d213ca15ac1ef00021f9c5958001044a0ca43d48cdd027f098458f8969056a0adc09f83c913310ca6000832906da037420f848d0b4a03140ae877907e62102194c0010ef219e445442ad86fa0b0c060c0c1075231ac1ee830f05c907be15682e303dd0bee334886284c73364161837d0a4e0f9c174831b04c60ca20f7cb2b10ce00440f742e3883e0b060088460856b0b8c11c8b1f16350ab602e8b2b0002128c550852706020c6c15687c1145e0dfc02b80c0855b064c2884243848613ca0f5c017037207aa145c017037214c213ac49f07cd042e20f810b0bd5099e1be8982848b338c2074231883e0db425580dd0b5a03140ae82310eda0fcc3e74231883e141a116c77507e62092108c1b90a8a284c1ad898311f507be25685c3136e118420b84af12ea21920f5c6671425079e451879111520fcc20f81b9087222920d5c1b90d2106a61bd843109460f9c5a78ab913ba0c6c1e184b70baa102414a8266832705d4421417d95522ddc4e54165903e20942b7882682a306dc232414d8372119208fc42308c902fe0dc84628127107421188c080df045431a404d822a1182000c04d004a0004308804d00de02fc0498001019f129c22540bf80de013400084a7017e1dac211844a817f01bc02680bf0002099438c87530e9605dc21183be817f01bc1278001094e27443aa844b009901be000806f02ce000403784a709520fc40a6406f819e01bc31a8421084623fa037c04d00de033c000814b094e047c0b5817702a205540ab80bf095616b406280e30ef502fe48380bf1271052e210842310c1047e239830b1202038c493884c81bf108c43340cf904e0004037804d019e037c132877481bf129c17d842310a619ec50140cf84ca129c067843514b62efc3cb80e30459033e1f783e7082e033c0bb8780819f0c2c071884e80df000403784a70c6a105c4ad8a8480df000425389d1049e239431a4001800209d40374093849e0b02037c06f0e5a033c0378092819f0004037849919420592037c14b0002033c02683f301be01bc2b98ba10e3a1c8c3908a6502e60c0429c40df809a0fcc24c84a901f2047c02681710759033e000814b07e61264650824f0eaa1164026847312021c540b880cf01a2119417080df03de043608685bb18bd052e000804d02fa12641f9814b0032038c26f83950efd052e1f88ca10032052c0d5846082fb000424c84a9029b18d407cc417083a2efc1f34093910e18d2000cb2b000101be5ee84ab08461d92000c17d01260134064824f000201bc07c8887095615cc31a87430e7e274c38b40f983d6091407c406f864633841308b1f170e25a41f28b1b056e2bc409f83c9127201bc0d48193042208542a389fb12d6113207cc24f0f6a18d2000c17d009a03e40f387430e7e1d143a080e3084600040a685730476285c5c3871683cf05f407c804d03ce21b45c3823b01c608c4211888b11122834310857313fe10ea118cb87047612343038875141a21ca0f3c1e701c618d4211878d111608b65418a1683cf006430b888281f305f402681e701f201345c3823b045a038c118815d018a169c2d2860b091a2834211876a846301343b483b10ecd08b6026875b0eba0a2c3ac40f9803208b40ae8635084603e4551816b087503e607c88ee845b08b431a41e7809a079c0f5c2ad0462108c3ae89210ed1079e00c81e708c2108c3dd87af07661ee20f3c0190a862b0c2db846108462e840ae88ec82fb079c396817d03ce024c4a6835b0bca0fa424f8c3d07cd079e127817d01260fa424f83e7082e28e4026863504621c520bec093009a0324127817d14720f940f383b70f8201344b4824f06462c7c15b83c900de01dc5c3823b003603842f741e792d22d7c19183e9090e33041c98a7b130e11340f58521027d05f602681e7056a05f412781e7056a1ed402686350e4209fc38f42b583ce013415a88870c6a1d0c17dc17707590ad60f3804d049e091415a82c188461d5a15ac231009909160b880190582150c0ae88fd08c1079e0f382450ee50ab6390871f0e460a2e0b9815d08460b82122c09303ce01343cc8173048a108c3dc827f82ba2ff2122c4ab08e60c2c2b9863301ba0ff406841e7812601340f3827f0e861d14211800108e615cc319824484ff024c0f3804d00321184211888b158616dc323824582ee26c42028a1683cf0134049824f03ce1d7c118c1710961079e0268019158616dc0b884df01a203740828c1f07162cbc53f82450a120ab4109855a8357107421187b282fb1e2438b878d0f160a2c08582b4823f1c840b983ac812705f4049804d023e0eb40b5877306462e1c038823b00ee0f7c2be8b6482fb2cac026817d02e61d44026817d02e618d420e842311f105f60be824f0eaa0eb4026417d809a18d420e842311ee05745d64165823e18d2049cb2b0125052e00c84611586107421185b7174223a208fc41d08462212049c04d012605c40bb88148127093c472863509621cb2026c11f009a2cac0b38092825b) (ReplayFast.packedGroup 6 0x263c18d8063056202bc05f819b015e2394000898f060211640138066815f00044c781290602277c1588a6b094610b41bb80af13da06dc4e740bf94fe082c4bc4007800e1f92054c0a900c6066c42f884308420962054c0bf020e05cc031800114d6001c0cb877f004a02a43c2854f01a206f409640d18f0a03443b640bf820e05cc031819b14d6001c0cb80bf027e047c092883f182208c2092c11f027e29ac0a582e10462057442e411f823e000205fc173004a02a40e78125107e21143e2854f017d0496012814b04b1041e00387f1000e041c3b7411f942a28bc0f7830102520e940db85a1142602944d7410782ea018c003819700021fb404c87f30a9e02a4083811f0fce312429c411f800208243f941078fe61ef4068c1cf017f06e438740a9984e018411c40998002128c03ec2250a4d018e404800100c6263c18082a3000e02640548107017e047c03e898f06020a8c22c802700ce043415180d0820f0004158898f06360c044e084a9067a07fc01e803f014a04143f2893f045902a6000898f0602270411d82b1085a336c05440af82e225dc32f856481330004031898f06020a8c0038099015e02fc083811f8ef21e043c1877b184205cc2b54107800e018c1518001131e0c0404c80af017e05c408387d110ce210c0dc811e820f0c0422c802700ce041c086c4711075041e1808459004e019c068c92111e502fe3f387ef0ede1fa43f881890add02be000898f06020a8c22c80270932328447280af01a21db43c180bf0f0903460b880670fa2219c276885880cf05c4231830b07be0b84239858f1202019c06881f1024a0432057c7f30ede1ef43f880af0fd50266000898f0602270411d82b1085a0264054c0250fde1dbc3f487f107ea05d42e089a6813300044c7831b13820ac4111813280c720243ba88230132001c03187f100fb2144490886280c7001c031809900fa02a40838001082e08aa083c175075902a650a821b060202a203ec1750fde1fa403e8a1504360c043f384210add018e003810900c61fc43e88867083e0532031c099000e04240ba807d00c6041c0cf81530f921f3c25c87d2833f00041528417095e09ac331827706ea0bba083c165108a06ac3e2406382ea108408380630a9e1f242f687ce80fb01f43f94109804a1f92083c1750842118c185847305c2067c48081d31362042408380630375086e00082a506f6300204cc0070132086a115c165054a266a04cc33d093208ac000852705220c04187831b013207fc1268cf7007e0294082893f0fe20f4c3f9422b80020cf450a830f063602641ee8291060207fc67b803f014a041449f87e4843708ac10d8bd718860592115c49900020a944c48b0107c20c6c149836b05ee09a41d38bee8437096440d414d82e20532003c0010436001c1588c310cd5001e00388228437001c0008bcd1045066e535819b0001001e3ba8007101104fe10d8000800f209c003813f045605940ba88290cd214e46868824846300040ba84930b8608c429c81bd860208e40de829c8463269c432422b800226241f28262835310ac4c4419b854a26240cd8af307ca0af209fc13f0f81001e3ba8809027e001c0d487d0844b0a3c09441a988b206a4421842119b60bea003c175044a11640d484a3082e10845eb8bc107ce310c22d8bbd000e2104180863e844b05d409f8465036e1f040f7c37f045628ba09fc1ef027e1dd20f7c07f00020a944c48b0107ca0c6c149836b13b104fe09f882682a705d434882e103720574432413f827e054a0b2c459084230420a9c07f12ce20a44048153103502a60548421103504fe251807f00020a3c293809905220c6c099c1ff0bfd02a60b2880880fb107c3f487f109721fba023c01308c1007e0d8807c800f203442089b70ef1000600082a3003e04fc0548047000e1cea023c01f000204fc02381ef05461cdc253813283df04fc054873c808f007c000813f008e0a8c39b84a70e520f343128b88808f0a8c0d4873c800f0c844a68047000d04fe00f800103de04fa023c04706422534559836b076a165c518824283df129c1e68a6b0636066c1ee84f313b1066e14a819a83d70df466b400786ea001a09fc13f0152000415184ff10521f94411881f14c6107c2cf413f8152000400f84a70816321409f81eb08da1e0a0f5c2630fa104fe2538b8902d60f341808c85054604b4253826308da2e240b583cd0602089409f85390ac104fe25382630fa502a600080a9003d0006000881a8267107c225401f803e0004085c2a3103503061518844803f007c396810b0182007c13087728183007c409810b003e01740608aa1102e107c25584e70f7d042e000880d003f007c39b801f021604cc130877e81830df4161826307ca0302099c001027e1e92085c01f021607ac0b8805d02660a2c3e6837d05860eb420b80c193362c5c15080c083d7007c08581eb15422cac47f880703de1f84131849911f608462a880d283df005c0dc84ad0b86245c10841eb803e042c02e81ef03d60b0420b8acf052a0a8415682b883df042c00f813395422182085c01f000220fa00fc01f021604cc13087148267000409f871a8217042c00f813316561cea099c1750266107c29c82e108ca0c040ae81b9046e08e42938b1f05420f9424c8d1119e61c9a099caa10e79042e00f80010e61)) (q (ReplayFast.packedGroup 6 0x5d41ad837902a2157410f80a50112074c496814503420bb40ab849500b60cc403481b509dd074e1048669125a051464082ed02ae05ac02d826500d206d40e984ee843f116461d855d02a2041c087818d841224b41ef814503420bb42fb8157092a0b7c180818c841319a449683df028a0bb42fb815705be0c04182818d03a712543c0418d89ee13bc0c681b5013a016a0d0c669106505d602a8c3b00c6116408080b30aba05d40b581a1030208246168669043e2cf40e98832843f123423285a5036e030c04a80dd013a2d6c06b420982a219a40a2846502ae06dc04a809f013a015c5ad81910506087c655878103a6140462341a1814a30ec33981d1043a027404a81b703b6078451581490b7e16940d08209085609bc01c80d701ba085e61480c484132cf42288832834305242e0858b08ca107c285878482eb036c19880390341019622c8c2d0eee124c41a830702ea301202ac2090162029403181c7021e00e402a835b0112054411c8669125a051424982ed02ae24ac02d82df036a0c14181825f19f21eda02ac26f082e0f841f2842b00ca015c02a898b099e19a4249858d10c620cc1818c0d056214e43c24065882e02540db81cb042e0784032888d167a036406e86a280cb105c33481450926055c2c6892b08ca0ac43cc830515c62bf403242b187ca0f8420b81750c3a0bb42678780855f027c04e8281043a0b3c075841084bf0a4c0ef420980c6041c089810106b6054410482398eee185441a4209892624ac22182de83bf0c0c3c14151883e20a2031c0ad00c6077c0ad8063015a2b840bf8107021e087404e808f012206dc0a841df815a116433989c515c2087404e808f012206dc0a88b4106560e0c1ec82b301090546104899302d605420b6c287002a097a0a8c16508c9018e056845903be08e41ad837300c6056c0a8841f095e30b40bb886707b605b4042415b968a2e540bf810f01e505460ef835b015a08e40dd816b031605440e5808f0096056c6594151815a02740a8808e80c702b411c8673138a2b8410e809d011e06dc03181bb13260c0418c82df02ee24ac257849280c702b40b58929060232cc03d8177043e0f740318043133e33dc16c83e10aed090e1ad867480d7090c03540af854a02bc08ec2a5046a047458042ad908a097443042a18ef21e0c3c28c2b0efd0a76120847482c3058457c41958c86045c5cc81950276251a14dc01318990a56234847282c3060c0bd816085270c142498cab12562d420b0c88d02c10a3e147885485230c14145847307be32ac48585f705062e3416f823b06b609bc13483e107ca098c1688577171109161228410851f106c430428b8556045c1318ae6832330ec5cf80db174a0642031c99f00c609aa132c3050be1098e01f833f01ad098604b896f012109361c2823987aa0aa451440af84722bdc631406b9906262458082a507ca08d45c48347030a01ac19980af16060ee456082688487320c4c48b01054a0f9411a8b89068e061457b8332836306c410e4237846a2ffc575423187760e0a08ec0ad03be33dc1b9811c845b0d3c277422b94a23402111cc3f0445089620f8caa8447063c5a28b9519021a4c1c64033802200ca10dc365037230ca104c3b907060f5c197420387822bda0ffc3090bc5077e0568931127a077c0e581fb131907c6498893d03be2d9c0e541ef98ce2b2433041e786fa0d0c49e8b0d05ca0ba404f83e51549077614685d883a710ac58e41bd88560fa44a141bb815a28044c941ab85a617444cf419f893e2a645a485d88067011401984d483370a3450f40e581ca0c7a0ccc0130d1d065e68983a083130bd418b41778856087c0b3cd1304d5054e1208a54829b007c0d8818f157e2e5209ac133004a04d4464813f8846096209ac13302e6009408a83ac826704cc3f2411f926202b465a811e826704b412c841d022a20840948c1d053619ba096c3e304b104a64128c431041049600d8c72823f0e0c1cf808e820f0b3406b40f1982a1182050c619161101f660e866a800f217458e88548003001c13280070646000458080f1014201f43e240f1800e0c8c0008cb3047208dc58f82af06aa077203ec0a100fa2032068c83f09b2210a03ec0a100fa00040038323131e01740f340bf815a2662050c0a1000e2d7c00389690506000414e807d0646263c0a582f9002a1a32050c24f000e0c8c0008239046e166c15783d715ea0d54659864a813310843f6407d8cf2001e595800680cf004c09a4007904e01f40338001000e129c2938129063602640688007094e0284293407d800e0004253807d00cd028606480be80cf026401280668133001c25380010132149c18d81290142034615883d9094e000466f82ee8143028404c80d1000e00042538527025202fe1ec8007094e000466f82f913b20e7c05f810302aa2f0c07881cd0076085402440bf80d201ac02d815f033208541018a4c814302640038001094e149c0948a6b1712007c0c180a1017d03460038001094e01f205fcb8902f603a463f821c815f043c054c12f01ad026600380010fca207c1e68d03179a0c040b588230a7220a410d881b084215ac0b3882480cf207c414877501c605dc1858115083e206c151882280c70b4c140400780c6001c0cd880d002a001c0318099033611dc4064007904e1dd400380010152) (ReplayFast.packedGroup 6 0x6c23f81f310bd017e03f800517ae00a4287805f10460a1c1ef891100b205b41ad808f126206dc232816b00c1019e05680671261023e30d877c80bf2f5c421830308fe18741ef8ccb0bba0d0411e822f075e017a035c0ad02b501860dd82031325015608b805480af02b455b404b885a193c4af4005800a207201cc003121d001640c8809000a0a2c014801f172e10d4094829b01a5007e14d83de800b20240148005003e1f04621843107022e145d882a91a2600e424e895f12ba112429781b7104a057448b85bf0b4a2cec40f4039970a0a0c1c080b100d6043c01c8335012e02440db81c10096015c030824906b206cc098406181d6141406c835902d608ec0a485c112162e441148798803f0a2c218804907022e145d88b1705020f5c5ae809f012224f401c801f01ae036c02d80dd02d6342a002c4310cd200140a28293091a055c2d28061086a04a2030c431093a023c1c08061044219cc0e881a2811f32dc06180dd172a1db2030c43107022ec458b828107ae2d7404f814d00b500163348431000a310c03087dd00d70e0405880ad1262043c033c17f0381018614983df084a1eda002c28b000a1f742188381170a2ec40588b17007226ec1404005891a16940a281570862125c1f38061196e030c06e80d701b2044c087816b08ca06dc4f480050a7613040d8805a80c310c41c08b850162088451f4055815a246a024c7cd08321f2a023c061143a1562014c02900aa027402387c680530154014804900fa01ac3e0806313f2206a024c0291906015441487c106ca209c0cc8818805301540148049105201f403187c100260d940ec881a80930a945808235046e0c044b38bff0ce6012458180a510521f040098b18805302bc02a8067011e045c56287c102d6004c055880b101a01945c98773168a00a440a40ab8372052463985c4811f015403381cf015e1f04009808f1026202c093880c811f018c1c4808f103602ac6398bd3106102ae26981b906ca009c0648125172616ac2e28659028e052428e851b02b205ac0fb80d902f203742e585c91612168c32e80ab03ae17ca047c1b906ca034408e8831106a173c2a78b0706021c440478776823b208c615882681a320ac41f821b108502be02a8067106e1f4c422836300362e4c3c282ad16421a3c4334067851620a43e080671045023e1068559031601d202ac81d00aa023c03580ae813b211c1458c14811f207404e881900aa320c027882901a2190c08b8107016608340478b99027a11f423c8283082e0d22068c0d1104624ec40d40d18f221e546158798813b01540278c83013a043c41481611032320c0688827103e209412080e70675034614588230eea107c148842b052502764148819020e029406d80d7174e0a2c027809d173204ec01f8283104608943ba409d830605ac0278c830ce603a4446809d012a0d6c13287950f320c0c29c408f958a060c08b8b8b0c86013c641867301d222340b1809d02ea025202ac81d00aa023c057c07d00c620a440d80150879023e047805500fa26240d482a5160202bc20b83e1046a0c0418a801f04862874134836712ca098c168867303a20abc02d8ccd0129023e02a807d0b3202b40f88107023a0d6c65a8105023e0e0c0db83d9010a0a0c0478817102618b440a408f80fa032409980d110890196237880c80ab202402a806502ca0d6c0a1808f1046045c5628643020e05ac06e80891a1605d6145838307ae0e6400f805a811f02b40bf818f16422d040ad8cf10602027416f808f0bf206dc0ed81e10b8e28ac48b885c82cb01544118101822e02c605880ad020d019602a81f100ca30ec08080b302ca20c408b8ac50c862e9c0b580dd0b52055c0ae8833092a05d45cc819104320a7c0e58095013e0f7417e8501099613341f6854882eb30ec3398a2b043a07840f6809482cb07c40328c3b0202029402a81651046045c562819102d60a0c0d041659876040405281f10ce6074410e809d012a06dc0ed81e11456208c562864302d603740a485a90b8205742c581d280cb07c402a80b1022e208a031c14b18210156032805500c6060422c817506b630ec0b28143070615741eb83d9013e0e6c1ce8399003e016c0ab81a5031a06440878a0f092203cc22980d902d6082459e8636831b116461d81430aba0d6c0b2867303190606031805500ca30ec0808193038e1164059855d02ca124c2e181df03020cc424a81b483bf043c5ad80f3013a03645f08094838f07445ad809d012a076c0f08a2b036b05943348461002a22920c9cc3b0202029406d816b032619cc0c88283103206862bd87748327035c06e80db02d62e7c0b28b99043a027404a81b703b607840a48a2b0b7e169453b821682eb0acc118406580ca0154031816502860e0c1eb809f0732007c02d81570289050e1dd8af68163036c0e38205020d01960318055016205d40528065016205d4052816508b211cc2c58143054201640c941758202025c109821503f6044c34a41438a160a82058c67302ea02940588819038e04140b2866908e60f7c0a2858b0bee06d40a181d303420b7c13281de83a7142c3c041b582ca116415080590d22210a0d0c3eb08e6242c2458655036e025404e821d01d607e4281848108260a54233823b050e14545c687aa82eb0404089810680ab018c22c80551876))) (q (q (ReplayFast.packedGroup 6 0x208c54682c6812f005c1004091811e00ac03e87c109ce17a4048808190360204414409189ce17a42ef801710360a24048881d1046145c4738a71145a0c0422e881e8123097440e408f805602443e0407d8f8201f4015809109ce177c0478823085e0e4425d881e812b10bc1f3409194a213aa047c0171a1a077203ec07d0f81021e12080e713fa024203ec02b103a025400b84ad0b3a29442e284e70bf2177c043807d0952023c4148223104d021e04381570952139c2fc85df002e1dd404783050bea209c4d182ed1476207a04ac01707fd024612083fb0bde158c1e7408f802e1a3c50f89fd05b60d741af8285047e0bca043c0170cd9020e51688bb121e22aa009cc4d0c3e118412080e7086e004a040c289153500ae40c802b0e5d01f60dc8365156a01f40a4406b86c2108c338402b80d600ac414813f103501f6322808680d700ac151805790460b8c414404b860e1382015c02b101101261fb83de80571cbc008866f08d6130c41281290b56160c07d85930ca2206c61f881e8037202400280290056012402587c100ae006c34b882280af00140158aa11035012e0028029005601245508a150602206c02585df002a000a025c9b31045012608b8643085a0b1463685530096194c4c282bf0622101a015c8290056108c00a8b8e8057015c411802900560a1c002824f00c600540cf402b903600a40028c3b0056012400283df0cd20a6c41282670f8100ae24f842b00560dac1ba81770aba0f6c188822d062d00a64048029000a011e000881880530014023806b0c860374562816b085a045c251802902021f0400d85a902ba01f45cc813d08f60a0c13e8a2d01f101f64dc882480d7011c01483e3010200140008a15145e05bc1a28203066d011e40480470c860374562816b0052093c002807d032a1f040418d1900d6326c479406b88ca06e4035408391ca11940dc80a110b501f60238ac5022e00a4127844711ca01f4040c27d0f8101f60808047800a000440c802902960f7c488804700fa1f02023c14b09161954414882301620414023407d905232a4411406b8cd22192023c827050e1992014c029103600145508809008e20a40ae828b028a107c4114047800a20942158974805300a4023880d00d6190c06e8ac502d6326c014406b8052011c406827b0b5a20f40ae80c6808f0014550806b10220014145806b0092122c1ef8473128a17743198817102a204c29a854f079614641ad81b7008e1efc0418460808f205440b828b1026153c000880b008e079c66c8095012e1dcc4c580b3061216cc3898a5909b608ec19b880f09f20f6c548406b82ba0a2c024814480532094014881b19f60012014c02900af0a2c40d4049895e0a3a014c02911c6001402488a1114622a4453889f090611cc082863314ca2fdc06d40498052001424c83eb086500a6002882713060d6c1be8967105213644114005800a01f40968029000a2ebc40d40138d821942002c81d103200a400289631906004c08b8ac50c86015c0308049104d015e0098005005201ac21681170ca600841458c830092216442180570f0501262a6864301ba2b140b5830309c218f42d28b9d0a9a2b140b581170c860b9c1e2813b00820a0c024406b8052001402c801280c310b423c81ad197501663218ac50042320c4b18cff01d1012618184e1138e191a009c0051906209c01480050026023c024805880bf0f8c40d4059860601643e0805f10362e4c612405f86060f7c2fb808080b310a4030862302ae016403540498852109464184290b56017c024810f01de25840af8ccc80bf017c173408f80520084002406b92a620ea009c005190600a40098bd700d6217c42183df064e24443c181c30c5e1f02035c029000a004c5eb848d0b4a0f7c2fb830300d61f04040c60d103501260ab864c802700146418029104e33940408049060610c40308013011e10640a9884a811f054c4264081860610c40308c83094a0a4c1ef848d0bba17dc2d2808106e20b9c07781570206031406e80d505be0d6c5498c0112b228fa040c10f00fe268c3bd407f96d2173462e406b92c625cc31181c902f6055c06280dd01ae043c10e81e513520252033ccff0439018664184a50ce603bc5c4405f99ca043c01080a880af107412940558882178412d4005903a202440c802900be001402a87c100ae115c08b8c6d090e12245cc405780521f042148057022e2b14321816b01ba310c030801b1732122423c847b0a9a0a0c03f8a2d10a10186597854d00fe326c431405788ae1f0202ac02900be10a402a849d1876015c08b8ac50c8631b42a98ba7091232ec0e0811a80af017c0148055000a015c621806b07c619a40304057987619cc0e881c1043a015c02c406190ba0c9c3c040558052017c0308117158a190c02a8ba7007604ec130819508522cbc24383e90a3e113c592844c80c300141f180590052208c1ef8911015a041c087806102d9016603380591849019e41183270ee901861ad8066800b001440d405f800a00a402f81170c8610b403085530096194a030c1010f82018440d407f8606048c270406180360d8c13e841d0d1e216202fc0050052017c03087c117ae0f7c0098c7280c3206c5eb83df0bee01841298081050e1dfa030c18f015a2d0464083011352019a02fc00500be1f045eb881b06c6) (ReplayFast.packedGroup 6 0x3c3f24059972e0294010405795420012010c8e517ae027c0558b830c8619ac08b8057000a006c63c802100b202a60978b9880b3239404f8bd701562e0c335805700b2006a04fc0a9013e02a43f340ab804e000a054c02511c9029e25389d08073105c01c40a58516000a050c0050002102c00d882a813f10743f5409d854e0de4585408b862e062417c83dd09e62aea02ac01501f60152034caff011601a453240758206055403a8993016a073204ac309142e16e410785b504760a0c1194091966a209a02ac27300a9023e2178031090a2b9c05b839b19d60932042c827103e31d43ba403185562b9c24280310109023600a881a80ff06dc196404993a20aac2428c3712f204141de820b09c60122019c325093200cc175407786fa1212037c115103501ae40f8067834e1cba02bc82f083a20aa029c5fd025501360828cec808b0054008873080671254103403187b606aa017c00103dd006e00d8002805300a40014005800a000a005c30102d613442bc84c3129e01140188227001a002c0658077038a00ba018c16b002213442bc8045006600c406580a504ae002201acc4d0b6e00d4141897914fe138c082804994120e2a01ac4d5090e312c11d8255139a04142718b2e80330a9c24383e9085e0e2c60f8353198e344c60982fe802f2c340cb40139a020c2401a400782c60872001c72f000e000c205800700060064642804d094e005c63c8013009201bc0498778809301340298049009a1a140038019002e000c2538013103501260038019002e000c253801318f2013403588e5061234644e888f3037e043200bc017000e000c6428774802f012402680070006005c3e0805706020c24330835b108601ac58a40578672206a00bc049003201340038003094e025400b830106122acc33087d110ce0bb41ad84e70a8a294431d81b71696055c2628863096a144c1ef4017800e000c02487c1002e0242024c00700060064642804d0f821dd402480538612209a024c0a700920a2433e85908093015c40d4019800e000c026808f00a631e4033801900c601fc1808685009101fe0c28b4d0cc202344ca4019811e1dfc047804d0006001c0298c7900ce1ed404f83010cc20d6c3bc801903e5019e1be8661190a1dfc1808c890bba0272029c007000602e4047804d094e014c3e0806700fe32143d287b5012501fe0038003009a023c05c80530f82019c25380a1030a26545a68103060232242eb85a512aa01fa050c7b50455027e3048c8880cf027c00b80a1132a0c0403340a18d2e1de2029c08f000e000c05c8053060226543ba4053800e000c026808f00a6027e642877e80a702e402984a71912175c2ee85a5013a061407f807e813b15a43c24053894e277402987748123129c288816b07562d340818157039a13f40fe80dd18d1023e00380030816209c02680030612023c12782890c0a176c2c680910612052c342409180020484184805d000e31e44b1817d0f82092c0538bb30e1a1c240b584d707562d343858bed035e12fc2948c66811f206c02680031542023a043ccd9010d023e41481ff1045015e2168be9190a00041bd89dd157207bc2a5834507a20f542aa8b7915f5014e0c28052809b011c0014049908a178c41f4003903a1cbc02b80490006023c008804d00d61182026c04d0576206a026c011009a22a2047c0070042110c0478339114d023e0088a431216239c40d4003903a1cbc0038c830092023c2178827121e0044001408f8092001c0478097013a209a047cce5011e02440ee8822813b208c304819a812f05444114091802e1f02047c303104d01f618481be80df30843bc406b81be210a033c33903ba20fa024c72f00922062025c119088d0126025806700920a8c03e80f080cf019c035810b0095019e025804900de030202bcc83000d012e02b8049811e01240038963085a0e3c0bd804b137e019a025c007004220743ba842d071e05ac20184a51036006400186490096328440f882714c22092025c42d071e05ac4a5840307de0dc408886530a9a012c4134049811e001c024881b0032000c1e38b59104101260478819000e0124621831d103501262528a9f1036209c412881f10462b0c024408f8862001c672881d0f82061c1c78021104e05ac3ba83070a21020e410841b105101f600c88388057308c406400790121cbc047807d0056001c048808281270a2400c868516922a62048c2890032336c0488d19012605a2048c0190512126419c830105d60d6c0a58a98810f0f9c21588208107023c003807d0056020c24c80871036004c41140879a1a178a041ccdb1051004e66c8094800f00ac003806f103a0064230801909aa242c473825106720c041f1882719de1dd2003c2c10056001c041808f1072021c20b88e500220fb42548c4d09aa004c323890b107602444be884281230c0c50f854113f9021e60882c081070044015808f08c2004440e8003082e12a44878013103e260441340078056023c03e82c1000e206a009c4d51216313430f8086800f00445c28283082e0e0458b8c3f0952000c2ec830101220fb40418097000e0a9c2004007882e001c009884c812f11645cb409180062e141418417187e25f4041408f8e5e0844412408184821a0a03ec8090e5e00ac03e87c1011e024427385e90102005c40d8289012e)) (q (ReplayFast.packedGroup 6 0x102c0bd8011000619cc0c18c85002d004e14c803d19e90006008800f0002123c0098414802f009c10e84a70022003c00b80ed00362a4420682cb05b2333c020401b80020d3412382c905ae00fa00bc24500de104a009c34d048d00460008819103e003c009801b081601a44108823104e00444148aa100aa206a009c00f10421f9407180350b4a2c22008c81f0a9e209402c84fb02d613741d5830102ae016c559400f804a011c0078011014e1f9440f840b002e209c00987748023003c022840b0072011c2538823104e004440f83e9190a1dd41f383090856026c40d4011802220a42a78047001e129c009805900ae01ac3ba816b051a0c0403a802c807300e4022c0250fc900e6007806d10490096011800e802b2dc454e802e801f011c40480250022003c00a80450072259c028804f01222092022c499093e209413f8826807300c42ee804b0ae610d44e88087103e206c0318a6300ce05ac0828ced0e5d0056012801b0072005407184ff008900e6019881e804b006c3f240118212004400fc40b00990046001802912c600441258d19003d0046014800308520e3c008810f022e03ba008c02908520e3c251868712c6004400180d700c204bc077401f92c6190c08b8ac500c2128c4e880110aa6007c00b80710005007e01287ef100600043fb80390c1602043fd40158066007c0078049104e05cc00c806303ce005441d404989d2006200fc049003e1f02024c00f064a02fc544403380f61f940708033104a05740154033804a038400780330092209a007c141001e013600d8046801f1f94039800f0eea0504026896700a501360b8837d009a260c412407b8282006a02dc2ed00b501ce0008819011a0082005c00b103501060208b71017901c63218117015101260b9804880df0b54247406d80d20012015ca730069004608480c900da001400d8001101610a440c802b00de2cdc58e87ef00221f9c0ae80150aea1fea008c81900de10a424e83e700562c743f78381176206a42248729002214bc0ae807e80df2064015806f03521ca4008801880df206401581350fcd01b60128c79000a1f9201ecacd0079002e005825880d7002c14e40678016024a032c00b0525018e00583be80bf002c1d6405d80160c3202dc00b0bf5016600585ec80af002c52b4053801614fa028c00b0871013e0058462809b002c33f404b801612aa024c00b0615011600580a28027002c0094039801611ca01ac00b091900c600583de803f002c00f402d8006008c39440279356343c28440238016033a010c00b171d0066230800b8016011c00280228017008c0058021086a009c00c801b000a029c201882702521dd403e881e80330f8c00c4027822a006600c8027005a02943f2402d812e009c02b8022804f00643f3802700de000c02f800518f20084658800b0c86045c5c5812f01e5009e0118027005700040024027804e008c0508028804f008c02b801b014a30b2011c7e500330064012806e8033008c40c80270e5e00ac0128021082e025c00c848515ce0d6c13b808b103a0c144978b9b048215cc024881e804f009c015c00b0ee9009e011881901c2004426f80270046008400c8809037a00e2011c0250546025a00cc0e1004a002c01080850eea025c04a882680170064084800b00dd0066005805f002f018c6428004801700d400b802100460a8c005848515ce0aac145808f06ea0dac0158277145200640bb400b802e0084005804504ee00b41ba803109e500b6010804504f2005c011800b082e09bc153829706260b941a8802c8057195c0154045802e008c00583a10626105c13582a7005a002c011807b074100e60358818801700d400187e501c215b401182a3002e1cbc41488190f8220741b2897100160e8a018c3130d61006612480b506262d5417a807b094e0064038402b8042105c1f4897915020ef41c282750ab5008e01a809680330c4c5448cbd06b1005e01c80170056027a00bc0390056025c04e801701ba039c07087e90042105c1f48487183e103c00c835302cd005e018872f00561f9400b80f5018616ac2c2804504e2008a022c039012e005c07a803702d6030c2d38901019a04142d585f7013a105c135826d14ce0d6c1b98297008a01ec025805b03c601c403680fd063204e405d404b83d2022410a813900e611e418c855a808b0bb416e881c806300e4015801701ea00840188849006e05ac3d38993008a0d2c1788c2c808b005c07a89b50b4e242c01b816b009a16ba01cc03901c2005c07a89b50b4e240406681050b5611ac0228059026e251a01cc7e50057013c01c4017802e01bc0158141021200e600280510051005e00b80359542001404f4017812e008404e803506fa005a01ac02b0062050403187e50546206403382a31032008440e881f0ada0fa44e880350072209a015c04b0056155c04b404b8056155c20b80311012000c0f580650fca012c010843f103e2094029881d01ca209a029c05d004210d4029406585462062031c0ab000500ae0328063005618bc012808280cb019403780250131012e010841707d20f9c0108a7b082e0fa434483a7090e128424d804b1562053a027c04f0005026631787e480cb019404c80250fc602ae59080288133019400180250fc5020e04c87e680b3244c56b89468043020c02c8021013f) (q (ReplayFast.packedGroup 3 0x15cc2d6857f01c201744da805f191e00ac41080f703aa00740fa819d0856174c006800900ca165411f8078800300c42a88001001e0e5c001804b0b5a26d2000c0470042012404680770001000e3f2801f00520004642840b0006190c08b8007002a2d2c0ab80dd0055001e021803b053e180a000c001000e2d341d58cfd0fca008c00340018002003c0b5882101f600da000c7e500020132003c011008e00cc404400180da0044642840b000e2d2c00a84a7030605ec0018673043a2ca41738027002e000407682cc80030f8400880030ce6102c642800107b20f540178013070d001e0c1817b0022000c3398006802f) (ReplayFast.packedGroup 1 0x2c0008007000a000a003c0011039000e02585730fca000c40c82a300ba323c41081a909fd000e3f280190096))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18691 : (runProg 6 (evenMask 217) (s18691,get4 s18691 0) p18691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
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
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h34 h50 h51 h57 h66 h67 h73 h74 h85 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u74 (R u66 (R u65 Z63 65) 66) 74)
  have u70 := (R u74 (R u66 (R u65 Z66 65) 66) 74)
  have u82 := (R u74 (R u66 (R u65 Z69 65) 66) 74)
  have u98 := (R u74 (R u66 (R u65 Z70 65) 66) 74)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u16 := (R (R (R (R Z6453 u21 21) u34 34) u85 85) u98 98)
  have u80 := (R (R (R (R Z6454 u21 21) u34 34) u85 85) u98 98)
  have u64 := (R (R (R (R Z6455 u21 21) u34 34) u85 85) u98 98)
  have u128 := (R (R (R (R Z6456 u21 21) u34 34) u85 85) u98 98)
  have u4 := (R (R (R (R (R Z6819 u21 21) u34 34) u68 68) u85 85) u98 98)
  have u6 := (R (R (R (R (R Z6972 u21 21) u34 34) u70 70) u85 85) u98 98)
  have u18 := (R (R (R (R (R Z7502 u21 21) u34 34) u82 82) u85 85) u98 98)
  have u17 := (R u49 (R u18 (R u1 Z840 1) 18) 49)
  have good : Claims4 f s18691 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z7594 u34 34) u98 98),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u96 Z1602 96),Z2667,Z3719⟩,⟨⟨Z622,Z7719,Z622,Z622⟩,(R (R Z1976 u70 70) u98 98),Z2840,Z4175⟩,⟨(R (R Z1145 u70 70) u85 85),Z2189,Z3081,Z4719⟩,⟨Z1395,Z2341,Z3372,(R (R Z7340 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u6 (R Z269 u2 2) 6),(R (R (R (R Z7647 u21 21) u34 34) u85 85) u98 98),(R u6 (R Z269 u2 2) 6),(R u6 (R Z269 u2 2) 6)⟩,(R u49 (R u1 Z1678 1) 49),(R u49 Z2693 49),Z3800⟩,⟨⟨(R u74 Z716 74),(R (R Z7743 u34 34) u98 98),(R u74 Z716 74),(R u74 Z716 74)⟩,Z2014,(R u113 Z2934 113),Z4331⟩,⟨(R Z1200 u85 85),Z2229,Z3137,Z7066⟩,⟨(R u32 Z1425 32),(R u112 Z2385 112),Z3456,Z7366⟩⟩,⟨⟨⟨(R Z351 u67 67),(R (R Z7664 u21 21) u85 85),(R Z351 u67 67),(R Z351 u67 67)⟩,(R u4 Z1828 4),(R Z2757 u50 50),Z3853⟩,⟨⟨(R Z775 u80 80),(R (R Z7762 u34 34) u98 98),(R Z775 u80 80),(R Z775 u80 80)⟩,(R u48 Z2044 48),Z2989,Z4471⟩,⟨Z1254,(R u48 Z2253 48),Z3204,Z7125⟩,⟨Z1502,(R u112 Z2432 112),Z3555,(R (R (R (R Z7424 u21 21) u34 34) u85 85) u98 98)⟩⟩,⟨⟨⟨Z519,(R (R Z7684 u21 21) u85 85),Z519,Z519⟩,Z1899,Z2796,Z3878⟩,⟨⟨(R u18 (R u4 Z992 4) 18),Z7806,(R u18 (R u4 Z992 4) 18),(R u18 (R u4 Z992 4) 18)⟩,Z2110,(R (R Z3025 u51 51) u57 57),Z4587⟩,⟨Z1337,Z2312,Z3317,Z7167⟩,⟨(R u96 Z1549 96),(R u113 Z2507 113),Z3661,Z7484⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z162 u2 2) u3 3) 4),(R (R (R (R Z7633 u21 21) u34 34) u85 85) u98 98),(R u4 (R (R Z162 u2 2) u3 3) 4),(R u4 (R (R Z162 u2 2) u3 3) 4)⟩,(R u96 Z1606 96),Z2673,Z3759⟩,⟨⟨Z648,Z7731,Z648,Z648⟩,Z1990,Z2870,Z4203⟩,⟨Z1166,Z2209,(R Z3101 u128 128),Z5286⟩,⟨Z1402,Z2346,Z3385,Z7349⟩⟩,⟨⟨⟨Z308,(R (R (R (R Z7651 u21 21) u34 34) u85 85) u98 98),Z308,Z308⟩,(R Z1787 u3 3),(R u113 Z2712 113),Z3820⟩,⟨⟨Z737,(R (R Z7747 u34 34) u98 98),Z737,Z737⟩,Z2018,Z2946,Z4367⟩,⟨(R u32 Z1216 32),Z2233,Z3151,(R (R Z7095 u21 21) u85 85)⟩,⟨(R u96 Z1445 96),(R u112 Z2389 112),Z3493,Z7375⟩⟩,⟨⟨⟨(R (R (R Z405 u68 68) u70 70) u80 80),(R (R Z7672 u21 21) u85 85),(R (R (R Z405 u68 68) u70 70) u80 80),(R (R (R Z405 u68 68) u70 70) u80 80)⟩,(R (R Z1867 u68 68) u98 98),Z2777,Z3857⟩,⟨⟨Z936,(R (R Z7768 u34 34) u98 98),Z936,Z936⟩,(R u112 Z2061 112),Z2994,Z4511⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R u112 Z2274 112),(R Z3208 u128 128),(R (R Z7130 u34 34) u98 98)⟩,⟨Z1511,(R u112 Z2436 112),Z3574,(R (R Z7428 u21 21) u85 85)⟩⟩,⟨⟨⟨Z548,(R (R Z7688 u34 34) u98 98),Z548,Z548⟩,(R (R Z1919 u69 69) u97 97),(R Z2810 u51 51),Z3995⟩,⟨⟨Z1022,Z7836,Z1022,Z1022⟩,(R (R Z2134 u73 73) u97 97),Z3035,Z4635⟩,⟨(R u74 Z1352 74),Z2319,Z3322,Z7171⟩,⟨(R u96 Z1559 96),(R u113 Z2549 113),Z3670,(R (R Z7572 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z195 1) 6),(R (R Z7638 u21 21) u85 85),(R u6 (R u1 Z195 1) 6),(R u6 (R u1 Z195 1) 6)⟩,(R u96 Z1643 96),(R Z2677 u115 115),Z3767⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R (R Z7735 u34 34) u98 98),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,Z2000,(R Z2891 u128 128),Z4223⟩,⟨Z1181,Z2218,Z3108,Z5746⟩,⟨Z1407,(R u48 Z2360 48),Z3430,(R (R Z7354 u34 34) u98 98)⟩⟩,⟨⟨⟨(R Z322 u3 3),(R (R Z7656 u21 21) u85 85),(R Z322 u3 3),(R Z322 u3 3)⟩,Z1796,(R u113 Z2724 113),Z3826⟩,⟨⟨Z764,(R (R Z7751 u34 34) u98 98),Z764,Z764⟩,Z2022,(R (R Z2968 u50 50) u57 57),Z4391⟩,⟨(R u96 Z1235 96),Z2237,Z3157,(R (R Z7110 u21 21) u85 85)⟩,⟨(R u96 Z1456 96),(R u48 Z2407 48),Z3500,Z7390⟩⟩,⟨⟨⟨(R u74 (R u66 Z500 66) 74),(R (R Z7676 u21 21) u85 85),(R u74 (R u66 Z500 66) 74),(R u74 (R u66 Z500 66) 74)⟩,Z1885,Z2783,Z3866⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z7783,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R u112 Z2070 112),Z2998,Z4531⟩,⟨(R (R Z1304 u73 73) u81 81),(R u112 Z2281 112),(R Z3235 u64 64),(R (R Z7135 u34 34) u98 98)⟩,⟨(R Z1518 u85 85),(R u112 Z2472 112),Z3614,(R (R Z7432 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R Z562 u67 67) u73 73),(R (R Z7693 u34 34) u98 98),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,Z1924,Z2823,Z4039⟩,⟨⟨(R (R Z1039 u68 68) u82 82),Z7844,(R (R Z1039 u68 68) u82 82),(R (R Z1039 u68 68) u82 82)⟩,(R (R Z2158 u10 10) u34 34),(R Z3047 u115 115),Z4663⟩,⟨Z1374,Z2329,Z3327,(R (R Z7322 u34 34) u98 98)⟩,⟨(R u32 Z1575 32),Z2628,Z3699,(R (R Z7576 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),(R (R (R (R Z7643 u21 21) u34 34) u85 85) u98 98),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u96 Z1649 96),(R u49 Z2682 49),Z3774⟩,⟨⟨(R u6 Z680 6),(R (R Z7739 u34 34) u98 98),(R u6 Z680 6),(R u6 Z680 6)⟩,Z2007,(R u113 Z2927 113),Z4247⟩,⟨(R Z1195 u85 85),Z2225,(R Z3127 u57 57),(R (R Z7058 u34 34) u98 98)⟩,⟨Z1411,(R u112 Z2375 112),Z3437,(R (R Z7360 u34 34) u98 98)⟩⟩,⟨⟨⟨Z346,(R (R Z7660 u21 21) u85 85),Z346,Z346⟩,(R (R (R Z1817 u67 67) u97 97) u115 115),Z2748,Z3848⟩,⟨⟨(R Z771 u80 80),(R (R Z7756 u34 34) u98 98),(R Z771 u80 80),(R Z771 u80 80)⟩,Z2028,Z2983,Z4411⟩,⟨(R u96 Z1242 96),Z2241,(R Z3184 u64 64),(R (R Z7115 u21 21) u85 85)⟩,⟨Z1485,(R u112 Z2428 112),Z3506,Z7396⟩⟩,⟨⟨⟨(R u74 Z504 74),(R (R Z7680 u21 21) u85 85),(R u74 Z504 74),(R u74 Z504 74)⟩,Z1893,Z2787,Z3871⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z7791,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,(R u112 Z2076 112),Z3009,Z4559⟩,⟨(R u18 Z1309 18),Z2292,(R Z3259 u128 128),Z7160⟩,⟨(R u32 Z1535 32),(R u112 Z2478 112),Z3644,(R (R Z7448 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R Z588 u10 10) u16 16),Z7702,(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,Z1958,(R Z2835 u115 115),Z4079⟩,⟨⟨(R u18 (R u6 Z1112 6) 18),Z7848,(R u18 (R u6 Z1112 6) 18),(R u18 (R u6 Z1112 6) 18)⟩,(R u74 Z2169 74),Z3052,Z4699⟩,⟨Z1385,Z2336,Z3351,(R (R Z7335 u21 21) u85 85)⟩,⟨(R u32 Z1582 32),(R (R Z2651 u50 50) u51 51),Z3706,(R (R Z7590 u34 34) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R Z7595 u34 34) u98 98),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,(R u96 Z1603 96),Z2669,Z3735⟩,⟨⟨Z638,Z7722,Z638,Z638⟩,Z1977,Z2841,Z4179⟩,⟨(R (R (R Z1146 u70 70) u82 82) u85 85),Z2203,Z3093,Z4723⟩,⟨Z1397,Z2342,Z3375,(R (R Z7341 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u6 (R Z270 u2 2) 6),(R (R (R (R Z7648 u21 21) u34 34) u85 85) u98 98),(R u6 (R Z270 u2 2) 6),(R u6 (R Z270 u2 2) 6)⟩,(R u49 (R u1 Z1679 1) 49),(R u49 Z2698 49),Z3806⟩,⟨⟨(R (R Z721 u70 70) u80 80),(R (R Z7744 u34 34) u98 98),(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,Z2015,(R u113 Z2936 113),Z4335⟩,⟨(R u32 Z1203 32),Z2230,Z3138,Z7067⟩,⟨(R u32 Z1432 32),(R u112 Z2386 112),Z3465,Z7371⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R (R Z7665 u21 21) u85 85),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,Z1850,(R Z2759 u50 50),Z3854⟩,⟨⟨(R (R u18 (R (R Z906 u2 2) u17 17) 18) u50 50),(R (R Z7763 u34 34) u98 98),(R (R u18 (R (R Z906 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z906 u2 2) u17 17) 18) u50 50)⟩,(R u48 Z2047 48),Z2991,Z4487⟩,⟨Z1255,(R u48 Z2261 48),(R Z3205 u128 128),Z7126⟩,⟨Z1504,(R u112 Z2433 112),Z3559,(R (R Z7425 u21 21) u85 85)⟩⟩,⟨⟨⟨Z522,(R (R Z7685 u21 21) u85 85),Z522,Z522⟩,Z1900,Z2797,Z3880⟩,⟨⟨(R u18 Z993 18),Z7808,(R u18 Z993 18),(R u18 Z993 18)⟩,Z2121,Z3026,Z4607⟩,⟨(R u74 Z1339 74),Z2313,Z3319,Z7168⟩,⟨(R u96 Z1556 96),(R u113 Z2508 113),Z3663,(R (R Z7567 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z163 u2 2) u3 3) 4),(R (R Z7634 u21 21) u85 85),(R u4 (R (R Z163 u2 2) u3 3) 4),(R u4 (R (R Z163 u2 2) u3 3) 4)⟩,(R u96 Z1607 96),Z2674,Z3760⟩,⟨⟨Z654,Z7732,Z654,Z654⟩,Z1993,(R Z2887 u128 128),Z4211⟩,⟨Z1167,Z2211,(R Z3103 u128 128),Z5289⟩,⟨Z1403,Z2347,Z3424,Z7351⟩⟩,⟨⟨⟨Z309,(R (R Z7652 u21 21) u85 85),Z309,Z309⟩,(R (R Z1788 u3 3) u51 51),(R u113 Z2713 113),Z3821⟩,⟨⟨(R Z749 u16 16),(R (R Z7748 u34 34) u98 98),(R Z749 u16 16),(R Z749 u16 16)⟩,Z2019,Z2958,Z4379⟩,⟨(R u32 Z1221 32),Z2234,Z3152,(R (R Z7097 u34 34) u98 98)⟩,⟨(R u96 Z1446 96),(R u112 Z2390 112),Z3495,Z7376⟩⟩,⟨⟨⟨(R u74 (R u66 Z496 66) 74),(R (R Z7673 u21 21) u85 85),(R u74 (R u66 Z496 66) 74),(R u74 (R u66 Z496 66) 74)⟩,(R (R Z1868 u68 68) u98 98),Z2780,Z3860⟩,⟨⟨Z941,Z7770,Z941,Z941⟩,(R u112 Z2064 112),Z2995,Z4515⟩,⟨Z1281,(R u112 Z2275 112),(R Z3210 u128 128),(R (R Z7131 u34 34) u98 98)⟩,⟨(R Z1514 u85 85),(R u112 Z2437 112),Z3578,(R (R Z7429 u21 21) u85 85)⟩⟩,⟨⟨⟨Z557,(R (R Z7689 u34 34) u98 98),Z557,Z557⟩,(R (R Z1920 u69 69) u97 97),(R Z2813 u51 51),Z3999⟩,⟨⟨Z1024,Z7838,Z1024,Z1024⟩,(R (R Z2135 u73 73) u97 97),Z3038,Z4639⟩,⟨Z1360,Z2326,Z3323,Z7172⟩,⟨(R u96 Z1560 96),(R u113 Z2550 113),Z3674,(R (R Z7573 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z199 1) 6),(R (R Z7639 u21 21) u85 85),(R u6 (R u1 Z199 1) 6),(R u6 (R u1 Z199 1) 6)⟩,(R u96 Z1644 96),(R Z2678 u115 115),Z3769⟩,⟨⟨(R Z667 u73 73),(R (R Z7736 u34 34) u98 98),(R Z667 u73 73),(R Z667 u73 73)⟩,Z2003,(R Z2892 u128 128),Z4227⟩,⟨Z1191,Z2219,Z3114,Z5862⟩,⟨Z1408,(R u48 Z2361 48),Z3432,(R (R Z7355 u34 34) u98 98)⟩⟩,⟨⟨⟨(R Z323 u3 3),(R (R Z7657 u21 21) u85 85),(R Z323 u3 3),(R Z323 u3 3)⟩,(R (R Z1812 u97 97) u115 115),(R Z2731 u85 85),Z3829⟩,⟨⟨Z765,(R (R Z7752 u34 34) u98 98),Z765,Z765⟩,Z2024,(R (R Z2970 u50 50) u57 57),Z4399⟩,⟨(R u96 Z1236 96),Z2238,Z3158,(R (R Z7112 u21 21) u85 85)⟩,⟨(R u96 Z1457 96),(R u48 Z2408 48),Z3501,Z7391⟩⟩,⟨⟨⟨(R u74 Z501 74),(R (R Z7677 u21 21) u85 85),(R u74 Z501 74),(R u74 Z501 74)⟩,Z1886,Z2784,Z3868⟩,⟨⟨Z967,Z7784,Z967,Z967⟩,(R u112 Z2071 112),Z2999,Z4539⟩,⟨(R (R Z1305 u73 73) u81 81),(R u112 Z2285 112),Z3248,(R (R Z7136 u34 34) u98 98)⟩,⟨(R u32 Z1520 32),(R u112 Z2473 112),Z3616,(R (R Z7433 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z563 u67 67),(R (R Z7694 u34 34) u98 98),(R Z563 u67 67),(R Z563 u67 67)⟩,(R u6 Z1934 6),Z2827,Z4043⟩,⟨⟨(R (R Z1041 u68 68) u82 82),Z7845,(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,(R (R Z2162 u10 10) u34 34),(R Z3049 u115 115),Z4671⟩,⟨Z1375,Z2330,Z3328,(R (R Z7332 u21 21) u85 85)⟩,⟨(R u32 Z1576 32),Z2645,Z3701,(R (R Z7577 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z212 1),(R (R (R (R Z7644 u21 21) u34 34) u85 85) u98 98),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u96 Z1652 96),(R u49 Z2686 49),Z3793⟩,⟨⟨(R (R Z694 u10 10) u16 16),(R (R Z7740 u34 34) u98 98),(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,Z2009,(R u113 Z2928 113),Z4251⟩,⟨(R Z1196 u85 85),Z2226,(R Z3130 u57 57),Z7060⟩,⟨Z1412,(R u112 Z2376 112),Z3445,(R (R Z7361 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z7661 u21 21) u85 85),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,Z1818,Z2749,Z3849⟩,⟨⟨(R Z772 u80 80),(R (R Z7757 u34 34) u98 98),(R Z772 u80 80),(R Z772 u80 80)⟩,Z2029,Z2986,Z4415⟩,⟨(R u96 Z1244 96),Z2242,Z3191,(R (R Z7116 u21 21) u85 85)⟩,⟨(R Z1490 u21 21),(R u112 Z2429 112),Z3536,Z7397⟩⟩,⟨⟨⟨(R u74 (R Z508 u73 73) 74),(R (R Z7681 u21 21) u85 85),(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,Z1894,Z2789,Z3872⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z7792,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,(R (R Z2107 u9 9) u57 57),(R (R Z3020 u51 51) u57 57),Z4563⟩,⟨(R u18 Z1312 18),Z2295,(R Z3260 u128 128),Z7161⟩,⟨(R u96 Z1546 96),(R u112 Z2481 112),Z3647,(R (R Z7449 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u74 Z595 74),Z7706,(R u74 Z595 74),(R u74 Z595 74)⟩,(R (R Z1972 u70 70) u98 98),(R Z2836 u115 115),Z4111⟩,⟨⟨(R u18 (R u6 Z1114 6) 18),Z7849,(R u18 (R u6 Z1114 6) 18),(R u18 (R u6 Z1114 6) 18)⟩,(R u74 Z2172 74),Z3054,Z4707⟩,⟨Z1388,Z2338,Z3352,(R (R Z7337 u21 21) u85 85)⟩,⟨(R u96 Z1599 96),(R (R Z2652 u50 50) u51 51),Z3708,(R (R Z7591 u34 34) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u4 Z159 4),(R (R Z7596 u34 34) u98 98),(R u4 Z159 4),(R u4 Z159 4)⟩,(R u96 Z1604 96),Z2671,Z3756⟩,⟨⟨(R Z640 u9 9),Z7726,(R Z640 u9 9),(R Z640 u9 9)⟩,Z1984,(R Z2864 u64 64),Z4187⟩,⟨Z1148,Z2204,Z3098,Z4727⟩,⟨Z1400,Z2344,Z3378,(R (R Z7342 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u6 (R Z272 u2 2) 6),(R (R (R (R Z7649 u21 21) u34 34) u85 85) u98 98),(R u6 (R Z272 u2 2) 6),(R u6 (R Z272 u2 2) 6)⟩,Z1765,(R Z2705 u21 21),Z3810⟩,⟨⟨Z724,(R (R Z7745 u34 34) u98 98),Z724,Z724⟩,Z2016,(R u113 Z2937 113),Z4355⟩,⟨(R u32 Z1206 32),Z2231,Z3141,(R (R Z7070 u21 21) u85 85)⟩,⟨(R u96 Z1440 96),(R u112 Z2387 112),Z3488,Z7373⟩⟩,⟨⟨⟨(R u6 (R u4 Z354 4) 6),(R (R Z7666 u21 21) u85 85),(R u6 (R u4 Z354 4) 6),(R u6 (R u4 Z354 4) 6)⟩,Z1852,Z2771,Z3855⟩,⟨⟨(R (R u18 (R (R Z907 u2 2) u17 17) 18) u50 50),(R (R Z7766 u34 34) u98 98),(R (R u18 (R (R Z907 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z907 u2 2) u17 17) 18) u50 50)⟩,(R u48 Z2050 48),Z2992,Z4503⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R u112 Z2269 112),(R Z3206 u128 128),Z7127⟩,⟨Z1505,(R u112 Z2434 112),Z3560,(R (R Z7426 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R Z534 u3 3) u9 9),(R (R Z7686 u21 21) u85 85),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,Z1911,Z2807,Z3881⟩,⟨⟨(R u4 Z999 4),Z7811,(R u4 Z999 4),(R u4 Z999 4)⟩,(R (R Z2131 u73 73) u97 97),Z3029,Z4615⟩,⟨Z1340,Z2314,Z3320,Z7169⟩,⟨(R u96 Z1557 96),(R u113 Z2515 113),Z3665,(R (R (R (R Z7568 u21 21) u34 34) u85 85) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z164 u2 2) u3 3) 4),(R (R Z7635 u21 21) u85 85),(R u4 (R (R Z164 u2 2) u3 3) 4),(R u4 (R (R Z164 u2 2) u3 3) 4)⟩,(R u96 Z1608 96),(R Z2675 u115 115),Z3763⟩,⟨⟨Z660,(R (R Z7733 u34 34) u98 98),Z660,Z660⟩,Z1996,(R Z2888 u128 128),Z4215⟩,⟨(R Z1172 u21 21),Z2212,(R Z3104 u128 128),Z5291⟩,⟨Z1404,(R u48 Z2349 48),Z3427,Z7352⟩⟩,⟨⟨⟨Z310,(R (R Z7654 u21 21) u85 85),Z310,Z310⟩,(R (R Z1789 u3 3) u51 51),(R u113 Z2718 113),Z3822⟩,⟨⟨Z761,(R (R Z7749 u34 34) u98 98),Z761,Z761⟩,Z2020,Z2962,Z4383⟩,⟨(R u96 Z1229 96),Z2235,Z3153,(R (R Z7107 u21 21) u85 85)⟩,⟨(R u96 Z1450 96),Z2401,Z3496,Z7386⟩⟩,⟨⟨⟨(R u74 Z498 74),(R (R Z7674 u21 21) u85 85),(R u74 Z498 74),(R u74 Z498 74)⟩,(R (R Z1870 u68 68) u98 98),Z2781,Z3861⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z7772,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R u112 Z2065 112),Z2996,Z4519⟩,⟨Z1284,(R u112 Z2279 112),Z3211,(R (R Z7133 u34 34) u98 98)⟩,⟨(R Z1516 u85 85),(R u48 Z2462 48),Z3589,(R (R Z7430 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R Z559 u67 67) u73 73),(R (R Z7691 u34 34) u98 98),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,(R (R Z1922 u69 69) u97 97),Z2816,Z4007⟩,⟨⟨(R (R Z1036 u68 68) u82 82),Z7841,(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,Z2136,Z3044,Z4647⟩,⟨Z1362,Z2327,Z3325,(R (R Z7295 u21 21) u85 85)⟩,⟨(R u96 Z1561 96),(R u113 Z2553 113),Z3680,(R (R Z7574 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z201 1) 6),(R (R Z7641 u21 21) u85 85),(R u6 (R u1 Z201 1) 6),(R u6 (R u1 Z201 1) 6)⟩,(R u96 Z1645 96),(R Z2679 u115 115),Z3771⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R (R Z7737 u34 34) u98 98),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,Z2004,(R u113 Z2921 113),Z4239⟩,⟨Z1192,Z2223,Z3121,(R (R Z7056 u21 21) u85 85)⟩,⟨Z1409,(R u48 Z2362 48),Z3434,(R (R Z7358 u34 34) u98 98)⟩⟩,⟨⟨⟨(R Z326 u3 3),(R (R Z7658 u21 21) u85 85),(R Z326 u3 3),(R Z326 u3 3)⟩,(R (R (R Z1814 u67 67) u97 97) u115 115),Z2734,Z3830⟩,⟨⟨Z767,(R (R Z7754 u34 34) u98 98),Z767,Z767⟩,Z2026,(R (R Z2971 u50 50) u57 57),Z4403⟩,⟨(R u96 Z1238 96),Z2239,Z3163,(R (R Z7113 u21 21) u85 85)⟩,⟨(R u96 Z1458 96),(R u48 Z2410 48),Z3503,Z7394⟩⟩,⟨⟨⟨(R u74 (R u66 Z502 66) 74),(R (R Z7678 u21 21) u85 85),(R u74 (R u66 Z502 66) 74),(R u74 (R u66 Z502 66) 74)⟩,Z1887,Z2785,Z3869⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z7785,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,(R u112 Z2073 112),Z3005,Z4543⟩,⟨(R (R Z1306 u73 73) u81 81),(R u112 Z2286 112),Z3251,Z7147⟩,⟨(R u32 Z1530 32),(R u112 Z2474 112),Z3617,(R (R Z7444 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R Z564 u67 67) u73 73),(R (R Z7695 u34 34) u98 98),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,(R Z1945 u34 34),Z2833,Z4047⟩,⟨⟨Z1095,Z7846,Z1095,Z1095⟩,(R u74 Z2166 74),(R Z3050 u115 115),Z4687⟩,⟨Z1376,Z2332,Z3333,(R (R (R (R Z7333 u21 21) u34 34) u85 85) u98 98)⟩,⟨(R u32 Z1577 32),(R (R Z2649 u50 50) u51 51),Z3703,(R (R Z7578 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z250 6),(R (R (R (R Z7645 u21 21) u34 34) u85 85) u98 98),(R u6 Z250 6),(R u6 Z250 6)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R u49 Z2687 49),Z3794⟩,⟨⟨(R u74 Z703 74),(R (R Z7741 u34 34) u98 98),(R u74 Z703 74),(R u74 Z703 74)⟩,Z2010,(R u113 Z2930 113),Z4271⟩,⟨(R Z1197 u85 85),Z2227,(R Z3131 u57 57),Z7064⟩,⟨(R u32 Z1414 32),(R u112 Z2377 112),Z3446,Z7362⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z7662 u21 21) u85 85),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R u4 Z1825 4),Z2750,Z3850⟩,⟨⟨(R Z773 u80 80),(R (R Z7759 u34 34) u98 98),(R Z773 u80 80),(R Z773 u80 80)⟩,(R u48 Z2035 48),Z2987,Z4419⟩,⟨(R u96 Z1245 96),(R u48 Z2248 48),Z3193,(R (R Z7117 u21 21) u85 85)⟩,⟨Z1498,(R u112 Z2430 112),Z3540,(R (R Z7411 u21 21) u85 85)⟩⟩,⟨⟨⟨Z512,(R (R Z7682 u21 21) u85 85),Z512,Z512⟩,Z1896,Z2790,Z3874⟩,⟨⟨Z989,Z7794,Z989,Z989⟩,(R (R Z2108 u9 9) u57 57),(R (R Z3021 u51 51) u57 57),Z4575⟩,⟨(R u18 Z1316 18),Z2302,(R Z3261 u128 128),Z7162⟩,⟨(R u96 Z1547 96),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3649,(R (R Z7450 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R Z616 u68 68) u80 80),Z7708,(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,(R (R Z1973 u70 70) u98 98),(R Z2838 u115 115),Z4119⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u85 85),Z7850,(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,(R u74 Z2178 74),(R Z3075 u64 64),Z4711⟩,⟨Z1390,Z2339,Z3357,(R (R Z7338 u21 21) u85 85)⟩,⟨(R u96 Z1600 96),Z2665,Z3710,(R (R Z7592 u34 34) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u4 Z160 4),Z7628,(R u4 Z160 4),(R u4 Z160 4)⟩,(R u96 Z1605 96),Z2672,Z3758⟩,⟨⟨(R Z644 u9 9),Z7729,(R Z644 u9 9),(R Z644 u9 9)⟩,Z1989,Z2867,Z4199⟩,⟨Z1155,Z2205,(R Z3099 u128 128),Z4731⟩,⟨Z1401,Z2345,Z3384,Z7345⟩⟩,⟨⟨⟨Z300,(R (R (R (R Z7650 u21 21) u34 34) u85 85) u98 98),Z300,Z300⟩,Z1770,(R u113 Z2708 113),Z3817⟩,⟨⟨Z735,(R (R Z7746 u34 34) u98 98),Z735,Z735⟩,Z2017,(R u113 Z2939 113),Z4363⟩,⟨(R u32 Z1210 32),Z2232,Z3146,Z7079⟩,⟨(R u96 Z1444 96),(R u112 Z2388 112),Z3489,Z7374⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u80 80),(R (R Z7669 u21 21) u85 85),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,(R (R Z1866 u68 68) u98 98),Z2774,Z3856⟩,⟨⟨(R (R u18 (R (R Z908 u2 2) u17 17) 18) u50 50),(R (R Z7767 u34 34) u98 98),(R (R u18 (R (R Z908 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z908 u2 2) u17 17) 18) u50 50)⟩,(R u112 Z2058 112),Z2993,Z4507⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R u112 Z2273 112),(R Z3207 u128 128),(R (R Z7128 u34 34) u98 98)⟩,⟨Z1508,(R u112 Z2435 112),Z3561,(R (R Z7427 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z7687 u21 21) u85 85),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R Z1918 u97 97),(R Z2809 u51 51),Z3983⟩,⟨⟨(R u18 (R u4 Z1005 4) 18),Z7814,(R u18 (R u4 Z1005 4) 18),(R u18 (R u4 Z1005 4) 18)⟩,(R (R Z2133 u73 73) u97 97),Z3031,Z4619⟩,⟨(R u74 Z1343 74),Z2315,Z3321,Z7170⟩,⟨(R u96 Z1558 96),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z3668,(R (R Z7570 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z165 u2 2) u3 3) 4),(R (R Z7637 u21 21) u85 85),(R u4 (R (R Z165 u2 2) u3 3) 4),(R u4 (R (R Z165 u2 2) u3 3) 4)⟩,(R (R u32 (R Z1642 u16 16) 32) u64 64),(R Z2676 u115 115),Z3765⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R (R Z7734 u34 34) u98 98),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,Z1999,(R Z2890 u128 128),Z4219⟩,⟨Z1180,Z2217,Z3105,Z5662⟩,⟨Z1406,(R u48 Z2359 48),Z3428,(R (R Z7353 u34 34) u98 98)⟩⟩,⟨⟨⟨(R Z321 u3 3),(R (R Z7655 u21 21) u85 85),(R Z321 u3 3),(R Z321 u3 3)⟩,(R (R Z1791 u3 3) u51 51),(R u113 Z2719 113),Z3823⟩,⟨⟨Z763,(R (R Z7750 u34 34) u98 98),Z763,Z763⟩,Z2021,Z2965,Z4387⟩,⟨(R u96 Z1232 96),Z2236,Z3156,(R (R (R (R Z7108 u21 21) u34 34) u85 85) u98 98)⟩,⟨(R u96 Z1452 96),(R u48 Z2403 48),Z3498,Z7387⟩⟩,⟨⟨⟨(R u74 (R u66 Z499 66) 74),(R (R Z7675 u21 21) u85 85),(R u74 (R u66 Z499 66) 74),(R u74 (R u66 Z499 66) 74)⟩,Z1871,Z2782,Z3863⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z7774,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,(R u112 Z2067 112),Z2997,Z4527⟩,⟨(R (R Z1301 u73 73) u81 81),(R u112 Z2280 112),Z3222,(R (R Z7134 u34 34) u98 98)⟩,⟨(R Z1517 u85 85),(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3613,(R (R Z7431 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R Z560 u67 67) u73 73),(R (R Z7692 u34 34) u98 98),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,(R (R Z1923 u69 69) u97 97),Z2817,Z4023⟩,⟨⟨(R (R Z1038 u68 68) u82 82),Z7842,(R (R Z1038 u68 68) u82 82),(R (R Z1038 u68 68) u82 82)⟩,(R Z2157 u34 34),(R Z3046 u115 115),Z4659⟩,⟨Z1371,Z2328,Z3326,(R (R Z7320 u21 21) u85 85)⟩,⟨(R u32 Z1574 32),(R (R Z2574 u82 82) u98 98),Z3682,(R (R Z7575 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),(R (R Z7642 u21 21) u85 85),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u96 Z1648 96),Z2681,Z3773⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R (R Z7738 u34 34) u98 98),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,Z2006,(R u113 Z2924 113),Z4243⟩,⟨Z1193,Z2224,(R Z3126 u57 57),Z7057⟩,⟨Z1410,(R u48 Z2364 48),Z3436,(R (R Z7359 u34 34) u98 98)⟩⟩,⟨⟨⟨Z336,(R (R Z7659 u21 21) u85 85),Z336,Z336⟩,(R (R (R Z1815 u67 67) u97 97) u115 115),Z2738,Z3842⟩,⟨⟨Z768,(R (R Z7755 u34 34) u98 98),Z768,Z768⟩,Z2027,Z2978,Z4407⟩,⟨(R u96 Z1241 96),Z2240,(R Z3181 u64 64),(R (R Z7114 u21 21) u85 85)⟩,⟨Z1466,(R u48 Z2411 48),Z3505,Z7395⟩⟩,⟨⟨⟨(R u74 (R u66 Z503 66) 74),(R (R Z7679 u21 21) u85 85),(R u74 (R u66 Z503 66) 74),(R u74 (R u66 Z503 66) 74)⟩,Z1891,Z2786,Z3870⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z7789,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,(R u112 Z2074 112),Z3006,Z4551⟩,⟨Z1307,(R u112 Z2287 112),(R Z3258 u128 128),Z7151⟩,⟨(R u32 Z1532 32),(R u112 Z2477 112),Z3642,(R (R Z7446 u34 34) u98 98)⟩⟩,⟨⟨⟨Z565,(R (R Z7696 u34 34) u98 98),Z565,Z565⟩,Z1953,(R Z2834 u115 115),Z4067⟩,⟨⟨(R u18 (R u6 Z1107 6) 18),Z7847,(R u18 (R u6 Z1107 6) 18),(R u18 (R u6 Z1107 6) 18)⟩,Z2168,(R Z3051 u115 115),Z4691⟩,⟨Z1380,Z2333,Z3335,(R (R Z7334 u21 21) u85 85)⟩,⟨(R u32 Z1579 32),(R (R Z2650 u50 50) u51 51),Z3704,(R (R Z7588 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),(R (R (R (R Z7646 u21 21) u34 34) u85 85) u98 98),(R u6 Z261 6),(R u6 Z261 6)⟩,(R u49 (R u1 Z1675 1) 49),(R u49 Z2692 49),Z3799⟩,⟨⟨(R u74 Z704 74),(R (R Z7742 u34 34) u98 98),(R u74 Z704 74),(R u74 Z704 74)⟩,Z2013,(R u113 Z2933 113),Z4315⟩,⟨(R Z1198 u85 85),Z2228,Z3134,Z7065⟩,⟨(R u32 Z1424 32),(R u112 Z2378 112),Z3447,Z7364⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z7663 u21 21) u85 85),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R u4 Z1827 4),Z2754,Z3852⟩,⟨⟨(R Z774 u80 80),(R (R Z7761 u34 34) u98 98),(R Z774 u80 80),(R Z774 u80 80)⟩,(R u48 Z2041 48),Z2988,Z4467⟩,⟨(R u96 Z1247 96),(R u48 Z2249 48),Z3202,Z7122⟩,⟨Z1499,(R u112 Z2431 112),Z3553,(R (R Z7423 u21 21) u85 85)⟩⟩,⟨⟨⟨Z518,(R (R Z7683 u21 21) u85 85),Z518,Z518⟩,Z1897,Z2795,Z3875⟩,⟨⟨(R u18 Z990 18),Z7805,(R u18 Z990 18),(R u18 Z990 18)⟩,(R (R Z2109 u9 9) u57 57),(R (R Z3023 u51 51) u57 57),Z4579⟩,⟨(R u74 Z1336 74),Z2308,(R Z3262 u128 128),Z7166⟩,⟨(R u96 Z1548 96),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z3651,(R (R Z7452 u34 34) u98 98)⟩⟩,⟨⟨⟨Z618,Z7710,Z618,Z618⟩,(R (R Z1975 u70 70) u98 98),(R Z2839 u115 115),Z4135⟩,⟨⟨(R (R (R Z1144 u70 70) u82 82) u85 85),Z7851,(R (R (R Z1144 u70 70) u82 82) u85 85),(R (R (R Z1144 u70 70) u82 82) u85 85)⟩,(R Z2183 u98 98),Z3080,Z4715⟩,⟨Z1394,Z2340,Z3359,(R (R Z7339 u21 21) u85 85)⟩,⟨(R u96 Z1601 96),Z2666,Z3716,(R (R Z7593 u34 34) u98 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18691 ok18691)
