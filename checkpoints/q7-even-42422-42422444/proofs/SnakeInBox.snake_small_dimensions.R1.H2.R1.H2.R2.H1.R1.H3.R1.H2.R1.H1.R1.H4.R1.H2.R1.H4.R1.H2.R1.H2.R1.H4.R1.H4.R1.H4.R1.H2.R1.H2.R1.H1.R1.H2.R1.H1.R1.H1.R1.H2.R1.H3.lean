import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s16104 : Store4 := (node (node (node (node (node (lf 1171593) (lf 8389107771) (lf 8523751471) (lf 7600878309163263246382)) (node (lf 679959) (lf 119310502109321) (lf 2105599) (lf 88520082333708)) (node (lf 34636696838159) (lf 1744981) (lf 3457357) (lf 2105386)) (node (lf 8707709976289488437388) (lf 14832853197) (lf 9372026936926361485336) (lf 127556503519300))) (node (node (lf 13490266249) (lf 4228243487) (lf 1135043461982617780) (lf 9372062981116543303732)) (node (lf 13745439023113) (lf 42336231399437) (lf 3457297) (lf 10805673996)) (node (lf 1319057) (lf 9003002018649834406084) (lf 3457393) (lf 2105590)) (node (lf 11879686313) (lf 14967038111) (lf 9371909845535072895004) (lf 11879686313))) (node (node (lf 112160656195725) (lf 1564833) (lf 9445854497302812229816) (lf 8043735281518988918842)) (node (lf 3959676955) (lf 8707854109071898132676) (lf 3424553) (lf 17248190484)) (node (lf 97318121824421) (lf 14564384981) (lf 3441021) (lf 141303620632692)) (node (lf 1098981675520925844) (lf 2105561) (lf 8043618172535514284062) (lf 1098981675520925844))) (node (node (lf 13892968591) (lf 178126521466949) (lf 114852675792889672658288700) (lf 9372081008709192351820)) (node (lf 51129237069837) (lf 7583965257) (lf 3473729) (lf 1157532866709061658)) (node (lf 24741897609229) (lf 138003676356763) (lf 9371864802941729341456) (lf 11141333018)) (node (lf 12416622745) (lf 2056395) (lf 9371765736944066543656) (lf 12416622745)))) (node (node (node (lf 1630351) (lf 8389107757) (lf 13577380161132188794928) (lf 9298086850338686091310)) (node (lf 46731190542357) (lf 8560262142083443769480) (lf 3187075) (lf 1157502079175065608)) (node (lf 105014032031887) (lf 102762974726248130400632852) (lf 3539291) (lf 141303619682346)) (node (lf 104465417232550) (lf 14832738461) (lf 6862900449926877265948) (lf 16510402726))) (node (node (lf 900812294652559497) (lf 12819325087) (lf 140204444672183) (lf 9371864823832450269238)) (node (lf 119307280490633) (lf 100344827939109294114897932) (lf 3424537) (lf 141296773808142)) (node (lf 99517413531813) (lf 135804653068499) (lf 3375481) (lf 1157554859760517188)) (node (lf 16174686353) (lf 761937) (lf 9371927859933582409756) (lf 16174686353))) (node (node (lf 1171471) (lf 1548449) (lf 69827377979451) (lf 9371927876426256826426)) (node (lf 102815008792731) (lf 52232104534031) (lf 3195179) (lf 141297579147286)) (node (lf 128105521160359) (lf 14564368537) (lf 3359103) (lf 137455463571578)) (node (lf 104465954168998) (lf 9445732885817342951584) (lf 8043699237328807100446) (lf 104465954168998))) (node (node (lf 82208726765350394861289480) (lf 14228750533) (lf 9445872513900345131196) (lf 9372062995410194464846)) (node (lf 86322065875085) (lf 14027432137) (lf 3178821) (lf 141302814769188)) (node (lf 90673421238059478307651596) (lf 9224371956933029675210) (lf 9372062961325334003728) (lf 115459727441956)) (node (lf 16711622809) (lf 68727060930605) (lf 9372062974519473537064) (lf 16711622809)))) (node (node (node (lf 22541666230281) (lf 12685058221) (lf 68727597867093) (lf 9371765743541136310324)) (node (lf 117110136348821) (lf 181424653697099) (lf 3482023) (lf 141302814539784)) (node (lf 999903581619609742) (lf 121510330785941) (lf 3440993) (lf 13557309514)) (node (lf 3288702993) (lf 6376054863) (lf 7600842270470639566876) (lf 14094483538))) (node (node (lf 42334217707533) (lf 516153) (lf 1144050661371592886) (lf 9371927874227233570870)) (node (lf 7969822190145161560200) (lf 130305886871749) (lf 3473693) (lf 108862456840206)) (node (lf 12081004709) (lf 5973401685) (lf 3473785) (lf 17248878790)) (node (lf 11363716799950966136852) (lf 1827025) (lf 6862963501421172195358) (lf 11363716799950966136852))) (node (node (lf 43433863667727) (lf 2105529) (lf 17114833147) (lf 9372026963314640552008)) (node (lf 119857371906203) (lf 8191291231262545068174) (lf 3326251) (lf 1318934)) (node (lf 128104447385737) (lf 1794139) (lf 5829873768000938803216) (lf 11141234702)) (node (lf 8120639541) (lf 136904835670185) (lf 8043744273325080887326) (lf 8120639541))) (node (node (lf 97316511015053) (lf 14430101703) (lf 14093889002893577273406) (lf 9372062998708729348180)) (node (lf 8117414157133615890572) (lf 14027399313) (lf 3457353) (lf 17248337962)) (node (lf 130304007577741) (lf 6241869909) (lf 8043492068447412797464) (lf 1622182)) (node (lf 67623924883483) (lf 15906480301) (lf 9371765739143089799212) (lf 67623924883483)))) (node (node (node (lf 11342585993) (lf 4228341815) (lf 139104933028021) (lf 9371873829932193398836)) (node (lf 2080579607) (lf 14698520779) (lf 3293453) (lf 141296639590412)) (node (lf 270353) (lf 119311307415701) (lf 3539297) (lf 2105576)) (node (lf 7583703057) (lf 8523603999) (lf 9371783744745506291740) (lf 2015430))) (node (node (lf 112710479126669) (lf 96718788214909369626001440) (lf 13872528070710125068344) (lf 8043681238323460374586)) (node (lf 50029859676187) (lf 114912724033677) (lf 3178789) (lf 1157554856136638478)) (node (lf 12282355879) (lf 5973385241) (lf 3277179) (lf 1157554860163170378)) (node (lf 103915996881045) (lf 1810641) (lf 8043564129339985739806) (lf 103915996881045))) (node (node (lf 11745239183) (lf 9445588753034933305504) (lf 140204578660539) (lf 9371900864724097204300)) (node (lf 15944730714125) (lf 7583965263) (lf 3391797) (lf 141303082745878)) (node (lf 163830319906859) (lf 121510733373595) (lf 7600842263873569800208) (lf 11006148630)) (node (lf 12416639157) (lf 136355079848104) (lf 9371927861033094037534) (lf 12416639157))) (node (node (lf 7674638256168252850312) (lf 128106595147973) (lf 1056895) (lf 9372026973210245202010)) (node (lf 52228882915351) (lf 120410953392339) (lf 3260747) (lf 17248878758)) (node (lf 130304812884109) (lf 8389369933) (lf 8043618169236979400728) (lf 15839051884)) (node (lf 137451705696443) (lf 139104127393965) (lf 9371873825534146887724) (lf 137451705696443))))) (node (node (node (node (lf 1368201) (lf 4094074909) (lf 7583948847) (lf 9371765740242601426990)) (node (lf 1220629) (lf 128106595131529) (lf 2105597) (lf 17248600097)) (node (lf 52231030431767) (lf 64327135158341) (lf 3490125) (lf 13288874026)) (node (lf 1433647) (lf 16980353243) (lf 9372062965723380514840) (lf 111063963320394))) (node (node (lf 110511187435657) (lf 8523341855) (lf 136355885252788) (lf 8043618185729653817398)) (node (lf 84628054252200188107210772) (lf 59928551661581) (lf 3490065) (lf 17248124940)) (node (lf 1351717) (lf 8117540287063797563540) (lf 3482023) (lf 17249026170)) (node (lf 11879686289) (lf 778333) (lf 8855419025868775440412) (lf 11879686289))) (node (node (lf 112161729937549) (lf 2105535) (lf 9445854496202495295672) (lf 8855419042361449857082)) (node (lf 6107160603) (lf 8117504253868195217548) (lf 3457321) (lf 141302814638100)) (node (lf 101716168335525) (lf 14564384969) (lf 3473789) (lf 1157559260491448428)) (node (lf 9002857885867424645268) (lf 1777825) (lf 9297996769550045495326) (lf 9002857885867424645268))) (node (node (lf 927837191354318991) (lf 117111747322053) (lf 114852675792889672121417788) (lf 9371927887421373104206)) (node (lf 85837127663781805736280084) (lf 5436416017) (lf 3506497) (lf 141302814687258)) (node (lf 59926403964965) (lf 120410684874907) (lf 9371873810140984098832) (lf 13288816666)) (node (lf 16711622837) (lf 16779149514) (lf 8043618178033072422952) (lf 16711622837)))) (node (node (node (lf 1630375) (lf 8389107741) (lf 1153054011597390000) (lf 9371873826633658515502)) (node (lf 99516339658901) (lf 8560262142083443753096) (lf 3350935) (lf 1157503178686709768)) (node (lf 122606218076303) (lf 102762974726248130400518164) (lf 3318163) (lf 13154656324)) (node (lf 104465417232526) (lf 6376087639) (lf 7526983236581629083676) (lf 1622058))) (node (node (lf 1155085) (lf 17114325179) (lf 136905775308983) (lf 9371873831031705026614)) (node (lf 828750302635262088) (lf 114912724082885) (lf 3490073) (lf 91270270795790)) (node (lf 98967590600869) (lf 135804116164807) (lf 3408249) (lf 1157559257807093828)) (node (lf 1482805) (lf 106390194915959185433296928) (lf 9372026939125384740892) (lf 1482805))) (node (node (lf 25840603766799) (lf 2105533) (lf 68727731871803) (lf 9372026955618059157562)) (node (lf 120407194837147) (lf 5302214671) (lf 3244331) (lf 141298250317846)) (node (lf 128104447402121) (lf 16711885001) (lf 3383707) (lf 13288669192)) (node (lf 1107989974287311014) (lf 136905372803273) (lf 9371864810638310735902) (lf 1107989974287311014))) (node (node (lf 82209907429036952849072140) (lf 118211393167559) (lf 9445872513900345000124) (lf 9372081009808703979598)) (node (lf 121506572230797) (lf 16174948557) (lf 3293509) (lf 1157559255659610148)) (node (lf 90673421238059478307602444) (lf 8191345281055680184474) (lf 9372080975723843518480) (lf 1359914)) (node (lf 1531963) (lf 62129722466349) (lf 7600842279266732589100) (lf 1531963)))) (node (node (node (lf 40133852274697) (lf 12685058205) (lf 68727597867061) (lf 8043618184630142189620)) (node (lf 98966516727957) (lf 181425459003467) (lf 3514795) (lf 1157554855733985288)) (node (lf 1318945) (lf 134704470319301) (lf 3473761) (lf 17248632906)) (node (lf 7583703085) (lf 8523604055) (lf 9371765730346996776988) (lf 1900742))) (node (node (lf 42334217805837) (lf 516145) (lf 139654554370230) (lf 9372026953419035902006)) (node (lf 1269787) (lf 112713566560397) (lf 3490077) (lf 141300532887566)) (node (lf 100617059377319) (lf 8120901719) (lf 3506553) (lf 141303083483244)) (node (lf 93091568025198314593222676) (lf 2105567) (lf 7527046288075924013086) (lf 93091568025198314593222676))) (node (node (lf 1215997190170869775) (lf 1450145) (lf 16980599003) (lf 9372062992111659581512)) (node (lf 981886983952629915) (lf 999913480378728590) (lf 3391789) (lf 2105366)) (node (lf 6789194545579406164104) (lf 67626072694811) (lf 6346391609265000529936) (lf 13288718350)) (node (lf 3825541145) (lf 136355549880520) (lf 8855419026968287068190) (lf 3825541145))) (node (node (lf 114908697059469) (lf 117661570236615) (lf 1153061709118423230) (lf 9372026971011221946454)) (node (lf 1302559) (lf 16174948497) (lf 3539273) (lf 141300398866500)) (node (lf 103915460010125) (lf 8389369947) (lf 7527046284777389129752) (lf 13557350474)) (node (lf 138001394393243) (lf 139104396091597) (lf 8043618180232095678508) (lf 138001394393243)))) (node (node (node (lf 13490069641) (lf 4228341807) (lf 136905641074869) (lf 9371909858729212428340)) (node (lf 30238650343447) (lf 119860593524939) (lf 3211535) (lf 91270270779404)) (node (lf 1319071) (lf 134704738771093) (lf 3285391) (lf 17248911468)) (node (lf 11879702701) (lf 14967070935) (lf 7822338307344378200092) (lf 16778838138))) (node (node (lf 112711552868493) (lf 1564861) (lf 136905775554793) (lf 8043699252721969889338)) (node (lf 3959660571) (lf 130306155323533) (lf 3227941) (lf 1157559254183215118)) (node (lf 100067236446375) (lf 8120901705) (lf 3375485) (lf 135253487525962)) (node (lf 134702322458773) (lf 2105565) (lf 8043591150937750011934) (lf 134702322458773))) (node (node (lf 13892722831) (lf 1613893) (lf 16846119099) (lf 9371927886321861476428)) (node (lf 33537051025429) (lf 5436465169) (lf 3424565) (lf 141303619682326)) (node (lf 163831125213227) (lf 138003542139035) (lf 9371756716550672252944) (lf 1359894)) (node (lf 12416639145) (lf 1117024664621220008) (lf 9372026940224896368670) (lf 12416639145))) (node (node (lf 7674638256168252833928) (lf 110514274869385) (lf 1056893) (lf 9372063002007264231514)) (node (lf 34636696870927) (lf 14363033811) (lf 3293515) (lf 141303083221100)) (node (lf 846773498580074636) (lf 6241755165) (lf 7822338305145354944536) (lf 16375922804)) (node (lf 1126004373065261210) (lf 1135039063399170220) (lf 9372026947921477763116) (lf 1126004373065261210))))) (node (node (node (node (lf 1630345) (lf 8389107765) (lf 1040463) (lf 9371864819434403758126)) (node (lf 1946361877) (lf 8560262142083443769540) (lf 2105593) (lf 17248878625)) (node (lf 86441664369572614550798350) (lf 64327135043605) (lf 3391829) (lf 17248600106)) (node (lf 3154468879) (lf 14832804045) (lf 9372080980121890029592) (lf 115462009831506))) (node (node (lf 110512261177481) (lf 12819325111) (lf 1135043461982617780) (lf 9371783759039157452854)) (node (lf 84628054252200188107210760) (lf 100344827939109294114947140) (lf 3522833) (lf 1157554856002420748)) (node (lf 1315079681447624741) (lf 9003002018649834291348) (lf 3506545) (lf 141300533329988)) (node (lf 16174686381) (lf 778329) (lf 9150566931048665137180) (lf 16174686381))) (node (node (lf 112161730035853) (lf 1548473) (lf 2056315) (lf 9150566947541339553850)) (node (lf 50031738740763) (lf 8707854109071898132620) (lf 3522857) (lf 1157554856539291668)) (node (lf 92919941079177) (lf 14564384921) (lf 3506557) (lf 141303754883180)) (node (lf 135802102669479) (lf 2105553) (lf 9371783745845017919518) (lf 135802102669479))) (node (node (lf 1187857) (lf 13691846853) (lf 114852675792886373586534460) (lf 9298239990318203011150)) (node (lf 85837127663781805736280076) (lf 7583965201) (lf 3522881) (lf 1157559254988521498)) (node (lf 59926403964941) (lf 138003407855771) (lf 9371900831738748370960) (lf 11141414948)) (node (lf 12416524441) (lf 1941613) (lf 9371864816135868874792) (lf 12416524441)))) (node (node (node (lf 108862792384648) (lf 12685107381) (lf 9445818463007429755056) (lf 9372026949020989390894)) (node (lf 117108525703317) (lf 1663051) (lf 3416479) (lf 1157506477221642248)) (node (lf 999903581619609754) (lf 119311307530389) (lf 3375457) (lf 1622177)) (node (lf 855780697969049742) (lf 6376087631) (lf 8043492070646436053020) (lf 13289160772))) (node (node (lf 24740957921293) (lf 12819292319) (lf 139654621749462) (lf 9371900852629469298742)) (node (lf 972878685320454292) (lf 114912724082829) (lf 3391773) (lf 141298385403918)) (node (lf 11544101029) (lf 999917878962176198) (lf 3424633) (lf 111063963279434)) (node (lf 64324987297813) (lf 1827037) (lf 9372062967922403770396) (lf 64324987297813))) (node (node (lf 43432789811215) (lf 1515697) (lf 69827243499579) (lf 9372062984415078187066)) (node (lf 120409073885339) (lf 6375989263) (lf 3260715) (lf 17248337942)) (node (lf 97318121808009) (lf 14564270233) (lf 3539327) (lf 11141218316)) (node (lf 3825655833) (lf 136905372803241) (lf 8043708244528061857822) (lf 3825655833))) (node (node (lf 82209907429036952849072136) (lf 13893181639) (lf 9445872513899808129212) (lf 9371927890719907987540)) (node (lf 8117414157133615939732) (lf 14027432081) (lf 3342661) (lf 141303754293284)) (node (lf 97318390243469) (lf 9224371956933029675162) (lf 7526974227183351070744) (lf 13288914986)) (node (lf 34638576050203) (lf 68726792233005) (lf 8855220876281263800364) (lf 34638576050203)))) (node (node (node (lf 40134926082057) (lf 16980091061) (lf 68727329169461) (lf 7822338320538517733428)) (node (lf 116558702772373) (lf 181425459019851) (lf 3547567) (lf 1157559253780561928)) (node (lf 270365) (lf 117112149942421) (lf 3490145) (lf 14094180434)) (node (lf 3288670225) (lf 6376054815) (lf 8043618171436002656284) (lf 15839314028))) (node (node (lf 1206988891270283277) (lf 499761) (lf 13872528070710125068344) (lf 9372062982216054931510)) (node (lf 2080612379) (lf 121509793849485) (lf 3522845) (lf 1157536164438687758)) (node (lf 11745435815) (lf 5973401625) (lf 3187075) (lf 141303620354164)) (node (lf 101716973625493) (lf 1826977) (lf 8043555122140730982430) (lf 101716973625493))) (node (node (lf 1216014783430770703) (lf 2105521) (lf 17114816731) (lf 9372081006510169096264)) (node (lf 119859250954395) (lf 999913480378695822) (lf 3457325) (lf 141300800765974)) (node (lf 8560118009301034123400) (lf 67626072629275) (lf 7526983229984559317008) (lf 11141283860)) (node (lf 8120639529) (lf 136355549880488) (lf 9150566932148176764958) (lf 8120639529))) (node (node (lf 114908697043081) (lf 1646665) (lf 1153061708849987774) (lf 9372062999808240975958)) (node (lf 17044242358287) (lf 1728595) (lf 3162443) (lf 17248600230)) (node (lf 130304812884133) (lf 8389369941) (lf 7600842268271616311320) (lf 14094221394)) (node (lf 138001528610971) (lf 139104396091565) (lf 9371864818334892130348) (lf 138001528610971)))) (node (node (node (lf 11342651529) (lf 8523341883) (lf 138555110105300) (lf 9371927873127721943092)) (node (lf 47830836387863) (lf 1679437) (lf 3408145) (lf 141298385387532)) (node (lf 1319069) (lf 121510330671253) (lf 3408241) (lf 16375881844)) (node (lf 11879702697) (lf 14967070927) (lf 8043699236229295472668) (lf 11879702697))) (node (node (lf 112711552966797) (lf 1564857) (lf 136905775456473) (lf 9371864826031473524794)) (node (lf 6107144219) (lf 130305886822541) (lf 3326245) (lf 1157562552718147598)) (node (lf 1333096279248805896) (lf 5973286937) (lf 3391869) (lf 1157559258746617938)) (node (lf 846777897163456660) (lf 1810593) (lf 8043600158137004769310) (lf 846777897163456660))) (node (node (lf 11745353871) (lf 46734412161093) (lf 1144052860663316666) (lf 9372026965513663807564)) (node (lf 51129237069845) (lf 7583965261) (lf 3408193) (lf 17248993302)) (node (lf 163831125229611) (lf 122610245066907) (lf 9371765723749927010320) (lf 1622038)) (node (lf 12416639129) (lf 2056429) (lf 9372062969021915398174) (lf 12416639129))) (node (node (lf 188437) (lf 128106595147913) (lf 1056889) (lf 9372063014101892137072)) (node (lf 52228882915343) (lf 14631469267) (lf 3342667) (lf 141303620092020)) (node (lf 1062952877965025444) (lf 8389369885) (lf 9371864807339775852568) (lf 2015398)) (node (lf 1126004373065261210) (lf 1040497) (lf 9372062976718496792620) (lf 1126004373065261210))))) (node (node (node (node (lf 1368207) (lf 4094009373) (lf 8523472943) (lf 8855364992568851546158)) (node (lf 29139004497941) (lf 7969930299079227113608) (lf 2105585) (lf 141303619682337)) (node (lf 86441664369572614550765582) (lf 102762089264516544363790356) (lf 3424597) (lf 111061479538730)) (node (lf 4228243471) (lf 16980353229) (lf 6346391615862070296604) (lf 15570878630))) (node (node (lf 110512261243017) (lf 12819325103) (lf 140204444672215) (lf 9371846809433940754486)) (node (lf 84628054252200188107194376) (lf 100344827939109294114947084) (lf 3408153) (lf 1157559254048997388)) (node (lf 160532187676709) (lf 1761367) (lf 3252619) (lf 141302815031364)) (node (lf 11879653521) (lf 778321) (lf 9298140883638609985564) (lf 11879653521))) (node (node (lf 918828892453732493) (lf 1548465) (lf 69827377979483) (lf 9298140900131284402234)) (node (lf 6107389979) (lf 8707854109071898083468) (lf 3162411) (lf 1157559254585868308)) (node (lf 128104447402149) (lf 14564368585) (lf 3539325) (lf 141303754948724)) (node (lf 135802505322663) (lf 1712289) (lf 8043681222930297585694) (lf 135802505322663))) (node (node (lf 9346855575561) (lf 14228717765) (lf 139105067245805) (lf 9372026966613175435342)) (node (lf 85837127663781805736230924) (lf 14027448525) (lf 3547567) (lf 1157562553523453978)) (node (lf 59926403915789) (lf 138003407790235) (lf 9372026932528314974224) (lf 13288898596)) (node (lf 16711622825) (lf 68727060930637) (lf 9372026945722454507560) (lf 16711622825)))) (node (node (node (lf 1122313) (lf 12685107373) (lf 2007157) (lf 9372080992216517935150)) (node (lf 117110136316053) (lf 50033081294923) (lf 3449251) (lf 141300532838408)) (node (lf 8191210140627843104910) (lf 134705007206611) (lf 3408225) (lf 2105542)) (node (lf 3288719377) (lf 6376087583) (lf 9371657643955939688476) (lf 13557612618))) (node (node (lf 42333143965709) (lf 12819226783) (lf 139654621749430) (lf 9371909859828724056118)) (node (lf 972878685320454280) (lf 121509793849541) (lf 3440925) (lf 10805690382)) (node (lf 12080971941) (lf 1108007568621101254) (lf 3449251) (lf 141300801781834)) (node (lf 11363716799950966136868) (lf 1827033) (lf 8043537107742221467678) (lf 11363716799950966136868))) (node (node (lf 43433863553039) (lf 1515681) (lf 1702428837122097210) (lf 9371864833728054919240)) (node (lf 102265185861787) (lf 999913480378728646) (lf 3309867) (lf 17247322134)) (node (lf 101716168319113) (lf 16711884953) (lf 7526956208386795044880) (lf 13288701964)) (node (lf 3825639449) (lf 132506789159081) (lf 8043735266125826129950) (lf 3825639449))) (node (node (lf 82209907429036952849055752) (lf 14430052551) (lf 9445872510601273245884) (lf 9372026969911710318676)) (node (lf 8117414157133615939724) (lf 16174948553) (lf 3424585) (lf 11141390378)) (node (lf 130304007577765) (lf 9224371956933029609626) (lf 8043483061248158040088) (lf 13154697284)) (node (lf 67624193450011) (lf 16175177901) (lf 9371729710346070769708) (lf 67624193450011)))) (node (node (node (lf 10268844169) (lf 16980091053) (lf 139104933028053) (lf 9371864822732938641460)) (node (lf 116560313417877) (lf 120410416455883) (lf 3383707) (lf 1157506477490077708)) (node (lf 270361) (lf 134704470319253) (lf 3514795) (lf 17248698450)) (node (lf 7583703081) (lf 6375989279) (lf 9297996768450533867548) (lf 16376184948))) (node (node (lf 95118293082253) (lf 401441) (lf 1693423836756377656) (lf 9372080996614564446262)) (node (lf 32437673631771) (lf 130305886871693) (lf 3359007) (lf 141302814588942)) (node (lf 12282306727) (lf 8120901717) (lf 3219847) (lf 141304023007354)) (node (lf 134702591025301) (lf 1810649) (lf 7600842271570151194654) (lf 134702591025301))) (node (node (lf 10671497359) (lf 2105505) (lf 17114816699) (lf 9371873843126332932172)) (node (lf 1286173) (lf 5436465229) (lf 3506477) (lf 17248878614)) (node (lf 8560118009301034107016) (lf 104575551798932480008470554) (lf 8043492064049366286352) (lf 13288767508)) (node (lf 8120639513) (lf 131957033337000) (lf 9298140884738121613342) (lf 8120639513))) (node (node (lf 7674638256168252850316) (lf 12101460473106039078920) (lf 2105473) (lf 9372081014206750490710)) (node (lf 34636696870935) (lf 50033618231379) (lf 3195211) (lf 111061815795786)) (node (lf 130303739076749) (lf 6241820701) (lf 9371765728147973521432) (lf 1900710)) (node (lf 104466222637210) (lf 132507057627309) (lf 8855364991469339918380) (lf 104466222637210)))) (node (node (node (lf 13490135177) (lf 4228309023) (lf 138555110105268) (lf 9372026952319524274228)) (node (lf 47832447000599) (lf 59928551710789) (lf 3440913) (lf 88520081621004)) (node (lf 1319065) (lf 134704470204565) (lf 3441009) (lf 17248977012)) (node (lf 16174686383) (lf 14967070879) (lf 9371864809538799108124) (lf 16174686383))) (node (node (lf 94568470151309) (lf 1564849) (lf 136905775456441) (lf 8855364999165921312826)) (node (lf 50031738724379) (lf 130306960629901) (lf 3408169) (lf 10805739540)) (node (lf 10920724719606218129416) (lf 8120901657) (lf 3416479) (lf 141303083761772)) (node (lf 1098981675520925860) (lf 1777873) (lf 9371765731446508404766) (lf 1098981675520925860))) (node (node (lf 13892837519) (lf 178125984563269) (lf 68727732084845) (lf 9372062994310682837068)) (node (lf 33537051025421) (lf 5436448785) (lf 3440961) (lf 10805788698)) (node (lf 1417261) (lf 122610245001371) (lf 8043618164838932889616) (lf 14093533206)) (node (lf 12416622761) (lf 1941707) (lf 9372080983420424912926) (lf 12416622761))) (node (node (lf 221207) (lf 114912455598217) (lf 1056881) (lf 9372081028500401651824)) (node (lf 52231030431771) (lf 14631485651) (lf 3391821) (lf 1318954)) (node (lf 1062952877965025420) (lf 14832853205) (lf 9371900836136794882072) (lf 16778575994)) (node (lf 4094124061) (lf 8523751503) (lf 9372080991117006307372) (lf 4094124061))))))
set_option maxRecDepth 524288 in
private def p16104 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2cc07e8049021e16fa141c481090e18cc241863707d217c43a0827d001e121431a847707820eec12b82510496096c131862d08220cdc1ba84390a561234282830b010602c42bb80890e11040e24184810c6e11dc1d9825704860df410583ab01ca08e408180b3021a16fa13ec0850902121431a84870c66120c31b83c507820eec12b825104fa0fa41f385f10c521d0414187db058e00ac01d803d0aba164c08c819906fa082c399849d091a12b407280e7010613b43eb47418902121431a83c104a2075c3ef842589ee15da141c481090a18d431684830c6e1044141841d0d290a0e24084850c6a18b419b84830c6e104423b84390a621244261852d091e127c243863304fa0f9c31483e90be202141e283bb04aa092c3ee8733058e060414181230e8204fc21281290bc11cce015803b0aba04643d7427d810a1a4c39f827d0e651f7e0ea81d70bc2009c2bb47dd832e06642f080250ab91f6e0428481090e18cc241863704c618a41f3869305061cfa3ebc0b3010a12042428635090e18cc241863708ee0f141e083bb04ae092c041832501da103c2c984390d8e036429683e907ce123c2f88629093e0b1c01d855d03321ebe172806e8f570664204474783320b942044727840a1192384c593007a03c2363c20b06fa189621c84650a56152e29f853c89db0cfc275c0ad0aed12f61e2825704aa00ec03d44b98612152c295447d88fa0982244c4890972049a23ec4ed0f56049a0dec50b09d504963748727024a12f43d78260836314bc2a040858496021412881b1090a120c3a381bd083d02160d88251049611f404284d5881e0702042c08502460f9424084870c66120c31b8477005605dc2f88193041205ac26984d5091a124428e854308ca0ea4204408588fa06c41ef83e5090212142438633090618dc23b83c50776095c12580f10b260df410584650a7a123428e8085083a18943e683fb0c5204a416e85e1032e102223ec1b10902121431a84830c6e184420f84130fae02120d8c3e50902121431a84830c6e11dc04181b1024611f43088131082608140e883f1036618a426d8379091e1504232447d836211f43eb83df0902121431a8487090618dc1e2871f082218b431287cd07f604a4318c3d50e311896242848707a61c6223ec485090606ec20f41b181060f9424084850c6a120c31b847708fa18943088413040a074431883f10c520de42328541091e136c0d846318902121431a84830c6e11f431286110826107c363874088fb0f7c243848509060f141dd8255049605ec1fd82c308fa18ae18f841c88fb1c2423e4625890a120c128824b0c4a10740df462587ba0f7c24184810c6e0eec1d9824b0486023c04885770b2618ac0fe836f0c4a18c405f844b0dcd1c2624084850c6a120c31b825104961c22315c481090a18d419f81d70106045c24186370b260df410580b301c612b424684a7014e003c28784870c6611dc1e2825704aa1f6c1f8862900820b7403c83ab00b6015c31583970b7d1f6e0078487090612041e283c104aa09441fd86c7057a0a2c0ab8627002a17823ebc7d7010600ac1f28481090a18d42438633090618dc09181770be204c40c9820902d6135424884b10e3e1044316808f012215dc2c981170fb30df407347d780560f9424084850c6a121c31984830c6e11dc1e083bb0e8e048c0bb85f107f6064c104816b057a135419284910c5a150c208837508c91d1e24084850c6a120c31b82510496070c30884130e3d1b1e363802b010612042428635090618dc23b85f1041210bc3eb8747083a107c04780910aee164c08b81d7067e0df421c80e70f7214aa3ebc481090a18d4241863704a2092c2078709882606fc30846c78902121431a84830c6e121c1e283bb04aa092c0bd83fb07be0f4c1618263083a18b4208847c8c07180c201862a810b1b1c240824b0776095c07885930dd602142bb46eb8782095c12880ac88fb1c24353848104aa092c375817b02c217c20d0c1a10252054a1c5c47d06660e2c1d547cf85d21f3a1b8c37101cd1f561d982d4821f090c1d9810e8a1b0eac23885490a191f4e26c81b28fa3066c0bf47cf84c60a1a3e6c263070a0b0a206c48708191f2e26e82388f93125428c4371875612b429f850e86630dc419843898a7e134a198c38b066103be08e8389007a03ba198c33105ee0eac183850f0a9714fc2824515892614541d544d786f20fb40b582a909ae140e28b85028a93152c2a4428982aa002c14443d187a2110a3e3c1a1042204a40bd47c5823e13dc1e082588f87039c0d984af0a5e136a380c129042206fa055c11f01551bfe131828a8de31c0437f82588ddf1bbc37882588f8306d40a1812e8f7b024c3de80968f7f07943dec34909ed1e7e14885378f3e056a1a6c11f069a02ba27bc11f015d126e24d853709ed1eee105847b06fa08e407384dd0f7314fc25645238472148429184e08f6f0c5417e47b58a7e14723d9c1bb0261134624384830902183c30683e70c09122e24584d08f63134412f87af891613b20aec2950f3e05723d6c53709351eae24584bc8a6b058c0938535098d1ea603f86d28f4f0c4c20e45358a6a12e23d2c315012d1e8e2428483062e10723d0c4fb05291e7e26784fb8a1613ea3cec29304c213d4274c53509d1149e2428481065610b2265c5270995) (q (ReplayFast.packedGroup 6 0x120c1fd84bd09e21f1c31844f1897a120c24084850cbe19841e2825704aa185c13b84130d4e13bc09786fd028a01ec34a856100ce001c35d44ef8906121c1fd8255049605ea25ec487097a120432e83c50766095412183df0002062c16986050806195a275c4ad0a7e129a25ec4850902197c241866109d6104c25e861689d7120c24383fb00560f94240865d08ee0f141d9825504860f741ef84eb0b3e00dc2b0811903320b9420485250926128c035804903160b4c302804f0cad13ae24084830cc211dc1dd83b30496090c08a837d041611942a284930966039405981fd06de18f405f865a898b124429044bd8906121c1fd817700560f9424084850cbe198432e8477078a095c12a82510496103c20881c30cb2020c048808f0b3e15f408a837d0416039c19f81d7095a1234253851d014e12f42f28197002210242b082d900f2016c32b44bd8902120c33084850cbe104432c8251090e0fec0bb824b081e070c04883c504ae09540d08041084b001c03c428384aa092c0be427d81ae057c1f4802d008e1a9213bc4850906107a092c477086d040e12a825100020552042c487090a120c240847707820eec31b86330c6a09f431382e106760a0c09284250aee045c0eb84bd0be2064c1f484090a3e123c25484ef010a029c2628276810b02140158481084a15dc13e8627078a095c12a800f002601ec2ae40858902121c319827d0c4e0b842428635090618dc25e85f107d211dc0c984090a42124428984e10a3e123c254851d091a134c2568125010a1d0c2098611041210942bb81d7022e0a0c19d8251049605ac09181c30106024405181030b2512f624084870c66121431a827d010a120c31b8255049613ac2098611097a18a41f3873f02fa121c242812907b5131612d8083064912f624084850c6a10942bb81d7022e09f4313833b090e18cc17084bd098a00ac01e803b0b2615740cc8733093a127c250848d091e124425684a909c2144c08180a4898b12f424084850c6a120c31b84eb08261844212857703ae121c319827d0c4e0cec1708085078a0eec12a824b058e060412d8123025209dc2f084f3032e04fc24a84c489d712042428635084a15dc0eb8125090e18cc13e862706760b8404284830c6e11dc1e283bb0e8610e41f385310c52124427884bd04ee13ac12d82c6897b1204212857704fa189c0078013097a1572212c2830902121431a827d0c4e0cec04284830c6e11dc12a824b0c0618b43758083011e02343088593040a074421c84250a56060424681230fa518b61418481090a18d42418637082613b43084603824a0a0c24084870c66121431a8085090618dc1e0825704a2092c2f883e90e7e1d0c2098611011e070c0588151025904960928485090e09f41e944ed811e1baa275c02b0902121c31984850c6a09f4313833b05c211dc0eb84390a5a123c2128117093e164c01b855d033201ba212c02b0902121c31984850c6a09f4313833b090618dc23b86c709da0f9c2ae803b0c5104962078283060212042438633090a18d413e8627067602142418637078a0eec39f83e907ce17c43148425058e00ac01d803d0aba164c27681d503a2178430881290249109624084870c66120c31b8085090a18d413e86270e7e0f9c31483e90be2103c141833b0782095c128831f084a00ac01d803d0aba164c27681d709d5109624084870c661b0c2418637010a1cfc1f485f107820eec12b825504a2092c0c080f10b2613ac0918481090e18cc242863504fa189c19d847703ae021c21c86110a6204a424885e10986065c00a813e850709f41338483090218dc24286350c5a1044243863304fa189c04283c507820eec12882830c520b1c01587db0e860fa42f8803b007a15742c9870903aa075c2f08577003a13da141c3e704ba1ca213ec0850902121431a84870c66120c31b82830c520f9c13e862d082210743a1427d8902121c31982830c520b74241863707ce0de404284850c6a11dc1dd82570496109412d827d0aba0664204851d091a13fc154802b005e164c0788091063e1844209874284fb1204243863304fa003c1e2825704aa01e402c805b0c0516fe09481c2884b09f400783c1078a0a1c24084870c66120c31b82830c520f9c13e800f010a0ecc12b825504a2092c121800904de04443e286d90c5e16fc04e8576850709f40078481078a0f0412b825504a2092c12182830bc210943e7800900f21f142ae80110aed109624084870c660a0c2f0827d001e120c31b83c104a21d041f485f1097a157400884248e83120c2408637090a18d43168411010a1f6c3a14283850602143a087430f5e1f6e242848308391ebe141827d001e0f043d787ce8faf028436c47af810a002c37d474184fa003c0428481090a18d42418637078a0f041dd825704aa09442078411082618b430882630f9e0c9404882c70012002c03c81a1007d0a0e13e800f010a12042428635090e18cc2418637078a0f041dd825107d21d042f884bd0aba0a0c1638287005600f42c987af09da104c308800b03411ebe24084850c6a0ccc137862e89db120c240863704160df4243863305ca066408c84850c6a11dc12b84ec8e13120c240863704160df4243863305ca066408c84850c6a11dc12b8411066e13b621c852b0a5a123424784ad093e1444072806b0756) (ReplayFast.packedGroup 6 0x6c42894105878a0eec1ef82c280b7120424284870cfa0f1412b825505b20b941f586690ad20adc02d8076819b12a429785108117032424284810046061c1ba8083011616b41058105019906c624884a0820b0954128824b04861f142408485040217742d683c5076600040d8866905a20a5c15b80d1020908061e083b304ae094412184f700020442082c3c507760b0c1468485090204142ee82010cd20a5c33d80b9071e1b840718303096a0d5c24a850884030954128824b04861f140d8c481090a121c00b8001003e00742b483db009a1ada082c3b304ae090c08640cd890a0c04241828481171214240808d0116188420a8734819312142408115022e16b42c1808d01161a1c20a86208047061c180848509020f1412b8255057a099c17080c9022e04642c18569004601ea064c48509020b84180826707820944064833905ee160a065c4b70209032617081870562096c1ba808308ee032406680cb07d60eaa065c083030e096c15882e101920c0413381b1090a12041e283b3040219ec06585dd072e0b3c33440cb87820944065809505ef007c27b4201890a12041e283b3071a0e3c33485dd00be0b420d8c37501061214240847707760ecc100867b06d60dbc17a8445060e118c0d885068403121424083b304ae090c1c7810d0bb903361ba8083090a120423b83c107760ecc287848d0a0a14f4183846305ea11141b4867b05ee0cb433a40c9890a12041ba847707820ecc125820b040208242d6864d0bfa03bc06680c90cf617741c783eb07560cc42878675091a141418382f506590fae2408485090e19f41e283b305b20b94334856900b60b42170c301090a120c2088285883a1cd20c3c30104d20164012873508220a140c38724850b121c24283c507820f541e98021050d061e2428481078a0f0412d825d050a194a0abc487090612040c381570cfd02362428483011a022c2104059893a01620abc3eb0bfd016602c8001000a000c241848102ae121c33f83c507660954121818d05aa0b8213bc1bb01260074097405982ae094402c81bb0f7901660128059008213bc13b405989061204243867f078a095c12a807900b2016c170c60f080619aa13bc4830902121c33f83c504ae0954125807b030215ac2ff803107d61a920abc25504a2092c1218157012a025c0dd87c5004a09541258017008213bc170415782ae09da170c1810e36061e2438481030d0a0e12a82510496090c00187c482af0c5c170825504a206ec14183ed001612942128156894b0f041e28287090e12141ed8730802b12141e083c5050e120432985830bd2005434743ed890e12141e283c104aa09440a983ed07aa0a2a1f6c25104aa054c243848507b61be21f3c487090a0f6c24085810bce194400a86908507000c128824303921214240800507820ecc19684310e41061e1f383ed0bf5009624384830902197433084bd004a061c1f482830be9127624284830fb6024420f4425890e12141e283c1050e0f4a170c31f0fb506be1e2825704aa094400c842502a5061e25e871a8297121c242814b07a905ae01284bd0902120c33084870cba095412581810bea0fa438d406d892a1292013c1c9010900960128485090e18c2012c06d0056048c24084850cbe120c33084870cba11dc012864f06760b8401385f50252185c209820503a210e40d7852a804f064c1f4820902d610243da84d2804b01b401581230902120c33084870cba061c00780250ac204640cc82e500de127424684d3004e185c09485f507d208240b540278902061c013857d090a197c2418661082612fa0c3c06d097a1204242865f09061984243865d0782095c12881870826104430b8659025217d41f48693008a0244268418780da00ac09184850902197c24186610782095c12884c30ac213742cf804506fa082c094861703a213c40418087030d13c608a87c289bb095c03684bd0902120c33084870cba0f0412880370bea0fa43a18693026206ec268c0b10d8a1f5c2be44c380da019426181290085130e24384810cba0b940cc811900da00ac09184850cbe120c33084770782095c1288617040a074425f857d0162020c0d984d909b61234247849d09ba12bc035823909861f642cf44c380921214241848104ae03a4046810f0842172c07d86e4897f1214240865f03a2120c330820502460cfc25f81af891a13640d744bf890a120432f81d1051311dc13ec52b0871065e1e283c104aa0944010828880db12f424284810cbe120c33084870cba0eec12b824b09e2185c0368197025209f42fa859f07d203c43a18091082219620cbc4bd04aa092c0bf812c80db1c64279848109e2185c09184850cbe121c1dd82570496103c0dd80f10b3e09f42f283db03aa1204241866104960eec12b80f10b3e082c1be811507820944261856100da003c0088187816215f2036c4870902197417281970906198423b8255048604fc25f84c1091a123c29e849f09be119403682390092061c0c684d08987121c240865d032e121432f8477078a095c12a807b001e008c09f857d09860cfc2488531087109f624084f10c2e1c6425e84830cc2121c32e83c504ae095409481510bea01ec13e856089e7121c242814707a913c624284830356107c24084830cc2121432f84130e32121c24283d5028e1bf225ec485090e))) (q (ReplayFast.packedGroup 6 0x199c02686a8807312042438567046e160408b802b0bce00440ca803907ce03bc247849f00de01a416d80490cce09b415240ef832a00442408485090e19f40eb84c1027900f624384810766095c121826d0012199c3458111009a176a01cc481090e159c2f38195046e160400884850cfa075c19f811700560ecc12b82510486000400280030222176c01c806f093e123c2548027014900e62408487078a0ecc16d82d50ccd00de360801589021214243867d046e16040eb833f0056120c33f82510496020c00a82350416081410485ab0c3e17ec074809101de00dc012856705be09c40078013002219442f38197034209a40058424802b020c2408485090e19f411b858103ae0cfc01584830cfe11dc12b801507520df41ba83790b5619bc01280e9012200f401c861f0bf6159c20981910326043c2ed8101087109c608b80a700de12a4297849e8203045c2968533091e124c24f84df095601ac11c81010145064e2418481090e19fc242867d0122187c20985810782002400087cf0ca212740098694802b120424284870cfa08dc2c081d7067e11dc00a8007086e020c2408485090e19f411b858103ae0cfc08b802b090619fc1d9825704a2090c2958533091a124c25684ab0192028c2d580e9021a176c013c09b004d021633780910c3d0146243848107820ecc1288243065e072c339809f010900560418481090a121c33e82370b020cfc08b802b08ee0f141e083bb0766095c12181110bb60ac40288193013a19cc13782d1065a199c3d1801504e20be418a86790582009414781050e721ad41b88157009a16ac01b856684e308dc2418481090e19fc242867d0cde025420880e90dca03d435d40158106120424284870cfa08dc2c081d7067e045c01584830cfe11dc1f28023002a003c138866e8327020c2408485090e19f411b858103ae0cfc08b802b090619fc23b83bb07661b5405182dd094e103c24684ad0a7a032423085ab088a03a41b786c906aa19e2028c481090e0ecc12182570222176c04184850cfa08dc2c081d7067e045c241867f08ee0a6c15980510ce6027435480a305ba129c254840f091a123c0c984df0b5603a401e80390d9217ec2b380fb032208e2028c481090e0ecc12182570222176c04184850cfa08dc2c081d7067e11dc1e0826f065a0bd4028840f062e10d425c866e80a30ecc2408487046e160412182570222176c137829b056e0f143ea805084e3029c09284a708260b62028c4830902121c33f82550486199c1f0818b0c1a014435d86b908be1af2137c48709020f1412b825504e20014137866700f219442b38013009a1a2a14dc481090e0ecc12182570222176c11b8581090a0954128805905ba027433982e105360b5c002800b04de0f9c1e9815485c30f141d9827105a90b760418481090a121c33e82370b02075c19f81170056120c33f86db0146104420984a70cde0b6630f848d012212b406485aa85af120424383b30486095c08885db090619fc242867d07820cb417c83630cde104437286bb01ea1b6a158c481090e0ecc12182570222176c241867f090a19f41e283c1071e0e5c1ca86790cce19cc138832d05a20be41b182970cde016420886e501fa1aea152c481090e0f1412a825700f2159c1e083b305b60b8c16f86670ca2009416882b3050d0a162418481090e19fc242867d0822104c337808f0c3d08de12a82510496090c3e2802b090e1204241867f090a19f41e0825704a202b4041801d003e080400b80010bce0f6c2ed856703aa1a1436b86b7032a040407a87bb0dc603a42d541af86da1114230419388ee0f141dd84ad0a7a0324232802b030f0f94163412583ae10d405385330207145c2554023890e12141e283c100460a1c1e9873080471cc4243848507a600542428481078a0f041dd83b3004619c43e78315004a0f741ef82cf06d219a433d828f0e5d016e003818880470054243848108ee0f141e0825704aa094402d8023097a0af43e7807b0cde159417281990812147c247852d030e04940eb8102830f12041e08251067e040e27b857e8047096c0118487090a120c1e283bb0766095c12a829d07f609a418a83dd07be0b3c1ea8369020a040c246851d0d06061c03d87c70326104c39a4193890e120423b855b0f56187a0c3c3790106120423b83c1076600ac1548501092212c42a1808b01920cb430d80910b41032610580e680b7005412d8487090a120c1e283c107760ecc12b825501921f3c18a802507f60de41ee83df059e0f541b4810502061234287851d00b601ec0bb81ae80b70ccc243848108ee016c1c883ab023208dc204856680b7198c2b1811900b5040e0828379090211dc27f853d0116040c15482a500560a3c3e38618820b121c24082dd05ae199a081c487090219e430e82dd0f8e00ac15440c9864e121c2408477078a0eec1d9825704aa19bc13482b1057a01ec2b2811905ca066420485210922144c02d866d05f60f741b4408b88261c9a02dc3730715008e24284830c56109438c4015802a104418087db0e3d00861e9802107a90056011818706ea0c04243848509020f141e0867d0192022c2c18339012a016c082802b056e00f401c80e90bfa15a40c982850002001c143801507a6040a142c485090211dc1e283b304ae043c16885dd0cd20e5c02683ab00d6) (q (ReplayFast.packedGroup 6 0x90c1d98257021a02642ed405f80fe009a02ec20b06fa11dc1dd83b3081e013c0d740278902121c00a82550496009c02e817b0bf501762418481090e19fc1be811500ba12342568251004e11dc242867d0a7a017c1f2808b0c3e092c1058465081e070c04180c9002a0f1412b8255005a159c03b800100f5017e00a86990db2120424380150496095401381810bf6059c365402780ba123429e84ff095a120c24084870cfe082c1be84850cfa11dc1e283c107760ecc02f806502020f942328463081e1044337810f004a0f7c013832504b609ec1678105055200bc00d8566804f11142418481090e19fc105837d022a0eec1d9824b0486020c07181f90166192c1b78026821f121c24084830cfe121433e820b00ba123429e837d08ee04041f28465082219bc2318445081e0194256811507820eec125824304c60c9404181f901c6192c0f886ce8203019402e848d0a0a120c24084870cfe0df400a84850cfa0f141e083bb04ae094408082c704b6098c3378411066e0c2c083c083011202b42c04101804a005434c80ed802a121c2408255049600cc0bf85fa80cb0174246853d09061204243867f04160df400a84850cfa11dc1e283bb0ca20194337841108ca0f9413382c7004a09740ab872b084204a407640e7858a055c01240658902121c032808301da039c30f80870dd61602076c487090a0f6c36b40e780be12042438129028a17ec0008481090e00541e2825704aa01dc2b3802d0d39019602f812300ba123426c84ad09061204243867f04160df408a8015090a19f41e2825704aa0324065861f00ca01a62b3800100ed0196243848100ca00b403485fa8197104c0e881b280d304a4276802880bf017424684ad09061204243867f06fa045400a84850cfa0f1412b825500f6159c030866f01ce103c209861f00d2032401685fb0252017c32883e7011e032a02fc0150902121c1e2825504ae01ec2b384830cfe0df408a805d091a12b4073840f090a19f4209861f00d20324017816b00c219bc1e0805f0dfd01a6243848100c219bc1e2825504ae005403d856709fe12b4241867f06fa0f041dd8251010601a405883250b02096c1318025005e0b7c07682a881cf121c240805d091a018433783c504aa095c00a807b0ace14f425684830cfe082c1be847707820944230846507ca039c04180b10b02021c30f806900be0a2c1318025005e03b60ab8689025200442f340698902121c12b82510782020c0588581010e187c1e28255002a01ec2b3865107ce01a4094802d0bf5039e2228481090e0f1412a8257002a01ec2b384830cfe082c1be811507760ecc06480e3005e02cc0b582c704c61944065831f062a0db439e83530cf1032e2408487078a095412b801500f6159c1e0825101621a34009858080c3120424383c504aa095c00a807b0ace14f428284ad090619fc105837d022a121433e84770776104419b846507ca0184064830b005e096c163816a80c3121c24083c104ae0944041808900c101a62408487078a095412b801500f6159c241867f04160df408a83c104a2039c344808300260186058858080bf120424383c504aa095c00a807b0ace017424684ad090619fc105837d022a017c1318025005e1ea4072405f8902121c1e2825504ae005403d856700ba123429e84830cfe0df4242867d08ee0eec1ea8699005a00bc2fd816b02520b1c30f83e5011501762418481090e19fc1058115002a121433e8477078a0f041dd825704aa129c295805d0c3e017c2c0833f03ae0294051800f0106022403d866f0ace004400985e70ca201a409181290bf600b406580610649032e0c8825b04c6009416f84d680d311dc128824b03860186207843880bf1204243805d0c3e121424183c104ae09440568285011e107436d405d894e120424384850cfa01742c0805f0676194412a82510496090c00f87c480bf120424284870cfa0744241867f08260a2202ec1d1022a0cfc04380a2809f121424187a6807314bc254403789be08e2013c44b0cf100562408487046e160400a8037000e1b342408487002a08dc2c0803700ae176c00382510486009a01bc481090a121c1e283b304ae0954128824300f2000c00d801902220f6c2ed80270dad005600a8003000a1bd200ac0390902121c2b382370b02013400a865100261a3a00ac039006e12042438567002a121433e82370b02075c19f8117090619fc23b83bb04ae0944125804f0092001c02f866705b601a4306805d0bb60e5c0308233032217ec0d0861f0826021c21c85ab0a5203b424b80b3019501862408485090e19f411b858103ae0cfc08b802b08ee0182034c481090a121c33e82370b02075c19f8117005611dc0c7806180d6127c247852d086d017e0278007009200e42408487046e16042b3804d006e121433e81d7067e045c01584830cfe11dc1e0805f00c2176c3068221031e04040358069074e0b7c0508025020e1f3c25b866f092e104429484388203120424284870cfa075c19f8117090619fc23b8251093e128424784910a5a138421c82390826082430f81a10bf5013e2408487046e16042b38039009a0f143ea80390902121c2b386670202183402786b28203095412180ef826a0632026c487090212141d9825704aa09441218009001604440aa85db04de0f4c339826d013a) (ReplayFast.packedGroup 6 0x3c6241846881df14bc26040ed84720eac3e484e481cf02043ac40e38472139c27240cd853e097a065c14b0849032638b80810da5005600a8487090618fc2248664818b146c29c40b3890e120c30383e90c1102be165872e815b0954121825104961bc2050c4830902182c3048449088e057204fc5ed07fe17aa04ec69d02ca1bea046c18502b1022e20384030029021608a808903a6029a03bc1a300ed020e1748381079101a624181e308321102032c20b08c501860d6875680bf0c5c17e405d83ae0cfc1d580cd0145009601280518012001c37a404b890e121413c83d2807b0acc02040258766090c0128003000a0f1412a82d5031a00f2012c4830902009432a8257078a0f041d9825504a2090c03c856b00a2002c05781110b0a177c009868b0096063430740518e620f1412a8025090e12141d9824307b60b54077803d89061204335803d0029009602884830902009433540598a2e128a012c4830902005424283c10766095412184030c1e063414181390016161431b842f004901461e283b304da0b52026c19905ca01aa012c32f004900f6201860e804f058c37440258906120433b809f0db9007600e85a90b3203142c7401d803a171405c86488047148c204401d817e02dc2ec401589021214243867d049600541dd8257003a16ac0788083004e01440468581022e008c0078477067e0492011c051004a00542408487003a16ac12583bb04ae03c4241867f090a0f14046804d08420c7c163803d004501362408487003a16ac12580150776095c07880910fb500f624084870b020f1412a8257002a01ec2b3804d0bce0f9c008803c80a3009c38f4025849600541dd82570902121c00e85ab01e2016401386a7078a095403d85670d2a019c01286ba804f092c00a83bb04ae1204243801d0b5603c4241867f090a19f42088413010900961dd80150496095c2408487003a16ac078805900121cd200ec01509061204243867f090a19f41e2825704aa09441258243004e014403d87c50ace160400e8025005e1a2405080110d2e179c02c86a70826187c3e383fb02ae1a9200ec481090a121c33e82550486092c12880510f8a16040eb833f078a095c00a807b0ace0074241867f04160df402e80650822104c337861f00be1f3432883e700261a24030802d010616fc2fd4065878a005400e83bb058a0f942408485090e19f412a82430496094402887c50b02075c19f84830cfe11dc363405d878a005400e83bb058a0f942408485090e19f412a82430496094402887c50b02075c19f84830cfe082c1be8477081e1892028c01d09061204243867f04160df400a84850cfa11dc1e283bb001e0144337805d0b020cfc0eb808b081e01940b582c507ca1892032c3c504aa095c00a8481090e0454241867f06fa082c02f806501ca00bc034408b89061204243867f06fa082c00780510cde017c02e8581090a19f419f81d700c2020c043861f04a2092c0e040658902121c00780510cde01742c084830cfe0df4105805f090a19f419f81d700c2021c30f808304a2092c26a84b3092615142408487090619fc1be820b002a11dc23286a3002a00741dd83c507ca0b14076802480c30454032405d80be00742418481090e19fc105837d022a0054242867d08ee0f141e083bb04ae0954128824b015a0a1404780830c3e038c25784b3091e124c26d85450196119409183e50302039a028c01d09061204243867f04160df4242867d08ee0f041dd83b304ae09441218411066e0144059810d0bb602e433c836f06d6111417a84610a82123c2838107061101462408485090e19f419b84830cfe104400e820b06fa045400a8477078a0f041dd825704a2022c2c080ad0106038c25784b3091e124c28385450616119412d82c3004a016415186a6803b120c24084870cfe082c1be84850cfa0f0412b825100ba02cc028800f00c219bc0458581003a02b2045c337022a075c0448065814e13ac071401d89021214243867d00c219bc19b84830cfe1044028805d0166082c1be811501ae11dc04180e3012a12b400e848d0bce14ac0ea843880c3014402e84870902019433c83630166009c241867f04160df408a801508ee0f141e083bb00c20c8c1908083081e016407182c709660f94249854508c90186243848107820ecc12b8251048600040028111065a176c339809d0b0202b4142831f0e690146243848100c20144337406189021214243867d04aa090c12582510f8a16040eb833f090619fc23b841100c2123413e40518902121c12a82430496094401387c50b020f1412b801500f6159c02e80650cf20d8c1e083b30116032400885e7009a0cb40288673013a176a064c481090e0f1412a8257002a01ec2b383c10d1200f401787cf02d5022e240848704aa090c12582510f8a16041e28257002a01ec2b3865107ce004c026868e80cb0d4402e80d701aa0f8403240518766090c12b8111090e121424083c1040200240038581065a10b402840658496090c0fc402387ca008a02ec48709020ecc12b8243021a176c02e8679017201941f086e680cb120c24084870cfe092c1218445089607ec325405d89061204243867f04160df408a801508ee0f141e083bb04ae094402f80650b0202b4041828501c61b94259805909261514232805d030d01960138481090e)))) (q (q (ReplayFast.packedGroup 6 0x31c012402b804a046c08e802b017a1622015c0c3004b02ec1e38253006e047c05d8579004a191419f81d700de04742ca81210abe046c2e0811304920ef4129819905ca00ac144810500ba0134101820701b6037c30985f304e2004413685e280bb046c2e0811d0446114400e404d80ba0b940cc80ed030e037407080590206013407a80a280bb066402e402b83320cfc0eb820b0056017607f80fd01f2061c02c8103051d00ae105837d05ca066419f81d701da063c07d80f700da013406c805c804b01bc05d811f0af204742ca81210abe046c2e080250786044c12483bd052a00ac0e981cd039e178c311861304c2029c321801d05ca0e64042813901960a2431c837d067a022a042c11f0af204742ca811b0b82044c207841b08321904144837706720632037c0bb078e094c23f8037827a190a015c0bb043e0a540ca811f0af204742ca81210abe046c2e080250786093c0898249077a094c0c387cb006e016408180130a9603bc31c80890bc600440428641034204e4092828907960df4032813f0c86048c17283e900de17cc0158180811302ec10f8295032a04842af802504c202241728642843f046c2e0811d0446087c00e80a70c450a5608e80bb0b2a046c2e08249077a080c1058613052a0a22044c11f0af204742ca81210abe046c2e083c30226061c3e581030a96004c31c80cb034219041bb8339011203b407c80a28027040c02c833d00250686207841705120df40d041958242157c0ca81990bc60984321429b8786046c0e981cf0b5e16ec20d80ca852f153408c410f876a0904213810e843b046c08e8219043a16f4053801c852b106409c4069814e0f0c034845d0e91029e1da82410852043a009c01305c6029c06c806e817702ec08d811d018303042c64025876a0904222810700490a3e02680d901450a2e2d280b70ba909f605b837d0bad09be08d811d023e15c405b856e84c30f1c12983cd0819009608d811d003a0ef41248445020a0964012811b0b82047405a859484b3046c08e844d0892013a012c11b023a111c01285c2816307840478349016101ee0d1807a84ab0d24190425186c60bfa125c14707ad090e1e383bd0582085e090811d0081016e090811b04a6090402d8062833b14dc149417582ee04c20aac1d9025d04ce0ed819d026605520b7c17502de00820b6c16d02e600820f8c2cb0f1d079e1c181048387051c0f1812e81070e6c041418d831a06820a8c13103be04b20a7c14f025d04de0968211025d04d60a3812c81070d0c041405585960a5424d8054822b08a408840eb828e0f62072c3210f660c8a066c1f9019d032e0f38114817f0df42a587b90712065c07281f102d102e610b83f9020902ce1f7813c815f0af413240ad808a01040d180788143025c04a81e109ed005600a80ea813f00540e14083802a020a04ec0150791008612c801580420f8400a404f8512175a012c0b90b2d005604f871b0e46013c22f80250496090c0fc848509021c842168487090a0ff4202870f0e32098400a404f890a1204027842d0e41013e390871f090a1204217824304a2072400583c107660cb402780cb0e61022e1cc82230a19014622d80ce809716742e480b70c75010e1b280d0804f161c2da80bf0b6100860568027008600240508043004e00840af871302b2133c0de86f9013e1bec243848507a6012c13a80cd0de5010e37a80278496095404f802102fa002c27987308043027c1e283b301160144010800b05a2009c09684f3026a1adc39f80af030a02ca013c0210016022c243848509020f041d9802707aa04dc021842f065d010e24284810862027c13e40218086022c243848504de0084013404380a20954045809f078a0eec128812d02a2001403c815500960b04021809c82a304b414581510e610a2e028800c84df121c242825504a2009c0a983d481170954121826f000e06241378009078a0ecc167808a8513191c05b85a6850b0d540f8815c84df0f141d9825504860b4c137428381d20112013c09f004e1cfa13ec74502c61bb213dc4470b8909be0c5808a84db04a40be420184020a4204fc09f04aa090c02d818a84c309ac1e9418d8a960632064c7a1099d027e390809f0a4e032212fc29706d102860c286ac813f1bd404f83c507660f7c16783dd000e1c143598737015e0614050409f87be1cba045c4870902022c04f85ee8117022c24384810bee10042fc425d868e0d04139425786ca0bfa11cc1a5027901de17680768403080427e4237861e0bf211ac35105fa08ce180826084430d9417e420980e200fa075c0d1023a03ac1e4420581021d72100c48b02b10756040875a838707cc0e141d185da01e20e1c1f504b106ce0dc8130835f03a406a411781d2025a02ec11700b9021619c808480cb11ec0324115890a0f42072c11501c9046623c847080df0464037406b823201aa0d6c47f0811029e08b80a68147045c05140a5822e02920d0c47b08c1065e23d84628327142c24c418f8a320eaa0c6c50f0755061e271823882d7138411c4077824201da026c1190099059e23f874682af0d1c3e7414b83be06820a2c1df0e0101ee090807a80f3048403c41118236044209ec487081502c608f80b08273120c2374125890a110a087c48108e904362428440820f12042394105890611b2080c48308d5) (q (ReplayFast.packedGroup 6 0x834113802080d701ac04a4099865e0bea045c00f04cd021e15e8268810706a409e407b83c202aa027c315009d016e189804e801f003c070404f801e020a025c00f01b10126007808a808f003c0274033801e05b2018c00f02dd00be007809e805b003c04e4021801e008200ac03b00f5003e0258049001e016c35f400f801e026c077400f823a0ef41e3800f05861c2c09080f1007d003e385800f07c200b4090811d002a011c350402d8da200540178031013200b2018c2a10e2100be018802e805b047408f856d0242047c2b9802d0a9d00c6090811b023a00c42c5802d0aa900c6090811b023a00cc0188550805f048408d811d0b66161c017855280d30a84149404b80fa1b42007c249048207e4385804b01de003c1a8811d023e026c03487110d42025415083010f39012e385804b0e3a09241e1824f077a070419286bf060a021c077809b00d21c4415086a08097012c368811d023e01f435f83170129026e08d811d01360342043c11d023e18542cd80870af503361b180d081370d8c1b3804a80d3048408e806901c6010202dc11d023e0c5404a404b8096046c08e824904820332025c3b50095005600a800b0e1901460a3813a802b093c124825304821bbc07a805102ee0ed41e38015059e016c0af872d013603dc355825304820624090811d01f216442ac802f0d3501461da83c7002a0b3c02d825302be048408e824902fe010414e80510e5a026e01b86b080a303b438340498e2a02043684015802a00243574015876a01241278249077a09040e48015020e07e4219800f06560da200ac049049e09040e4809b06560ed408d811d04920ef412983dd02fe0054028836a813710cc22b8455001d012612083b501f20f1c02482d304a60624127811b023e072c07d85750b6e180404d86d081f3093c1248253048203e207dc2cb0e7503e60c286ee81ef0b2c35840c98192056207ac0f504a6092410b817a81eb03c4129824902f605f415e870a81e3038c124825307e205fa077c6d100fe1b7a071c25b01c605dc12183c3076a046c12483c704820a641f080ee81c703c4124825302fa0adc07140f184b60f1c1de828d07e20b0200ac3c3076a046c12483c70482003c00a81f681df003c00a81fc81db1ac401b870281c71bdc005872c81c30c6418e809c81bf0a843ce40dd81e2079c11b810481b70534096408381060bea06cc37f06820e6c04e40838106099a069c22903f1032e0fc822901a1020e134808305f9031e0dd812e818703a4042402b85de00aa060c0e9019d02fe0f081be817b0bbc11c40bb8876107205cc3df027902de0bb87b28167069c03c404b84820ef412481fb0095029e21d842281170aec04540a5847e05f2051c3af0221022e15f809c811303a404a405980b206fa042c03f03a20112037c21102f901ae0f0834509ed01a608e8121007d0166109821100b2091c109821100f200fa032c45f089d017616080ac80b30114176803e809f0ab415a809c80970db4007403989ee0d341a282728057067c0594011841e0042013c1db02a9009618f8266804705940ac401d870e02e2009c1770259004622d81f8801f017400780c7001e017405e805d001e046c08e80c30b11003e08e800f0b2a017408d80c0801f017401283e50236022413780b7004600ac00e823103de0874037833f004e013c13e80650a8200e4007807f0149003e02e8089016e046c090855704de008c015801d046200941f281ef004e09f402780650a8a004c2e38543098a086c2dc82190b7a003c00885af02660f3c0b38084804f0174044826f016e008c015801d043a01bc19f811b023a07b4090855703fe00941f283b502260f1c025808505ca01a401383f90b9200bc1bd808b0a4a0164281851500d60a9c1648049051a0b4c2e6408b8242046c2ab82e5035901a6172802d02d20e2428e81ac8097046c0908557023a0fcc1fa85c9008e00bc34f402b8242046c02e8089016e155c012811d08fe11ec04285d707e60fd42e48047005e1a02011c1210236017404480b70aae06640428025023a06441f78026803b046c02e8089016e07fc1378113023a09241de8023074a0cd419c833f067a17442e7806f0b8e043c14d801d01c60a5c2228259082e0402011c11b00ba022405b826f004a0f9408e8023039a075c0e785bd00de16ec053801d0056013c13e825900ca14ec2a481190726174421580688057009412483bd08320f7408040238242046c02e8089016e155c0ff826f004a0f94089811d0f96061c00980a30056022c076827d06f6012c1f980230109022e02e8089016e046c2e380490236017404480b7004a0ed408e83c704820b342e682d504d617441c9801d07ba041a015c113011207fc3e580a301c6151c0b581b10242046c02e80b70aae00941f283b5023a0904045806b074600b4017802700960fe40278197088a00aa051c1210236017404480b70aae07fc01283e5023a0b7c172804b010a0fcc1fb804f004e00b405f408b82d603b40d880e100d5022602e811b016a1702011c19905ca008a042c11b023a168c05b85d280df01740378644809f017408d811d009d01be08d811d051501b619582fe80bb046c08e80d30dbd013618982fc804b046c08e80d3004a1b7a01bc2cb030a0802015c1070056112c22485d8805709ec2e040258056) (ReplayFast.packedGroup 6 0x27c014402581d200941f0836301ea06bc0688001006d0096074806b06220c3401281130082010c0858049021200fc000831701d2012c030c033036a029a025c06101fd010e074806b06220c34012811300820004060804301a203e4031822702d50096035830d06220154074802501ba012c0208075005a0d7404e87888097012c046810100d60c34052810101e6083c06940f381d206bc029835d047608fc024817c814b0c3407480c101a20d7402480a4809701ac186831100aa03a403b802d06ba027402582fe811b0374074808d01e604b2046c0250ee60374080806b061a0c4402a80e902be046c1a8835d005a01d404640dd804a0372052c20f014a07e2012c025000605140188177047e030a0a2c003004a04040358317061a0c4418a80e900ba00b403b817302de08f407e87bd028a04ee04d813a80ef0464176828280d7045c04481e101d201ac08c8283010a0bb4068807705f505d6265815b0ed501ae0ba80e900d505d611081170422032c1a8815f0112015407480030002005c3b9808d80820a743a8829309fa122c046416f83f2014a051c11704aa024a042c0e9023204fc02b808509ee08fc051416d858205820b1c111000202820b0c0e90082068c1414149876e0dfc1c080890082005c050413f802e046207dc0bf01d2045c11d820d00a5035607480fd039207740ec8092819f03ec27b405381aa014c067413985961e0a02fc3bf021a03aa013c137004e0082018c7c10062017c096413181d2045c049834906420eb41ac80f082370334065408181021e1207dc1e103ca04ba02fc0fb006206ca026c31700be0132046c08d0ed903d6074836301e9044e02b807302360342079c019007d02e605c83d681b7008401980da81bb015400640d785de0f52065c0e9019606ba066c1b902e604c2034c1bd09f601a2064c0550f1501a6150823500d102d6010802f012304240604087806604b2022c087057a05dc0ba8091008902c60748155015e000403dc00f00f502be15c80ec80f7022403d811681330ec41df8098814f04bc0f280928117022c1328269063a0252045c2af055602540454067800e009202ec3ad00b9016605782bd01d20104058828280a70e7c088404d8876107405380dc806b069c08c4025806a00943b3403580aa039c012c00300160134064813f006a014c3c7878b0ea61e6c0f88185050a1d8c07480590f1a044c14e8283015a057c1d8802506a203c2029c0030eba01fc3b180e906c603540688037845205aa01ac00b0f161d3c0b0813f01921d4c01a878f004a00dc09c403580161e2c3a781610ea60234267819309921eb40c280c9006a019c001874a806b00d402980d701e602d40668762827f002c0b340bf811202fc08b413986a21edc3c640c9801605a2012c78f03e20614064401f863e009408b801f0111044e0a484f509d208cc035405981d2016c02c40f581a203d407840ff82fa01bc09c4061849a03bc3de404d809a05b43b3404d82de002c3a9804d0f1a0f843c783dd01fe1e52027c13f0ec50136005875302de0f8402683dd0f2901363c78163040a1e4402781f1030a03240898351009a01820bdc1170692024a0b7c16f0f15047e0db811e82e3042c1b4416b83f2083409c40e181c20f5a02cc31500b21e92087c3b7075e0da207bc43d0861012e025832f0742034202cc08903c2016201ec2b301d200f408280ac81cf039c3b4406d8572003a01bc2a102c200da02ac009001601543ad807f0ec20d8c036877c81c303dc1ea4055801601543b940df834e0212058c17101c1015600580550eed01f6027807c80ab002c087816b065601b417d807d06a20c043b5875b00fe1d443b081850162015406f81eb01e603043a6410f80fa1dbc13c810e813708f404d404b85f2012a0b7c00b0ed505b6005876482d7002c3be407d8eb601f43aa405d8762017200fc1b7003d05a6102879082cf1d5c03e875c82cb03040aec057023105561b0810b01a10406074836504ae010c08081ae829f02bc15e801b0081053608b8093057a095207fc16301fd044e29a811282930b2c148413f80fe1d7205dc3d905de04f202fc31700be114c05d4139848a1ef2015c04f028e00ac097813700b60702099c1b5029d008e13a8185004502561408094824b08fc12381f8823b08340fc410585e2099204bc423083a0854082409584fe00b201cc09700720252011c2a30f62008a01cc1e1007103ee0a08143004101de1a2811c807700ec03b402b829210fc1ea813501f600ac07540b1859606140ae407b816201ec0da834d04cd01ae0358096824300240ab410f862a099a04dc23f0135041e08780f9870203e204fc347013d029e21d841d042a029a025c1070095038e1a080e280c31e5c0308766823f119c20f411d87020e6c016411b86ba00b2035c06b05f50466074803e822b0d2c143411382c60562087c3af076e097a041c2f30105041e1d883bf0659024e0748092820708f412281f882030e8408a40ff853e00da07ec225045a033a04dc09b045e033a07dc143038a04ea07cc39d05ce00b207bc34b021903d61d0825081e3034408a80d481df091c12681be81db01cc02040e3868a0252070c2f1003601e206cc7d1033608ec0c540ab83d20d3c27b401f803e0d3204fc38505d200b200ac2ed0029027619482fe8137))) (q (ReplayFast.packedGroup 6 0x3c00a801100ee004c1418381005a0e7c060811d047e0034081820d037e019c044841b000a0024000812102a6005a002c00f002204640098283002a01dc1c0802d073e030408e800d020608340df8089083608fc03380c3000a006c00c801787b21e1a009c00f00220a0c01283b7075e05ec00a810f0566004c00b80c1003a022418d80210221007600b80c1002200740bd40178026003c008817b02320034081820d023a06fc11f831b0186005c0444013801e00440bd8015001a004c0b280890206083418d81be802b003c0d7820d0195004e1a7817b011e00940068011076e003c141810f056e05941068097017d003e00880770506004c1c08367005200540098361002201dc006800f02ca007c0f980be802b004403b801306c2003400a800f003e03ea00ac0110506004c1b38077070200a2009c01100ee0a0c08c800d01d2034401a80130012001403c803701de0f741f0801f0581004e07480d1006a06bc0f9801100260054017800d00ce00441418059006a046418f8263037e077c0f1808307b61e1a01ac01100ee0a0c08c8117012605ec1c2813f005a042c03c824d09ed005607480d100220054017c089003b07840424015802201dc141838507ba0f84160401381d203440ae8011802208ec00981af03ea032a009c013001a057c0338351002a0e7c06081eb005e0a7400e8772805f004400a839f018207ac1d783b1001a03a411e8025008200bc0498033002e02b2019c00109ed00be0af81ab00ce1dac0ad84c70912039a00ac0e90292004c0068011047608fc0be83dd0029008611e823b001a00940df80a280270034008823b047e0f7c0be401181d2004c029820f03f20f84010829d0026003403380e900a61d440f5815f0ee6004402c801f0096001409c879f0ed500460748013001a019c0af805303d6083c0fc8021053a1dcc00e835101e20eb4008802987ba0b02010c01100260094006806701d2014c10781f901aa01040b080ad02fa00840028017029e0224049804903c606dc19083af01c603c422c84310f11004600980e900a60ec400880f0803b06743b54015804a0da40654013802a03040f5800d00ce004c0d5815f0052049c0ba84ba802b00040748015006e00ba00ac10b004a003403380010026052c0d5800902be03a400a8163005a0c0405780730642010420d829d02ae0bac1ed876708fa1e0200ac01507c2000400983bf07ba0072017c057008100a6012800d01cd007600680e9009601bc00f816c802b042c012800d0026084400080e901960da402b804107be0074023804b063602241a7841c8027000400680e9022e024c00987bd01560934122817d023e07e41ef804280270004006802501d2012c0bc8013006e0532009c11701d201040398013001e015c0aa81f90181004e0748041022e00940bd832106fe015c068400d81d2003400980d10212018400981af01d200340688109000205ac0f980b1004a0a0c10487b3006e00840da80a2802700a40068001004a03a41a88013075e0d841cf80c103d6005414187b3053a001c3b9877b010201140358292802b004c1cf80c103d60d841a8800d000203a40af817702e607e411e80070f7a06ec3bd876b02b601942664013801a00040748013076e0dfc0504013802a0a0c006803500e2004c014802506d200b40bd81b5005e02440194015801a00d40388029000200941c0801506d203340a880b4806b004c014800d000203a401f804102ee0e0403d82c080270034000802501d20ee41df80af00e6010417380a100260c8404987bf018d00a600680e9006a0d7c01482ad01d900a601a8359005200b40dc817a806b0f8408d4029801a001c06a800901d20d6401680e302f606d401480410506015c01980c1045610cc3c44029801a001c0bd8367004a06d407480e301aa0024083801300e2015c01080c104561e1c07b8788802703a401f800d036a00cc084809b00c5003601280e9006a00f4009803f008205dc0b980cb070200e4160800d06be09dc02380a3015204a4014808880730e041d882ad06d100360748013008200d401f8177007a05cc0658381058200e4006816f047a03f43de8129027500e60748013008200f401f817301960d7c0238025020e097401c4013807a00d401280e900ba0bb401d87b302360e0405181b9002601b400280748027017401e811b070200ec1768035004a043c16080e50026022409f80b2810300dc07280a080db017401d87b305da00f401a802501d204c40dc806d000601d60b7823f00f101b602e803b00da003202ec16100ea01e41d883bf00b901d601e828302e6032c0b08035004a03a4002800304ee01d400b801b003202240248321021e02e43c3403d807a000c3ad8005004a0202036c019025900f601a80e9007a01b41db83bf015a03c41b382c102ee004c06f811880db00f402ec035004a03a405080f106fe0c840dd80c7012607943de403d806a009407483ad075e02841f08321016e017201ac0cd007a01b403d83af06c206bc0fa80cf012606d40198021006a021a03dc0e900f60ae4082804080db033409980db03ea06bc1ad8361012a099c0368264807b0334065808d007a0d7c045408d808a0f8a035c4f900cb03143bc80650efd01261d6837f01e1010e01281af01820dfc0b84037876e0e1405040298076) (q (ReplayFast.packedGroup 4 0xc00080550f31000600c801d0036015417a8011000a019c0a38051026a001c0cd80d9001201fc0008762800b015400d80168007032400e801900aa000c0e281c7000a1e3400d80550f2a019c0a380870e9e04d40138007034a0054011824a800b00ac03340038032007400d800500b6006400e801b00ce01540078003047204d2001c14700060032007c01d0032019c00f801b000a003c009401f828e035c0754013803200740338147025d003e02a841b013100160338147000a003c09581d901c2007c009813c803f02ec070401b8032019c02a878b00aa1e640108055003e1e341ef878f004a00c400081c70e9e01a4267801b0f25009602a816680430154027401f80fa007c0918066803f01f402a876700aa00740158798803b01543c9401b80a204d40c1815f02b1006602a8770802f01340b3401580aa1d4a002c005028e038405e805f0471004e1df810c800b00140e180bd01d500160a1800480231d7c02a875c801304dc004400f828204b2006c24b022a0f52004c007025e062c11e81c0800b070c1ea40018022046403b800f002600040498035027e03040928079000a08f4019400580020044049813f01d200d4007816b01810006009800f002201dc1418119002a0e04016839f0182040c08e823f000204fc01980788003) (ReplayFast.packedGroup 0 0xc00581d500021dd2001c1690003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16104 : (runProg 5 (evenMask 217) (s16104,get4 s16104 0) p16104).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  intro h9 h25 h50 h51 h55 h66 h67 h75 h85 h89 h114 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u57 := (R u51 (R u49 Z2496 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u55 (R u51 (R u49 Z2576 49) 51) 55)
  have u59 := (R u55 (R u51 (R u49 Z2586 49) 51) 55)
  have u35 := (R u55 (R u51 (R u49 Z2587 49) 51) 55)
  have u19 := (R u55 (R u51 (R u49 Z2588 49) 51) 55)
  have u117 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115) u121 121)
  have good : Claims4 f s16104 := ⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R u32 Z1523 32),(R u55 Z2796 55),Z5524⟩,⟨(R u9 (R u1 Z421 1) 9),Z1859,(R u112 (R u96 Z3300 96) 112),Z5879⟩,⟨Z741,Z2136,Z3675,(R (R (R Z6452 u25 25) u85 85) u89 89)⟩,⟨Z1147,(R u112 Z2376 112),Z5053,(R (R Z7591 u19 19) u52 52)⟩⟩,⟨⟨(R u67 Z177 67),(R u32 Z1580 32),(R Z2995 u121 121),Z5651⟩,⟨Z567,Z1931,Z3395,(R (R Z6058 u25 25) u89 89)⟩,⟨(R u112 (R u96 Z823 96) 112),Z2183,Z3829,(R (R (R Z6528 u25 25) u59 59) u89 89)⟩,⟨(R u96 Z1238 96),(R u112 Z2434 112),Z5182,(R u96 Z1238 96)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R u96 Z1646 96),Z3101,Z5733⟩,⟨(R u9 Z630 9),Z1971,Z3510,(R (R Z6192 u25 25) u89 89)⟩,⟨Z1016,(R u112 Z2269 112),Z3876,(R Z6664 u52 52)⟩,⟨(R Z1356 u89 89),(R u112 Z2482 112),Z5263,(R Z1356 u89 89)⟩⟩,⟨⟨(R u67 Z345 67),(R (R (R Z1737 u2 2) u33 33) u50 50),Z3181,Z5816⟩,⟨Z680,(R u48 Z2047 48),Z3617,Z6312⟩,⟨Z1101,Z2337,Z4875,(R (R (R Z7412 u19 19) u25 25) u89 89)⟩,⟨(R u96 Z1451 96),(R u117 (R u113 Z2724 113) 117),Z5362,(R u96 Z1451 96)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R u32 Z1534 32),(R Z2866 u52 52),Z5564⟩,⟨Z472,Z1869,Z3318,Z5956⟩,⟨Z764,Z2159,Z3741,(R Z6484 u85 85)⟩,⟨(R (R Z1196 u85 85) u119 119),(R u112 Z2389 112),Z5062,(R (R (R Z7603 u19 19) u35 35) u59 59)⟩⟩,⟨⟨(R Z193 u66 66),(R u96 Z1601 96),Z3032,Z5679⟩,⟨Z606,Z1950,Z3434,(R Z6108 u75 75)⟩,⟨Z920,Z2227,Z3858,Z6552⟩,⟨(R u96 Z1247 96),(R u48 Z2462 48),Z5186,(R u96 Z1247 96)⟩⟩,⟨⟨Z300,(R u96 Z1650 96),Z3109,Z5746⟩,⟨Z647,Z1992,Z3519,(R Z6236 u75 75)⟩,⟨Z1024,(R u112 Z2281 112),Z3880,(R Z6710 u59 59)⟩,⟨(R (R Z1407 u75 75) u89 89),(R u112 Z2487 112),Z5280,(R (R Z1407 u75 75) u89 89)⟩⟩,⟨⟨Z374,(R (R (R Z1763 u66 66) u97 97) u114 114),Z3206,Z5836⟩,⟨Z702,(R u112 Z2067 112),Z3632,(R Z6380 u52 52)⟩,⟨Z1119,Z2342,Z4902,(R (R Z7515 u25 25) u89 89)⟩,⟨(R u96 Z1458 96),Z2749,Z5416,(R u96 Z1458 96)⟩⟩⟩,⟨⟨⟨Z158,(R u96 Z1556 96),Z2958,Z5597⟩,⟨Z504,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3335,(R Z6008 u52 52)⟩,⟨(R Z775 u75 75),Z2169,Z3760,(R (R Z6502 u25 25) u89 89)⟩,⟨(R u32 Z1215 32),(R u48 Z2406 48),Z5107,(R (R (R Z7698 u25 25) u35 35) u89 89)⟩⟩,⟨⟨Z263,(R u32 Z1628 32),(R Z3048 u121 121),Z5701⟩,⟨Z617,Z1956,Z3455,(R Z6134 u35 35)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R u48 Z2243 48),Z3862,(R (R Z6580 u35 35) u52 52)⟩,⟨(R Z1330 u25 25),(R u112 Z2474 112),Z5211,(R Z1330 u25 25)⟩⟩,⟨⟨Z320,(R u96 Z1654 96),(R u117 Z3133 117),Z5785⟩,⟨(R (R Z666 u69 69) u73 73),Z2025,Z3525,(R (R (R Z6250 u25 25) u75 75) u89 89)⟩,⟨Z1031,Z2295,Z4751,(R (R (R Z7096 u19 19) u25 25) u89 89)⟩,⟨(R u32 Z1426 32),Z2674,Z5298,(R u32 Z1426 32)⟩⟩,⟨⟨Z382,(R u67 Z1809 67),(R Z3234 u59 59),Z5851⟩,⟨Z723,(R u112 Z2074 112),Z3656,(R (R Z6404 u19 19) u85 85)⟩,⟨Z1137,(R u48 Z2349 48),Z4932,(R (R (R (R Z7579 u19 19) u25 25) u35 35) u89 89)⟩,⟨Z1486,(R u117 Z2770 117),Z5453,Z1486⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),(R u32 Z1573 32),Z2985,Z5631⟩,⟨(R u9 Z513 9),(R u117 Z1905 117),Z3378,(R Z6040 u75 75)⟩,⟨(R u48 (R u32 Z797 32) 48),Z2177,Z3764,(R (R (R Z6512 u25 25) u52 52) u89 89)⟩,⟨(R u32 Z1221 32),(R u48 Z2411 48),Z5147,(R (R (R (R Z7703 u25 25) u35 35) u59 59) u89 89)⟩⟩,⟨⟨Z288,(R u32 Z1642 32),(R Z3078 u52 52),Z5712⟩,⟨Z622,Z1963,Z3488,Z6152⟩,⟨(R u67 Z979 67),(R u48 Z2255 48),Z3870,Z6612⟩,⟨Z1350,(R u112 Z2478 112),Z5230,Z1350⟩⟩,⟨⟨(R u67 Z332 67),(R u96 Z1658 96),Z3147,Z5801⟩,⟨Z676,(R u48 Z2038 48),Z3564,(R Z6276 u75 75)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z2330,Z4818,(R (R (R Z7309 u25 25) u75 75) u89 89)⟩,⟨(R u96 Z1440 96),(R (R Z2678 u114 114) u115 115),Z5306,(R u96 Z1440 96)⟩⟩,⟨⟨Z404,Z1847,(R u48 (R u32 Z3274 32) 48),Z5865⟩,⟨Z737,Z2110,Z3666,(R (R Z6428 u19 19) u52 52)⟩,⟨Z1141,(R u48 Z2362 48),Z5007,(R (R (R Z7583 u19 19) u25 25) u89 89)⟩,⟨(R (R Z1514 u85 85) u89 89),Z2780,Z5487,(R (R Z1514 u85 85) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R u32 Z1531 32),(R u55 Z2797 55),Z5531⟩,⟨Z459,Z1860,(R u112 (R u96 Z3306 96) 112),(R Z5918 u35 35)⟩,⟨Z743,Z2144,Z3677,(R (R Z6458 u35 35) u85 85)⟩,⟨Z1148,(R u112 Z2377 112),Z5055,(R (R Z7597 u19 19) u35 35)⟩⟩,⟨⟨Z185,(R u32 Z1582 32),(R (R Z2996 u114 114) u121 121),Z5658⟩,⟨Z588,Z1943,Z3397,(R (R Z6060 u25 25) u89 89)⟩,⟨Z883,Z2184,Z3830,(R (R Z6532 u25 25) u89 89)⟩,⟨(R u96 Z1241 96),(R u48 Z2456 48),Z5183,(R u96 Z1241 96)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u96 Z1647 96),Z3104,Z5743⟩,⟨(R u9 Z631 9),Z1972,Z3512,(R Z6212 u52 52)⟩,⟨Z1017,(R u112 Z2273 112),Z3877,Z6680⟩,⟨Z1359,(R u112 Z2483 112),Z5266,Z1359⟩⟩,⟨⟨(R Z350 u69 69),Z1749,Z3182,Z5831⟩,⟨Z694,(R u48 Z2048 48),Z3618,(R Z6328 u52 52)⟩,⟨Z1102,Z2339,Z4882,(R (R (R Z7435 u25 25) u35 35) u89 89)⟩,⟨(R u96 Z1452 96),(R (R u117 (R Z2731 u85 85) 117) u119 119),Z5368,(R u96 Z1452 96)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R u32 Z1535 32),(R Z2890 u119 119),Z5565⟩,⟨Z497,Z1870,Z3328,Z5960⟩,⟨Z765,Z2162,Z3756,(R (R Z6494 u25 25) u89 89)⟩,⟨(R (R Z1198 u85 85) u119 119),(R u48 Z2402 48),Z5064,(R (R (R (R Z7634 u25 25) u35 35) u85 85) u89 89)⟩⟩,⟨⟨Z247,(R u96 Z1602 96),Z3035,Z5686⟩,⟨(R Z612 u75 75),Z1951,Z3437,(R Z6118 u19 19)⟩,⟨(R (R Z931 u81 81) u114 114),Z2229,Z3859,Z6560⟩,⟨Z1307,(R u48 Z2471 48),Z5189,Z1307⟩⟩,⟨⟨Z308,(R u96 Z1651 96),Z3115,Z5749⟩,⟨Z648,(R u55 Z1993 55),Z3521,(R Z6240 u75 75)⟩,⟨Z1025,(R u112 Z2285 112),Z3881,(R (R (R Z6830 u25 25) u35 35) u89 89)⟩,⟨(R Z1411 u75 75),Z2671,Z5284,(R Z1411 u75 75)⟩⟩,⟨⟨Z377,Z1796,Z3207,Z5837⟩,⟨Z706,(R u112 Z2070 112),Z3639,Z6392⟩,⟨Z1121,Z2343,Z4903,(R (R (R (R Z7567 u19 19) u25 25) u85 85) u89 89)⟩,⟨Z1466,Z2750,Z5423,Z1466⟩⟩⟩,⟨⟨⟨Z159,(R u96 Z1557 96),Z2959,Z5603⟩,⟨(R (R Z506 u66 66) u73 73),(R (R (R Z1896 u5 5) u33 33) u53 53),Z3337,Z6012⟩,⟨Z777,Z2170,Z3761,(R (R Z6504 u25 25) u89 89)⟩,⟨(R u32 Z1216 32),(R u48 Z2407 48),Z5137,(R (R (R (R Z7699 u25 25) u35 35) u52 52) u89 89)⟩⟩,⟨⟨Z267,(R u32 Z1629 32),(R (R Z3051 u115 115) u121 121),Z5704⟩,⟨Z618,Z1957,Z3456,(R Z6136 u35 35)⟩,⟨Z967,(R u48 Z2248 48),Z3863,(R Z6584 u35 35)⟩,⟨Z1333,(R u112 Z2475 112),Z5213,Z1333⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),(R u96 Z1655 96),(R u117 Z3139 117),Z5787⟩,⟨(R Z667 u73 73),(R Z2027 u119 119),Z3528,(R (R (R Z6252 u25 25) u75 75) u89 89)⟩,⟨Z1036,Z2314,Z4769,(R (R (R Z7119 u25 25) u35 35) u89 89)⟩,⟨(R u32 Z1430 32),(R (R Z2675 u114 114) u115 115),Z5303,(R u32 Z1430 32)⟩⟩,⟨⟨Z383,(R (R Z1812 u97 97) u115 115),(R Z3261 u119 119),Z5859⟩,⟨Z724,(R u112 Z2076 112),Z3660,(R Z6412 u19 19)⟩,⟨Z1138,(R u48 Z2351 48),Z4957,(R (R (R Z7580 u19 19) u25 25) u89 89)⟩,⟨Z1502,Z2774,Z5459,Z1502⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),(R u32 Z1574 32),Z2988,Z5642⟩,⟨Z518,(R (R Z1919 u69 69) u97 97),Z3384,(R Z6050 u19 19)⟩,⟨(R u112 (R u96 Z813 96) 112),Z2178,Z3823,(R (R Z6516 u25 25) u89 89)⟩,⟨(R u96 Z1229 96),(R u112 Z2428 112),Z5158,(R (R (R Z7704 u25 25) u35 35) u89 89)⟩⟩,⟨⟨Z289,(R u96 Z1643 96),Z3080,Z5720⟩,⟨(R u9 Z624 9),Z1966,Z3491,Z6160⟩,⟨(R (R Z984 u81 81) u115 115),(R u48 Z2259 48),Z3873,(R Z6622 u59 59)⟩,⟨Z1353,(R u112 Z2479 112),Z5242,Z1353⟩⟩,⟨⟨(R u67 Z333 67),Z1712,(R u117 Z3151 117),Z5810⟩,⟨Z677,(R u48 Z2039 48),Z3566,(R Z6284 u75 75)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z2331,Z4837,(R (R (R (R Z7321 u19 19) u25 25) u75 75) u89 89)⟩,⟨(R u96 Z1444 96),(R Z2680 u114 114),Z5309,(R u96 Z1444 96)⟩⟩,⟨⟨Z405,Z1848,(R u48 (R u32 Z3280 32) 48),Z5867⟩,⟨Z738,(R (R (R Z2133 u73 73) u97 97) u121 121),Z3668,(R Z6432 u19 19)⟩,⟨(R Z1142 u85 85),(R u48 Z2363 48),Z5022,(R (R (R Z7585 u19 19) u25 25) u89 89)⟩,⟨(R Z1515 u89 89),(R Z2786 u114 114),Z5505,(R Z1515 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R u32 Z1532 32),(R u55 (R u51 Z2804 51) 55),Z5558⟩,⟨(R u9 Z460 9),Z1865,(R u112 (R u96 Z3309 96) 112),(R Z5930 u52 52)⟩,⟨Z748,Z2156,Z3708,(R (R Z6460 u35 35) u85 85)⟩,⟨(R u55 Z1164 55),(R u112 Z2385 112),Z5056,(R (R Z7598 u19 19) u35 35)⟩⟩,⟨⟨Z186,(R u96 Z1599 96),(R Z2998 u114 114),Z5662⟩,⟨Z590,Z1945,Z3399,Z6084⟩,⟨(R (R Z905 u17 17) u50 50),Z2188,Z3831,(R Z6536 u35 35)⟩,⟨(R u96 Z1242 96),(R u48 Z2457 48),Z5184,(R u96 Z1242 96)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u96 Z1648 96),Z3105,Z5744⟩,⟨Z634,Z1974,Z3515,Z6216⟩,⟨Z1018,(R u112 Z2275 112),Z3878,(R Z6684 u59 59)⟩,⟨Z1395,(R u112 Z2484 112),Z5267,Z1395⟩⟩,⟨⟨Z353,(R (R (R Z1761 u66 66) u97 97) u114 114),Z3184,Z5833⟩,⟨Z695,(R u48 Z2050 48),Z3619,Z6340⟩,⟨Z1105,Z2340,Z4888,(R (R (R Z7490 u19 19) u25 25) u89 89)⟩,⟨(R u96 Z1456 96),Z2734,Z5389,(R u96 Z1456 96)⟩⟩⟩,⟨⟨⟨(R (R u67 Z139 67) u75 75),(R u96 Z1546 96),Z2892,Z5583⟩,⟨Z498,Z1871,Z3331,Z5964⟩,⟨(R Z773 u75 75),Z2166,Z3758,(R (R (R Z6498 u25 25) u35 35) u89 89)⟩,⟨(R Z1199 u119 119),(R u48 Z2403 48),Z5068,(R (R (R Z7688 u25 25) u35 35) u89 89)⟩⟩,⟨⟨Z261,(R u96 Z1604 96),(R (R Z3046 u115 115) u121 121),Z5692⟩,⟨(R Z614 u75 75),Z1954,Z3452,(R Z6120 u19 19)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z2237 u75 75),Z3860,(R Z6570 u35 35)⟩,⟨Z1327,(R u112 Z2472 112),Z5191,Z1327⟩⟩,⟨⟨Z309,(R u96 Z1652 96),Z3121,Z5751⟩,⟨Z654,(R u55 Z1997 55),Z3522,(R (R Z6244 u19 19) u75 75)⟩,⟨Z1027,(R u112 Z2286 112),Z3886,(R (R (R Z6960 u19 19) u25 25) u89 89)⟩,⟨(R u32 Z1419 32),Z2672,Z5287,(R u32 Z1419 32)⟩⟩,⟨⟨Z378,(R u67 Z1798 67),Z3208,Z5846⟩,⟨Z720,(R u112 Z2071 112),Z3641,(R Z6396 u59 59)⟩,⟨Z1133,Z2344,Z4912,(R (R (R Z7569 u19 19) u35 35) u85 85)⟩,⟨Z1480,Z2754,Z5427,Z1480⟩⟩⟩,⟨⟨⟨Z161,(R u96 Z1558 96),Z2965,Z5618⟩,⟨(R (R Z507 u66 66) u73 73),(R (R (R Z1897 u5 5) u33 33) u53 53),Z3339,Z6020⟩,⟨(R u48 (R u32 Z793 32) 48),Z2171,Z3762,(R (R Z6506 u25 25) u89 89)⟩,⟨(R u32 Z1218 32),(R u48 Z2408 48),Z5143,(R (R (R Z7700 u25 25) u35 35) u89 89)⟩⟩,⟨⟨(R (R Z268 u2 2) u5 5),(R u32 Z1633 32),(R Z3075 u59 59),Z5706⟩,⟨(R u9 Z619 9),Z1959,Z3458,Z6140⟩,⟨(R u67 Z968 67),(R u48 Z2249 48),Z3866,(R Z6592 u35 35)⟩,⟨Z1347,(R u112 Z2476 112),Z5217,Z1347⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R u96 Z1656 96),(R u117 Z3145 117),Z5788⟩,⟨(R (R Z669 u69 69) u73 73),(R Z2028 u119 119),Z3531,(R Z6264 u75 75)⟩,⟨Z1040,Z2315,Z4775,(R (R (R Z7216 u19 19) u25 25) u89 89)⟩,⟨(R u32 Z1431 32),(R (R Z2676 u114 114) u115 115),Z5304,(R u32 Z1431 32)⟩⟩,⟨⟨Z392,Z1818,(R Z3262 u119 119),Z5861⟩,⟨Z735,Z2083,Z3661,(R (R Z6416 u19 19) u35 35)⟩,⟨Z1139,(R u48 Z2360 48),Z4971,(R (R (R Z7581 u19 19) u25 25) u89 89)⟩,⟨Z1508,Z2775,Z5480,Z1508⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),(R u32 Z1576 32),(R (R Z2993 u114 114) u121 121),Z5646⟩,⟨Z519,Z1924,Z3393,(R Z6052 u19 19)⟩,⟨(R u112 (R u96 Z819 96) 112),Z2180,Z3827,(R (R Z6522 u25 25) u89 89)⟩,⟨(R u96 Z1232 96),(R u112 Z2429 112),Z5160,(R u96 Z1232 96)⟩⟩,⟨⟨Z293,(R u96 Z1644 96),Z3086,Z5724⟩,⟨(R u9 Z625 9),Z1969,Z3496,Z6168⟩,⟨(R (R Z1014 u19 19) u52 52),(R u48 Z2260 48),Z3874,Z6644⟩,⟨(R Z1354 u89 89),(R u112 Z2480 112),Z5253,(R Z1354 u89 89)⟩⟩,⟨⟨(R u67 Z343 67),Z1723,(R Z3154 u121 121),Z5813⟩,⟨Z678,(R u48 Z2044 48),Z3615,(R (R Z6288 u59 59) u75 75)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z2334,Z4848,(R (R (R (R Z7344 u25 25) u35 35) u75 75) u89 89)⟩,⟨(R u96 Z1445 96),(R u117 (R u113 Z2712 113) 117),Z5311,(R u96 Z1445 96)⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z1854,(R u48 (R u32 Z3283 32) 48),Z5870⟩,⟨Z739,(R (R (R Z2134 u73 73) u97 97) u121 121),Z3670,(R Z6440 u19 19)⟩,⟨(R Z1143 u85 85),(R u48 Z2364 48),Z5028,(R (R (R (R Z7586 u19 19) u25 25) u59 59) u89 89)⟩,⟨(R Z1516 u85 85),(R u55 (R u51 Z2792 51) 55),Z5507,(R Z1516 u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R u32 Z1533 32),(R u55 Z2807 55),Z5562⟩,⟨Z471,Z1866,(R u112 (R u96 Z3310 96) 112),Z5942⟩,⟨Z749,Z2158,Z3710,(R Z6462 u85 85)⟩,⟨(R u55 Z1168 55),(R u112 Z2388 112),Z5058,(R (R (R Z7599 u19 19) u35 35) u52 52)⟩⟩,⟨⟨Z187,(R u96 Z1600 96),Z3031,Z5671⟩,⟨Z591,Z1948,Z3433,Z6092⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z2189,Z3854,(R Z6548 u52 52)⟩,⟨(R u96 Z1244 96),(R u48 Z2458 48),Z5185,(R u96 Z1244 96)⟩⟩,⟨⟨(R Z299 u66 66),(R u96 Z1649 96),Z3108,Z5745⟩,⟨(R u9 Z637 9),Z1976,Z3517,Z6224⟩,⟨Z1019,(R u112 Z2279 112),Z3879,(R Z6704 u59 59)⟩,⟨Z1404,(R u112 Z2485 112),Z5272,Z1404⟩⟩,⟨⟨Z354,(R (R (R Z1762 u66 66) u97 97) u114 114),Z3189,Z5834⟩,⟨Z697,(R u112 Z2058 112),Z3620,Z6348⟩,⟨Z1114,Z2341,Z4900,(R (R (R Z7513 u25 25) u35 35) u89 89)⟩,⟨(R u96 Z1457 96),Z2748,Z5414,(R u96 Z1457 96)⟩⟩⟩,⟨⟨⟨Z141,(R u96 Z1547 96),Z2946,Z5586⟩,⟨Z501,Z1873,Z3333,(R Z5996 u35 35)⟩,⟨Z774,Z2168,Z3759,(R (R (R Z6500 u25 25) u35 35) u89 89)⟩,⟨(R u32 Z1209 32),(R u48 Z2405 48),Z5072,(R (R (R Z7697 u25 25) u35 35) u89 89)⟩⟩,⟨⟨Z262,(R u96 Z1606 96),(R (R Z3047 u115 115) u121 121),Z5697⟩,⟨(R Z616 u75 75),Z1955,Z3454,(R (R Z6126 u25 25) u89 89)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z2240 u75 75),Z3861,(R Z6572 u35 35)⟩,⟨(R Z1329 u25 25),(R u112 Z2473 112),Z5203,(R Z1329 u25 25)⟩⟩,⟨⟨Z310,(R u96 Z1653 96),(R (R Z3130 u53 53) u57 57),Z5760⟩,⟨(R (R Z665 u69 69) u73 73),(R Z2024 u119 119),Z3524,(R (R Z6248 u75 75) u85 85)⟩,⟨Z1029,(R u112 Z2287 112),Z4742,(R (R (R Z6983 u25 25) u35 35) u89 89)⟩,⟨(R u32 Z1425 32),Z2673,Z5293,(R u32 Z1425 32)⟩⟩,⟨⟨Z379,(R u67 Z1800 67),Z3210,Z5849⟩,⟨Z721,(R u112 Z2073 112),Z3654,(R (R Z6402 u19 19) u85 85)⟩,⟨Z1134,Z2345,Z4916,(R (R (R Z7578 u19 19) u25 25) u89 89)⟩,⟨Z1482,(R u117 Z2764 117),Z5430,Z1482⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R u96 Z1560 96),Z2984,Z5624⟩,⟨(R (R Z510 u66 66) u73 73),Z1899,Z3341,Z6036⟩,⟨(R u48 (R u32 Z796 32) 48),Z2172,Z3763,(R (R Z6508 u25 25) u89 89)⟩,⟨(R u32 Z1219 32),(R u48 Z2410 48),Z5146,(R (R (R Z7702 u25 25) u35 35) u89 89)⟩⟩,⟨⟨Z287,(R u32 Z1639 32),(R (R Z3077 u52 52) u59 59),Z5707⟩,⟨Z621,Z1960,Z3460,(R Z6148 u52 52)⟩,⟨(R u67 Z970 67),(R u48 Z2254 48),Z3868,(R Z6600 u35 35)⟩,⟨Z1349,(R u112 Z2477 112),Z5227,Z1349⟩⟩,⟨⟨(R u67 Z331 67),(R u96 Z1657 96),(R u117 Z3146 117),Z5795⟩,⟨Z671,(R u48 Z2032 48),Z3533,(R (R Z6272 u52 52) u75 75)⟩,⟨Z1041,Z2317,Z4779,(R (R (R Z7239 u25 25) u35 35) u89 89)⟩,⟨(R u32 Z1432 32),(R (R Z2677 u114 114) u115 115),Z5305,(R u32 Z1432 32)⟩⟩,⟨⟨Z403,(R Z1844 u52 52),Z3264,Z5862⟩,⟨Z736,Z2084,Z3663,(R Z6418 u19 19)⟩,⟨Z1140,(R u48 Z2361 48),Z5001,(R (R (R (R Z7582 u19 19) u25 25) u52 52) u89 89)⟩,⟨(R (R Z1513 u85 85) u89 89),Z2776,Z5484,(R (R Z1513 u85 85) u89 89)⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),(R u32 Z1578 32),(R (R Z2994 u114 114) u121 121),Z5649⟩,⟨Z522,Z1930,Z3394,(R Z6054 u85 85)⟩,⟨(R u112 (R u96 Z822 96) 112),Z2182,Z3828,(R (R Z6524 u25 25) u89 89)⟩,⟨(R u96 Z1236 96),(R u112 Z2431 112),Z5164,(R u96 Z1236 96)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R u96 Z1645 96),Z3087,Z5728⟩,⟨Z628,Z1970,Z3509,(R (R Z6190 u25 25) u89 89)⟩,⟨(R Z1015 u52 52),(R u48 Z2261 48),Z3875,(R Z6656 u52 52)⟩,⟨(R Z1355 u89 89),(R u112 Z2481 112),Z5257,(R Z1355 u89 89)⟩⟩,⟨⟨(R u67 Z344 67),(R (R (R Z1735 u2 2) u33 33) u50 50),Z3163,Z5815⟩,⟨Z679,(R u48 Z2045 48),Z3616,(R (R Z6306 u25 25) u89 89)⟩,⟨Z1095,Z2336,Z4854,(R (R (R Z7346 u25 25) u75 75) u89 89)⟩,⟨(R u96 Z1450 96),(R u117 (R u113 Z2713 113) 117),Z5312,(R u96 Z1450 96)⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z1857,(R u48 (R u32 Z3284 32) 48),Z5871⟩,⟨Z740,(R (R (R Z2135 u73 73) u97 97) u121 121),Z3672,(R (R (R Z6450 u25 25) u85 85) u89 89)⟩,⟨(R Z1145 u85 85),(R u112 Z2375 112),Z5041,(R (R (R Z7587 u19 19) u25 25) u89 89)⟩,⟨(R u32 Z1522 32),(R u55 Z2795 55),Z5508,(R u32 Z1522 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p16104 ok16104)
