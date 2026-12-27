import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s37328 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 963877532305375248) (lf 130855977467986) (lf 548875)) (node (lf 3288703013) (lf 981896882039767116) (lf 3288703013) (lf 3288703013)) (node (lf 8043744303020015894674) (lf 639585917232857096) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 14093889002893577404478) (lf 1044943972181000212) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 112710479126669) (lf 918823944650850332) (lf 112710479126669) (lf 112710479126669)) (node (lf 16376070325) (lf 7895918111459421437968) (lf 16376070325) (lf 16376070325)) (node (lf 6241869901) (lf 1125974681821003784) (lf 6241869901) (lf 6241869901)) (node (lf 3522841) (lf 9224263832052555104278) (lf 3522841) (lf 3522841))) (node (node (lf 30238650343447) (lf 900827139132686376) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107357) (lf 6420241643651337650206) (lf 12685107357) (lf 12685107357)) (node (lf 138554573144268) (lf 134149814779916) (lf 138554573144268) (lf 138554573144268)) (node (lf 3211591) (lf 409636) (lf 3211591) (lf 3211591))) (node (node (lf 103364630364300) (lf 918833290969448500) (lf 103364630364300) (lf 103364630364300)) (node (lf 954875284410613892) (lf 78073982926862) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1684415537923153974) (lf 8781596013080202592270) (lf 1684415537923153974) (lf 1684415537923153974)) (node (lf 3482023) (lf 1098993765584617510) (lf 3482023) (lf 3482023)))) (node (node (node (lf 22541666230281) (lf 878294296514854936) (lf 9224444009022999085138) (lf 22541666230281)) (node (lf 131404458745999) (lf 981901280086278228) (lf 131404458745999) (lf 131404458745999)) (node (lf 134154714497220) (lf 9126969352) (lf 134154714497220) (lf 134154714497220)) (node (lf 3162371) (lf 1126027458379579412) (lf 3162371) (lf 3162371))) (node (node (lf 43433863667727) (lf 1144003926019784732) (lf 43433863667727) (lf 43433863667727)) (node (lf 135252682399894) (lf 6346391613663047041048) (lf 135252682399894) (lf 135252682399894)) (node (lf 2089167) (lf 8781695088973470040072) (lf 2089167) (lf 2089167)) (node (lf 3178789) (lf 9076897045045469675542) (lf 3178789) (lf 3178789))) (node (node (lf 963857191877664914) (lf 1116985077504344104) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4228243487) (lf 9371729708147047514152) (lf 4228243487) (lf 4228243487)) (node (lf 140203907735727) (lf 1098956382188765198) (lf 140203907735727) (lf 140203907735727)) (node (lf 3162451) (lf 1098987168514752548) (lf 3162451) (lf 3162451))) (node (node (lf 105014031999119) (lf 1144013269854871604) (lf 105014031999119) (lf 105014031999119)) (node (lf 57729259986953) (lf 891795194289332246) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528440393817) (lf 1098960780235292692) (lf 66528440393817) (lf 66528440393817)) (node (lf 3187075) (lf 1044943972181000242) (lf 3187075) (lf 3187075)))) (node (node (node (lf 756688309946753156) (lf 918817891968114712) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 7583703057) (lf 1080983770423492698) (lf 7583703057) (lf 7583703057)) (node (lf 135804116164807) (lf 7305604282303086018568) (lf 135804116164807) (lf 135804116164807)) (node (lf 3178761) (lf 891795194289356822) (lf 3178761) (lf 3178761))) (node (node (lf 927837190414786698) (lf 878304192522305566) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12416622745) (lf 7600842268271616311320) (lf 12416622745) (lf 12416622745)) (node (lf 1990819) (lf 891789696731086860) (lf 1990819) (lf 1990819)) (node (lf 3162411) (lf 7748515301152875118618) (lf 3162411) (lf 3162411))) (node (node (lf 1269787) (lf 954870334929666092) (lf 1269787) (lf 1269787)) (node (lf 1056831) (lf 9371765740242601426990) (lf 1056831) (lf 1056831)) (node (lf 132507124957360) (lf 882783596853886990) (lf 132507124957360) (lf 132507124957360)) (node (lf 3440987) (lf 1108016358136594468) (lf 3440987) (lf 3440987))) (node (node (lf 26940786663461) (lf 1144014371850010678) (lf 26940786663461) (lf 26940786663461)) (node (lf 1495239061920055308) (lf 137447141048353) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 69827377979499) (lf 115454224138260) (lf 69827377979499) (lf 69827377979499)) (node (lf 3506559) (lf 1099009158747635762) (lf 3506559) (lf 3506559)))) (node (node (node (lf 15944059559947) (lf 1144003925751349272) (lf 15944059559947) (lf 15944059559947)) (node (lf 1482805) (lf 5829855753602429288464) (lf 1482805) (lf 1482805)) (node (lf 5973286937) (lf 882780298319020040) (lf 5973286937) (lf 5973286937)) (node (lf 3457297) (lf 10066739222) (lf 3457297) (lf 3457297))) (node (node (lf 96766755192972) (lf 1135014319085289502) (lf 96766755192972) (lf 96766755192972)) (node (lf 137451705696443) (lf 9371729701549977747484) (lf 137451705696443) (lf 137451705696443)) (node (lf 136355549880488) (lf 9395552268) (lf 136355549880488) (lf 136355549880488)) (node (lf 3359035) (lf 9076743924857162055706) (lf 3359035) (lf 3359035))) (node (node (lf 120407060603027) (lf 963865988708352046) (lf 120407060603027) (lf 120407060603027)) (node (lf 680003) (lf 8043735281518988918842) (lf 680003) (lf 680003)) (node (lf 139104664576213) (lf 7305793436785970806798) (lf 139104664576213) (lf 139104664576213)) (node (lf 3309923) (lf 1044942872669356070) (lf 3309923) (lf 3309923))) (node (node (lf 3959808045) (lf 927851485340483656) (lf 3959808045) (lf 3959808045)) (node (lf 5436465229) (lf 13288611910) (lf 5436465229) (lf 5436465229)) (node (lf 9372076526007534436538) (lf 107756703334420) (lf 9372076526007534436538) (lf 9372076526007534436538)) (node (lf 756683906732064784) (lf 9076870048736472842308) (lf 756683906732064784) (lf 756683906732064784))))) (node (node (node (node (lf 1335429) (lf 1080943082922860560) (lf 130857453863016) (lf 1335429)) (node (lf 12684992653) (lf 963883580894396494) (lf 12684992653) (lf 12684992653)) (node (lf 1744981) (lf 7748272096877392019464) (lf 1744981) (lf 1744981)) (node (lf 140204578889919) (lf 14093533204) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 7526974222789667537028) (lf 954848888547205148) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 34638307680295) (lf 5829873772398985314328) (lf 34638307680295) (lf 34638307680295)) (node (lf 8389369941) (lf 9076680864566774104072) (lf 8389369941) (lf 8389369941)) (node (lf 3293467) (lf 134150485868566) (lf 3293467) (lf 3293467))) (node (node (lf 1252030385236410391) (lf 927833893154439208) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 16980091061) (lf 6862999530218191224862) (lf 16980091061) (lf 16980091061)) (node (lf 138554572898476) (lf 9003056020057410568204) (lf 138554572898476) (lf 138554572898476)) (node (lf 3424585) (lf 134148203626532) (lf 3424585) (lf 3424585))) (node (node (lf 1302559) (lf 954870335466537012) (lf 1302559) (lf 1302559)) (node (lf 1468220762355195970) (lf 9530515470) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 136905775538359) (lf 9003083042754686468110) (lf 136905775538359) (lf 136905775538359)) (node (lf 3277173) (lf 1099009158747635750) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1188972293469110281) (lf 878297595049787416) (lf 9224480049914646020200) (lf 1188972293469110281)) (node (lf 1071961176731410574) (lf 1117009268907638868) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16376307908) (lf 1107960283042840584) (lf 16376307908) (lf 16376307908)) (node (lf 3227907) (lf 1108019656671526932) (lf 3227907) (lf 3227907))) (node (node (lf 9961593105864873598986) (lf 774708756708950046) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3825655833) (lf 7379409281792660979736) (lf 3825655833) (lf 3825655833)) (node (lf 761937) (lf 9224443968341068857352) (lf 761937) (lf 761937)) (node (lf 3309861) (lf 84665751093274) (lf 3309861) (lf 3309861))) (node (node (lf 13745439023113) (lf 1144021519011135528) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325103) (lf 9371783751342576058408) (lf 12819325103) (lf 12819325103)) (node (lf 1080995317913600174) (lf 675618011981463566) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3293523) (lf 15570108452) (lf 3293523) (lf 3293523))) (node (node (lf 270365) (lf 900827140072210486) (lf 270365) (lf 270365)) (node (lf 128106595147973) (lf 84664811528218) (lf 128106595147973) (lf 128106595147973)) (node (lf 113643749955258445950812216) (lf 84664945688596) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 3342715) (lf 1126008766681628722) (lf 3342715) (lf 3342715)))) (node (node (node (lf 1138699) (lf 954846689523949592) (lf 1138699) (lf 1138699)) (node (lf 16174686383) (lf 1144034160575987779) (lf 16174686383) (lf 16174686383)) (node (lf 14430036119) (lf 74769341120520) (lf 14430036119) (lf 14430036119)) (node (lf 3326217) (lf 1107967979624366102) (lf 3326217) (lf 3326217))) (node (node (lf 9346855575561) (lf 927831144039825438) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622809) (lf 6198817663272125448220) (lf 16711622809) (lf 16711622809)) (node (lf 66528037642281) (lf 1125976880844013580) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309867) (lf 9076680874462378754074) (lf 3309867) (lf 3309867))) (node (node (lf 32437673615371) (lf 1080958479508570156) (lf 32437673615371) (lf 32437673615371)) (node (lf 401441) (lf 7896026217641687826484) (lf 401441) (lf 401441)) (node (lf 16846348531) (lf 78068681326606) (lf 16846348531) (lf 16846348531)) (node (lf 3318163) (lf 1126035154961088548) (lf 3318163) (lf 3318163))) (node (node (lf 57727112241161) (lf 927843788759089210) (lf 57727112241161) (lf 57727112241161)) (node (lf 13758922892) (lf 127550328455201) (lf 13758922892) (lf 13758922892)) (node (lf 69827243630683) (lf 135247849357332) (lf 69827243630683) (lf 69827243630683)) (node (lf 98966985793588) (lf 1126035154961088562) (lf 98966985793588) (lf 98966985793588)))) (node (node (node (lf 24740957921293) (lf 878288799225069596) (lf 24740957921293) (lf 24740957921293)) (node (lf 64325524299827) (lf 6641512492847125954576) (lf 64325524299827) (lf 64325524299827)) (node (lf 67626206978131) (lf 1044909887320277000) (lf 67626206978131) (lf 67626206978131)) (node (lf 3293461) (lf 1107967979624480790) (lf 3293461) (lf 3293461))) (node (node (lf 14161207443) (lf 878296496611885096) (lf 14161207443) (lf 14161207443)) (node (lf 4094124085) (lf 7822320292945868685340) (lf 4094124085) (lf 4094124085)) (node (lf 8255299691) (lf 1098955282677383180) (lf 8255299691) (lf 8255299691)) (node (lf 3408193) (lf 3355754532) (lf 3408193) (lf 3408193))) (node (node (lf 102815008776331) (lf 1080959579020197934) (lf 102815008776331) (lf 102815008776331)) (node (lf 1613893) (lf 9127075848) (lf 1613893) (lf 1613893)) (node (lf 139104664330421) (lf 9224254820455253835790) (lf 139104664330421) (lf 139104664330421)) (node (lf 3228009) (lf 945864778902454310) (lf 3228009) (lf 3228009))) (node (node (lf 7181131821) (lf 963880284506996808) (lf 7181131821) (lf 7181131821)) (node (lf 5436448841) (lf 15570313320) (lf 5436448841) (lf 5436448841)) (node (lf 14020102025499227619388) (lf 127550328553492) (lf 14020102025499227619388) (lf 14020102025499227619388)) (node (lf 810737552788455440) (lf 130855172161606) (lf 810737552788455440) (lf 810737552788455440))))) (node (node (node (node (lf 1597579) (lf 734172511369134104) (lf 134156391448686) (lf 1597579)) (node (lf 3288719375) (lf 1117005968225271886) (lf 3288719375) (lf 3288719375)) (node (lf 64327135158341) (lf 9224011622776840503304) (lf 64327135158341) (lf 64327135158341)) (node (lf 17114783983) (lf 16509747220) (lf 17114783983) (lf 17114783983))) (node (node (lf 7527046286980976582788) (lf 981874339434151964) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 65424633258007) (lf 6641530511643681980440) (lf 65424633258007) (lf 65424633258007)) (node (lf 8389369885) (lf 9224263824355973709832) (lf 8389369885) (lf 8389369885)) (node (lf 3490077) (lf 9002956946363166375958) (lf 3490077) (lf 3490077))) (node (node (lf 1252047979033116695) (lf 963862690173468712) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1564735) (lf 8043591150937750011934) (lf 1564735) (lf 1564735)) (node (lf 69826572574767) (lf 9076897039547911536652) (lf 69826572574767) (lf 69826572574767)) (node (lf 3375437) (lf 13153894436) (lf 3375437) (lf 3375437))) (node (node (lf 10551816850933027127318) (lf 981883685752750132) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 117661167575234) (lf 1098956383061966862) (lf 117661167575234) (lf 117661167575234)) (node (lf 140204310192311) (lf 82465788182548) (lf 140204310192311) (lf 140204310192311)) (node (lf 3252619) (lf 891820483057057842) (lf 3252619) (lf 3252619)))) (node (node (node (lf 92918464454789) (lf 819744752580083736) (lf 92918464454789) (lf 92918464454789)) (node (lf 3288719401) (lf 1144030866671910996) (lf 3288719401) (lf 3288719401)) (node (lf 47834326425623) (lf 675614714251886600) (lf 47834326425623) (lf 47834326425623)) (node (lf 3318163) (lf 693636808537489430) (lf 3318163) (lf 3318163))) (node (node (lf 96217938927759) (lf 878297595452440606) (lf 96217938927759) (lf 96217938927759)) (node (lf 8120639541) (lf 6346436649659320827928) (lf 8120639541) (lf 8120639541)) (node (lf 663585) (lf 639588115450806284) (lf 663585) (lf 663585)) (node (lf 3260711) (lf 1125984577425555482) (lf 3260711) (lf 3260711))) (node (node (lf 84628054252200188107210772) (lf 837764099630121004) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819292319) (lf 8043735271623384268840) (lf 12819292319) (lf 12819292319)) (node (lf 13577380161132323209264) (lf 7748308128972945932302) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3539285) (lf 16778215460) (lf 3539285) (lf 3539285))) (node (node (lf 160531650773029) (lf 963870386754863158) (lf 160531650773029) (lf 160531650773029)) (node (lf 127556839325892) (lf 8657354788) (lf 127556839325892) (lf 127556839325892)) (node (lf 136905775554745) (lf 1071941381091704852) (lf 136905775554745) (lf 136905775554745)) (node (lf 3441021) (lf 16375513138) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1812062219) (lf 963877532842246168) (lf 1812062219) (lf 1812062219)) (node (lf 11879653521) (lf 1144046257687216240) (lf 11879653521) (lf 11879653521)) (node (lf 5973401685) (lf 9127100424) (lf 5973401685) (lf 5973401685)) (node (lf 3293453) (lf 10066640918) (lf 3293453) (lf 3293453))) (node (node (lf 82209907356971112272592904) (lf 963857187447791646) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 3959840795) (lf 6862900449926877265948) (lf 3959840795) (lf 3959840795)) (node (lf 1621361844068098088) (lf 693631311784656908) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3195187) (lf 9224263834251578359834) (lf 3195187) (lf 3195187))) (node (node (lf 10404224882845128286218) (lf 837765199141748782) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1564849) (lf 9371864822732938641460) (lf 1564849) (lf 1564849)) (node (lf 68727597867093) (lf 945833992576614414) (lf 68727597867093) (lf 68727597867093)) (node (lf 3473761) (lf 115454224252966) (lf 3473761) (lf 3473761))) (node (node (lf 89464347826477860678582280) (lf 981886984287633466) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1504246261309030414) (lf 1056818) (lf 1504246261309030414) (lf 1504246261309030414)) (node (lf 13946306040904549089338) (lf 108856349081620) (lf 13946306040904549089338) (lf 13946306040904549089338)) (node (lf 734170311808974864) (lf 115461874925636) (lf 734170311808974864) (lf 734170311808974864)))) (node (node (node (lf 9887652997286160605194) (lf 783715955829489692) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 33538661720085) (lf 5829873768000938803216) (lf 33538661720085) (lf 33538661720085)) (node (lf 12765696388745191374874) (lf 1125974681820905480) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3277079) (lf 9002893895968383074326) (lf 3277079) (lf 3277079))) (node (node (lf 46731190542357) (lf 810740302842593320) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094074925) (lf 6420223629252828135454) (lf 4094074925) (lf 4094074925)) (node (lf 2056427) (lf 9002893890470824935436) (lf 2056427) (lf 2056427)) (node (lf 3522881) (lf 115454224154660) (lf 3522881) (lf 3522881))) (node (node (lf 8043618171440365453450) (lf 1144009973803499566) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1459212463857246274) (lf 76974471151628) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 1135041812513849524) (lf 9076689875064563744782) (lf 1135041812513849524) (lf 1135041812513849524)) (node (lf 3244399) (lf 1126008766681628710) (lf 3244399) (lf 3244399))) (node (node (lf 7181033483) (lf 1135017068199903304) (lf 7181033483) (lf 7181033483)) (node (lf 7583965201) (lf 1098993765584617505) (lf 7583965201) (lf 7583965201)) (node (lf 16980599029) (lf 891820483057057812) (lf 16980599029) (lf 16980599029)) (node (lf 900827137522073616) (lf 9076743949046417866822) (lf 900827137522073616) (lf 900827137522073616))))) (node (node (node (node (lf 9463472261) (lf 711652308504789016) (lf 137455329034356) (lf 9463472261)) (node (lf 7449468943) (lf 1144027563506122819) (lf 7449468943) (lf 7449468943)) (node (lf 102762974726248130400632900) (lf 74769340989448) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1056895) (lf 1108000964973576212) (lf 1056895) (lf 1056895))) (node (node (lf 43433863553039) (lf 1080949679992627228) (lf 43433863553039) (lf 43433863553039)) (node (lf 104465954168982) (lf 7895909108658213191704) (lf 104465954168982) (lf 104465954168982)) (node (lf 1794207) (lf 134149546344456) (lf 1794207) (lf 1794207)) (node (lf 3440927) (lf 9224416954439885979670) (lf 3440927) (lf 3440927))) (node (node (lf 118209782161559) (lf 981877083783847976) (lf 118209782161559) (lf 118209782161559)) (node (lf 8523341883) (lf 9297996769550045495326) (lf 8523341883) (lf 8523341883)) (node (lf 13503584177088541343790) (lf 78068681179150) (lf 13503584177088541343790) (lf 13503584177088541343790)) (node (lf 3359055) (lf 13288128548) (lf 3359055) (lf 3359055))) (node (node (lf 10671579287) (lf 1116999922052169780) (lf 10671579287) (lf 10671579287)) (node (lf 48933166964805) (lf 115454224113684) (lf 48933166964805) (lf 48933166964805)) (node (lf 1144050661371592886) (lf 891795194289242132) (lf 1144050661371592886) (lf 1144050661371592886)) (node (lf 3424633) (lf 1107993268392067122) (lf 3424633) (lf 3424633)))) (node (node (node (lf 92919001391241) (lf 900809545872900120) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288702993) (lf 1117010366271782998) (lf 3288702993) (lf 3288702993)) (node (lf 12618104419557713690646) (lf 8781325793804024987656) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3449251) (lf 9076491721079005593622) (lf 3449251) (lf 3449251))) (node (node (lf 113811198697611) (lf 819744752982736926) (lf 113811198697611) (lf 113811198697611)) (node (lf 12416639145) (lf 7600815246673852039192) (lf 12416639145) (lf 12416639145)) (node (lf 1990891) (lf 8781289767206029213708) (lf 1990891) (lf 1990891)) (node (lf 3424553) (lf 945840589646479386) (lf 3424553) (lf 3424553))) (node (node (lf 10268885128) (lf 918828892922937388) (lf 10268885128) (lf 10268885128)) (node (lf 17114325151) (lf 9371765739143089799212) (lf 17114325151) (lf 17114325151)) (node (lf 16175194345) (lf 8559982882616152113166) (lf 16175194345) (lf 16175194345)) (node (lf 3490135) (lf 1071984262045827108) (lf 3490135) (lf 3490135))) (node (node (lf 161631296618535) (lf 1080963977066709046) (lf 161631296618535) (lf 161631296618535)) (node (lf 127556839309448) (lf 115454224138273) (lf 127556839309448) (lf 127556839309448)) (node (lf 136905708437688) (lf 3355738132) (lf 136905708437688) (lf 136905708437688)) (node (lf 3359103) (lf 1108000964973576242) (lf 3359103) (lf 3359103)))) (node (node (node (lf 10403029131) (lf 1116982327987077144) (lf 10403029131) (lf 10403029131)) (node (lf 32439284441139) (lf 1144050655733727352) (lf 32439284441139) (lf 32439284441139)) (node (lf 5973385289) (lf 1098953083654012936) (lf 5973385289) (lf 5973385289)) (node (lf 3260687) (lf 1098960780235423766) (lf 3260687) (lf 3260687))) (node (node (lf 79724190736521) (lf 1080953531370700830) (lf 79724190736521) (lf 79724190736521)) (node (lf 94905178124558541550665754) (lf 8855148809891132719132) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136905372803241) (lf 76969169682444) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326259) (lf 134150754304026) (lf 3326259) (lf 3326259))) (node (node (lf 87421711769739) (lf 927837191689322542) (lf 87421711769739) (lf 87421711769739)) (node (lf 104466222612656) (lf 9371783759039157452854) (lf 104466222612656) (lf 104466222612656)) (node (lf 1675407239156768820) (lf 1107963581577871374) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3162467) (lf 135247849472038) (lf 3162467) (lf 3162467))) (node (node (lf 101166882300040) (lf 1116994970222878778) (lf 101166882300040) (lf 101166882300040)) (node (lf 13893165199) (lf 13153894433) (lf 13893165199) (lf 13893165199)) (node (lf 140204578660539) (lf 130849265991700) (lf 140204578660539) (lf 140204578660539)) (node (lf 702640711203520528) (lf 135253084520516) (lf 702640711203520528) (lf 702640711203520528)))) (node (node (node (lf 86321394720907) (lf 819744752848519196) (lf 86321394720907) (lf 86321394720907)) (node (lf 93091568025198314593222676) (lf 6420178585559972954128) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16846119067) (lf 945830694041829384) (lf 16846119067) (lf 16846119067)) (node (lf 3408153) (lf 7748524306153106620438) (lf 3408153) (lf 3408153))) (node (node (lf 1243039678521868309) (lf 878301994170105896) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 8389107757) (lf 7600815249972386922526) (lf 8389107757) (lf 8389107757)) (node (lf 16980517069) (lf 9224263826554996965388) (lf 16980517069) (lf 16980517069)) (node (lf 3260741) (lf 135247849373732) (lf 3260741) (lf 3260741))) (node (node (lf 85837127663781805736280084) (lf 837768497676632116) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 117111747289221) (lf 1044912086343491596) (lf 117111747289221) (lf 117111747289221)) (node (lf 69827109511223) (lf 130851414065166) (lf 69827109511223) (lf 69827109511223)) (node (lf 3342703) (lf 16375513126) (lf 3342703) (lf 3342703))) (node (node (lf 1342130966160048138) (lf 954875282128011340) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 1522266157712302146) (lf 5534662808028219293704) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 2089087) (lf 1107993268392067092) (lf 2089087) (lf 2089087)) (node (lf 954842291477438480) (lf 9076870049835984470086) (lf 954842291477438480) (lf 954842291477438480)))))) (node (node (node (node (node (lf 17314627594) (lf 981863889644314640) (lf 134154512400466) (lf 17314627594)) (node (lf 4094009381) (lf 1117004865827602499) (lf 4094009381) (lf 4094009381)) (node (lf 8929188018558074372242) (lf 7231763262812585050120) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 14093889002893308969022) (lf 1098987168514752532) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 112711552868493) (lf 927831143905607708) (lf 112711552868493) (lf 112711552868493)) (node (lf 16376103093) (lf 8043492064049366286352) (lf 16376103093) (lf 16376103093)) (node (lf 8389369947) (lf 107761266884616) (lf 8389369947) (lf 8389369947)) (node (lf 3195163) (lf 115458787917846) (lf 3195163) (lf 3195163))) (node (node (lf 47830836387863) (lf 918826693899681832) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091067) (lf 6641611579735509680158) (lf 16980091067) (lf 16980091067)) (node (lf 138554573144236) (lf 135249326424076) (lf 138554573144236) (lf 138554573144236)) (node (lf 3260743) (lf 115454224252964) (lf 3260743) (lf 3260743))) (node (node (lf 10537353356) (lf 918841538447507508) (lf 10537353356) (lf 10537353356)) (node (lf 1630279) (lf 78073983025166) (lf 1630279) (lf 1630279)) (node (lf 1684412239320891446) (lf 9076743918260092289038) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 3506545) (lf 1108000964973576230) (lf 3506545) (lf 3506545)))) (node (node (node (lf 40133852274697) (lf 774708756306296856) (lf 9224471030620763357266) (lf 40133852274697)) (node (lf 104465417232526) (lf 1080980469741125716) (lf 104465417232526) (lf 104465417232526)) (node (lf 14295908548) (lf 945830694041583624) (lf 14295908548) (lf 14295908548)) (node (lf 3187075) (lf 1099009158747635732) (lf 3187075) (lf 3187075))) (node (node (lf 9961448981879765196810) (lf 1144000075715338268) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1515577) (lf 6420178589958019465240) (lf 1515577) (lf 1515577)) (node (lf 1695903) (lf 9003056017858387312648) (lf 1695903) (lf 1695903)) (node (lf 3195173) (lf 9224480004834669281302) (lf 3195173) (lf 3195173))) (node (node (lf 963870386017198226) (lf 1116985074618228776) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8523341871) (lf 9371756729744811786280) (lf 8523341871) (lf 8523341871)) (node (lf 132507191861423) (lf 1107963581577723918) (lf 132507191861423) (lf 132507191861423)) (node (lf 3195219) (lf 1107994367903711268) (lf 3195219) (lf 3195219))) (node (node (lf 10671546511) (lf 1144021519816441908) (lf 10671546511) (lf 10671546511)) (node (lf 57729259970569) (lf 10066599958) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528440295513) (lf 1107967979624251412) (lf 66528440295513) (lf 66528440295513)) (node (lf 3219847) (lf 1071965570347876402) (lf 3219847) (lf 3219847)))) (node (node (node (lf 900803498022609028) (lf 927831143637172248) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11879702701) (lf 1117012562409111619) (lf 11879702701) (lf 11879702701)) (node (lf 118211661586583) (lf 84671522357256) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211529) (lf 10066624534) (lf 3211529) (lf 3211529))) (node (node (lf 927837191354318991) (lf 900809546275553310) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16711622837) (lf 6715425574329711493144) (lf 16711622837) (lf 16711622837)) (node (lf 133056612024482) (lf 9395404812) (lf 133056612024482) (lf 133056612024482)) (node (lf 3195179) (lf 8560172040397571784730) (lf 3195179) (lf 3195179))) (node (node (lf 32437673631771) (lf 963864889196724268) (lf 32437673631771) (lf 32437673631771)) (node (lf 499745) (lf 7600896323561772761134) (lf 499745) (lf 499745)) (node (lf 16577896691) (lf 9529753614) (lf 16577896691) (lf 16577896691)) (node (lf 3473755) (lf 1126030756914511908) (lf 3473755) (lf 3473755))) (node (node (lf 31338833174565) (lf 900822190994817082) (lf 31338833174565) (lf 31338833174565)) (node (lf 1495245659191222284) (lf 108856349081633) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 69827377979483) (lf 127550328438804) (lf 69827377979483) (lf 69827377979483)) (node (lf 3539327) (lf 1108016358136594482) (lf 3539327) (lf 3539327)))) (node (node (node (lf 24740152582155) (lf 1143997876692082712) (lf 24740152582155) (lf 24740152582155)) (node (lf 31339638579237) (lf 6198790635077291409424) (lf 31339638579237) (lf 31339638579237)) (node (lf 8120901657) (lf 891787497707978760) (lf 8120901657) (lf 8120901657)) (node (lf 3490065) (lf 945838390623223830) (lf 3490065) (lf 3490065))) (node (node (lf 96766755192968) (lf 1144003926154002462) (lf 96766755192968) (lf 96766755192968)) (node (lf 137451571470490) (lf 6862999529118679597084) (lf 137451571470490) (lf 137451571470490)) (node (lf 131957033337000) (lf 1107962482066243596) (lf 131957033337000) (lf 131957033337000)) (node (lf 3391803) (lf 9224317877447106904090) (lf 3391803) (lf 3391803))) (node (node (lf 102814874558603) (lf 963877534318641198) (lf 102814874558603) (lf 102814874558603)) (node (lf 1614019) (lf 8043735291414593568844) (lf 1614019) (lf 1614019)) (node (lf 139104933028053) (lf 107761669537806) (lf 139104933028053) (lf 139104933028053)) (node (lf 3342691) (lf 1071964470836232230) (lf 3342691) (lf 3342691))) (node (node (lf 3154485259) (lf 954873083104755784) (lf 3154485259) (lf 3154485259)) (node (lf 5436465225) (lf 14093533217) (lf 5436465225) (lf 5436465225)) (node (lf 2072701) (lf 108856349179924) (lf 2072701) (lf 2072701)) (node (lf 878294295977984016) (lf 9224444001326417690692) (lf 878294295977984016) (lf 878294295977984016))))) (node (node (node (node (lf 1597573) (lf 1116971880478695440) (lf 134155988795496) (lf 1597573)) (node (lf 103365905588364) (lf 963883583041880142) (lf 103365905588364) (lf 103365905588364)) (node (lf 48933972369477) (lf 8559928836122088685576) (lf 48933972369477) (lf 48933972369477)) (node (lf 17114816751) (lf 15570108436) (lf 17114816751) (lf 17114816751))) (node (node (lf 7527046280383705464964) (lf 954870333855924252) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34638307680279) (lf 6198808653873847435288) (lf 34638307680279) (lf 34638307680279)) (node (lf 6241820701) (lf 9224254817156718952456) (lf 6241820701) (lf 6241820701)) (node (lf 3375389) (lf 135249997512726) (lf 3375389) (lf 3375389))) (node (node (lf 1252047977422454807) (lf 927833887450095656) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12684992669) (lf 7379508364282998194206) (lf 12684992669) (lf 12684992669)) (node (lf 1957999) (lf 9076842996352382992396) (lf 1957999) (lf 1957999)) (node (lf 3457353) (lf 135247849472036) (lf 3457353) (lf 3457353))) (node (node (lf 17044242358287) (lf 963869287243235380) (lf 17044242358287) (lf 17044242358287)) (node (lf 1468220762757849154) (lf 1044913185855119374) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 140204444672215) (lf 9076870019049658892302) (lf 140204444672215) (lf 140204444672215)) (node (lf 3309941) (lf 1126030756914511910) (lf 3309941) (lf 3309941)))) (node (node (node (lf 1188989886728896521) (lf 810737553325326360) (lf 9224471046013926146158) (lf 1188989886728896521)) (node (lf 130854635823246) (lf 1135023665269669972) (lf 130854635823246) (lf 130854635823246)) (node (lf 1761367) (lf 1125974681820758024) (lf 1761367) (lf 1761367)) (node (lf 3260675) (lf 1126034055449444372) (lf 3260675) (lf 3260675))) (node (node (lf 87420906365067) (lf 878296495940796446) (lf 87420906365067) (lf 87420906365067)) (node (lf 8120639543) (lf 7600770210677578252312) (lf 8120639543) (lf 8120639543)) (node (lf 1056861) (lf 9076897037348888281096) (lf 1056861) (lf 1056861)) (node (lf 3326245) (lf 10335076378) (lf 3326245) (lf 3326245))) (node (node (lf 31337759301653) (lf 783720904101576748) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819325087) (lf 8043681228427855724584) (lf 12819325087) (lf 12819325087)) (node (lf 1144046262788145326) (lf 675618012786769934) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3342675) (lf 15972810788) (lf 3342675) (lf 3342675))) (node (node (lf 270361) (lf 918834390481076278) (lf 270361) (lf 270361)) (node (lf 110514274869385) (lf 891797393312587802) (lf 110514274869385) (lf 110514274869385)) (node (lf 113643749955258445145505848) (lf 891797393312530452) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 3375485) (lf 14093533234) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1006739467) (lf 954870333587488792) (lf 1006739467) (lf 1006739467)) (node (lf 11879686313) (lf 1144034165206794330) (lf 11879686313) (lf 11879686313)) (node (lf 16577650839) (lf 74770146426888) (lf 16577650839) (lf 16577650839)) (node (lf 3178765) (lf 1125982378402283542) (lf 3178765) (lf 3178765))) (node (node (lf 44531361898505) (lf 954852741804097566) (lf 44531361898505) (lf 44531361898505)) (node (lf 9150418326558640242840) (lf 6346391615862070296604) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 62129453998121) (lf 7231799293808627335180) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326251) (lf 9224254827052323602458) (lf 3326251) (lf 3326251))) (node (node (lf 50029859659787) (lf 1144008874291871788) (lf 50029859659787) (lf 50029859659787)) (node (lf 96718788214909369626001440) (lf 9371765743541136310324) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16577880275) (lf 882783596853903374) (lf 16577880275) (lf 16577880275)) (node (lf 3375457) (lf 107756703334438) (lf 3375457) (lf 3375457))) (node (node (lf 57727112224777) (lf 954865386523361338) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695823) (lf 130849265991713) (lf 1695823) (lf 1695823)) (node (lf 69827243499579) (lf 137447141048340) (lf 69827243499579) (lf 69827243499579)) (node (lf 100066497421366) (lf 108864805060676) (lf 100066497421366) (lf 100066497421366)))) (node (node (node (lf 42333143965709) (lf 756694358065217564) (lf 42333143965709) (lf 42333143965709)) (node (lf 29140480991253) (lf 6862873421732043227152) (lf 29140480991253) (lf 29140480991253)) (node (lf 67626072694811) (lf 1071931485487153160) (lf 67626072694811) (lf 67626072694811)) (node (lf 3326229) (lf 7305793441184017317910) (lf 3326229) (lf 3326229))) (node (node (lf 14161240211) (lf 783718705078321192) (lf 14161240211) (lf 14161240211)) (node (lf 4094124077) (lf 7822338307344378200092) (lf 4094124077) (lf 4094124077)) (node (lf 909419) (lf 1107962482066341900) (lf 909419) (lf 909419)) (node (lf 3440961) (lf 107756703236132) (lf 3440961) (lf 3440961))) (node (node (lf 120409073901723) (lf 1116988376039227438) (lf 120409073901723) (lf 120409073901723)) (node (lf 46734412161093) (lf 9127862280) (lf 46734412161093) (lf 46734412161093)) (node (lf 1135043461982863572) (lf 108861181181966) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 3309929) (lf 1044943972181000230) (lf 3309929) (lf 3309929))) (node (node (lf 7181017099) (lf 981894680869027912) (lf 7181017099) (lf 7181017099)) (node (lf 7583965261) (lf 15972810785) (lf 7583965261) (lf 7583965261)) (node (lf 114852675792889672658288700) (lf 130849266090004) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (node (lf 819744752043212816) (lf 134153707094086) (lf 819744752043212816) (lf 819744752043212816))))) (node (node (node (node (lf 1335443) (lf 702645109250031640) (lf 135255903092846) (lf 1335443)) (node (lf 4228243495) (lf 1117005965339246659) (lf 4228243495) (lf 4228243495)) (node (lf 46734814781461) (lf 675614712372822024) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204310388927) (lf 16778215444) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1171471) (lf 981870486714081308) (lf 1171471) (lf 1171471)) (node (lf 65424633159703) (lf 6862891440528599253016) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794263) (lf 115457848393736) (lf 1794263) (lf 1794263)) (node (lf 3522845) (lf 9076743922658138800150) (lf 3522845) (lf 3522845))) (node (node (lf 100615582834835) (lf 963862685005930536) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228341815) (lf 6863008537417445982238) (lf 4228341815) (lf 4228341815)) (node (lf 62129856700463) (lf 9224470992137856385036) (lf 62129856700463) (lf 62129856700463)) (node (lf 3391821) (lf 945863679390810148) (lf 3391821) (lf 3391821))) (node (node (lf 10551816850933027127310) (lf 981891933230809140) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 117661570228418) (lf 2416189460) (lf 117661570228418) (lf 117661570228418)) (node (lf 1144050661371822294) (lf 82465922400276) (lf 1144050661371822294) (lf 1144050661371822294)) (node (lf 3277175) (lf 13153894450) (lf 3277175) (lf 3277175)))) (node (node (node (lf 110510650499205) (lf 878301993096364056) (lf 110510650499205) (lf 110510650499205)) (node (lf 3288719377) (lf 981902377450422358) (lf 3288719377) (lf 3288719377)) (node (lf 65426781003799) (lf 7305586267904576503816) (lf 65426781003799) (lf 65426781003799)) (node (lf 3326211) (lf 693636809342795798) (lf 3326211) (lf 3326211))) (node (node (lf 113810124972175) (lf 810737553727979550) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825541145) (lf 6715371531134182948888) (lf 3825541145) (lf 3825541145)) (node (lf 12987084339227268874272) (lf 7231763265011608305676) (lf 12987084339227268874272) (lf 12987084339227268874272)) (node (lf 3309863) (lf 882790193923768346) (lf 3309863) (lf 3309863))) (node (node (lf 84628054252200188107210760) (lf 878304193461829676) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 17114325175) (lf 9372062974519473537064) (lf 17114325175) (lf 17114325175)) (node (lf 13577380161132323012656) (lf 8781325797102559870990) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3359063) (lf 1098993765584617508) (lf 3359063) (lf 3359063))) (node (node (lf 160532187643941) (lf 963877534855512118) (lf 160532187643941) (lf 160532187643941)) (node (lf 110514207752328) (lf 3355738145) (lf 110514207752328) (lf 110514207752328)) (node (lf 136905775456441) (lf 1098962979258581012) (lf 136905775456441) (lf 136905775456441)) (node (lf 3473789) (lf 16509747250) (lf 3473789) (lf 3473789)))) (node (node (node (lf 122891) (lf 981874339165716504) (lf 122891) (lf 122891)) (node (lf 16174686377) (lf 1144046255204073539) (lf 16174686377) (lf 16174686377)) (node (lf 5973401673) (lf 945830694041714696) (lf 5973401673) (lf 5973401673)) (node (lf 3162383) (lf 945838390623125526) (lf 3162383) (lf 3162383))) (node (node (lf 82209907429036952849072140) (lf 963877533244899358) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8254873651) (lf 7379409283991684235292) (lf 8254873651) (lf 8254873651)) (node (lf 1621357445551554600) (lf 84671790792716) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3227955) (lf 115459056353306) (lf 3227955) (lf 3227955))) (node (node (lf 10404369013426366930954) (lf 900815593925050414) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1548473) (lf 8043735278220454035508) (lf 1548473) (lf 1548473)) (node (lf 68727597867061) (lf 1044913185855160334) (lf 68727597867061) (lf 68727597867061)) (node (lf 3490145) (lf 127550328553510) (lf 3490145) (lf 3490145))) (node (node (lf 89464347826477860678565896) (lf 981891933633462330) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1504262754050629646) (lf 135247849472033) (lf 1504262754050629646) (lf 1504262754050629646)) (node (lf 140204713140443) (lf 311316) (lf 140204713140443) (lf 140204713140443)) (node (lf 684626312694005776) (lf 127556503011396) (lf 684626312694005776) (lf 684626312694005776)))) (node (node (node (lf 9887797112474236461066) (lf 783712101566103580) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 64324987297813) (lf 9371648630159615164432) (lf 64324987297813) (lf 64324987297813)) (node (lf 1558312547454246938) (lf 882780298319118344) (lf 1558312547454246938) (lf 1558312547454246938)) (node (lf 3293463) (lf 9076680872263355498518) (lf 3293463) (lf 3293463))) (node (node (lf 46732801155093) (lf 810740296400142376) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094074909) (lf 6715371534432717832222) (lf 4094074909) (lf 4094074909)) (node (lf 16846282987) (lf 108861046964236) (lf 16846282987) (lf 16846282987)) (node (lf 3547567) (lf 127550328455204) (lf 3547567) (lf 3547567))) (node (node (lf 8043618172539877081226) (lf 819754099167117364) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 117111747322053) (lf 76968230133772) (lf 117111747322053) (lf 117111747322053)) (node (lf 1135043461982617780) (lf 9224263827654508593166) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 3260783) (lf 14093533222) (lf 3260783) (lf 3260783))) (node (node (lf 7181131787) (lf 1144024267454660680) (lf 7181131787) (lf 7181131787)) (node (lf 1728595) (lf 630578715964833800) (lf 1728595) (lf 1728595)) (node (lf 16980598973) (lf 13153894420) (lf 16980598973) (lf 16980598973)) (node (lf 918823943845543952) (lf 8781695123058330501190) (lf 918823943845543952) (lf 918823943845543952))))) (node (node (node (node (lf 13221568645) (lf 878288798956634136) (lf 137455463252086) (lf 13221568645)) (node (lf 61026049777679) (lf 963886879429279828) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762089264516544363790356) (lf 74770146295816) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1056893) (lf 1126015363751493652) (lf 1056893) (lf 1056893))) (node (node (lf 25840603750411) (lf 1116978477548462108) (lf 25840603750411) (lf 25840603750411)) (node (lf 135252682408119) (lf 8855139800492854706200) (lf 135252682408119) (lf 135252682408119)) (node (lf 1761487) (lf 135249057988616) (lf 1761487) (lf 1761487)) (node (lf 3473695) (lf 9003083047152732979222) (lf 3473695) (lf 3473695))) (node (node (lf 100615985488019) (lf 981891932425502760) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309039) (lf 7896107270340352737310) (lf 4228309039) (lf 4228309039)) (node (lf 13503584176538449985582) (lf 891790796242714638) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3408207) (lf 945864778902454308) (lf 3408207) (lf 3408207))) (node (node (lf 105014032031887) (lf 1135006073083625524) (lf 105014032031887) (lf 105014032031887)) (node (lf 57729259987013) (lf 134148203487252) (lf 57729259987013) (lf 57729259987013)) (node (lf 1144050111280234678) (lf 10066509844) (lf 1144050111280234678) (lf 1144050111280234678)) (node (lf 3449251) (lf 1126007667169984562) (lf 3449251) (lf 3449251)))) (node (node (node (lf 110511187435657) (lf 900803493190197272) (lf 110511187435657) (lf 110511187435657)) (node (lf 7583703085) (lf 1117010363385823299) (lf 7583703085) (lf 7583703085)) (node (lf 14430134471) (lf 9002686722688942260232) (lf 14430134471) (lf 14430134471)) (node (lf 3482023) (lf 9224065673668950442006) (lf 3482023) (lf 3482023))) (node (node (lf 113811198828687) (lf 819741998096760862) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416639129) (lf 7822176175558769311768) (lf 12416639129) (lf 12416639129)) (node (lf 1925315) (lf 9076437672385918910476) (lf 1925315) (lf 1925315)) (node (lf 3457321) (lf 1107970178647736346) (lf 3457321) (lf 3457321))) (node (node (lf 12349284502) (lf 918841537910636588) (lf 12349284502) (lf 12349284502)) (node (lf 9371806279240076607646) (lf 9371864818334892130348) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16175194289) (lf 9224065669270903930894) (lf 16175194289) (lf 16175194289)) (node (lf 3293529) (lf 1108013059601661988) (lf 3293529) (lf 3293529))) (node (node (lf 161631833489447) (lf 1116992774085738550) (lf 161631833489447) (lf 161631833489447)) (node (lf 1679437) (lf 130849265975329) (lf 1679437) (lf 1679437)) (node (lf 136905708339384) (lf 107756703219732) (lf 136905708339384) (lf 136905708339384)) (node (lf 3383707) (lf 1071984262045827122) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10403045515) (lf 1116976278525206552) (lf 10403045515) (lf 10403045515)) (node (lf 168228903354419) (lf 1144050653250650179) (lf 168228903354419) (lf 168228903354419)) (node (lf 8120901717) (lf 1107960283042971656) (lf 8120901717) (lf 8120901717)) (node (lf 3293455) (lf 1107967979624382486) (lf 3293455) (lf 3293455))) (node (node (lf 97316511015049) (lf 1116982328389730334) (lf 97316511015049) (lf 97316511015049)) (node (lf 138001394393243) (lf 9150296715071022415900) (lf 138001394393243) (lf 138001394393243)) (node (lf 132506789159081) (lf 9395535884) (lf 132506789159081) (lf 132506789159081)) (node (lf 3391797) (lf 135250265948186) (lf 3391797) (lf 3391797))) (node (node (lf 102815008792731) (lf 927848737299611694) (lf 102815008792731) (lf 102815008792731)) (node (lf 1597507) (lf 7896107283534492270646) (lf 1597507) (lf 1597507)) (node (lf 1675405039931916340) (lf 9529868302) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3195235) (lf 891820483057057830) (lf 3195235) (lf 3195235))) (node (node (lf 127555698294953) (lf 1135009371618508858) (lf 127555698294953) (lf 127555698294953)) (node (lf 131405532684431) (lf 945863679390810145) (lf 131405532684431) (lf 131405532684431)) (node (lf 9372081034555501134042) (lf 134148203528212) (lf 9372081034555501134042) (lf 9372081034555501134042)) (node (lf 734173610343907344) (lf 137452107808836) (lf 734173610343907344) (lf 734173610343907344)))) (node (node (node (lf 95117487743115) (lf 837759151358033948) (lf 95117487743115) (lf 95117487743115)) (node (lf 12617973941) (lf 6641539514444890226704) (lf 12617973941) (lf 12617973941)) (node (lf 138003407855771) (lf 1044909887320375304) (lf 138003407855771) (lf 138003407855771)) (node (lf 3424537) (lf 8560181045397803286550) (lf 3424537) (lf 3424537))) (node (node (lf 1243039680132481045) (lf 837761900606865448) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 8389107741) (lf 7895963155152276619294) (lf 8389107741) (lf 8389107741)) (node (lf 16980517037) (lf 115458116829196) (lf 16980517037) (lf 16980517037)) (node (lf 3293509) (lf 137447141064740) (lf 3293509) (lf 3293509))) (node (node (lf 85837127663781805736280076) (lf 878304193998700596) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 954875284611965122) (lf 1071933684510367756) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 66528440148023) (lf 134149948997646) (lf 66528440148023) (lf 66528440148023)) (node (lf 3375473) (lf 16509747238) (lf 3375473) (lf 3375473))) (node (node (lf 1342130966965354506) (lf 954875284275494988) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 1522266157846519874) (lf 5682236760618164142088) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 69827243729007) (lf 1126007667169984532) (lf 69827243729007) (lf 69827243729007)) (node (lf 954870333050617872) (lf 9224471024023693590598) (lf 954870333050617872) (lf 954870333050617872)))))) (node (node (node (node (node (lf 1138821) (lf 981891930814890000) (lf 135254024044626) (lf 1138821)) (node (lf 3020201997) (lf 1144026466477916236) (lf 3020201997) (lf 3020201997)) (node (lf 8929206032956583854226) (lf 7305550239107557474312) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 140204578889967) (lf 1107994367903711252) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 112711552966797) (lf 927827290380328988) (lf 112711552966797) (lf 112711552966797)) (node (lf 1499191) (lf 9297870661063897497616) (lf 1499191) (lf 1499191)) (node (lf 6241869853) (lf 8560172030501967134728) (lf 6241869853) (lf 6241869853)) (node (lf 3244315) (lf 127553416003606) (lf 3244315) (lf 3244315))) (node (node (lf 47832447000599) (lf 918826688061136936) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058221) (lf 6862972508620426952734) (lf 12685058221) (lf 12685058221)) (node (lf 131957100478636) (lf 137448349712396) (lf 131957100478636) (lf 131957100478636)) (node (lf 3293511) (lf 127550328553508) (lf 3293511) (lf 3293511))) (node (node (lf 12617752730) (lf 927840490224205876) (lf 12617752730) (lf 12617752730)) (node (lf 47834058006599) (lf 891790796242821134) (lf 47834058006599) (lf 47834058006599)) (node (lf 1684415537855774774) (lf 8781695092272004923406) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 3539313) (lf 1126015363751493670) (lf 3539313) (lf 3539313)))) (node (node (node (lf 40134926016521) (lf 878296495538143256) (lf 9003083092232709718120) (lf 40134926016521)) (node (lf 130854635831471) (lf 1117009266760155220) (lf 130854635831471) (lf 130854635831471)) (node (lf 16376307922) (lf 1044909887320129544) (lf 16376307922) (lf 16376307922)) (node (lf 3195139) (lf 1108016358136594452) (lf 3195139) (lf 3195139))) (node (node (lf 9961593097067841052682) (lf 756694358199435294) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 3825655861) (lf 6641539518842936737816) (lf 3825655861) (lf 3825655861)) (node (lf 2089119) (lf 9076842994153359736840) (lf 2089119) (lf 2089119)) (node (lf 3227941) (lf 10335059994) (lf 3227941) (lf 3227941))) (node (node (lf 963870386419851410) (lf 1134999476013858856) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8523341855) (lf 7896026211044618059816) (lf 8523341855) (lf 8523341855)) (node (lf 1144046262788374734) (lf 5682272792713718054926) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3227987) (lf 1126008766681628708) (lf 3227987) (lf 3227987))) (node (node (lf 855771350710796430) (lf 837769597188259894) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 99135754527527676485877828) (lf 1107967979624341526) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528306077753) (lf 1125982378402168852) (lf 66528306077753) (lf 66528306077753)) (node (lf 3244411) (lf 1098987168514752562) (lf 3244411) (lf 3244411)))) (node (node (node (lf 900812294115631236) (lf 927825091357073432) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 11879702697) (lf 1135026963804553306) (lf 11879702697) (lf 11879702697)) (node (lf 135804116164759) (lf 8559982879317617229832) (lf 135804116164759) (lf 135804116164759)) (node (lf 3227913) (lf 945838390623109142) (lf 3227913) (lf 3227913))) (node (node (lf 927837191354310794) (lf 900827138461597726) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12416524441) (lf 7896017195049270280216) (lf 12416524441) (lf 12416524441)) (node (lf 1908841) (lf 1098955282677137420) (lf 1908841) (lf 1908841)) (node (lf 3244331) (lf 8781532969282489057306) (lf 3244331) (lf 3244331))) (node (node (lf 50029859676187) (lf 981879287706239020) (lf 50029859676187) (lf 50029859676187)) (node (lf 466993) (lf 9371864819434403758126) (lf 466993) (lf 466993)) (node (lf 16846332147) (lf 1044913185855143950) (lf 16846332147) (lf 16846332147)) (node (lf 3490139) (lf 1108019656671526948) (lf 3490139) (lf 3490139))) (node (node (lf 22542605918217) (lf 900827140340645946) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249052440094493409292) (lf 311329) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 69827377979451) (lf 130849265975316) (lf 69827377979451) (lf 69827377979451)) (node (lf 89620398759960) (lf 1126030756914511922) (lf 89620398759960) (lf 89620398759960)))) (node (node (node (lf 42332338626571) (lf 734173611149213724) (lf 42332338626571) (lf 42332338626571)) (node (lf 33538661834789) (lf 6346364587667236257808) (lf 33538661834789) (lf 33538661834789)) (node (lf 103972048106303450790821912) (lf 9127116808) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3178773) (lf 1071939182068645910) (lf 3178773) (lf 3178773))) (node (node (lf 96766755176584) (lf 1144001175226966046) (lf 96766755176584) (lf 96766755176584)) (node (lf 137451705688218) (lf 8043591149838238384156) (lf 137451705688218) (lf 137451705688218)) (node (lf 136355079848104) (lf 882782497342373900) (lf 136355079848104) (lf 136355079848104)) (node (lf 3350935) (lf 9224416956638909235226) (lf 3350935) (lf 3350935))) (node (node (lf 120407060603019) (lf 981880387217866798) (lf 120407060603019) (lf 120407060603019)) (node (lf 1630403) (lf 74769206878216) (lf 1630403) (lf 1630403)) (node (lf 139104933028021) (lf 8781532962685419290638) (lf 139104933028021) (lf 139104933028021)) (node (lf 3178857) (lf 1098986069003108390) (lf 3178857) (lf 3178857))) (node (node (lf 7181033517) (lf 954873085252239432) (lf 7181033517) (lf 7181033517)) (node (lf 7583965263) (lf 14093918290) (lf 7583965263) (lf 7583965263)) (node (lf 68727732084797) (lf 409620) (lf 68727732084797) (lf 68727732084797)) (node (lf 774708755769425936) (lf 115462009143366) (lf 774708755769425936) (lf 774708755769425936))))) (node (node (node (node (lf 1204363) (lf 1134996725959720976) (lf 135255500439656) (lf 1204363)) (node (lf 1433647) (lf 981897979403911246) (lf 1433647) (lf 1433647)) (node (lf 51132995625029) (lf 8781289765007005958152) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204578824383) (lf 15972810772) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 7527046286980976582794) (lf 963859940924637212) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 30239992635415) (lf 6346382606463792283672) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389369933) (lf 108860778528776) (lf 8389369933) (lf 8389369933)) (node (lf 3391773) (lf 137449020801046) (lf 3391773) (lf 3391773))) (node (node (lf 1252047979033067543) (lf 954855490918711336) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16980091053) (lf 7600869293167915466782) (lf 16980091053) (lf 16980091053)) (node (lf 62129856929871) (lf 9003083041655174840332) (lf 62129856929871) (lf 62129856929871)) (node (lf 3490121) (lf 137447141163044) (lf 3490121) (lf 3490121))) (node (node (lf 34636696870935) (lf 963869282075697204) (lf 34636696870935) (lf 34636696870935)) (node (lf 963883583378350274) (lf 1071934784021995534) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 140204444672183) (lf 9224443971639603740686) (lf 140204444672183) (lf 140204444672183)) (node (lf 3342709) (lf 1108019656671526950) (lf 3342709) (lf 3342709)))) (node (node (node (lf 1188989886728962057) (lf 810731500307120152) (lf 9224480056511715786868) (lf 1188989886728962057)) (node (lf 1450033) (lf 1144030864524427348) (lf 1450033) (lf 1450033)) (node (lf 48934106587207) (lf 675614713312362504) (lf 48934106587207) (lf 48934106587207)) (node (lf 3285391) (lf 1126035154961088532) (lf 3285391) (lf 3285391))) (node (node (lf 96216999387275) (lf 783715955963707422) (lf 96216999387275) (lf 96216999387275)) (node (lf 3825639465) (lf 7895918115857467949080) (lf 3825639465) (lf 3825639465)) (node (lf 761889) (lf 9224470989938833129480) (lf 761889) (lf 761889)) (node (lf 3162407) (lf 1098962979258679322) (lf 3162407) (lf 3162407))) (node (node (lf 48929945329673) (lf 810742501865848876) (lf 48929945329673) (lf 48929945329673)) (node (lf 17114325179) (lf 7822338313941447966760) (lf 17114325179) (lf 17114325179)) (node (lf 1144045712696787118) (lf 7231799294908138962958) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3391829) (lf 16375513124) (lf 3391829) (lf 3391829))) (node (node (lf 270353) (lf 927841589735833654) (lf 270353) (lf 270353)) (node (lf 128106595147913) (lf 10335035418) (lf 128106595147913) (lf 128106595147913)) (node (lf 113643749955257345633878072) (lf 10334978068) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 3391869) (lf 15570108466) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1812045835) (lf 963859940656201752) (lf 1812045835) (lf 1812045835)) (node (lf 11879686289) (lf 1117024659922944112) (lf 11879686289) (lf 11879686289)) (node (lf 135804116066455) (lf 882780298319003656) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195149) (lf 82466727837718) (lf 3195149) (lf 3195149))) (node (node (lf 44531361882121) (lf 954870333990141982) (lf 44531361882121) (lf 44531361882121)) (node (lf 1531963) (lf 6420178592157042720796) (lf 1531963) (lf 1531963)) (node (lf 66527500509225) (lf 82472767504396) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359023) (lf 108861986488346) (lf 3359023) (lf 3359023))) (node (node (lf 50031738740763) (lf 810743601377476654) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564861) (lf 7822257255745224917044) (lf 1564861) (lf 1564861)) (node (lf 16846315731) (lf 891790796242862094) (lf 16846315731) (lf 16846315731)) (node (lf 3408225) (lf 108856349179942) (lf 3408225) (lf 3408225))) (node (node (lf 57727649128457) (lf 963872585778118714) (lf 57727649128457) (lf 57727649128457)) (node (lf 61028197523471) (lf 108856349179937) (lf 61028197523471) (lf 61028197523471)) (node (lf 13946306041455445884986) (lf 3355754516) (lf 13946306041455445884986) (lf 13946306041455445884986)) (node (lf 117658683621443) (lf 8560181070686570725444) (lf 117658683621443) (lf 117658683621443)))) (node (node (node (lf 42334217707533) (lf 878294296783290396) (lf 42334217707533) (lf 42334217707533)) (node (lf 64324987412517) (lf 7600743184681767469072) (lf 64324987412517) (lf 64324987412517)) (node (lf 1558312547454246994) (lf 1098953083654029320) (lf 1558312547454246994) (lf 1558312547454246994)) (node (lf 3162391) (lf 107762206408726) (lf 3162391) (lf 3162391))) (node (node (lf 115459056910483) (lf 783718698635870248) (lf 115459056910483) (lf 115459056910483)) (node (lf 4094124061) (lf 8043699236229295472668) (lf 4094124061) (lf 4094124061)) (node (lf 1007723) (lf 1125976880844259340) (lf 1007723) (lf 1007723)) (node (lf 3473729) (lf 108856349081636) (lf 3473729) (lf 3473729))) (node (node (lf 6862900449933387776138) (lf 1116988373153112110) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1459208065542299714) (lf 1044909887320236040) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1135043461982863540) (lf 7748524301755060109326) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 3342697) (lf 1071965570347876390) (lf 3342697) (lf 3342697))) (node (node (lf 3959808011) (lf 1080973872671359048) (lf 3959808011) (lf 3959808011)) (node (lf 7583965257) (lf 16778215457) (lf 7583965257) (lf 7583965257)) (node (lf 14020102025499227422780) (lf 134148203626516) (lf 14020102025499227422780) (lf 14020102025499227422780)) (node (lf 837759150552727568) (lf 135253218738246) (lf 837759150552727568) (lf 837759150552727568))))) (node (node (node (node (lf 1597587) (lf 878287699444989976) (lf 137454926381166) (lf 1597587)) (node (lf 3154436111) (lf 1135020366734786638) (lf 3154436111) (lf 3154436111)) (node (lf 64327135158293) (lf 693629111150739464) (lf 64327135158293) (lf 64327135158293)) (node (lf 17114783935) (lf 1071972167417741332) (lf 17114783935) (lf 17114783935))) (node (node (lf 25840603766799) (lf 981891931620196380) (lf 25840603766799) (lf 25840603766799)) (node (lf 93696104730989123407757334) (lf 7379400274593406222360) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1794255) (lf 127552476479496) (lf 1794255) (lf 1794255)) (node (lf 3359007) (lf 9224317875248083648534) (lf 3359007) (lf 3359007))) (node (node (lf 100615985504407) (lf 963877533915988008) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228341807) (lf 7379517371482252951582) (lf 4228341807) (lf 4228341807)) (node (lf 69826438094895) (lf 675618010907705358) (lf 69826438094895) (lf 69826438094895)) (node (lf 3457357) (lf 1044942872669356068) (lf 3457357) (lf 3457357))) (node (node (lf 10551816850933027094542) (lf 1080962877555081268) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 1646665) (lf 8657354772) (lf 1646665) (lf 1646665)) (node (lf 1144050661371822262) (lf 82466727706644) (lf 1144050661371822262) (lf 1144050661371822262)) (node (lf 3309943) (lf 1044942872669356082) (lf 3309943) (lf 3309943)))) (node (node (node (lf 92919001325701) (lf 837759151089598488) (lf 92919001325701) (lf 92919001325701)) (node (lf 7583703087) (lf 981902379597906006) (lf 7583703087) (lf 7583703087)) (node (lf 65426780905495) (lf 82472499068936) (lf 65426780905495) (lf 65426780905495)) (node (lf 3350935) (lf 84672461881366) (lf 3350935) (lf 3350935))) (node (node (lf 113811198713999) (lf 810734798842003486) (lf 113811198713999) (lf 113811198713999)) (node (lf 8120639513) (lf 7379454317788934766616) (lf 8120639513) (lf 8120639513)) (node (lf 876611) (lf 78074720927756) (lf 876611) (lf 876611)) (node (lf 3326247) (lf 891797393312727066) (lf 3326247) (lf 3326247))) (node (node (lf 84628054252200188107194376) (lf 900814494413422636) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819226783) (lf 9371729710346070769708) (lf 12819226783) (lf 12819226783)) (node (lf 111225898279995991730552880) (lf 9076473702282449567758) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3424599) (lf 1108000964973576228) (lf 3424599) (lf 3424599))) (node (node (lf 160532187676709) (lf 981884785264377910) (lf 160532187676709) (lf 160532187676709)) (node (lf 1044945627757707400) (lf 107756703219745) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136905641238713) (lf 1125984577425457172) (lf 136905641238713) (lf 136905641238713)) (node (lf 3506557) (lf 16778215474) (lf 3506557) (lf 3506557)))) (node (node (node (lf 221195) (lf 981868287690825752) (lf 221195) (lf 221195)) (node (lf 16174686353) (lf 1135043456478969976) (lf 16174686353) (lf 16174686353)) (node (lf 8120901719) (lf 1044909887320260616) (lf 8120901719) (lf 8120901719)) (node (lf 3211535) (lf 1044917583901671446) (lf 3211535) (lf 3211535))) (node (node (lf 82209907429036952849072136) (lf 981874339568369694) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 67623924949019) (lf 7600770212876601507868) (lf 67623924949019) (lf 67623924949019)) (node (lf 1621361843598065704) (lf 8559982881516640485388) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3277107) (lf 127553684439066) (lf 3277107) (lf 3277107))) (node (node (lf 10404369013426501148682) (lf 900827139535339566) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1548465) (lf 8043618185729653817398) (lf 1548465) (lf 1548465)) (node (lf 66528305913909) (lf 1071934784022036494) (lf 66528305913909) (lf 66528305913909)) (node (lf 3514795) (lf 130849266090022) (lf 3514795) (lf 3514795))) (node (node (lf 128104984289417) (lf 1080966176089964602) (lf 128104984289417) (lf 128104984289417)) (node (lf 12322920481182758518798) (lf 891820483057057825) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 140204713140411) (lf 115454224154644) (lf 140204713140411) (lf 140204713140411)) (node (lf 878285499884830736) (lf 130855037943876) (lf 878285499884830736) (lf 878285499884830736)))) (node (node (node (lf 9887797121270329483274) (lf 810737553593761820) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 93089501971846011145191444) (lf 6198817656675055681552) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16846119123) (lf 891787497708077064) (lf 16846119123) (lf 16846119123)) (node (lf 3326231) (lf 9224254824853300346902) (lf 3326231) (lf 3326231))) (node (node (lf 46732801187861) (lf 878300894658461736) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107765) (lf 6862945487022662680606) (lf 8389107765) (lf 8389107765)) (node (lf 16980517099) (lf 8560181039900245147660) (lf 16980517099) (lf 16980517099)) (node (lf 3178821) (lf 130849265991716) (lf 3178821) (lf 3178821))) (node (node (lf 1286173) (lf 819754092724666420) (lf 1286173) (lf 1286173)) (node (lf 112713432342661) (lf 882782497342234636) (lf 112713432342661) (lf 112713432342661)) (node (lf 2023543) (lf 115458251046926) (lf 2023543) (lf 2023543)) (node (lf 3285391) (lf 15570108454) (lf 3285391) (lf 3285391))) (node (node (lf 1342104577880981514) (lf 1144024269602144328) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 50033618231379) (lf 76974940848136) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980549821) (lf 1044942872669356052) (lf 16980549821) (lf 16980549821)) (node (lf 927831143100301328) (lf 9076843028238220197958) (lf 927831143100301328) (lf 927831143100301328))))) (node (node (node (node (lf 13221601413) (lf 756694357796782104) (lf 9224416987425234813010) (lf 13221601413)) (node (lf 91277957943850287122137102) (lf 963886881576763476) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 102762974726248130400518164) (lf 882780298318872584) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1056889) (lf 1071984262045827092) (lf 1056889) (lf 1056889))) (node (node (lf 43432789794827) (lf 1134996726765027356) (lf 43432789794827) (lf 43432789794827)) (node (lf 135252279746710) (lf 9371648634557661675544) (lf 135252279746710) (lf 135252279746710)) (node (lf 2089175) (lf 137448081276936) (lf 2089175) (lf 2089175)) (node (lf 3490079) (lf 9076870023447705403414) (lf 3490079) (lf 3490079))) (node (node (lf 118209782210711) (lf 1080956280485314600) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309023) (lf 9371720700947792756776) (lf 4228309023) (lf 4228309023)) (node (lf 132507192090831) (lf 9529622542) (lf 132507192090831) (lf 132507192090831)) (node (lf 3440975) (lf 1044943972181000228) (lf 3440975) (lf 3440975))) (node (node (lf 10671579279) (lf 1135014320561684532) (lf 10671579279) (lf 10671579279)) (node (lf 40136939708425) (lf 135248588226580) (lf 40136939708425) (lf 40136939708425)) (node (lf 2039929) (lf 945838390622994452) (lf 2039929) (lf 2039929)) (node (lf 3473785) (lf 13288128562) (lf 3473785) (lf 3473785)))) (node (node (node (lf 110512261177481) (lf 900827138058944536) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288670225) (lf 1135024764781297750) (lf 3288670225) (lf 3288670225)) (node (lf 16577650899) (lf 9076473698983914684424) (lf 16577650899) (lf 16577650899)) (node (lf 3514795) (lf 82465922514966) (lf 3514795) (lf 3514795))) (node (node (lf 783713206245908618) (lf 837759151492251678) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16711622839) (lf 7895963151853741735960) (lf 16711622839) (lf 16711622839)) (node (lf 1925283) (lf 76968230027276) (lf 1925283) (lf 1925283)) (node (lf 3506473) (lf 1125984577425653786) (lf 3506473) (lf 3506473))) (node (node (lf 101165338640520) (lf 927836092177694764) (lf 101165338640520) (lf 101165338640520)) (node (lf 516145) (lf 7600869301964008489006) (lf 516145) (lf 516145)) (node (lf 132507192074417) (lf 78067876003854) (lf 132507192074417) (lf 132507192074417)) (node (lf 3359067) (lf 1126027458379579428) (lf 3359067) (lf 3359067))) (node (node (lf 161631833538599) (lf 1116992771199623222) (lf 161631833538599) (lf 161631833538599)) (node (lf 1495245659191222340) (lf 134148203511841) (lf 1495245659191222340) (lf 1495245659191222340)) (node (lf 136905574121656) (lf 108856349065236) (lf 136905574121656) (lf 136905574121656)) (node (lf 3441023) (lf 1099005860212703282) (lf 3441023) (lf 3441023)))) (node (node (node (lf 84671925944459) (lf 1134996726496591896) (lf 84671925944459) (lf 84671925944459)) (node (lf 168229171789875) (lf 1144052854756982908) (lf 168229171789875) (lf 168229171789875)) (node (lf 5973385241) (lf 1125974681820889096) (lf 5973385241) (lf 5973385241)) (node (lf 3375377) (lf 882787994900512790) (lf 3375377) (lf 3375377))) (node (node (lf 97316510998665) (lf 1116979577060089886) (lf 97316510998665) (lf 97316510998665)) (node (lf 138001528610971) (lf 9371657643955939688476) (lf 138001528610971) (lf 138001528610971)) (node (lf 136904835670185) (lf 1098955282677268492) (lf 136904835670185) (lf 136904835670185)) (node (lf 3424565) (lf 137449289236506) (lf 3424565) (lf 3424565))) (node (node (lf 120407194837147) (lf 954858789453594670) (lf 120407194837147) (lf 120407194837147)) (node (lf 565315) (lf 7896161326730020814902) (lf 565315) (lf 565315)) (node (lf 1675407238955171892) (lf 1071934784022134798) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3228003) (lf 13153894438) (lf 3228003) (lf 3228003))) (node (node (lf 127555161366664) (lf 1144016570873266234) (lf 127555161366664) (lf 127555161366664)) (node (lf 16040714383) (lf 1098986069003108385) (lf 16040714383) (lf 16040714383)) (node (lf 9372081034555501134010) (lf 135247849373716) (lf 9372081034555501134010) (lf 9372081034555501134010)) (node (lf 878288798419763216) (lf 8781695121958818873412) (lf 878288798419763216) (lf 878288798419763216)))) (node (node (node (lf 86321394720901) (lf 837755297094647836) (lf 86321394720901) (lf 86321394720901)) (node (lf 134153036562613) (lf 6862900443329807499280) (lf 134153036562613) (lf 134153036562613)) (node (lf 137453652033690) (lf 1098953083654127624) (lf 137453652033690) (lf 137453652033690)) (node (lf 3473689) (lf 8781541974282720559126) (lf 3473689) (lf 3473689))) (node (node (lf 1243039680132513813) (lf 878304193193394216) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12685107381) (lf 8043537107742221467678) (lf 12685107381) (lf 12685107381)) (node (lf 16174915757) (lf 127552744914956) (lf 16174915757) (lf 16174915757)) (node (lf 3342661) (lf 107756703334436) (lf 3342661) (lf 3342661))) (node (node (lf 85837127663781805736230924) (lf 900818892459933748) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 918844288368394372) (lf 675618011645919246) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 69826975031351) (lf 135249460641806) (lf 69826975031351) (lf 69826975031351)) (node (lf 3441009) (lf 16778215462) (lf 3441009) (lf 3441009))) (node (node (lf 1342130966965370890) (lf 963882481382768716) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 120410953392339) (lf 639585916293333000) (lf 120410953392339) (lf 120410953392339)) (node (lf 115457138711704186634747966) (lf 13288128532) (lf 115457138711704186634747966) (lf 115457138711704186634747966)) (node (lf 963859940119330832) (lf 9224480031222948347974) (lf 963859940119330832) (lf 963859940119330832)))))) (node (node (node (node (node (lf 1204357) (lf 1080953530431176720) (lf 137453047332946) (lf 1204357)) (node (lf 11879686285) (lf 954876381639639118) (lf 11879686285) (lf 11879686285)) (node (lf 8929206034056095482002) (lf 78074452492296) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17114816759) (lf 1126008766681628692) (lf 17114816759) (lf 17114816759))) (node (node (lf 6346382602072256233604) (lf 954852741669879836) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 31339772796967) (lf 9371720687753653223440) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241820749) (lf 8781532959386884407304) (lf 6241820749) (lf 6241820749)) (node (lf 3277083) (lf 130851950936086) (lf 3277083) (lf 3277083))) (node (node (lf 47832447049751) (lf 918841537642201128) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058205) (lf 6715425577628246376478) (lf 12685058205) (lf 12685058205)) (node (lf 138554170245292) (lf 9224317869750525509644) (lf 138554170245292) (lf 138554170245292)) (node (lf 3342663) (lf 130849266090020) (lf 3342663) (lf 3342663))) (node (node (lf 12617752716) (lf 954862087988478004) (lf 12617752716) (lf 12617752716)) (node (lf 1468216364308684866) (lf 9529729038) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 136905775538391) (lf 9224416950041839468558) (lf 136905775538391) (lf 136905775538391)) (node (lf 3178869) (lf 1071984262045827110) (lf 3178869) (lf 3178869)))) (node (node (node (lf 40134926082057) (lf 783715955561054232) (lf 9224444021117626990696) (lf 40134926082057)) (node (lf 130853696299150) (lf 1117009263874179139) (lf 130853696299150) (lf 130853696299150)) (node (lf 134154714497220) (lf 1098953083653881864) (lf 134154714497220) (lf 134154714497220)) (node (lf 3219847) (lf 1126030756914511892) (lf 3219847) (lf 3219847))) (node (node (lf 9961593105863934074890) (lf 878294296917508126) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 3825655849) (lf 6862900447727854010392) (lf 3825655849) (lf 3825655849)) (node (lf 1144034166482518174) (lf 9224416946743304585224) (lf 1144034166482518174) (lf 1144034166482518174)) (node (lf 3260709) (lf 945840589646364698) (lf 3260709) (lf 3260709))) (node (node (lf 1253401) (lf 1144006675268616232) (lf 1253401) (lf 1253401)) (node (lf 12819325111) (lf 9371765736944066543656) (lf 12819325111) (lf 12819325111)) (node (lf 1144046262788374702) (lf 675618011847245838) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3277139) (lf 14093533220) (lf 3277139) (lf 3277139))) (node (node (lf 270367) (lf 900819991971561526) (lf 270367) (lf 270367)) (node (lf 99135754527527676485877768) (lf 1107967980363235350) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 113643749955258445950943288) (lf 84664811470868) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (node (lf 3277179) (lf 1107994367903711282) (lf 3277179) (lf 3277179)))) (node (node (node (lf 900812294652502148) (lf 954852741401444376) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11879702673) (lf 1144034163059310682) (lf 11879702673) (lf 11879702673)) (node (lf 16577650887) (lf 9224065665972369047560) (lf 16577650887) (lf 16577650887)) (node (lf 3293449) (lf 1071939182068531222) (lf 3293449) (lf 3293449))) (node (node (lf 1187857) (lf 918823944785068062) (lf 1187857) (lf 1187857)) (node (lf 16711622825) (lf 7822320290746845429784) (lf 16711622825) (lf 16711622825)) (node (lf 66528037642313) (lf 1107962482066096140) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260715) (lf 9002893898167406329882) (lf 3260715) (lf 3260715))) (node (node (lf 50031738724379) (lf 981891932693938220) (lf 50031738724379) (lf 50031738724379)) (node (lf 466977) (lf 9371900848231422787630) (lf 466977) (lf 466977)) (node (lf 16443662547) (lf 1071934784022020110) (lf 16443662547) (lf 16443662547)) (node (lf 3539291) (lf 1126034055449444388) (lf 3539291) (lf 3539291))) (node (node (lf 57727112241189) (lf 918836589504331834) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758931085) (lf 1056806) (lf 13758931085) (lf 13758931085)) (node (lf 68727731871803) (lf 134148203511828) (lf 68727731871803) (lf 68727731871803)) (node (lf 95668450910254) (lf 1108019656671526962) (lf 95668450910254) (lf 95668450910254)))) (node (node (node (lf 42334217674763) (lf 711654507528044572) (lf 42334217674763) (lf 42334217674763)) (node (lf 33538661834773) (lf 6420151563962208682000) (lf 33538661834773) (lf 33538661834773)) (node (lf 1794139) (lf 945830694041731080) (lf 1794139) (lf 1794139)) (node (lf 3277077) (lf 1098960780235522070) (lf 3277077) (lf 3277077))) (node (node (lf 10403111059) (lf 774711505823563816) (lf 10403111059) (lf 10403111059)) (node (lf 1548349) (lf 6863008536317934354460) (lf 1548349) (lf 1548349)) (node (lf 1925227) (lf 9395650572) (lf 1925227) (lf 1925227)) (node (lf 3375425) (lf 9224470999834437779482) (lf 3375425) (lf 3375425))) (node (node (lf 120409073885339) (lf 981891932828155950) (lf 120409073885339) (lf 120409073885339)) (node (lf 1728707) (lf 74769341095944) (lf 1728707) (lf 1728707)) (node (lf 136905641074869) (lf 9076680867865308987406) (lf 136905641074869) (lf 136905641074869)) (node (lf 3211625) (lf 13288128550) (lf 3211625) (lf 3211625))) (node (node (lf 3959791627) (lf 963880282359513160) (lf 3959791627) (lf 3959791627)) (node (lf 5436465169) (lf 15570108449) (lf 5436465169) (lf 5436465169)) (node (lf 14020102025499227619420) (lf 115454224252948) (lf 14020102025499227619420) (lf 14020102025499227619420)) (node (lf 783715955024183312) (lf 127556637229126) (lf 783715955024183312) (lf 783715955024183312))))) (node (node (node (node (lf 1335435) (lf 1144003925214478352) (lf 137454523727976) (lf 1335435)) (node (lf 3288719399) (lf 1080977171206242382) (lf 3288719399) (lf 3288719399)) (node (lf 51132995624981) (lf 9002650693891923230728) (lf 51132995624981) (lf 51132995624981)) (node (lf 17114816703) (lf 16375513108) (lf 17114816703) (lf 17114816703))) (node (node (lf 7527046286980775231620) (lf 963856087936163868) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 65424633258023) (lf 6420169582758764707864) (lf 65424633258023) (lf 65424633258023)) (node (lf 6241755165) (lf 8560181037701221892104) (lf 6241755165) (lf 6241755165)) (node (lf 3440925) (lf 8781596017478249103382) (lf 3440925) (lf 3440925))) (node (node (lf 10256777044239291973655) (lf 954870334661230632) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 16980091037) (lf 7896017198347805163550) (lf 16980091037) (lf 16980091037)) (node (lf 69826572574799) (lf 9224443970540092112908) (lf 69826572574799) (lf 69826572574799)) (node (lf 3539273) (lf 891820483057057828) (lf 3539273) (lf 3539273))) (node (node (lf 10551681742394114621454) (lf 963877534721294388) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 113263121064130) (lf 1071934785297694734) (lf 113263121064130) (lf 113263121064130)) (node (lf 136905775308983) (lf 693636807732150292) (lf 136905775308983) (lf 136905775308983)) (node (lf 3211639) (lf 1126035154961088550) (lf 3211639) (lf 3211639)))) (node (node (node (lf 84122371432581) (lf 878300893584719896) (lf 84122371432581) (lf 84122371432581)) (node (lf 3288719405) (lf 1144030862041055299) (lf 3288719405) (lf 3288719405)) (node (lf 65426781003847) (lf 675614713446580232) (lf 65426781003847) (lf 65426781003847)) (node (lf 3293443) (lf 693636808403271702) (lf 3293443) (lf 3293443))) (node (node (lf 113809185431691) (lf 783713201077731358) (lf 113809185431691) (lf 113809185431691)) (node (lf 3825639449) (lf 9297870665461944008728) (lf 3825639449) (lf 3825639449)) (node (lf 729121) (lf 9224479997138087886856) (lf 729121) (lf 729121)) (node (lf 3211559) (lf 1107970178647638042) (lf 3211559) (lf 3211559))) (node (node (lf 84626873552489231146975240) (lf 819749701120606252) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12819292335) (lf 8043699242826365239336) (lf 12819292335) (lf 12819292335)) (node (lf 1974385) (lf 82472901722126) (lf 1974385) (lf 1974385)) (node (lf 3424597) (lf 16509747236) (lf 3424597) (lf 3424597))) (node (node (lf 29140078370853) (lf 954863187500105782) (lf 29140078370853) (lf 29140078370853)) (node (lf 128106595131529) (lf 2550431777) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905775554793) (lf 945840589646282772) (lf 136905775554793) (lf 136905775554793)) (node (lf 3416479) (lf 15972810802) (lf 3416479) (lf 3416479)))) (node (node (node (lf 106507) (lf 963853888912908312) (lf 106507) (lf 106507)) (node (lf 16174686381) (lf 1117024657037197379) (lf 16174686381) (lf 16174686381)) (node (lf 1108003719927611542) (lf 891787497707962376) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3244301) (lf 891795194289373206) (lf 3244301) (lf 3244301))) (node (node (lf 82208726765350394861289480) (lf 963859941058854942) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4228341811) (lf 6641539521041959993372) (lf 4228341811) (lf 4228341811)) (node (lf 1621361844068098120) (lf 8559964867118130970636) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3162419) (lf 8560181047596826542106) (lf 3162419) (lf 3162419))) (node (node (lf 50031738707979) (lf 819750800632234030) (lf 50031738707979) (lf 50031738707979)) (node (lf 1564857) (lf 8043618184630142189620) (lf 1564857) (lf 1564857)) (node (lf 2007157) (lf 9529769998) (lf 2007157) (lf 2007157)) (node (lf 3440993) (lf 409638) (lf 3440993) (lf 3440993))) (node (node (lf 89462576903014139050622984) (lf 963872580610580538) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1504262754050629702) (lf 409633) (lf 1504262754050629702) (lf 1504262754050629702)) (node (lf 13946297033705294348346) (lf 107756703236116) (lf 13946297033705294348346) (lf 13946297033705294348346)) (node (lf 139648916504643) (lf 9224263857341322543172) (lf 139648916504643) (lf 139648916504643)))) (node (node (node (lf 42334217805837) (lf 774708756574732316) (lf 42334217805837) (lf 42334217805837)) (node (lf 64324987412501) (lf 8855121781696298680336) (lf 64324987412501) (lf 64324987412501)) (node (lf 1558296054712647706) (lf 1107960283042988040) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 3211543) (lf 7748515298953851863062) (lf 3211543) (lf 3211543))) (node (node (lf 29139004497941) (lf 878297596123529256) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107771) (lf 8043735265026314502172) (lf 8389107771) (lf 8389107771)) (node (lf 1958123) (lf 107761535320076) (lf 1958123) (lf 1958123)) (node (lf 3506497) (lf 311332) (lf 3506497) (lf 3506497))) (node (node (lf 8043492070650799079562) (lf 1135002774548742190) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1459212463588810818) (lf 639588115115261964) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 1117027414004367540) (lf 8781541969884674048014) (lf 1117027414004367540) (lf 1117027414004367540)) (node (lf 3211631) (lf 1107994367903711270) (lf 3211631) (lf 3211631))) (node (node (lf 7181131823) (lf 1117002669690388552) (lf 7181131823) (lf 7181131823)) (node (lf 5436416017) (lf 16778272890) (lf 5436416017) (lf 5436416017)) (node (lf 14020102025498824769596) (lf 137447141163028) (lf 14020102025498824769596) (lf 14020102025498824769596)) (node (lf 900809545336029200) (lf 137452242026566) (lf 900809545336029200) (lf 900809545336029200))))) (node (node (node (node (lf 873787397950750852) (lf 734173610880778264) (lf 135256305746036) (lf 873787397950750852)) (node (lf 7449468967) (lf 1144027565989544014) (lf 7449468967) (lf 7449468967)) (node (lf 64327135043605) (lf 74769206771720) (lf 64327135043605) (lf 64327135043605)) (node (lf 1148555360443678910) (lf 1098993765584617492) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 43432789811215) (lf 1080953531236483100) (lf 43432789811215) (lf 43432789811215)) (node (lf 135802505322647) (lf 7600761203478323494936) (lf 135802505322647) (lf 135802505322647)) (node (lf 2089179) (lf 130851011411976) (lf 2089179) (lf 2089179)) (node (lf 3408159) (lf 8781695096670051434518) (lf 3408159) (lf 3408159))) (node (node (lf 118208171548823) (lf 981877088682983464) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228341791) (lf 9150422816960100646942) (lf 4228341791) (lf 4228341791)) (node (lf 13503521126143666798638) (lf 78067875872782) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3490125) (lf 1098986069003108388) (lf 3490125) (lf 3490125))) (node (node (lf 87421577519247) (lf 1116991674574110772) (lf 87421577519247) (lf 87421577519247)) (node (lf 44535120453701) (lf 107756703195156) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117028513516011702) (lf 882787994900283412) (lf 1117028513516011702) (lf 1117028513516011702)) (node (lf 3342711) (lf 1098986069003108402) (lf 3342711) (lf 3342711)))) (node (node (node (lf 110511187370117) (lf 878304192119652376) (lf 110511187370117) (lf 110511187370117)) (node (lf 3288703017) (lf 1080981569252753494) (lf 3288703017) (lf 3288703017)) (node (lf 12618104419557713788950) (lf 8559964864919107715080) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3416479) (lf 8781343815899115896854) (lf 3416479) (lf 3416479))) (node (node (lf 96217938911371) (lf 878300893987373086) (lf 96217938911371) (lf 96217938911371)) (node (lf 12416639157) (lf 7527028270378879615000) (lf 12416639157) (lf 12416639157)) (node (lf 23757406274) (lf 8559928838321111941132) (lf 23757406274) (lf 23757406274)) (node (lf 3375401) (lf 10335174682) (lf 3375401) (lf 3375401))) (node (node (lf 101715094462601) (lf 900827139401121836) (lf 101715094462601) (lf 101715094462601)) (node (lf 17114325167) (lf 6862999537914772619308) (lf 17114325167) (lf 17114325167)) (node (lf 13577380161131920359472) (lf 84671925010446) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3473751) (lf 1126015363751493668) (lf 3473751) (lf 3473751))) (node (node (lf 30239724216359) (lf 981891933365026870) (lf 30239724216359) (lf 30239724216359)) (node (lf 127556839325832) (lf 108856349065249) (lf 127556839325832) (lf 127556839325832)) (node (lf 136905708437736) (lf 2550431764) (lf 136905708437736) (lf 136905708437736)) (node (lf 3539325) (lf 1098993765584617522) (lf 3539325) (lf 3539325)))) (node (node (node (lf 9597722763) (lf 1080953530968047640) (lf 9597722763) (lf 9597722763)) (node (lf 8855234388183685070992) (lf 1135043453861691459) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5973401625) (lf 1071931485487136776) (lf 5973401625) (lf 5973401625)) (node (lf 3244303) (lf 1071939182068547606) (lf 3244303) (lf 3244303))) (node (node (lf 82209907429036952849055752) (lf 981891931754414110) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8254873627) (lf 7895918118056491204636) (lf 8254873627) (lf 8254873627)) (node (lf 136905372803273) (lf 9224065668171392303116) (lf 136905372803273) (lf 136905372803273)) (node (lf 3309875) (lf 130852219371546) (lf 3309875) (lf 3309875))) (node (node (lf 87421711769747) (lf 918829992434565166) (lf 87421711769747) (lf 87421711769747)) (node (lf 1515697) (lf 9297996782744185028662) (lf 1515697) (lf 1515697)) (node (lf 68727329169461) (lf 1098956382188912654) (lf 68727329169461) (lf 68727329169461)) (node (lf 3539297) (lf 134148203626534) (lf 3539297) (lf 3539297))) (node (node (lf 128105521160329) (lf 1116994973108994106) (lf 128105521160329) (lf 128105521160329)) (node (lf 16040714439) (lf 891820487016497220) (lf 16040714439) (lf 16040714439)) (node (lf 139105067032763) (lf 127550328455188) (lf 139105067032763) (lf 139105067032763)) (node (lf 734172510832263184) (lf 134153572876356) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 9887797121271134789642) (lf 810733699330375708) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 93091568025198314593337364) (lf 6346391609265000529936) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698569883) (lf 9127215112) (lf 14698569883) (lf 14698569883)) (node (lf 3375385) (lf 108861718052886) (lf 3375385) (lf 3375385))) (node (node (lf 1243022086335823893) (lf 819747502097350696) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 4094009373) (lf 7379454321087469649950) (lf 4094009373) (lf 4094009373)) (node (lf 16980467917) (lf 9076689873965052117004) (lf 16980467917) (lf 16980467917)) (node (lf 3195205) (lf 134148203528228) (lf 3195205) (lf 3195205))) (node (node (lf 15944730714125) (lf 878301994975412276) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111478853765) (lf 891789696731193356) (lf 117111478853765) (lf 117111478853765)) (node (lf 69827109511255) (lf 127552879132686) (lf 69827109511255) (lf 69827109511255)) (node (lf 3309935) (lf 15972810790) (lf 3309935) (lf 3309935))) (node (node (lf 1342130966965370924) (lf 927853684363739212) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1522263958689046594) (lf 9224002615577585745928) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 139105000128700) (lf 1071964470836232212) (lf 139105000128700) (lf 139105000128700)) (node (lf 954852740864573456) (lf 9224416980828165046342) (lf 954852740864573456) (lf 954852740864573456))))) (node (node (node (node (lf 1122313) (lf 756688304778575896) (lf 9076870056433054236754) (lf 1122313)) (node (lf 131403519221903) (lf 981901277938794580) (lf 131403519221903) (lf 131403519221903)) (node (lf 134704470319301) (lf 891787497707831304) (lf 134704470319301) (lf 134704470319301)) (node (lf 1056881) (lf 1099005860212703252) (lf 1056881) (lf 1056881))) (node (node (lf 43433863536651) (lf 1134992876326379548) (lf 43433863536651) (lf 43433863536651)) (node (lf 1107989974287310998) (lf 6198817661073102192664) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1761439) (lf 9224317867551502254088) (lf 1761439) (lf 1761439)) (node (lf 3522847) (lf 9224443976037650251798) (lf 3522847) (lf 3522847))) (node (node (lf 819742003801809042) (lf 1080956277062393896) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 8523341879) (lf 6715398561528040243240) (lf 8523341879) (lf 8523341879)) (node (lf 140203907735759) (lf 1071934784021889038) (lf 140203907735759) (lf 140203907735759)) (node (lf 3457359) (lf 1071965570347876388) (lf 3457359) (lf 3457359))) (node (node (lf 12819095707) (lf 1144013272338382900) (lf 12819095707) (lf 12819095707)) (node (lf 44535120453641) (lf 82465788272662) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528440393833) (lf 1071939182068416532) (lf 66528440393833) (lf 66528440393833)) (node (lf 3539321) (lf 945864778902454322) (lf 3539321) (lf 3539321)))) (node (node (node (lf 110512261243017) (lf 918823944382414872) (lf 110512261243017) (lf 110512261243017)) (node (lf 7583703081) (lf 1144031964036055126) (lf 7583703081) (lf 7583703081)) (node (lf 14430134423) (lf 9224047651573859532808) (lf 14430134423) (lf 14430134423)) (node (lf 3547567) (lf 82466727821334) (lf 3547567) (lf 3547567))) (node (node (lf 927828394321764490) (lf 837756396606275614) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12416622761) (lf 9371702677753190219800) (lf 12416622761) (lf 12416622761)) (node (lf 1990851) (lf 76969169551372) (lf 1990851) (lf 1990851)) (node (lf 3522857) (lf 107762474844186) (lf 3522857) (lf 3522857))) (node (node (lf 12349284488) (lf 954857689941966892) (lf 12349284488) (lf 12349284488)) (node (lf 516129) (lf 9371756733043346669614) (lf 516129) (lf 516129)) (node (lf 16175145137) (lf 78068681310222) (lf 16175145137) (lf 16175145137)) (node (lf 3391835) (lf 1099009158747635748) (lf 3391835) (lf 3391835))) (node (node (lf 1384489) (lf 1135007172595253302) (lf 1384489) (lf 1384489)) (node (lf 12249052440094493409292) (lf 135247849357345) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 2056315) (lf 294932) (lf 2056315) (lf 2056315)) (node (lf 3473791) (lf 1126027458379579442) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1155085) (lf 1134990677303123992) (lf 1155085) (lf 1155085)) (node (lf 168229171806259) (lf 5756068777307456864272) (lf 168229171806259) (lf 168229171806259)) (node (lf 8120901705) (lf 74770146443272) (lf 8120901705) (lf 8120901705)) (node (lf 3440913) (lf 891795194289471510) (lf 3440913) (lf 3440913))) (node (node (lf 79724123619464) (lf 1134996726899245086) (lf 79724123619464) (lf 79724123619464)) (node (lf 104466222637210) (lf 9371720694350722990108) (lf 104466222637210) (lf 104466222637210)) (node (lf 136355549880520) (lf 891789696731234316) (lf 136355549880520) (lf 136355549880520)) (node (lf 3359031) (lf 9002956948562189631514) (lf 3359031) (lf 3359031))) (node (node (lf 102814874558611) (lf 954870335063883822) (lf 102814874558611) (lf 102814874558611)) (node (lf 581699) (lf 9371864826031473524794) (lf 581699) (lf 581699)) (node (lf 139104933028083) (lf 1098956382189010958) (lf 139104933028083) (lf 139104933028083)) (node (lf 3260771) (lf 945863679390810150) (lf 3260771) (lf 3260771))) (node (node (lf 127555698237576) (lf 1144016568389754938) (lf 127555698237576) (lf 127555698237576)) (node (lf 130855776862350) (lf 13288128545) (lf 130855776862350) (lf 130855776862350)) (node (lf 9298289549712696230074) (lf 137447141064724) (lf 9298289549712696230074) (lf 9298289549712696230074)) (node (lf 756694357259911184) (lf 9224416979728653418564) (lf 756694357259911184) (lf 756694357259911184)))) (node (node (node (lf 95118293082253) (lf 900809546141335580) (lf 95118293082253) (lf 95118293082253)) (node (lf 134153036562613) (lf 7822131135164449013776) (lf 134153036562613) (lf 134153036562613)) (node (lf 6241869909) (lf 1107960283043086344) (lf 6241869909) (lf 6241869909)) (node (lf 3490073) (lf 9076689879462610255894) (lf 3490073) (lf 3490073))) (node (node (lf 1237015) (lf 900812295390167080) (lf 1237015) (lf 1237015)) (node (lf 12685107373) (lf 9297915704756752678942) (lf 12685107373) (lf 12685107373)) (node (lf 16980222125) (lf 130851279847436) (lf 16980222125) (lf 16980222125)) (node (lf 3162439) (lf 108856349179940) (lf 3162439) (lf 3162439))) (node (node (lf 103914386186381) (lf 900827139937992756) (lf 103914386186381) (lf 103914386186381)) (node (lf 954873085387358340) (lf 78073982910478) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1684415537923154006) (lf 137448483930126) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 3457393) (lf 1071972167417741350) (lf 3457393) (lf 3457393))) (node (node (lf 1417261) (lf 981896879892283468) (lf 1417261) (lf 1417261)) (node (lf 8929206034056162730178) (lf 639585916427550728) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 14093889002893577470014) (lf 945864778902454292) (lf 14093889002893577470014) (lf 14093889002893577470014)) (node (lf 963849490866397200) (lf 127557442535506) (lf 963849490866397200) (lf 963849490866397200)))))))
set_option maxRecDepth 524288 in
private def p37328 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18a60288628a303167c2c147378e3e1e0439b47938eea1e4a3d3c7750f4d40fe81f90aca2ff0d7c1c590450d85443e1af83868d4306d425b910f0d4145f623685ff0e8a1d543e0504786be411a857c35f215e06f28bdc7a10d4206c28bcd0350ded45de16a90a2a2eb10c4826517381ce065c092504d86be41328b8d087037545be1469062a2db17ec28d50a7832e03123b7c7a30edd411e85381bc8ec71d8c25b4657896e411c1c34629831602a400186290cad15862b084c2a2d7187c11f84cb0a6d45a612680e0a2cf095407151658032060a29ac61f0a69458e11a8532a2c312b408191530322457e34a86768d3f120c30d81a705de171c0a683170d3e17b28aec549218d449600d9124a2b7046415d813aa2b313bc296515789ae1364022515586d60fa41e24661896619840ca4ebd829a171c12c8ebca2a7115c0818130a2a3186c24485570bdd453e13682731bc51ad635a81baa29b03ac89c512b81e2122c895514b8f06198e3aa8662a28b09041f880d2877f12041df512f892244bc8a285eea293130400b514786ca006c1d5837ca28b1ed4348c7550d21450e2a184c2a16b0eac023504186ca03a42a390408d3f1edc0c9863f8c7e1a7a56fd0b50a6d2a1e1d5804494e72b7c539806f150d2b7e035806d15bd45060d481350d1a05e288cc05b223144fe15881a908c603bc098513d83561244077912e8d771e0435d512b835644aa89dc0e72273016400b5137869604cc375867b8f3619ea89ac6eb069544ce2778524a1f743ec1a55131835604d406b8b278cf61e6c32f46df8f761b7a0bdc1a9028a2c9c0bd467f8eaa19fa897c2fb02f9198634a874a8c7718ec330512d8ef61a563dd8694a25704d4346817ca2531b443c7c7a30f1d449e841825aa24b0ebc1be512386e2448688881b2a23f411c25b50cd8352433288ec759096d1a3634687af0cf11dfe31d877e8e171e04385511b8032005a35fc63f0d7d44660738016a22f0dcc2145115a0b61bfa889c24107e214da3d6c7af0f59444635486fb8e921bea340c63f0d011bd625b86f5221f1e843ac510d80b605ca885c2e102e51c9e1fd862b80061c9c3ba862aa213065c0b747018d5a19063d086408d6b1ad43808388a20f0a34851510588860e4a881c0eb00b6005a880c273036943fe12581d8a1fb0d2c2d590fb8c721baa1c9c3650725058e593817c82bf058c0af8016a1f3016404550f7860e06123a9c753096543d62598753083943ce259860321ae1d2a3dcc7b90f761eaa878c30121df0c9c1ac50ed86ae43ae1a78222a1d3026404b8aa2a1cf151426150e586e60f22560caab012a2b02374c6e9069540f625b903d03f10dfe1b1837ea1b343641a550e386ca005a255c2a5095543861468ddca1bf016404350dd8a92164a599c63f0ead1e6630c861d166518e631c8798964f12cc34687af0e992c7e5938323163d09d618982748ea71d34396c7af0e5918f631e875309653cd679184311e691c5e3aa8716a1b70a942be834b0c06436637390d78f761ee2337c7a30cdd09d617482a504b20d2c86b82748db71ebc36d50d78db61ebc37446858f221a1286ac3f301d9434e2788506a1a313742de50cf89e21412255c2f3095543360be82790d1e1b763cd86dca19715242614305860a09f2255c259062612ac13a50c986e60ee2863c4f10985431619382dea1871dd4363509b86560692357d09b0d5d42ee17d90baa1831e4432b50bf8c0a166a370c7bb0dc142f627984c2871b0d941c646038c32180a85dc61b09220d2c0be86e921731ebc34650b78c3e14d485ac34b0efe1e0437647258e4a1e963c887a48e671eec39950b38ef61c663dd87188eb7421c0dc46378eb612da255c6db0dba18dc31c86e90d1e0d2c255817ca1631ac4338c7750ce142be85083868e0b1d2438250ad80a608540fe507da0d61ab2365c05720f918d631a86caa15718bc36450a98c6a1ad2853c6b507161c0631a87068c4f189c1af870107151a0e34186558f461952852c4430249428e83d81bca0ef0a3c83b906ea1431c143a486b28c5b1b54316909f8c56000a84ec70121371e8c391509986e2188e37a86230c43188400150978dea1e8436746ab8c6a1aaa84ac4eb20850fe61b083f8a12706d4848d06b0d8140c62759030a11f416c3904077809a01da829c00320a606d2332c7a10cc9054e026817702a51ca63a48728a11b1dd4393508b8752137a844c21703f1421e25b86af0f461d6a842c36107f6097c841c7290e921b5a840c21b037941fe1479063896e418c12f507d803a005a83dc6af0c4e1b4412f507982ee03f283bc1bd20eb40d436850738da241c631386af037541be147825e8ebf1d7c25b506d8d9e41ae3d086a0a0d3419c83184b6a0cf09b412e464b8f42192a832c4b704ba418e3af90618eea1b52314c7910c51417e06c8057018141763148002a0b71e8437a5059837a412682486ae8c6312dc3b0862f8c6218bc00150578366415600190538d421e84310407782ee01da828c057002d413e02a81fca09b0e2c825c7012093189c312c6250005411e3ad90458f461c02821c4b7207a07f2362c7910d891d763ae84b6a083110c2035031a06240fe25b903d8d8a40ee3c8875ca07306f481bc6c3206b1e8c357503380aa085c27581fca063015410b81fca05f0fb411f84cb0a69) (ReplayFast.packedGroup 6 0x41f683e81b8a54b42a43b652a38a8a15b2950c4ef09854a7e8e1838a8caf0e6c32b457f8b3e15fa94ec4eb24fd4a6e1dd836ca533079435481b0a52f086c0dc529580a218ba949c6f506dd4a4648e89270a2223aa947c9710a1e25a2946c2170371444e889914b22894a2e10b81bca5130b4c276907ea50f420c1fc5071a0e21a8a942c6370ea21352941c6490e0d40f610b903ca5031dfc3df527f809e07e23acc2050eb1483e1cd920ea4fb4454887520fa21e483c37f527b857a16ea93cc03f058a04fa93bc54d08f603ac20244d18b3e134293ac39509c540e681c9032a4e70cbc938c2bb053549be06280bf24db091c072526b885e0e2a934c127008d47b616891eca4cf0e541c852658f5a1ba2931c64f20b9498614781baa4bf0cac16f525d852606ea92dc42b24b3102420152578856495623d80eb242134ae1498d2a84ff0d541ab827ea4a70a4412f514d86ce4532881c367220549462cf84d4a49f10442ae524d851e096a2acc59f0ab1492e2088ddaa4931e4c3585247873a3112901c433240549162178388a4874364300524187ee0e5491fc42b072148f6215838aa3ef0ebc8fb523b8886425e23a92108123425c12e408d8122001404652398a9a11d42025237a0aa06c291ac019008d48ce15e85b8a46344440d8522f8d4a1b140fd522d87560e42150c9b1053b0a841a7829ca4570b448375229883e0dfa913c1c9037548961d4837ca447107c1c05221851e30c290fc4e309be487616385b8a437075c2dc5213a426101290cc01d06f9485e83591faa42b107c2019213800e0e02908c54d080d483e82d836ca41b1c141c4520b8bf21612904c4f322a5481e20a83f68cb7196c36452058522477a901c2930221480617486f0a3ff091c11251fd87520e3a8fdc1c5036147e610c903ca3ef006c1bf51f58b3e133a8f9c21523e30a4c0de51ef8cde04428f6c28f0da947ae34e834aa16b42d43ca51e9842a06f28f3c71f0e9547961d48390a3c7447c1c451e186c6130a8efc26d04b5477614d91db857604828ecc39508120dfa8ebc1c50eb547562c184cd037546de1ca91b706fd474e10a81f8a3a30e6c1c450dba1b618028e7c0d9008947361d0838898830e8c62051cb8b3e156a8e4d0b5096d471e1be8381072a10248e2c389238742741fb51c1821a46fe338909ea37b18bc8ddc6d704b546e60cb80bca36f10241fb51b185b646c28dac25b01e60fda8d9c26f04b546c616e8358a35f0c3c0c351ad8c1614928d5c55b23531d3c36751a784c209728d2c2610add468e1ce8388a34310bc2198e409e2f104420a8dba9b8f3c5c2098dc6a33f072c0d8519d837e06c28cdc7290d5146661359162a32f10541379127a24e0fda8cac20d0a5e14a2543c413150d464e136916384b641b683681b4a2ab016400e8363002d454e1b190e6a25f18dc895c78f0b0543a620883f6a1b718f43e050cd8b3e10542ad50bb86c2000a85ac72907ed2b06312904507112a1e1fb908f06e11eee1b2913a8f5f17e42bf47a386c218c23d0c03b01c51e6e2c283fb0bf2119c2f04791863e436a0b1c1a902c51e260d4912e8f0f0bcc866417b890a05ea255c1a909551e0622e912a8eeb43a45604767835242ea3b2c61f22c51d8600d90b48eab006c54347498356454a3a2c48722a91bce15c829886e30d741b845ad8c3a16b22d5c61d0b55169e30e85a682f306a40bc417d835205f22ffc6190bfd180630c86008bfb18642fe40cf835a033a068c1ad01a10dbe1ae836e86db0d741b645a98c3a16a22f4c61b0bd10e261af838881af06b406b40d3835a034a298c61f0a6114de30f8536826b06ac09a4131835604c2097c1ab025d04ce0d581328bd7186c2f545ef8c3617ba2f3c61b0bcd17b630d85ec8a67187c29946938de61a4a39cc7550e891c363aa87388dcb1d54386469d8eaa1a72001c6e500051b6637286d88ceb1b9433a466b8dca19aa324c6e50c9111963a484648d131d2434446738e9219ca334c7490cd119463a486508c8f1d24323471f8f021c7a38ac7810e291cd63cd87348e5f1e6c39747098f361c2239fc7af0e7d1c4e3d787128dc71ebc371473d8f761cf23abc7750f111a1e3ba86868ccf1dd4333464f8f22193a3a8c7a30ecd190e3d186428e9f1e843c3474d8f421d9225bc761096d12ce3ab84b28e971d44259473b8e9e12ca377c74d09651bb63a584b288cb1cec232434b8dde0d2a319c6ed0695000e3198002a2fb186c2e1848322f90fde1b083f687f70d841fd46cb86c61b2a0c7c1a7031d06460d381908327069c0c940d5835a03521c5c35f071506560d38194a2d70fb48b5515185ea45428a2c1ad2289444e30f911286fb0d8c1be438186c60e02201c367080510061b3840087ff0d9c1ff502f8c3e40ba1bdc36306f50e461b28390871f0d941c7440586ce1012203c367080d44961b1912496670744375c34b0dd61ae63cd86b88de30d2c2598b330de11d6625b917b0eb11b9e373834aa1870d2c37986f08dab097c0fe90c30da946460cb80bea31f0f6c1c9518d80ae036404550a781ce065c886503b81b202f23b8c05b214d08ae25b903b0ee1089e11383510455462e10d83cd0c5145b6274916ca3130d7c35a46cd8f761b328c3d0450d45461600d83b6a097006489d4387a0960e1a8c1c2850856411a32dc7490cb5)) (q (ReplayFast.packedGroup 6 0xd74a0b941903ca07c491b54198ec618c435581e30361505e0e3927f0eb61acc356862f20d607ac0d8541588564722a09d26706dd50461d68390a59b09b4966540fa7da1d8a5b6c43116d9503602a82d1281718b48335409838e0e6c890540785a613b48345405850a166aa01c42b28030a149ffc59d0b2d4ff61689066a7f70e740e29120a7f30b542359084a7ef09b49fa478b8f16156a9fac2d508d64a1a9f9c4ed0c614fc61248222a50b10c49cb93149247248c94252d98c324b629d4c1ab275147261b091c88f2318643c853c588ba4f1289bc1ab226d2b7e0d68adea1fb06ac87e5367835a4d9a341c0550d05196e029865aa3db01548f64633862618ca14ac2a705294e9e02a93a6a7df0d7482e478985f61e22891c35d22454f762a393dca7af09049eb53cd846a4f329f6c35f00054f1e27990caa5e30abc97852d380324b4a1dfc3e1077d4ede23193c6a6c70fc49db41df89224d8a0eec1df06ae07729bcc4f326f14d2e231934aa58703a496142e589de0b929f5c2bb25dd4b9e27792e6a17f152485f53018a924c02379c32f0de502161858084a7d30b242de53e7859204ea97fd2ff09a94f9620891c3a48a10bc8e153e387460dba9f0c2c502754f7e29c84e0a7bb107c20193db800e0dfa9ecc35106ae0a629ebc3f101a6452c9db53d588be131c2d553d3861217da9e8c24304451ba60d582af0dd14f3e11a85348c670ba41528632a79b144c29a53cb848a4f261978222a2370d5c1aa827a8dbf446c07042958646115c082857d036e04cc14a86df0ced4f1e15a85aaa78b03c409a841d0e5a19e29e1c44d072144de23182b5226d18f631e87b50bdd4f0624885ee95bf09041f88adea77f1bbc38983c2a77b13bc8a14ae582862b9281ec4eb2079474e3ae86c523a54eee27785390a4d4ee62a58441080d4ede1208532a76b13d4261536785664d9a9d9c5af09bd4ec62d784e0a55710bc95550fd856a118c87e5367804208f49b38134a75f017c06b53ad8e764eae39a8436a753040415491eb03294e9e10b91eca74b10bc90353a3871e0e4c9d0c39508564d126e3cf171b8d4e7e31583f8a3c708140d851d380a6474a569c1a9035a069c538803b15a52f260d581a70862042a5b6c35f0736478a038c1a9035a013c0384b6797922db40e38b66979307140e58bc8a73b086427585168d0706a40d681a703d207940a8868301452efe5e9826d177d48d6070923501c502160428186a7370934072539980a2000a9cbc05500054e56186824304154e4e2a4939189e2178232dc65b03f94e3e27885450be2177a9c6d09f0cce41849c5c0fd2713051c12e5109800e0014884538789d612da9c2c41307f14e0e1029079036a4e0633386a6a6ff0064828472587f21c942e7537d8752138a313c6270e454dee26e83b0a6f318142925377884615c29bac431051a465a9b9c431051a42129b8c395037e13929b7d0a1221d4db6836825ca6d716bc2b6536982f2064434a868aa6cf19ec89a5365864a064a311c35d0c454d8e17d85eaa6c316bc272535f8c5a097a9aed05b20d60dbc07981b2a6b70f2c05f535986ba18ba9abc05b032e039c0c3816ca6ab0eb41c753538022094412280c0a6a309041f88534964f0ad42318133164e03529a7c095064206529a6c36306ca0ec29a5c2b50b514d2623583f8a68f10449a2c3f7211f423c1b753438be217729a0c64100554cfe21883f6a67b19ac37e533b87720e4299ccd5b1f5e0f347ce53378aa6399a99ac247016a0382999c49307254cc637b836e86db0e8c1b6532f878e0ee2996cfa1073a3e52995c44d02454ca632486fc8ca700ac3208652a64f04a40165325a60a1352991c4950936101a375c6eb039d4c861e485048b1349ec2c484c2a63f104c6dc531d8602059c0c2531b89461294296531984960bfc1ac5317882e0dba98ac72b07ed4c4e1dd8370a623014c0015217838a06e490b86ac8d6b0d7c35a530fa61615041ef8255261b128c05e530b8a464c261248540a60f0e6c269910f260b1c143b5530382220e2c33a8706a55f13b495753018c0a164a326c007208a190c81a8389005a06ec2158127050a048a03ac0750056190c32652ffa06a41141c4857b03754bf68c6808925f70c2c0c252f98a4a02d429352f78b1e48ca97ac4f321cd4bce07484450a96100a868c2c721a14bc6077845702614bbe08a813aa5db0b2409f52a58392135495281baa5d700640c352e9889a0e4a346c68d026148661e39218a5cf14e417283370a490b9629c852885c714e4282428385c60d34172428185060d4c14046238c460dba972c01d01154b8e025862e8f171ca43c552e18db20972890d12106dd4b7e1e5910ea5bb0d7431852db864a180296cc3250de14b5e13792bca5ab435c30052d381b2010a968c1c903714b3e16b81fc8d6b10d414986b4a59b0a3412d52cb8c6a07ea8fdd05523f54b2602d9190a58f0d743b152c585a61b52961c443080d4b060e3875aa31b00648c6422b845645b295fc41106dd4af63af92bba0c2096a918d23106dd4ae602980a6a56f062410680c4a56b421c84052b386be18c232dc65b015144c60119130a56310241b752af85a6418a897c291225d4ab63a7911ca5570a3c82351cf8032473a93fc1c7037142ae855927ea55309cc0d95287a50e0972953c1c70362) (q (ReplayFast.packedGroup 6 0x4576009801522b956560df94aeab2743ec2d45381a70206ca967c055259d554614895509dc33b847495591851a0a447c1558f884655c2a4bc007292d4aee95d94aeab1b09ac003800d0cd61aac36c80fd036a096c0ba81ff051a023c6704e199c3203a46d1558580a2062cac2909eab17383c2a28e12a25f4af48978409234936d60738db4ab1312842c955878ad60c2413d51a58b3a4692ac2c6710221560e1698c5ca16b104485a55819d0e039c76b557f9d0a039c76a557d8866511c929557b8a8655c2abcc4dd0b7555de3019575832a55ce31f87c2a747104c9d155718b5e15baab7c01500263ecc9e38faeaadb15247da556b851a54e436c91b2aad316bc2c955679dc6039c74a5565884615baab1c62d24a555861ed9354aabf18dc1499035251555761698eb0aab7164caacc4a107253b860738ee0aaaf0d74aaac4e728bd554e1699252aaa338e41468eaeaa9b178caa6554f85224aba94dc395253555361308570a0730b4414682172071552e1469058aa93039c766554784de3c82aa2c6cf0e9e472aaa1c44d231d42ee20993e321761bf2aa0c6ab2a7154760e3951caa7f54e436c825d0d5606d40f49292a87b09bc1ae943caa7b0d74a2f553b9c2a03a46cf55398826541aa9bc28d237954d60788108aa670154a98c2d12a5f0a349af552d86ba18b2a95c4eb25b953d60ff94f4aa530d74a065527825203eaa92c0eb1d99548e1d19326a9a706fca69552186a604eaa8fc1cb295d1cc65ca834a8d271a4c398551da0924a5aa8dc4472a330f641c9550b86ba542aa8bc21524fd421e84391e8aa2b05d407e5513888e54461eb83928a3317e428c422b89d208aaa87c04f19a554360278ce6aa17000ca834b33855a2ccaa84c35d21312d26169825e82ab0554083825e950f2a1c1b886fd0cd61b645a450b588660a4485a9180a0670b4481955078e561bf4920542f8df61ca4920529388260d74a179292aa0b10cc8e45503851a4202a80c215214553fe1ae94a4a9fb085c85154fb9cc203a47d554f99cc2039c75b54f7857a16f291bc1c7246d3a9e7d580eb1d6d38be75380eb01d238ba753cea701ce3912a7ac3bb231953ce72180e71d4952c6a588762a9e3050407654ef85a613b483254eda3de097a86ac14101fe4352a75cf2701d2390a949c413252553a67ff80eb1da9539e79380eb1d495396366821ca9c7104c8e454e1a9c203ac0748e34a9c33b4c0738e82a9bf38240748d9aa9bb38240758daca9b706d40f4825c9b5f0e6ca304d8fa9b636bc0748d8ea9b705040758daea9b336b40738d9aa5bf4b7c82f4edf9d22039c76f54d7809e08148294daf9b3a039c6d7523d879648f2a6ad491038e1ab4a69d06b295d534630285e0a99f071c8f154cd9bc2532e1029100a70709cc9c1546586be5192a64c04f25654276a30909d267d531e33286cea98b038402047398e721ed2a61c2d1040a4db2a60c6810f6d33161358cc4a97f1afc3c254bd814a43043ae54bba59a41d4a4854b98dae0972a5bc26f287d52d60f38002a20f085488354b386be014c3175071a0e252ba8c5c35f231552c635594af84d606caa56c28d29570714a54d0710365529e15b827aa94b014431854a380a618c2934c1bf24d1528686080a8a8df0f2ca37549f8dae50faa4ec2d125c14e3602a938ca52b0d7c94a4f9b838e06ca765cecb05a23e6aa4dc05328e552460e39490a933420c1fd51efa3de1b42a4bc0d9008152561af9398a92703640435491851a06ea6d9cda101ce36caa47c10b02220aa409a548d85da1e02a45c12701f552261cd8c54a10b3c140e48ee882931c8c842866f02920442a43c4112461448e209826b22454e069c080faa90b09bc07d47a98db21ea29c6c003271a1cac1fc54838396415aa40c39d262d51fe35592a8a22b104c88a547981b2001ca3c547d873a443a9cfc415273d51ee20884131c1d51e69699477a7c2011299ec273082e03ec99e8370a8eb04ec020547389d618c2a38c24706b14ca620981cb02520e8c9f19329005951be106905ea8db10c41c5546b80aa503a313c4310c4e4cfaa34c5e30bb5519e3949386a8cb18ac99f546388260e6c88ac36f222a51862188388a8bf4e5c3b1545d830a021a920d24106dd516e2218390a8b3093c12a808aa8af038c0435455858616f2a28c3a328a1514e2768d7ea8a3072c890544f8c8e1aa2a26c2fd04f9423e99f839d211d4b660d392d8a8970d749495449885e4934a23d08307ed51161ce9120a7e74e5c5a7c4eb0ec52c46894918095cb01549f94ae3a72e1c1a567cae315ca2b3c0a38b1095cb05345724ae395c62d3c0a28b08a8870c040c2544189d635e2a1fc2d104b92d2612d8b07820a03ea561cb49160e040c561543d8c5a0972562d43d161e0404562543d820e0414552543b8852100a6afc24701c5346668c8d2104d6357aa1cc1b325774aec3534209a6ca18fc3cf42078412081c1ac54378eae156a68cc26d04e634628d4d1a90ab950d63028594a867085c93f5431873a0dbaa17c395282a0e42a16c42f239150ae35481b2a853071c14981bb249349248c0542784da4932a12c4970a49508e1ae93968c9319243b6542186de4454922527da4fa0dbaa0fc36f222a0e22a0ec35d096e1beca09d41528254f961cd93e4a8330d74a0c875aa83716749805417838e) (ReplayFast.packedGroup 6 0x5240a7814b23de494a0a4c43102920feaa35c5f12251519ea3383f6a25f0154a8251298ae215ac130859d04b644a42c14b078a8a44ba259c4331fd90a2ea35828b09663a340738edc89670a2c7da84b3160e104ca3295b505163df2adec3952b7716742724b078516384a259cedf05163c941ae8edf0516381c209826b2a5a44748e492bd0cca2c1a145d46b096653e416984ed09660a2ca3592c70db20974adcc26b29e556de76f9549aa9239daadac413267e1cac36c8723206a19bc8228431000e00341468389037a06ec086825b0222189c1ca839d041a027c0df812704d606241e58047018a2ff2ad9c1a703560422259c4b3051613b420995b308624722ad9cedf1f3912ce1458413096610c427691c8896712ccad8cedf1ecd12ce1ae828d255d0a2ea3594d91bca557c21884ed28d60d7416992af096e1d743b191c905161c1433987a526221034205946117920e741cb95b109661a0431f8193291d56c630c861b0b9956a60df84e2ab170e54a30555f9dbe37f2a35d55f1f6a0b44ac580552abe0054009835d1c26104ca3584eb287a405480c93ed277a1cac80d959f885e0fdaac5d55f1dbe3fbaab5c1a3017d55362a185af0ad5173e83087a704ba55342e7556786ba4a12aafc0552aab13b496e552d89da3fbaa70c46b1fdd3b7e1f98edea9bb17c4280545f9e6213a479553a38096339a9afc4f11f694a4e27584ed20293b7e76f86f9252613ac7d75293a52637927a2c5430b5e556a76fc6f91bca0d749d1953907b64c446ad4db38a72138a3d4c7a90ba11be676f8db30df256447a2835d26be09ac8cc825b0dae1b6431781eb0ec54d7e6d98f269dc307cc0f890a29dbf53747a28db30df20d749af8edf28be3b8276fc28f255e517c96b8edf2b5a559aa6ecdb31ee549d60df9274a6bf3d146d994e127160154ad682d12b3d3d16aaf8f451b66537402a82d12a5a494a7a2cdb329bd3ab674580e71db536ce6d984131d5a1be41ae935f01fe0a340768141025652747a2412b851a10cc1fb87230e5619bc81a878f0db2000c901810d23e206ec2c2924d24a6069c18b812b013608c430c936504ce47aa7a2d35f051a55aca9c8f450db256b412f82d31e914d7e1ae95a91e5e53cca9c86d92455389e1ae95329b6b0ae414d4db386ba3ab46df8db32abe481414692af1b6a511c7134db59c2656bc7074db39b7e3ab4aaf828f1b660d7400a80132aaa130c16892af26be562a6d9c35d255e36d4ad68db304da4d7c8c981e92579557e37c8e10a88f13acaaf520588661044a239204aaa7011c021825103b554162198291213e1c9c3389061022205349294ead8df23ab4a82841306ba56a477c82910866465c1fb8ef70e5656b436c95531df556be00a801325e9553e79895ad1e59541675686f906ba36dc6ee95051bb656b4aa78ddeaa0b104434292049c4f388cad68e268a2f14bc28b512faa0a0a44219912eab5b005400995a6ab5713ac9494ead9ba63ac47568eeeab4f13c48734db59b6a3692acbc2d12b2d56962f88570a74f13ac9d35081851e4202ad1d0492101565e1479500ab1f13ac80953f789d63dda8b7c1290219420e16a9349210641ba758ceab01ce3942543c5432b1d1be6543801500261be427384c30a924e2a37cca870df20d748ae900705a645ba543ceb10df2005400993f709ce130c2a18a872b2e3bbaac6c4ed1ef92a1e209826b2a722a1c33586ab077603f40da806f2b19565eab58f2caaaf0a34a4ec26b04b61b64a9c5413809e32d29fbd2931d61408627684eb20414fbe0288d74a71713b48034eb18df203fca788eb0a2df45bc7b94eb19d6253729afc41120ce1a1636c950682ab0b54235805506ba4fbc84f87270d0a41840aa5241858a04f280ec21903f93ac6758901d09da004c00a84c30a92384a80eceb100260054261854306ba12dc37d8e0f0822504a773c4ed1c253ac637c84ef1c1a3ac45a98dd29d6345747094b53851a2d4a623c41124812d86169935e96a70b4ca7e46f996a6568c9e186f916c200540098c47098615242a195a71d613b9620b90029d630e547c28e1b204609ac20b9121038e071480e83ad193d311eaab8b53a9c21be65b080150026565c26185490a861be45a98c4727ea383a756c26b29392d4e1408369084e050423e8e1304d6104ca9c8b530cd61b649c54da98e6610e2623c41127ed1be600980152b2e130c2a1854916c256ac07393c3072a1be4ad283951dce10441369121038e071477283ad188d1be66d48ead0df23ac2ad5d5ab2b4b5694a6c55ab86ba3694ad4c26b2a7252d635586d9036a52d412e55a584d656aaacbd597028256929fac26b08264fd281fc4ed207d569ead394dea9d709bc048c41706de0b4c0484b6196c253aaad3c2d500aa567ea1e900296c3568c00a80132b4e130c2a4854316c11be6209826f2a720dbc36c86f904ba42343ab93850b8e493a5b0c369084e039c23e959f2b522d8420993f504de3cb25b0c46b05aa383c208828316c156a6709901904de5276a4e9538ab3f039c76e95a92b3e3b62ad5c2d325c34b84a9c55a981ce36b2ad3d5a301ce5696273835d2526517c6d655a39d0653c48ae95a2a07f0b4c81f55a39d1a53642769292ab4313b4746559faa7209bcacec6d905a60972acdce8d09d23a1aaccc4eb1d0d565e273929329b1)))) (q (q (ReplayFast.packedGroup 6 0x22a44558b00975322bc15d81ad034e01fc3ed87dd1603412c09d48af960222bc0d581ad034e060c00c80d914c22ea415d8bdb822604ea5d4c1ad034e1f6c3ee8016919b23344658016918b230c462801696eb2dd41028bb4960322bc02b81828f631ec436e8278915f2f6c5d48039005e4bec0c1807901ba22bc580834d03092fc645488ab002d2c1645e88c1002d2c0615d90f1034e0a141ac83071602078c0f088bd117e230457a8bf116112c0615d81a7115222ac00b8113053122be5d4818301ba4bec0d38185069a0c1c4578223160122be5d4818317b603740c2834d057643c40d388af0446079c58248af97b62ea401c802f0306037403c81a7050a0d3411188b115e222b44578b0317e3005c0d78113173f46fc5cf4ba9835a069c5d4930714f92f7618082de97534bec0d381ad14ee078453c93cb14ea06141838ba914f52f6e0d581ad034e29845cd81ad034e06ac5308aa1260e2a9c0f08aa3065e091c1114ba9835e2ea41688bb2973701fc8b446df81b2037436f4b9980820ae490746df8662069408d86de972f2e5c5ed8b99082e2fc25cbcb9b172e10545ee4b9b8822104c5cd55b3835e1e9aad8c30704f5483e18583590496483aabec15b260f0c04862520f849a01028dfd1bf2b651d960d581a9035a069c544802f14e10f0e0e3839b241e4c1c887927d0e0e121c85481b9070e019c1f583c30e2e1e0c10b8764aae30c840c95567809e1892a91c1c907421ad2877c2b721dd4e261b0862ea3ab17c4278938f22db125c2ee4ac58f1e40d4822842f051e475492245d1a2da17ec2e84701a44e0724380952295872b14561507d838a41f40d9524ba7120fe27c0cebf1ecb3f442358fda8f4f3a94798846b1e4d1dce7b98f7d08d63aaa2e8c5d10f4e1dca7afcf811ebe3d9420a8dce9f033e049258dd49f03105c2098f80aabf02f425180c0aa9f0ba4aa6c2ad0dcd54c612a80e0a6bb19040e2935d005954a62a38404aa170cbc1248358a35b0f5c8d655058a7253b62828501061a17daa71c547083e100aa53c25303b1523e198829aa8e70c1ca53546b85060b84195816ea87b0bf413d53f9893a17829e6c49308094f164be8985070a262a9d4c16d093205c27bfc21504323dfa9ccc04b2b45457e10b8d5c8967457c0c941ef851a07bc77084b2a6d70c749d4533386be18ba967c48b27892b7e30f8ade870f0d7c1c347898c361e22942c4ed259d48561f293cca3f3151c90a512f842a351a85ac2c104f9414610a80532a9536be27591f883df18c4a9781ef2a952b8e1ae814b15c6052c0a4835d0e4e4a12571cae31b5d389e1b290508297052ca1e4ae5841a410a393c4131c15052e0a4835d029644bca998f7b08660a4485a82d127f2523cabe8f7d0a8a1c9a0a5c35d02964e64a9995391ba5052e1ae814b15ca389c02a8d4f0a920d74a94948f09e217c4a398f770c0a0f6c99985daa3df0bfc16f4ae586ba2b949b5512faa663dd2393c40928d5102e2f885da82ab1044a85414f801e130a0a5d5331ddd05260a58155029210c41ae91ef00aa4a14168862f0e4e102420886d708d63e3412e840b1f1d05261ae8148829705541ae912f0a86015494282d10c5e102436b91a72ae10526218828d29c605240a7814b29d9538e1468431213e1c9cae0952ea25f0554897835d08224a12897c35d2ace104ca998dda82ab05541ae912f1c4e3deaa11c20d07960b929b5d5331ef905560aa943d06ba508ca83840908224daca47c0552a623de2a1ece271ecd500e208826d0ab60fdca01825aa71b16bc980536b8be2553298ac49b0b3505560aa835d1fde015400195391c2549d60c588d6a40b0f6c8c793a1071d0a2e2a1936a82570a2c09594f924ea04ac14592052b86104c7568eb1085e0fdc39586d92b72493293ac28b0256536228bc5170d014816145812b2b6d434e2f890d29dbf0a3c8f44bc98a72137a145cbc90516104c6f2428b9dbe01545e4828b25ba13acab793ed085e4c5276fcedf17923e7286ac4eb040a1a82702c5f10a052f267028bc9051616fc02a82d1287a553a702cbc904d6104c1ae938c97930a2c2788dd317920d74316c0550c5a48aa5e4c013002a0a2c8658e1096bb0f2c94f4681a08a40d48879275037118fe20891c48c4f053c1fd440d83fe141a205c26104131514ad2412b881a104c205812b0862082400980150516139c8658fb307e63b7c07f844f06d256fc2a784271e9e0a741498b5c881b3794104c12b08624354206863f0826518c88a8627267e51941cc87230e5656d4337878f0db23dec1489197041118fe6e9812b08161034218828b051a18fc20484111c22383c2a2946a8c7f0a347709464881b004c00a828b0816139c865440b825610c4a71840a84130a442c2858304b60444158809d041216b2205c12b0862435414585bf06ba47243af84b70c6210342058671211a1c145e483fb28da51841f1839d08e61d1c39e86810c7e1bb4a478341013a064a259c28d0c6e18c4831903503da06f2095cedf1f3a56c4aaf84130966435476f835d02563fb2583c6a90dae536a259c4b309ce5412259d5c3160e104c76f84b323912c1e76f95c31b7a3b7c702828b06ba2c1c90255c3a2ba0a2a902cedf1c0a481470155c18ce2053408855bf802600548738fb0aa0b004c00a90cb051547be21882912a0a) (ReplayFast.packedGroup 6 0x1e0c3c286e50d7e0e9c0e883850ebe1d8c56b86712152046408791e916f901ee2588349067e143c29a92810c0101c603884a300e200c401a81a9035a069c538886915a6219401c80dd159201ec26284cb099a2b64051cadb0a8214742c4407b835200d40d38031035a29c401c80dd00762b4c038801f00f64f245668215042e2e2c6d98b8c80f706a40d38ac9096212bc1a4834703a21adc35e86b921ae1b34372877d074e0e0c1ef81a9034e2b2443383cb06920cfc0d6850b205e2b64291851f159a2b7410e860100a613b4a5e407180e206a40d3803500624fac8ad8ad680f313142668adb0b1e16ea038c42b072600c401a81a9034e00cc5698ad5070a2e140d68035034e06a4038805310ca21a414280a30cb219c4343807920962eac5e682d102a101e60d581a702122e82038c215178500ce9f58031806a06ac0d481a715120cc4038849f153200c401984a5034a128c03c8ba300f60e4c5ef407b835606a44088431229a2f8a03cc1a903562a5c54e81ad14be54c407091691536091c546850f0a562dec1028bba806700d403881a90356069c5448031102206b452f88150236005c0198a8d049a01ec0704033835606a401a8811102a069c544811b00e200c400b81ad14be00cc0708355048e2a3c0f08a9302d24312019c1a9035600d44088815034e2a2408d80710062005c024828520962e1c5d68033179e0b4434186d4806708545e24031835206ac0d68a5f003e006401880332a622a2c54a8a9b099645a454686e1040a138c5bc4071835206ac01a8813102206b452f81a71512205406c80b301562a5c03c811b023a065c00b8a9900662a541c6838517562ddc5db8055040a498c0384079835206ac01a81a715120cc414c81a9035600d40d68a5f034e2a240588a8f00f22a340f08a9306620d4c15e82b705722a4454581af05c22e4c5d9826f177a17c49514079835206ac0d6803514be036403c83530dbd01e60d481ab006a069c5448331053100d601a8079016e055c0c140b7a8e601e401a83310fa6056405b8181032e0a6205bc1590fa61ce40af8035066206ac0d683010532065c2e387d50fa2206c05b9165002d171e39c815f006a06ac05880ab22ca1f720acc73902be01e40d581ad02b20d5418093c901c2206a0acc0350fa61ce40af8079066206ac412818106b2056497581610b8e091c12280408fa71ce40af8079006a0a141ab835305721f4c97594c48fa7060441281970fa520960ad81808fa71f4c05880ab03564bac3eec1610b8f171c3ee80168fa706ac0d687d314d2298c5328a6b035e079c5cf481b94ce29940f08a6a8e73057c03c803506620c2c36f920f06164baa36fc3570415057e9f5803480f300d419880790576045414c4079803200d40d581ad00f2036402b87d500821f4400b811b09461bcc82f4079803200d419881ab02be01fc03c80dd010255f440d835902fe0c3c0d2811b02c2209436f882327921ce2412c4bb0a0d206e01a815f01ba55f403c807f00320cc40d5881b02ae058441280170446171a412d0ed0fb9206e06e8019066206ac0d2811b279205842e386df0fbb208c39cc1e1104d171e41281e11051058641a8837002d057e00c8035066206ac0d68b990082299415c93cb14ce078453590f1094a094c2518a6f0a5629b42898bea806b06ac01a81a7035a29840b0807f1542037406c88af0032206c40b815f154e07849e48aa282c3069c0d580351036205c4578739114e2a843ee818706020c3c1838aa7155e2a940f08aa311562a7c0d78b9302c2171c5d98bc104de4e3c5de48aba796446437948a78616082a3eec1a7035606b45308031153e00cc5548007000a4bac1808307154e05cc55281e1035e2a8c99a8aab09262ab41c68385176d1ce60d681a7035600d45308355049a091c5508aa303c22a9c97588af034e06ac01a881b102e057a370c349068e132c8b594bf03a50d0e1979470806b22ac8d78035005e22ac45783430576069c09d818702260d541858bf100b60382256c24d04150d0e15d95b1006a00ec01c802f1156456c15d88af034e12b4180834316162c3c58481e116064cd4586838d0e7112b645581868687069c180834311be238457f8b1902c206bc5c98bb304de0b4c5de938f17810d0e18081a7050a0d0c45e88bf11822bd40b081af17262dcc5d9826f009e2ef49c78b6117810d0e180834d028212b41a1833f03c2171c2f687ab0dc20b643ee81af17262f0413784f1177a0a6c2a2856d0b1a17723eec1a715ee2bc457d9335071a2be439cc38516ee08145db45c7834e0b4c2e38bb3035e2294453816115f900d6455915b057622bc0d681a7150222c453c818706aa0c2c180830f060e29dc53e8a7b0e7204ec3ee801b006a108c53a9255035e2f041698bb28fbb069c0d6832f0fba1f6c88c82228e73069c0d68a7b150a1f743ed8141095a0d0c53f855716ea058454185c71752059639c85ea82c305940b0801696eb069c0d68a7b150a29fc2ab801b006a2dd453a81af17262ef42098bb90a8e15c25d4c4ad0b8e0fd423848b1915606b40d3818706160c0453b81e114f922ae45782bb003206b40d388ab0fb61f7489d813a915722bc15d8ba9115605fc0d380dd21e20d6419791bf1182078445851bf834e016400c82bb0276044c8258b051603078445648ab834e)) (q (ReplayFast.packedGroup 6 0x9d25ccc48b166e1e045cc4b3785da0bdc1798b36944725744d78987127e288c4238887139608d407781af04eb187c0d58274973320ac4118af1035e1e1a5c9c90d103a4b3c4354b8b893e047c227414f86ca0e4c24f8b8b029e03125c5c55f0b0e16da167c2cf05a20b4c5c2c1912ae617fa5bec61f047e1b9a5bdc555056216a25bcc32724e12dde009800f05060ca45374b75851a253a5b9d3f10a492dbeab9860296cf446c05b822496cb26c41c289a696c309141114b5b87222c6e24d838e96330f1c1c04b15802604849398124904b13040098824961f13040098b0d88762c2e4558392961307142c44b03840a42aa57fc01f004600844be88f115fb13740ee4af9842a085c9eb4af7836a44441b74af587c6262c22987c9132212045f086ed0e320f44a4d83ce95e303d4079881094572954515855513352b7626082810582561a56dc0130012003c4e8814516092b666db8dbb182e370c1d181c911fd2b5e48e8921098e23fa56ac013001e06740b780c502da11e41948ad386060b82568c9dd0a2a2542566c013001e1e9c55281709597371c7898f33082e3702564c273197d2b1e707826b1f612b0617f820a955f0b14004800f011e02241258aad80720762555c26d1bc92aa6554826b04e63ef2554ce1f04da37a2553cdef04da38aa552c013001e51aa551c3e107a52a861218224953b0bfc0b84a9b8a7614a254cc013001e0bf4a354a9785a23afa549ca9319da0b4466b4a9385ae0b4c6684a91910e0dac4404a8f807e0762546c06900d624e2545c4bd0a02093c1054a8985c20582038c3e100e12a162df82e09507115c3774a819b42376c1468dec94ff459c12a918f0a8129f66348ca5051e31ea53dc4c500622d9c5d781c916c929e612080d494ef12541c9471d82421c740924a71832e0482537c16f06020b82535d105092a4b0a534c04f19c129960de90b10221298e27492b494bf1b4439191b48d0f10bc00386d10dae4114394868691c30c3c0c248c19182312c62c826f182d23064608c7d04e6306a460c26d04d6309a458cca318aa09b463d48af8a9213cca6848ab892a101a453c54710d3107c41246cd86ce1b32414cee305a63ae232dc2150cb520969e68402903706e440ad0a107151f7690192b723e11f4e90585e08f3b020c9cd477b80b606749374765803244e239cc19722e6048438ec2bb027d030e19780c28e1f0eaca2d46e58a9a0ffa370c7eb036e1f9a36fc40921391b362a690c68d7b0d741dd90988d770d7400146b7809e081491791e28d0f46dc922468381de2b1a32cc3cb2099171e0e281b28b5706f485083888b130d7c295d0490371147e050904c8a3b4e24359416982d242b2258c26b257512be1af8ac0874f071482b4349882251121a3d3890d510cfe1d4837e853f14e49bc422984522d6c0818b14845304140808b1a843b152c95041818b3e4a920b4d03723d1057e12c81bc82b308540dc4157874213549828388823b0ec41db811380360e02087c25101c902de1a7834d04f502be152825904ed02b6160813a81570df421140799d9a53847f24071890200d637780338e7e11ca018c03105764bbc0198031006a06a40d681a714e21d94434886500e202b403c801681470e141d3407982260cbc15d829880e306a401a81a7006206b45388039159200cc06d80d910ca2b4c4348765012612c42578349068e007c566807115b2043c38e8079016e15d405180ab15aa02bc00b81130539028e432886901260aec1d3870f0d7e074410b83d515aa02bc00b8113053e0d3419384ad15a2078456540798576131403c80a30a822b5c56a850b02370e141ea40b7834e06a401a803100661d940d68a7110ca21a415d80b715aa02bc5ed8016816f043c38e87bd006a06a40d38acd006206b45388039159200cc5698093096212bc1a48347067e007c08d879d0b562b6c05b870f0d7e074410b80ab07a902de1d380b7070a163c56b411b8d761c2c0e883a7016e085c1c2860315ae164456e410f834e06a401a801f006200cc3b28ad3035a29c401c8ac900e22b6406d84b1095e0d1c31c870902362b5408780b715ba15d42c68adb099a16aa08dc1a9034e219443481ad14e202bc00b81130146046c2ba829c8147219443484c5099a028a08dc6390352069c25783470b564f9c56d410f8e1218e401a81a9034e2b3401881ad14e200e4564803315a6024c15d84b1095e0d1c19f801f0a2a02dc2ba86030f7e1c7c1ea838515ae01e42c785ab15b502de05583a7098a133493d8ada81570aec1c28ad7023204ea038c1a9034e2b344328869035a29c404984b1095e0d241a3833f099601c40e882170a6a1dec3c1877d21ae1c643728639074e02ac00b80af07a62b52055c21710ce0aec08980ab15ba180430184ed0aea0a7ca07832703da2b42055c333053e15d42c693d515b501c626586b90efa48548178ad50a22128456e4033806200d42588349035206b40d3801f00e200cc5388ad3007254c45648ad9099602ac56a80e1266a09345668acb016e042635c877d0a6d02de1a4834703a2074c10a820516dd02ae26581ad034e06a453884b1095e02ac56e8333016e48548178acd0a16091c11440b786660aec3c186e5074e0e1456b81190b220a7a055c4cb034e06a443384b1095e0d241a381ab050a143c03d853509da) (q (ReplayFast.packedGroup 6 0xdf49e28945110e1ed40c3807f12de27e45048a2391ee04144884a09804e06bc6298ad9189a518c62a49f9927a0e144a14945934e23fc4f389e3020a052c079894515b119de1c7800906fa004c08f844f0cee061c03f8679113a08a611493c512de23fc4f1893501e606bc56c496f93f20e14484896f127927e6488894312df009c0d78c2c8453113c44e89f7045122764fc89b10202233a33cc013023e0e3c004837d106220e441f8847109a210c40b836b070a041c7354677871e004c08f844f0cf219dc31e85d705c119de1c78013023e113c004837d12de08a44fb8ac313f2227433b49f98206041445c49f79cd639ec1d18c328453113c11488ff13ce052c72081c5186525be1c7844f00120df49e287b50dba221c56c822911fe279c0a58945838a304a33cc013023e003c0b782df0c7a19e49e286dd0f6a221c4d389c3045224fe12c8d94910f22741c2890913ee221c503489d9222286c4fe8887804e0dac96747b590fe22341c288828dbb03cc07788868cf306ac1c7800906fa19e436e898513022bd44be46dd81de19da33ccdf11bfe36646f18ae31b5519de004837d10fe2a444438af11be118f60098009001e20c4415883f108e213440b81611022121c578831d020e0bb40a1936884f302bc2da854f0982004c004800f097a0b0c15e82c906a60d5c1a780e501c60edc1dc805f01260e0c1c983690702124c24f849d0ac6176c06282e1044a05cc2858185029e12a413c8853102e1a7c0b044a9932222cc34f897884f30bd413c871b095217bc3d987b50e2a1a4489e888111060f841e244a9895212341ea89f684f30bd43d690b90bde44f42468880829f26fc4cd885d148a237c4ed889d090a0c7408082ed028603bc9b440af8b6216d42a7801300120b1c16182bd05920a8c00f8041008e02bc2b1814f0dba0ec41b48373083e2e2c09182790c7a19e451e885d124a041422b814b026606dc33b896f0d2a43b4058809311be1cc618e81948cf30024020835306ae0bd43988679107e210c24683e10e7617bc1e287150f651cee02f820b030e208c03788108e630d4c1ab8a0913fa12341f085ef0f661c541e2805f0416061c4a1806f111919e600f82a306a6041422b814b026619e43d685ef091a12444818881036e061c4ab80d921d918f641889ab137e26c44d681ab091a0f8430d82f508ae18f213cc4c10026003c25e8353069e125425184a10bb60b840b98185112e09e4418894f135621e44df89b1136a22e424682fb01de0c84081873084f3004c007817304f21cea44bc0b521d91cee413887112de25844b288ad05f612440778105063a1cc60a293688dbb2c3c3b084228db71dcc4a281e113a11a3e47b86eb2b6626d213cc4bd0982176c13b8925122e229475e88fa84ef06dc3b98a4710a60a54519414f8012011c020801f054625cc41588f11336053c1d88277129a06dc13c83931316128414a899e84f325344cd84c1097a126c249849d0a5a26142ed8991133e14542e18f8a84ef12f41a9835721da03641058275a1ca141a0a7c61b105606ac4b9801f00260dcc1d5841f13022e2c24681231316041422b81330cf6052c39d81b707c20fac4a68985261626520a5ce4f1cb610bc72940af859200241638041003e16c42a784c105860af41518353069e15c441282750702052c06c90ed029e02bc13b827912e625343e488f110ea06dc03f8f4b125a07940f0906484f30024020801f0d1e20c413c88f68d1f12ac33f80f31bf20a3c6f0467f903a06dc41344ab9dd6373c1358f4a815f017c2a780130012003c24585f105c212ac07a82f302fa1e04347883102c21b7405744ab905652344bc4277801201042a78277129a21d403f892d03c225e486982e084ef0024020801f095623dc40e88eb10d606ac22e80f3063601fc09a88e70cf219fc178822f0db60d2c13b8b95051e2e72255c2791062204441381b700fe208c0d78db708263bc213cc1ab08ba03cc09a86790cfe1b6c13c82f10dd21bac0db8dcd04ca36da13cc279035e1ba411884ab0dd724bc03f88788dd324ac03f8870895706dc18d8730829f017c0048041003e26bc4c3890d108e27e44ae81ab046206dc18d814f110e01fc49f81af05e22ec4375414f85e603bc247817d172a42e4374414b8b6a0b2400482c7008e010415e82c30b6209d41c083b1070620942608571003e153c25e82a306a60d5c1a780e10416061c1ec814f07262b540588493093a112416f85e1095627fc0a58987127e243444b8a1e93ff21bc43a886b1122225e0d78acc8297007c2458b37029620ac567845d01e245020a5cb370012007c009800f15e2225c0a5892f17e2208c0808d9a912f122c40e88fb114a245c22e814d2281052e57881af1b2237046dc814b1b4d12ae004838117263e044da8945132227fc4e88a1f112208dc0d7806f15e212aa13ac0130012011c412801f0a9e0a8c1a9835704ea082c0c383c906d20eac5c98b8b0246225c50d89af130e24fc4238887020a03bc0d78d90912f004c0918897259e21e44378875111a06bc57881051b21225e4158823109a2bc40d78dc92342370213ac4c10ae20024020801f0a9e0a8c1a9834f00be020c04080d921da13e42f882e104ea243440e88f111ce21ac178878084eb288c5cc887110f221bc43a8897102221ec11a81af15e2) (ReplayFast.packedGroup 6 0x59425488f112121f7c1f386db0416239c17882390fee240c036880d0ac60f12406c8f1121a061c22e80f3090e21ac5b881628fef0ee41db837307262434249849f093a117448b88a5124e11fc96c46db858e12a448482290fbe0f9c0b280af0b6a1b6c99789028db7017c16387df058623c415e88f7035602bc2da854f0012003c1518353069e0eec04583c50ac617c427d890d05c2247422e848711f6187c120896e878b0f1449244a98952059411480af0b6a153c004800f05860af4151835306ae0d3c01087eb0fd21fd436d805f265e1fcc04583e10fee158c40683c585ea12342f783b90f660da438a83c48fef1fa40d584c10ae21fdc2f884fb08ba121c17088070fda187c11f896f8626480236dc7e90982082c3f281af210a09643f682e10db61fcc87295a48db70eec86944a982ca08a4254467d936a264412c89d0895302bc2d885b5058e0b0c15e82a306a60d3c25485630cfa23dc478890d0f1203cc60d467d8f3a19f43c486db135e03cc61281c7182d19f63ce89730fd226144b7898707ce08f46378c1908ba0a44078813310ea19f40c3863b275d12a625488f711e231dc3c4c6db051e27ac62d46db989209ac60c44a9876e1e742608013001e12f41c98493093e127422485db05c205cc3c48c35134a040445e4165845202bc2d885b500120b1c16182bd071e05941bf86db0812158c50489a711fe09e42548a7d148a071c6254a099412009c01187de94130e3c26084bd0952291456c8c7f18ea31e4504842f285a2444276849d0926176c6404a4592de29144f5826b11ee071c6124a45982e313c62d8c5518a60a3c2178ac514bd25be4b988f114fa0a3c0e38c5a89530e3c26084bd18be31bc6318c491832319c135942d278a13b424e84930bb631c20b2c38f045202bc2d885b5058e0b0c15e8165095225bc47b87df00461fbc53e89f904d627ac60c49f998e60e6c63a49eb84d60a3c61444a992e623c413c84a90fde278c5ce8c6893c7071c630839b18c525be13c84a90fde09ac6128891838e30623f7cc4f291231320b2c0af0b6a0b1c16182bd134e23fc4be827902ca270c12c879d9412312a0b2c2c306a60d3c16f82e10be216fc0a0897d0a9e13042b889f108460bd41f9847b13d6120c0b284708f132e6416889f9038e311213cc021004e1fba114c0af0b6a13040098009001e12f416382c3057a0b241a9834f04521e741c786db04f220e4418882b103a20942b184a904b2058416f82e124aa11dc5cf44a995b22e4c50442798b6a02bc11482c705860af4164835306ae0d3c13c820b00fe017c0418a4505c212a42b188248d3f117423089e289531e7436d838f0a9e004c25e850122ce024c25484930932048c44e869f0f1225f49e2896e8f131e2407789bf127e276a34fc38f10fe1ed44b744a98982004c203849f029e12a43c4887b11221a7c4324a45898212f42f885010a8211d430585da84f308a42da80af0f3a1b6c1c785b1098212f416382c3057a0d4c1a78a4504f20b7c92a847b24ee158c5cfc49d0bb509e61a78353057a0b0c16385b50b6202bc114879d071e1b6c52284c1097a09e423d92770ac6177a522c2e1148a25cc478897912fa009c4fc8a091732071c5cec28f19492e661698c70948b291447b88ff11f609645cacb9318e631d41cd8c7a97274cb457ac3a107463e4256ccc4b1dfe0e847824a45948a24c44d289c3035e009c6258a9198b60a3c6244a45948a25140138259126a06bc8424a4593f206bc49782591413317c0e38c7a93f3560c62542798b6a02bc114879d058e0b0c15e8353030a09e443f887510d621e443d886f004e09640d78c4a84f306ac2da80af04521e7416382c3057a0b241518b3704f203bc078897311e226144bc897d125a261c11b831308c20f8c2b1899b0c361244378479d961e0eda13cc6db15b209e4478897912fa009c60a82d118351b6e004922884f3004c13c827721da02c408f879d035e23dc47d86db11491e76497893111521b6e12c81010cef050c719427984f206bc4978931126a06dc12c802718bd09e647381e111f509de47581af125508a605785b10b6a130400984bd058e0b0c15e82c905460d4c1ab834f04f21e7407280e300be020433b88870726048c1db822909321294058819d05be17844ff8b3704ee03bc36d896112b2254c4b28781870a01e236dc6db0f0225140db89f7144636524fbc28d051e368a4a2c8f7004e269a3c0cc150f02306c6148c23210630aa13bc97311e225f44a6802704ed08a605782790b6a0d3c1ab82c9057a16c407280e3110e0e4c1db801302460d4c16182c70f3a020433b805f0a9e002400780c5044a251424b860b02de0b844ff822906fe158c0a7878913224f1403c478981de1e22114c89d0726108c1144945898212f497c83c709f24dda443c013093e047c227932f071d19de2608013001e12f4415881d104606bc255849f093a124c0b7885305be178456644ab908620c40098393024621341db8839070a3c8c72082911dfd09e605785b10b6a153c260801300120b1c16182bd05920a8c1a9834f04f20df41c780ab0ae219dc24f8123110e20c44158839107e211c426884306d60e142558e6b051a3e42443c38f00120df40098123110e25bc4a2897c92df27dc511802718c631d460f8c4f29aa323a443c38f0012))))) (q (q (q (ReplayFast.packedGroup 6 0x23162db868f876e0c4e223839284530d5c00f80e314fa1cec0098009001e12f416382bd05920a8c1a9834f118a14bc347883110860f9457f80c5102e08940d3850b0a4a08a43058a88845308fc12c831305d208a426290b695ff12945cc468f86ae007c07188c50a5e291439d823f01ca29f405784c1002612f416382bd05460d4c1a781ab02f612940ce849901620b7c20385e10bee288c3478767141a28cc4b28a470a261e423b3c773038a1e9a347c05f1382253c4df868f064603bc3b3417b8a5e291439d823f0c3e024c02f80af0982004c00784bd058e0af4151835306ae0d3c06282250a16149430584970c2217dc17084070b6e05cc2628a23152226b44d888b9136a1a3c1f2845702f52a460d5861f00260024007936b11922c141f28313216d288e17482f513b523161ab801f01c6024c53e873b015e004c004800f058e0af41648353069e2a442db8229144615d45ce8027128a27b412c854115fe270c8ac850b13e60b7c058831f0c0605045b888c4973b024c0098009001e0d4c1ab834f1062215c12c854115fe0584285886117320b7c18f8603102e05045b8c7c10d3a4d92548c357003e038c00782c7057a0b241a9834f152220c442b8aff17322dc40624b998982004c25e849f033a126405882df080e214c33f85e10ee52a462d98357003e038c53e873b015e0b1c15e82c9004e2a4426b89451732041408089e7093e230a5ccc38f0982004c0078b99018a254c24f81a3093206dc4f3840702952e661ab834f16e314e41124aff801e0d5c1a784a5018a2b6629082249523130400989b9148a0e4c0918a37020a05942be8a51092e101c0a581c5051e38fa53ec01f0e7602bc16182bd05920d5c4158aff004e1fa44be80e31446131453e84d7132929f64c2882b12e6004c25e8357069e14bc11f83e5148a048c4c5810514fa253429481b70a26395a53ec093044a02c428588b30a6a0c748968194948b003c25e8357069e127424f8525044a0312511c5b72a360eda504c7e9130a003c4a680c1036e02645ff49eb904e00843f349259f0e072c77a47b398be31b41368c488e770b1c39d8925015e16dc3d982c9103a0b0c47882bd002627ac26b8a090246288c4b74a09923a242440e88f7002612f424e849f124e149408f88a50a1e04047328e57051e05924f5c009008e230239dc2c3058e23c405782bd05921cea492c2c3058e23c415e88f7015e004c0078353069e27ac3038497094a17dc1708917114a249447d81731d7927ae16482c7058623c440e82bd11ee02bc260859b0896127c452810112df3a24721826d1cc1221e05788c090bb1f7c00480411212207447b8013001e047c45280bf0202025c5fc47f7985a30c41368c3a8f670b0c16388f10592207415e88f7015e1304009873b0f661fdc1c981231222288c0b2857d124e125c203814b107f0a3c408ce5f085e398a3fbc0af0f6616dc16382c9057a0b0c478873b1212207447b8013097a0d5c1a7849f093a047c452892702020c743fb88ff09ae2474292850f1d3a3994406c28f1cad1fde4528909003e003c1ca802307c6138c3ef9167012603140ca82250d36142c38f83d28f670b2415e82c7015e0b0c478873b003e207447b800f06a60d5c1a785750b661e24223858b093e0edc49388a511fe0c7c08080230fbe038c04980c5032a089434e850b0f82180a3c4c9090982004c00783930b3624441db8607092e129447f82e1122e101c1c2817300f11cee26084a1262a207447b80130942128c24d8927023e227448883c58afa05967348e4904da3a82057c4c1002612f416382bd05920d4c1a785b102ca0f142fc80af11ee207424a84a30936245c203811f114a2274488857d1cd23a4c16783f511f6243417085630bb517be3ef85b5804623fa057c165015e16c42da82c7057a0b241ab85ee8db70a441468c6e8bdf004c251849b023e17bc4188817109a041c1dc45ef8936128c44e83b9091a00844a287eb076e0f64071448d891a30da1dcc3b914fa123661681c7185d0ee611483b91c7a072c72a43b9838a0ee21e2c165015e16c42da82c7057a0b241e284c10026128424a84a3093621844e0811f080e227451f848d076e052c4f980270f3a0a3c61e448d8946238c1ab834f07ae0f6411280e312e2203c0db809500422ffa1e2c4a1124d0ee60e4828f1e7508a684281c503963d4a0b2c0af0b6216d416382c3057a0b241a9835704520594418882b103a1f4442183e7078a20fc246882304160f1c1dc85ef0957009441c448d8592059411488430fa20f9c1e2883f058e2074161882b057a20c405785b10b6a13040d7848d0ae243241c78839004a2a4456c448d858e0b240b2881d058620ac0d7822910861f441f383c5107e0af405785b10b6a0d4c2b18847095612322f7c7890f3912ae0d784ab104a221a254cdb70392370a246c18710222bc40348cbc878b0b243e882c7103a0b0c41582bd106202bc2da854f0012003c151835306ae0d3c1dd83c50ac6211c39d848d1046022c0d7818715e232f2246c0130012003c27d85f110ae0b840b0825906260ba43ce8adf039642121e2c7d1047a06b4151835306ae217430d82f5091a0f14411820b00be17bc3d987b70c76430c069831b012643b441343c5877612f42064165845202bc2da854f058e0b0c151835306ae) (ReplayFast.packedGroup 6 0x122c247848516c5116e22d8b7a912f0fd49d648878936049241cc2c902791fde88491188f3b0b242dc47818afa17fa299c5330f022af40838ab28f0304040818b248a672bec54f810515e50fae1f585328efb162c2dc473b8c3e0c6428785c524851bae1f88a788d2303cc34846e1820604ca348c3ef055e44c2255c54b087a101a246c43b01d2410424c8120878b3dfc6a8422985fa0ca41ac41d38a7244ca084c35f223e4912057c2c705860af41648013098202bc39d8109092a128c250849b10ae101c2cd85b703a60f14418894509ae08a21e2c4c10b360f1444e8817020e21321e2c48d095600844158861078a2132255c80f0ffa0f143f4448d803e0d5c44b80e307b212340e281b71c9225c42be8960891b052c71e8e4d1cb20a56136898a8453007c260859b097a0d5c41889c1136226e444e80210fd6225c07192f9129e0f64288814b038a391a0e9c0af057a042425084c10936166c2db8013092a101c164885709461cec00484bd058e0b0c0e98041008e0ebc44b84d70842149c1148831136a27044d8894f137226bc44e851107ea3a3a114c4c10b360a540db867f129a25c44b0889d0789074e0e9817b0f662b0c61741d3906225cc44e87f6829f09e425587d0825f0a4487041098452042439d812f0f3a053c05782c3057a0b2442b88c5091a0e3c14687b318c620ac9e28101093e22ca097c14f021208a439d80af0982002416382c3057a0b241a98357008216dc2ba86910a5e1504285861122b2166c87680b1087a024c06c820b0dc20a8c09786e9035604040e946e990c2208c40b8619063e180c1788237034e4362097c09310ae0a8c0978823173a06bc71f412f835604bc0e9c8e31152186418f81d2825f0c740ca86990d3a19ec3e0812f0c0603cc2128a2c8dc320ac4cf88b3063e180c08095748d23215c1a98357069e18f4348822501c21b844158985132a253428981b71cae040408288b3093e262a370c63d044a1b8437486eb036e08646a4826d1aad1bae25e896904ee2564287808312e2140430385f68dd31ba47748d3d09d60964029821903fa1f1c31a8b4e8dd31304009800f036e201c4b4850f12e2181c24e8497094a0b844b2840702e61e9a370c5351dea3c1c1468e468a6b05f40e3902504da3eea0bec17d1f11053e08482290e7602bc00482c705860af41648357069e20c44b989ad0356053c3d980410b6e14d44dc863d044a253c2898f891dea05f61368f54829f0b2415e8831035626b41618973021208a439d80af00120b1c151835306ae0d3c0a780410b6e14d44dc863d044a253c0be81c70d22144c897469186ae0d3c31e82250982003c52280c5094a166a31ec4bd0c22149229ac57505460d4c1ab85410a1618448ac89c121da02c430c80d91172082c192892f03a7180c178823721b1053e15e82c312e608a44434109845202bc00482c705860af416485b310ae14d408484d7008e05ec4608972821314d416482bd10ae1b842d982290e7602bc16382c30212053c0bdc839244230f20a7c3570dc20b2415e82c3058e02bc39d82290b6614d408480e301ca13141518353106225cc4d689b902fa02c40bd4109a43e215c26284c10026003c25e82a306a60d5c1a783af075a042428585290a4a43b424e8497094a182c04980d9080e17dc170820b08420f240b9818513fe18f40a78b37113a186c34881d312de25ca348c23f046e25220e9ca9126d62362084c2250cfe201c0be81b712d208fc1f286910212074a348c1b7129a09dc0d7820b0dd2036407789f7267105f64b989b9129e08fc90a87830f0a1a4435f81d3035e24bc105808300be1bac4d582f301de123c0be4535898a08a439d80af00120b1c16182bd05920a8c1ab834f0f0225cc4d687b3008e135c4dc823f07ca074435c877d0a6a48542858225129d1e0637085b304521cec057801300120b1c15e82c906a60d5c1a78781008e0ebc1d684d714122e2c2148824941b25645078511142d19f6506867d2671282650484c10026003c25e8a7d044a149424b860b080e0b8421081730ee63d7c50f4a7d941213040098a7d092e50ec14a4a7d801e031426080130012101c2108f5f140e257446680a11a9d28262608013097a127c25284990a4a101c112829588423d7c4238a2d12ba0a5450d48578026047c24f81228f03004c0718c5f0db630bc0d1811e8dc316cc114873b015e002400782c705860af416480410dc2317c3d9897314121b6c876956b185d1b861648009058e01042d982290982004c00784bd057a0d4c1a786e1017e2a2424f84a50346067424c84d707260b7c20385e1186a20e44d689a713621e044da48398db60a4c63f46e18e760af487686e1057a1cec876880705920b1c0048041045202bc161883912e6253c04c8c0f17fa09b4600483991822822403c9ad036e256233fc67f106108a639d80af058e0af4164801f0452201c41888430fa2009441c88c509ae215c54490ed0cfe29f2544c00f097a0d5c1a780c1017e0894252852494fb12f4876852913d6144c04c8d54900f08a453e801f0e7602bc00984bd057a0b2401082790fd61fd446285b309ae201c544849d093e2914292880f023e1f6c876850f020227ac0db8e56951300843f584c10026003c1c981230ffa04140b2857d101e125c2528407017e052c87681b713d5)) (q (ReplayFast.packedGroup 6 0x3bc13888f1121a1f7c481874511fd09e600984c10806166c0d58127069613ec004800f097a150458e84f90be217d4a89832f064e0cc41c0811d0a5a2ecc34f849507ba05cc91a88e113fe03bc13888e711e224343ef890311fe08e4348427184f22242078c127157a02bc1a584fb00260024007858f0b7a282442b854f0936111c24f8493104a329427c85f5070204745d982710a822c748ac8329044205cc91a88e113fe123c13c889101df03bc0788986891f049c2f7885c84e3002427c8381035613ec009800f06a208b412482550a76516417080c5235e19f40b9848f1f0201e456687730c321ae447886f1121a240c47f82af04e11ae613c8925100e0f345fd41cf89ea2af435c93e927ce112c0e746b989ea2af4057834b09f620ac411881d035e1ba412482550d720024020881d0982166c33f8c49029e111c1db46e989ea20ac057834b103a0ab455e857509f613042a0850b0e1a214c2cd8831093e1ba2429c575157d1c3627a80af157a215c35cc58f039e16f21a5c25303b5073e2608abd0b3615d427d80af0ac62afc07f8297163a095412481cf0fd2262c4c3899f1056253422893eb064622cc9a78b630d32261439a8495086e0fd44c841cf963a09241298255045a03fc27d800f039e252c4938971101e218417881af055a06b49f580bd11c60c849a780950d2a2dfc37341cf8c322c74129825506aa08b407f828509f60024429827712562584475895d0fce209c1788451055a06b49f5813f115a007c0228325072a0d2c89a8a850e1a1ae40ca8439039e025c85748538c322c7412a8355045a03fc27d832310a64fac09f801f00622ba41568a8516720bc40d78ab121861ae43e181cf042e180a59cc8a9269e1f92542c2ad0c321a5434e954f0f8231842ff8a8512612ba6129825506aa08b44738ae90fbe229434d80950c76033c02f8069030e21aa58ec5f506b12ba612a82530fbe4d3c4524853802613042018009097a048498d84a3033212642a0839310862384652885306aa094c27c8aeb176614545668f771596207255fc0af27ce0a649ec882b10c2208c188832f066215040ed861905e2209c40b850b103a08bc0d38603055a436255ec0af0b7527de4fb8d94957704147414a95952a1fbc1d1839d1e392a566268f1503923baa341c1af182e1a0c57480f315291a0e07a8682912330944488c16948b0fa42438a449563186419191348e8b1d14348c06d0d211d1624383e9163a2ac430c80f314891a4624383e90d221d1455f87130c321bba55cc61924852ade0d58ab915762adc55e836b070a2f5259ac5630b6d2c8616485ba963f0b1c0ed46f1963e0c7c18d8b2084e30fa422c8487148a09c43784715890e11643a587150e892cc67758ef307363bb2594cd41038a300a492cacb124a31aa565c1c5038e328227ac4f5159615249da4acb89ea4ed42a185f706a616f2554cacb1552071c7af4b239b82385c1368de695c30c7c3014a73977610da3c3c1af1595157e66e8cc519d1123e1708b23091e2d6459c81e11681123e2478b1d16520784590448f811a123c2af8b5f167607845a2455f854a29cc2af8b3515c22d1c0d780f50f0d2c8e0468b2316a22d2c59f8a730abf06dc67044f589ea130c2af85b6965f186418c92d52a9d2cb65968481090e2cc2596cb2f08fe2cb22b2c2c30aca09f26d3c3250bfd364e24e8ca49b2309cc8e581c728fe1e326afd0790aba19ac3c64d5187364c5a676c39b11fd335e0e394a899a3125424c80c4997f16bc9d994a709c932962a284f1081529ae2a58a6a9947107ca944c8f86be12da640d2ad2395303e3fb8c0f214d31fe23b84aa981313cc9bc852d04924f22600c365191919d633a879697f730245fc8c0115c62fea63ec5470add31ee046850721f2238263cc771247a45ca63ac54d06ce42f2638c0552a1d31be0c4842b024931b60038b0b88822c2a634c4e9096d319e7af81c51595318611b82f10695315615481050261314e1949318989700ec6af4a8383562a0a622c2fd21dd1ec62ab915101ea1ec2620d41109364d5261dc3a908820e42614c365098518ae31583f6984f09bcaa2924c9847096ca63952698370f1c8924c19869a0d541114c1580a64072609c8af0ee5303e180818697e302d46af4beb84da08148b14bdb848a43ac0ec4bcd842e4a725e1c2b705360d3413e4ba1974206e25e0c28f244d2ef6224839297771cd43de4bb9a50600b25dbcbb70736491a5dbcc411d9d2ece1d880469763071c14794a883030a3c0c04bafa4ae3cc25d5d2ad0ab52ea65d48e8b08863fb25d4c441088a39da5d1c06d233d2e8604c802a973b094c15c83588d1b03c4245868d02f12e6630284f30a4d2dee01d813c82370f8c08d4b6381421454abb4b37858a07621eac3e50a26485485983d4964b091c070412f93ee04bc6c94aff84de0974a6380f695f714049ca850495e70714577c28f20e12bb6845921d26f92bae1c0918506f52ace1939318953f0c0c1ac4a9184e6105c4c4406b80d603bc5f946eba6a2452c3754a89802a128c24d8120945300448c84999933226242a98a289333155c2a8899894fb0bec9e04a7984a6136c2a04a4588b20dac87a4a1f89ae16ea504c5630b7926ae18b819292cb15dc2ff49498ac616e2247c48f12922bac23f8aec929312042438aee891f) (q (ReplayFast.packedGroup 6 0x26c23bac77514da29840508a66890f4f9c24c8124858715f45398486841313c42f885450ad60824161884b092e50f42ee484b858632949c7832d05fa446c1ac483d85fa431241bc3331067181c14d48219c76181471b47fba0da419a3f8d20d191d1f8e00c8e268f531ea492947d585a21ee613691a920cd174627485d08f4f157c137826d19791e2624d83908ecf1bec3948c468e1b152c20346f187564862374c1bf27611ae602b80d92abd1a7e946903717991a461d48b5a8d070124959421d86ce08722fac00d114d17be0e281cb1bad17b6799826f1e05073e6cc81cf1b45163e2c78da11ce2104c748458f8b1e367420b8e6e8b631ef439a84388b1f10542088d96890f15f457041cf885e3672078c7b90bd901ae16d85dc801717d418180f106c613e4005858b09f60d9c1b280110762094c3d381cf0bee153c243804501161a0c97691af00d617bc2d8858f24f516c634f88f50fc623e4410886d054a008c967458f8bea0c0c0e785f70b6203c42c5836306ce1e9c24383650762002c00884fb04a6011497684f9011646bc03585ef08b21a0c2c6858f064e2c74116853b261e1a7c47a890711d22adc34887e28d3f0d8c1b28a950d3e278c642469f804a009c3ea46838016011418185f706c60d9c3d3869f0b6204fc0058011011601141b183650d051a7e0058011011601141b183670f4e0d945908683a35e17bc425885d152917be005804512fe24dc48087f10d06008441e44878bea0c0c0e784870b760d3c170448784aa15042fa8303039e17dc07884bf0b62184458e83270652166c24d9158839f17c42fa85d7118203c41b183670f4e094c1b283b109f2002c2c584fb0b6e4fa42de857517660d5c15e85410a16073c4bf89891306268c4bb8b9708b20fa424385ee839f0d9c1b186b9039e2aa45cb8459120e2cb449488f907d217be18f85ee8beb1ba4078836309f20d9c3d385f504a613ec2c585f10d3e3e5478a8fdf05a624cc4bd81af11f91a7e374825301e2002c1b2836307621bc402282550be21a7c2dd85410c222c741b387a70ece13e427d858b002a004425d870d065e0cc4296849502e620dc4b38993123628044a38a2111ae292c11882f1055a0fa4243845925b11bc6374854f01e20d8c27c83670f4e17d412987670b160d943c48fd30de220cc3f746f186c6320c1b1836503960e8448788f5120e2f545eb826b14891a7e37480f106c613e41b387a70bea094c3b3858b06ca002c16482bd0b621a7c5d988530ff61c34378826b1be91ba6078836309f20d9c3d385f504a60d941d8858b00164fa42de8bb3057a1ba4386898911ea319c64247a78ac610822fac2530ece03c41b283630762002c2c584fb1096217434f85bd0bea09540228a948d3f0b2415e869e8beb17c42fa854101e2162c3b3825309f621741b38015002212ec2dd8b1d0c22222ca8583310a5a12540b987a714020dac510488b84a61c34794485d909621740d7898906d6260a42ec94106d624ea425c90f06d6241a386c7fb01e2002c2c5876706ca0d8c1d8870d0d3e2c8441987ef008a09542a08611109520ce1b1836507420e8c787469f80160d8c1b28bb3152a1a7c47a470d8ff61d9c2c580f1002a12fc00884bb10ba239c419870d02e6129424f931b11151c3607887fb0b161d9c27d84bf092e124c386888a90670d9c41b847d1065239e25f84bb1182178424a84930a5a222e2cd888a9183181c305888b8b760d5c2a0483786ce0d8c1b2883690bb1fec3b380f10b1609242a084fb0a421c36005836306ca212c5908b351766214c37881cf0e1a072c4f1485386ce00541b28b8a90970d9c00a8363097e0d94008859b093e124c4578173106620de7c0839b00f120ce4c989d304b226da3fdc0f100161d9c1b28363076212fc3c48bb3008a0b249f48b2104aa150458e86130be2166c24d9159041a3eb441987fb1dfd20ce1b1839b1f251fee1b2835b1e9a54b4960478986c60d945ca476781e20d941b183b10b1625fc4e2876713520964129836506c60ec44bf890109f624dc0d78f008ecf03c41b283630762162c4bf89c505d20af493d85bd141216342c789e513ea27a418c845104a61d9c3c4824f049224dc0f089548f130af458e829727cd1d9e1b28363076224044fa8619097620f407993670fe209542a09235163a08843a2c3dd0a591c3600a8123122a23f441088f901e6041449f469f86c60d9454a87ef0d3e20820e7c36306ca25040e7890e84a7094c58f46f1905e23d4013898f002a0d8c1b2812312ee04144f18c368dd3002c023836306ca230435c8b930d3e20cc12c88368d730d9c1b189e51552240234fc36306ca2e4c01388fd04b223e2035c00b008e222c4f2884b13f6262448787fb004e01aa33ec26b04e6399a2f7c61921e503c6078858b8612159227ac99f130a22cc13cc94d04e30c845b140f189ea03c413880af002616ec50484a10b1616342528393024a13e49f3811d0cf109c6057834b0982004c004800f024e16ec50484a10b16163420186070c22125c252861510ae0e4c2a0889d06aa092412a82e1018a01040b9867d0f121d9c61a41cf835e2a52078c4f5039e130455e80f10b3606ac09380af069613ec00980090b7a28242a7840304f208b41aa825527b2010409084a3033212641c988e1194a13e41db89ff0d3e) (ReplayFast.packedGroup 6 0x100c467807b05f6049445c82591cd23ee444e8431102e3e9c590941110710bee009807b01eb0a7409080f18be21e7203dc4c10aea166c86e80af01e201ec07a88cf05f6232c24a8451098212f42df85e111aa0c0c19382df08fe0fd414c814108e203fc9d5874085f701ec07890dd0026158c24a870d084903d603d84950aea13042cd90dd015e03c403d80f500260cbc14c842107aa03fc25e85bf0bc21c3418182df028224ec17d4421865e0a6407f84c1097a16fc24a85e106060b7c1a1950b028224ec52883f1101d0f56260859b21ba02bc07a832f053203fc0d380f10aea12f42df83d50bc20c0c16f950b028224ec51f8a4714a2114423f861f112d0f5624a807a81eb01ec07884c1097a03d4181849081eb01ec07890dd015e13042cd8575001e16fc21080f50a6e0c9c16f829906b2050407f83d51276249c12884f48a6f01ec26084bd092113d605e83de81eb01ec86e80af0982166c25e80f501fe0a641938491892a178207ac07b001e0f5486e80f1084203d405e80930b1602bc260859b0aea16fc27a8491034e0c9c16f83590282093449d818f133e25c4528894b0d3a0ab4190861f18c113d612a8359064e124624a939288432e6429c800a87ab01ec07890dd0982166c2ba84bd0b7e0e0c58784950bc20c9c16f8141127628fc4b8832103221a6439a843908a20bee5168563084903d61ef807b80f6129a051c1c51aa901ee86e80f10b1613042cd85750026002400784bd0b7e175c03d831106a20cbc29680c501462c1447188c9116622b42ff85150f7e1dfc07a88a504622cbc5c68215179503d605781db098a136490a88d8814712f429680af01ea07640ed801f098a137426c893707aa369c3de87bf0f821c243bf869d014625644f08a0f07da4f3a051c2fb12c2254c22983e301450bee17d921513a90f5651f8a1712e227cc52880a107a903d60d384bd0a5a162c07a87cf13ba285c4cf892712e208c405084212a9e1a544d5814102862384450442196fe2e045c781af03da40f207ac1a70c32369c3e090d70d3a03d420e80a10a2a0bec6a38d551aba25e447d82650382098c373441d929a23ac210823f046e25a427d892a85f7028428a89ab05a2357207ac9c9130a24244ac82312a9d01ee07885d721ba162c05784c10b3615d42df829901fe03d403d81a705f6107430c83251b4e1f0486b869d032a024c6048227110613d41878359045a108413889c92a9e2422210c9512a9e23aa20ec9dd133e2284493831705d20c3c156842109f6542c20e4421942e069c9bc8a5116fa1a540ca80930142089c4b842fb80f603c486e80af0b7e0bec4ee88a1061e0d641258245083b252c0f0897085f713042cd80af053203fc2ba893b064a369c0a087c10d3a065404993cb11c2220a03dd0dd01e2162c05784c10b3615d40098009001e16fc58288e310ca23244598319061e17fc1ac90d700f622941258245160222a203dc22d0c320c64aa781ad14f601ec3ed825511b103d600984c10b3643740578299024203fc07885d70aea002400785bf05f603d4210841d0aea16fc1928da702861f044e4869d04e206544a880931812089a210c5bf0aea03fc17d801302424374260859b0012003c49d841d960a0c642ff87bf0c76232400792ed24f2007c01d88a50fb602fc1f3823d1812089c06a8099115903d62ba80f10bae13042cd90dd015e0a6407f85bf05f6004c0908393147e238c50b80f508a228b42b18a0925da0ebc21440f58bae27740a183170982166c86e80af053203fc0c886970d361dfc39690dd015e13042f983590aca08b44cf84210a9e55a42b183b1145a0da407a848b0839108605785bd098a135c29b8a5085f70bec51f88e313ba285c4f9831702860e14229819108721cd434c42fb89220bec4e184211185124646789cd0843050c49d42fb80260024007845305f62c144648319070a16c42ff42fb88a624ec6d381430f7a272439a8385087103c686e80af0982166c2ba84bd0b7e17742ed8327053203fc4948495072610840d4893f05f603c44f88a3d11be285422983850b62369a17dc865111a1ed443f8da708a616c20d4c16717b903c686e84bd098217742ed859b064e02bc14c8929092a0e4c49f849105f606a4210861901fe15d42df86ed01e2369a376c8cf11921bb4461493f815e130423c82df23de0bf449f85bd07620dcc2b8493f897a1ec626b8502884312f426085db21ba004c2cd80af0bba0c9c14c8121125212541c980ff0aea28fc4718a5d142e069c30d847905be47bc1aa82e705fa0c044a5899f1142124437689f3151e11d449382ad035e1ec45168373084255a41d846ed88a60e141f18da90dd924ee1928b84926f2834499d28f0a2a144c5284929897a437405784c10bba166c19389290a0d1e1e4938a2d12961e1c4cf492985fe081c545491b846e2ae20a3cadb028e050c46a491595ba15ba3f7ca950fde072c0e28f608fdf1fbc6424907866e0ca42ee47ef93c61fba47ec1b70a2635522efd16d0bbd14de1f2853691f312542508ca487ab0e141ea48f5834e06b453a48e9864e0a6a448c291225117be6b1812b1ae912a644885ef0951239e04a8d8491830624215889d020e20c2441c8a110e209c4441488b849e1502436d5750bf9179e3d685e690bb0c9c14c48538926364a425c4330526)))) (q (q (ReplayFast.packedGroup 6 0x130400984bd024a048415d88e90bc229dc7ce4063826203d403d84c1002612f40318263162a04940908961057623a42ee85e1139a29dc7a681e1042e250c17d8fa284c728fc26084bd053a26c42bc820114720e441c98a77015e287c2dd85db12920f6451b941107ae162c50d8227027a262c4b0884d0a2204040798d9e8403397c1498f4c82cf34ac6a4406382ce01ec58a8e6100f6059c58a829d1362018c87680f5020206a609d884c82cf018c51f813101ea01ec2df89610352026c0b341a9864a352410b92db0f821a740ca80ff05260a820b3c0f50a3e2582031c167012603d451f8325026201ec26084bd0b7e01549b286970d361a74371863b0f82180428581a9162a0a744d885791472018c1128329120e27342c582d905d2262a031c247048609243fe8943146e018c8a241a981ea28fc19285bf01264d9434e87c10c021a5c39f84c1001e12f406289610a2228dc24a85db146613e44fe848108e5059e00781670cb203120b3c0f5147e0c9430c8131034e01ec26084bd0b7e2c5414e89b10af228e405785b90a9e17c41048ca50bba28f448385670352262c44682a505e629f43d587b721ae430c300822d0a160892098c13100f63eca098c0f500f6004c09882010646098c16680130982100c2df829d02ce27044d789b11b4e1f0434e83d526ca115421883f5136a29dca808f6e88ab54047c143d58b7e059c16680130982100c25e818b07aa3e0c6c190392146407c20ec20d0e890f5602a82cd04be4e2436b432380f6004c14281251d160a347bd431980aa1e8a16ec10705a22732100c07b002604c407a8201050a049416e89cd020e3a2a16ec2591d160404083884d13164f9c56e4201897a13042ee85e3026201ec00482011e5e0b7412d86cf0e9e17c480b8beb249e340c58c8fd885bb01ec79782b184d63842100c0130982100c802413181ea130400984bd0b7e04c410085dd056204944e089b11b4e1f043e190d70d3a269416788c1015a25cc17483250c32069c1689365012604ec15182c521da430c108841c856312f426082010bc2119c2ee8131081203d403d80130b7e0a7407f8b1502420aec14d894906220ac416e82d113ba254410b821510d90b762f18ef90faa17c47c642b1834e24ec0c88a3f12e2277452c86990d2a187422a86390e6a10dc1fc872b0db2096c17482b10dce16a4107826d1df1080603d80130402098e18c812484030b3409880f5034e01ec2df829d138226c430c83251b4e1f043e1869d02ce2304056897304024d94a8080931df23abc131826505ba430c11682110446253a100c13100f60a7407a89b1118202b44b9820105f33be41358ddc840301ec02a829d0f9654ba0b3c29d1382369c3e0869d064a396c49d81950282024c10a83d5129d04c607a81a700f6004c142831d024a116c51f81071cb60a1c1918167028211c44a5820102ca04c44cf42019c9208045d385bf0a9e17c452e82f924ca17a2238ce5b001e0bfc8f7834f06a20ca41058971036e08544938d35207607620b3c2cd147e102471c819124aa1a5c34c8e930f5a18e4238854f02ce158c2488a5882cf130425e85bf0bb629740b381df114111c672484c1097a3a840b292870f72119ca344323898212f42ee89dd04b20c8c4cf445b8812130425e85bf1b4e1ef431c84711cb6392449d845b050e0b3c2ee89cd0bc61f54750856313ae124622a85a888e30404083828d109a3be405684211315116e6d387c10d3a0c7472d8e49127606540a08093042a04c41ea842112990f561948c1905bd04c617e82df069e09ea07ac07b0b7e233c4718131053a22e418f857d0f021ef433d80f507aa116c40b889d08ae0aa462a81331cb639240e2826b114a22cc15f943c88b701ec471813101ea0f5446785bf053a22e418f87810f8615f430c80ad1166116c14e88b9054a2e9472d8e4904ca430c1078201038222b445488a5058a314a22dc8cf053a22e42be828d1df21086135812e87ab233c14e88b90afa3eca07ac8cf0b7e238c03d8131053a22e418f87810f8615f407a88cb0c3213040098009001e12f42ee8b0507aa227440b80ad11660ba4152825917a63d6478590c3045a08040e088a9114a13ec59b803911b209043ed43d58026003c0048b05053a22e4734825911660c8e2b48280826303d446588e30c32233c03d84c10026002400784bd0b7e03fc58a8125024222b414282bb064623a42ee85e1160a252423388db0aee11544b287bd0f8618e439a843702623d6410b81e11f8622a417dc4fb0a4d04c61fc872b0db2096c15882e90b522efc13690c3041e3be207ac8e3119e01ec2608013097a1024201813101ea178446a83f505f60a7418cd1db11d10bee4678013024a22e42be8fb91f060a34749413191c6233c03d84c1002612f42ee88df026202bc4748125117215f417d854f0aae513445942fb8812130417d943d0ae104c646f8409119e1304009856b11b615442bb813105f62de409242fb9f8e3e3414e8ea1051a22e2098c0130242205c14e889d1d4103d600984c10812100c467845111c601ec004800f0b7e175c582831901ea236c2bb89650f7a18e433d845b11660bec0908817053a22749a582b51d26105409842fb88122b7207ac8e30026233c03d82fb0afa03d445c42fb8b1622cc009800f0012175c58284c10812) (q (ReplayFast.packedGroup 6 0xbae0049552854f004c84b42959182227440b421180c6004c10882bb0242181c14e4211906e018a07ac063002603d4092812106660aec41941df83be07240e58d3c83bf35140e28d52835306a48af8d488353085410c8f548263024c10c822712c103d646780630982077c0988609053226c42cb81a903be018c0988609053226c430288cf01ea273418b82111c7e3934732821712c208945508245048e09244a189110ffa28dc10182a7038e2b7a108c13103be018c3048299136203d44e688cf04b2262c10881432b622232108c0f5139a04c40ef80630c120a644d8825913161814009800f0b7e3944ad8816d1042085c5b389608263077c07a89cd0026003c14e89b1026228e4108829504b2262c168823f2b6205b214ac13114723984108c29d084106a6080840a82630a744d880f5139a233c0318013001e08440d485d3146605cc098814d2aa106a62ce829d136227342608a3d052a262c2b682590aa606a214ac8cf053a26c408080ad109908460ef80f5139a233c0318013001e0a542e982eb042256c40b686771119084651e859d098208444c542eb853a26c44e688cf0026003c12c898b2b6205b44468143047d0a5614e89b1139a233c009800f146605cc098814d047f38c41478e3883bf233c07a89cd062e069c03184c100120d3c1ab8353054602bc51c81df109a0a544c582b7057e26c444e8597122208fc17a82ed05d60bbc4468943147a082c03f84fb008213841dc423f846208fc4b08ad9146d0bd6231861d218644dc3cf801f07721314140854f0b590a560ef884d015e28e430e8357069e233c07a89cd062e018c1748295053a0ae42ba8605122208944b0823121fa13142648541146d0a5613081df109a02bc51c80f5139a018c26089b1113a165c12c81310ba628f4108c56d266d077e0578a3901ea273403184c105760b044d885971316096409885d3147a15b42a98e6703533d5c1498fc6826327344678013001e28cc0b9814d1d7638cc1498ea881eb018c2ea8a3d01ea077c14a889d109a06a405782c1026106a607a80630baa28f40ef8295113a06a20efc8cf00c60cb42ec8a3307aa175451e84830b7e084451c80af053226c418e943d13160bd415281de855705bc16f421181ea233c031832d0bb228cc1ea85d5147a120c2df84551362227418e82ab109a116c0ef82e705ea09ec4c541df8c36069c2f587ab0f6e1a548618193045a024c10881de88b7186c0d382c1058a262c48882f50bd61eac3db86952186064c1188237012625849e8894288ab175451e861b065a069c14e93d905320ae42ba8605188a089415182bb1222262c4b0884d05ea0c8411890fb2695108644e840ba7ce213214ac29d27b2163462281319472154c4c540f5919e018c19685d914660f542ea8a3d026203d44d8854f05290f560a0814505be0c044464295863a120c2df83d481eb018c4678131136203d414a828113150a5671f867d1b2904c62ec8a330baa28f4241832d034e13042df829d27b20a642c68605188a08941518a39131615b44b0855305ea0c842058e5881eb0c7414285d91466175451e848300261304203832d034e1f342df813101ea0a1c14a82811316059417a8605081609b42ab8e4528ce391a205c61b0bd63a6c3db8217218625841168224852b28f4241854f052a262c17e82df02820f560c885e70d2d0a562a78a3d0c36069c260826105ea15b42f580af0f561edc34a90c3032a08b4107809303bf0d6460c896081eb004c26085d9080e17541668e5b1ca6165c30280af1cae13ac0ef80f504c215c420491c883bf38f472c944d052904c61478e5081eb097436b872907ee01ee204820880c7130400984bd00f604c403181df147e03d414e89b1051e0a442bc8a39015e0f544c5858b0bba176c166944d08ce159c2018e53293209721eac29d13620a4417dc28f081503d607a81df147e0c94031807b0982004c25e85bf01fe2c54092812112c20aec47485dd139a0b440f0819112861a7427d87c1146e144430041df80c604c407a807b05f60a7416c82a107aa0c8c2f8829d05b20a84210857d08aa0c8c2a780af098212f42df85db137e04ec98e88c1106221e40ef94c125e111562be82d9054202bca1e897288430a7416c82a1015e130400984bd13820a3c148840b133e51342c585670bb6100c53b814a8817108471e43d5826201ec17d829d05b20a8403184c1097a17742c583d51382277412c899e87ab04c403d82fb053a0b6415084bd0982178453b85dd0b1603d4009857d0646158c20193e7053a26bc4b988c1106203cc0e74323815e16e217dc07b0982004c25e812502420aec47485dd0be204c403d801302421e740928bc307aa0aec25e84c111d2178453b806308ea0804217826384c609ac1368e0284c7551c6de4201964603c62f6826b1645018e098807b0026018c100842f04c6049409082bb11d203c417d8bc306463c0c7db8de704e60f564cf8577132d0c8e009807b0262018c1008263024a048415d84bd098223a423a85e085f701ec09880630402098c0098121024a0aec47484bd09824d0a078c4bd098203c42ee4263886a3982100c063026203d403d84c1097a098c14e820105b20a840578a77081616e216cc5770af62702150ca590afa26ea100c29d1cbe080446089c10aee4f9c4dd426380f6) (ReplayFast.packedGroup 6 0x12f49e889070c1a13ec292414d8f02018c00785df09f6053421085d30f3e4f4424d92e68f3f12f43cf47b7842e34f229ac2171aad1086031849b084113d6136901088431e0400780bf044e1eac2ef84fb0f6a24dc6ae8d47029a1314127805f0be2362413682810e8905362ef84fb0f02018c2608013001e053412581db05720d3c05782c50be2126c08f80bf27a21eac2108473893a1652210c4bd0a5210ac1f5849d126d0fae6c28d471aaa362469994291b1505362ef84fb00c605341f58473069e17c42de830509361e04031800f017e089c3da8937084214d2239c3eb1542177c27d814d0f5a093c3c08799001201043da893700be018c26084bd092617848f7814122b61e6400f847309ea197434a87b712b2232404a95708f6f003c05e842088e7003c05e87e708e61fd227ac4f507ce0fc450744738fd606dc2398d4e8f6b127403147ad8936018a1f5c5df09f61e0400784bd07d6174c9e8879f8a5217f625085268ba70f7405f43eb8bbe13ec03184bd0c1a126c2924241a5b617f446d8579117105362ef84fb049e017c3c088f50fbe2474120814d048617c427f879f1206142c1f593d70efe024c9e890ed27920ca41828568829b24741f882410f0222942df88eb012a034c32e90d70d2a1eb42ea85d311f6245c0a695708f5b4a4496d89268f3f177c27d8781114a093c02f8063001e1e7c4758227093602fa3cfc91d0fbe02549eb8513093624223ccc00f017e089c2d8879903be1e7c5fe81c717fd14d6270849b0a69093e12784ff0bbf018c26084bd09262e7a127c4c1097a1eb427d824f1582177a3d6c78100c61304009800f097a1404186820b06a2124c24e85e105be46bc0b747ab88e623243fa809512b11e9e6c48d65268e36023bac013023e003c05e84710eea028c6a3477588e61dd4464810113591e66239821912b1108623984211b0914d64c285eb0a6a3ce2051c0a31819009600780bd0012011427185bd0f324a44266879f043225344a987e7004a22c23cfc1df18151e662718009008a1e6426689251e711e66271800f017a22943ef88eb15ae239a3c0c49f00c51d163f4911313291a7e004800f09f613e404540ef8d3e03bc43a407192121e64038473f84c63e948a78efe8dc724b40f089788dbb26b44a785151381183e0d681ab0fa1179e007824d04860302247c28d091d16d64d2894f03c224ba0b2c22702ca284442189590aaa03cc38482191a41059699c820104c60574384841504da37120aec3cd1a32350a077c69f01de20aa098c56f02c9018e0988063098212f42518499094a1b742ed832b06060b7c0ad8359033a066414c859b02ba0a842f885b882bb12f40ae8525044e24dc809415d8012003c12a84fb010e340c27c806c8263018c2608009001e12f41a78357015e1b8c15d82c10b2e16d492a85e7094612940ce81990726183c0ae82a104463a2c802931b202624dc27d84f90dda1cfca2b80e300da33dc65d843102611cfe004800f0076021c0368ceb19ee3444663937519c5179e2da86e3058a0b0415d80af06ae0d3c03184bd09ca128c252819d0446179c98d85408b6b0d4c2da80628dc70d4c03186e30b6b497c36e414f829e1f7c2da881c8e5b25e449681e112991c267118fc104d63cfa371c6e30332018a371c063094a1b8a376c4c10be215b2371c0af0dc6018c260860f0b2617c414e828105951b8e92a80af00c60ae415f86e30c1e057415085f1084a059600981230982165c376816510b220ac42388310aaa1a7c540416582ca26ec4b989af0aaa03cc7144165820a396c4fb816501de21d2376c013024628e44d88a1b131615545788a808dc7129403145d98726052c07a81051cfe392473485d913ed1b7626084bd093212942f0469f95e21b74423467d833219de2c9829c8cb3262c4b9863381ea052a2f3c4bd0a520e442608597054224dc2f3455f8f4e157c5648cd88c1f0d4c1a784c1097a17742ed816b05bd16c649285b11dea072479c406f86aa0892036c06d00de24e2303c4bd29b9057626084bd02ba056c2f045eb9422132450745e9838a081434f42d9866249c2150c2d9054228e22f3cfc31e823fe471285d984d64f1216cc2d9147e15e44d845d7866236d2266c4cd149a132c4f744cd899213344f645b198ae2b2c635407192421f7c40e8903122e118c038456580422c9a037c06d00de21ba036c06d00d21592036c7d700da22022d6c7eb04b21fb2038c1ad00e116a61ef8a0f137227544ca8259267115a648e88f711f623c430f86328acb1fcc037ca8d00de1f9229bc1e10fca008c411451f84a22ab227ac0d7048208cc4b44491954612048f3448f9f4e10c47dc4483929e041c45642f585ea34a2239c473115a02643ed44738142025c3f344719cae391c0e28c3888b7123c40e4455815e13641a544219a9e071c6a3440b91ee041c4524317851e3982153c39d11fd052e0a582a7086610d47b442a788424012108c4311fd903d614782931021018e0098211024a03d4031800f054e556425086070c1e182c17680c5081622e44d6894f0142353c18b8d7d109610d46b6440b8816041c4649339051a0a44ac8842188623dba205c14b07ab20fc745431789420c5a1dcce93051e398a18bc9ad1172003c307860b05da253c06280a105eb085c69942ed801e08941138247017d))) (q (ReplayFast.packedGroup 6 0xaae2ab8a2a854b126c24e8524848324bc0d7897284731304a1a40d38f02018c009800f01a50806194852c83c3177c181824c82cb02bc165407189f2176a01ec5df04720d5c1a78225007a0aec15c835300c612740f092f701061e04215800f097a01c412085050a8213941ca849b018a038c8929355085220943c38201029a05944ae88cb0142281a100c7cf0f4e093c100826302ca4712127c9850a2a2532120c2250f02018c009800f09360314070808101a7124c155824c80e308e41ab834f044a00f415d82b900c612740f092f701061e04004804100e213e427087ad001e02f43d589370f3209046a38d8904da23c2038c78104720d5c1a78225001e02f401e82b905760024020835300c612740f092f7010616fc045849b0f56124c12682df028201c460389eb061a0c1405187c921aa034a11cc063007a093c1a8823927b1093e127803d06b20c9c126424f807a018c1a682990473112c14d41e180c6130425e827f056e2f0c622827d0b220c242ee403d80c6126c01e41498026047c4598973130e20ac080858e81a7086410b8cb080d3085477a403d8f0200f41768329049900f60418781001e03140a48141007a093c0f0892b115a25644a787e7034e0c741f3823903261a6c34a863b01a601a443882db098e253417882a50dce2e445c1826d16fd0b6e009811f040a14d20f0c24f007a05240a0800f0f020314041830d060a078416d84f5216a2614459892d0fd208bc1f395710d3618ec10280d289eb003c062830d03520c14a208013023e181a0f0c00f018a0c34182801302da078437184c7023e17aa263c3072169093e127824c87d7085c6b241e1925e07844d2424f801e1e040628149007a51040a0801305b6093c15180af09ea131c85a811f07d606a4303c5eb0f964af22f5c00f018a06a417a828d1a9d0fae0078781018a004c08f8535010624ac456894f07d625ac413861d04064daa29acd3d1a7e0c345ba8d2689eb003c3c080c5007a350c12780af007a05240078781018a020c182892b115a253c1f5896b04ee0bc430e82c526d6209a182c1a904da0c12263c00f0f020314041894d116625cc4968997061a069c18e822f0c3a55c434a82030dcd093e01e81490282003c3c080c5010651348d8825104aa09041278305061a09b44ca898512e623f4478430d8f6e351a182c5351b11093e49588ad129e25344758969034e0c7415282f116fa1a540c942419a7e06a413b894c807b05240078781018a020c03187ab084200f40d487cf115a256418e849d049a0c4c1f58305049e51348d8814d04aa0a944998240849f003c3c080c50352018c24e8971015e25ac2bc8fb2807b1e04210803d04b2093a01ec78108421eac0a4800f018a020c01e88ad12a20c7418683eb060a090415182a5289a05321f5c083125608b411b823b236223ac4b4916703ae1502186c781115a256404e87c721290c1649582f1049d09063c088ad034e018c2df8ab9093a25c201ec78108420524041821906360c1401e88a9045e090445281b71eed0906041878111521eac03185bf04a246c415180af058a0afc46d8817029a18740d582f10dce435c120849d11c500f610c878108421eac0a4800f018a020c050893d061a283c1f591b1015e13d407180af1422004c01e803903ae278408f8843098e040474b44f5921213840db85eb1f0d0fae10c87ab04a209fc484814d036e06bc77a430d8f02004c8b382550a8246c405781d709ca242401d81b7023e210c0808e56860b0c1445e414982920932182c0a11391093e140814c849b018c26084bd09264fe20a4c781010612f40a48505001e03140049443011e54c43d5806d196905260a48063093a177c27c8936829305243c085df001e03141c787cf1af23cac18182df069e513427a814d929a261405088b28293052418185de82930b343c0808305be0d3c1a8944d001e03140098185029a445c6bc87ab01c600ec08f80ef0291053600780c50012023c07087ab00da32e20a4cdeb1bb2367c8838d1e81071e04031842b0982004c004800f097a093c0a6824d010601fc0a483950936124c24e85df0bc205bc27d830d05be43143038525069e0ca418280c5126e038c01d803d07d60e0441280ef1c2a37dc9a38e2287d7004c08f800f018a10a42128761224a12ac3e7901307d61084266c28f0522395a210c8b9135a02844a74149849e0534041800906fa1f0c0a487d108420bac02382bf099a1bb421444cd884200243e1804702920bac15c87d100c61304009849b093a20941c7859517151086127814d00fe020c3e181490fa2036403184bd155e126c24e85df084213ec2948937099a40223e8c063015e16ec17584df889604ea0a4c24f029a1f0c06c800901060df403f878100c61304009800f097a1f4427184df0072075c24d8493093a177c21085e102de149449b858b1566047c2f8842901de20946fb8deb1b62367c0a48e148f9f4ce40d489588f871f0c03184c1097a1f3c5508329066e124c2f047cf829a1f0c5f884210f9e1f4627d85de8f9f053403184bd093a4be2210c421044d1f0e0a6824d0f86038a3e6c2190b62242405088a48f871e0403187bf801e126c06247b9871e1e7c3dc87bf073a085c6a547bf842e35323dcc9ed0a2627823cfc21717fd18363d58c06899b133456b44218982) (q (ReplayFast.packedGroup 6 0x3eac5778f72821f03e48a3835b06c20d7c249843b1926043c7048447093a240c2248ca51d0604e480381290f8a215443185c30bf6217c80084ef0ac1043e08780f906ee0df424983a90936451c1ad83610856324c7ff900308be04b49f492f70b6e51542de90d11e4e161c1a7835702ca072c9508f73044a400410b88ec825b0d841d48fff228e324c5f28be300be0e54204835d1486284c501848107c20efc38986ef1e4e072c26a876b08ca04b4704445f81f20ddc1be83a906c23ffc2cf84472009043e07c837706fa0ea41ca849b228e0d841af84b5088e240c21d88c519f63c9c6498fff2006072c2cf84d51406248c3b6810f0d562e8c40543fd86c208348ac851520010dde24d80f906ee0e3a1d2c36119f6324c0648d7481f30d841af8fe506ba0d7c7e5836101f2107c21e8903087e117a07cc0f906be0d8421e8903087e3e7409d93e7058231f41fe40f981f20d741af8fcb06c210ac21e8493120610fc73b83a5083e117e7ce83fd86be37f47f58e77052209bc14e828112e90e961ae835f1f963e741488dfd025232348fb8fe702163fac2a388f52a5222440758aeb06be3fbc7ce8ecd05aa37f41ae8fcb078e33cc8d7828302ee21f2085cb11236503e61af8dfd06be0d8421580f90b3a10f4481843f1cee042c1488f9c8217043433a858281f30d7c5ef8be110b615ac7f5855508120ff442a80f91082126c422810b0cda1994a428f9c821712041ae836106be10ac1f083bd0e221c4c38c873d0dde0f4423785a11752062c08540f990b615ac2aa83fd10aa10241af8feb06ba3f2c5ef8be106c210ac1b9849b107610f424e8903087e211422f88630b3e39dc1f18579074a0434385866d0e96199424280f88aab0d7c7f58555109115ae1ae835f1f96151c20f856b120e124c909490786ba0d7c7e583c719e646bc2498813194605dca9245558aaa20b6140882c8d271a4c0bc4903a00a10ec7f648fd87b247f2084d1c923b2042247ac41f041123be2a688e786c6238e01990c691bf153423a843f080d236e252830491b31d6c88e81e322f5235696891951179232e848919e918f3b2c16b82d31d65230616991068e03104ca84457f85261c02267c78f0ea2167c2bf84cf0bf214bc29245ed84e617b245ec1c909a522c613594d683af16cc0eb93de856b0ea427a40b9a64e04a41ca923f0219017605c805c82670ad409941cd884a0dfa09ac4630c7219ec9db81cd026922b6a3091d9267d22a61b08fd091431e3c3514897a966323a3c5c4110f1643a2446c4171b21220e2248a76910313b4682471b8e36461c8e6453b8a76149a0abc1cb02ad21fe0de83cb041a1dc243cc395278521c682291d090df152c3c3840690db10ac8b94865879a45fc2c74861885e10541a0485989da0a3c169816890a711ec9dc411188620442425c35d2969211e01993c690875504a57483f840a47ea41bc329153d20ce47788eb002d208e1628039027914ae02d80c485c713bc171409f80a60854295409d809e18c204dc35f0136299408893030ce2027c84f409b86be026c383838b0142027482c409ba1524fb404d81bc9043129424b8172902f297c086481186c24e7a407c0531ab51ece2998ac30396071c3d947f5a552466c90347f3893e128c1c947e5a45a04e23efc1e524fd1f6e00087630faf07cc0f5936c8f870a3c3e147cf838e1f3a3e8c4ed1fb51f3e82a94ae8a3b147493f47c986c24fca3e3c28f038e1f0e83991de8f6f0a3ca5547b5a49603f23d6c467115d1e9e029909487d71e9c1f58d4a8f4f085410c8f628f0f125c2c8478180660d9497a44e18a7a1382123c4d70015090e121824728b91d8608690b103791cee2d783b309c91ce691683ab16351c6e0e581b28ddb013c58142ef85de1cea371c0531b5d17761ef87ce847f177411f46e1864a21b2346c2ad18c118ee22e868c8c571054613460795ea27e22f5c0e70e71177e27795048bbb03fcaa842ab88120aaa2e0c4570dc11366192819484a7136412945918a8655a22c7c4eb182915660738a708a6b13cc8d6450d81d248ea27ac3db071d13462a58c6c88b31514ab243ed86be46048e5859f09a215642bf84d507da122418f84590716447428685c121b50c262d785430ad60c24abd447388e6165a263c0e7024112461d081c9177247321a0c3610c550c8e02a8ed4860b127c2cd42f1801a49ba126c26b1a8d08e60958df283c30cd4197811e81a747dc1d7856309c9020e19493f080d3126c24e852c80c7086403440338066214c031403d85a2410a019c063093a00cc01e8063097a126c2964033807a00cc3da80d3049900ce031849d00c6020c12281e1030a08e41918141007a142c3c084bd0b7e093498e91b10402126c2ef82a5012613e40194239810600f412691b1015e0ae411c42db834e06ac40b42cb81021412155c2ab145615444cb420186522d82069c063097a126c0f0820101a5020e1408082806700cc4638a0516e24b6a041c03d0a16020c3c08063097a16fc24d8493093a177c12681e1054a14b4194824903a613e41ac82df0446002c1518141012600cc1658980806700cc16d81930d361a7438f87c10c022a8c50b4033919223542408aa300661c6a16dc1a706820c9418e8a1714b2291c4e083e109220aec23188608597231c49c8a051206069c17883251235) (ReplayFast.packedGroup 6 0xdcc7ce8ecd031a3fbc16a805d1ad60004137835b04ba1b4436b866f0d12054c233840107fe03a42a58e771fda062c148953502a1054e087835f02a6060a0c6c10f03020dcc0668474830303341af81651d9a01746b5810f27ba3fac6fe81811f3a1554204835b1fde153490880e91cee062c0c684a521364e420c6c35f1cee3fac6fe8f9d04de3b3446888b504fe02b440c818d05a2311445f435b84de043c1af82d504ba1b5c334907903070f1c679418182ca126424a810f02ef0f1c1af8dfd1d9a01746b58cf303060ff40bb8885012e02843ec8b2510e50596066810f0726059424a854b07fe0dcc3c44165821e479408781650fca043c1c9805d02ca0604697805d1afa35dc08784a3092a19b42db8d7b0b3e17520c0c10f245a0602178ce8b06b615ca0c0c393021e05941c8839506e6125420087f30cda16dc1ba846505e23a2c7428c351cc2060472842f186f212142cf82f0890b166451d4379992a04a4705437586c2216c40c835b03163b6ca74859f1db10d6e7458e850b3e3a22178cc9b025238420c6c105020622ea0b4d009192e3ebc80881811eed059688280e908860e441b985fa821f0d741af8fcb06c23f44066870b021e39b41c8849501d2410488b8400821f0d747c980cd00ba358c7ae828d06ba0d847e884b511823f6c0b49255152d0176178835d06be01741ec8fca80bb1214178835b06be043c02e840906f20dcc20f849b092a37f47f584a31f3a09bc0b28f67031a39dc07488df024216840938742831b0a348d986d10dae40d433481bb24d252120b2c35f1bfa1024646812d1cee04e40948c23109e041c40c412d81d21c7202ec2f107ba01748fb835f021e323424282f11fd2128424d849508ea1b341ff8fef0aee37f42a58e7702723fb40948164821f017407cc0cd23c90176178835f00ba0f647f3405d85e20f7417880cd090a0d7c02e818d06e6107c1ec849509423fa47ce810f01d204b407c410f86be3fac38690971fda043c7f740f986be33cc6fe800d01d64c3c766818301f1063617880cd090a0d7c366818d07b20bc202ec2f107b20bc4066848500ba0dcc1af818d9f3a125441283b70cda1bbc7f583c70aa1017629782f1019a12141b0835f27ba1b34204837907b212542508dfd1fd23fac2518f9d04de0f1c679805d01d203ac73b83751d9a060c1fe857502ee13dc6af818d22fa224a02ec35f1fd60bc4066848506b61684386805b00ba3fb42db859f0ad51b369ed85fb892a10022fac0cd0721175651d885b0b33040c46e448586c20bc41af83d91fc90bc61b0835f05e21d4c7f242f18e161d2c3a982f1078e1212096c35f1fd637f41378e7728f2323409c812c890b0d7c7ce841f1fd639dc679835f090a0a347b3448586be2fac78c437586be39dc7ce8fed05221214611825b191a1b5c377866920f23b32178c74b06be1d4c73b8f9d019a1c2c17893db27ba100c7f58f190a960dfc7f6801d05222fac67942f18e960d7c3a98e771f3a03343858375075e323423a8fef078e33cc17884011bfa04e407581290d9a3b32178c35f096a119c24c849708ee0bc40e98ecd08063fa416a854b0bf63fb223ac4750dc90dd63a9835f0e1603341ba8feb29c603ac766866d1bfa17d43a58e77078e33cc0c183b702ee12644478867017e040c01d881286eb1d4c1af870b06ea3e7406683c7104a440c2a8c35f1d9a33cc2a78fe71bfa060c0bb826f111221dca2a889b0aa2167c168889f1fda21f49e985d5107a16623a9c0cd07251d2e06683930e1603341af80e929c63fac7ce8001096a068c46f8121024a3fbc09382850e86031410692c48e870d7c7ce805b00ae3b3467986751bfa05dc57f457786be3e7407494e306b60dcc1ba840108064bcc260854d1fda44647f78ecd05aa068c24b82830242273c4ef879d0aee276239ec129103d1c2e066835d06be0e4c7e546ef8036440a366c18302ee204a2fdc5fb0f5119d633a82d105ae3ea233aceb505a63b42336c41f0a8e0ffa2d1c4070802151c21445a1a292101a2c3c28d184515ce52d8a3b0afa26f22b5ca5b12da14445274555a7b6100228ac1c91ee50f1610b83c489ef239445181451491121614e87ca88ff0ca4170446d8522042a232ce89193204a4707445f86ba22a400e801b07490ff61af8ecd1bfa33cc0c1817710cd0f9601990e6877f071c57740f982ee2262066c0cd01f20d7421d88a886ef00cc36641658bf6218a087c5fb098a167c2db8a5a819b03e41b0835f021e0f1c24984470936127424f8903087633ec0b29003071e0ea41d590e51ffe16dc649859f1426290c52d88dd06ee289c1fe847f12da11b4936874310161c7c066809707a1059607c849b071e0d8407c810f08761124741844706be240c1e3842b07520eac8728c9302ca0efc2b982611f560a4412d86d10cde45bc70443bf81f2043c21d836107523ffc223835f1206124c24d849d194a401c2248e830756324c0b283770b460f1c872854f17ca2f8c1ae84f909ee0a9480085fb143229245178a5308fe0f943a9841886ef0d845218a5b0b8617ec52b900109f244ca0b2c3611ffe0e542ce8f7305264a92087c0f90876043a096c1291059043e07c8361228e324c087837b07523ffc79381cb0702007467d8e09072a04b407c8361089a3a0c993944f23c504b680283611e4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x127c2034105897a0dac24f84a5034a0cc419a852d06ba0bdc0198283002600240078161139a26944a88105042a0bd21b5c2f7006611f4066828300260024007835d13a22c141af836108d63a0c4608d7486c335fc0c58e8c86bf0bdc0668e35220e34da1aec00105ee033401982d105a638ec8288d3a85ef00cc23e80cd05061dcc4e882d12ab90bc60198d6f1b1a36046998d5505a64dca11dc4a9184a307c6768c1c83f32d944d64181801e33420a9c9cb01e625e20a8c95712ba0dac4a9411392b225841c28952819b000406684ed0ec64e5c75b410f897a14b42ee40cd80663ed2064c3a126de4b42046c433001a4114337903507160f2c3ee407389d601760008630805b1dc48ff92c880030d7402e8f9306ba01747ae8073096a00041ae805d005a1b54147828d1fb20234736402d86ba017401682d105a63afc7ed80cd24a9029624a85a2811b00b41ae835f00ba29ac7e5405d814a00b41af805d06ee3fba02ec4b5000201cc02e81fd014a0d7c1698f9c80bb054c0ff8151022602941af802d021e107c7f58dfd081203247f6805d0d921b04334874f01fa15748e581750bc63f9c047808d0a12449402b916682a7044c052835f00e6000425a81f90d8241ac0da8f1882a302941af802d021e37f420f8feb19e60544a658f1882a302941af8073000212d435286c503f2081478c4113814a0d7c016810f083e1cfa087c0a506be3c640648fed005a3e740898feb04da043c0df80cd28720a441408e77131a03a40a9857d094a2682087c35f014a3e7478c81131fd609b414088f31ece0714087801b1919044e02e81130059043e02e83808193033401680a500ba0d7c8fc8feb1bfa03240748e771f3a3d9c039828d037a41d48d940cb8b2653dc2cd40c9814a0d7c016870d0a9611dc76690971fde125c039859b050a3d9c8bb8f9c814b00b40528441187601740a8810e814b03341c980cd00ba00b41bc84a1094601748f285b7014a451c0648139053a0bc4299828105ee12a43d98ac31e5a09bc78040c980ba00b48a380c7818e128c88240c7888604b2052c0cd047500b61b080a5005a3c9a052c35d11520d841af8fe507520602016c36106ba22a41af8fe500ba451c1b08fff005a031c1ae88a906be3f94039805d000212d464981cb014a07fc1028cfb003a4864066839514fe00ac86785050c8a401c25e86c5250a07f476982d300b23a9c871402d86c20d74454835f1fca017401680cd245a47946498fff1e4e02940ff820519f6015c97240a580e6000425a88cb03f100b61b0835d11520d7c7f280a50eaa324c6ba8be500e6017406691e51ffe1454476890512261f8422f83a5019603241be83c1072a1c4438b87130e321e0c1e2930914ee0ff448c86c30902190c541802c878b01cc476835f0a164d8c48f930b079e242a052c36106ba22a41af8fe500e6017400084b5037e03340c0922d23ca0e546498fff078a14bc53c80a509a6117c1d2876909de1b140fc81ff18f50f161b0805d06be3f941ae88a9019a47947ff922d192606041ca81bf1aea3c9c1c983cb078a117c1d283fd0d8241ac8cf81ff0a1243e4470808c87fb0d84039805d000212d40fe81f903fe433c87c900705ae3b4a1e2c0730ca64ae21bcc49b23f1023e00e808e86eb0b5412e418d84d637f2039c18d019a01cca8c82bc86b70f6415e42f79eea382c7948c951d0a071439e42bd8432085c6a7427f8a160f1211dd22d23ca07720c6c07306be085c7b3407581d210fc0d1871c80e70d7403a8fd500e6358c10a8f5c80e70d741af80731f9505a607490a4822703348fc40a7892e1254296407580ea0d7c7f480a71e320d7c1b08fe5022637f4204805d0036488c7f591251fce09cc066816925521a9c3ab91cb0ab63fb42ce854b030718442c9416986be071c7b3411380ba044a053c07506be3fa402e8c8d014e3c640b48fe706f6072c1b0835f1fca102420f8dfd1fd609cc95486a90d4e19a43ab95272396156c7f68ba90b3a152c2cb828519ae3d9a0b4c35f00ba0d847f2837b02ca107c2ef40a780ea0d841af8fe51fd2029c0b2805d019a47e42ef4165806631d2053c3b700eb029c03a40f99efe3602053c05d01f217d406680a702a347e42db85bd0a960af4aac859a814f017407c8395075603348fc80a7021f152caad40a7aa2205a4809407586c2400403983611aea08547b94073819a463a02ec36106be05447f2805d01f2043a02ec0cd06c205441af8fe5021e48b408783c706c205446498fff019a0d7c7f2805d01be0e9403a81bf00e614bc93380a589a61924015407586c205440b2407380ba037c0668151074a1ffc087818306e61fe4228839510120d8467d8c931ffe35d45f28be306be3f941dd835d000206fc01580750c8a191c11d864f21821dac03984d509160bdc1c983cb092a029405388030642051423787470e82430c39785a50831060e0a8818186c203341af83911fc9059628a87e082a303340b28151021e0e44075837308ee10020b2c0cd02c905dea8a817082cb0d7c087815101d605946518feb00ba35ac92a84010e1a3fbc7ce8dfd08120dcc7f6826f05a6097436786d30e9e1b142ad91cb0b3a3f9c5e4858f1fd1059623b815082a70a14092415186be0594066810f1bfa05447f5866d092a12640bb415186be0594066810f0302) (ReplayFast.packedGroup 6 0x240078b050042277408c8337093a125caac89cd04fe2c5420389a50296041c1478e8a8233003c0c08119020900860078181020a008408cc3dd01890086009800f00660a0c0048b05020a024c0c981e1134a0a7407f84d90d3219ec34e83250c32069c0c0832f162a087c14d8db502320d4c05782b711f605844eb897908c604cc346913f004224c443d87ed00fe082a0f0c013001e00cc1418009160a0c940c0850b020a024c06682910afa15e426c89cd13ae1a7405787c1092607820c9c0010026003c019828300122c1419281810a16041404980cd0c061f0434e84d9032603fc14e89a5051a0b747c7805509da2b943df4181878a09f40c0803305060df44e68105019a13040098311134a0f444ee857d04e212640d1840713a208fc751846b1d2509c6000803305060df44e6827d0622269408283c507a227742be89c9030203340098009001e0494582823f04e20154acd904287a300cc00784a50c2e0cdc06243c584fa0df408284c1001e0c442cd84a50c2a0bb40624311820a0ef40d183c484fb0df4260827d06220f3e250859a862300cc141827d134a06041be89cd002612844ee857d0946049474542658c3a09b4132959284fb128c142818100660a0c1be81050126033426080130012003c582827d0942277419284d90d3a1f0413f85750c0622aca7e82f684ff004c8ee829c84fb00cc141837d139a004c0078009160a0604082809309820c441a6834f06a20ccc197819512a21a5434e87c104fa125420389d1020a00cc1ec82f700f20de410b842f200109f64ee8619034e00cc26085752b12180c28889d50a8211542c888fb04fa17dc1188979144655320c0c03305060df44e68105019a130400980ff03020a344d283c504fe0ef415d849511560a644e8832f07b2254403c8217086240021e2c29d098212941988593015e0a621dec00f018a0cbc176418180660a0c1be89cd020a13040098009001e0bdc45584070932060458282ed020e0cbc4d2437d80660a0c0098009001e0df44a8849b093e2c14176834f065e26941de80ff020204ec41a43bd877a0bdc21f8e50877b00cc141849d13ba04140498013001e002424f8b0509b21a743e0869b0e3e1a6431c86970e26126c1be895105da0d444e483c50a1e27542a084c5065e269430c834d064a069c24989d1019a0a3c14385ff0b86276c2fb84f90a9e271c2d383e10902275c1e883bd0cc2135c1cc89c2878b00cc141837d12a2126c24f82ed065e26941a7849d13ba004c0078009160a0c942498105012603340f08f770f820a3434e84d886fb0834082849f0f7d0de610b901286d71304009886884ff004c004800f04fe05821b0c89d052a21321afc81503750b0e1508e8a84ff27340818b04822f05844e180230fd9041608284a306c234dc08b8033050609fc4a88105042a0d7417b427f86c20b0a08bc361020a0f2c0198013001208341138c1921da128413f83d70cea0d7c24d835d022e0a141bc93cb068642bc1ca80450e390d7e06680332ab909fe082801306c2033424d835d05ee0d7c09282852a0234da07cc27f01f10d860198283019a0b44082849513a20d74250849b09820bdc1b0846b1aea565ca80940520090d86082835d05ee004c007803305060334168800909462c1424d8361024a0a14a808d7e86bb13040099322858700cc1be80cc820b0e9408241df88aa00248ab81218762011208bc0cd00660a0c26080130b3604941e28117136208fc16e88ce822f0334019843105a220a2082c033050613040098009001e045c58281050926125c4e689dd02420ff44d2859b024a041c0a3c57d1d1504860828033092e004c00782830012045c0a38b04820b048424e810500660a0c4e88013001e002408b8b0513ba0b0c192822721da0ff428589a503c21f0434e81df02750786019828313a2033426080130c02180c2e18575051e15e44ed877313ae252420241df81fe30641928033050606440a283ce8243004c00780330506002408b8b050982101c1b5812502420ff41614121824200cc14189c9139a004c260840713a20e4c03c83851386041408b836b024a0aec0078009160a16344eb81e1044e306462593c92a164f2c28587ed09c2275447d809703be132437541e1824200cc14180130982101c17b8951042e18442004121820a004c08b84c1080e0dac09282bb001e00cc1418009160a2c5414d83330585045e0198283019a13041ae82f7022e1fcc24f81a5139a0cc44d288db051a0f5208bc033050612644e8810506ba12944ee84c1022e04544e6859b134a15f476d901b08d64012082c033050612f4082812103c214b41d289c912a22b447bb8401842a35e20f0c013097a089c0f08b728243004c252849d02410ff625e8227183243b4a858524858700cc1418147939212f44a8852d15a202846bc410580660a0c0098009001e04141f9835d074a05844e48b05028e27442498497139a27740818457058625440508d2e8587089c1bc850b058626920a3c14708ce00cc14189c90026003c1ae8009160a254405084c1080e12f424e852d15a235e20a3c4670026003c019828306ba00245828c1906f226940808e35028e0f3e0c2887a878b033416880cd00660b4c71d43c180660b4c74f43a5819a00cc168837d85a63b721bcd3d927910d7626080130932)) (q (ReplayFast.packedGroup 6 0xdfc01f838f015e0084077806d0b5e0bac0ee800b09522b5411d8909103a21ac48688f111fe24740a783e308c2122c179861f01be017c0b1406d8b1609c42b180ef0026002412780af0042003c2dd806d008e07541ac819f011305bc2498021098e0a741b08d9a80db008401f858b04e2158c0778ad5015e16ec004837f097a01b40ec825108aa43fc86f932080db002400784e322ce13ec27c808900da08f2127c0210026003c1274271804200cc009800f0bee093e1878303275108f60a78bf2832b0664263403f8936065411e8301007e0084009800f033212540b7423d807e00840198013033206540928213864e0b820c9c3eb0b62064c60683a311fd083e004837f0026003c4a9883302a21fba07cc2ab01f2261a0f0ca6f02e5064e2d88ca11fba0a9c7f9416b86a20d54170410580660bf417040f9855628ac2a98a24816700cc7e382d3205900fe127849b09820f3c01f4095865a208201fc105012a02cc24d8033001e12f425082a1092a128c1ae8195015e287c5bb8527007e10cc14a8483027a00ec05e80f8807f02cc25084bd0936041415080af143e06542518033092a2ddc29385bb06ba00fc04a816b137227044a7851108e23a3ca08842f1cf905ae0ca84a3006612545bb835d0afa25c40db814b06b6395a082c195016a0412098c021006613040b5815b153204c2082c49b09460d84745403f8166126c08288f7032212841508e8b094606541b08119007e04f2082c4a302090606247814a826700043ad4105812a02cc24d80210066004c0078495094206540b7830105c20d440828e8b054215f40c88926820b0d84082840a812b126c04a84a1147d0256059849b136200cc26084bd0bf2166c24a81331222025415080af143e128c0ca8a3716ee258429381b70a22395c1488f54812b02cc24d81331222125426085f90b3626c4019800f032606040ca84a302322ddc4678b7b12c21ff405e81b7012a35620c9ca33004200cc009800f02e22a64552898b05fe0c0c4a18a3d035e170c7a44133892a1304059849b0bf2166c09981910542060401f9240832302bcabc4181946613042fc859b136200cc0c089cd0b963f247c7828d1d45060626085f90b3626c418f8021028200cc0ad836116ee233c72d819112c2085c5b741338042004c00784a302dd045e14e93e70b25041e7d9837916e902ce0598195016b046409d40b38942065405980b5020e09440ec80210026003c24a84a302de0c0408b92d3030d045e0ca81350936128c1b08033092a2ddc260859b01660e4425e83df0a4e11541614107816a02cc0198009008607840ec40f58012010c009800f01ea051c0c981170012010c0a3860f05d214dc4f989e713da14443c840f58c1e253c4d38831134a27043f589b907de0abc18a82e90a2242da05ac1190329008e004804312e625f441587e90046051a059c24f093608f408380b306c20b6c05a80930012011c1c88021028200cc109818102f60d74134814b0cfe0ee407a82a908ae2e9c73f8e691d46392414482d3038a23fc47588a5073e083c330813322c211a4207928684d32444426802713cd06061b08c2f030219fa109c4c1079d060661780210282051c47b894f136222e4159821309661702083c23d0012011c24d83cb00661304007814f0302138c13480bd06c2083425081070a4630c461f859b08ce30e416985d1187909a60ce80208303053c11e8021001e06040ce80bc830308f400480470936130425080bb2616166c1b08147030230da11ec0010012011c11e814f093600cc12784a306c230c461f8c2f207e2fe2127c135032908fe09a859a847b00cc07181e186a20d5417081958042004c0078495094605ca0c9c953104e008c3f341838102141a0c0c9a711ee132c4dc417b928a20c20a3c17b028e317a0b0c07f0595051e0bd86db185d04d608c885c820f02ec0108013020e443208cc033069e0d4c1704107806602ec5bb4105858a2a3a066c91d124e143c4844021874a0082058c24f133d00860c080210c2202c401084c10b36127c019828313ba02c426080210b36269418f85750302142c0828093019a004c004800f160a180c21e87c10d3a0bdc1468730816300842ba81810a16041404980cd00660a0c0098009001e046419e8345020e275c0a3849d093e277458280b112a2180c11087bd0f8218e434e84d901fe0a6437982bb056e23ec0b08979026a09bc9a54107804200cc141858d020e27720a3c021030213042ce818282370e1408d8737087104660198283004204644ee8611030104ce0d381950d321a5433d86e704ce1d2208cc0210aea060428581050126033401982830982004c004800f0bf2186405889510442041c4eb8593093e2c140d383250c061ef43e090d70c721a7426c80ff05320a8c15d82b70dce05844bc82692695041e0c0810500660a0c0588951044200842ba850b0126004c004800f015e0a6407f81a3160a0c94abb40b18bf2060408284bd083900860c084bd00424c6c0108181020a033401982830982004c05880ff053a269424f8499051a27348c78407029502c601982830042041405d89c901621fb41f3809300260024007810705b2523c2eb8161015e23ec4eb823d0ac9041e0198283134a00cc1418021094a2774082849f0346051c4e64021819a00cc14184c10026) (q (ReplayFast.packedGroup 6 0x40fc69040d380420664031408980c600840cc8088816700cc6ed8e2b1a422164714408980c6126404440a39316154c059408980c6028c01084c1033e129423981050111028e03180230982004c2b684a5093e11cc20382a101121094098407f861601fc2564063804600fc01080330982004c00784bd014605bc0b98b7702320c04ad882e10ada0cb419385950a5a047c066803f097a14b400780c501a606a406a812f051e0534031821902f9028e24980a282a3054c41a40a3892e028a072c013001e2082053c4970b25022614e80130042003c0b9849f0542029a036c0210026003c9d4402380da008c25284970111029e0c88e8a8047029c010819902a2008c053849f054213042ca8e8b02a2008c053849f054213042ca806d01ca064601080330982004c24c819d080e06446be8fb31182406a0c8c03f072600cc0a58f591f1e0b4c4e641679cfe3dbc1468fa682a3029c01180210982127c33e40a78066003c009802100da03940b6830f0bee022401184c1097a124c23b8593014609fc09282a1015a15bc09c91af0276108c90c803b047643b405380cc81cb00cc5694089804200cc009800f02de05cc18782e080db008c0368089020e0392097c0d302ce0a4417a40a3804213042638593053a028a083c0210026003c24b832d02e503961a8834f069a00842608013001e039419381730926131c33b40e5807e00842608013001e215c23980a3092605cc41b827b018a456406680d303520354097828f052238f472b826b0161035601f800f018a25cc36e842102c1034e4b8896b0af2253a066c03f20263a2c058810705f23d62051c4c108e6215c1b082c28113067c010406d8042067c019834d06a20d3c01185e3007e0084009800f00da0224204813b014605b40b9818708ce124c24b888308ee0494211832f2432306c06291590076150408787ab126e514c6c68d8105a61c92051c34f011204ec204834d06a200fc0108013001e20dc193832d018a04948ac842b087e124c224842302de061c90c8c1b072a00ec2a087ab126e36048e28d6e811300cc1a685f709822452036c34f027d008e04480230066093c1388563007e00840098009001e01b424c849f033e0e4c17083b302e20e041e3818680db09c42b1824f0066008c0368247015e00fc0108013001e028c1708359104205b4899818705da081c06f82568147022401180af02a216ec123803f06a24b9c11e80cd0476089c3d589371aaa351c8098d5d1a3e0a3c0519070819b02240118247007e008407180e501be2b52044c023015e05442dd858b04e2158c127806d048e00840098009001e034c06a8041032606441a880cd01be03bc0444191804200cc009800f05c20d640c8816c832700840198013001e12640cf82e106b205c40c8c0dd030d035605785bb075a007c262806d104a00fc0108033007608ec0c8849f094a523c0cc819f22660b841ac82270b5208b42ee89370a62404c3c187850efe196433186bf0b5a06b41f880d50ad20ab40e8828f100e02644a7419184761314057803f006612f40c883c9019a2bec1a885290bba1eac170829b0c2e16a449b86eb0b5a1fa20c8c23b015e00840198013001e017c9f3819105c20a6c0b9849302490646262803f25ce08f41138937021e1eac0b0874482a309c42b1824f004601b412380af007e008418985af0c7a0edc08e83b109fe0f1c0a8803b0476089c12b8359033e18543d589371af1054601f80210066004c004800f0082061c56a80e106a20b849d4406d815e00fc01080330026003c0c884dd03b60c4c1d88351023a0f1c17081872751008e019824f04e2158c057803f0042004c004800f097a0e3c1bf8023104a01b42d7800b0c7a05440df81dd0072076c11d8351049609142ee82e10a0a0eec9f381990f5605cc24b89371a3e351c6b291231b01054601f863d00120dfc1c78021097a05441e480cd15f614142f384ad008a20e410781990f9a1ee40c94151815e0084009800927ce4bb40cc844b008a0374092829706b101b601182710ac600241bf803f071e093c2c580af00422c84036820b008a138c6d9825509f613e41ac819f047a0544a98818715a90546000803f071e00cc02f91cf044e17740a89013049a35549448d8c849b00fc0a68f2b04d609dc10a8dd882a300241bf803f0162093410c897112a605444ab895d04ee256430c8bb507c21c52126c00906fe093418681511a8109361358277042e345a11ec0210026003c04a420b96421314057803f0042004c007803908aa075411d8359033e4b9c11387ab0bba033402f874502c2025449b4161849a347a066c4bd04164c82036d2ed004700fc1c7824f04e2158c2c580af0042004c004806d030e03340b088250046020403f80df05c6115412a804706b2038c0cf83bd023e113c1b0867901ea09a42ec817a81eb00fc1c7814703f230ca011c4c5007e0e3c0198009097a010c34f823b09c62f6c0ec90ff0a520d4411682e10536185c42b844f01ea008a0b0cabd019b00241388563049e01b40c3837f007e0e3c05780210b5e0bac0ee800b0c7a037c11d822702c213fc103820f033e18543e68799019a064a11dc03f0042003c0b1c19d017d058601f863d03ba0e3c010822704ae0d640cf86150f321eac066819311d5037e25e816080db162c00482710ac6) (ReplayFast.packedGroup 6 0x24d2069c03f0042050450b88c9130a2424055893c818300840a088cf147e262c4a189110157069c0c78325055a08dc8f54099807e28544f88a3d011f114c08d408380c6004c2434063804612f403180af0182020c22a808903b2076c26e808f25a62b04281408f80c602bc04180c10112076400481db09ba010c01f935508aa034c0108013001e12f41008529011e124c070849f093a17740b7893706020204878827b224a215c06a84cd202605f42d780ab0e12056a047c08f007e0e4c031808308aa03041938104811f030403180af0106115425e80232632140a044c03302d5020e0048089008e00fc1c780c100c602bc25e808f11d216ec42b84e301b6020c8b3814f028e26b43f5894f01321e7c6028c0d00d207e206dc0c100c602bc04788e910ae00240448047007e0e3c0108033033a14ac5bb849308ee0d8407a8e8b04d218cc0bd408f8182018c057803f004200cc2608179011e14ac0b8832916ee0bb42908493098e08fa047c063015e05e40048089008e030401f808f0106459c0a7860c811f018c057817901120304011803f006612f4271863d029200240448047018200fc1a8832701c61e6422d40898182034c03180af007e00cc04780db09ae05c406f85af02f218f4113808906020b841a8832d01c624dc3d58d888113018c05780c1289a034c097808901dd05c601f80210066003c25e819d017e14ac1948b7705da125c97c40df81be018c06080af11d2215c04783b30b720dac22780db09ae008c01984bd020a05260b882e0820b030401f84bd065a0cac194852d126e065425340df80c6023c06d84d7018200fc01080330026003c25e83930626112424f8493093a0a9414e8b7702de24dc062830105c20d4407187ab0eea34cc45288f70202207206dc0af007e1a3c2dd408f80c603040578023007e008426080130012003c25e8041029216ec2de831302f20ec406d808f06a20cb4193832901c214b42cd85410926037c0b7408f8066130400782e1020a0d5418082ff0ae203841b9808e81b7018c05781490b7605e42de80c1004600fc01084c1097a14ac06c80db04522b0413a85708293018c060803f004200cc25e935509ae0ebc0a4819d0a56036c1948b77284a08920a4c06309ae030406980af007e00cc25e818305c20cb419583270652149449b88570bba09ec06a84cd202616bc0be80890e1205220cac5dd10ae00fc01084c108ce124c23b82f10b360d84210880d2025060e01184bd02e30bfc28140c180c602bc011803f0042004c004800f030605cc06081ab033e0674252849f02f20a641c985bb02e2011c26b819482e3018c0c180c1015e004c010800f02e605e42dd819d033e05c400484dd03aa010c1ac817f01c106ae0098021001e060c0cc81728183004c010800f030605cc01f8063015e06ac57e845503b243fc12282510182066401f84bd0a52003c1c785dd002600840b993d9094a24dc0bc9013099a16d20d5c0130042003c0c18173007e018c0578023006606640cf819d094a127c0bc82990726065450f9167029e051c4e089b5134a07e42e58c90832b00fc25e8525044e043c49b9013099a26b441889bf1382269447b89b9129e06ac159823505dd060e24c8063092602bc01f80210982004c004800f097a05b426381830532065424b859b0a5a149422a8249143e011c1ac81ad02fe1dea0cac00f0306018c2498021098e02bc14c8361002605b401184c1092e11dc2cd85b91d160654ad88570832b00842638063015e0a64260859b007e0bb41c9800f018a043c1b085670cb20bec06a41838042003c009816d007e008c25e834d032a02fc03f8183030d065624b83510042124c263803f097a065419782270a4a06b60318455015e1304004859b06c2287c91a8047029e03d20cac351001e004c010816d004600fc25e81950f5606a65cd818301c1065601f84bd0a5a0d446bc803f097a14b40318009126e11542a084d7008e48d40a78c0681a7018c2a7808901a505e601084c102f105f6010801318fd05e60cc819f02a30a6446d40d381a6153c0318023004205040198825050206544cd882b130e117424481a91c3637546f385e505a625e40be815b10ea05e43458733035a0544154828d0c7506b605792f7026a23a44c580ff0aea10da0adc281004200cc0ad8301042605220bec2811336261c244802102820da40be841b0d2621d20d4cde50a9e0a040d48987082206b414080af006600246fd8ddf06fe43442de88f123ee071461541ad8002501c0d4c0010066372ca778db8832b034c5558dbe81a7153c03182810112034c4c3826f04e63c020bec0af001212f41bf8381010a1ec42de40d380c6153c044882500460a040698151082a17b40318825015e16e441580630982215c0be81938926125c2cd417d8aea00fc4c280af004200cc009800f02fa127c3be81731166267c5bb810104f105f655d898a81a7153c031802125ee0654069415192e626fc2ab89ae811302bc0098089084a12ac2dc40d38a9e0a0403180af007e0084009800f25ee04d414e829907261634198832f02e603140448151021e00fc25e852d0a9e0a0413788b3131602c441581030781022601084770849018e031808901a605f20c8c0331e120b4c7a3417d853a13040a9c49f026312942c9412f806637b46ed80011c56)))) (q (q (ReplayFast.packedGroup 6 0x646d68cd304d6019c0da40d382ae469438d40b380024af204cceab01663b540698eb71d4a071c04c40d381a63aaa06dc129092102ce7558eb701663b640698ea501ab00041368dad25ae46640f591bc81a73b4c75b828f051a3b6c2228e34819b411481a838926e206ea060c001175502e60f78eb6816b468c8c385c681673b4c059843d1db502ce00480011da6151c1b384c309ce023c766842b1d6e0a3c3b1875f0c6e42a43c990450376160c1c481bf2b7902c653b866c815f0004ad140ab80024aba051ca772081023e75b8ea5011e3b547698eab0146000400481c706ce02ac76c826d03661a8c83583910ea244741ca84e709aa130c2cf854b1db502ae0e385471b5a12c457794d5050a3b6c71a859b092e4b0a053d3e322f24b42047ceb71d4a3b4c04780a388863aac00081ef1c69023e76994111886023c13680a31db629ac71a94ad1d55028e0479411188609b43db8eaa813341c46d6408f811e1a4475f408f801200047698ed90a8e36b4135836725423b5c4258b4e8113152c58540858886463a041c001207901fe2a485f10b5e4ecc8ea828b09ca14fc62282fd057e1654304835880db2f240e9859d0f5d018e31f842b019500fe1e588d4804b086400087a6804306ec35986470ce602e2009d07b0375003ea3b80428013008400980250012003c019c1990249003e0318033094a5484007403380660094260800900c64f9c2cb803f097a14b4150813b05820332019c06300da43b409d4023851e0a34745400f804200cc009800f020e125c8854009804a018c260808f022e00fc25e808f00da0ff429680630576020c0128393004600842608013001e04542538477021e00241a68351064e0a5c13d816d030e01fc49b80b10a82306c21185710f3a098c07c815d01662724135819080ff003c0098063022a0084004832702da0aec1a6827b007e01b404783fd004a0e4c08784bd0a5a02143d5807f0a3e0932004c03f00da023c1fe80250726018c0878021022a12f429682bb00461304009800f0536164c044816d01460024ad885710196026439680a704c61eac089851f04320932042c06d007e12f404783fd0a5a35e2004c0a3001e004c0318115004202240b680250982023c15d829b0b2600fc0368393010612f40118009010a2e6c1c081df0a01028e007801300c60454010808902da0094260808f05760a6c2c9803f00da0ff42538477097a14b401184250b5e028c042888b0a01028e0418063004200fc012808f022a129c23b8423001e004c044816d0012028c1aa818701ba0f1c04540a3804a1304047806305760a6c2c98021007e04542538477084a16bc03683fd097a14b401185410a05022601284c1011e018c15d829b0b2600fc03683fd0726043c0108115094e11dc23384bd0a5a00cc1668089188a0b8417f80a3081210942d781db0a8224dc1268161250e3602051c0250982023c2c9803f00da0ff41c98063021e045425e852d0576008c2b880cb0132028c28f80a7029a093413182190225029e01f84bd011e01b41fe852d004a0e4c6a18d19278a02c46b740a38106008c00484bd22ae140a04cc4bd00461ec2047c06305760084009800f06660a6408a849702e605bc04490f0810700940318021002604e40cc871c804b018c011803f004200cc2608013001e12f424f8493093a05cc0b7811901122ddc180852d04f6020c04780a30ae2026459b813d004a112c2dc84e50a81026600480830146023c03180450132112c9f040a38106018c249849f00260084007817302de0c0408c813b030e10fc90c8422813301b401f8493093e00cc0098021001e05cc5bb808f0f5602646a1408f80da124c24f80130042003c0b984bd02de022401181a88107018c249849f0066004c010800f02e62ddc044806d007e020c3d087aa8107018c249849f002600840078173023204fc0368063011e124c24f80130042003c0b98d43087e020c08c816f060209ec01184c101321094211856d075e2c8204cc0130042018c24f800f092605cc08c816f060209ec01f84bd093a00cc5bb852d00da008c26085710f3a346407c80b11b11023e03180130042127c0078493016a05ca041c0130042018c24f800f092605cc08c84de80db00fc01080330026003c036849f092614ac5bb817280db018c010801300da067411d803b0e3a04e2036c063004600fc0108013001e020c05180af00da067411d81730a56147c24b808f162a4f9a047c03f004214ac03f8093098215d42cd83bd065e0d0c285829905ce0c1c07f80990c360304069808f118627cc4e185c50dc1028e04180630042130405185970b260aec1998299092e429a051c03f0042003c05380a303360312051c0a7065e0cdc05140a78106018c05380a30576523c13f40a38542028a053c0e50041028e011802122e6029c0418063015627340568a39098215b405140ab804245cc041803f0726018c009800f00da067411d8e8b00fe02b40b9882308ee102c0c082411e69029e01f8393142a28f44f889bf14aa0e142bd81668107020c08c813b00c5020e041803f004200cc26081970ee22c540538b768107022408c8093004600fc0108141006605c40ce84550a560ca45bb82ed0a4208a4170850b05ce0bfc041813511d203fc2ba80990c360304069808f12fa230c4f988ff0156) (ReplayFast.packedGroup 6 0x15244714421842e13ac099441d840a09a21adc35b07f1106e11e82aa88330154207c2d105ed102e9c48246880f014413f430389d6085c181440180a202ba1ffc1c7013d0ff621e842907fd0fd61478bea855f0a3c15743f1882e4e0a1f7c05500b90fb60e28343252d05e6275820502f206d21f1c28f04da0baa08cc3ab02310f8607488de87b34ac410443d5873a51f49ae86fe87a30a3c18543cf840a020a1e4c01b002d0f1629c85028397072c18343c384da02ca1e0c019002d0ef61e5839500d90ece16982e8874f0f5c5de43a582c21b5a1cfd12b03a10e1614882ea86fb11047a2424b86c6092a1bcd035208a181427981bb03720a1410690bf247a14b21b9c04900b90dae10b8b0886c30584a5c40f998820ea407c435d8b5e150c974844d2b110d6e8468200827304a409c8ab4869309ac12d4345a8660d0e0b086b2867b000c37e432b831e074217bc21705ed000600088d88013002437743258002320218fc00111610c560008656862700043ac409d80020272188c00123f50c3e00087ce813f000404f430d8002415a185c001210d0c1e00094b0860700048eb43018002520a17fc001107d00f6000803c85fb00243f1421d8012087217dc009181d0be60008c6885ef000484a42f580124822179c0012ac50bc60008a6285df000437642ed80121fda175c00123790ba6000904285c700243b242dd8002502a16dc0012acd0b6600092e28597000431642c38012389a160c0012a950afe00095368567002486542af80024e62156c00120a10aae0008b4e85530004a9742a7800254ca151c00120610a860009446852b00048e9427f8002547213ec001207d09e6000958484ef0004a52427580021b8a138c00125ad09a6000923684cb000482942638002535a12bc00128190956000939684a300249de424f80124dfa126c0092541092e0049142848f00049c3424180124bd211fc009209508f6000931084570004115423b8012453211bc009220508d600091c0845f00248f0422d80124552114c0092231084e0008624841f0004310420b80024172100c001213d07e6000876283df00043af41df800244720ecc0010eb9075600084b683a3000431b40038002000a0e6c00922a506b600487ba8357000431441a980021a820d3c0090ac1067e00486ca802f002400b419d8002418a0ccc00120fd065665284930b2106461e192a6831f1dbc28b418781d2538a0c1c00906c64a820c0c6b323e105f600083a682f736cc90d8bc882f342448444171887602c20b5c1ff02cf36cc94d82e282c30004317415d800241a20adc1bd037608340df93bb27be17e42ce85808147110c0514157872a473a0a7c1c7020905360e2810482930e546d9414780020b4c029940a821310bc084413d803a0f1c8e341358012569a097c41104da50bca15411b8bc61732087c001294503d691993de80cf000475b8eab1d4a019c76a81c71b5a09aca5894af0d521f5c31740e18756043a047c431051a449a033c0e1011e03d403383af07e6046600d81cc81c33adc75580f500ce03841d78ea50a8616bc27284731b5a06fc1429070822f00040f741138862036a087c4470721041e13694ac81f3150c2d78cbf09ca0ae423940f580023adc7528dad04d6310c75581c52962415c0f8907c81cb0ea49e140df83661a8c353906b208a1d443c7875707d9035620a827325521fd4a5486a70af650da05cc433052645bc858925c80cf3aac07a8107011e3afc1f98ea5021e3b3406f8ed91b5a109c072842b01aa0004004808f1b5a3b642088ea502560a1475b8281051a2a4471a8123024e521499e86670d4e427c03380b881cb023c208827328123b5407c863e81ab035475b40df811e150c75b8dad04d6104c06f80e5050a3b542d78597085647141fb83950e42534c272410f9d7e023c0958eb71b5a09ac2099557293a54e471a82850cd6522c99540f9872a03e2083cea5020e3afc76d8eab1d6e0a3c0478ecd085e043c6d640df8002037a087c26b0826449a083cebf1d4a3b6c7558eb7051e023ca4e8dac81f3023c13987f50f1606fcadd40cd8b3a033207ac08f1d6e03d46218ebf1d563a940e280f91db210441368349295a448476688791c6903e60008ebf1d4a3aac62181c51d6e03d407c8ed503ba041c91381050d663b84317410798863afc07c8ed50746150c0e2808f0aea0fcc5d6828d05120a1c71a81071d9a0ed4087840901a60fd4595820908f9043e1d181c527f64f8c053934524621bdc216822f0ea2099426a4107889a4cea07ccc43038a03e4a1c82612af610240838ecd037645e4a1841078a8603bc2738105800245c207cc5af0a86023c142828d0b2e38d4215844d1d9a0e7405a934504c21024abd40f59db63aac6218ea50002071475b828f24c21acc81a862f1dc218da077c0091851030600484c28173012400b409980021bd4a40408f9da6023c0748e3501723aaa047ceb71da603842a58ea50132023c766870d080610240608ed51b5a09ac0728ebf29c6125c06540e5a8123aaa060c00901323b4c070854b0806102475b8ea510de3b6413680e51d7e478427380d528020302072ced301320384437854b06d250ea05cc0010171038e3c3866c81c33b6c7528eab1d6e0a3c0008dad04d6037e12d91bd0da240d40de825b0d9e41ac0f181b480cf)) (q (ReplayFast.packedGroup 6 0x52407a8faa8383104c1a040f580a6139429c81c101ea39820e0c1c122ea0a4c1e593791f6503d6279821500a614e426e828523d21acc37d80f506c63e4c1728b99052e4f2c9e8816685cb0a148f486b10f261acc38282151f6610bc253832f05c903d642382410a3a4f2c07a44dd8a7214d425f84e10c0a13742cd44e19f6610bc17284e1066a221c97344e18a7213cc9e882231c0a1382172c2e50936258a29ac8470482138a270c24506ae16e4270451d8c164eea272c0af1f5d129e142842f24d649142c2858307960e542fc859d0a4a14b42728c1917390706218809a8293356c0a48faf1f3a14e429a416b84ca0c3437e816a82933e7428580531882129a08cc11902920702284c0151c1a382c42381c71c2256bc3e18e0e838300540e085091aee071c28e8d79108e35f4ad787c31af514766bb81c70a163474a2083068a13005402885370a12211c23741c18a3a356a0a4c377023207040a485ef1aea00546ad8d1d04d613dc6be82b309ce0c6227bc6872499052600a81491f560b2c802854909ee0fb64239000873304ac3958707000e3e4c2318fb28383070408c427989ce0aca0e0c5550382358c3488d6a8383155400a80510382007c0e283ed02c21acc13c86911f3a3fa493088471fd909e600a853f1f26211c9308fd8838315542df805102c2000c10786d70e5619940e086911fca32347ce91f708120e646fe41c180a205843ca86d70d66320c7e58bd91f26504421582791cda07042268fd88aab04ac7f286f91f55154e1ce8003095e1bf421592592861154692d91d08a9f34746978d7729aa356a2a0c0af049a325a253c4a718ed14fe64183ed1fa914de028840e8a671b1481945319d163a1c147824123be3a22295ce8729224022237c213206a11bc0e39261061e3842237ce0b08de4032175c26b05d5147e1268fd48a3b014427fc213206a13fa08cc377023114662d785912306165228bce850f8e3a22288cfb309f70d8c42344df89be489462083c717e9137e6798c1b191912b62108fe8856333f47f38fd30de2325208cc2b11aea046415893ef095a3ffc0e384fb200a3eac10984df06f2144227dc4ad1ffe4fbc0e38213206a49847d544ada7de3eac16590050a92084c27b900109f214e4ad4837882d706fc0b542b182320ac42568d771ab601541878d1c895b356c27d8d7d00aa15244738d6327da4e24395878d0dae500c6bd91d50be212b227dc2cb1ab513362178341081208246bd88611a390ac608c84fb099a0ac228ac24b0a2a42fc142825b04d6382a28acfd308561c9c1fb4511a0120c3c706450f9f5a3ebc0e3837889bf01441098655079a086c8c5827f0802413405484df1d09133694a86d70d921acc028821309fe02bc28484cd06f114261ff900889ff545c7d642b1a52a1b5c35982b1042a132c93f8fac856315148ea8209059a0ac227dc149023113e61ca8387095e0f2c215937909ae4c0227bd2950eee014410983cd043610048268681050a10ac29785190b35056e3ca86b302b5138e7d98fb110c2379226fc28518dd0ac6a4a872b0812567c94a86d71f660ac412e44cd88ae0b440d7825c8293525438392950dae1b243598051042a02bc04f91e9037e0a14266814909b214e485f84dd89364de226ccfaf04ae40420a4c4cb1f5e05247d944cd89e215148ea82cd03ea07fc0d78e0504ba14e47d744ad859a469c14543e58be240420a4c42f02920e2208cc11909e23f941b283e51f56095c8014119895a13c46b5836500aa0f941598d5b023235ec6be8d6308221a14a1343c186ca0f02256c4ad098e01449c486c90d66085493f8fad2066095c80487812015131e1ff8fe6895b01449c486d7095a12d4278836505660f940288201211a083c82d93890dae131c265d22b0993095c80b44c79f26311c7d844ad80a24e2426383630959131e028820f20b64e2436b8fcb1f3a12dc1ca922b04ae3fb403f8fea896f4afc1b7807b1fd512ae6738bf519fe071442384aa8233356c25b8d7b04da05f408c8c06898735dc1df8d1c898310ac8f244bd8a92239a25bc4f1039912d6278836318820f941598aed0a7212cc1f68faf2026509c80844b398ee3264a138c9a895b1b5c27882b31fda3e74a13906f1fd60b342a291d48957498468144a787da3eba0e0c28f21024984837924d0b0a070459744999f560c7c704448ba70a330a1ccc26b0f690c763c9806c84f30a3413c420ba682083a06bc053042a0b0404f816104160e1c82681c10d6643041cc83971dbe035c95c420388620a3404d41c383c606e2057c3cd09d6085c0298295091608f404f821304fe02bc101831d0ef2070c32a939d15be4ae2248c42b0ab1123e1468431208d0b66027820505b2085435986c9037a07d412c82648917014c10a94a1041512261d088bc890f3c3c5718e40890b13ac1e6886518de196a21bc1c908a90d7e149843506bd035e06b84370e6a197a13bc4eb04ed120ea0d84d488ef0f2c106881a88eb0e540ff919d239d11c6218904d28de1472237c26b08d30a3c1754451842e1142232c4d315f200aa22bc2d108ad118eacf91d9248911861598f9888bf0714a3e839d174111769f682130eda4bfa22dc2d123c6081422bc25f036e07d20adc28f02b5115602a93890d664a32228c4eb05dd1126136817c888f49fc0f2805c8873) (q (ReplayFast.packedGroup 6 0x1fc0418fe518820ad40cf8c93200217a467d4083845e041c0418067015e01541b381610732093c641828b191d0e6602a81610d9215341b38cef040a2f3428f43198412434c20486bc845f041c0418067015e08bc02a854d06ce154c0b08c770d9240cc18c422f86ce093c02a854d06ce0584364822f063313c412682b31f5e0b2c809422f89d6085c81982ef19cd07d6145805c82af06fc0ab410780ce01fc7e880551f56095c0b090030d9240cc8008539020d05ae001816a820f13c410485f108121af42804083810601fc03382cb020d020e7c980af00ce01fc11781f501050b068c78ba91d06550c80241f5858213d41ca83650482095437e836f081248e477281f4810701fc1608faf00fe020c22942c1991a3f940e28165095908be03f80af045e55841fc422f80fe3ebc041810788a60fe2041c07f05423eac7ce850d1cc101fe041836300fe019c08382f5108e0b2c2644107820e015420584d8820f151418c84e7045d020e03f806701060154168831904aa0b2c20582572712084c395878d0d921b5c12e826104d6041c16084cb06f206bc22b42c186e206547ec428b8622079458441958c0a065208cc05508b5041e26c83e50516563a041c07f00ce02bc16882a701060a8c083811906ca090412b8e892a860b2c80b411989e6015464683110a72095c0ff8e051fd5041e02a810706ca04d426c408380ce01fc15382d100aa02bc08c8fcb2ac2020a08cc06700fe0a9c1688055015e020c27995610a7204647f5841120ce1f5436b85e30df64c4c280411987e604620a4c26d0ff5020e17b8107075a0bf467f8365040a020c7438135278640441fa9012820f0bdc7f4407f80ce02bc0a4807f06c601543e48faf05ea211c271407f80aa4fb437e8de51f26104c06b943106de3ecc63b8395020e01fc673414980ce02bc1608f9d18820ea463b84f502923eba077c54501dd0b066f28f931f3a104c16092051f5d0b06160814918ed0b062758413282a504213fc21f06b107061618cee82b337cc0cf8cc28293071422a411988460822083c4130d764e24a8486fd0d520eec1b78475231903d67c9819f19cd01fe9c1807f1f61035e21781c0819b470cacf842f072a1c8c94f878f079601b2057c11900ce02d407380af0a9e02bc08c8067016a03ac6ba80af0232019c05a80eb1ab617bc34880cd1ad502be057811900ce02d407383ff00a609fa057c0f50232019c05a8015020e3a9c057869100a605843598edf05820562057c0af01ad041e029811900ce02d4083812b01ce05843598edf07920ab48ae8e72820f014c09580e7002a000c0b086b3020e1a4400a85bf26be0acc0a441079cba47cc278846081eb014c08c8067016a03d408380e702c21acc10a82d9055a49fc667427f82c21acc00a846f108e14ac13f95032afd041e9d184fe81eb046403380b501ea3a9c075810681eb046403380b501ea0e641e4c2c107d10e669d180070d22000c383872b1f3a118c28884e482930e647ce40f58232019c05a80f51d4e03ac07a810785b233ea07ac0e702563e4c09582ad05b2332a072c4bd0965037e7e58cef0292320a05ac0f50232019c05a845f01ca041c1e48b87171235d46bb847b24aa071c651842b0a9e34646bd80df088a35f21e4cd77038e10846bc839f09f635f21cfc28f158a04147708212820f039422f80b501ea03341b18d7502ca51046bc83032566301c02483c8819b0d8c06684391af9033614784cd1dc210bc14781d1019a0e7a072c0e5016a117c25e8d7c81cb117c07284c301e9039605a845f06c603d428e8531188235f460380e501f234bc0838d7a8a6310e46b8451d88be03d428e8c41051e301c0e290711a3914766b5845f816a03d408c80670582117a26ec28f24923b7a160c053042a0b041b182d926662c243598edf097a12d67458d03047e326a22fc0b501ea046403383e9042a014c16c81610d663b7c93f84bd045a342a1a1c3431dbd0fa602981610d663b7c0b086d706c612d40acc4391fd902d608c806701ea05646b183e91ad614746ba836724aa10ac26e8cb51a3a09ac05a8c07047e117a28ecb89170e16fc68e84f984d6104c4258035160e4b1a26ec31f1a39131e2f8828a87d30fa46ba850d08bf045c69743e99ac63474135953e82cf00d4354415981ea0464033816702b2035e10a805302c21acc76f927f1fb23f4c2a484f101de238c7e580d70b123f540df84f91b65056610a805302b202bc1f482c1161216240e38fff1d0a32541b3823e87d302bc0ac821500a605843598edf24fe131c80688531ffd035e1c1850b079a089c1ef895a815f056410a805300be000c0b0820f0e0e1acc36b86411dbe114c1fc80af08be0b0406b83cb053e0d9c2a68541047e0fa214fd005053e4002229c36509e20ddc159900487f30ddc7f241f586ee38220acc05302c21b5c36486b30d5208542708159037a536c0d7825903e90fa629888471d0d0dc67088e0d0a921814a0181951c1d00d637d872906e20dbc1fb803507f10f0661083c11bf9059e07a84dd04d6014c16c823d08d2058467786fd1a061aa47cd81b50366152467e81ff037e13c40b380ef19fe02bc67940358902114c1f4803489c3014c3d144dd99860b6407a44a78886495207ac0f51ab60ffe1ff8fac85cb0d8c1e4414980b20f0207ac3771ab6) (ReplayFast.packedGroup 6 0x416c25b40df80f602bc06f82fd199a330c0e3826b08262bbc89088791a05037e00f81c719e6015c06f826b0826041a12bc2b500f601fc05785bf1fa633f45f48be71d0a0bb47f3811f053e095c02a84f91c15095e25d807f1fce047c64a80af02c2084c10092dd0d521b5c1239045211a536c804825704da403428a900a85db0d9414f8e0b038a09ac2098aef224221e480642b5851601fc03d831f1c150a7e67e824f192901ee03d807f015e0da47d6828b01e901ee03d807f015e3e4c7d6828b053e518c6f2429f815a4ca46f2428b809e107213cc3650499064600c80d928e9029e326821280f701ec03f80af1f5a067c673804f068e533a03dc0a7070601fc0578e611f5a3e4c0e3839b00f6339c13c819103ba0ed463b89010452379432684130dee50c20c8c19700ae093c06c8a29017a0f2c106819084f301fc7d681c700ce01543e4821308ba143c7d9407b9f260814a43923100f63ec212bc42f248a0e2c1ca83cb25a6473c09b935303b5090602a8066838307047e540a7814e12f4053807f015e16fc7d98f9d1f5a067c0e38ce723c64d7c02786a3079e3ebc8c783db09ea1e042158395099e3ec20fac05b05c9078e07e83cf192a40241d584f4814f029c7c94181881210541048fd6814f379403f80af08263e747d681c70302029c0564181a99e059ea1786a8814f0e8c05390bb03c648c209fc4eb0f02325a07dc1c7062503567f68c9b05fa340a056c0fb18ed023600a8e19108e54ea03fc16700fe005404680d5015a04fc0c0806701ce09020c0c01505a2015417b8180827f0594097c847200902b606a808d00fe0b2c03380eb01ce02b206ac08d02ce01fc00a812b01aa04bc34881f500ce039c09f8241108e405c75693751c21090627882b3202e563c01183c283eb005416880550f92060442381c385ba405a0c0d011202609e40ae412f88723f6206ac08d02ce01fc05780d50d2204bc09f868709ee509c563413f822e5522097c691051e001c0978687245504be7f5805517d6112426f40d5851e15d40958fd704da1f0c5f587b7016606fc6778c8309d6525c7ea879d27bd023603f808d002a10e47d9408d80fe15d40978691011a04fc7ce408d80fe04bc348857502ce02bc1f98f9d01aa47dc204959f0e461cac046825529f104be2ba807f02f204bc09fc13f02ca3eaa0bcc12b1f2504be1bb812e82cf56b403f413f9d4e3ebc02a94fb1f66085c9998180825f15547e840d59f56379463b8fb11f66071406a40d7833e0bea03fc37700fd020e0ad846880fb016c0cb822905da0bec03e80bd08ee02fa03fc12f015e01fc02d808305ca035c08f8c21063e067c5fa40d780fe02bc06b80fd033e23f467940d780b60b9461080d704d600741318bf4825f020c057807f00b60b941b4812f00be03d2097cc7701fa339a08fc17503e903f602782fe8107020c07e811f1fa204bc6498e0904d60f543db907d0796085c14f412f992607147048fe504d652bc1b287b70d46401481a928d07d9047e7d580fd810603f403f80af190637cc0e28f93025e41c4142828d051e39b47ec819722e6047c21587f5027e3f5c162873a825f09ac0e28aef096252b47ec82851cda11348b940fd810601fc07e81410b7e04bc0b3817505161e8a0bac1c5000207c40f5921682cf30845b58b6909f104be6f2841318ee07141ce935d24621ab40e1820e81fb020c03f81410b7e03f40b3836509e204d4159947b2a0e1aac36c84b3038a171c0978ac682cf32346fe8be117be07142098167295d03f67ce8c771bca0d940e284f1026a0acc7d880d51f65035e6008016815b045c7414083815e01fc04180d701fa3f447048cfb1f5609ac0ad8e0904d6036400c8fd1061a05d42348179037e105c80283cb0082400c54392c9015903f603f80af0106035c07e8cef1be63e4c171826b01b2016c08b8e6d032e28a405e83cb041a05e43eb81d1031e1a042918fd482f30c340ab838681fb16fc03f8141015e020c06b80fd082605e4130826b04e62f3c5e88fb1150e3ecc0668035048e3eba0bcc179045f056c96e81b382c209940f494b882f3104c67382e301b205e41ca911524fa39841e58a2882f34b4c8e78127037e4e020bac26529ea542207ec0d700b6330c6f280fd05c6036408b8d9b032e28a405e83cb041a4aac708815b04c209b45438e0e82b7212c3ed40d78932035c6f9831f1f25035e02780fd01ae0c7c7d9826304c209cc2638fb081fb37943d184eb27da0584706872b0f1a1b5c0ad8370810716fc00f805b02f2037c07d826b01063f9417e8cfa81f7339c17e8f9c81bf0f046614083803e037c02d8141010603f407d81b281fb104c07e82fd17c239dc7ce8bdf051a00d48dd40fd99e6339caab8ccc81f7104c02d8197045e06d457b86a9072a19a439480fd01f605d4093816f25a6119c245422f8282079c0f1822f05fa2f847ce8bdf04ba00d436b422f81fe007c6798ce706ca0eb49e19077096906ce2098265000654240ff83bb231a54e4679417984c611440bc826b1f3a55847d741799bfa558470641078366448435483950cd2522c9694083803e0f046fe8cc32ac2013c0bc8e0c80ff0ddc083808306c601fc03380af045e3eac15a82570482400a15acc93200201541b5422f86c60b94127804902c21aa436486d719f604647d54107815e))))) (q (q (q (ReplayFast.packedGroup 6 0x101c0d68fad01ea3eca042c0851a5e566ca7f8e6c810b0bb40428f2b1dde0ac4798408580a2084c100903520c2021416a82a901e70bac12e40859efa540c80a404b810a012c7958f0119b6350c7778089055e3cba025c377045602140258d4f1af2114465a404b810a0ddc15a804b1eee022442c90128097022427481f92152012c10d82f1210249fc01180f32019012e2748ce100960bfa15acf7d202a341404482af203502161bb808504573d3c7da8faf1ab6086c0448fb3045606b41e591051cc106b614982f0810b0ddc15a82bf1a9e34bc6bf8d79035a13a4044806703f235f416a8084857f022415f82f685ff3ddc15e83b285ef3df480a901b1d1a0a3c0d6840100cd0ad61bb82b505db353c6bf8b531af10ad61bb82b485d709ac6e942b5856a0afe276810e856b045c7be42b1851a0bc2155c1610dae0e14929826b05aa384a14fcf011a863cc4134c2d30049095ea29805c8487080c0b086b3046a3c0477795031e5508d603d8f7b1e9e041c6e942039a9e01ec6a141599c8601ec72840b5816a3dec7bb8f751ef213ac0ac40b18a96110461d80b10726128406541f185aa06620f2c28f0155078e169819883bb110ca8841c1837e0412063c70f018d03d661d854b088203d41c9417987ae0e3a0acc26d064904fe325820e82731814604412f86aa090a08ccfb10a863eca01ec0550079044e2a38b0c820f0a4417540f586fa12541fe40a5888602941c940f3888644148f280e90149038629c8aec81af09ac55340d588764792057c365045211349e18559006e17aa056c1c907461194968408d878e48641c083950812470a010c07b1e4e04ac7888dbf011a0084a7980ad1e3202bc79580d518a203849d38f2e81ab01ec05784371e5502be00a807b108e56bc797862b1e5902b603d802129e6015403d80151e4e04ac788808d004253cc0568f2f108e103c79540ad958a0a3c21786870e46084c313825e804301ec793808d1b7e04ac788828d015a3c64010873918a100860e48020815b0a3407f807b1b7e04ac78882030862044c6a1808318a251841ca93db28f2102466d804f28c9023603d8f00810b1b6483740838e064114338881680ff10cc14682bf046a03cc1a0407d8812522a03dc07b00fe01f47ff8367010a02bc705826b011a11ec92a80eb015a3a1422280d7201a020c7e940ad851a41c40e2831f053d0236042826b00fa01fc033832302c2527a03ec0d5023203d42a68367015a02340e380af00fa071c02a825525661624145870703ca041c0ac40d5815a03546cd411981aa023405680f51b3602bc2a680851bfa4b0c2218b0b08f6463c7088067274e383207ac0f5015b0354057807f00f602140e383bf295e1a8c08c812f015a40d48229071061e49fc1428055041a019c63c8ba924a904be81a8e8b0a560de41608e76815b3a0c80280ad2001046635582aa815b0de4aa18fe4811b0354042807b015a363c08c84eb0596023208ccd8f05a206648ae8e18815b03540e3808504d652bc35286a70d8a418405680eb287e019a056c08500f63a0c0738067245640cc05640f580f6382206ac117010b01fc7d6808500f63eac075806700aa09a40b086b3088d00a60948028815b00540979000810b02bc08c808501e9023e672824f18e5021608c808f06ce02b41c1808500fe02bc1b48fad038e0e6c673824f03ba0ed463b80ff02723792056c08f01aa021405781191f3a02b467382c3033e37942688f930afe3eca08cc28b01a9021603d94fb1cc2023c1b38085015e03540e3807d010a023c06a828b015e046402a828b038e02bc1b38383027e015c0cf824f002e181c0538c72827f0154672830d11ea157a08cc0550a9a0d9c673824f0aa631da083c1c707361544918407d80ce11ec92a842b00f903961278c76817311ec17d408f80f63eaa042c07b015e023c7d58e611f3a02147d7408f81aa01ec04780671f5639842538f9c811f01541a2407b817201ec03f808f022e071c00a80e504d62bbc18394af0d4e418412e84eb05a23ab4423958081cb536428480df081d023e05c807b0256001c03f8fd301ca0a34705826b057e096c02786d719fa19a41e383810812023ca9382b081cb55fc705805505a2036e1358360817303540e3807b015e379405c80e50862036c1458c7719ce037c23840e58256001c7c994f904aa1154383872b08c655ba05cc07b01aa071c6f280e502f2041c05c84bd1f65041e03d80d502f202bc07280ff1f3a31dc14583ab28f2339a072c12b1f2653e47ce805501ca058418886b30fbe0752072c73918ed035603f8fac80f7039403d81c701be05842c4929900b901ee07280d500f601fc083811f1929041e1b1807f015e007c172829f0092016c0b080670d521b2436b811881cb0354057819f00f6035408381c1038e0d8c06f82ed299e03f418986a7191a04fc83080e483830d8c05782e5049e0124187828b1985041e06a807f015e3f9c0cf8cfd009e078a06ac07b022e0ad403d80af04ae071c06f80d519de041c0e0839f0842084c7ec83791fa9041e00c8c831be609ac0be40d581be071c06a87a30b12058494c40df838e00040f581f1254d035603d81c700fe02bc06f810701aa42ec210846f1b36550c70640d5986a3084135841315de448443c80d485db10840b086b30955041e64683a3041e) (ReplayFast.packedGroup 6 0x41ac80794cf1a090a9e14887d082270fbc7ae81131ddd090e8d5825c820f1d9c36b810683e33cc42a28f2c8227012c08984e706ca0304ac685451ef1044e3b386d727f9041ea5b8dbe81ab13b480c40b1a0663caa051d42f0123104c6df408983320b54803404b8076012c793803b01223dca025c03b1f56012c7b980891e4d024603d938a811300ec03d900705aa066401d8383054e09f41608d74809700ec80084eb007640047d58f730a66076201dc03b0112019a01dc03b0162110c2f5804a811300ec02580b10886463c04880891e023ebc1818c768113012c05880e90112110c8c780a3056a03fc0898f2f2026405c08380d48227044ca2f81f11e61044e949828f0332053416a8c9c81233d3c05182b5009602c4221918f1efa044c77782431ef100ee02580b101d20224221836505da019c02580b101d2022415a803b0886463ca0882fd0e1e05a415780911f663c047d88fad111a3792048c2b10122517c17884e905ee4022178ce13077e403a048c28f0122066201dc04b0162110c074808900750abe7be8f4f02260b5409982ae82d33f647ae8fd31f263c441df8df281870efc62e403b8a8e22ac1c681a3091a05a409b803b01860a6a176c19700b608a42ac9173026e00bc14d832f0179028e05180b0835308140d442bf9e5e3ca47808bc118a10ad628680b18096546c05842b19e5e405c70883f11a050ab61ab8224855729a402e42a189d63caa148c07b1e2109de96581f882670bac77741139eee13a47be409185aa0242058c11301623eca089c0b11cc2012c0898277016204ca13bc0b11e9d070e11a805c82670a847d740b1809602c4089c43b231d02c605882771d1502c609982772b320a3c0e181130161070e0e18e8684ef045c099427584820172099cf7b1ca20ddc099423589da3ed2101c4ed20350776147922b169238ea0e1d3a700cd06b61128019025d04ce148813282e34aa46f0411381d6044a0a3c4a5034a0cc42cd413381563df206ace8d14d6406a063c4ed076502c674482711b35029611e86fc812340641388e128097012c06a80911a86012c6bb8d4f014a07740b88d2f1af652ec6ad40a58122080c6bf804b016235f46a18d771a9e071c6bc84e903f242a492e80c71a5d0246052804b028e02940488f0102662164798413381220294286815902ca0a8479540a58122012c05880a51f6602c40998c41018e326c01182f2826701ec058901b201a071c099901303ba05c474594bb202d029602580d50122012c0d681dd02e2029428b8e60814b05c414980a5038506b6048804b018e01ec0b881ad1cc23a1c15a8e8c835b070c0d68faf201252ec80841c380f6403c7da94bb2031051e0588f2e81233bbc04881c3009602c480d8fb302e2051c80b41c3809612f47bd410789d2090a048c09101d603a403380510386041c0b28f4f05563942083cfaf1c1a041c74341c3812203ac05ac27700cd0246025809103ba05c405a8f4f1efa3de416984ed02b902d62ba823502b102467bb804b01aa142c0488575009602d40e184e9057e3d3a0e1c275045a081468240b5809611ec93b8ca3081202d47a7409180ce02440e1424385aa05720e1c0670aea012c0e182431f6a405414182d103ba05c43f98e8d203203540c585b7201e167c58b4243809615340c18f7683873df4285806700a215d4286824302b10246028808589da0172025c04b010a356c0298f9302ca55547da4085810a358c6a182031afe070c221839101460e546bd8d1d1a3202420e1cd4f1a5e05e614680aa810b02140bc8e431e22110c1c8850d01460e547988f2d29d636fa0bcc1c301d6022404282ad02f20ac413e8f7a85630ac42218391072a070c07580a3010a0ab40bc82d300a60bc2158c085038603ac156817904fa39420bccf7d1d1a05e4221826d0112406c5d887b7201e504464e41c3810a019c02882b105aa0bb422180e90722028c044839503860bc617882ff1ef2419c36b86fb262e374a17fc3a520dd0bc67eb83e31eb90bb60b086d704ba09ac6cd42b1810a019c02882ad1d1a05e47be80e904da0224234901a855b14340ac41799d1a028c80c408580960ac417684d1055a05e479780851e610ab626882ad11820bc2156c2ad09a208d47be42ed8562012c17681791e6203ac04480851e5d05e67889277081208f437e836f072a05e2176c2ad05d90bce0e284b11c210bb615880eb00960bb404482f1810a3dea176c0eb01123df4176823b1a06098c1368781202d0bb692a842b08f603ac176423580a608d2176c29109e615341b28017009205841798795059a1f4a158c06705da3bbc17882b11e610bc60b2804a85db019c17682b100f601440b086b30dae5244966900f20320df4155901a85db019c02882ed05aa03ce0b086d701e50bb6028804b02ca0aac10dc21d2035012e02582ed1ab504ce10d84e902650bb6025841b1f5d0296276830a80970bb46bc82ed0096001c17880a51d0d0bde1df8e0c85e3012c26882ed20260bc4042901485e3001c2a68b0c85db106c6a1841b0096001c17680a51a5d0bb620d804b09a235f414882031afe13a4059826b1a390afe02982fe856b0a3c17842b180a20b5415442af84ba08ae83081ee81eb152c060408585a6014c179404b86ee0fcc02580eb01d2019c04294fb1e9e3ed47d78d5b1e02)) (q (ReplayFast.packedGroup 6 0x424a0bbc46702ed0bee27681b485d30ba41ba4065806e31da015c3a30c8e1bec015806506d90be600e8b1880d713c403542f784de4332179c54b03050bc601d8e0685db10d4236428789d60a1a174d06109da07ba171c3670a8e030216dc43f24a90ac621881d523921c14158406b8be601aa0c0c409041251ec0c042d9885e1e6a160c1c31e3d0afe0e18f42856b04ac7884169a9f2001c959804f19ce0f1c90c816907010ac6204958b27b50abe16984ed0511041e1698106855300b478d42a7892a1dea144c04f05110a7e0e18f2a852b036400c8040820f013c0834289840a09da143c4ed1f8906760558e1a81af02cc0ce82d301ad09e60b990f102dd070e28581c304af00ec13040b581d202d20e1c261006e070c20d8d428387098413c8261038612f447e8f291dde0afc010903504ad09e67938dbf2b563c42133c2a91c81070e01681c300763c62130c02d1e31070e14f81c31e4e36fc7888413005a3c64798942f05f1070ea2f8f011e623bbc169821716a6070c721418fa36636fa096c0eb06ce093c2228197025900f6204841104123cb2016c03d005a063c795425d83fe0c620c7cf0101d20fcc12e818f20723bba12ece2f083238f2116c3ef031f03ac033403d807a3caa0b3c1d1208a0e2492d944a8123153490884051b2610a201ec02d007a390c1bb8f011e622d4c777403d9e0202446a18219079a13ac016803d031d02460488f0081730d9c17d40918122019c20c8eee812300b41b38091049e13ac0588f311dde085c11640b186ce02e2048c09118a20e7405881671a8502c6048802d1dde3c0410b8c51073a13ac01e8067045a02c4798422d807a019c16990a320ee0a14797844522e502c692a927708561024a0f407f842e41da016cf2b1e4e02c4016807f1e2213ac1168e3f08624c7c8e4422d80e60124029804f1c8610c47778d4319b6085c1468a6501b2123c0c4935a816302c4120807f2a563c42058c091005a13aca95804900a6013c6a18cdb032e036405f80bd0796083418a8f2906563bba048c07f1e2100b6795802d1e4e019c12093890d923bbc0588f00805b01fc7888f2718a20e740b38d43005a390c048908e805b01fc7888c51073a3c9c0168c51073a08b2016c42b085e45cc7978eef050a0a5c10b90af079600b2116c3890e06423404883f6827b1044a2540c9850a21b203fc07f1e5502d6222870c80ff3c0403f83f31dde02d4721828d16a640e49458f3100ce539c358847b20c236fc65191b31e5902d603f8eef0192350c05a8d43079a04f2064c21709d603a40cf80c8831f019c09ec05304d22ebc82640c9807a070c03382d304c211ec798407f9e4e3bbc10b807f1c8610c41468761251640d452f8dbe80ff3bbc10b80c9070604f46a183df044e0f3403f806705a240cc8518b430d861b1c1428289050e0a0c32a876f20c2121495c939d04ba00846df826715bd01fe27580e700fd04f600d836304f208a4638840f00cd032677780c91c860a34218928b027a1acc66d804f02c10326628821709d60d8c07f822d01924aac7948f2f031e1b0c05894f304ae350c2c782d308723cc212bc19f05b6336a116c0ff042e13ac1e583cd1a86070c168806729e64b243b8822d24d9070e1b182570452070a13cc363003608a41e3805701b24bf2130c36305f5095e00e82e903e3013c66d41c384820ba20dad59d03f1020e14694610862020a0b4c3950dbd059e1e68053070d04ce1e6926a82271cac231403f874200fc887407f912e07d46a1404ba31e13d420993a0806f00ec01b8fab026601fc01b8f010096019c1b282e30226339a099c12b0e723e4a089c03700f608d410284511f5e03ec7d69561052a356a03fcf4f006f1ce402580670226059c01b8f110266350c03f8f2f015e045c721407f806e3c4402580670226059c01d86f906ca0b8c66d81331a8636fc209804f0aea0a3c03f8e4305da10ac1fb9127232e1c8c39582611e5a1e3c36c85831692167422c8f3082670d9411e827d0e561bf47988135188e3cb201bc04b00ce044c0b3803b06ca00dc37c82e302d206d409981c303e25044226825709da0b4c13c826b25c109e604e8cc284af01ec70995571d1907c6705831f19f9070e6818d7d201a1144ab09012826706d403d81c701be045c09981c3015e210c6cd41c39a06406c2768312836b01ec14780ab293a384a0b4c07b05b209f4682413380f6071c04f8256806f044c03d804b00ce059c7ed81331fb209f46b1805b006d04ce089804b00ce04cc0b3c03b06ca3f4479386f900f60b8c803938b19f60b4c35b8451009e071c80082a91ffe558474194111aea11341e89004806f37cc01b8fd328220eb4215844d1cda0a342589197037e4d847eb40379be60d940e394d5096239b414293c301ce4cac01b8016826737cc135811300f63f6c2ba828f249a05a436886d728221e3c394842b0b0a0fec2e585c90331044e089804b00ce00ec1b28f5d1dde1be41718ce1040a374c099841302ce06d20c0c1811be5044e01d8f72820f08140fd404b8e72012c02a8f4f1e0201ec0e1404b87de044c15382af03e2041c02541f189d613b40f882791e550abe02583ef02260a9c01d86f9028201ec949828304f20b4427682af2036150c06b8281084e51ec5a642af89da01ec94995972456514c367956105fa) (q (ReplayFast.packedGroup 6 0x4f2036cf731ef601b4217817a80db3dec7b984e7025207343c082090be23d747b3840923860e541cd8f75078a36cc0ff81bf11f23bbc03688a1036104a67bd8f731ef204a47ba820b1eba1ce47a78f6704b64e946e9425b9ef63dcc390874f05ee374a105cf7927ca05ee01b8f6682533de47bd8f73006e03e47b38f5d08220d0c0bd40fd82ca563207cc3af02f500a607c80291e62071c80740f9a52603e427a809f1afd03e639c8029072a4a4c285900f193a3cc406f828b013e000c10593d704b503de0e381c5194d00a61d482bf005203e46208e13193a018680d8af31f6900a61d482bf00523104615921901fa3322014d01900c20ea415f81c5007600a495493c307221aac070842b0fea40840fc406187520afc6208cad04e60ea415f8c412432098c5fb402987520afc0e2802909821fd2014c03b18820ea415f8e1b2046327c74a8273038a04a40be92a90d461aa432186690052549c07b840900c20cfc00e8d06857f0afc27a803c86c32b14109435f89da3ea21a3c60b08f23292153cf0f00f63f3a0f1c4ed03c60a9a1a2c07b1e510c76276900e860754b4179c07b1e310b6678e807b1fed021606f808485af2164153c4ed00c9070e0e18ef484eb068c05e419186ae09140c8425b8eda134a0b4c1391ca104f6175825a81f708247bc40659e0203ec04e8065038a506207dcf93013a3c04348805d01be3eb2072c13d1e5902767ce81691e02027407282d904ea074408f92dd1f5631dc00080fb01b2023c73081b725920f2c0ab409d82d20274072c80f25b90276780836707e607e404e811f04aa339c75380e4813305a478081df20d6075437d828105b237947d892a9262e02646a88273037e0e5463b8fad1b66473c99c8faf07be089c10b8b3c84ef085496e422d80061c1c29c93b327620e540df910f284616220b4c10f00ee356a08cc10f1ad501de7c98f9d00ee3c04116816902321f247d7411980aa001c03d8113002a142c7da8055040242349a48de5082a04620b4c07702d208b203bc0771f5508b67808f931f3a07e49f6804905ca0bca0b8c05908f903ee00081d1037e4114ac591ce814b10d492e86b506be1ac41ca83cb0639023e0e88105208a40d40df81bd239e08341ca92de80ef08b403b88a71f2501de1b380771dfa3e5c0fc86ab014a023c0e28170814b533477e407786ce3c0403d8303003607d412780a500ce339c10280fb054e44941dd81d504ee194416b80771bdd0c0e7808f9d05e7047c63b42a7a5663e8205cc1f5054e02e2099c1f1009e037c67e4119823204ca0dace8d2b4206d2071c43d01c5058e20f83b706fd032682282f30192468a02cc05901b20f740b1413f81d20c0a026c04d027e01da002c26f000906e67c9812b1f55055e81a9045221e055c0dc405780ae524a19dc1f903be0744854874d06750d0e1ca91c2868311ac033433d809e33ca19dd045007d0b66a8692b282ef0b4416c40a5848208dc052400586c20b340038005041e1994408841502ed0cae0b086d704de52dc1b084691d823b141668ec90f5a2042192c4450e390c8e137836086334bb45e4927927bd0c561ed877a84ff088413f4303888a21ba015c1c900550bce822903510fe51f216cc05506c10b060278cee81eb0d9c07a4247814a0172009c28d0025086630a833a842b014c18141fb80a6013c65941d9873618140ec8285217e1654215859d264a47420ecc1bb23121ab4215874d0905063e02793ec82cf013c680410784da041a0a3c28d1c9104e60e8813903dd046e0e483a1239a00fc08d84d48273423482288ac823710ac25c93fe818f00ec79340a580a6504a01ecd431dde00f478c821900a63c041a181611e5e091c7958365108d018e24f8146807b031c7938eef1e02059c0318545005a13cc01e8f2f051e3b7ca8086b30d620b34394879305b100f60b38063042a15140168605007a3ca42d785190b2a0f2c09c403d805a059c03184f304963c44063803c80c7031c7938eef1e020864052821500a63cb4788841100c63cbcacf86af1dbd018e016860500c614e40e983cb0235018e01686050a923cb4794839b00c5029605280c71e4d02967778f01043200b479684fb1e5e10bc76f84dd21520294794416785fe138208dc6810425031e08d88ef018d046e08d803b1e4a3bb40b38f230a9600ec1b3824d0581059e01d88591dfd046e01680c71e020bcc777811b11ea3cbc1478edf20ea063a08dc2ff0629031e01d8261043a00ec78c8367018e153412640c789de059c17180c709da3bec7a48f0d1e8e0a3c76f86b120c246cc6e540c780a6031c18a8f00818f07643d286c50a7213bc77d8ee905a6031c0fd820d03fe4eec28185f90235059e17f803b1e0213bc02981df03aa1d3438283151df63be45988ef302ce031c8878547041a0f2c2948ef70a5e47d218ac053042a0f440638f4882cf07e436c803b1e023bec7758ef916620b4c9298e3d01d2059a189c1c31c8d0c2e01d8e7686070154692421985fe043a052c7070f2e086201ecf27014a0e6c01e836e831f063c79642ff89da3cc2167c26b1095044e0018707022508f619e9430843310bc93583bd2489041e2768106826709347d740a9867a4afa012c0530426195411e87790e0e0f342758219004a04cc8ba851b059e02a217ecd2f15c6358a083c107040a) (ReplayFast.packedGroup 6 0xd9c00a80110032087c110817106b205fc54e80568283083409e8015097e004403d8141005a181410f822106b246c414c817f060a05b20a0c3651e3104f6001836706c60d94033804d04820b440fe86c30d9204d403d813d090e3c6a09ec07b206a036425f8011037a00b40ab82850c0a0f2c18280be826b019c1b3836308fa0a0c4e993591ec904a615d82b905290466008832f066202f2089c4110006507207ec1fb009503ee00192dc81e7000c12340f180060462060c00303a1029e0278004814b000c1b9409f80060752036c0030d05013600180648097000c959403580aa0012014c07b0079001602e8003805200147a7800300ce0b440798eee80070504002806d27ee563477780030dfa012c3c08209006a029c2048f73286223d47ae404b800a044c7bc81e905b900d600282f5006a09747ae4029800a3bbc02a81f303d603ec01a80fc800b00a4002807b1dcd00a60148005800a045c7804005800a390a014c04d00da071403d938b25260304a9684ed0052012c3e8404d809a01b413587d702f9013603d82870076013403681c5043a00140368e611f66548c0528fac809b01ec1af403f881208247af4005826a0014036803f00ce13b402a813d02520134053803b01e23df417f938b038a012e025809e81e304d401f800500ce015409e8129009a029c01d878101aa03c40aa8f7881e301ec0aa8f2c81ab3dcc03d8f26809b01b41ce80f101aa1024209804d04124e2a094cee70252374a06ac06d073a03c42578409082e10ac20185470a9a0352078c23d00d9013631184131dc900fe09a80e90a1600fc0028067037201343e88df32b5a01547eb832b1eb9013601f80e90372001403380ff02564e2ca6f804d2b5a03c209ec03f0fa20a447ae40c1823e01b2053c3031ecd00fe01f80a71ba501360bb8faa807f029c01f83c7077600140338eef19c2081402640a78182029c1b1800500f6019c1308847027904a603d8dbe81833b9c036958d000a090417f817d04d608d2053c3a725260e9c060403f826a0d8c0538847007e08240028067070200741208129027a3bba094c07b1ba6083c8358ce129963de2053c03f000a0e041bd839500da563412082ff038a04a4053952c825304a4ac64135a52603069fb807b054100fe060803f2b190306002806706c604d401f840909ce3bbc7bc8f4f0faa0b442f1840d029100fe036836309ce030401f854d0a8e152c0b081c501aa08d43e1820282c301b400f8075007900fe273836301820014033803f00f6152409ecf0105963cba01fc40909ce04f4a768161000a01b427382ff25264e2c06a81c50a724e241ad8213061a0c74359876b06824114139803f0052381a0b0c005048104f62738363000a01b40d3850703fe0bfc1208310806b4fdc5e38bc52b1a13b4036820905ea10247ae80350d52467c7ba813d0f023d9a09ec2f51eba0824204806d073a4d14a10842b271a3dea089cf7901fa09b40f9826481f74fdcac681651ee5001608980051dde03ec6e94005822604f403d803d09d63cac16d8f2701ce36fc0b08363033e0d1c11481f1000a3cb20b0c13d00f600f403684eb1e560b6c79383a71e323c440c0839d01924cc209ec06d05fe04f408f952c827b0e9c949409f813e514a094c4ed0051044e11a8f0100f63d3a048c47b012104067df8af3205103f67a781491ef103e621380a8816326cc428810111a502a62278f5f02962872036c06d01f201ec05484eb1e5631440b28f27016210241048f2d23ee3c5a058c07b09d63cac0b28f27006e3c6401e853909ce0334797860508724de45cc92f9002202ec2e940a980da03e403d80a91e3200dc62840a980da03e403d8f0100da03e403d802d068a31440548f1106c6211c6df8f2f051e3b841b08f2707c223d40ac82ed1e5902a603d802d007a03f47978117059605640338059016202a479340fd80f60da41a28549005a03f479381d9037e0e0c01e80a90762473a054c345073601ec66d8133031e02a437e83d91e5903f603d821d005903e607e84ed00da4a4c64e82ff02261f4400d8e13043a05ac101820102c241843548129203203e495481c7063904a6453823501d203ac08b81dc8227139c08982e301a9044e17f803b2a5a4a4c2768129110200640b593ed022604f418e416b80a6090411b9452827b1db40e3839b24a2086a089d293022605aa094c2ff04c6044e136823481fb13b40369293193a0bfc9c580fd1fb6044c440804f040a00dca96818f0516058438386fd063a1aa40d881bf1b660e5492292bf203608b406a4113822600dca96411380be13b407e8fdb1dce0bfc2768bed17de4a4c209811300aa07ac06f8035063a1aa429c80cd220206c480d86e901a9044e20980030e020d6c39586fd09020fdc1b7842d072e4efa07ec2ff252613b400d80290306384ca9680fd1102306c046831d2036037c187956c81fb013c18f81132ada406a07dc26b0fae06ca036d3f72b1a319407e806d18ca3dccac6854903063d7407d8129027a56342a481831eba03ec09483f7006e1c8c4388f66827b3dcc2a481831eba03ec3028c651eea00dc0e98b5d1ecd03ee204841101f504a6ac6842b217e0a143028f4f260216740948f750b223de4777826d232607a412141298a923d3c85f8037050a060c7778f5d1ece0e6c1b786fd0db2)))) (q (q (ReplayFast.packedGroup 6 0xd9c1b2834f06a60b7c0458e510d72353c0d2818b00e2113c02c4071892a0d9c6098080801f00fc0448051002a004425d8019001e03742518069092a1284038834f03c2021c03c808b826e2a22043c4bf0282164a03ccca5011d01c61b38015097e0d940088279024a166c728813b029602c2032c36706ca113c0a58801136608cc067831b29ca1972007c03f0112014400a8011003201941a6834f06a209ec04a8367002a0d8c25f801109764c6c0348495084609e4092859b001d01961b2803f01120d9c1b1801900e2019403c8423010e12849dd811c810f0114162804280f312ec27e85fc80cb005400884bb011612542508527263601940f04071807e022400884bb0032081c043817f094214ec1ac4065897e12ec2508070807f128c044805106ce00541b1801100f20f7424a8423007a30640b9832905c2088c9e88357048a09ec01f806480f3022400c801100a2019c0978523041a0f2c00a84bb07ba0a946a793c9035601e2044c05106ce00541b184bf06ca004400c80f907be036408781050176048409782250942046405b849b024a166c211800f801e0222090c36501f20f7c08780bb06c60d9c08280d900a2070c00a801100320484043817f04f61254211817300de46c401f824500c904861b280f907be043c05d8105002a00441038329092a05ca087c36507be0364008930c81f301441b2810f01f2353a087c0110032036482f80bf066a089409792c9032103e611380f912b60af47bb40f99ece0f347bb40a985d63d3a047c36706c60d9407c408986ce0d8c25f83650ade02a2040cd4f1ca2069493a4079824a3942032c989121e06bc4a040598296234a028c00300ca023c06c8051002201e40408059011209d4008801902420a5c0874121802a04840d0844b0249048600881ac821f04bc1124105869e0ab2044c0d9002246e4964849500de429a02cc081011e0d9c1b1817100b2019c14182d113a63d94001953c810302040018089050a019c047824105a21b5410686b8811301ec03c805106ca112c85f826080f3023c06c805106ce0d940828137021e04840cb849f00f201ec06a8f191e5e10bc14789b280f3000c1b3806700f2022480240798246019c03c8e1120364fd4797407986ce11f41b2828f136626dc217807882470d9c1b183651e223f2c7e88fd900f610bc23e8f811469048600a8011110e02fa082c0d90209043e08c829a820b00440d18a89017d040e00a81370572048a04dc0030fe1023e01e800303f201941b1810f1ac60b3c68e40578006041202ac36306ca006406e812080a312fc00c8055069e0d4c04780d7028201440a4809b0b26125c0148015002207841708067042a015a04dc00300aa006404780d700a204d415d82b9008e0e540a08149056e0a140148353069e00541b18011097610ac24981470b56083403481e104ee0faa028c01900aa023c0a084bf08e6023c02a80d7003205040a482bb0572011c1ca813100520d3c00a8011013610ac24981e100ce0144257409b86c6015415d80190572011c1b283b1011e035c0a08149056e0a140988103007a0d9c1b18a871a32026c2188b2304d63eaa0a4c4bf02a504c600c8055011e050406b802906a612fc09a82b705760ae402381470262006409a82bb0572011c15b814106a60d9c1b183650762051c543873f0207263c45b8103105d051e1b1836507621274249836706c60d942118a870bee1cfc4ce8993134626642e18ffa826b04d40a0c36306ca0b1c16485b3176504d625f847281af12fc06b812908e5035e16382c90529023e1b38365089e0a740478135011e0d9c14e80d71c8a01ec0f18e9481af000c1b38365089e052472f8e41051e26cc059826b039d023e7458367053a0d94227808f02aa3e9c14681411365023e1b3900480ab000c1b3836500aa113c14e80d7028e3a2c0ab8ff11f720a34047415786ca3fb40aac003086226cc1468064828f0d9c02a829d06ca113c09a81471cee052621783171365051e00180d706ce01541b28e790772023a09ac36706ca0a4c4d984350866045c7cf40d786ce015406b829d06ca113c09a89b306ca05040a38149085e39da0a4c3671a620b5c74a414786ce0d9421a84331fc905061b38e8b200a0d94108413580463ecc1498e6080af015c02640d780060154014807b0102019c35c820d009a090416886d523da051a040c02900f60d9402c826080ab12fc0088055026a020406b803c810304d402a84bf0022020406bc0d920be02f40cd829909420c12040c003026a005425f801100320204142829906660c9c1988173092604ec2c981c100060d8c03d8365176616bc06b8064810301ec09a8015097e004446d808103c212fc0c94081897e0d9446d813500aa00541b180110976006410c832d0b2a166c249816f27ce003c0408b9b0282011c5d984d70a09050625d82530a09003e1b18365001e4deca3a413580aa1ae4014804d06ce11f403380510506015e168805713a501461b3836300a24fbc17e8d5a80af000c1b3836325ba3d9202ac003041a015c0148c1908fe04f4033804d00aa0b4482781350d9104f61138019027a088c06e824528e904f600a84bf00220cbc30983350b36124c0b94057841a005400880d9027a050402b806f0292066c05f8495221905260c8822480df0ca403782e080af) (q (ReplayFast.packedGroup 6 0xec01280d5016601a403d8037008600ac6268051022e41848468c2d015e316c83782cd214e119c9c28c168057010c012807b1e22009407d80c1013e00ac32190350ea202b2034c0290049018e02a806305e60092031c02500860354148807b005a13c41a2809700d200e40c7815919b6002c6284061805a025c6284055808603ac0484043804a010c25e807b00523c646df8f01053e3cbc8c782f501c20a3c2158f2d02163ca2021c4bd11de0e0c012807b04c20bd402180d51b7e3cb4797841504de5122021c383013100762188054803702cc0318061083e007400d91f7114e0dfc07480eb072a019c021842b007602dc3689045206a0e2473b8fe729223c6205bc2d504be10f4011401d80c601842df803b016e007411d88a70926058c141806701d2038c16a849d093e0a74012802316aa2c4c5ac81450b862b9c4708b56816f018c21f806105a602dc05d8095009629a46668bf5038a004a05dc5470076060c13040b780760cf405b82671dd902de01d80db012a3302031d4e301d6018420f85470cda019c0128467009a0b44031805081670134012406180c20092058cdd104d63d32030c8f5009a00ec0308f251c0e107c05882d923ee32440718af31ff902c601d8f25077e53547fe92f31d01018620f80611e6202c480d8c9d1c2647dc80783bf1f6902c67988061083e02c464e91f7201e384ca6a8fb48163107c9798e8c80c33cc405880e300c2384a058c04d038a007c2a3841f01664bcc05b826b20e20a141468e9901620e84a8f87070eda443c244907d0d46144c81a811b1d3d02de7108da507420a3495291a5295502ce0598e2d1c420a3c04540b3883e007c0598707038a2bcc8388101051a4734751842b030d02ce0598e2120523cf45798ca6816742a42a380b101d2100c21580b31856030c65740b39782034c7a440b1816230ac62e94d5187d02c685486ab244e0a346d2951f1c9502760268f4c8007000c04e4077800601da04cc003013102a600180e4812f000c19d409580060a22049c0030561023e00194c88117000c0a7408980061e8a043c00328950206001814c8003000c000407980060422038c003060d01a60018b6c80cb000c17740638006173a02fc00304e1017600180b280b3000c0ae405580064722028c00303dd011600181f68063000c0cc40259e9e00c47ae8dd31dde00947bc803f800605740ef805d20d6079c8804031807e3bba012c03100a23dcc0218eef05f2102490c839506c63d3c054804500aa3d9c8e18f7b04a23ddc012819f1a9d01567779219003a31941d482c31eea353c0298300808b000c7a78dd300863bbc63280450d22072c7ba4051883e0be2022cf67000607e400e80451ee604e412a8eb0808705ec0218eee808b488c1e380308087010c6e980031e9e09ac7b9804503523382022c0030066006c1b1823f02d1010e20f82f919c202a4131400b801608fa020c003045500fe7a780a9045d00e600181f880670904002403180060aaa00cc00b049d005e00c800b002d00466a7800f80a60012005c4bf09760224005800f0022024c018852d0a4a09249e4859b0896002c25f8031001e0d9c008809309760224296852504924f242cd8223066a0ca41a780511ca204f42498067115e062c3b988d68063003c30880888023003c005808900a20d9c02f8d4f01b2417c01992c900221814018847d0ee62012008c0330112002c82f821f0022036405f84bb0032149401c8129022a0a5401f81da8073002c06c8011017e003c25f83048063142c1b386050a4211f43b9803080670224005905f0442004406c80bf001e12fc06b8150801f002c044850b00a20d9c1b2805f003e003c04980d90066113c0a58a0b10020f9c068865d0e320f4a019c00b001e004406c956a801f0054007803900660ce4199849d024900ce044800f007200cc020801904460d8c1b2849d00860ec40818137008d0106005808909762a6c1228054806700e4007800b0112005400884bb003201041a883570a7a0a6c294812f093a00ca020c00f0016022425d80410a520cdc1114043893a005425d829b26360492020c539011100fe02184db008100e6007805106ce353c0058365089e052c2528a0b11a6028404b896310020cdc06e8222801f01440058089097614b42928c1904924f24111834f06ce00f41b2827b001e113c0a580a9131d003e19a832906ce005425f80110976049424981730bc2019c0c2877300c9002e0448051002a12ec01f800f00ce0164031800b007200f424d931b092a049414d834d064e061413d80a9159d00e61ee808880634f5c520400b80c601640078067007e02240288367002a0d8c25f80110976006400f844b263612542508a89024a149c2c98031052e108c02280dd00720d64173800b098a0c247af828112be23344c48a31121e0c8430c82311665002e25f859306ce12ec065800b0bb615c4141877321ee01964e988d702862252022d157269a0d2c022406380b2003c033803f0112014425d8e5100ca1ae46a7818b00c601a40384063897e018c1b38299064e125460988d680e30d9c25f90bf0b3611f43b98613010101960078067007e0224285805106ce0d9402f801f089e0a740a5896300e2024c06c806480e30d941b3814b089e394425d8d4f03164c6c4694059801e019c01f808900a2) (ReplayFast.packedGroup 6 0x1d2005c003007603c2004c02b009d000e00180090036009478880c1007a00a402581f1048200640648c50800700ec0018024801300940268009004a002c011802d006b00e407d90a9109607b40af402d803600ac7ed40238062016400584ef00560d9c12680f50a8e40b2005c36705a6016410e824d0a8e00c480b4009804a002c04280250036002c0158009282e003c6b4400b80460024015800b001e361a005c02b0012008c016821700ca00a402a8015196e34e408f800b180d00b66c28015204d006e034802d006a02cc01b801b0076003c6bd803f1a3500de0598035005a00940078036806b02cc03a8028805b00ac016803b00360144792803d1b7a3c84169801303e20c8a016c0250076000c01e80290026011c02f402b805600ca004c023001200b403d8035051e022c0f1900e806b00b4806802f81be0012004c023006a0094016807b005e00a49798409088a002420c805c805f00a4222812d046e016c0cb91730ab2010c14b802f017a01bc112835526ad017601d821700ca01cc06f8ec319aa021c00c8bb6801300a400d80130012029c03d8a9300b234240428d12801300242f5403580524bcc012802d00f61024011803504d600fc17d902b204e006ca048fe2806b008c016807b023e029c70e80851952006468740238052008c012802d009600e401a800102b6029c8548635059e06bc136805d00d636c4031812d027e3432035c21725160964022406380f6404c0f1901480bb009401680230096056c1368039059e42a4007807b005235ec09f8d23051e078c9458d8c8047009402e802d0046006c009806305a601640b3804a80c701ec027c005009e3412011c02d00f63f6c014805d004600b4169803500b20254031813f1d8e04b4678406385a6016408f8c8700fe01aa02ec023005a0094007803718060fac5948001161100de03d801b1af6346401f811f05f630aa011c02500c600a4016807b00ba0fac03688c7006e152c222813f004500de8518285051e359c01b8fe080db018c02e8029001603f2034c0a5004d018e00c805d0582012a02ec06d004d00a6012802100520c2c61a8025023e390a029c001000900a61858029003605644b781b48053009402e803d0052014c73a80151a59017600c806880a703ec029815b04d6345202bcfeb020e3fba028c03b0139005e1478062800f001c00b4047800e02e2021c0070649010600381f4806f001c2424027800e0b92011c0072875006600380188043045c026401d80f603da00ac27d0099004e0cf8007800e0092006c0b105f5001e00e801501660034a6a8007002601741f9802102f23c92006c0b3003a001c006801300463c72009c01d004e010c0098037001a3252013c013001a3ca2009c037003a02cc00a94d5002607246284013802a02cc02e8013003a53541f9802105a63cc200ec01d016600541468056803b001c00684a9003a071c01b8e00803b001c01b8dbc800f009403b8006801b009400e804104720172003c0b3002a0a3402881bd0376027c0df820d002a017421880b3051a04ac003800d0e0a19cc1c4946d022204341ca83cb031202840938027018a011c6014051a06a0302020c01d0166005414680630081010e059826b295a0052020c2b500b9007602080b3002a014400e40418d2202cc02e8043002a00740418f18803b010c3488041003a36f2020c05d002a10c404d401d803a10248fb80150d2202cc1468081183d00763488041002a007403c80b3051a2d22021c395002a4f6c204801d0d2202cc1468dfd1e320d2413586d70d9e161c334906b191a5654021401d802a007402e40799b7a01ec7034077802a024c02e406b9956006c644405f8482012a02ec05d01d600ca02ec05d009a017c02e8015051a03540ce405f802a01741468063002a017406a805e80bb005407f80ed00563bc46ea8f5104d6017202fc1791e6d017617d8f8480a30a340314043800e0ebc8fb807d008d008e1358015051a017200ac01501ce00ca00ac0151cda390c730812b1d06056474694df01d609ac1748066802b3944011801500f20c4a011c015005a010c02f8e871d1a009410b82d3214601ac02c828500463a242a185af08e50056021805100be005401e8d9b007e3a22028c01b29e2005401e805100ee3942028c4ef0496006c75680511d05005672180151ca201e602180779cee1a44035ce8d010a3a1200ace5100d201ac03b80151c9101de1b4838300ee001c04682cb1c5d01ae0358004802b0be400a821d04a21092035cd9b1cc20904135801501d63a0c27b803f1d1609447444069811e3332031c26b00b9017e0268e4c80ab0b541514051800e01e2015c025005601440b280d480a301ec01580c700aa0aa2015c07b09e2014402f802b06ca00dc1598c5a8057017c028807b0056018c6278c5b005a14e45cc9379041a0f2c34080c080c701ec78c802900be01ec01680691e5d017e03d805f04c201ec028806309e203bc01b811318b1017e026806b00c604ac028807b09e20a3c02f8f19005200dc18a405f805201ec00c8c17189e017c0778c5880d701ec0158043005a06040664069805614e42a486051732075c035827e80a30144031c0430521014603d802b09e2014478c8261073a02a4104819508120334797405180f603bc0898f2c8057009403d8f2900c6))) (q (ReplayFast.packedGroup 4 0xbec0558635001706bc0054003800600f400981f10009000e012801100063c9a008cf11053e00f4008801903e20222008c0330022003427780611e5231441ce804d007a0c646df8413010647142488e428023028c04f400d804a003478c8c8d016607140388dfc801b00940068fe71e3201ec0428fee801b006c008801b009a00f4006801500720b3c00f4015854e00546b0401f801e346a00dc0b3004a00646798f1900f600a2006c01f0036003402080b300ce3c640c694c28037306c079400d99e60064646400b836e0112001c003003600ac01d800b001a3f3c7e68f0f010a3d6a006c00b00060144015803b004600b4017800d1ee100be018802f05b100c6169808500623fd2011c03b0016000c78c800300a200ac01d802300530abc7f740238006014401492f3081200ac01d8023006e3dc47b580431a9e09a410e8f6c808700ec00c8c630162514201bc03b0056000c028802300524bcc204803705b2003c6b9801905e232441359450806f000c01d80851fcd008e66f8cf9010a33d2005c00300a200a4015803b0016008c05a8445043a1e1c12b805719e5008e001803b001601440158023005b3bb479281e51e45008e01d802b000601440118f71055e337a011c00300a200ac01d80a719f2079467b400b80060144014800b0032) (q (ReplayFast.packedGroup 3 0xc012802b001205d461540098056002480d80b30006005c01240098012001c0094009801e00340044007800a0124003401380060094029800b8166000c01280a7007218d436c8005002600d40ad800b04bd004e024802719dd00360108024801302cc012800300120b4c02c8095000a004c006811f17e9004e0128133199a0d740b3400f802a00340598003004a003c01c80050002047c31a801305a60bec00580aa802700ac05980031822004c61582cf1915005601280b3000600ac0028015000200640e2803f1855006600180250056000401081c5003a30fc1ae8cac802b02cc0018025000a004616980390002) (ReplayFast.packedGroup 0 0x140598003004a0044001802500120004003800a8013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37328 : (runProg 6 (evenMask 217) (s37328,get4 s37328 0) p37328).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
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
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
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
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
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
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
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
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h37 h50 h51 h57 h67 h74 h82 h83 h85 h89 h101 h111 h114 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u110 := (R u112 (R u111 Z2472 111) 112)
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s37328 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4028,(R (R Z7799 u37 37) u101 101),(R u1 Z14 1)⟩,⟨(R u21 Z1096 21),Z4604,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z2131,(R Z6737 u89 89),Z2131,Z2131⟩,⟨(R Z3235 u47 47),(R Z7259 u74 74),(R Z3235 u47 47),(R Z3235 u47 47)⟩⟩,⟨⟨Z288,Z4154,Z288,Z288⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z4778,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2350 48),(R Z6838 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3439,Z7369,Z3439,Z3439⟩⟩,⟨⟨Z518,Z4276,Z518,Z518⟩,⟨(R u96 Z1548 96),Z5208,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u118 (R Z2781 u114 114) 118),(R (R Z7013 u37 37) u101 101),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩,⟨Z3644,(R (R (R (R Z7514 u37 37) u82 82) u89 89) u101 101),Z3644,Z3644⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4434,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R Z1763 u114 114),(R Z6119 u83 83),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7154,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,⟨Z3830,(R Z7615 u83 83),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z158,Z4060,Z7829,Z158⟩,⟨Z1194,Z4656,Z1194,Z1194⟩,⟨(R (R Z2183 u108 108) u110 110),(R (R (R Z6756 u37 37) u74 74) u101 101),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3317,(R Z7282 u74 74),Z3317,Z3317⟩⟩,⟨⟨Z320,Z4186,Z320,Z320⟩,⟨(R (R Z1412 u83 83) u89 89),Z4922,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u112 (R u111 Z2435 111) 112),Z6870,(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,⟨Z3488,Z7395,Z3488,Z3488⟩⟩,⟨⟨(R Z560 u67 67),Z4302,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1580 32),Z5339,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2822,(R Z7050 u74 74),Z2822,Z2822⟩,⟨Z3697,(R Z7536 u82 82),Z3697,Z3697⟩⟩,⟨⟨Z767,Z4467,Z767,Z767⟩,⟨Z1828,Z6257,Z1828,Z1828⟩,⟨Z3055,(R Z7185 u74 74),Z3055,Z3055⟩,⟨Z3866,(R Z7699 u89 89),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4087,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u32 Z1221 32),Z4696,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2229,Z6784,Z2229,Z2229⟩,⟨Z3351,(R Z7311 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R Z349 u67 67),Z4212,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1451 96),Z4971,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u113 Z2519 113),(R Z6908 u74 74),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3517,Z7446,Z3517,Z3517⟩⟩,⟨⟨Z618,Z4344,Z618,Z618⟩,⟨(R u32 Z1631 32),Z5531,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R (R Z2891 u104 104) u128 128),(R Z7085 u82 82),(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩,⟨Z3737,(R Z7562 u82 82),Z3737,Z3737⟩⟩,⟨⟨Z990,Z4510,Z990,Z990⟩,⟨(R (R Z1947 u37 37) u54 54),(R Z6397 u82 82),(R (R Z1947 u37 37) u54 54),(R (R Z1947 u37 37) u54 54)⟩,⟨Z3107,(R (R Z7208 u74 74) u82 82),Z3107,Z3107⟩,⟨Z3885,(R Z7727 u89 89),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z249,Z4118,Z249,Z249⟩,⟨Z1307,Z4734,Z1307,Z1307⟩,⟨(R u48 Z2260 48),(R Z6808 u83 83),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3395,(R (R (R Z7345 u37 37) u89 89) u101 101),Z3395,Z3395⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4248,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5114,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R (R Z6963 u37 37) u83 83) u101 101),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3589,Z7472,Z3589,Z3589⟩⟩,⟨⟨Z651,Z4398,Z651,Z651⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5733,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2978,Z7128,Z2978,Z2978⟩,⟨Z3773,(R Z7591 u83 83),Z3773,Z3773⟩⟩,⟨⟨(R u21 Z1044 21),Z4558,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u48 Z2032 48),(R (R Z6571 u37 37) u101 101),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3157,(R (R Z7238 u74 74) u89 89),Z3157,Z3157⟩,⟨Z3987,Z7764,Z3987,Z3987⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4035,(R (R Z7804 u37 37) u101 101),(R u65 Z22 65)⟩,⟨(R u118 Z1141 118),Z4626,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2136,Z6741,Z2136,Z2136⟩,⟨Z3250,(R (R (R Z7265 u37 37) u74 74) u101 101),Z3250,Z3250⟩⟩,⟨⟨Z295,Z4163,Z295,Z295⟩,⟨Z1371,Z4904,Z1371,Z1371⟩,⟨(R u48 Z2360 48),Z6846,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3447,(R (R Z7374 u37 37) u101 101),Z3447,Z3447⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4282,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1558 96),Z5236,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u118 (R Z2786 u114 114) 118),Z7024,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,⟨Z3654,(R (R Z7519 u82 82) u89 89),Z3654,Z3654⟩⟩,⟨⟨Z724,Z4444,Z724,Z724⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R Z6139 u37 37) u101 101),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z3029,Z7167,Z3029,Z3029⟩,⟨Z3847,(R Z7627 u83 83),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4068,Z7842,(R (R Z162 u2 2) u3 3)⟩,⟨(R Z1198 u85 85),Z4664,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R (R Z2188 u74 74) u108 108) u110 110),(R Z6762 u74 74),(R (R (R Z2188 u74 74) u108 108) u110 110),(R (R (R Z2188 u74 74) u108 108) u110 110)⟩,⟨Z3321,(R Z7290 u74 74),Z3321,Z3321⟩⟩,⟨⟨(R Z326 u3 3),Z4194,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1419 32),Z4927,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2462 48),Z6880,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3495,(R (R Z7412 u83 83) u89 89),Z3495,Z3495⟩⟩,⟨⟨Z567,Z4312,Z567,Z567⟩,⟨(R u96 Z1600 96),Z5372,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2836 u115 115),(R Z7055 u83 83),(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3704,(R (R (R Z7540 u37 37) u82 82) u101 101),Z3704,Z3704⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4476,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1847,(R Z6293 u82 82),Z1847,Z1847⟩,⟨Z3075,(R (R Z7189 u74 74) u83 83),Z3075,Z3075⟩,⟨Z3872,(R Z7704 u89 89),Z3872,Z3872⟩⟩⟩,⟨⟨⟨Z194,Z4095,Z194,Z194⟩,⟨(R u96 Z1236 96),Z4707,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u111 Z2233 111),(R (R Z6793 u82 82) u83 83),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3359,(R Z7318 u82 82),Z3359,Z3359⟩⟩,⟨⟨Z354,Z4222,Z354,Z354⟩,⟨(R u96 Z1458 96),Z5057,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2646,(R Z6916 u74 74),Z2646,Z2646⟩,⟨Z3524,Z7451,Z3524,Z3524⟩⟩,⟨⟨Z632,Z4354,Z632,Z632⟩,⟨(R u32 Z1639 32),Z5592,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u113 Z2930 113),(R (R Z7096 u83 83) u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3756,(R Z7566 u82 82),Z3756,Z3756⟩⟩,⟨⟨Z999,Z4522,Z999,Z999⟩,⟨(R (R (R Z1972 u101 101) u104 104) u110 110),(R Z6425 u83 83),(R (R (R Z1972 u101 101) u104 104) u110 110),(R (R (R Z1972 u101 101) u104 104) u110 110)⟩,⟨Z3119,(R (R Z7213 u74 74) u82 82),Z3119,Z3119⟩,⟨Z3923,(R Z7732 u89 89),Z3923,Z3923⟩⟩⟩,⟨⟨⟨Z261,Z4124,Z261,Z261⟩,⟨Z1314,Z4738,Z1314,Z1314⟩,⟨Z2301,(R Z6812 u83 83),Z2301,Z2301⟩,⟨Z3418,(R Z7351 u89 89),Z3418,Z3418⟩⟩,⟨⟨(R u65 Z447 65),Z4256,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1520 32),Z5150,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u49 Z2692 49),(R Z6989 u89 89),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3615,(R (R (R Z7490 u82 82) u83 83) u89 89),Z3615,Z3615⟩⟩,⟨⟨Z658,Z4406,Z658,Z658⟩,⟨Z1712,(R (R Z5997 u37 37) u101 101),Z1712,Z1712⟩,⟨Z2991,Z7136,Z2991,Z2991⟩,⟨Z3795,(R Z7598 u83 83),Z3795,Z3795⟩⟩,⟨⟨(R u21 Z1051 21),Z4568,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u48 Z2041 48),(R (R Z6607 u37 37) u101 101),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3180 u54 54),(R (R Z7242 u74 74) u89 89),(R Z3180 u54 54),(R Z3180 u54 54)⟩,⟨Z3998,(R (R Z7772 u37 37) u101 101),Z3998,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4050,(R (R Z7812 u37 37) u101 101),(R u65 Z30 65)⟩,⟨(R u21 Z1151 21),Z4638,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2144,Z6747,Z2144,Z2144⟩,⟨(R u111 Z3254 111),(R (R (R Z7270 u37 37) u74 74) u101 101),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z299,Z4170,Z299,Z299⟩,⟨Z1376,Z4908,Z1376,Z1376⟩,⟨(R u48 Z2364 48),Z6855,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3456,Z7380,Z3456,Z3456⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4290,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1572,Z5242,Z1572,Z1572⟩,⟨Z2796,Z7034,Z2796,Z2796⟩,⟨Z3671,(R (R (R Z7523 u37 37) u82 82) u101 101),Z3671,Z3671⟩⟩,⟨⟨(R Z747 u47 47),Z4450,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R (R Z1815 u67 67) u115 115),Z6159,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z3044,(R (R Z7174 u74 74) u82 82),Z3044,Z3044⟩,⟨Z3854,(R Z7688 u89 89),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z179,Z4074,Z179,Z179⟩,⟨(R u32 Z1206 32),Z4672,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2204,(R Z6768 u89 89),Z2204,Z2204⟩,⟨Z3326,(R Z7294 u83 83),Z3326,Z3326⟩⟩,⟨⟨Z334,Z4200,Z334,Z334⟩,⟨(R u32 Z1426 32),Z4937,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2469 48),(R Z6888 u83 83),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3503,(R Z7422 u83 83),Z3503,Z3503⟩⟩,⟨⟨Z588,Z4326,Z588,Z588⟩,⟨(R u96 Z1604 96),Z5398,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z2862 u54 54),Z7061,(R Z2862 u54 54),(R Z2862 u54 54)⟩,⟨Z3715,(R (R (R Z7545 u37 37) u82 82) u101 101),Z3715,Z3715⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4490,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z6351 u82 82) u83 83),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z3082,(R Z7198 u74 74),Z3082,Z3082⟩,⟨Z3876,(R (R (R Z7709 u37 37) u89 89) u101 101),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4100,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1244 96),Z4718,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2243 48),(R (R (R Z6798 u37 37) u82 82) u101 101),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3378,(R (R (R Z7324 u37 37) u83 83) u101 101),Z3378,Z3378⟩⟩,⟨⟨Z375,Z4231,Z375,Z375⟩,⟨(R u21 Z1483 21),Z5062,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6935 u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3555,Z7460,Z3555,Z3555⟩⟩,⟨⟨(R Z639 u9 9),Z4378,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1645 96),Z5624,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2958,(R Z7100 u83 83),Z2958,Z2958⟩,⟨Z3761,(R (R Z7581 u83 83) u89 89),Z3761,Z3761⟩⟩,⟨⟨Z1014,Z4534,Z1014,Z1014⟩,⟨(R (R Z1999 u37 37) u47 47),(R (R (R Z6503 u37 37) u89 89) u101 101),(R (R Z1999 u37 37) u47 47),(R (R Z1999 u37 37) u47 47)⟩,⟨(R Z3131 u57 57),(R (R Z7218 u74 74) u83 83),(R Z3131 u57 57),(R Z3131 u57 57)⟩,⟨Z3974,(R (R Z7741 u37 37) u101 101),Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4134,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨Z1324,Z4751,Z1324,Z1324⟩,⟨(R Z2318 u47 47),(R Z6817 u83 83),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3427,Z7359,Z3427,Z3427⟩⟩,⟨⟨Z472,Z4262,Z472,Z472⟩,⟨(R u32 Z1530 32),Z5194,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6998,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,⟨Z3619,(R (R Z7494 u82 82) u83 83),Z3619,Z3619⟩⟩,⟨⟨Z669,Z4418,Z669,Z669⟩,⟨(R (R Z1737 u2 2) u50 50),(R Z6035 u74 74),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R Z2997 u114 114),Z7143,(R Z2997 u114 114),(R Z2997 u114 114)⟩,⟨Z3821,(R Z7604 u83 83),Z3821,Z3821⟩⟩,⟨⟨(R u21 Z1058 21),Z4582,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨(R u48 Z2050 48),Z6641,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u118 Z3189 118),(R Z7248 u74 74),(R u118 Z3189 118),(R u118 Z3189 118)⟩,⟨Z4012,Z7780,Z4012,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4055,(R (R Z7816 u37 37) u101 101),(R u65 Z62 65)⟩,⟨(R u21 Z1164 21),Z4647,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2157,(R (R Z6751 u74 74) u83 83),Z2157,Z2157⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7276 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z310,Z4175,Z310,Z310⟩,⟨(R (R Z1407 u83 83) u89 89),Z4915,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u112 (R u111 Z2431 111) 112),(R (R Z6860 u37 37) u101 101),(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,⟨Z3463,Z7387,Z3463,Z3463⟩⟩,⟨⟨Z548,Z4295,Z548,Z548⟩,⟨(R u32 Z1576 32),Z5266,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2812 u51 51),(R (R Z7042 u74 74) u89 89),(R Z2812 u51 51),(R Z2812 u51 51)⟩,⟨Z3680,(R (R (R Z7531 u37 37) u82 82) u101 101),Z3680,Z3680⟩⟩,⟨⟨(R u111 Z763 111),Z4460,(R u111 Z763 111),(R u111 Z763 111)⟩,⟨Z1820,(R Z6205 u74 74),Z1820,Z1820⟩,⟨(R Z3050 u115 115),(R Z7179 u74 74),(R Z3050 u115 115),(R Z3050 u115 115)⟩,⟨Z3860,(R Z7695 u89 89),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z184,Z4082,Z184,Z184⟩,⟨(R u32 Z1215 32),Z4682,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2214 u47 47),Z6775,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3333,Z7305,Z3333,Z3333⟩⟩,⟨⟨Z342,Z4206,Z342,Z342⟩,⟨(R u96 Z1444 96),Z4944,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u113 Z2515 113),Z6897,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3510,(R Z7437 u89 89),Z3510,Z3510⟩⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z4334,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R u96 Z1608 96),Z5453,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u118 Z2867 118),Z7076,(R u118 Z2867 118),(R u118 Z2867 118)⟩,⟨Z3722,(R Z7553 u82 82),Z3722,Z3722⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4498,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z6373 u82 82),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R (R Z3101 u108 108) u128 128),(R (R (R Z7204 u74 74) u82 82) u89 89),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩,⟨Z3880,(R Z7716 u89 89),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4110,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1255,Z4726,Z1255,Z1255⟩,⟨(R u48 Z2253 48),(R Z6803 u82 82),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3386,(R Z7329 u83 83),Z3386,Z3386⟩⟩,⟨⟨Z380,Z4238,Z380,Z380⟩,⟨Z1489,Z5069,Z1489,Z1489⟩,⟨Z2672,(R (R Z6948 u82 82) u89 89),Z2672,Z2672⟩,⟨Z3561,(R (R Z7465 u37 37) u101 101),Z3561,Z3561⟩⟩,⟨⟨Z646,Z4390,Z646,Z646⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z5662,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7105 u83 83),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3765,(R (R Z7586 u83 83) u89 89),Z3765,Z3765⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4543,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R u111 Z2021 111),(R (R Z6537 u37 37) u101 101),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z3147,(R (R Z7223 u74 74) u83 83),Z3147,Z3147⟩,⟨Z3979,(R (R Z7746 u37 37) u101 101),Z3979,Z3979⟩⟩⟩,⟨⟨⟨Z275,Z4142,Z275,Z275⟩,⟨Z1333,Z4770,Z1333,Z1333⟩,⟨(R u111 Z2337 111),(R Z6832 u89 89),(R u111 Z2337 111),(R u111 Z2337 111)⟩,⟨Z3433,Z7363,Z3433,Z3433⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4268,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1534 32),Z5200,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u118 Z2774 118),Z7008,(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3637,(R (R Z7499 u82 82) u83 83),Z3637,Z3637⟩⟩,⟨⟨Z694,Z4426,Z694,Z694⟩,⟨Z1756,Z6077,Z1756,Z1756⟩,⟨Z3006,(R (R Z7148 u37 37) u101 101),Z3006,Z3006⟩,⟨Z3825,(R (R (R Z7609 u37 37) u83 83) u101 101),Z3825,Z3825⟩⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),Z4594,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨(R (R Z2108 u9 9) u57 57),Z6732,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3211,(R Z7255 u74 74),Z3211,Z3211⟩,⟨Z4023,Z7792,Z4023,Z4023⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z4031,(R (R Z7800 u37 37) u101 101),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u21 Z1100 21),Z4611,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2133,Z6738,Z2133,Z2133⟩,⟨(R Z3236 u47 47),(R Z7262 u74 74),(R Z3236 u47 47),(R Z3236 u47 47)⟩⟩,⟨⟨Z289,Z4158,Z289,Z289⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z4779,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2351 48),(R (R Z6840 u37 37) u101 101),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3443,(R (R Z7370 u37 37) u101 101),Z3443,Z3443⟩⟩,⟨⟨Z519,Z4278,Z519,Z519⟩,⟨(R u96 Z1549 96),Z5222,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u118 (R Z2782 u114 114) 118),(R (R Z7014 u37 37) u101 101),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩,⟨Z3647,(R (R Z7515 u82 82) u89 89),Z3647,Z3647⟩⟩,⟨⟨(R (R (R Z719 u74 74) u80 80) u110 110),Z4436,(R (R (R Z719 u74 74) u80 80) u110 110),(R (R (R Z719 u74 74) u80 80) u110 110)⟩,⟨Z1765,(R Z6127 u89 89),Z1765,Z1765⟩,⟨(R (R Z3023 u51 51) u57 57),Z7156,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z3831,(R Z7616 u83 83),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z159,Z4062,Z7831,Z159⟩,⟨(R (R Z1195 u83 83) u85 85),Z4658,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R (R (R Z2184 u74 74) u108 108) u110 110),(R Z6757 u74 74),(R (R (R Z2184 u74 74) u108 108) u110 110),(R (R (R Z2184 u74 74) u108 108) u110 110)⟩,⟨Z3318,(R Z7287 u74 74),Z3318,Z3318⟩⟩,⟨⟨(R Z321 u3 3),Z4187,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1413,Z4923,Z1413,Z1413⟩,⟨(R u112 (R u111 Z2436 111) 112),Z6871,(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,⟨Z3489,Z7397,Z3489,Z3489⟩⟩,⟨⟨(R Z562 u67 67),Z4303,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1581 32),Z5351,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2823,(R Z7051 u74 74),Z2823,Z2823⟩,⟨Z3699,(R Z7537 u82 82),Z3699,Z3699⟩⟩,⟨⟨(R u111 Z768 111),Z4468,(R u111 Z768 111),(R u111 Z768 111)⟩,⟨Z1834,(R (R Z6261 u37 37) u101 101),Z1834,Z1834⟩,⟨Z3060,(R Z7186 u74 74),Z3060,Z3060⟩,⟨Z3868,(R Z7701 u89 89),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4090,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1229 96),Z4699,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2230,(R (R Z6785 u37 37) u101 101),Z2230,Z2230⟩,⟨Z3352,(R (R (R Z7312 u37 37) u82 82) u101 101),Z3352,Z3352⟩⟩,⟨⟨(R Z351 u67 67),Z4214,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1452 96),Z4979,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R Z6909 u37 37) u74 74) u101 101),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3519,Z7447,Z3519,Z3519⟩⟩,⟨⟨Z621,Z4346,Z621,Z621⟩,⟨(R u32 Z1634 32),Z5534,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u113 Z2921 113),(R (R (R Z7087 u37 37) u82 82) u101 101),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3738,(R Z7563 u82 82),Z3738,Z3738⟩⟩,⟨⟨Z991,Z4514,Z991,Z991⟩,⟨(R (R Z1948 u37 37) u54 54),(R Z6413 u83 83),(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨Z3108,(R (R Z7209 u74 74) u82 82),Z3108,Z3108⟩,⟨Z3886,(R Z7728 u89 89),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z250,Z4119,Z250,Z250⟩,⟨Z1309,Z4735,Z1309,Z1309⟩,⟨(R u48 Z2261 48),(R Z6809 u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3397,(R Z7346 u89 89),Z3397,Z3397⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4250,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5116,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z6969 u83 83),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3591,Z7473,Z3591,Z3591⟩⟩,⟨⟨Z652,Z4400,Z652,Z652⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5797,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2984,(R (R Z7129 u37 37) u101 101),Z2984,Z2984⟩,⟨Z3774,(R Z7593 u83 83),Z3774,Z3774⟩⟩,⟨⟨(R u21 Z1045 21),Z4562,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R u48 Z2035 48),(R (R Z6601 u37 37) u101 101),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3158,(R (R Z7239 u74 74) u89 89),Z3158,Z3158⟩,⟨Z3988,Z7765,Z3988,Z3988⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4039,(R (R Z7805 u37 37) u101 101),(R u65 Z23 65)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4628,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2138,Z6742,Z2138,Z2138⟩,⟨(R u111 Z3251 111),(R (R (R Z7266 u37 37) u74 74) u101 101),(R u111 Z3251 111),(R u111 Z3251 111)⟩⟩,⟨⟨Z296,Z4164,Z296,Z296⟩,⟨Z1372,Z4905,Z1372,Z1372⟩,⟨(R u48 Z2361 48),Z6847,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3451,(R (R Z7375 u37 37) u101 101),Z3451,Z3451⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4283,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1559 96),Z5237,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2787,Z7025,Z2787,Z2787⟩,⟨Z3656,(R (R Z7520 u82 82) u89 89),Z3656,Z3656⟩⟩,⟨⟨Z735,Z4446,Z735,Z735⟩,⟨(R (R Z1791 u3 3) u51 51),Z6145,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z3031,Z7168,Z3031,Z3031⟩,⟨Z3848,(R Z7629 u83 83),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4070,Z7850,(R (R Z164 u2 2) u3 3)⟩,⟨(R (R Z1200 u83 83) u85 85),Z4666,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2189,(R Z6763 u74 74),Z2189,Z2189⟩,⟨Z3323,(R Z7291 u74 74),Z3323,Z3323⟩⟩,⟨⟨Z328,Z4196,Z328,Z328⟩,⟨(R u32 Z1420 32),Z4929,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2463 48),Z6881,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3496,(R (R (R Z7415 u37 37) u83 83) u101 101),Z3496,Z3496⟩⟩,⟨⟨Z568,Z4314,Z568,Z568⟩,⟨(R u96 Z1601 96),Z5377,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2838 u115 115),(R Z7057 u89 89),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3706,(R (R (R Z7542 u37 37) u82 82) u101 101),Z3706,Z3706⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4478,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1848,Z6313,Z1848,Z1848⟩,⟨Z3077,(R Z7193 u74 74),Z3077,Z3077⟩,⟨Z3873,(R (R (R Z7705 u37 37) u89 89) u101 101),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4096,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1238 96),Z4708,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u111 Z2234 111),(R (R Z6795 u82 82) u89 89),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3372,(R Z7319 u82 82),Z3372,Z3372⟩⟩,⟨⟨Z360,Z4226,Z360,Z360⟩,⟨Z1463,Z5058,Z1463,Z1463⟩,⟨Z2647,Z6922,Z2647,Z2647⟩,⟨Z3525,Z7452,Z3525,Z3525⟩⟩,⟨⟨Z633,Z4366,Z633,Z633⟩,⟨(R u32 Z1642 32),Z5597,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2933 113),(R Z7097 u83 83),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3758,(R (R Z7578 u83 83) u89 89),Z3758,Z3758⟩⟩,⟨⟨Z1005,Z4526,Z1005,Z1005⟩,⟨Z1977,(R Z6433 u83 83),Z1977,Z1977⟩,⟨Z3121,(R (R Z7214 u74 74) u82 82),Z3121,Z3121⟩,⟨Z3927,(R (R Z7733 u37 37) u101 101),Z3927,Z3927⟩⟩⟩,⟨⟨⟨Z262,Z4126,Z262,Z262⟩,⟨Z1315,Z4740,Z1315,Z1315⟩,⟨Z2314,(R Z6814 u83 83),Z2314,Z2314⟩,⟨Z3420,Z7353,Z3420,Z3420⟩⟩,⟨⟨(R u65 Z450 65),Z4258,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1521 32),Z5158,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u49 (R u21 Z2694 21) 49),(R Z6990 u89 89),(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,⟨Z3616,(R (R Z7491 u82 82) u83 83),Z3616,Z3616⟩⟩,⟨⟨Z660,Z4410,Z660,Z660⟩,⟨Z1723,(R (R Z5999 u37 37) u101 101),Z1723,Z1723⟩,⟨(R Z2993 u114 114),(R (R Z7137 u37 37) u101 101),(R Z2993 u114 114),(R Z2993 u114 114)⟩,⟨Z3799,(R Z7599 u83 83),Z3799,Z3799⟩⟩,⟨⟨(R u21 Z1052 21),Z4570,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨(R u48 Z2044 48),(R (R Z6613 u37 37) u101 101),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3181,(R (R Z7244 u74 74) u89 89),Z3181,Z3181⟩,⟨Z4002,(R (R Z7773 u37 37) u101 101),Z4002,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4051,(R (R Z7813 u37 37) u101 101),(R u65 Z31 65)⟩,⟨(R u21 Z1159 21),Z4639,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2145,(R Z6748 u74 74),Z2145,Z2145⟩,⟨Z3255,(R (R (R Z7271 u37 37) u74 74) u101 101),Z3255,Z3255⟩⟩,⟨⟨Z300,Z4171,Z300,Z300⟩,⟨Z1380,Z4910,Z1380,Z1380⟩,⟨(R u112 (R u111 Z2428 111) 112),(R (R Z6856 u37 37) u101 101),(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,⟨Z3458,Z7381,Z3458,Z3458⟩⟩,⟨⟨Z541,Z4291,Z541,Z541⟩,⟨(R u32 Z1573 32),Z5247,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2797,Z7035,Z2797,Z2797⟩,⟨Z3672,(R Z7524 u82 82),Z3672,Z3672⟩⟩,⟨⟨(R Z748 u47 47),Z4452,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z6177 u74 74) u82 82),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R Z3046 u115 115),(R (R Z7175 u74 74) u83 83),(R Z3046 u115 115),(R Z3046 u115 115)⟩,⟨Z3855,(R (R (R Z7689 u37 37) u89 89) u101 101),Z3855,Z3855⟩⟩⟩,⟨⟨⟨Z180,Z4076,Z180,Z180⟩,⟨(R u32 Z1209 32),Z4674,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2205,Z6770,Z2205,Z2205⟩,⟨Z3327,(R Z7296 u89 89),Z3327,Z3327⟩⟩,⟨⟨Z335,Z4202,Z335,Z335⟩,⟨(R u32 Z1430 32),Z4940,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 (R Z2471 u47 47) 48),Z6891,(R u48 (R Z2471 u47 47) 48),(R u48 (R Z2471 u47 47) 48)⟩,⟨Z3505,(R Z7434 u89 89),Z3505,Z3505⟩⟩,⟨⟨Z590,Z4328,Z590,Z590⟩,⟨(R u96 Z1605 96),Z5416,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2864 u54 54),Z7064,(R Z2864 u54 54),(R Z2864 u54 54)⟩,⟨Z3716,(R Z7549 u82 82),Z3716,Z3716⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4492,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z6357 u82 82) u89 89),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z3087,(R Z7199 u74 74),Z3087,Z3087⟩,⟨Z3877,(R (R (R Z7710 u37 37) u89 89) u101 101),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4102,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1245 96),Z4719,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2247 48),(R Z6799 u82 82),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3382,(R Z7325 u83 83),Z3382,Z3382⟩⟩,⟨⟨Z377,Z4232,Z377,Z377⟩,⟨(R u21 Z1484 21),Z5063,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6938 u37 37) u101 101),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3557,(R (R Z7461 u37 37) u101 101),Z3557,Z3557⟩⟩,⟨⟨(R Z643 u9 9),Z4382,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1648 96),Z5633,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2959,(R Z7101 u83 83),Z2959,Z2959⟩,⟨Z3762,(R (R Z7582 u83 83) u89 89),Z3762,Z3762⟩⟩,⟨⟨Z1015,Z4536,Z1015,Z1015⟩,⟨(R (R Z2001 u37 37) u47 47),(R Z6525 u89 89),(R (R Z2001 u37 37) u47 47),(R (R Z2001 u37 37) u47 47)⟩,⟨Z3134,(R (R (R (R Z7219 u37 37) u74 74) u83 83) u101 101),Z3134,Z3134⟩,⟨Z3975,(R (R Z7742 u37 37) u101 101),Z3975,Z3975⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4135,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1327,Z4767,Z1327,Z1327⟩,⟨(R (R Z2319 u37 37) u47 47),(R Z6829 u89 89),(R (R Z2319 u37 37) u47 47),(R (R Z2319 u37 37) u47 47)⟩,⟨Z3428,Z7360,Z3428,Z3428⟩⟩,⟨⟨Z475,Z4263,Z475,Z475⟩,⟨(R u32 Z1531 32),Z5196,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u113 Z2718 113),(R (R Z7001 u37 37) u101 101),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3620,(R (R Z7495 u82 82) u83 83),Z3620,Z3620⟩⟩,⟨⟨Z670,Z4422,Z670,Z670⟩,⟨Z1749,(R Z6045 u82 82),Z1749,Z1749⟩,⟨(R Z2998 u114 114),Z7144,(R Z2998 u114 114),(R Z2998 u114 114)⟩,⟨Z3822,(R (R (R Z7605 u37 37) u83 83) u101 101),Z3822,Z3822⟩⟩,⟨⟨(R u21 Z1062 21),Z4586,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨Z2083,(R Z6714 u74 74),Z2083,Z2083⟩,⟨(R u118 Z3193 118),(R (R (R Z7249 u37 37) u74 74) u101 101),(R u118 Z3193 118),(R u118 Z3193 118)⟩,⟨Z4014,Z7783,Z4014,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4056,(R (R Z7817 u37 37) u101 101),(R u65 Z65 65)⟩,⟨Z1167,Z4650,Z1167,Z1167⟩,⟨Z2158,(R (R Z6753 u74 74) u89 89),Z2158,Z2158⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7277 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z314,Z4179,Z314,Z314⟩,⟨(R (R Z1408 u83 83) u89 89),Z4917,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u112 (R u111 Z2432 111) 112),(R (R Z6861 u37 37) u101 101),(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,⟨Z3464,Z7392,Z3464,Z3464⟩⟩,⟨⟨Z550,Z4296,Z550,Z550⟩,⟨(R u32 Z1577 32),Z5271,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2813 u51 51),(R Z7044 u74 74),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3682,(R Z7532 u82 82),Z3682,Z3682⟩⟩,⟨⟨Z764,Z4462,Z764,Z764⟩,⟨Z1821,(R Z6221 u74 74),Z1821,Z1821⟩,⟨(R Z3051 u115 115),(R (R (R Z7180 u37 37) u74 74) u101 101),(R Z3051 u115 115),(R Z3051 u115 115)⟩,⟨Z3861,(R Z7696 u89 89),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z185,Z4083,Z185,Z185⟩,⟨(R u32 Z1216 32),Z4683,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u111 Z2226 111),Z6776,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3335,Z7306,Z3335,Z3335⟩⟩,⟨⟨Z346,Z4207,Z346,Z346⟩,⟨(R u96 Z1445 96),Z4945,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u113 Z2516 113),Z6899,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3512,(R Z7442 u89 89),Z3512,Z3512⟩⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z4336,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨Z1624,Z5480,Z1624,Z1624⟩,⟨(R u118 Z2870 118),Z7081,(R u118 Z2870 118),(R u118 Z2870 118)⟩,⟨Z3730,(R Z7555 u82 82),Z3730,Z3730⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4502,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1924,(R Z6385 u82 82),Z1924,Z1924⟩,⟨(R (R Z3103 u108 108) u128 128),(R (R Z7205 u74 74) u82 82),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩,⟨Z3881,(R Z7719 u89 89),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4111,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4727,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2254 48),(R Z6804 u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3388,(R Z7330 u83 83),Z3388,Z3388⟩⟩,⟨⟨Z385,Z4242,Z385,Z385⟩,⟨Z1502,Z5070,Z1502,Z1502⟩,⟨Z2673,(R (R (R Z6951 u37 37) u82 82) u101 101),Z2673,Z2673⟩,⟨Z3564,(R (R Z7466 u37 37) u101 101),Z3564,Z3564⟩⟩,⟨⟨Z647,Z4392,Z647,Z647⟩,⟨Z1659,Z5666,Z1659,Z1659⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z7120 u37 37) u89 89) u101 101),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3767,(R Z7588 u83 83),Z3767,Z3767⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4546,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z2022,Z6541,Z2022,Z2022⟩,⟨Z3152,(R (R Z7224 u74 74) u83 83),Z3152,Z3152⟩,⟨Z3982,(R (R Z7747 u37 37) u101 101),Z3982,Z3982⟩⟩⟩,⟨⟨⟨Z276,Z4146,Z276,Z276⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z4771,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2340,(R Z6833 u89 89),Z2340,Z2340⟩,⟨Z3434,Z7364,Z3434,Z3434⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4270,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1535 32),Z5202,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u118 Z2775 118),(R (R Z7009 u37 37) u101 101),(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3639,(R (R Z7500 u82 82) u83 83),Z3639,Z3639⟩⟩,⟨⟨Z695,Z4428,Z695,Z695⟩,⟨(R Z1759 u114 114),Z6085,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z3009,(R (R Z7149 u37 37) u101 101),Z3009,Z3009⟩,⟨Z3826,(R (R (R Z7610 u37 37) u83 83) u101 101),Z3826,Z3826⟩⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),Z4596,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6733,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3222,(R Z7256 u74 74),Z3222,Z3222⟩,⟨Z4024,Z7795,Z4024,Z4024⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4032,(R (R Z7801 u37 37) u101 101),(R u65 Z20 65)⟩,⟨(R u21 Z1101 21),Z4618,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2134,Z6739,Z2134,Z2134⟩,⟨Z3248,(R Z7263 u74 74),Z3248,Z3248⟩⟩,⟨⟨Z293,Z4159,Z293,Z293⟩,⟨Z1360,Z4782,Z1360,Z1360⟩,⟨(R u48 Z2352 48),Z6842,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3445,(R (R Z7371 u37 37) u101 101),Z3445,Z3445⟩⟩,⟨⟨Z522,Z4279,Z522,Z522⟩,⟨(R u96 Z1556 96),Z5224,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u118 (R Z2783 u114 114) 118),(R (R Z7015 u37 37) u101 101),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩,⟨Z3649,(R (R Z7516 u82 82) u89 89),Z3649,Z3649⟩⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u110 110),Z4438,(R (R (R Z720 u74 74) u80 80) u110 110),(R (R (R Z720 u74 74) u80 80) u110 110)⟩,⟨Z1770,Z6133,Z1770,Z1770⟩,⟨(R (R Z3025 u51 51) u57 57),Z7159,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z3832,(R Z7617 u83 83),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z160,Z4064,Z7837,Z160⟩,⟨(R (R Z1196 u83 83) u85 85),Z4662,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R (R (R Z2185 u74 74) u108 108) u110 110),(R Z6758 u74 74),(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R (R Z2185 u74 74) u108 108) u110 110)⟩,⟨Z3319,(R Z7288 u74 74),Z3319,Z3319⟩⟩,⟨⟨(R Z322 u3 3),Z4190,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1414 32),Z4924,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 (R u111 Z2437 111) 112),Z6872,(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,⟨Z3491,(R (R (R Z7403 u37 37) u82 82) u101 101),Z3491,Z3491⟩⟩,⟨⟨(R Z564 u67 67),Z4306,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1582 32),Z5357,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2834 u115 115),Z7053,(R Z2834 u115 115),(R Z2834 u115 115)⟩,⟨Z3701,(R Z7538 u82 82),Z3701,Z3701⟩⟩,⟨⟨(R Z771 u80 80),Z4470,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1839,Z6285,Z1839,Z1839⟩,⟨Z3067,(R Z7187 u74 74),Z3067,Z3067⟩,⟨Z3869,(R Z7702 u89 89),Z3869,Z3869⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4091,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u96 Z1232 96),Z4702,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2231,Z6787,Z2231,Z2231⟩,⟨Z3353,(R Z7313 u82 82),Z3353,Z3353⟩⟩,⟨⟨(R Z352 u67 67),Z4216,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1456 96),Z4985,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2628,(R Z6914 u74 74),Z2628,Z2628⟩,⟨Z3521,Z7449,Z3521,Z3521⟩⟩,⟨⟨Z622,Z4350,Z622,Z622⟩,⟨(R u32 Z1636 32),Z5558,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2924 113),(R Z7089 u82 82),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3739,(R Z7564 u82 82),Z3739,Z3739⟩⟩,⟨⟨Z992,Z4516,Z992,Z992⟩,⟨(R Z1950 u54 54),(R (R (R Z6417 u37 37) u83 83) u101 101),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z3109,(R (R Z7211 u74 74) u82 82),Z3109,Z3109⟩,⟨Z3899,(R Z7729 u89 89),Z3899,Z3899⟩⟩⟩,⟨⟨⟨Z251,Z4122,Z251,Z251⟩,⟨Z1312,Z4736,Z1312,Z1312⟩,⟨Z2266,(R (R (R Z6810 u37 37) u83 83) u101 101),Z2266,Z2266⟩,⟨Z3412,(R Z7349 u89 89),Z3412,Z3412⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4251,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5122,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z6982 u89 89),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3613,Z7478,Z3613,Z3613⟩⟩,⟨⟨Z653,Z4402,Z653,Z653⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5973 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2985,Z7133,Z2985,Z2985⟩,⟨Z3793,(R Z7594 u83 83),Z3793,Z3793⟩⟩,⟨⟨(R u21 Z1046 21),Z4564,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u48 Z2038 48),(R (R Z6603 u37 37) u101 101),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3165,(R (R (R (R Z7240 u37 37) u74 74) u89 89) u101 101),Z3165,Z3165⟩,⟨Z3990,(R (R Z7769 u37 37) u101 101),Z3990,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4042,(R (R Z7806 u37 37) u101 101),(R u65 Z28 65)⟩,⟨Z1148,Z4630,Z1148,Z1148⟩,⟨Z2141,Z6744,Z2141,Z2141⟩,⟨Z3252,(R (R (R Z7268 u37 37) u74 74) u101 101),Z3252,Z3252⟩⟩,⟨⟨Z297,Z4166,Z297,Z297⟩,⟨Z1374,Z4906,Z1374,Z1374⟩,⟨(R u48 Z2362 48),(R (R Z6848 u37 37) u101 101),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3452,(R (R Z7376 u37 37) u101 101),Z3452,Z3452⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4286,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1560 96),Z5239,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2790,Z7031,Z2790,Z2790⟩,⟨Z3658,(R (R Z7521 u82 82) u89 89),Z3658,Z3658⟩⟩,⟨⟨Z736,Z4447,Z736,Z736⟩,⟨(R Z1812 u115 115),Z6153,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨Z3032,Z7169,Z3032,Z3032⟩,⟨Z3849,(R Z7630 u83 83),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4071,Z7852,(R (R Z165 u2 2) u3 3)⟩,⟨Z1201,Z4670,Z1201,Z1201⟩,⟨Z2191,(R Z6765 u82 82),Z2191,Z2191⟩,⟨Z3324,(R Z7292 u74 74),Z3324,Z3324⟩⟩,⟨⟨Z329,Z4198,Z329,Z329⟩,⟨(R u32 Z1424 32),Z4931,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2464 48),Z6882,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3498,(R Z7420 u83 83),Z3498,Z3498⟩⟩,⟨⟨Z580,Z4318,Z580,Z580⟩,⟨(R u96 Z1602 96),Z5383,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2839 u115 115),Z7058,(R Z2839 u115 115),(R Z2839 u115 115)⟩,⟨Z3708,(R (R (R Z7543 u37 37) u82 82) u101 101),Z3708,Z3708⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4482,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1854,(R (R Z6317 u37 37) u101 101),Z1854,Z1854⟩,⟨Z3078,(R (R (R Z7194 u37 37) u74 74) u101 101),Z3078,Z3078⟩,⟨Z3874,(R (R (R Z7706 u37 37) u89 89) u101 101),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4098,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1241 96),Z4710,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2235,(R Z6796 u82 82),Z2235,Z2235⟩,⟨Z3373,(R (R Z7321 u83 83) u89 89),Z3373,Z3373⟩⟩,⟨⟨Z366,Z4228,Z366,Z366⟩,⟨Z1466,Z5059,Z1466,Z1466⟩,⟨Z2648,(R (R Z6924 u37 37) u101 101),Z2648,Z2648⟩,⟨Z3536,(R (R Z7453 u37 37) u101 101),Z3536,Z3536⟩⟩,⟨⟨Z634,Z4370,Z634,Z634⟩,⟨(R u96 Z1643 96),Z5601,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2936 113),(R Z7098 u83 83),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3759,(R (R Z7579 u83 83) u89 89),Z3759,Z3759⟩⟩,⟨⟨Z1008,Z4530,Z1008,Z1008⟩,⟨Z1996,(R Z6497 u89 89),Z1996,Z1996⟩,⟨(R Z3127 u57 57),(R (R (R Z7216 u74 74) u83 83) u89 89),(R Z3127 u57 57),(R Z3127 u57 57)⟩,⟨Z3951,Z7735,Z3951,Z3951⟩⟩⟩,⟨⟨⟨Z263,Z4128,Z263,Z263⟩,⟨Z1316,Z4743,Z1316,Z1316⟩,⟨(R (R Z2316 u37 37) u47 47),(R Z6815 u83 83),(R (R Z2316 u37 37) u47 47),(R (R Z2316 u37 37) u47 47)⟩,⟨Z3422,(R (R Z7354 u37 37) u101 101),Z3422,Z3422⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4259,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u32 Z1522 32),Z5160,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u49 (R u21 Z2699 21) 49),(R Z6991 u89 89),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,⟨Z3617,(R (R Z7492 u82 82) u83 83),Z3617,Z3617⟩⟩,⟨⟨Z665,Z4411,Z665,Z665⟩,⟨(R (R Z1735 u2 2) u50 50),Z6005,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R Z2994 u114 114),Z7138,(R Z2994 u114 114),(R Z2994 u114 114)⟩,⟨Z3800,(R Z7601 u83 83),Z3800,Z3800⟩⟩,⟨⟨(R u21 Z1056 21),Z4574,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R u48 Z2047 48),(R (R Z6625 u37 37) u101 101),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3182 u54 54),(R (R Z7245 u74 74) u89 89),(R Z3182 u54 54),(R Z3182 u54 54)⟩,⟨Z4006,(R (R Z7774 u37 37) u101 101),Z4006,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4052,(R (R Z7814 u37 37) u101 101),(R u65 Z32 65)⟩,⟨(R u21 Z1160 21),Z4642,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2146,(R Z6749 u74 74),Z2146,Z2146⟩,⟨(R u111 Z3256 111),(R Z7274 u74 74),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z308,Z4172,Z308,Z308⟩,⟨Z1385,Z4911,Z1385,Z1385⟩,⟨(R u112 (R u111 Z2429 111) 112),(R (R Z6857 u37 37) u101 101),(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,⟨Z3460,Z7382,Z3460,Z3460⟩⟩,⟨⟨Z544,Z4292,Z544,Z544⟩,⟨(R u32 Z1574 32),Z5248,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2807,(R Z7037 u74 74),Z2807,Z2807⟩,⟨Z3675,(R Z7525 u82 82),Z3675,Z3675⟩⟩,⟨⟨(R Z749 u47 47),Z4454,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨Z1818,(R (R Z6183 u74 74) u83 83),Z1818,Z1818⟩,⟨(R Z3047 u115 115),(R (R Z7177 u74 74) u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩,⟨Z3856,(R Z7691 u89 89),Z3856,Z3856⟩⟩⟩,⟨⟨⟨Z181,Z4078,Z181,Z181⟩,⟨(R u32 Z1210 32),Z4676,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2209,(R (R Z6771 u37 37) u101 101),Z2209,Z2209⟩,⟨Z3328,(R (R Z7299 u37 37) u101 101),Z3328,Z3328⟩⟩,⟨⟨Z336,Z4203,Z336,Z336⟩,⟨(R u32 Z1432 32),Z4942,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u49 Z2500 49),(R (R Z6893 u37 37) u101 101),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3506,(R Z7435 u89 89),Z3506,Z3506⟩⟩,⟨⟨Z591,Z4330,Z591,Z591⟩,⟨(R u96 Z1606 96),Z5430,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2865,Z7066,Z2865,Z2865⟩,⟨Z3719,(R Z7550 u82 82),Z3719,Z3719⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4494,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z1867 u104 104),(R Z6361 u82 82),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z3093,(R Z7201 u74 74),Z3093,Z3093⟩,⟨Z3878,(R (R (R Z7711 u37 37) u89 89) u101 101),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4103,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u96 Z1247 96),Z4722,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2248 48),(R Z6800 u82 82),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3384,(R Z7326 u83 83),Z3384,Z3384⟩⟩,⟨⟨Z378,Z4234,Z378,Z378⟩,⟨Z1485,Z5065,Z1485,Z1485⟩,⟨(R (R Z2652 u50 50) u51 51),Z6940,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3559,(R (R Z7462 u37 37) u101 101),Z3559,Z3559⟩⟩,⟨⟨(R Z644 u9 9),Z4384,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1649 96),Z5658,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2962,(R Z7103 u83 83),Z2962,Z2962⟩,⟨Z3763,(R (R Z7584 u83 83) u89 89),Z3763,Z3763⟩⟩,⟨⟨Z1034,Z4538,Z1034,Z1034⟩,⟨(R Z2002 u47 47),Z6533,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z3135,(R (R Z7220 u74 74) u83 83),Z3135,Z3135⟩,⟨Z3976,(R (R Z7744 u37 37) u101 101),Z3976,Z3976⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4138,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1328,Z4768,Z1328,Z1328⟩,⟨(R u111 Z2333 111),(R Z6830 u89 89),(R u111 Z2333 111),(R u111 Z2333 111)⟩,⟨Z3430,Z7361,Z3430,Z3430⟩⟩,⟨⟨Z478,Z4264,Z478,Z478⟩,⟨(R u32 Z1532 32),Z5197,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u118 Z2762 118),Z7003,(R u118 Z2762 118),(R u118 Z2762 118)⟩,⟨Z3632,(R (R Z7497 u82 82) u83 83),Z3632,Z3632⟩⟩,⟨⟨Z671,Z4423,Z671,Z671⟩,⟨Z1751,Z6061,Z1751,Z1751⟩,⟨Z2999,(R (R Z7145 u37 37) u101 101),Z2999,Z2999⟩,⟨Z3823,(R (R (R Z7606 u37 37) u83 83) u101 101),Z3823,Z3823⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z4588,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z2084,(R (R Z6723 u37 37) u101 101),Z2084,Z2084⟩,⟨(R u118 Z3202 118),(R Z7251 u74 74),(R u118 Z3202 118),(R u118 Z3202 118)⟩,⟨Z4018,Z7785,Z4018,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4058,Z7822,(R u65 Z68 65)⟩,⟨Z1173,Z4652,Z1173,Z1173⟩,⟨Z2162,(R Z6754 u74 74),Z2162,Z2162⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7279 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z315,Z4182,Z315,Z315⟩,⟨(R (R Z1410 u83 83) u89 89),Z4920,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u112 (R u111 Z2433 111) 112),(R (R Z6862 u37 37) u101 101),(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,⟨Z3465,Z7393,Z3465,Z3465⟩⟩,⟨⟨Z557,Z4298,Z557,Z557⟩,⟨(R u32 Z1578 32),Z5326,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2816,(R (R (R Z7045 u37 37) u74 74) u101 101),Z2816,Z2816⟩,⟨Z3683,(R Z7533 u82 82),Z3683,Z3683⟩⟩,⟨⟨(R u111 Z765 111),Z4464,(R u111 Z765 111),(R u111 Z765 111)⟩,⟨Z1822,(R Z6227 u74 74),Z1822,Z1822⟩,⟨Z3052,(R Z7181 u74 74),Z3052,Z3052⟩,⟨Z3862,(R (R (R Z7697 u37 37) u89 89) u101 101),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z186,Z4084,Z186,Z186⟩,⟨(R u32 Z1218 32),Z4686,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u111 Z2227 111),Z6777,(R u111 Z2227 111),(R u111 Z2227 111)⟩,⟨Z3337,(R (R Z7307 u82 82) u83 83),Z3337,Z3337⟩⟩,⟨⟨(R Z347 u67 67),Z4210,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1446 96),Z4946,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u113 Z2517 113),(R (R Z6903 u74 74) u82 82),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3514,(R Z7443 u89 89),Z3514,Z3514⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4338,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u32 Z1629 32),Z5513,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2873,(R (R Z7082 u82 82) u83 83),Z2873,Z2873⟩,⟨Z3733,(R Z7556 u82 82),Z3733,Z3733⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4503,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1945 u37 37) u54 54),(R Z6389 u82 82),(R (R Z1945 u37 37) u54 54),(R (R Z1945 u37 37) u54 54)⟩,⟨(R (R Z3104 u108 108) u128 128),(R (R Z7206 u74 74) u82 82),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩,⟨Z3883,(R Z7720 u89 89),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z4114,(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4730,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2255 48),(R Z6805 u82 82),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3392,(R Z7343 u89 89),Z3392,Z3392⟩⟩,⟨⟨Z391,Z4243,Z391,Z391⟩,⟨Z1508,Z5072,Z1508,Z1508⟩,⟨Z2674,(R Z6956 u82 82),Z2674,Z2674⟩,⟨Z3566,(R (R Z7467 u37 37) u101 101),Z3566,Z3566⟩⟩,⟨⟨Z648,Z4394,Z648,Z648⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5687,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7124 u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3769,(R (R (R Z7589 u37 37) u83 83) u101 101),Z3769,Z3769⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z4550,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨(R u111 Z2023 111),Z6557,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨Z3153,(R (R Z7225 u74 74) u83 83),Z3153,Z3153⟩,⟨Z3984,Z7755,Z3984,Z3984⟩⟩⟩,⟨⟨⟨Z284,Z4147,Z284,Z284⟩,⟨(R (R Z1355 u82 82) u89 89),Z4773,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R (R Z2346 u101 101) u110 110),(R Z6836 u89 89),(R (R Z2346 u101 101) u110 110),(R (R Z2346 u101 101) u110 110)⟩,⟨Z3436,Z7366,Z3436,Z3436⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4272,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1546 96),Z5203,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u118 Z2776 118),(R (R Z7010 u37 37) u101 101),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3641,(R (R Z7512 u82 82) u89 89),Z3641,Z3641⟩⟩,⟨⟨Z697,Z4430,Z697,Z697⟩,⟨(R Z1761 u114 114),Z6105,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z3018,(R (R Z7150 u37 37) u101 101),Z3018,Z3018⟩,⟨Z3828,(R (R (R Z7611 u37 37) u83 83) u101 101),Z3828,Z3828⟩⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),Z4598,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨Z2110,(R Z6734 u82 82),Z2110,Z2110⟩,⟨Z3233,(R (R (R Z7257 u37 37) u74 74) u101 101),Z3233,Z3233⟩,⟨Z4026,Z7796,Z4026,Z4026⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4034,(R (R Z7802 u37 37) u101 101),(R u65 Z21 65)⟩,⟨(R u118 Z1137 118),Z4622,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2135,(R (R Z6740 u37 37) u101 101),Z2135,Z2135⟩,⟨(R u111 Z3249 111),(R Z7264 u74 74),(R u111 Z3249 111),(R u111 Z3249 111)⟩⟩,⟨⟨Z294,Z4162,Z294,Z294⟩,⟨Z1362,Z4812,Z1362,Z1362⟩,⟨(R u48 Z2359 48),Z6844,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3446,(R (R Z7373 u37 37) u101 101),Z3446,Z3446⟩⟩,⟨⟨Z531,Z4280,Z531,Z531⟩,⟨(R u96 Z1557 96),Z5235,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u118 (R Z2785 u114 114) 118),Z7021,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩,⟨Z3651,(R (R Z7518 u82 82) u89 89),Z3651,Z3651⟩⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u110 110),Z4442,(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z723 u74 74) u80 80) u110 110)⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R Z6137 u37 37) u101 101),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z3028,Z7162,Z3028,Z3028⟩,⟨Z3842,(R Z7619 u83 83),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z161,Z4066,Z7839,Z161⟩,⟨(R (R Z1197 u83 83) u85 85),Z4663,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z6761 u74 74),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3320,(R Z7289 u74 74),Z3320,Z3320⟩⟩,⟨⟨(R Z323 u3 3),Z4192,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1418 32),Z4926,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u111 Z2453 111),Z6873,(R u111 Z2453 111),(R u111 Z2453 111)⟩,⟨Z3493,(R Z7404 u82 82),Z3493,Z3493⟩⟩,⟨⟨Z565,Z4310,Z565,Z565⟩,⟨(R u96 Z1599 96),Z5362,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2835 u115 115),(R Z7054 u82 82),(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z3703,(R (R (R Z7539 u37 37) u82 82) u101 101),Z3703,Z3703⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4474,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1843,Z6287,Z1843,Z1843⟩,⟨Z3074,(R (R Z7188 u74 74) u82 82),Z3074,Z3074⟩,⟨Z3870,(R Z7703 u89 89),Z3870,Z3870⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4094,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1235 96),Z4706,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u111 Z2232 111),Z6792,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3357,(R Z7316 u82 82),Z3357,Z3357⟩⟩,⟨⟨Z353,Z4218,Z353,Z353⟩,⟨(R u96 Z1457 96),Z5014,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2645,(R Z6915 u74 74),Z2645,Z2645⟩,⟨Z3522,Z7450,Z3522,Z3522⟩⟩,⟨⟨Z628,Z4352,Z628,Z628⟩,⟨(R u32 Z1637 32),Z5571,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u113 Z2927 113),(R Z7091 u82 82),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3741,(R Z7565 u82 82),Z3741,Z3741⟩⟩,⟨⟨Z993,Z4518,Z993,Z993⟩,⟨(R u118 Z1969 118),(R (R (R Z6419 u37 37) u83 83) u101 101),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z3115,(R (R Z7212 u74 74) u82 82),Z3115,Z3115⟩,⟨Z3919,(R Z7730 u89 89),Z3919,Z3919⟩⟩⟩,⟨⟨⟨Z257,Z4123,Z257,Z257⟩,⟨Z1313,Z4737,Z1313,Z1313⟩,⟨Z2295,(R Z6811 u83 83),Z2295,Z2295⟩,⟨Z3417,(R Z7350 u89 89),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z443 65),Z4254,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1519,Z5127,Z1519,Z1519⟩,⟨Z2681,(R (R (R Z6984 u37 37) u89 89) u101 101),Z2681,Z2681⟩,⟨Z3614,Z7487,Z3614,Z3614⟩⟩,⟨⟨Z654,Z4404,Z654,Z654⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5977 u83 83),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2988,Z7135,Z2988,Z2988⟩,⟨Z3794,(R (R (R Z7597 u37 37) u83 83) u101 101),Z3794,Z3794⟩⟩,⟨⟨(R u21 Z1050 21),Z4566,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R u48 Z2039 48),(R (R Z6605 u37 37) u101 101),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3179 u54 54),(R (R Z7241 u74 74) u89 89),(R Z3179 u54 54),(R Z3179 u54 54)⟩,⟨Z3994,(R (R Z7770 u37 37) u101 101),Z3994,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4046,(R (R Z7807 u37 37) u101 101),(R u65 Z29 65)⟩,⟨(R u21 Z1149 21),Z4634,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2143,Z6745,Z2143,Z2143⟩,⟨(R u111 Z3253 111),(R (R (R Z7269 u37 37) u74 74) u101 101),(R u111 Z3253 111),(R u111 Z3253 111)⟩⟩,⟨⟨Z298,Z4167,Z298,Z298⟩,⟨Z1375,Z4907,Z1375,Z1375⟩,⟨(R u48 Z2363 48),Z6850,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3454,Z7379,Z3454,Z3454⟩⟩,⟨⟨(R Z537 u3 3),Z4288,(R Z537 u3 3),(R Z537 u3 3)⟩,⟨(R u96 Z1561 96),Z5241,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2795,Z7033,Z2795,Z2795⟩,⟨Z3660,(R Z7522 u82 82),Z3660,Z3660⟩⟩,⟨⟨(R Z746 u47 47),Z4448,(R Z746 u47 47),(R Z746 u47 47)⟩,⟨(R (R Z1814 u67 67) u115 115),Z6155,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z3035,(R Z7173 u74 74),Z3035,Z3035⟩,⟨Z3852,(R Z7632 u83 83),Z3852,Z3852⟩⟩⟩,⟨⟨⟨Z178,Z4072,Z178,Z178⟩,⟨(R u32 Z1203 32),Z4671,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2203,(R Z6766 u83 83),Z2203,Z2203⟩,⟨Z3325,(R Z7293 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z330,Z4199,Z330,Z330⟩,⟨(R u32 Z1425 32),Z4935,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2467 48),Z6883,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3500,(R Z7421 u83 83),Z3500,Z3500⟩⟩,⟨⟨Z586,Z4322,Z586,Z586⟩,⟨(R u96 Z1603 96),Z5385,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2840,(R (R Z7060 u37 37) u101 101),Z2840,Z2840⟩,⟨Z3710,(R (R (R Z7544 u37 37) u82 82) u101 101),Z3710,Z3710⟩⟩,⟨⟨Z894,Z4486,Z894,Z894⟩,⟨Z1860,(R (R Z6349 u82 82) u83 83),Z1860,Z1860⟩,⟨Z3080,(R Z7195 u74 74),Z3080,Z3080⟩,⟨Z3875,(R (R (R Z7708 u37 37) u89 89) u101 101),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4099,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u96 Z1242 96),Z4711,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2239 u108 108),(R Z6797 u82 82),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3375,(R Z7323 u83 83),Z3375,Z3375⟩⟩,⟨⟨Z374,Z4230,Z374,Z374⟩,⟨(R u21 Z1477 21),Z5060,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6926,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3553,Z7455,Z3553,Z3553⟩⟩,⟨⟨Z638,Z4374,Z638,Z638⟩,⟨(R u96 Z1644 96),Z5603,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2946,(R (R (R Z7099 u37 37) u83 83) u101 101),Z2946,Z2946⟩,⟨Z3760,(R (R (R (R Z7580 u37 37) u83 83) u89 89) u101 101),Z3760,Z3760⟩⟩,⟨⟨Z1010,Z4531,Z1010,Z1010⟩,⟨(R (R Z1998 u37 37) u47 47),(R (R (R Z6501 u37 37) u89 89) u101 101),(R (R Z1998 u37 37) u47 47),(R (R Z1998 u37 37) u47 47)⟩,⟨(R Z3130 u57 57),(R (R Z7217 u74 74) u83 83),(R Z3130 u57 57),(R Z3130 u57 57)⟩,⟨Z3971,Z7740,Z3971,Z3971⟩⟩⟩,⟨⟨⟨Z267,Z4130,Z267,Z267⟩,⟨Z1317,Z4747,Z1317,Z1317⟩,⟨(R (R Z2317 u37 37) u47 47),(R Z6816 u83 83),(R (R Z2317 u37 37) u47 47),(R (R Z2317 u37 37) u47 47)⟩,⟨Z3424,Z7355,Z3424,Z3424⟩⟩,⟨⟨Z471,Z4260,Z471,Z471⟩,⟨(R u32 Z1523 32),Z5173,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R (R Z6993 u37 37) u101 101),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,⟨Z3618,(R (R (R (R Z7493 u37 37) u82 82) u83 83) u101 101),Z3618,Z3618⟩⟩,⟨⟨Z666,Z4414,Z666,Z666⟩,⟨(R (R Z1736 u2 2) u50 50),Z6029,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R Z2996 u114 114),Z7141,(R Z2996 u114 114),(R Z2996 u114 114)⟩,⟨Z3820,(R Z7603 u83 83),Z3820,Z3820⟩⟩,⟨⟨(R u21 Z1057 21),Z4578,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u48 Z2048 48),(R (R Z6627 u37 37) u101 101),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3184 u54 54),(R (R Z7247 u74 74) u89 89),(R Z3184 u54 54),(R Z3184 u54 54)⟩,⟨Z4010,(R (R Z7775 u37 37) u101 101),Z4010,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4054,(R (R Z7815 u37 37) u101 101),(R (R u65 Z34 65) u67 67)⟩,⟨(R u21 Z1161 21),Z4646,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2156,(R (R Z6750 u74 74) u82 82),Z2156,Z2156⟩,⟨(R Z3259 u128 128),(R Z7275 u74 74),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z309,Z4174,Z309,Z309⟩,⟨Z1405,Z4913,Z1405,Z1405⟩,⟨(R u112 (R u111 Z2430 111) 112),(R (R Z6859 u37 37) u101 101),(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,⟨Z3462,Z7384,Z3462,Z3462⟩⟩,⟨⟨Z545,Z4294,Z545,Z545⟩,⟨(R u32 Z1575 32),Z5265,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2810 u51 51),(R (R Z7040 u74 74) u83 83),(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3677,(R Z7528 u82 82),Z3677,Z3677⟩⟩,⟨⟨Z761,Z4458,Z761,Z761⟩,⟨Z1819,(R Z6193 u74 74),Z1819,Z1819⟩,⟨(R Z3049 u115 115),(R Z7178 u74 74),(R Z3049 u115 115),(R Z3049 u115 115)⟩,⟨Z3857,(R Z7694 u89 89),Z3857,Z3857⟩⟩⟩,⟨⟨⟨Z182,Z4080,Z182,Z182⟩,⟨(R u32 Z1212 32),Z4678,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2212 u47 47),Z6773,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3331,Z7303,Z3331,Z3331⟩⟩,⟨⟨Z340,Z4204,Z340,Z340⟩,⟨(R u96 Z1440 96),Z4943,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z6895,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3508,(R (R (R Z7436 u37 37) u89 89) u101 101),Z3508,Z3508⟩⟩,⟨⟨Z599,Z4332,Z599,Z599⟩,⟨(R u96 Z1607 96),Z5432,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2866 u54 54),(R (R Z7074 u37 37) u101 101),(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z3721,(R Z7551 u82 82),Z3721,Z3721⟩⟩,⟨⟨Z941,Z4496,Z941,Z941⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z6365 u82 82),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R (R Z3099 u108 108) u128 128),(R (R (R Z7202 u74 74) u82 82) u83 83),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩,⟨Z3879,(R Z7715 u89 89),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4106,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1250,Z4723,Z1250,Z1250⟩,⟨(R u48 Z2249 48),(R Z6802 u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3385,(R Z7328 u83 83),Z3385,Z3385⟩⟩,⟨⟨Z379,Z4236,Z379,Z379⟩,⟨(R u21 Z1486 21),Z5067,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2671,Z6945,Z2671,Z2671⟩,⟨Z3560,(R (R Z7464 u37 37) u101 101),Z3560,Z3560⟩⟩,⟨⟨Z645,Z4386,Z645,Z645⟩,⟨(R u96 Z1652 96),Z5661,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2965,(R Z7104 u83 83),Z2965,Z2965⟩,⟨Z3764,(R (R Z7585 u83 83) u89 89),Z3764,Z3764⟩⟩,⟨⟨Z1035,Z4542,Z1035,Z1035⟩,⟨(R u111 Z2020 111),Z6535,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨Z3141,(R (R Z7221 u74 74) u83 83),Z3141,Z3141⟩,⟨Z3978,(R (R Z7745 u37 37) u101 101),Z3978,Z3978⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4139,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1330,Z4769,Z1330,Z1330⟩,⟨(R u111 Z2334 111),(R (R (R Z6831 u37 37) u89 89) u101 101),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3432,(R (R Z7362 u37 37) u101 101),Z3432,Z3432⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4266,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1533 32),Z5198,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u118 Z2768 118),Z7007,(R u118 Z2768 118),(R u118 Z2768 118)⟩,⟨Z3633,(R (R Z7498 u82 82) u83 83),Z3633,Z3633⟩⟩,⟨⟨Z676,Z4424,Z676,Z676⟩,⟨Z1753,Z6065,Z1753,Z1753⟩,⟨Z3005,(R (R Z7146 u37 37) u101 101),Z3005,Z3005⟩,⟨Z3824,(R (R (R Z7608 u37 37) u83 83) u101 101),Z3824,Z3824⟩⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z4590,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨(R (R Z2107 u9 9) u57 57),Z6730,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R (R Z3207 u110 110) u128 128),(R Z7253 u74 74),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩,⟨Z4022,Z7786,Z4022,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z4059,Z7828,Z141⟩,⟨Z1184,Z4654,Z1184,Z1184⟩,⟨Z2170,(R Z6755 u74 74),Z2170,Z2170⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7280 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z316,Z4183,Z316,Z316⟩,⟨(R Z1411 u83 83),Z4921,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u112 (R u111 Z2434 111) 112),Z6868,(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,⟨Z3467,Z7394,Z3467,Z3467⟩⟩,⟨⟨(R Z559 u67 67),Z4299,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1579 32),Z5328,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2821,(R Z7049 u74 74),Z2821,Z2821⟩,⟨Z3684,(R Z7535 u82 82),Z3684,Z3684⟩⟩,⟨⟨(R u111 Z766 111),Z4466,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨Z1825,(R Z6237 u82 82),Z1825,Z1825⟩,⟨Z3054,(R Z7184 u74 74),Z3054,Z3054⟩,⟨Z3864,(R Z7698 u89 89),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z187,Z4086,Z187,Z187⟩,⟨(R u32 Z1219 32),Z4690,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u111 Z2228 111),Z6778,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3339,(R (R Z7309 u82 82) u89 89),Z3339,Z3339⟩⟩,⟨⟨(R Z348 u67 67),Z4211,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1450 96),Z4951,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u113 Z2518 113),(R (R Z6906 u74 74) u89 89),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3515,(R (R Z7445 u37 37) u101 101),Z3515,Z3515⟩⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z4342,(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R u32 Z1630 32),Z5520,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u118 Z2879 118),(R (R Z7084 u82 82) u89 89),(R u118 Z2879 118),(R u118 Z2879 118)⟩,⟨Z3735,(R Z7561 u82 82),Z3735,Z3735⟩⟩,⟨⟨Z989,Z4506,Z989,Z989⟩,⟨(R Z1946 u37 37),(R Z6393 u82 82),(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z3105,(R (R (R (R Z7207 u37 37) u74 74) u82 82) u101 101),Z3105,Z3105⟩,⟨Z3884,(R Z7722 u89 89),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z247,Z4115,Z247,Z247⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4733,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2259 48),(R (R Z6807 u83 83) u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3394,(R Z7344 u89 89),Z3394,Z3394⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4246,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5101,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z6962 u83 83),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3572,Z7471,Z3572,Z3572⟩⟩,⟨⟨Z650,Z4396,Z650,Z650⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5724,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2973,(R Z7125 u89 89),Z2973,Z2973⟩,⟨Z3771,(R Z7590 u83 83),Z3771,Z3771⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4551,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨(R (R Z2026 u101 101) u104 104),(R (R Z6569 u37 37) u101 101),(R (R Z2026 u101 101) u104 104),(R (R Z2026 u101 101) u104 104)⟩,⟨Z3156,(R (R Z7226 u74 74) u83 83),Z3156,Z3156⟩,⟨Z3986,Z7758,Z3986,Z3986⟩⟩⟩,⟨⟨⟨Z287,Z4150,Z287,Z287⟩,⟨(R (R Z1356 u74 74) u89 89),Z4777,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2349 48),(R Z6837 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3437,Z7368,Z3437,Z3437⟩⟩,⟨⟨Z512,Z4274,Z512,Z512⟩,⟨(R u96 Z1547 96),Z5206,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u118 Z2780 118),(R (R Z7012 u37 37) u101 101),(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3642,(R (R Z7513 u82 82) u89 89),Z3642,Z3642⟩⟩,⟨⟨Z705,Z4432,Z705,Z705⟩,⟨(R Z1762 u114 114),(R Z6115 u82 82),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7151 u37 37) u101 101),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z3829,(R Z7614 u83 83),Z3829,Z3829⟩⟩,⟨⟨Z1095,Z4602,Z1095,Z1095⟩,⟨Z2130,(R Z6735 u83 83),Z2130,Z2130⟩,⟨(R Z3234 u47 47),(R Z7258 u74 74),(R Z3234 u47 47),(R Z3234 u47 47)⟩,⟨Z4027,(R (R Z7797 u37 37) u101 101),Z4027,Z4027⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37328 ok37328)
