import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s28740 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 1116991671687872547) (lf 286731) (lf 286731)) (node (lf 33538661720085) (lf 8855401035659521736776) (lf 33538661720085) (lf 33538661720085)) (node (lf 135254830153943) (lf 639588114242846732) (lf 135254830153943) (lf 135254830153943)) (node (lf 140204578889919) (lf 1107975676206137380) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 79724190736521) (lf 7379517368183718068248) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685107381) (lf 1125988426656464904) (lf 12685107381) (lf 12685107381)) (node (lf 14967070935) (lf 137448349712396) (lf 14967070935) (lf 14967070935)) (node (lf 3277083) (lf 8707908148962381332554) (lf 3277083) (lf 3277083))) (node (node (lf 104464343359630) (lf 9150566931048665137180) (lf 104464343359630) (lf 104464343359630)) (node (lf 179226167279687) (lf 141298384551958) (lf 179226167279687) (lf 179226167279687)) (node (lf 132506789159081) (lf 111055640641556) (lf 132506789159081) (lf 132506789159081)) (lf 3391821)) (node (node (lf 6789194545579406164104) (lf 9298140890235679752232) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 44535523139655) (lf 141304022384722) (lf 44535523139655) (lf 44535523139655)) (node (lf 1684415537923154006) (lf 1125990074983677974) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 3473789))) (node (node (node (lf 109962438312073) (lf 1080976068271767587) (lf 109962438312073) (lf 109962438312073)) (node (lf 11437512784544570728486) (lf 8043744299713359953998) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 16711885013) (lf 76971317035020) (lf 16711885013) (lf 16711885013)) (node (lf 3195139) (lf 8707773021182350671910) (lf 3195139) (lf 3195139))) (node (node (lf 1252047977422454807) (lf 6862900449926877265948) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8523341879) (lf 1157560353560641548) (lf 8523341879) (lf 8523341879)) (node (lf 1056849) (lf 9529638926) (lf 1056849) (lf 1056849)) (node (lf 3309863) (lf 1108013059601662034) (lf 3309863) (lf 3309863))) (node (node (lf 29140078370853) (lf 8043564129339985739806) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107668906183) (lf 90170758676516) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129722466349) (lf 1125990074983677972) (lf 62129722466349) (lf 62129722466349)) (lf 3473761)) (node (node (lf 90673421238059478307602444) (lf 9298239971626505338924) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1712209) (lf 1157562559563251828) (lf 1712209) (lf 1712209)) (node (lf 1144050110474928310) (lf 111056177938454) (lf 1144050110474928310) (lf 1144050110474928310)) (lf 1080943082922598416))) (node (node (node (lf 95118293082253) (lf 1144034160575987747) (lf 95118293082253) (lf 95118293082253)) (node (lf 8120639529) (lf 9371927891819419615318) (lf 8120639529) (lf 8120639529)) (node (lf 122060556427466) (lf 7453223273088327909388) (lf 122060556427466) (lf 122060556427466)) (node (lf 3211529) (lf 135251071254566) (lf 3211529) (lf 3211529))) (node (node (lf 6107160605) (lf 9297933718055750565916) (lf 6107160605) (lf 6107160605)) (node (lf 516145) (lf 10805690382) (lf 516145) (lf 516145)) (node (lf 9445732885817342951584) (lf 7453376396575170412558) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3424565) (lf 137455463252086) (lf 3424565) (lf 3424565))) (node (node (lf 1324087979945549858) (lf 9297996769550045495326) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 58829174300683) (lf 1157559255793827878) (lf 58829174300683) (lf 58829174300683)) (node (lf 1080994217999302828) (lf 1126008766681628692) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3309933)) (node (node (lf 11879702671) (lf 7896107283534492270646) (lf 11879702671) (lf 11879702671)) (node (lf 16174948553) (lf 74772293795848) (lf 16174948553) (lf 16174948553)) (node (lf 68727732002907) (lf 15838576662) (lf 68727732002907) (lf 68727732002907)) (lf 1116978477548199964))) (node (node (node (lf 113811198713999) (lf 7896107262643771342864) (lf 113811198713999) (lf 113811198713999)) (node (lf 1548475) (lf 725156514947497992) (lf 1548475) (lf 1548475)) (node (lf 14832853197) (lf 909804096046317580) (lf 14832853197) (lf 14832853197)) (node (lf 3178773) (lf 8707908146763358076998) (lf 3178773) (lf 3178773))) (node (node (lf 4093878285) (lf 8043618171436002656284) (lf 4093878285) (lf 4093878285)) (node (lf 1515681) (lf 141302814277652) (lf 1515681) (lf 1515681)) (node (lf 16577781927) (lf 1098956382189273102) (lf 16577781927) (lf 16577781927)) (lf 3195205)) (node (node (lf 89464347826477860678582308) (lf 9297933724652820332584) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 7315529805) (lf 1157552661139882058) (lf 7315529805) (lf 7315529805)) (node (lf 139104933028053) (lf 15838576660) (lf 139104933028053) (lf 139104933028053)) (lf 3342711)) (node (node (lf 11879702701) (lf 8043735281518988918842) (lf 11879702701) (lf 11879702701)) (node (lf 134155184308437) (lf 9002902895471056437256) (lf 134155184308437) (lf 134155184308437)) (node (lf 114852675792889672658419804) (lf 891802891676336164) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 1144001175226703902)))) (node (node (node (node (lf 40133852274697) (lf 963870381587218467) (lf 40133852274697) (lf 40133852274697)) (node (lf 93091568025198314593222676) (lf 9298276015816687157320) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973401685) (lf 7453124193896525578252) (lf 5973401685) (lf 5973401685)) (node (lf 1153061708849987774) (lf 9003074047650059616292) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 7674638256168252833928) (lf 8043699234030272217112) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685058221) (lf 738678858970333196) (lf 12685058221) (lf 12685058221)) (node (lf 14967038159) (lf 891790796242714638) (lf 14967038159) (lf 14967038159)) (node (lf 3473693) (lf 9224416983027188301898) (lf 3473693) (lf 3473693))) (node (node (lf 1318945) (lf 9372026939125384740892) (lf 1318945) (lf 1318945)) (node (lf 127008023109831) (lf 111061479538710) (lf 127008023109831) (lf 127008023109831)) (node (lf 9150666052579047833768) (lf 180244) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3162451)) (node (node (lf 12550791341) (lf 9372062974519473537064) (lf 12550791341) (lf 12550791341)) (node (lf 12322848423588720590862) (lf 1157559260223012968) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 140204444672215) (lf 1062940778772611094) (lf 140204444672215) (lf 140204444672215)) (lf 3383707))) (node (node (node (lf 5033271307) (lf 981897974504865827) (lf 5033271307) (lf 5033271307)) (node (lf 16577454263) (lf 9371909873022863589454) (lf 16577454263) (lf 16577454263)) (node (lf 16711884953) (lf 1107962482066096140) (lf 16711884953) (lf 16711884953)) (node (lf 3260675) (lf 9224281855247157641254) (lf 3260675) (lf 3260675))) (node (node (lf 13745439023113) (lf 7895918118056491204636) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325111) (lf 88520215674894) (lf 12819325111) (lf 12819325111)) (node (lf 1827025) (lf 7305649321597894688782) (lf 1827025) (lf 1827025)) (node (lf 3457321) (lf 1108015258624950354) (lf 3457321) (lf 3457321))) (node (node (lf 99517413531813) (lf 6863008537417445982238) (lf 99517413531813) (lf 99517413531813)) (node (lf 972891882211819656) (lf 17248321572) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 13429788191944845393964) (lf 1044926379994693652) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3162467)) (node (node (lf 12684992677) (lf 9372062977818008420398) (lf 12684992677) (lf 12684992677)) (node (lf 7583965261) (lf 9076437670186895654920) (lf 7583965261) (lf 7583965261)) (node (lf 113643749955258445145505848) (lf 1098989367538040854) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 900803493189935128))) (node (node (node (lf 112160656195725) (lf 5829873768000938803216) (lf 112160656195725) (lf 112160656195725)) (node (lf 12416639129) (lf 9298239996915272777818) (lf 12416639129) (lf 12416639129)) (node (lf 137453853434058) (lf 7453232280287582666764) (lf 137453853434058) (lf 137453853434058)) (node (lf 3244301) (lf 909835981883523142) (lf 3244301) (lf 3244301))) (node (node (lf 3959676939) (lf 9371729701549977747484) (lf 3959676939) (lf 3959676939)) (node (lf 1056825) (lf 90170758299668) (lf 1056825) (lf 1056825)) (node (lf 1884388) (lf 108861181181966) (lf 1884388) (lf 1884388)) (lf 3473719)) (node (node (lf 127005875314855) (lf 8043699237328807100446) (lf 127005875314855) (lf 127005875314855)) (node (lf 12175328519691929477130) (lf 1044943976006484038) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 13577380161131920359472) (lf 13556596756) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3441009)) (node (node (lf 855780697969049742) (lf 7896161326730020814902) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 185823237144659) (lf 7305649318299359805448) (lf 185823237144659) (lf 185823237144659)) (node (lf 69827243499579) (lf 16509747222) (lf 69827243499579) (lf 69827243499579)) (lf 774706000279396382))) (node (node (node (lf 113261375783055) (lf 5829873772398985314328) (lf 113261375783055) (lf 113261375783055)) (node (lf 2056379) (lf 747686057956655112) (lf 2056379) (lf 2056379)) (node (lf 16980353237) (lf 9002920912068589207564) (lf 16980353237) (lf 16980353237)) (node (lf 3211543) (lf 9003074066341757288518) (lf 3211543) (lf 3211543))) (node (node (lf 120958896832669) (lf 9371783744745506291740) (lf 120958896832669) (lf 120958896832669)) (node (lf 2105505) (lf 1318932) (lf 2105505) (lf 2105505)) (node (lf 66528037642313) (lf 127552879132686) (lf 66528037642313) (lf 66528037642313)) (lf 3342661)) (node (node (lf 101716168335525) (lf 9371765736944066543656) (lf 101716168335525) (lf 101716168335525)) (node (lf 130306155323595) (lf 1157560357721391178) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104664461493) (lf 16778215444) (lf 139104664461493) (lf 139104664461493)) (lf 3449251)) (node (node (lf 11879686313) (lf 9298122885732774887482) (lf 11879686313) (lf 11879686313)) (node (lf 16376365269) (lf 8707773004689676255240) (lf 16376365269) (lf 16376365269)) (node (lf 114852675792886373586534460) (lf 9002902910864219226148) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 954857684640038947)))) (node (node (node (node (lf 1188989886728962057) (lf 981886979388424227) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 16443220149) (lf 8855419052257054507084) (lf 16443220149) (lf 16443220149)) (node (lf 5973385241) (lf 78074720927756) (lf 5973385241) (lf 5973385241)) (node (lf 1056889) (lf 9224480012531250675748) (lf 1056889) (lf 1056889))) (node (node (lf 46732801187861) (lf 9150566928849641881624) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980091053) (lf 747674512614801420) (lf 16980091053) (lf 16980091053)) (node (lf 14966972575) (lf 1062927584632930318) (lf 14966972575) (lf 14966972575)) (node (lf 3195173) (lf 134153975529546) (lf 3195173) (lf 3195173))) (node (node (lf 270353) (lf 6862945487022662680606) (lf 270353) (lf 270353)) (node (lf 126458200178887) (lf 129753177489430) (lf 126458200178887) (lf 126458200178887)) (node (lf 8255266891) (lf 747687700647411732) (lf 8255266891) (lf 8255266891)) (lf 3293523)) (node (node (lf 1523884) (lf 7527172396562072010796) (lf 1523884) (lf 1523884)) (node (lf 113813078204559) (lf 1126029660020228204) (lf 113813078204559) (lf 113813078204559)) (node (lf 140204310323415) (lf 1125991174495322134) (lf 140204310323415) (lf 140204310323415)) (lf 3539327))) (node (node (node (lf 1155085) (lf 1135023662652096547) (lf 1155085) (lf 1155085)) (node (lf 3825655861) (lf 8855419056655101018196) (lf 3825655861) (lf 3825655861)) (node (lf 6376087627) (lf 76971317051404) (lf 6376087627) (lf 6376087627)) (node (lf 3326211) (lf 1098969576328806438) (lf 3326211) (lf 3326211))) (node (node (lf 84628054252200188107210760) (lf 9297870667660967264284) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819292335) (lf 747686058359308302) (lf 12819292335) (lf 12819292335)) (node (lf 1810641) (lf 8707601871202370748430) (lf 1810641) (lf 1810641)) (node (lf 3506477) (lf 1108019656671526994) (lf 3506477) (lf 3506477))) (node (node (lf 98967590600869) (lf 7379535385880762466334) (lf 98967590600869) (lf 98967590600869)) (node (lf 1044953874766045320) (lf 909818394999078950) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 139104396091565) (lf 1125991174495322132) (lf 139104396091565) (lf 139104396091565)) (lf 3309923)) (node (node (lf 15906218125) (lf 9371864822732938641460) (lf 15906218125) (lf 15906218125)) (node (lf 7583965201) (lf 909801896485748744) (lf 7583965201) (lf 7583965201)) (node (lf 9445854497302812360888) (lf 129749620506646) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 981868287690563608))) (node (node (node (lf 918828892453732493) (lf 6346391609265000529936) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16711622837) (lf 9372063014101892137072) (lf 16711622837) (lf 16711622837)) (node (lf 8389369947) (lf 9002758782482003574796) (lf 8389369947) (lf 8389369947)) (node (lf 3244303) (lf 9002920943954426413126) (lf 3244303) (lf 3244303))) (node (node (lf 1270046982769180682) (lf 7527091322972686172188) (lf 1270046982769180682) (lf 1270046982769180682)) (node (lf 1564849) (lf 111061479538708) (lf 1564849) (lf 1564849)) (node (lf 16443613413) (lf 8560199055398266290190) (lf 16443613413) (lf 16443613413)) (lf 3375425)) (node (node (lf 126456052383911) (lf 8043744273325080887326) (lf 126456052383911) (lf 126456052383911)) (node (lf 14631403723) (lf 13288874054) (lf 14631403723) (lf 14631403723)) (node (lf 1153054011328954544) (lf 127550328815636) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3539313)) (node (node (lf 3288719377) (lf 9372026953419035902006) (lf 3288719377) (lf 3288719377)) (node (lf 5973385299) (lf 8707601867903835865096) (lf 5973385299) (lf 5973385299)) (node (lf 139654890217690) (lf 7453232293481722200100) (lf 139654890217690) (lf 139654890217690)) (lf 900806791724818462))) (node (node (node (lf 9346855575561) (lf 8043483061248158040088) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094124061) (lf 909815644542287880) (lf 4094124061) (lf 4094124061)) (node (lf 16980353181) (lf 1062926485121810444) (lf 16980353181) (lf 16980353181)) (node (lf 3375385) (lf 135253218738246) (lf 3375385) (lf 3375385))) (node (node (lf 2080563215) (lf 8043699236229295472668) (lf 2080563215) (lf 2080563215)) (node (lf 178126521466952) (lf 134149076582420) (lf 178126521466952) (lf 178126521466952)) (node (lf 1621357445551554600) (lf 9003074035555431710734) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3293511)) (node (node (lf 101716168335497) (lf 7896107275837910876200) (lf 101716168335497) (lf 101716168335497)) (node (lf 130305886871693) (lf 141302814277714) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135043461982617780) (lf 891802890870751254) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 3162491)) (node (node (lf 16174686377) (lf 9298140900131284402234) (lf 16174686377) (lf 16174686377)) (node (lf 65427317907539) (lf 1044909887320637448) (lf 65427317907539) (lf 65427317907539)) (node (lf 9445872513900345131196) (lf 8707773020082839044132) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 1135001672419213347)))) (node (node (node (node (lf 110512261243017) (lf 981894675969933347) (lf 110512261243017) (lf 110512261243017)) (node (lf 1499191) (lf 9372026965513663807564) (lf 1499191) (lf 1499191)) (node (lf 14564384981) (lf 738667307118788620) (lf 14564384981) (lf 14564384981)) (node (lf 2105593) (lf 9002902911963730853926) (lf 2105593) (lf 2105593))) (node (node (lf 30238650343447) (lf 6198817663272125448220) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228341791) (lf 1157554856002420748) (lf 4228341791) (lf 4228341791)) (node (lf 761945) (lf 747675606019391502) (lf 761945) (lf 761945)) (node (lf 3326245) (lf 9224480033421971603530) (lf 3326245) (lf 3326245))) (node (node (lf 1319057) (lf 6862963501421172195358) (lf 1319057) (lf 1319057)) (node (lf 7047028807) (lf 141303753916438) (lf 7047028807) (lf 7047028807)) (node (lf 68726792478765) (lf 1044925280483049492) (lf 68726792478765) (lf 68726792478765)) (lf 3318163)) (node (node (lf 59926403915789) (lf 9150539918246993887276) (lf 59926403915789) (lf 59926403915789)) (node (lf 936862535504150670) (lf 17248993398) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1144050661371723990) (lf 1062958370958917654) (lf 1144050661371723990) (lf 1144050661371723990)) (lf 783705503086960656))) (node (node (node (lf 42334217805837) (lf 1144031961552699427) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825639465) (lf 9298276022413756923988) (lf 3825639465) (lf 3825639465)) (node (lf 8255135819) (lf 1098955282677153804) (lf 8255135819) (lf 8255135819)) (node (lf 3482023) (lf 129753513033766) (lf 3482023) (lf 3482023))) (node (node (lf 972878685320454280) (lf 9297915703657241051164) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 17114325167) (lf 88520216166414) (lf 17114325167) (lf 17114325167)) (node (lf 2105561) (lf 7453232281387094294542) (lf 2105561) (lf 2105561)) (node (lf 3440943) (lf 134156257230956) (lf 3440943) (lf 3440943))) (node (node (lf 125356406571173) (lf 7896044219945569435678) (lf 125356406571173) (lf 125356406571173)) (node (lf 58829979623499) (lf 1157552658723962918) (lf 58829979623499) (lf 58829979623499)) (node (lf 130307497500845) (lf 1062958370958917652) (lf 130307497500845) (lf 130307497500845)) (lf 3309929)) (node (node (lf 11142112670088899641358) (lf 9298239976024551850036) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14027448465) (lf 1098953083653881864) (lf 14027448465) (lf 14027448465)) (node (lf 2056315) (lf 1062977062656868374) (lf 2056315) (lf 2056315)) (lf 954848888546943004))) (node (node (node (lf 43433863553039) (lf 7822230214356251344912) (lf 43433863553039) (lf 43433863553039)) (node (lf 9150418326558640242840) (lf 88520082333708) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8389369933) (lf 8707754992490189996044) (lf 8389369933) (lf 8389369933)) (node (lf 3440913) (lf 1062958370959016006) (lf 3440913) (lf 3440913))) (node (node (lf 1286173) (lf 7379535384781250838556) (lf 1286173) (lf 1286173)) (node (lf 1548465) (lf 17247649812) (lf 1548465) (lf 1548465)) (node (lf 16577798375) (lf 9076707889463073259534) (lf 16577798375) (lf 16577798375)) (lf 3506497)) (node (node (lf 57727112241189) (lf 9371927861033094037534) (lf 57727112241189) (lf 57727112241189)) (node (lf 6241755211) (lf 1126008769299300422) (lf 6241755211) (lf 6241755211)) (node (lf 68727597867061) (lf 1062977062656868372) (lf 68727597867061) (lf 68727597867061)) (lf 3211639)) (node (node (lf 7583703085) (lf 9150485882748046737466) (lf 7583703085) (lf 7583703085)) (node (lf 64327135158293) (lf 7453376393276635529224) (lf 64327135158293) (lf 64327135158293)) (node (lf 139654822838458) (lf 91270471270436) (lf 139654822838458) (lf 139654822838458)) (lf 963857187447529502))) (node (node (node (lf 82208726765350394861289480) (lf 8043492068447412797464) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 8389107765) (lf 10805641224) (lf 8389107765) (lf 8389107765)) (node (lf 6376087583) (lf 1125976880844521484) (lf 6376087583) (lf 6376087583)) (node (lf 3490073) (lf 13556662346) (lf 3490073) (lf 3490073))) (node (node (lf 6375596047) (lf 8043735265026314502172) (lf 6375596047) (lf 6375596047)) (node (lf 1630279) (lf 141304022384660) (lf 1630279) (lf 1630279)) (node (lf 128108608430249) (lf 137448483930126) (lf 128108608430249) (lf 128108608430249)) (lf 3244363)) (node (node (lf 101716168319113) (lf 9298113868637915480104) (lf 101716168319113) (lf 101716168319113)) (node (lf 1062963875027697804) (lf 141303619682386) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 69827109511255) (lf 1062939679260966934) (lf 69827109511255) (lf 69827109511255)) (lf 3375485)) (node (node (lf 1532085) (lf 9372062984415078187066) (lf 1532085) (lf 1532085)) (node (lf 65426781003799) (lf 1107960283043348488) (lf 65426781003799) (lf 65426781003799)) (node (lf 14093889002893577470014) (lf 1044925280483426340) (lf 14093889002893577470014) (lf 14093889002893577470014)) (lf 1135002771930857507))))) (node (node (node (node (node (lf 17314365450) (lf 1135006070465789987) (lf 17314365450) (lf 17314365450)) (node (lf 64324987297813) (lf 9150548940839411433544) (lf 64324987297813) (lf 64324987297813)) (node (lf 135254427492550) (lf 639588114377064460) (lf 135254427492550) (lf 135254427492550)) (node (lf 1153061709118619838) (lf 1125990074984054820) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 6493974569610265067656) (lf 9371765728147973521432) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12685107373) (lf 725157614727577612) (lf 12685107373) (lf 12685107373)) (node (lf 14967070927) (lf 78066802130958) (lf 14967070927) (lf 14967070927)) (node (lf 3293467) (lf 127556905664586) (lf 3293467) (lf 3293467))) (node (node (lf 122056529404046) (lf 9298140883638609985564) (lf 122056529404046) (lf 122056529404046)) (node (lf 179226167328839) (lf 108856349040662) (lf 179226167328839) (lf 179226167328839)) (node (lf 136904835670185) (lf 5503107092) (lf 136904835670185) (lf 136904835670185)) (lf 3457357)) (node (node (lf 8560118009301034123428) (lf 9371927866530652176424) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 52232104534087) (lf 1157554862176436328) (lf 52232104534087) (lf 52232104534087)) (node (lf 1684412239320891446) (lf 891803990382395414) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 3506557))) (node (node (node (lf 900812294652559497) (lf 1135019264605519907) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12416639143) (lf 8855401038958056620110) (lf 12416639143) (lf 12416639143)) (node (lf 14564368537) (lf 1044912086343385100) (lf 14564368537) (lf 14564368537)) (node (lf 3219847) (lf 111061815083046) (lf 3219847) (lf 3219847))) (node (node (lf 1252047979033067543) (lf 7379409283991684235292) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4228243487) (lf 1125988426924900364) (lf 4228243487) (lf 4228243487)) (node (lf 106390194915959185433296928) (lf 1098956382188781582) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3326247) (lf 1126027458379579474) (lf 3326247) (lf 3326247))) (node (node (lf 1315075283132653602) (lf 6862999530218191224862) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 128106595147913) (lf 1044925284308811812) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792233005) (lf 891803990382395412) (lf 68726792233005) (lf 68726792233005)) (lf 3490145)) (node (node (lf 11879686309) (lf 9372026947921477763116) (lf 11879686309) (lf 11879686309)) (node (lf 7583965263) (lf 630578715964833800) (lf 7583965263) (lf 7583965263)) (node (lf 2039929) (lf 1044946171204288534) (lf 2039929) (lf 2039929)) (lf 1134986279256350736))) (node (node (node (lf 112711552868493) (lf 1135039055815114787) (lf 112711552868493) (lf 112711552868493)) (node (lf 8120639513) (lf 9150666042126304673878) (lf 8120639513) (lf 8120639513)) (node (lf 137453853442267) (lf 738667310205927436) (lf 137453853442267) (lf 137453853442267)) (node (lf 3293449) (lf 137450094542886) (lf 3293449) (lf 3293449))) (node (node (lf 3959660555) (lf 9371720694350722990108) (lf 3959660555) (lf 3959660555)) (node (lf 499769) (lf 17248141326) (lf 499769) (lf 499769)) (node (lf 876579) (lf 891790797048430606) (lf 876579) (lf 876579)) (lf 3359031)) (node (node (lf 1324087980348203042) (lf 9371783745845017919518) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 12175328519692063703115) (lf 1107976778603741222) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1135039063399170220) (lf 111056177938452) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3285391)) (node (node (lf 12819226791) (lf 9371846809433940754486) (lf 12819226791) (lf 12819226791)) (node (lf 14027399313) (lf 1044909887320145928) (lf 14027399313) (lf 14027399313)) (node (lf 68727732002875) (lf 1099008059235991574) (lf 68727732002875) (lf 68727732002875)) (lf 1134992876326117404))) (node (node (node (lf 113811198828687) (lf 8043681215233716191248) (lf 113811198828687) (lf 113811198828687)) (node (lf 16845873339) (lf 725157614459142152) (lf 16845873339) (lf 16845873339)) (node (lf 16980353243) (lf 8560199054298754662412) (lf 16980353243) (lf 16980353243)) (node (lf 3277077) (lf 127556637229126) (lf 3277077) (lf 3277077))) (node (node (lf 6241361933) (lf 8855274910680699322396) (lf 6241361933) (lf 6241361933)) (node (lf 2105529) (lf 129753177489428) (lf 2105529) (lf 2105529)) (node (lf 15503777959) (lf 1107963581578231822) (lf 15503777959) (lf 15503777959)) (lf 3227973)) (node (node (lf 89464347790445215167578120) (lf 9371729708147047514152) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 7315628109) (lf 13557309514) (lf 7315628109) (lf 7315628109)) (node (lf 139104933028021) (lf 1099008059235991572) (lf 139104933028021) (lf 139104933028021)) (lf 3375481)) (node (node (lf 11879702697) (lf 9150539925943575281722) (lf 11879702697) (lf 11879702697)) (node (lf 14765719765) (lf 9076689871766028861448) (lf 14765719765) (lf 14765719765)) (node (lf 114852675792889672658419772) (lf 8560181053094384680996) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 963862685005709347)))) (node (node (node (node (lf 40134926016521) (lf 981884780365135907) (lf 40134926016521) (lf 40134926016521)) (node (lf 12416622757) (lf 9372062992111659581512) (lf 12416622757) (lf 12416622757)) (node (lf 8120901719) (lf 639588118403596300) (lf 8120901719) (lf 8120901719)) (node (lf 2105473) (lf 135250937036836) (lf 2105473) (lf 2105473))) (node (node (lf 29139004497941) (lf 9371864807339775852568) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685058205) (lf 1157515273583230988) (lf 12685058205) (lf 12685058205)) (node (lf 17114587351) (lf 909805195020632078) (lf 17114587351) (lf 17114587351)) (node (lf 3490077) (lf 129755928952906) (lf 3490077) (lf 3490077))) (node (node (lf 270367) (lf 9298275991627431346204) (lf 270367) (lf 270367)) (node (lf 117661570236615) (lf 10805198870) (lf 117661570236615) (lf 117661570236615)) (node (lf 9150666052578913616040) (lf 134148203397140) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3195219)) (node (node (lf 12483674284) (lf 9372080988917983051816) (lf 12483674284) (lf 12483674284)) (node (lf 114912858300615) (lf 1157562558757945448) (lf 114912858300615) (lf 114912858300615)) (node (lf 140204444672183) (lf 11140382742) (lf 140204444672183) (lf 140204444672183)) (lf 3408255))) (node (node (node (lf 122891) (lf 963886874261880867) (lf 122891) (lf 122891)) (node (lf 16577388711) (lf 9150548947436481200212) (lf 16577388711) (lf 16577388711)) (node (lf 9150562459341049888920) (lf 738667307118805004) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3285391) (lf 1044926379995054118) (lf 3285391) (lf 3285391))) (node (node (lf 48929945346069) (lf 8043492070646436053020) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819325103) (lf 738668406630522894) (lf 12819325103) (lf 12819325103)) (node (lf 2105567) (lf 7453223274187839537166) (lf 2105567) (lf 2105567)) (node (lf 3522857) (lf 16375513170) (lf 3522857) (lf 3522857))) (node (node (lf 125905692598437) (lf 7379517371482252951582) (lf 125905692598437) (lf 125905692598437)) (node (lf 1044949476249747592) (lf 1157559255659610148) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104396091621) (lf 11140382740) (lf 139104396091621) (lf 139104396091621)) (lf 3195235)) (node (node (lf 11611185293) (lf 7822239241346715402292) (lf 11611185293) (lf 11611185293)) (node (lf 5436448785) (lf 74768267247624) (lf 5436448785) (lf 5436448785)) (node (lf 113643749955257345633878072) (lf 1107996566926999574) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 918817891967852568))) (node (node (node (lf 112161729937549) (lf 6862891436130552741904) (lf 112161729937549) (lf 112161729937549)) (node (lf 16711622839) (lf 9298276025712291807322) (lf 16711622839) (lf 16711622839)) (node (lf 1810525) (lf 747674509460684812) (lf 1810525) (lf 1810525)) (node (lf 3293453) (lf 8560199086184591867974) (lf 3293453) (lf 3293453))) (node (node (lf 6107160587) (lf 6862999529118679597084) (lf 6107160587) (lf 6107160587)) (node (lf 96718788214909369626001440) (lf 91270269943828) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 15906709733) (lf 9002902898769591320590) (lf 15906709733) (lf 15906709733)) (lf 3359035)) (node (node (lf 127005875364007) (lf 9371864810638310735902) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175328519692063694858) (lf 1157552660871446598) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 111225898279994892218925104) (lf 1098989367538040852) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3457393)) (node (node (lf 1450033) (lf 9371900852629469298742) (lf 1450033) (lf 1450033)) (node (lf 185823505580115) (lf 7453223270889304653832) (lf 185823505580115) (lf 185823505580115)) (node (lf 13946297033705294348346) (lf 16778215446) (lf 13946297033705294348346) (lf 13946297033705294348346)) (lf 783713199668355102))) (node (node (node (lf 927837191354318991) (lf 6198808653873847435288) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1548349) (lf 1157516372826439688) (lf 1548349) (lf 1548349)) (node (lf 14832803997) (lf 9076707888363561631756) (lf 14832803997) (lf 14832803997)) (node (lf 3277079) (lf 9076861042636729712710) (lf 3277079) (lf 3277079))) (node (node (lf 990895282853224588) (lf 8043681221830785957916) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 9445588753034933305504) (lf 2105364) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 66528037642281) (lf 9003056021156922195982) (lf 66528037642281) (lf 66528037642281)) (lf 3162439)) (node (node (lf 92919941079177) (lf 8043618178033072422952) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724082829) (lf 1126010968322555978) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104664330421) (lf 1126034055449444372) (lf 139104664330421) (lf 139104664330421)) (lf 3473785)) (node (node (lf 11879686289) (lf 9371909862027747311674) (lf 11879686289) (lf 11879686289)) (node (lf 134155184308437) (lf 111059801817096) (lf 134155184308437) (lf 134155184308437)) (node (lf 139105067245805) (lf 9076689887159191650340) (lf 139105067245805) (lf 139105067245805)) (lf 963864884028997667)))) (node (node (node (node (lf 92919001391241) (lf 1135009369000722467) (lf 92919001391241) (lf 92919001391241)) (node (lf 16443154597) (lf 9298140910026889052236) (lf 16443154597) (lf 16443154597)) (node (lf 8120901705) (lf 9002650696090946486284) (lf 8120901705) (lf 8120901705)) (node (lf 1056881) (lf 891803991187963942) (lf 1056881) (lf 1056881))) (node (node (lf 1243039678521868309) (lf 9298239960631389061144) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 16980091037) (lf 891801246301208588) (lf 16980091037) (lf 16980091037)) (node (lf 17114587295) (lf 9529622542) (lf 17114587295) (lf 17114587295)) (node (lf 3227941) (lf 135253487173706) (lf 3227941) (lf 3227941))) (node (node (lf 1319071) (lf 7379454321087469649950) (lf 1319071) (lf 1319071)) (node (lf 1646665) (lf 1318934) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 891802890870751252) (lf 1941613) (lf 1941613)) (lf 3342675)) (node (node (lf 1523886) (lf 8043699245025388494892) (lf 1523886) (lf 1523886)) (node (lf 122609439694991) (lf 16375881844) (lf 122609439694991) (lf 122609439694991)) (node (lf 140204310323383) (lf 909835981346619414) (lf 140204310323383) (lf 140204310323383)) (lf 702640709056036880))) (node (node (node (lf 24740957921293) (lf 1144030862041055267) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825655849) (lf 9150566961834990714964) (lf 3825655849) (lf 3825655849)) (node (lf 67626072694859) (lf 1044912086343401484) (lf 67626072694859) (lf 67626072694859)) (node (lf 3350935) (lf 1107976775717765158) (lf 3350935) (lf 3350935))) (node (node (lf 84628054252200188107194376) (lf 9371657643955939688476) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819292319) (lf 747675612126429198) (lf 12819292319) (lf 12819292319)) (node (lf 2105565) (lf 90169483231246) (lf 2105565) (lf 2105565)) (node (lf 3522861) (lf 129757942218856) (lf 3522861) (lf 3522861))) (node (node (lf 1026919682631073957) (lf 7527109338470707314718) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1663051) (lf 91270270304294) (lf 1663051) (lf 1663051)) (node (lf 132507057627309) (lf 909835981346619412) (lf 132507057627309) (lf 132507057627309)) (lf 3342691)) (node (node (lf 130303739076749) (lf 8855392017465150701620) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448525) (lf 74772293779464) (lf 14027448525) (lf 14027448525)) (node (lf 9445854497302812229816) (lf 671766) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 711654505380560924))) (node (node (node (lf 1171471) (lf 6862900443329807499280) (lf 1171471) (lf 1171471)) (node (lf 12416524441) (lf 9372081028500401651824) (lf 12416524441) (lf 12416524441)) (node (lf 6241869853) (lf 9224119711366920847372) (lf 6241869853) (lf 6241869853)) (node (lf 3326223) (lf 9076707920249398837318) (lf 3326223) (lf 3326223))) (node (node (lf 1270064574955225098) (lf 7896026204447548293148) (lf 1270064574955225098) (lf 1270064574955225098)) (node (lf 1564833) (lf 5503197204) (lf 1564833) (lf 1564833)) (node (lf 15906676901) (lf 8707773007988211138574) (lf 15906676901) (lf 15906676901)) (lf 3408193)) (node (node (lf 126456052433063) (lf 8855419026968287068190) (lf 126456052433063) (lf 126456052433063)) (node (lf 14631420107) (lf 17248600134) (lf 14631420107) (lf 14631420107)) (node (lf 9445818463007429755056) (lf 129749620506644) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3178869)) (node (node (lf 7583703087) (lf 9372062982216054931510) (lf 7583703087) (lf 7583703087)) (node (lf 6241820755) (lf 90169080578056) (lf 6241820755) (lf 6241820755)) (node (lf 139654890217658) (lf 747687703600218148) (lf 139654890217658) (lf 139654890217658)) (lf 918821190502735902))) (node (node (node (lf 26939175854093) (lf 6198817661073102192664) (lf 26939175854093) (lf 26939175854093)) (node (lf 8389107771) (lf 88519813513224) (lf 8389107771) (lf 8389107771)) (node (lf 1826911) (lf 9395912716) (lf 1826911) (lf 1826911)) (node (lf 3408153) (lf 137452242026566) (lf 3408153) (lf 3408153))) (node (node (lf 4228112407) (lf 9371864809538799108124) (lf 4228112407) (lf 4228112407)) (node (lf 21743894600) (lf 141303619682324) (lf 21743894600) (lf 21743894600)) (node (lf 1621361843598065704) (lf 9076861011850404134926) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3342663)) (node (node (lf 128105521160359) (lf 9298077839840896450600) (lf 128105521160359) (lf 128105521160359)) (node (lf 130306960629901) (lf 1318994) (lf 130306960629901) (lf 130306960629901)) (node (lf 1117027413064843444) (lf 909817289648668694) (lf 1117027413064843444) (lf 1117027413064843444)) (lf 3187075)) (node (node (lf 16174686353) (lf 9371927876426256826426) (lf 16174686353) (lf 16174686353)) (node (lf 52232641470487) (lf 1062924286098554888) (lf 52232641470487) (lf 52232641470487)) (node (lf 9445872513900345000124) (lf 111061680865316) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 927837185984806947)))) (node (node (node (node (lf 92369178460297) (lf 1117002666804314147) (lf 92369178460297) (lf 92369178460297)) (node (lf 65424767508503) (lf 9298276018015710412876) (lf 65424767508503) (lf 65424767508503)) (node (lf 14564384969) (lf 747674506507747340) (lf 14564384969) (lf 14564384969)) (node (lf 2105585) (lf 9076689888258703278118) (lf 2105585) (lf 2105585))) (node (node (lf 47830836387863) (lf 6346391615862070296604) (lf 47830836387863) (lf 47830836387863)) (node (lf 8523341883) (lf 10805673996) (lf 8523341883) (lf 8523341883)) (node (lf 761937) (lf 909805195020648462) (lf 761937) (lf 761937)) (node (lf 3162407) (lf 1062977062656868434) (lf 3162407) (lf 3162407))) (node (node (lf 303139) (lf 7527046288075924013086) (lf 303139) (lf 303139)) (node (lf 4899528713) (lf 137449758998550) (lf 4899528713) (lf 4899528713)) (node (lf 59930564993069) (lf 1062939679260966932) (lf 59930564993069) (lf 59930564993069)) (lf 3375457)) (node (node (lf 11068316686594672459788) (lf 8855419034664868462636) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 999913480378728590) (lf 16778535034) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1144050661371723958) (lf 13288128534) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 927820693310300176))) (node (node (node (lf 9887652997286160605194) (lf 1080983764853276707) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 3825639449) (lf 9372062998708729348180) (lf 3825639449) (lf 3825639449)) (node (lf 138003542139083) (lf 1107962482066112524) (lf 138003542139083) (lf 138003542139083)) (node (lf 3514795) (lf 9003074048749571244070) (lf 3514795) (lf 3514795))) (node (node (lf 972878685320454280) (lf 9371702679952213475356) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 17114325151) (lf 1044923633766301710) (lf 17114325151) (lf 17114325151)) (node (lf 1777825) (lf 747675608972312590) (lf 1777825) (lf 1777825)) (node (lf 3457327) (lf 135255768875116) (lf 3457327) (lf 3457327))) (node (node (lf 1368103) (lf 8043618172535514284062) (lf 1368103) (lf 1368103)) (node (lf 50032947060747) (lf 1157554857747251238) (lf 50032947060747) (lf 50032947060747)) (node (lf 139104127393965) (lf 13288128532) (lf 139104127393965) (lf 139104127393965)) (lf 3342697)) (node (node (lf 1360121175547961382) (lf 9372026952319524274228) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 14027432137) (lf 1125974681820758024) (lf 14027432137) (lf 14027432137)) (node (lf 69827377979499) (lf 15570108438) (lf 69827377979499) (lf 69827377979499)) (lf 963856087935901724))) (node (node (node (lf 43433863667727) (lf 9371765723749927010320) (lf 43433863667727) (lf 43433863667727)) (node (lf 1531963) (lf 10805583892) (lf 1531963) (lf 1531963)) (node (lf 6241755165) (lf 108861046964236) (lf 6241755165) (lf 6241755165)) (node (lf 3457297) (lf 13288226886) (lf 3457297) (lf 3457297))) (node (node (lf 1946329101) (lf 7527109337371195686940) (lf 1946329101) (lf 1946329101)) (node (lf 1548449) (lf 127550328414228) (lf 1548449) (lf 1548449)) (node (lf 15638257863) (lf 1044913185855520782) (lf 15638257863) (lf 15638257863)) (lf 3522881)) (node (node (lf 57727112241161) (lf 9372026940224896368670) (lf 57727112241161) (lf 57727112241161)) (node (lf 7315497035) (lf 111061479604298) (lf 7315497035) (lf 7315497035)) (node (lf 68727329169461) (lf 15570108436) (lf 68727329169461) (lf 68727329169461)) (lf 3252619)) (node (node (lf 3288670225) (lf 8043699252721969889338) (lf 3288670225) (lf 3288670225)) (node (lf 7852466261) (lf 891787498513547272) (lf 7852466261) (lf 7852466261)) (node (lf 2072701) (lf 9002758795676143108132) (lf 2072701) (lf 2072701)) (lf 981871586225446942))) (node (node (node (lf 82209907429036952849072140) (lf 7379454317788934766616) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094009373) (lf 1098966828892192776) (lf 4094009373) (lf 4094009373)) (node (lf 8523604055) (lf 127552744914956) (lf 8523604055) (lf 8523604055)) (node (lf 3522841) (lf 1098989367538106442) (lf 3522841) (lf 3522841))) (node (node (lf 6375858207) (lf 9298113862040845713436) (lf 6375858207) (lf 6375858207)) (node (lf 1468220762757857351) (lf 90170758299670) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 128108474212521) (lf 90162369576980) (lf 128108474212521) (lf 128108474212521)) (lf 3260747)) (node (node (lf 128105521160357) (lf 8855401018067335692328) (lf 128105521160357) (lf 128105521160357)) (node (lf 1062970472097464460) (lf 135250735710290) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69827109511223) (lf 11006148630) (lf 69827109511223) (lf 69827109511223)) (lf 3391869)) (node (node (lf 1532087) (lf 8855355999663247949896) (lf 1532087) (lf 1532087)) (node (lf 65426780905495) (lf 1125974681821265928) (lf 65426780905495) (lf 65426780905495)) (node (lf 115457138711704186634616894) (lf 1062939679261343780) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 954862082686615587))))) (node (node (node (node (node (lf 1122313) (lf 918834384642424867) (lf 1122313) (lf 1122313)) (node (lf 11363464596172608667668) (lf 9150566955237920948296) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1108007568621101254) (lf 6051171644292049518604) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 9445881521099733975230) (lf 127554355527716) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 7674638256168252850316) (lf 8043618169236979400728) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685107357) (lf 88520081440780) (lf 12685107357) (lf 12685107357)) (node (lf 17114587355) (lf 738668406630416398) (lf 17114587355) (lf 17114587355)) (node (lf 3391773) (lf 9003056054142271029322) (lf 3391773) (lf 3391773))) (node (node (lf 122058542678175) (lf 9371927859933582409756) (lf 122058542678175) (lf 122058542678175)) (node (lf 118211393167559) (lf 108862456250390) (lf 118211393167559) (lf 118211393167559)) (node (lf 9150666052579048063176) (lf 127550328324116) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3490125)) (node (node (lf 8560118009301034123400) (lf 9298239969427482083368) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 43435743043599) (lf 15570575464) (lf 43435743043599) (lf 43435743043599)) (node (lf 1684415537855774774) (lf 909818389160312854) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 3539325))) (node (node (node (lf 1006739467) (lf 1144026463994478627) (lf 1006739467) (lf 1006739467)) (node (lf 16577405111) (lf 9150548944137946316878) (lf 16577405111) (lf 16577405111)) (node (lf 16711885001) (lf 9395404812) (lf 16711885001) (lf 16711885001)) (node (lf 3227907) (lf 9002920926362240368678) (lf 3227907) (lf 3227907))) (node (node (lf 1252047979033116695) (lf 7526983236581629083676) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8523341871) (lf 1157562552583929868) (lf 8523341871) (lf 8523341871)) (node (lf 1827037) (lf 1125977980355657742) (lf 1827037) (lf 1827037)) (node (lf 3375401) (lf 15838576722) (lf 3375401) (lf 3375401))) (node (node (lf 1315079681179164706) (lf 7822230222052832739358) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 128107668906121) (lf 1157554857613033508) (lf 128107668906121) (lf 128107668906121)) (node (lf 13429788193594314407980) (lf 909818389160312852) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3514795)) (node (node (lf 11879686285) (lf 9372080991117006307372) (lf 11879686285) (lf 11879686285)) (node (lf 5436465169) (lf 630578720125583368) (lf 5436465169) (lf 5436465169)) (node (lf 66528440393833) (lf 1062960569982205974) (lf 66528440393833) (lf 66528440393833)) (lf 702645107102547992))) (node (node (node (lf 112711552966797) (lf 1144050653250650147) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416639157) (lf 9298276023513268551766) (lf 12416639157) (lf 12416639157)) (node (lf 1126021967399051466) (lf 90169349013516) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3326217) (lf 9224471006431507546150) (lf 3326217) (lf 3326217))) (node (node (lf 6107144203) (lf 6862972507520915324956) (lf 6107144203) (lf 6107144203)) (node (lf 499761) (lf 1098966829294845966) (lf 499761) (lf 499761)) (node (lf 23757406242) (lf 8560181040999756775438) (lf 23757406242) (lf 23757406242)) (lf 3408183)) (node (node (lf 100617059377319) (lf 7896107270340352737310) (lf 100617059377319) (lf 100617059377319)) (node (lf 12175256455500821782538) (lf 1157562554328760358) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1135037413527748780) (lf 1044946171204288532) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3375473)) (node (node (lf 11745419407) (lf 9371864823832450269238) (lf 11745419407) (lf 11745419407)) (node (lf 16174948497) (lf 1062924286098063368) (lf 16174948497) (lf 16174948497)) (node (lf 68727731871803) (lf 1108015258624950294) (lf 68727731871803) (lf 68727731871803)) (lf 1144000075715076124))) (node (node (node (lf 95668115996815) (lf 9371864802941729341456) (lf 95668115996815) (lf 95668115996815)) (node (lf 1564859) (lf 88519813005320) (lf 1564859) (lf 1564859)) (node (lf 14832853149) (lf 8707773006888699510796) (lf 14832853149) (lf 14832853149)) (node (lf 3293461) (lf 9003056051943247773766) (lf 3293461) (lf 3293461))) (node (node (lf 85837127663781805736230924) (lf 9150422815860589019164) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1450145) (lf 129751030005780) (lf 1450145) (lf 1450145)) (node (lf 1108013067185733798) (lf 1125977980356149262) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3260741)) (node (node (lf 89464347826477860678565896) (lf 8043591156435308150824) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 7315496973) (lf 17248632906) (lf 7315496973) (lf 7315496973)) (node (lf 136905641074869) (lf 16375513108) (lf 136905641074869) (lf 136905641074869)) (lf 3408249)) (node (node (lf 11879702673) (lf 9298113878533520130106) (lf 11879702673) (lf 11879702673)) (node (lf 134155184308437) (lf 909801897023062024) (lf 134155184308437) (lf 134155184308437)) (node (lf 114852675792889672658288700) (lf 8707755005684329529380) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 981877083783626787)))) (node (node (node (node (lf 40134926082057) (lf 1116992771199516707) (lf 40134926082057) (lf 40134926082057)) (node (lf 16443187381) (lf 9372081006510169096264) (lf 16443187381) (lf 16443187381)) (node (lf 5973401625) (lf 8559928838321111941132) (lf 5973401625) (lf 5973401625)) (node (lf 1056895) (lf 137449960325156) (lf 1056895) (lf 1056895))) (node (node (lf 46731190542357) (lf 7896161310237346398232) (lf 46731190542357) (lf 46731190542357)) (node (lf 16980091061) (lf 747674506507853836) (lf 16980091061) (lf 16980091061)) (node (lf 14967038111) (lf 78070828662798) (lf 14967038111) (lf 14967038111)) (node (lf 3359007) (lf 9003074068540780544074) (lf 3359007) (lf 3359007))) (node (node (lf 270365) (lf 9372062967922403770396) (lf 270365) (lf 270365)) (node (lf 126457663258823) (lf 17247649814) (lf 126457663258823) (lf 126457663258823)) (node (lf 8255283307) (lf 135247849242644) (lf 8255283307) (lf 8255283307)) (lf 3227987)) (node (node (lf 12483674284) (lf 9371765739143089799212) (lf 12483674284) (lf 12483674284)) (node (lf 114912858300559) (lf 17248911468) (lf 114912858300559) (lf 114912858300559)) (node (lf 136905775440055) (lf 1098969576328445974) (lf 136905775440055) (lf 136905775440055)) (lf 3473791))) (node (node (node (lf 5033287691) (lf 981901273039798307) (lf 5033287691) (lf 5033287691)) (node (lf 1107989974287311014) (lf 9298122900026426048596) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1794139) (lf 891789696731103244) (lf 1794139) (lf 1794139)) (node (lf 3293443) (lf 1062940778772971558) (lf 3293443) (lf 3293443))) (node (node (lf 84626873552489231146975240) (lf 8855148809891132719132) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12819325087) (lf 738678859104550926) (lf 12819325087) (lf 12819325087)) (node (lf 1826977) (lf 738668409717555214) (lf 1826977) (lf 1826977)) (node (lf 3391789) (lf 16509747282) (lf 3391789) (lf 3391789))) (node (node (lf 125906229469349) (lf 8043600158137004769310) (lf 125906229469349) (lf 125906229469349)) (node (lf 1044953874296258696) (lf 1157560355171254308) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132507057823917) (lf 1098969576328445972) (lf 132507057823917) (lf 132507057823917)) (lf 3228003)) (node (node (lf 15906218149) (lf 8043618184630142189620) (lf 15906218149) (lf 15906218149)) (node (lf 7583965257) (lf 738665108095533064) (lf 7583965257) (lf 7583965257)) (node (lf 136905775554793) (lf 1126010965704917014) (lf 136905775554793) (lf 136905775554793)) (lf 954846689523687448))) (node (node (node (lf 918828892453732493) (lf 8043483056850111528976) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416622761) (lf 9372063002007264231514) (lf 12416622761) (lf 12416622761)) (node (lf 6241869909) (lf 8707610877302113878028) (lf 6241869909) (lf 6241869909)) (node (lf 3326221) (lf 8707773038774536716358) (lf 3326221) (lf 3326221))) (node (node (lf 6107389983) (lf 8043591149838238384156) (lf 6107389983) (lf 6107389983)) (node (lf 1564861) (lf 141298384551956) (lf 1564861) (lf 1564861)) (node (lf 16443580645) (lf 9076689875064563744782) (lf 16443580645) (lf 16443580645)) (lf 3391803)) (node (node (lf 100067236446375) (lf 7896161313535881281566) (lf 100067236446375) (lf 100067236446375)) (node (lf 120410416455883) (lf 1062958374515998790) (lf 120410416455883) (lf 120410416455883)) (node (lf 1153054011597586640) (lf 1107996566926999572) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3482023)) (node (node (lf 3288719405) (lf 8043744286519220420662) (lf 3288719405) (lf 3288719405)) (node (lf 185823505596499) (lf 738665111182671880) (lf 185823505596499) (lf 185823505596499)) (node (lf 139105067032763) (lf 1108019656671526934) (lf 139105067032763) (lf 139105067032763)) (lf 819741997224189982))) (node (node (node (lf 113261375897743) (lf 6862891440528599253016) (lf 113261375897743) (lf 113261375897743)) (node (lf 4094124085) (lf 891801246032773128) (lf 4094124085) (lf 4094124085)) (node (lf 16980353229) (lf 9224281840953506480140) (lf 16980353229) (lf 16980353229)) (node (lf 3293463) (lf 9224434995226674561094) (lf 3293463) (lf 3293463))) (node (node (lf 990895282853224588) (lf 9371846795140289593372) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 5704884297) (lf 134148203487252) (lf 5704884297) (lf 5704884297)) (node (lf 62129453998121) (lf 9224416950041839468558) (lf 62129453998121) (lf 62129453998121)) (lf 3211591)) (node (node (lf 128104447402149) (lf 9297996775047603634216) (lf 128104447402149) (lf 128104447402149)) (node (lf 130306960629963) (lf 1157562556744679498) (lf 130306960629963) (lf 130306960629963)) (node (lf 1135043461982748884) (lf 1126035154961088532) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 3506553)) (node (node (lf 16174686381) (lf 8855419042361449857082) (lf 16174686381) (lf 16174686381)) (node (lf 1761367) (lf 9002920909869565952008) (lf 1761367) (lf 1761367)) (node (lf 139105067245757) (lf 909817290185850916) (lf 139105067245757) (lf 139105067245757)) (lf 981879282806915107)))) (node (node (node (node (lf 110511187435657) (lf 1144016568389681187) (lf 110511187435657) (lf 110511187435657)) (node (lf 134702591025317) (lf 9150666036628746534988) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973286937) (lf 9076437672385918910476) (lf 5973286937) (lf 5973286937)) (node (lf 2105599) (lf 8707755006783841157158) (lf 2105599) (lf 2105599))) (node (node (lf 1243039680132481045) (lf 9372026936926361485336) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 4228341815) (lf 1044923633632083980) (lf 4228341815) (lf 4228341815)) (node (lf 778333) (lf 1098956382188765198) (lf 778333) (lf 778333)) (node (lf 3260709) (lf 137452510462026) (lf 3260709) (lf 3260709))) (node (node (lf 1319069) (lf 7822176178857304195102) (lf 1319069) (lf 1319069)) (node (lf 5436416071) (lf 2105366) (lf 5436416071) (lf 5436416071)) (node (lf 68727060930667) (lf 909817289648668692) (lf 68727060930667) (lf 68727060930667)) (lf 3391829)) (node (node (lf 1417261) (lf 9150503889449974857772) (lf 1417261) (lf 1417261)) (node (lf 999913480378728646) (lf 17248977012) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 140204310192311) (lf 108857154650134) (lf 140204310192311) (lf 140204310192311)) (lf 711647908310794256))) (node (node (node (lf 42333143965709) (lf 981902372551442467) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825655833) (lf 9150666041026793046100) (lf 3825655833) (lf 3825655833)) (node (lf 6107586635) (lf 1062926485121318924) (lf 6107586635) (lf 6107586635)) (node (lf 3416479) (lf 1125991174495682598) (lf 3416479) (lf 3416479))) (node (node (lf 101165808427144) (lf 6862945485923151052828) (lf 101165808427144) (lf 101165808427144)) (node (lf 17114325175) (lf 891801246435426318) (lf 17114325175) (lf 17114325175)) (node (lf 1810593) (lf 9002749776382260445198) (lf 1810593) (lf 1810593)) (node (lf 3359023) (lf 135255500439656) (lf 3359023) (lf 3359023))) (node (node (lf 125355869667493) (lf 7600896314765679738910) (lf 125355869667493) (lf 125355869667493)) (node (lf 50033081294923) (lf 141298384912422) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104127590605) (lf 108857154650132) (lf 139104127590605) (lf 139104127590605)) (lf 3178857)) (node (node (lf 8707709976289488437388) (lf 8855419039062914973748) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448521) (lf 1044909887320129544) (lf 14027448521) (lf 14027448521)) (node (lf 9445854497302006923448) (lf 134148203888662) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 819740897712562204))) (node (node (node (lf 25840603766799) (lf 7526983229984559317008) (lf 25840603766799) (lf 25840603766799)) (node (lf 16711622825) (lf 9372081032898448162936) (lf 16711622825) (lf 16711622825)) (node (lf 8389369941) (lf 7453376395475658784780) (lf 8389369941) (lf 8389369941)) (node (lf 3375377) (lf 9224281872839343685702) (lf 3375377) (lf 3375377))) (node (node (lf 1270064576834273290) (lf 8043600157037493141532) (lf 1270064576834273290) (lf 1270064576834273290)) (node (lf 2105535) (lf 10805198868) (lf 2105535) (lf 2105535)) (node (lf 16443547813) (lf 111060204470286) (lf 16443547813) (lf 16443547813)) (lf 3440961)) (node (node (lf 1384489) (lf 9150566932148176764958) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 1107994370789785670) (lf 1679437) (lf 1679437)) (node (lf 2007157) (lf 671764) (lf 2007157) (lf 2007157)) (lf 3277173)) (node (node (lf 3288703017) (lf 9372080996614564446262) (lf 3288703017) (lf 3288703017)) (node (lf 7852433491) (lf 7453232278088559411208) (lf 7852433491) (lf 7852433491)) (node (lf 1144052860663316666) (lf 8560036937906308562980) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 927828389891694622))) (node (node (node (lf 44531361882121) (lf 6862900447727854010392) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094074925) (lf 1157552656710696968) (lf 4094074925) (lf 4094074925)) (node (lf 6376087639) (lf 1098955282677645324) (lf 6376087639) (lf 6376087639)) (node (lf 3424537) (lf 1044946171204354122) (lf 3424537) (lf 3424537))) (node (node (lf 6375596055) (lf 8043708243428550230044) (lf 6375596055) (lf 6375596055)) (node (lf 21743960136) (lf 141303753916436) (lf 21743960136) (lf 21743960136)) (node (lf 132506789404841) (lf 134149948997646) (lf 132506789404841) (lf 132506789404841)) (lf 3162443)) (node (node (lf 128104447402121) (lf 9371864816135868874792) (lf 128104447402121) (lf 128104447402121)) (node (lf 1062970472298815690) (lf 2105426) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1135041811574325428) (lf 90165456699414) (lf 1135041811574325428) (lf 1135041811574325428)) (lf 3219847)) (node (node (lf 12550856885) (lf 9298239979323086733370) (lf 12550856885) (lf 12550856885)) (node (lf 65426781003847) (lf 9127477256) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445872513899808129212) (lf 9002920925262728740900) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 963865983540641827)))) (node (node (node (node (lf 109961364504713) (lf 954875276826345507) (lf 109961364504713) (lf 109961364504713)) (node (lf 65424633159703) (lf 9372062994310682837068) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711885015) (lf 891789696731086860) (lf 16711885015) (lf 16711885015)) (node (lf 3162371) (lf 909818389697478694) (lf 3162371) (lf 3162371))) (node (node (lf 47832447000599) (lf 6641539521041959993372) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228309039) (lf 17248124940) (lf 4228309039) (lf 4228309039)) (node (lf 1056857) (lf 1044913185855029262) (lf 1056857) (lf 1056857)) (node (lf 3211559) (lf 15570108498) (lf 3211559) (lf 3211559))) (node (node (lf 319523) (lf 8043555122140730982430) (lf 319523) (lf 319523)) (node (lf 57729259986953) (lf 747687708901818404) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930637) (lf 11006148628) (lf 68727060930637) (lf 68727060930637)) (lf 3408225)) (node (node (lf 11068532865974057410596) (lf 9150566939844758159404) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 999913480378695822) (lf 17249026170) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1144050661371592886) (lf 1098987168514752534) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 963849490866135056))) (node (node (node (lf 9887797121270329483274) (lf 1117012562409111587) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 8120639541) (lf 9372081013107238862932) (lf 8120639541) (lf 8120639541)) (node (lf 138003676356811) (lf 6125057699778824273932) (lf 138003676356811) (lf 138003676356811)) (node (lf 3547567) (lf 9224434977634488516646) (lf 3547567) (lf 3547567))) (node (node (lf 2080612363) (lf 6862963500321660567580) (lf 2080612363) (lf 2080612363)) (node (lf 516157) (lf 1157552657113350158) (lf 516157) (lf 516157)) (node (lf 2105553) (lf 91268994875406) (lf 2105553) (lf 2105553)) (node (lf 3506479) (lf 137454792163436) (lf 3506479) (lf 3506479))) (node (node (lf 30239724216359) (lf 8855274911780210950174) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829040082955) (lf 11141390374) (lf 58829040082955) (lf 58829040082955)) (node (lf 1135039063399366860) (lf 1098987168514752532) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3178861)) (node (node (lf 1360121175547961358) (lf 8043618185729653817398) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 16174948557) (lf 738665108095549448) (lf 16174948557) (lf 16174948557)) (node (lf 69827377979483) (lf 1099005860212703254) (lf 69827377979483) (lf 69827377979483)) (lf 981870486713819164))) (node (node (node (lf 9961593105863934074890) (lf 8043618164838932889616) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 8254906427) (lf 134151224172660) (lf 8254906427) (lf 8254906427)) (node (lf 8389369885) (lf 9002902897670079692812) (lf 8389369885) (lf 8389369885)) (node (lf 3490065) (lf 1098987168514850886) (lf 3490065) (lf 3490065))) (node (node (lf 4093878293) (lf 7822257242551085383708) (lf 4093878293) (lf 4093878293)) (node (lf 2105533) (lf 127554154201108) (lf 2105533) (lf 2105533)) (node (lf 15638257831) (lf 1062927584633438222) (lf 15638257831) (lf 15638257831)) (lf 3547567)) (node (node (lf 57727112224777) (lf 9298275992726942973982) (lf 57727112224777) (lf 57727112224777)) (node (lf 5167996941) (lf 141300800831562) (lf 5167996941) (lf 5167996941)) (node (lf 1675405039931916340) (lf 1099005860212703252) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3277175)) (node (node (lf 7583703081) (lf 8043708259921224646714) (lf 7583703081) (lf 7583703081)) (node (lf 7852433429) (lf 8707754990291166740488) (lf 7852433429) (lf 7852433429)) (node (lf 68727732084845) (lf 9224119724561060380708) (lf 68727732084845) (lf 68727732084845)) (lf 1116979577059827742))) (node (node (node (lf 82209907429036952849072136) (lf 8043537104443686584344) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8389107757) (lf 1157559253780561928) (lf 8389107757) (lf 8389107757)) (node (lf 8523604047) (lf 129751768203276) (lf 8523604047) (lf 8523604047)) (node (lf 3195163) (lf 1107996566927065162) (lf 3195163) (lf 3195163))) (node (node (lf 52231030431767) (lf 8043744272225569259548) (lf 52231030431767) (lf 52231030431767)) (node (lf 1468220762757857351) (lf 90168610816022) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 136905372803273) (lf 91262015422484) (lf 136905372803273) (lf 136905372803273)) (lf 3293515)) (node (node (lf 128104447385737) (lf 9150548923247225389096) (lf 128104447385737) (lf 128104447385737)) (node (lf 1062970472298815628) (lf 141303753916498) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 66528440148023) (lf 1098968476816801814) (lf 66528440148023) (lf 66528440148023)) (lf 3416479)) (node (node (lf 12483739828) (lf 9298077857433082495048) (lf 12483739828) (lf 12483739828)) (node (lf 1108007568621101254) (lf 129751499767816) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 14093889002893577273406) (lf 11006525476) (lf 14093889002893577273406) (lf 14093889002893577273406)) (lf 963869282075574307))))) (node (node (node (node (node (lf 22541666230281) (lf 954863182198259747) (lf 22541666230281) (lf 22541666230281)) (node (lf 11363716799950966136868) (lf 9298239987019668127816) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 135254830145734) (lf 6124958620587021942796) (lf 135254830145734) (lf 135254830145734)) (node (lf 1153061709118423230) (lf 129753378816036) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 7674638256168252850312) (lf 7896107267041817853976) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16980091067) (lf 88520081457164) (lf 16980091067) (lf 16980091067)) (node (lf 14967070879) (lf 747675606019375118) (lf 14967070879) (lf 14967070879)) (node (lf 3440925) (lf 9076843030437243453514) (lf 3440925) (lf 3440925))) (node (node (lf 999903581619609742) (lf 9298239962830412316700) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 127007486189767) (lf 108860308766742) (lf 127007486189767) (lf 127007486189767)) (node (lf 9150666052579048063144) (lf 129749620015124) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3490127)) (node (node (lf 8560118009301034107016) (lf 9298275998224501112872) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 52232104501263) (lf 17248878696) (lf 52232104501263) (lf 52232104501263)) (node (lf 140204444672231) (lf 91264968343574) (lf 140204444672231) (lf 140204444672231)) (lf 3359103))) (node (node (node (lf 106507) (lf 963883575726948387) (lf 106507) (lf 106507)) (node (lf 12819292327) (lf 9298122896727891165262) (lf 12819292327) (lf 12819292327)) (node (lf 14564270233) (lf 1098955282677137420) (lf 14564270233) (lf 14564270233)) (node (lf 3252619) (lf 9076707902657212792870) (lf 3252619) (lf 3252619))) (node (node (lf 1253401) (lf 7822131141761518780444) (lf 1253401) (lf 1253401)) (node (lf 8523341855) (lf 88520215658510) (lf 8523341855) (lf 8523341855)) (node (lf 1827033) (lf 6125057700878335901710) (lf 1827033) (lf 1827033)) (node (lf 3424553) (lf 1099008059235991634) (lf 3424553) (lf 3424553))) (node (node (lf 1315079681447600162) (lf 8043591150937750011934) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 1044953874766045382) (lf 11007172644) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 13429734148749316948012) (lf 91264968343572) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3539297)) (node (node (lf 15906250925) (lf 8043618181331607306286) (lf 15906250925) (lf 15906250925)) (node (lf 5436448841) (lf 8707502788712033533960) (lf 5436448841) (lf 5436448841)) (node (lf 113643749955258445950812216) (lf 13556596758) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 711652306357305368))) (node (node (node (lf 94568470151309) (lf 8043465042451602014224) (lf 94568470151309) (lf 94568470151309)) (node (lf 12416639145) (lf 9150666044325327929434) (lf 12416639145) (lf 12416639145)) (node (lf 137453719216330) (lf 7305658327697637818380) (lf 137453719216330) (lf 137453719216330)) (node (lf 3178765) (lf 9224480013630762303526) (lf 3178765) (lf 3178765))) (node (node (lf 6107389981) (lf 8043564128240474112028) (lf 6107389981) (lf 6107389981)) (node (lf 466993) (lf 10804707348) (lf 466993) (lf 466993)) (node (lf 1892581) (lf 8707754993589701623822) (lf 1892581) (lf 1892581)) (lf 3424567)) (node (node (lf 127005338443943) (lf 8043681222930297585694) (lf 127005338443943) (lf 127005338443943)) (node (lf 12175328513094859710474) (lf 909835987185123398) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 13577380161132188794928) (lf 1062960569982205972) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3408241)) (node (node (lf 12819226767) (lf 9371873831031705026614) (lf 12819226767) (lf 12819226767)) (node (lf 1522266157846528083) (lf 1098953083653898248) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 69827243630651) (lf 16375513110) (lf 69827243630651) (lf 69827243630651)) (lf 756691601501478942))) (node (node (node (lf 113260302041231) (lf 9372080975723843518480) (lf 113260302041231) (lf 113260302041231)) (node (lf 16845889723) (lf 88519813021704) (lf 16845889723) (lf 16845889723)) (node (lf 14832804045) (lf 111060070252556) (lf 14832804045) (lf 14832804045)) (node (lf 3326229) (lf 129755660517446) (lf 3326229) (lf 3326229))) (node (node (lf 103364831715468) (lf 9297996768450533867548) (lf 103364831715468) (lf 103364831715468)) (node (lf 2105521) (lf 141303082745876) (lf 2105521) (lf 2105521)) (node (lf 1908841) (lf 8707908115977032499214) (lf 1908841) (lf 1908841)) (lf 3293509)) (node (node (lf 97318121824421) (lf 9297969753449839362088) (lf 97318121824421) (lf 97318121824421)) (node (lf 100344827939109294114947084) (lf 1157559258209747018) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104664461525) (lf 16509747220) (lf 139104664461525) (lf 139104664461525)) (lf 3424633)) (node (node (lf 16174686383) (lf 8043744288718243676218) (lf 16174686383) (lf 16174686383)) (node (lf 16376332501) (lf 8560199052099731406856) (lf 16376332501) (lf 16376332501)) (node (lf 114852675792889672121417788) (lf 108862657576996) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 918828887084204067)))) (node (node (node (node (lf 1188972293469110281) (lf 954865381221548067) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 12685058213) (lf 9371900864724097204300) (lf 12685058213) (lf 12685058213)) (node (lf 8120901717) (lf 8707502790911056789516) (lf 8120901717) (lf 8120901717)) (node (lf 1056893) (lf 9224471005331995918372) (lf 1056893) (lf 1056893))) (node (node (lf 46732801155093) (lf 8855419023669752184856) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992669) (lf 747686058225090572) (lf 12684992669) (lf 12684992669)) (node (lf 17114587343) (lf 1044913185855012878) (lf 17114587343) (lf 17114587343)) (node (lf 3178789) (lf 9076861044835752968266) (lf 3178789) (lf 3178789))) (node (node (lf 270361) (lf 9372080982320913285148) (lf 270361) (lf 270361)) (node (lf 126458200129735) (lf 141302814277654) (lf 126458200129735) (lf 126458200129735)) (node (lf 7315742795) (lf 137447140933652) (lf 7315742795) (lf 7315742795)) (lf 3277139)) (node (node (lf 1425580) (lf 8043618180232095678508) (lf 1425580) (lf 1425580)) (node (lf 122609439695047) (lf 1157559260491448428) (lf 122609439695047) (lf 122609439695047)) (node (lf 136905775308983) (lf 1107976775717404694) (lf 136905775308983) (lf 136905775308983)) (lf 3506559))) (node (node (node (lf 614411) (lf 1117009263874179107) (lf 614411) (lf 614411)) (node (lf 1515577) (lf 9371909876321398472788) (lf 1515577) (lf 1515577)) (node (lf 6376087635) (lf 909804095509020684) (lf 6376087635) (lf 6376087635)) (node (lf 3318163) (lf 11140743206) (lf 3318163) (lf 3318163))) (node (node (lf 84628054252200188107210772) (lf 9150296715071022415900) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 17114325179) (lf 738668412871671822) (lf 17114325179) (lf 17114325179)) (node (lf 1810649) (lf 8560027918612425900046) (lf 1810649) (lf 1810649)) (node (lf 3457325) (lf 16778215506) (lf 3457325) (lf 3457325))) (node (node (lf 125906229502117) (lf 9371765731446508404766) (lf 125906229502117) (lf 125906229502117)) (node (lf 8560262142083443769480) (lf 891803996489564198) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 139104396091597) (lf 1107976775717404692) (lf 139104396091597) (lf 139104396091597)) (lf 3260771)) (node (node (lf 12684992653) (lf 8855355988668131672116) (lf 12684992653) (lf 12684992653)) (node (lf 5436416017) (lf 891787497707831304) (lf 5436416017) (lf 5436416017)) (node (lf 136905775456473) (lf 127550328815638) (lf 136905775456473) (lf 136905775456473)) (lf 963853888912646168))) (node (node (node (lf 112161730035853) (lf 9371648630159615164432) (lf 112161730035853) (lf 112161730035853)) (node (lf 12416622745) (lf 9298276037806919712880) (lf 12416622745) (lf 12416622745)) (node (lf 6241869901) (lf 91268860657676) (lf 6241869901) (lf 6241869901)) (node (lf 3211535) (lf 111063962566726) (lf 3211535) (lf 3211535))) (node (node (lf 6107389963) (lf 6863008536317934354460) (lf 6107389963) (lf 6107389963)) (node (lf 1564857) (lf 108862456250388) (lf 1564857) (lf 1564857)) (node (lf 15638241445) (lf 909805195557945358) (lf 15638241445) (lf 15638241445)) (lf 3350935)) (node (node (lf 126455515512999) (lf 8043735266125826129950) (lf 126455515512999) (lf 126455515512999)) (node (lf 13826097355) (lf 1157554859894734918) (lf 13826097355) (lf 13826097355)) (node (lf 1153054011597390000) (lf 1126010965704917012) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3506545)) (node (node (lf 3288719401) (lf 9298140897932261146678) (lf 3288719401) (lf 3288719401)) (node (lf 1744981) (lf 8560027915313891016712) (lf 1744981) (lf 1744981)) (node (lf 140204578660539) (lf 7305658340891777351716) (lf 140204578660539) (lf 140204578660539)) (lf 837756396002107422))) (node (node (node (lf 1187857) (lf 7526974227183351070744) (lf 1187857) (lf 1187857)) (node (lf 4094124077) (lf 1157533965012746248) (lf 4094124077) (lf 4094124077)) (node (lf 14832738461) (lf 1044912086343893004) (lf 14832738461) (lf 14832738461)) (node (lf 3326231) (lf 134153707094086) (lf 3326231) (lf 3326231))) (node (node (lf 1302559) (lf 7896125283639350624284) (lf 1302559) (lf 1302559)) (node (lf 178126521466952) (lf 134151224066068) (lf 178126521466952) (lf 178126521466952)) (node (lf 66527500509225) (lf 129751902421006) (lf 66527500509225) (lf 66527500509225)) (lf 3260743)) (node (node (lf 128104984289447) (lf 9371783751342576058408) (lf 128104984289447) (lf 128104984289447)) (node (lf 121509793849485) (lf 127554154201170) (lf 121509793849485) (lf 121509793849485)) (node (lf 1135043461982748852) (lf 747687700647411734) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 3539321)) (node (node (lf 11879653521) (lf 9150566947541339553850) (lf 11879653521) (lf 11879653521)) (node (lf 65426915254355) (lf 9076707886164538376200) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104664527069) (lf 8560199067492894195748) (lf 139104664527069) (lf 139104664527069)) (lf 1080958476085461027)))) (node (node (node (node (lf 110512261177481) (lf 954873077803057187) (lf 110512261177481) (lf 110512261177481)) (node (lf 1098981675520925860) (lf 9298239989218691383372) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8120901657) (lf 76967290503180) (lf 8120901657) (lf 8120901657)) (node (lf 2105597) (lf 108862791794726) (lf 2105597) (lf 2105597))) (node (node (lf 1243039680132513813) (lf 9372080980121890029592) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 4228341807) (lf 1157552656979132428) (lf 4228341807) (lf 4228341807)) (node (lf 778329) (lf 738668406630432782) (lf 778329) (lf 778329)) (node (lf 3309861) (lf 9224471026222716846154) (lf 3309861) (lf 3309861))) (node (node (lf 1319065) (lf 8043537107742221467678) (lf 1319065) (lf 1319065)) (node (lf 5973286983) (lf 135250735710230) (lf 5973286983) (lf 5973286983)) (node (lf 68726792478797) (lf 90165456699412) (lf 68726792478797) (lf 68726792478797)) (lf 3539285)) (node (node (lf 33538124849165) (lf 9371864818334892130348) (lf 33538124849165) (lf 33538124849165)) (node (lf 8191291231262545068174) (lf 16510099574) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 135805189939383) (lf 1044943972181000214) (lf 135805189939383) (lf 135805189939383)) (lf 774698303698001936))) (node (node (node (lf 42334217707533) (lf 1117010363385823267) (lf 42334217707533) (lf 42334217707533)) (node (lf 8120639543) (lf 9298239993616737894484) (lf 8120639543) (lf 8120639543)) (node (lf 8255135827) (lf 9395421196) (lf 8255135827) (lf 8255135827)) (node (lf 3449251) (lf 127554489745446) (lf 3449251) (lf 3449251))) (node (node (lf 118759605141657) (lf 8043537106642709839900) (lf 118759605141657) (lf 118759605141657)) (node (lf 12819226783) (lf 909815644944941070) (lf 12819226783) (lf 12819226783)) (node (lf 1777873) (lf 9224110705267177717774) (lf 1777873) (lf 1777873)) (node (lf 3408175) (lf 137454523727976) (lf 3408175) (lf 3408175))) (node (node (lf 125356406538405) (lf 7822257243650597011486) (lf 125356406538405) (lf 125356406538405)) (node (lf 58829174317131) (lf 1044926383820439590) (lf 58829174317131) (lf 58829174317131)) (node (lf 139104127590573) (lf 1044943972181000212) (lf 139104127590573) (lf 139104127590573)) (lf 3211625)) (node (node (lf 1433647) (lf 9150566944242804670516) (lf 1433647) (lf 1433647)) (node (lf 16174948559) (lf 9126969352) (lf 16174948559) (lf 16174948559)) (node (lf 9445854496202495295672) (lf 135247849734166) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 918820090991108124))) (node (node (node (lf 43432789811215) (lf 8043492064049366286352) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622809) (lf 88519813898248) (lf 16711622809) (lf 16711622809)) (node (lf 6241820701) (lf 891789697536802828) (lf 6241820701) (lf 6241820701)) (node (lf 3408145) (lf 1044943972181098566) (lf 3408145) (lf 3408145))) (node (node (lf 1270064576834289674) (lf 9371765730346996776988) (lf 1270064576834289674) (lf 1270064576834289674)) (node (lf 1548473) (lf 8657715220) (lf 1548473) (lf 1548473)) (node (lf 1099008067021611172) (lf 9002920913168100835342) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3473729)) (node (node (lf 22542605918217) (lf 9298140884738121613342) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436448843) (lf 1157560357452955718) (lf 5436448843) (lf 5436448843)) (node (lf 68727597867093) (lf 134148203888660) (lf 68727597867093) (lf 68727597867093)) (lf 3309941)) (node (node (lf 3288702993) (lf 8043681238323460374586) (lf 3288702993) (lf 3288702993)) (node (lf 5704933397) (lf 747672310437429256) (lf 5704933397) (lf 5704933397)) (node (lf 138555311210682) (lf 8707610890496253411364) (lf 138555311210682) (lf 138555311210682)) (lf 954849988058570782))) (node (node (node (lf 44533509398537) (lf 7379409281792660979736) (lf 44533509398537) (lf 44533509398537)) (node (lf 4094074909) (lf 1157554855733985288) (lf 4094074909) (lf 4094074909)) (node (lf 8523604059) (lf 1107962482066604044) (lf 8523604059) (lf 8523604059)) (node (lf 3473689) (lf 1062960569982271562) (lf 3473689) (lf 3473689))) (node (node (lf 4228112399) (lf 7896161312436369653788) (lf 4228112399) (lf 4228112399)) (node (lf 21743960140) (lf 137449758998548) (lf 21743960140) (lf 21743960140)) (node (lf 136904835915945) (lf 135249460641806) (lf 136904835915945) (lf 136904835915945)) (lf 3195211)) (node (node (lf 97318121808009) (lf 7896134297435675148328) (lf 97318121808009) (lf 97318121808009)) (node (lf 990906280989769868) (lf 134151224066130) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2023543) (lf 1044925280483049494) (lf 2023543) (lf 2023543)) (lf 3309947)) (node (node (lf 1499317) (lf 9298276008120105762874) (lf 1499317) (lf 1499317)) (node (lf 47834326425623) (lf 1098953083654389768) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445872510601273245884) (lf 9076707901557701165092) (lf 9445872510601273245884) (lf 9445872510601273245884)) (lf 981880382318559267)))) (node (node (node (node (lf 109962438246537) (lf 981896874993221667) (lf 109962438246537) (lf 109962438246537)) (node (lf 11437260579666835849238) (lf 9372081008709192351820) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 14564368585) (lf 909804095509004300) (lf 14564368585) (lf 14564368585)) (node (lf 3187075) (lf 8560199068592405823526) (lf 3187075) (lf 3187075))) (node (node (lf 47832447049751) (lf 6715326497336932417564) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228309023) (lf 1157559254048997388) (lf 4228309023) (lf 4228309023)) (node (lf 729121) (lf 1062927584632946702) (lf 729121) (lf 729121)) (node (lf 3260711) (lf 1099005860212703314) (lf 3260711) (lf 3260711))) (node (node (lf 1351717) (lf 6862972508620426952734) (lf 1351717) (lf 1351717)) (node (lf 7047028745) (lf 891802896977936420) (lf 7047028745) (lf 7047028745)) (node (lf 68727060930605) (lf 1098968476816801812) (lf 68727060930605) (lf 68727060930605)) (lf 3440993)) (node (node (lf 11068532865974057410572) (lf 9298140892434703007788) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 999912930287337614) (lf 1157560360539963508) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1117028512710705334) (lf 1126008766681628694) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 981863889644052496))) (node (node (node (lf 9887797121271134789642) (lf 1135026961187029027) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 3825541145) (lf 9298140915524447191126) (lf 3825541145) (lf 3825541145)) (node (lf 1126021967399051466) (lf 7305649320498383061004) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3178761) (lf 134151559610406) (lf 3178761) (lf 3178761))) (node (node (lf 3959676957) (lf 8043555121041219354652) (lf 3959676957) (lf 3959676957)) (node (lf 516153) (lf 1062938032275816462) (lf 516153) (lf 516153)) (node (lf 1712289) (lf 9224119712466432475150) (lf 1712289) (lf 1712289)) (node (lf 3391797) (lf 137455329034356) (lf 3391797) (lf 3391797))) (node (node (lf 1324083581899038754) (lf 9150422816960100646942) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 58829979639883) (lf 17248337958) (lf 58829979639883) (lf 58829979639883)) (node (lf 1135039063399366828) (lf 1107994367903711252) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3244397)) (node (node (lf 11879702695) (lf 9297996782744185028662) (lf 11879702695) (lf 11879702695)) (node (lf 14027432081) (lf 909801896485765128) (lf 14027432081) (lf 14027432081)) (node (lf 69827377979451) (lf 1126027458379579414) (lf 69827377979451) (lf 69827377979451)) (lf 1080949679992365084))) (node (node (node (lf 9961593105864873598986) (lf 7600959357463881646096) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1414197357364871227) (lf 137449759055994) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 14832853205) (lf 9076689873965052117004) (lf 14832853205) (lf 14832853205)) (node (lf 3522833) (lf 1126008766681727046) (lf 3522833) (lf 3522833))) (node (node (lf 6241361941) (lf 7896044218846057807900) (lf 6241361941) (lf 6241361941)) (node (lf 1515697) (lf 127552006717460) (lf 1515697) (lf 1515697)) (node (lf 16577781959) (lf 9530130446) (lf 16577781959) (lf 16577781959)) (lf 3178821)) (node (node (lf 89462576903014139050622984) (lf 8043555127638289121320) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 59928551710733) (lf 1044946175029739594) (lf 59928551710733) (lf 59928551710733)) (node (lf 1675407238955171892) (lf 1126027458379579412) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3309943)) (node (node (lf 7583703057) (lf 7896161328929044070458) (lf 7583703057) (lf 7583703057)) (node (lf 102762974726248130400632852) (lf 108860778528776) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329366109) (lf 7453376408669798318116) (lf 68727329366109) (lf 68727329366109)) (lf 1134993975837745182))) (node (node (node (lf 82209907429036952849055752) (lf 9297915701458217795608) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8389107741) (lf 1107974028146950152) (lf 8389107741) (lf 8389107741)) (node (lf 8523603999) (lf 135249326424076) (lf 8523603999) (lf 8523603999)) (node (lf 3244315) (lf 1126010965704982602) (lf 3244315) (lf 3244315))) (node (node (lf 86441664369572614550765582) (lf 8855419025868775440412) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 179225630408775) (lf 91270269943830) (lf 179225630408775) (lf 179225630408775)) (node (lf 136905372803241) (lf 108856348950548) (lf 136905372803241) (lf 136905372803241)) (lf 3342667)) (node (node (lf 128105521160329) (lf 9150566937645734903848) (lf 128105521160329) (lf 128105521160329)) (node (lf 1695823) (lf 137449758998610) (lf 1695823) (lf 1695823)) (node (lf 69826975031351) (lf 1107975676205760534) (lf 69826975031351) (lf 69826975031351)) (lf 3441021)) (node (node (lf 1482805) (lf 9371864833728054919240) (lf 1482805) (lf 1482805)) (node (lf 122060287959238) (lf 137448081276936) (lf 122060287959238) (lf 122060287959238)) (node (lf 14093889002893308837950) (lf 1098968476817178660) (lf 14093889002893308837950) (lf 14093889002893308837950)) (lf 981883680853491747))))))
set_option maxRecDepth 524288 in
private def p28740 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27441d881df022218644e9860b05d2155c20783a38b561d9c31b86590e3e01ec25180f900a63dc449740fd897a12e41d184e70662185430d89d10c32274c1d184eb12d2185c4ea860b1f06006400b888310b6043c1d880fd138a147453e803100fe197431d874f0a8d29f630a861b13a2185c4ea851d0e5e2a6401a8a7c81fb185430d89d10c32274c1d184eb12d2005c42d801911063e747c1872f097a12cc07e837c94fb3c8c46b40fd8c2a186c4e883b10c32274c20b810f0c2e2754018807f0cae196432d86350c6e18e435686750dae1c8405880fd11ae01144c6851f04fa067a07ec6170c2a275430584ab05d20b5422e827f09460b2c07e8105125d0e8e25c84b314ee0f8c1d14a778c2a18644e984b905d20b8c1218f9d1f190e8e30a861913a6272c30b89d50aae0e8c53a8a7d081713342b643a38c2a18644e989cb081e185c4ea85570c1616ac3b386370cb2186c4e883a30a3a271428f898d0e5e12f42598f8306fa00c4021885b02223d6a1d1c72f0c2a18644e9861b13a2185c4ea860b14ee2e0c1918f8307461d2431b87671f3a102c4e58557081e16aa205c6150c32274c3978a771f3a2e0c1918b4f06260f3c7cd840b06023e8617a8f9f9dc61baa7cec241048625a400c88829f371cbc53b8b830646185430d89d11f060e8c3a486370ece18644e9860b097212cc2d589c78aaa0faa1d1c72f0c2a186c4e8860b097a12cc255854b07520e8c1d889c5138e216c1be808107393e0e0ee81df12d2005c42d4f5b876201fa397c6150c32274c30b89d5097212cc7c18f5b099613443978b889eb7185430c89d3097212cc7ad840f07c6272a7ccc43916b93e5e0ef83b10a953e5613c85e89eb7186c30b853d0a7e185425982e905ba3e547cb8f5b11ad3e5e7c185130c2a18644e9861b13a2185c4ea860b09720ba4171845d04fe17a47c9877b058e0904121863512d2220c3a380bb0a9600641d689c29f2b185430c89d30c2e275425c84b30aaa1cbe2ab872e9f2709fc22e85ab0bd21d947c8c77d0ef53e3e7c5885b000e3e3605d88829f1712f417482e7008602227c4c3df0e2a1d92177c2ef0dd21a640934f878d2e1b9e38c86e69f0b04a410b4f839f062de630a861913a6185c4ea84b909660f844e585571f0a2de233dc63d0cf53e161eb8af29f07185430d89d10c32274c27489c309d625a42738617097a12e4268853f064e3e0630c861705ce0b8c264856f09c604a40c14f7f85e61b7e26286df1efb1dcc3944f7b89a614fa791c4b305d20b740764eed805a0d1a387c4d51dd918a6001870f0e8618a231fc7730c7d1a8e3518f2306013de610181269eef186c30b853c9eeb13fc2db4f7383d204a40c048c19ee609cc13788c09ee722f413e88e69ec33d840724f7185aa12ac0834f6f894617ec3c3871a9edb0a2c7b5c11501d13da625584ad05d5154e30d8552872f0d341cb4f678da60b2a7abcf5705953d9631e87269ec718dc3b34f6189461a143be871c9ebf1df43564f5d822a11bc7adc04501d51c563be87148e4718ec39184a28e0b1c943824f598d5e1d343c04f578da21e1e3c487868cd31dd43344f558efa1afa212c4250b693d4e06b870d0cff1d6c33f4a8b8a0616da544ca8b15120baa7a8c0e504121a1c360c7690d813d3e26e84c89e9b132c2644f4b851207a41754f4989a60dd205ac1170169040608981009e8f11b42fb48738226045c43940b9822e109c05c4f1582260ab4080469d9e2a1a727a2c6f90e193d0e0db85fe8d971e2436545ff84d2064a23ec60d08fa17fa7a0c60d0bfd3cfe307845d059603943698f3d8efa1a1279dc2cb0e961d3436b4f398efa1d1a79bc1ab008d3cd626a84c88e7b1dcc39e4f3393ca04fa798c72b09891a7e34f866b8e8619aa797c4b30956110a796c4371e393c8679082fe9e571c643784f299de61a6a793c6250cfd290e30d8619148518ce31986a29e4b1a8c1818f238c661bca311c6230dda0c0a33ec0f101ae017c33e864f8eea193a790c6f10e321a8278fc6290005290e27684ef14853c761fa8f1b86063c661e68f178dda3c563ba870a8df31d6c37c4f13804e3c4617b861f8dbe187c30ec61d00051cbe1f289ca8d3318cc34c462b82b2186430b84c50e521cbc30f862b0d1e1c3c09283cb03fe0f3c2b84f0f9dc61c22782c61b0c2e3c1276fc0031dbe049a330c7730cc13c3601380db01a91c4638c87109e133c242624f0b898a0f2c784c72f1e0f1d0c3874f05835a14fa781c1c903252796262869d0eea1caa4f1c6190c2e278c2ac89e49e03185c30a82690ba53bfe0ac81409dfb023c5794efb898e186c30c84bd0972136c194850a9df312e425983ea9def036c04b4ef58e5e1312779c7730d1d3bc608e86268c8f1dcc3234ecd9d9a1be2312c75b0c493bbe04080689ddb186430b82130add1cb6396834a8dfb1c6437e4eeb86b60d22774cb2b02b22e22313c3490df2189c773c62500051cb639686f89dcb3b4c37b4ee38ee61b7a0a1c1431daf3b5c34e462f898a1cc4316c62f0c5a000a770c0031dbf1a3c3b9861c9dbb00bc0cc835f01b600fa76dc3031db31bb476bc6230c4318840014ed58e563b4e3ba86ec9da32d9421a8b748e5b189c39684c49d9f0ffc2cc4ecd8eb61cb2765c7750d393b2608e81429d8f0fb41e34ec585ce0b8c761c1450305) (q (ReplayFast.packedGroup 6 0x186430b84b909660f8c2b841f78c36185425582e905aa07dc07e81050132256a445c08b01d22422432c10f016601fc412c6750ed21962361c7890d8519e639286788ecf09fc07247658ab23e523acc4a30cb719d43b4871e8c7318e432d468d8f121a32342c0b30d0a03923a4c7750eb11cbe26a856e8cbf0b9c16e8049036918f6397831f0c7905f630d86170c2a05f432f8a528d7f135409b465f8a4226920bec61b0c2a05f231ec31b169505f628e85231345014630b805102fa133430c84b909660f8c2b6417d82fa185430b8a1f0c32287425c84b305c60b7410b863b07ca26c44458a0f0ab23bf2209c6151e4623cc412861b1432185c50f82dd05ce05f40da89970a3e0eb654c80db15cd068631e865e80a3186430a8a1d0c3628640d0897509d605f4412805105ba0b9c0da84b309560ba416a863b15c203a4587810511160124054894b075a29d20d0c17d104a014416e82e7036a185430c8a1d0c36286425582e905c60b540c381a113fe13a431d8b0f020a00744a583ad810203c455e41a1904a0b74173817d036a12cc174801701d20122028c17d104a185430c8a1d0c2e287c30d8a1905ce0b8c4cb851f170613a427589ff12ea061c00b886500a223cc0258f2282fb209430a8619143a185c50f861b143206844ba84eb02fa265c09a851f099e2e0a0bec1ab02f90bee17d8ed5098906860be8031023e185430c8a1d0c2e287c30d8a190c161d244ff8413075a13a40d08997025226c42ac8279047a16ac3b286ad8c6a1afc10341a183b2147c13e81a10a963ce435647498c2a1d9c00b874910c91d9e30a8619143a185c50f84b909661d9c2aa88d68ecf05f4018811f0c32185450e8617143e12e417482e3110623cc027845d04fe04a44d8823d138a022c3b349c5821a3d42441c2e909660b74074474980de271c0bec11f0c32185450e8617143e186c50c84b909660ba417182dd02fa13a427589ff12ea18dc432888302221d2409489b104f203b447989c50176222c0458aea938b08f400280191116105c04580b304123d5433947498c2a186450e861b143205f427489ff09d625d431b8865104a185c50f84b305d20b744cb851f153200cc3a448838c2a186450e861b143205f427489ff09d625d431b8865104a185c50f84b305d20b742ac89b10252265c02887488c6f12f417482e7002e02220bec61509660ba416e863702fa1d2607688f28c6f1d2430a8619143a185c50f84b90966235c4e2861b0c32185450e89750482142408f86368e93271430a811f0c32287430d84b305d20b742aa80ed11e605f44ba8509048218de30a82e909720b8c4e588650c6e001444146378c36185450c83b103ba182c0b286a70c6e1d242a449cb8c36185450c81dd0c32287430584bd05d20b9c0448005002a059444586a9082e18e43b585aa82fb18544e589b1138a209430b8a1f0c36286425e82e905ce04a40be89970112014443249cb8e1e185430b8a1f0c32287411e82790ab2047c30582070d7e18d43b285ab081e3be450749c5904a185430b8a1f17061c3c5c485dd1e022e2a4e1c729098926362628ecd068d209642d86170c2a186450e8a1f097212cc41288d78aae0f845074883800e1d9a412c8d70c2e186c2a18615104a186450e8a19110604bc29e48d78c2e186c2a18615104a186450e8a1f143226c442d8559035a220e30b861b0a8606545958f7709962e2427484eb05e63e1c091485b8c36185c268853c8d0b1a143be86728e9718e43a547678176222a285c2e305ba085a028c0d9032a147c01980511531142628584c70a111cbe537831914e91aae08f8216881718f435540fd81fa2de21d1c17d026903f630a861b13a218644e980fd138613a41d6861713aa182c2598555081613342b783a3131a076428f827d0a961d1c31a877b0bd211747b688d68747102c26686190c2e186c07e85050ade137428585550e5e185417382e305ba3dcc0948005036a0e8c31d8882874700c430a861b13a218644e980fd138613a420983ad0c16090c2d587670c6e0e8c087865911ae010442d81df00fd0e8e01886150c36274430c89d301fa270c27484130c2e27543058f930746147442d8043138918ee25c82e905c602da205c6150c36274430b89d50e5e18644e980fd138613a45c1851d138a147c4c68555082612e417482e30c7600c4021804510b6235c20583a28c77185430d89d10c32274c07e89c309d22b8425982e905ba2a5c07680db11ad102e12180b7110503f639786150c32274c30d89d10c2e275425e84b901fa001431d89c50a3a25a44e58557171e102c19849c78356012a4b4c4b909660f8a31dc0fd000a186c30c84bd097212cc31d896906623bec28384cd07d525a630a861b13a218ec4b480fd000a185c4ea84b905d20b8c4e3851f1f1e26324e3c6170c2a275430c89d31396155c30d89d10c7625a4275872f17062e3c497c4cd125d18ee07e8005097a12e431d84e7066124be30c86170ad918ee397863b170613e627d84f9099118ee07e80050e5e185430d89d10c2e275425e84b90966147c53b898d1f16216c1be83310062011427388d70c76272c49789c7074524be07e80050c2a18644e984b905d20b8c20b8f8c8747185c30a89d508ba186c4e883b103be044430c89d30c160ba41d1463b8c2e18544ea845d0c36) (ReplayFast.packedGroup 6 0x136c25c84ab111a100430d861912ee288c51284eb170d223626d8307061222324bdc97d173122364468b8691a712ac25c83ff01d612ac25e8053073a12cc780844306a625ec4698b5292f70ba40298f711da22c540788950911b18644bd888c8b3b12ac25e8053073a2e745a98b6512fa0e142ce497d932e2d4a4bdc61912f6290c4be49858eea1bb417f488d92f6280c27589708d1f049c2628f7d0d1d03ae56180eb038a064c07584e109c612e425583fd09ba131c30c861703f607e4445856f133e2232075cf0101d51c3e21b8f988c5704745ba84db170e137c4c5870f0c562ca24c1c6190c2a07dc52684eb130525a625984ab088903f64b489630c2e03f44b485bf139d03ae0758ac31e5e271c79784df132626124d8c61b0c2e07dc52485bf13d9261625584b908022e745cc8ed1162a2dd41fc89849327137c79784db098e186430b81f90ade262e25c84b307ca18645cc8ed1170e2bac5ba8b9507b2169451940eb9e022b0c0758b528de32cfc5ba8ed116ca04741e6802f0c5118f67928ec88b3b185c30a8a27145216f451040eb895612cc22180eb09b2186430a82e909720b8c05b83ff0b3a08640fd8193036e1bc41a9837f00c218f44d88b451316264a4d8cf211d9118f6189801d0c79264e30b8615130a258c4f585bd13d11bc625c84ab07fe12cc2218b9d0de2234e5ba83f7162903ae5a982e305aa08b44458f2f097212ac1fe84c70c32185c5ce899301d60d4c1bf89b116fa223421b856f03f22612075cb99111612f4255839500ce264c5ce8f2f09720ff407586f19da22612075cb3f1326274c0db84e5098e186c30c82e705c606240fc813901d602040c0850906260c0437887190d42234c76449d391163cbc25584bd031e01b4032839506a2010c5a980eb897212ac1fe80ea93a326c45cc49bf8ee61a3c09149b19e5a2dd2469c21d162903ae17182d5045a12cc16e82e901d62cfc5cc8b1513262bac54e821d01b6234a4d4cecb0dc119465758f0d15390d7e25984ab088a186c30b8b8d16ca243c1af8650934b144401784390695261630b8615130a279a4d1c37f06a5264e4cb8992933f12e425983e50c322e1c5a98b7515d62e544cb83d90b4a28aa446c4b909660f9417482e3016e12ac1fe8b5716fa2bd458c8b9f07b20fdc4a689c9013222324cbc3f507f62c324bdc61b12f525d630d86190c2e25d24c9cb7d07ee2c624bdc97b148628024c5cb0107ee2cd200cc5c30b8e00624c4c9e5028125f6274897c930b28fc2df8a408e671ccc2624975949e26142778a0692d3185c07e89bd0b7a26fa4b1c5c90b8a00621afca9d06be2e32497c98f0b7e267a487c4391739243608e8f328ca3284c508851f13251896078805f000618943284909821a023411f80b2920b00240eb803310c923b62b384c891d307ac04248c9890a1822196c3c503e6021a195c32b096e0cb2461c2930be90e5e1d9839691770eec23084c08a93184c2a448978c2e09442b185b281db0454076486784fe179a427c2df059e272a3bdc111006a116c072465b821a09ec01980e48c6f000c79380d081d3090c20b84a30cb602ba00cc6170c2a220c48780190c2e185425c84b307d628f431b808d01d118de30b8615003212e425986368ecf1a8c0a046d3838a064a345c4d31e09197612081648c6f2bcc1f58a3d07aa2b6231ac08d08ae1a12305c7250cb9141e0ef83b100f5006600c8969125d03a617484b905c602dc44b4051832a013a00cc6170c2a186452a81f7097a12e425983e3147a141c27484eb141a262c19383310032005c002889710ce077c0fb83b10c2e185430c8a550486103c17484b305ba01440188865011a03a4487450795c20f5c5b84413899a252a1d6c45d0ece17a43c182ef8e4a1a2a0cbc4db066105f630d861909b6141a028c5550c32185c30a84b305d20b9c17182dd01d627443878051098e138c26d856f0ada060c0ff81f5079e03f40be8195134606240da83550a260bbc0cb8b39121204f446442ef83ee186430b86150c16262445d898b12c6043422e827f03a625d42f48f910da5065e0fb86190c2a13ac276890d13520bbc06d813d159905f625e84b3138a065c0be8412832f12cc16e82e901d607dc30c8615075a26c45c1405189660b7417480eb0aaa07dc30d86190c2e185430588e9120a150c02883a902fa0eb454c8b25121a243c4618997032e11640ec884f0bd21dec31a87470a9613ac27488bb0c6e23b2482c4bd096623a44e2837c91d3274c26448b3934a241447480cd116526964d28943018227ca4e8c9d11e5e0b9c16a81910326274c26484e30392271c38784b3097a0ddc4d149d385ce0b7426a84d10369274630b86150ba50bbe17382e305ba0b54544811b05dd272e27181c8938f0e441a949c58c36185c268853e93773cec2a549b1921a13ac45d496f83ee186430a89f909d625ba4d2c0c7017e25624d1c2e705ba216c0da4997806a00dc4614975846e0a74165495b899e252e26c84c888270df4209490995c2036c54b48f3821e1174045876691af186430a84e10456166a354c74d0d511a160878684912b0b2c05886d50ceb1da433a488b89560ba416a81048c771b5416541f78c2a186c31d8895162a185c529861914a212cc17482dd03ee26ec2ac88d711162bca46bc63b162a185430d889503ee))) (q (q (ReplayFast.packedGroup 6 0x150c0c485d29ea3185c30a85d09e4f00ac3164a9d8e221b9c1ea865115ce0bd2328c3d5078d05f654e80eb0992063c29c8351032a064c7a5868b165205f409186970d0610b412d8650953b03ac30d8617097a12cc34584c909a23d2c1bb8543032a2a745b28b29172a0d740be81230d2e1b9c79382f69e9706c40c74f478dbe0bd279fc4d3099105f61fe81551e4205f279dcf910db127fe01289fe82fb05f45c34f3982461a44799cecb028126160d883768def261437b4f2f85fe19143794f2181d63c82793c3dd15d53c962e88b9c9e4305640aa814f167d3c161b8834e9dff0fdc5004efd86323bee17f8ef994aa1baa774c3191efd2d0617382e3030e02044418048953f047c07581551dd22d040a78a9f038a03ac0a7861b0c2e0d542a186151df22d9c0c485d31e5e0d4277cc4bd09560ccc1cd4a9f8c36185c1aa8543069e2d9c1ae81b1153d05f6265817c80c7064c1a780631da93b860f3854e9dab0adc0834ed180da019c0f280889d9f029c0104ecd8bca2e7e7c88f66971f00fc3248ee6971708740a04b89851207841754b8398420f7463a4a998bb2174c2318a9896fb0d6c5004b798ad6175a5b8c3d50abd2d5e1ea8d2c96a707b42a74a4387f2290a5a7c3f506012d2e1db830c968b3d5c2fe4b39863e1dd259ac6f906912c661f6830a962b28046914b0f8c3e284a586c2150d7d2c061e78af5885a0f2a579c3c915cf0c4c1f6830e868f3b9c52986f9068d2b86770812295b31a640914acd8bae174c15a88c8958717642e882870bed2af622682f695330a342fb4a97849616ca545c2f315133e1c0914a7d82aa243253bc31905e529d60db8ec8868f0c4c1a3439f843a0e7a537cef31481295677182f294a7187c1794a51876e153a527cf45079505be0b7814e949b0f641e44a45899a1322521c21d0149193632686e89483055c0914a3f843a3b2251ec37f01de01b24c6c35b131928ae21683cc945327cc2fe4a2782aa0542512c5a50ab9242648484c494473c5c1e44a21842a05a435f4a1f86360c0250ec3f507f235c21a3c347061928661eb8d1e94270d6c1eb82f6942305740914a0f82aa048a506c3ed06fe0c42503c9e507922816388869694073464500c3d710cd27fe0388ee70c9200f24fcc1ff032a04e24f9c7230f1d27ae1ad82f6868f0dfc1a349098e220f22482cf450691219e1e4877d9e1e0bda3bac35b05e51dce21a83cc8ed30e1418147658a8e1d6e3a5871c8eab04347b04753875e2412074c10f01d10eb608683ac8e9b183c7c94743821a3cfa31ac4110c691cfe20889088e6f183c43347258c221d9238cc6191ee91c1e1268f4a8dbb186454545ab8c2216aa2d4c6110b51039608680e48bf718342fd45fd8c1a17f22fcc60d0bf101e608880788b4f18442d345e38c1e178a091c11b0245049608d812480ff044403f407b822201ea2a5c6130a9502ce08780b2815f043c05740ad821e02b2058c10f0161179630785e48bd3183c2f445e18c1e17822f3c60f0bcd151e30985468d671b7435946cf8e4a1c1a001c6cf000519be367866e8ccf1b3c333464d8d9e1932322c6cf0c891a0e38c86828cdb1c6433646658e321992325c7190c95190e38c86428e071d3438146bb8e9a1aea357c74d0d5d1b1e3b486c68e031df438046cd8efa1b3239ac7430ea91a063a186808cc71d0c33147318eb61cfa324c75b0c911c9e3ba87368c831dd432047218ee61d4a38fc7730e69131639884c489471c9c251471d8e42128a38dc71f09451b6638e84a28daf1c6c25142cb8db20b2a318c6d70595000e318800280fb044403e4141823a050209fc11d027d03fe08580fe872f120c1cb48c98c2a2322212c6190849230e30b88c291d3046447445078222141a4f4c6131f2d279608d8f7893ab09347b949d18c2e3d1a044c1190111020e08c8082810f0464043408582320212073c11501cd041608981048aa3186c2a8454f8c36153a2a6c61b0a9902ee08b80ba816f045c05b45f78c2e17da2dbc6190b6d182630a86088b6b18642da45b38c3216ca2d8c6190b61040e0898102820f044c08346078c2a181a302c6150c09180e30a86028beb185c2fa45f38c2e17ca2f8c6170be10cb608c832c937f11947b6498b851e3d7236ac2cb0daa1a9e3b486a68f13176c2eb46db8596128c7b286da8e5313144df87288da31b4416546f185961b7436d46b58102012a1cfc11d1dfd0e661cf84a9073116763c486b487fb3c045a9898b095612f4378839d0966275425984ab087e12e41fe8b990b3a2b0a378c6f1095612cc4e889d588860d4a4e8c37f13a22e72378c4bd09560e54378888b13a7071403649cf836206424cfc1c502a51cae0e4818e8ddb131439587750dda0c6418049978632264e7d082fe92f704ac0c746f192f61bc24c5c0eb0c32185425c84ab1d9d25f607584c891a714345c646538d9e194a347c11b0d1d22361fd83028c4b00ac312475d8c32185c50485bd140918ae3a1875c824f046c09341438432050a075c8d301d6137c5cc8b7507f22c52174c2e91ee103ae075837f11a62dd42718b3f095612cc7808b9d08860d4c21b8b650a2218aa075c0eb00a6234c27182d505ce07240c784df09b6131c25c84ab05c622340c18f810d16100430c861717322e1c5ca8b8d0b4a29142ee89779e022e72446c8d309be) (ReplayFast.packedGroup 6 0x206c18842dd8a160d0c27d801505c60b9c0c380170e1e12cc16e8f6b0cbd0d0e07e8b6501fa03ac25e84ab07fa0c341cd8343031e06dc0e2850b0d1605544868b3e868710fc267850b07fa03ac186837f0c32133434581550c2e18540ca8b951652048c1ad86970d261bf439883430a5210b42ee8f248c3310fc267868b0a16055400a8b2502361ca42858015097a03f4345815501d612ac1fe830d0736063c0db81c5121a2cea21fc0fd0a16005425e84b305ce0b8c21f84d506ea060c445850b01fa12f4255861907fa0e6c43e4619802a0b741738b41036910fe5c3850b117204b425e80fd09663d240958015172a2e341ad861b0c3213a421f46198c32185c50d851f1329186e30d86190c2e285c50a8559135d22e600a84d6911703f41fe887d0032063a441c43507951c3e07e8015097a12cc1ba434b805e0d2a347c3d505e9142e07e80150c2e185425e84b316ca2e342858b870d1e13547a48b9506b6220c2ee870f1739220e30d86190c2e285c4b984eb14351c3e38785d08d1f03f45b28015171a0d6c25e84b306ea142c5c3850f0c36186430b8b2909ae046c4e18ef31dc627ac17983cf110615c40ff868f024a147c2778a14887f10fc4c8450b8c3618642848313099e2ca407e8b65002a2e341ad82f30dce046c28784c481fb22e4594811b11a62dd47808b9d002a2e34286861b0c3203f42668509172a0c4c28540fd91722ca408d80151e022e745c6850d13863bd47798f07170e22e459488d316ea3c045ce888b032a005430c861709ae048c0938f2103fe06242b88b0101f922e64698f01173a00545c68b75097212cc26a84cf07c222e2469c88b02562ca408d801502aa3c045ce8b8d0a1a1ca60ca87289173186c30c8617172a2e1c1ea85dd146e28e42758978911712cc2558f0111160d5445c488b96ea3c045ce801511a603ac30c8615097212cc57583e311160f5c50082f707da1b9c2cc8b990af220cc262488b802a2e3430c84b909662bac1f183d71116266245cc44306a1224e276812291232a2417a488b8c36186430b8a390a3e28d243fc1b7031d1bde77981268cfb00ac33e459b8b7a250a282c3850dee3bb221fc61b0c2e27ec28f89fc85f715e417d41f7835604d20bec5770bf5006625e84ab038a0e6a00ac61b0c2e12f425980190b3605f400c8f0116da14145b080150c32185c30a84b9096613445b38b5d07c20f5421f81f709d228e42de8a3a83ef186c30b81f70b7a28da21fc17d003213445b38b5d07aa12cc25c83e11e0212ac21f850516c2005430d8619146613a4518417d82fa1a2e288897682fb1a2c594888b002a0c7c08d87330c6605f41fe84bd10fe0064255839b038a1414445868b05ce0b8c0c18061002a0c4c0db888f003e29aa447c159027d222e2828b8691070c4c30c861712ea13b4274898690ff0054189887d81d60c3242dc16b0269141600a831301d6186c30c84cb0a091d761018124802b006430d8617097a12cc00a84cb0b3714fc4c2853c802b2e1c00c817d01d6186430a84e7002a1a2c3878f510eba273c42d85990b360fb476280fd16da2e0455283d506ba0bcc78783c890b71d744e78019002a1c3c7a8868b097a12cc1bb84e702fa03ac30c861510b62e842cd8ec501f91d7600a80eb0c3218540fd859a8e1f12cc25584408a170f547a342e982b2048c794813e802b00544bb423d89a2132207ec96d12de258c4c140158d161d742dc84e7003205f430d8617097a12e4259896901fa06242a189c50a160cc41bb8883008e020400b82e9002a1c3c4c140158062001430c8617008e005c00a887d0b7a08f448580c112b908f630b888b111e22e443f896708a609ec11e488f8c36185c27582411372224c4838275082e022c22986849117186c30b896109d6268243ec61b1116223c43e899b09d6257a447c61b0c2e2924275898090fb09f444788b712ca21f422e823d847a2242447c4eb048223fc44789b508ba224620b808b0d09222e30d86190c2e291c525897f12aa24044ce8891136e0774153827b0476022c3a140fd803216e44b4868b09ce05f44e78f23111627644b68ec501fa2e645b2857b121e28224b6c61b0c32185c4d889630b7a27d44fb84eb12d926c630b89b1141213ac4c085bf12d5282630c8617149616fc4f749d98c2a22ca40dc4b9095610023aeca2b003205f430d86190c2e18543ae8b690b4a206c5048a0b0b7e16ec4ec84c503121b9c7ad85428ebb144451585b90032186430a84b309562a7c2d28a0b088a1d7254fc68b0c36185c596811b098a1b9c179835506ba150c0d88aa09457139c00c8f5d16ce1444515811b0e66270c34c8ee30c36185c1798355153e3d842a14a2b8d162caa4f1c11b1e8d006600c83fc8ca3288c18142d594560d4a00ccf6d01d600641868311069e0d4c18983ed06aa10b417986e51e0e19445ba4019896612e47b6855507c225f4269817d05aa065429c81891eae0d4421680eb00323dd454e8b74803303ac5ba83d5153a1a5c59489e5024e278c00c8af885ab0b9c16a817d0722072425984b91eda15541f0897d0996186c30c86170a860d347a888d716ea0f545c38b99173a169421b8a329eeb131408d8b289ee703c402f4f7187223c127b6cf5d17293d960aa8f61832a048a7aec4d112f93d6e1aa82f29eaf05f430d86170c2a)) (q (ReplayFast.packedGroup 6 0x9442ba4197894e12a4188819706153df60c985d9038e18227bcc2f3066e0bfa7bbc3d707953dd633186949edf17ac51dc5d70ba60ae446448378bfe09a40c881e106a628ec2ec82eb106e3db61128f61841a07f251dc26714761762311c6230e153d761158acc8d7f084c35f4f5787ae2b7230ac1b70c293d4608c811700393d260e485fe9e8f009c0158a829e530fd41fb8b169e4b12fc25a84c909960df25b1c1190226019a489cb631e4521ee43d809b12253c8e0138a9a9ddb0464089839100cd2d8e5b1802b15812d8e7768b629e433ca40914eed8232044c08a8eed00913c0608c8115008d3bb61a6806696c700bc5b14ecd8232044c0324ec58cea18ea5d0c27f0bc92e760a88405897612b427084e308092e667718ef305ea023c0924b9586e2150c2e6835095130ee45444b8d97e20c645ed4b89849a09140a84b3b87ba0c7c2d282f5167613ca5c3c1b302712e0621b83cc96eb119407643c3803600841e188e896db03c4642482583be0ec42a444078486105c058882500f9100e20384a708052da602a82a301fd2d9e12381e3028a06125b2c2430b4d2d8621b83ca96bb107c20c830e969711942214b4187922cfe78782f496771b9c39c4b2d87220d3a595c3c116961542594c1e7123a0f0448c4b2583c20baa580c4e109912bee1fb83c895f30f7417a809515d7199c3744acb88e23daa1bdc37b026d2aa60d581908fe717c42fb84a508c618242ec47d58576124c08347cb88c617d23cdc31b1df51e663cc87d50f961e523ccc7f30f32016c3cd47f380aa1f2c3f948438312210a552c191032606a40d18aa183860baa421c4cf10852a7e0d5818f03221ca40fb4a8f89b21532402c46d10092a260f2806101092a1e1ea896694df16fc2e4883e94d709540984a4b835606b41be4a49894a0df2523c4850b9e181251dc2b9055e064a4b4c2b112d128e615c8836900b1cc440285f4946f0d3c51ac353061a0c4420dc481083528ce0d684d30a891f2e02c80570f95285639481c883ef06ac0fb87a1142a04e2518c4c3086a293c1a54a2b9e76179250bc191031e04d409c8a0b0502285a50ac2811429286e0c8818f142f0aac50ac1e305d5283623780ec941704e41268134941305e409b47a1835607dc12681388f2f1e5c3d1851f0f410f061e0855093ef05ac4fb49fd8bba27ee3f887c300661e8a4fbc135051204da421c16d026920860d48190900b0a1c0c847ef850206421bdc4c702a10de61bd84b106f11f9e3f788210fce147c41147ef8fde148428e87f08fdf1fbc29188428c8b191437447ab8fa6201404c87aa908b0c6c1794837891e1822406c80d106e15fc42249f582e205324ecc4e302a5271605480109373140c0c341498292063c4db897303d60baa40ac31905e91f163e280bf102926de0c98283031d26d6247860693630a3c0c849af82360474003823f0dab1b540af49a3878a07cc37ec0851e96153a20dc41b0df926861bb8540933b092c11e85b69337098c0c849998fbe16fc3f049958362273c0268991850a3daa4c1c4e3130526260c782a9048e26024c1c14f048e064c15489830325261e0e1818a930b070c0c94983831e26060f4828305d525fe1ee82f48f7f1efc01987ee92fb0f2c4bcc6670e2525ce0a689698552064a3d2c1a3031d1e4e25d84ad0232044c08a8117023604743c98acb163a2bfc79b8a8f01b61e943d980a9013603c453487bb156200741ff830500cd1e4e25d8113022a12d408b811b12da1e4c4b9896915922ab407887b30f4e02341f187d692e72bec4b78a668f2725b408c8115023625cc57d8ac715523cdc3c98a8692e725b40898117023625a45648973155925be08c811712dd25de06d8aca92d3045408c8f37022e25b44b789688f27036c038879292d3045408b89691506298c55380db01521e924b4c113022a03c43d9896914c225d606d8a6492d3044c08b80f10f4e25a40548a8492e703c405487a692df05ac00d496d8232044c4b249698232044c07880710f29259e4b082f692cb0714032496386aa0bda4b0cf0f0795257e189802292bb0fdc78d494382ae04fc537869a8a7f14fc2a0828d08da17ca48ec3b703ce154248cc4e30619243e29f83bd877a1542485c48d020519be05283030cde1bca483c4890981235e15684870209234e10981fc9177020435a804911730a3c7b5488b84962a5c2db858d1e99127e24c849d093e16fc14d8ecc8dbb095436e487d9ebe067a40dc1d90a8d1ea60c9818f050607ac0da4731852214ec2fa4429885202da394c18f05560642387c7ab0f520bb43d64707809e01240f5808680bf193c334805f141a029200ac01517111bf600a88ba8d17005438344c1802a1302175c01505d5197e1fa82fc8a9b15442a681e7034e063a30dc42d134518661aa861786fe0d3a30ac25b032514a621683528a1700644ab44bd8182239a25cc55f07961c443ab44b385ea3e1c09244ab86fe0bfa21fc16b02a10ff623f82a71edd0d7e1ea886681fb03f417b434391e2252405f89da85cf226c48e80c712310b8e040801c85bb0cec31740fd82361b7a075c11d1311005600a897c803327c405f8902802f193c02e40159e020d0c387850b003212e427d84bd0662005c095804b01fa00541af401986860b8c28582e709f60ff416e818301fa03ac46b818f0032) (ReplayFast.packedGroup 6 0x22cc35586cb0de2076c0ef89170f12254a365c4bb022608fc11d8917124e159436e46ab89760b8408987910f0a17ec2bb85b30aaa15843c54589895a0b4c2c486088cbb044c08a8295053624b42efc58b11650f860898209017e046442b82710af20b84084811505b60f8448b800703b608fc36588b3081e254c30983b10b520a54496858b12aa13ac2ef886500fe022c32c89271ec61a9c2d5865d0aaa1aaa2efc23f03b6001c089811505b60b94018803301b60b9c05981b50cee047c354865c8b5308fc0ed80070596177c30585a88d9715e411f8119022602fc42b81db000e09c408484bf05ca183414d85df0596036c305807f076224021f0c113041202fc08c88570af21024084811505b612d41f086cb057e08d4121823b125a25544938fbd12a60ec42c588b3104a15dc2c7895108f617ec3c7872310f22a062b185f6904b044c05f811910ae09c425d82e1112e16d454b887912ae139c2aa85e50f021d2c412458b895a0b4c2c586088d97082405f8113022a1b2c14b82950536248449688b3137326e452dc4ad05a6240a4dcc145095a0b8416d84b505ca0b4c2fb8455030618242c98f349207175c30346cb841202fc08c811310ae12fc17286cb03be24062a789528f1717944ab46cb841202fc08483e104e21b44365878a8ef702343bd8a528f170824138840904bd1e2625f82e50a02154a3b5c009075e1b0605985a981b601fa1f0c1130c2618444a98fbd12a908262bc82e10232044c084811505b612d417288ab109a0a641f089030bee15542d485630ac2233447c826d0476023c2088a5b0bbe22dc7de88ff03be18ec33a86c1016608240028009023e26e447545df800e076c76280b28b5312d416d811507c2240c2fb8555022622ac14c8119109a15e425f82e51202090c20b85df0aa623fc0ef83b10f1216a4137826d117e23342b484c90f1622dc00384eb0b561dac1098639036a00c403f478b85c20b940948183028e064a2d4c115023221340ef8417048618442aa84ad02120b4c378876f0b511e2608a83e1120612d416d85f98bb217d22efc4b505b617d42fb85d908ab12b416984130c110f86089811511560a642bc827308aa240412184170f120f822d4cb650aee18221f0c60f022a04644268113115610242568109097e0b941698b9107c21814459847f0b52139c2a988ff03be2d122d4c113022a22ac23f860f02322134084840f11fe077c1d886f10db61dbc2ef85aa881f12fc172854e87c3183c08a8119109a042425f857707c2139c2d4876f0de2075c0ef88bf16a623fa1f0c5770c1e045408c884d0976042425f84b505ca154c47f81df0de21dbc2d3840f0aaa0f8447c445584e6183c2ed8113022a22ac14c8119109a15e420484bb05c2042425f82e51e8217544598a810aa616d42db88ff0aee15540ef85f90f161e447c886f10bca08ec22a88cd1f7f159447c4a818812045408c884d1f7e2a04004800711d6140c45b4fbf8232045c7a8850300353d062ed84ad05a63d042eb86049e83176c0898115115615e4204858b11aa02642eb8b1a881312b416985b90c0e10225a6c1190226214c0ef893c93e7044c08a893f0182239225ec113022a12f2436c113022a045c43680c110e9279e28380db015d24be48080bf12a921e605f845d12ad15e60898115022e21e405f8870881312d416d85b90bea04640898115097e22cc7dd8fb910ba10240eb81df125e2d4c4f64409822a238425a82db0b7217d44f8845d04fe044c49d847f054e045c442811910ba183408484bf05ca102416586f10f221dbc7a0857713e627b42a984e70af227bc27e89d7075e105436d4579822a238425a82db0b7217d44f8845d0b76044c49d847f022e221408c885d0c1a1e4c0848579082e279c39185ab075e0e942ee89d705f627741828b4c93e704243788751022e221408c885d09760b841d888250db6139c20b85b513dd1026089893b08fe0a9c08b88850232217430684bb05c2042411f8235048608ec4b589bd13de26b47de89ed07623efc2da8fa30aee163c4f08f4113ce10244f94fbf89ce140c2a489d70e9e10543914fbd897e0b9427f85529f77044c08a85c90b7e142a7dcc113022a16f425ec4bd12813ede7cd86f305fd3ed65ae84c09f67024417b4fb185e23ebe37086e51da63c1c17f861b07952db615c81c909c218225a0c1e1036928662328f6a91730c34188831307da2d02403cb6d19f5017626682ad098e3ec4327811d0fae01747d7464f87aa286202ec4cd055a0dfc2638fb10fae01740fd84c7099a3ec440780cd017e064441687b909f7119445c405d8002131c2668fb1100e05440a984fb02ea05cc0db830f102e02d41f687ad079202643858bbd0c9e267c004805d192d3ebe1bf8ddb1ade3ebc0788dd10722329a156c491020a0b3416782b3055a085c0fe4fb196ba0f9a704c02f1f5e347c70483d714622c3a7d7c435005e0f5451886298c520f2a7d6c26103213eae087810b07ee02827d4c67f01a53e9e0e2814e881f103c2ab85a69f4b12340824fa384a215942db4fa183d602227cec02b00053e6e08e80029f33046c4f28203098a146628c855e9f2f3e8417e4f53970210dc7a94f9586a23e4e1d983529f1f17ac2eb4f8d876e15427c5c4930c093e1e1ea8a249f07084c2ba4f81838e07041754f7f8ada)))) (q (q (q (ReplayFast.packedGroup 6 0x22dc05f89168bf316b42fc4605800e08fc03f80e10de117e625d82e10b6a046442e8117110a13fc27e896b0bcb008c0038a788b5b12fc17285ad0aa1171625682d30c0a161c11e45538aa627ba285c113022a142a2d3c29b0bf5166e0d6818c8ad33bdc2b3c6610c39154e0898115125d15260898115137a24a406088ce8a6b14d42644515835a085a24fc1ad0321115616982e51e05103e17082db045607f411e8f3f042d10260ef83b10ec908261b8835081f712b4169860681c70fd432840c5818a17142df8958818b166c49d40198226045400c80c5019a031c08b8869095a0b4c07182090c1216442c988a9113e027458940e388120b6c25a80e30bee03ec25a82db0bee296a1fec1150226045c434840d082e22a42c488ae81c7038c08a8019018a033408c8113018e212420788ad0762077c309811710d21024084855507fa22c422882730bca1e0c3918411081a105c45388a9115e15942c4889d116608ec24f43fd87fa15a426443fd8032031406680c7022a044c44e811710d223b4453808f15d1038e00c80c5019a045408980c7095a0b6c25a82d308ea11dc45488b30c12181c2ca85910992175c2fb856903f9031608c8113097e0b940718853018a0ec42a7893c818b0314104c40905b612d42fc80fa818b0064436820913e6105c12184550226045407188a1018a114c2048793095a042416d84bf096a0b9416983fd0e461db43c1854f0c1224f42bb85a70aaa17dc25e87370a2a18ba22bc67b03421b021fec019041227cc089811501c62284229886d08ea10bc49c84170226045445084ad05b612d416986090c0e15dc2c885d7099217dc2b485550ace248c5b2893701163e22104c4550226038c00c811508ae0ff4104847508ee24e42c488b288ab044c071811505b612fc25a82e50c261834307893d116625042a984550bed0ff608980e3022a228400c886d09760b84208840d082a24dc49c89310b1222cc1fe8b4d0ec615242da85b71f46163c2b08923125212f413c808b04760a843a1454987fa2d34089893d08ae046442984e70a062444003807f0c161d3c2a44763822604644298115114212fc25a8031006a0df449943fd897e0b941fe44578226046442984bf05ca0ec41d7893d12620ff627e855284130064089811501c62284229811910a621b408484bf05ca1c8c36c84a30f063cf40d0867b041224f42a98fbd09fa244449881db047e1daa104c0190226045407188a1018a114c08c885310da102416d84bf096a077c10485550bee12f439b851d0a3e24cc17383fd124623cc018837c87fb044c08c885305c20b6c1fe803100fe001c10b812912210ff625f84b506f90826089811910a60454450879305b612d45d089410bee15842b18937124608ec13b876b0ef5038e07184b505b617e4071840901f717545cd40e3822a006406084bf05ca038c2a788e281c70064060811501c6231408c884b08f221b425682db096a0b4c3048607041215dc4f9841707fa114447385f70aaa03ec5b285910b261d8c46f88cf0d1a027c5b440e381c6006423c80c110da12b408a82db096a0b9416986090c0e15dc10489f3082e0ff422888e70bee155407d8b650b222db42c9876311be014c467868d013e03fa1fec01910da105c1218119022a030442583b10c2611e408482db096a1c8c3b685a70aaa0f862fb85d684130454060886d0b16233c04c8b1281f7045416d84b508a2113447388dd11da17da071c119022a0064060884b10da044c16082a701ee03cc151829f11662314467840f0b16238c4f983b1080e001c4dc88b48033082425f82e50f12045c104888507c227bc20b82430f1e0454470811910ba044c49d82e102120b6c25a82e503be0ec407480190bee038c06f827704f6037407089ad131e21942b48005000e25ac09489d51e9e061a071c117110a046442e81131276045415380f701e60a8c14f88b3080e269c4de8455000a001c5b3896a81bf03ec1d881df0db60b2c06f80e30c1619e428380f1015d03ee0ef80fa81d3077c20b824304fe03a407dc0fb01f203d4165860b0cf2279a074c27f08ba0ec40ef841704861b6c25180f701e6068428380db01d10f863c78209022e221408a88e102322174089893b081212ec170810905b612d448083e1047e08d411d896b137a26b47de858b13da22cc1d8847f08ae17dc2d986dd003215dc4eb845d082a0ff222bc117110a04544708113127604242aa85650ac6278400c8457082228aa3c7c209097e0b9430987898a9e27b21f0c20912aa24041f08117110a0454470811910ba044c49d840909760b8408482db096a0b941658f670c76182c33c878b1f221a9c4eb878f12d6001c39f89e10f1217dc2db801909ce13f422e873702ca27b408f83b10a3e01fc4c7803103691e3e104895512020f8408c885d08123ef43c783b113d92556089893b022a0a9c14f88b30b1626f2480c11504122384089893b05b612d413b827f135a2a0400c478f822e221408a88e102322174089893b097604241658f670cf23e443c589d70dba1e244f084570822023436d80f5015d1e2e33c860b082a1daa3c4c5550ac2006422e85e487c3046442e81db03be25ac7de89ec8413102408c8113021204542bc8209017e09c442b83e1092e127424c8411081a105420b894f12a2251c4aa865d0b12) (ReplayFast.packedGroup 6 0x126c1d583b1074a0d0c3b188f50a6614bc28588c1018a179c3c286f1047e090c45b855309fe3e32062c4ad0226045416985b9015f16fc03cc6071165013600c85130f26046408980af0af202fc42b80c5009a037415f825d052e19742a98417081a142c43c87370efe1e043c286750c72116c05984570162036c1d2862500f1116e05780bf0226046442b8579018a013406e82bf0032144c12e840d10f2142c39b87830f16251c3c0874b052e248414a892d000a001c48b8b6709ce14044f48762881b02bc2bc80bf018a013406e8113022a0a6c459829712420a54496811910ae09c400c8513081a1d8c22d82e70a6e12b4169847b8c12164c264445b876200cc0cf86b11ebe182c3a3807f0a96001400384e716ce245a206c4ad097e0b94169852b0aa2252c304404d8232044c05780bf10ae006408a86130c1e1d8c4ab852f0a622524026803514b1031608c8113015e02fc42b8019095a045416981d703be0b9c3b185311206046408980af017e215c0ef8763003204540eb82e70a66252401a85310a16175406289cf1545037608980af017e09c42bc8109022a0b6c25a80dd092e12642068411082e10544a8894f0aa6251c2c486cb11661bc435585b91f7615842f940dd822602bc05f85790032144c08a80dd046a090c11d892d0aa6249c2c588b301ca142c43c8fbb0e6e1e0c3bc878708b611ec4a8858f0e8620943b1445b8232044c05780bf10ae042439183b10bf61d8c2bb874281cb0b6c25a856301c317642f940dd8232044c05780bf10ae09c42bc81090c623d9c165874b0f1603742d480af017e044c48b89470032144c25f82e50a8e1d8c06fc5010aa1037608c8113015e02fc42b82710032144c08a83ab07620d0c3b1853305ce00cc43e40af822e22140728553082e184407080dd02322174089893b021202bc4f681df0762037c07b80f305460a7c20389a70a920014003800912d6275c27c8b66815f044c49d8019095a045425f82e505a602bc15388b30aa20eb630482c989b23d32057c117110a03942a9841701c202bc06e811910ba006408484bf05ca0b24177c4e70aa10b2630885130e9a16ac4f8876f0a621bc40eb898e81cb038405780dd0232217408b88850032144c25d82e1021225540728a5d0b6e139c38089ed0e3213f44b58023000e29ea072c95501c202bc06e811910ba045c4428113127600642898109022a3e3c07d88b30c1a17e44f681df01be1bc424c84110f0a27842f4856113e1038605780dd0232217408b8885022624ec00c8513021204541648235048608ec2a48553135a162c459847f01c2158c2b2850b13c21174208808d0bd20eb43c18033006a1c8c4c78343076214cc4f640e1822e22141218553046a152400c84bb111502be08b8885003212ec2aa80af046a090c2a4888b0aa502be25a8555022e221425d80af011a0392057c11910ba03844c781d701ba045c4428109015e127424c84170cb6154c1778955059502be08c885d01c2263c01981d7022e221425d84bf0ea6275c057849b10ca0014003896b09f20cc2057c11910ba045c44280e1131e1d4c4eb803303ae155406e8113127612ec084865b0d0a1a1c17780070cea25ac05786dd01e6154c30882ca81d312ec25a83ea81cb0fac4f040e18aaa046442e84bb05c20b6c072850b01c2076c0ef896b13da1c642a985591f0a26b2070c0e50a16117408c885d022624ec00c8513095a12fc07489ed0a66276c1d5803508b618e4381807b06ce014c02b80e088b7046442e801901ca142c07489ed0a66276c01a8117110a0b8416d868911e614544d640e988ba183c06e811910ba045c44281131276006428984bb05c2042408a80e90762154c2db895509ce27a43a787510e96182c3788605046a25ac2a486dd0b16275c459841508fe1c72072c0dd0232217408b8885003214c429d89ed13b600d422d875b0d1203943bd808b13591dee00c82e105b614523adc11910ba0ec40ef80190a261d2c2a340e186660e6c4ee40dd80320b0c162827b01c209dc06e827f131e26b44f8853113da1d6c08c885d0762045c44280190a2612ec03f88650c16104420b874f13c2154c2a584e71f451d6e4c789ad0232217408b888505c20b940028007001225ac4eb8717825213e40c347158bd20eac79d470183be0ec44dd46d9822a046442688e10032075c0ef88bf0a621d8a2f2c52f1f7117861d8875b13d117161d580350db21c041b340758226045400c8f8f0ed60f7c06085c5116611dc306811910a6114c4368555021215842b1893712461044046823b00e90f7e3b5886d00323e3c2aa85130232044c0848115109622842e28479116618342f085610ac62374465844d082208ec047807595ee10e421b8ad107be082438b8715150a19ec36c807501651786089811511420a9c23c8119109621b425d82e1022e12f47dc84510bc21de43c087870e9617ec2bb85b509ce27a447184ff09fa179445a476b80323e3c2aa851309760b8408c8113022a045c06380cd109221a42e288b30b9211dc14d876b116209cc2f187790f021e1c3a585fb0aee16d427389e9115a13fc27e85e511311dae0898117022a21a42b08563114e22743b2c08f15ed1d8e089811511fe02fc4a9474389760b842da85790232045c27f84fd00461b0453c8007001a218a360c113022a)) (q (ReplayFast.packedGroup 6 0x1e043a587790f0e04547c780fb11663ee423b80cf0232214c25d82e101ba0afc2fd85770b6a139c27f80af0a9624f206ec555015a013406380c1022624fc03a84bd04fe114c00c85130bd21e143c181151f1e03ec459860d019e042437880dd0542152206ec113022e21d408c885309760b843c589310a0616d42c6899c819f013405680c10226031c49f811710ea046442984530032144c08a8911000e033c2aa8f8f01f601d445984bd1f7209fc2f4877f0cea1cfc49b85651246022c57b40cf809a02b406381170226030443a811910a6001c0ed893f09760b842d985b709b202bc067807f006200d47928932819f044c08c88530976045c43a8007096a196433a873f018b0fac49b40af87620ebc49e84fd126102b602680190a2612ec1708119022a03741ef85b7015e0314436884b015a033c1d883af11c613f446c40cf8232045442588b5000e076c067807c815b046408a884b116a001c0ed823f0226228417084bb0b6e139c289810905b603c407b80e511c6184c4f487010e9e1d4433c840b015a059408f8201042e232a072c119022e13f40118a66819f046408a884b116a001c0ed8113114211e417084bb0b6e139c08484b5022e182c0d0874f0a96238c27e802311b2295c20a84a3089a0fac46e40c585c212ec02683df0b6e139c06285770232044c08a8117019a212443480e51132001c06788ad09fa008c53c40cf8226045c08a804d019a21a408c8849000e076c11f80cf0032144c3c981090c260ec44f487450e9e1d443c3860b081601fc0b28f1f1dce198c32480f907fa22cc2e485a681f319e411f87230166113c2268ef7024200fa057c04d01ba0b8425d83df0b6e139c00c8513015e1b7407c87930232044c084811510da212c45088e311b2032c23c8613076227a420a874f0e46113c2268f1081f30b8425d804d07be16dc27380190a261e4c08c81130212045408b80cf019a212443488ad1146184c1d889e9082a1d2c00186e901ca1c742278abc81cb0134089811508ee11d4459858911510376089811513e6033445740c5809a12ec17083df0b6502be02684bb05c2045405788e507be1c62057c04d09760b840898115019a22bc3b58718809b12ec1708119022a0134470884d018a076c0ef88b70ec602bc2a9871909fe16b42da40af80320134062811511c2046442681df0ec603740eb88bf0a5a076c45b81d1118e0b1c08988ab022e21c417082d3082e02bc05880990136235447e8145045a165c26440af809a031436c850b022a046442681d7117e006447081df0ec614cc4788459058a144c3398f91015e179a06fc0f101f21d6405840dd822a046442681db116e045c43884bf05ca002406f88ea818b044c08a804d1156045c4388119109a238400c82e105ca037411d805301e2015402b88c711ea101c0be82c304de09b445f88cd01ca154c20b80c5016200140038009116e1c5c47540c58032045402680dd0476014c08988ab0232213402a88c700ae23d420388e102fa09b446680e50aa609bc45f85310ec622cc14b80f9018a0a6428986710cee1e1c3a582cb0a9613ac360417d8226045400c804d01ba08ec02988ab0232213402a88c700ae23d420388b30c1a0a5c07c80f111c20a6408b887109760b84084825d081a154c0be86d10c761e1c33a85fb016215dc20885b30ac223e2206c41704862252203c4ad097e0b945b6839b068714d41a8425d852e0454026811311560464426823b00aa231c07c805301ba238414c811710e2006425682e102120b940028007001222dc475825d0aa6184412186d10f0e0b2c4598b6d09f23cfc0c342cb822a0b9416985fb0af623540a281c8852f04540268113115623840648793052d08ee08a804d11c2044c45580c90f2608ec14bc5b901f622cc2e3862e8477045c08a804d10e20464426823b000e22dc00488eb000a006425d82e1097e0b9427c832f030a061c2718f3e84bb045c08a804d10e2006425d86dd1f1e158c2b088cd0eca23e211dc0dd018a045402688e1022622ac14c8119109a006425d82e1021201f4305823b04ba154c2d9817d112e3e3c4668a5f04da0b2a12ec1150232013442680c5022622ac08b8871097612b4203809b080223f211dc1150232013442680c500fa19543c3860b11c2044c4558299022e21c42bb823b0aa6101c04c809b01ea235447e85fb0b2a22ca11dc0dd022a0134470811311560a6400c810902fa0974165826f04da22fc46685370476039212ec115009a238400c81130c2618343b188b30a5608ee2c384c882fb045c08a804d10e208d411d88d5119a162c07240dd818a045402688e1022622ac06482990232213428580dd092a11640578a5b116609741a1807d0caa0a5c3c3817c8687045c08a8871023221343c9800914a50a5e0578115009a238428582730c1e044c4558299022e21c400c851309760b8408486570c163e4416585e3048615542d9855284bb296c2ea8113022a02bc02688ab01e22c6a06ec50b01ba02be2dc84ad05a6044c08a850b009a02bc47040dd822a013447082730c1e031408988ab0532045c43880190a2612ec17081090bce1de43c187850f0e1bc411a8243047623542a988cd0b1622cc23f85fb0e4615dc2088fbf0b65031608a804d11c2044c4558299022e21c408c884d0032144c08482e50942) (ReplayFast.packedGroup 6 0x14d426f832680ef1e1428981130212045425185e700ee22c2060c1150232044c42481090182128c1d583b1114a14cc45640c18226045406240b180ea013400480c70226045c08a80cd10d2090c08c88490c22006408480c105ce02c4062c451089e22c429d88a481630454089804d0012033408480750c22031c08c8849022e21a412180c105ce01e445984170032144c25682e105ca0b4c05888b100ee1c743a585310a6e22b40ef85e101ba1b6c273889904da182444e8129099213840c140c184de075c37840b180ea013400480c70226045c08a80cd10d2090c20b81191092184400c8513021209cc2f386f10f06077c0eb8723115a0b9c1d58533114901e603a804d0012031c0898117022a03344348243082e046442486110032144c08485c908ee0a6c03c88b108a209cc2f387830f0a1c8c37883ab0762075c45288ad0a660b9a03cc0090536013423b85c900ea031c0898117022a03344348243023221243088019021201e422788a50a5e14ec45682e703be09bc5a240798032013400480c7019a01dc14d84770b9201d40898117022a21a420b8611021228a203bc1150232044c42483ab0762229429788ac801301d4308804d0032144c08c8113021204544368417048601e42aa8f8f00ee0304229885301f622cc23b80b100120ebc07b80c50e460b140eb87830bd20b9c29884bc816301340898115003201e42688f8f00ee030407d88b308ee046442984530aaa01d443684170c22144c3c98109126202c41d585c50e4610e419a83390eda24d45b282fb09920c1c5ac40b1809a01dc0608113022a006403c8f8f01f622cc23b84530aaa01d44368243082e184428984bf05ca24cc05880c50a5e12f4177874c818b044c08c8853021224f45a683b1019d02c608989310232214c20b8611097612fc0028007122203941984077809a21b43c981190226045442588a1019603140048077089e294a03bc04d0226045445087930232212c43680c5019618b40048007003201e47c780fb11660a9c23c855500ea090c20b86110a26042403b80b10eda1dbc39186f107560ec446d88e30a6614bc46040b18e72090c20b8611021216ac20484f080ef045408c884b009a21b4062800911b2001c45a81131142006403c8f8f01f622cc153847900ea105c308810903be074403b88e3118a1b5c28086c3016103160898115003201e47c780fb1166013445084790232212c2aa807510da090c20b86110a26042407080e911c6031416281d7117a14cc29888db0e2a12f2062c115021221b408c884b0226228423c80e911c60a9c06f83ab018a179446d40e983be0ec406f40e1822a00640268451089e12f446d80af8a76064203cc04d00f202bc0608115089a03a446e40798232045402680af0182212c03c88e308f201d443684170c2200642898109081102c6026807510da090c17082e5000a06145b3813b0a92026410f4079822a013405780c108f201d443684170c220064256811302120b4c07c80b1116a0384251872303421e0c0be88bd02ca236c297812100f212f20bec0f9022a144c17082db0a6212f43928f851195059608c8115109612ec25f81d7006e01fc002800911b21404198412181f2144c08a85330a5e23042f384bc81c3013405780c1022a02c445a811910960ebc46c8501015902c600c804d018203e408c8115109611e403a886d0486105c30884ad0226042416980e10756236c29784bd016201e62dc85bd00f102c606081150232212c084886d08f203e407083ab11b614bc25e85331182001c0ed8513018a179c079877f0cea02c207cc11508a2113c25e852f11b5038600381db01bf037c25181a100f9031608c81151096144c084849b0756236c299852f118212f437887850bcd02be03a804d10da090c00c84bb0232044c08a84b510a622840578911000e03e407083ab076224cc49e853305ce09ec0198635018903e608980af122204644298075009a006425682d301f20eac1d88933127a181c29785d681f321b4089811910a6001c0ed81151142090c20b8513095a0b4c22b875101ba24f41d680ac81bb13ac4f440af803212fc17280af169a03742a840af809a044c08a88a108a60464429807510da090c20b86110032144c08480af116611dc07b893101ca03e407083ab07620e94499893d126a14cc297891d05ce12f448f827b0bce0a945cf40e1809a044c08a88b301f211dc450845300ea21b420b86110032144c08482db096a1c8c3c1873701c212f207cc2db096a16e42f98fb881cb044c08c88530212139c28080e481ef00241d780cf88ae128a057c04d0226045445084530232214c03a886d0486105c30880190a26042405780cf09ce0374072c5e11279037627a8f4c819f044c08a88a10232214c25f82e5019e154449e40cf895a0b8408482e505a60ec425184570c1200140c2818709c23cfa057c113009a006425682d3086210bc23a89390c12181c5ad85910686175a056c4bf05ca154203ac04d0032144c25d82e10232044c0848115022e02b40608453018e214c43a893f019e01d436e85b70e3224c427380af127a2d3420a861313d21d3c3c58723046a11dc2ef854880eb033c02680ad0182044c063893f097e0b9403a8b4d09fe154203ac555015a013406380c1022624fc03a84bd04fe114c00c85130bd2))) (q (q (ReplayFast.packedGroup 6 0x176e1a98f95120d174624381028b530794043416f88520bac0df816e89ff0ee41ce4499898e064c0c7814f02a605cc4b48980824b0b7427f8cdf19ea32cc1f3811b098e126426b85fb0bf21ba437286e70d323c1c39a84c5024a0f241e5855f0aba05541f6842d0bb617040a7815104fe247411589b3147213ac2e88cec8933132c2d4849908f116a626585e70dd21b9437386991e0e1cd464982031f320f2464f85a907f233ca2f3c5e70bf7080c64945f9898e0bdc17a83550626080418683ed0bf21c241e445f9898e3bcc3908125024e157c0aa81950bb6053c48e85428933132c26385f90406126437486e50cce3c1c04a83c901520fb41fc85a906462ea224cc20305ee0bd4189820107da0f243848661093202540ba8ece8bf3322c64885e993d61b9478388828bcf132c26382f705ea0d541898351069e10b41c58a9d0d2e1d5c092855d02aa168c0a78ee10a1112663308203012a12640548ba689ff13fc66f45e586fe265a2eac3190b9f258417a44ff99ea32cc2e78cc909fe140c2ea452b9936177c219852a8bab326c21a85de8a07046c1fb8afb0ac2175428144ff899613fc23ccc9b08f2327a27fc11b0bca046c1fb84ff0ac1179623b85608bc73ddc2f0c70909df3bcc7718721024a0bd4277855c8bbf320c64e8f770bab0c6459f45cf8b7a33222e4c6e70e22171e17b85c587d60f2a2dec3ab194116ce21a83488b5b0bdc3728f0715f5148e1aa8351085a0f2c25c87090a461bda247cee309320bda206c3531f2a123c20645a9845607f44d58f15013e24922d3ccc707ee327a2b2c3f707921c2c3848ed31dc6159418045918a1e1b7c5094449898a1b9c22480ae85bb0eb416e458f83ca07222c4c02f0c5d161e08d87330d32161a226c44d1969161e0ab8a4109d224322bcccc108f2331a2b2c319195e132c4f58cb0891f123c1ce453586360bd216ec5351966337c66a82dd0a22143c67c851b19dd158616e890907ee33022a5c2031dea1314399845d0e6a1b9c34c8cdd0aba0bd42a5875c8aa710ec1a84535997a32cc29a8cde8a9713bc2a4c4cb19b514d629a84cb041233a421683cb0e163d2c76584528a6b33d408e83fd09ae33bc29a850d19f210a41a889d104d2175a29ac4cb19de10b41e587091dc60bdc24c8c928a6713143738f0b089310b4224446788be119c1a845318a5e1c4c3b9452f805e000a296c4351eed14ae652851b84d2273a28cc2031f0d13fe28c84fe881f2b141ee8aa6875b103c1d68ce0881f0f5420745199402080c22c4515885a0d4223bc4771915142e18182d586fe0b52281c49b19a114060c781b7027d13fe669849b8236126c1e444fd85ee1b843728ed31e0e0c0c30d83c689eb055c520813f09d3065443f44bd8d321cd47cc42dd823603f416e8f0a894310d4785449d8d3a0f2224dc7091dc6116c17b432386460c3a1f4c435005e189a19dc2f706760f2a1f3c3e9095e0f9a24cc2031de61c8424bc9e50a462dc224ac02f0c3911ee18c888f13520bd223cc50f06b603f223bc50f192111a622e846908eb0bdc37486e50d321cd428c812688d3146c28b812708af115c2af445d82363bd439980fd0e6a1a642af8523024d116e19c833d0c51116628d8517024e2dc422bc7350d29114e0db888e88a310cc2888f0a889f056418c84b2889b0f74642440d84121032224c96306a110362068350888f0c6c0ab84b288633ebc17a4429835e266a20bc36f098110560c881af05d63da425a841188860022207c3dd191910361b78ac28817129c2214409869e0d4c1aa842d12cd101e3898b6087fb3c2c07e83eb885a0d541a843df87ba080c77a873301fa198c34c835500a3025c4f280d900a10eb61ea83d719290d0e1fb83d506850eae1fb834387921c2c3848ed31dc60bdc30c830286230d4c1a7842d06aa2a1a0a4c1190291030612380c085f7044438042ef822226ba173c50f131903ee26980fa81bf119c06f42cb89c2103a0fbc2ab03ed0b1e08d862c858b10543a942c3838625ca160c98313b10afe0df87a4857b13547c142bb85721822159c45d0e6d0136157804c852f0acc7d2427f89c60c4212ec4d3170d08ee15d8f8a8403138c18741a184ae10a20bec2af148d059e236873082cb11c4461412186aa0d3a084c3d5169e0fd451140fb835a04e207cc31f05e903de0a8815302d2059c55040e984c2083c0fe40e584a602da070c3b90109037e1f184b706f9037617b835506a227ac65540cf852211a42fa40c789c61322062c2611f010306158822c816311242528446815f0f64785407987f60c0203bc2d705b23b0a03ac4630be501362e784850c0d00667a685f6801312b4089811505a601e445989030226045403c88b3009a002406680c7003201dc03a8475115202bc2648537032102be25682d30b22182203bc5b901f501d6089811500f222cc25682d31206006403a8611009a002406380cd0226045c08a8869082e02c415e807911660a5444f80c100ee1acc16081191092144c25682d3015e229406282e70a6e11ea062c037033d0306089811508a2113c45888a5095a0b4c30485930a6902c6089811500f222cc03a804d0012031c08b80cd10d2090c20b81191092184400c8513097612b408484bf05a602c406082e704de01dc228844f1162229429788ad0e02139c27488a30c12) (ReplayFast.packedGroup 6 0x169c29c837305ba011c16b828b132207f403b80b68b4f169c45d45af8c9e0dfc2fd84150b5d17ee0d889cf1e96098403082dc8b5f0dfc2b28e09179515962d385651175169e25284b1072915e610183dd012a0d0e57582f6816f02dc00d430386060d0c72d44158636264a181c3430af20c0c7828353069e1b641aa836f100a110c253848707c6274c0338081008606440fc8415099a15c42d18e9d063229dc370872709e605640ae8bd6882b3abc24c87251aa90c0e1a1857902360dfc1c6841506061bc42fd8eaf0932169c7988ed3111a36ca2d3c31907260dfc26382ff0dd63bcc7718a7706aa0d4422185af0b4e11940408061009e064c0ca81fb009a28442d08bf88bf7133474e45af869a110c2ccc46500910c0e1c6841509ae139c181441589960dc40d889cf0a9a17ea181c6dd055a0dfc1a185790236135c18184991e621054769888d1a0512662868ea4882b046c79883df1da622346da4303893216e41c983031aa6349c56a850d0e2e161c1a88bb3082a0daa181cea50b720e4c286871706060d4220ac081064a019400f81c7038205fc062841486070dfc08d84c71e620f7c7698b771d620c0c1b583ed0b5e167c2cc822913691c9675583dd01f91c5e2dc8393098e0d3422185a708ca0124030819303f601342d08eac8dbb0d0c38b84cb06e20824751843b0db91c5e1a18eaf0def10a413485ff032201840228049069a27442eb442781021b0424380668687109c1a186ab1a751b661a786d906a50d0e2bc84270686134437b87170e331434733471782360ff438ac3d71a751c06115899e8def109c37b83428c8b0f5c0ae80a9063e03e432280108def39cc378c42904d217fc0c88061008a01241a68009106d109e1a184270af1149e44985268ddb08ac2cf46df863a05744e2465787ee0c0a213c4d1099a109c1a7835506a610b4355865707ee0f343848ee314ee356a32bc34f06aa0d4c08d8d051a0e29dc37384c50a1a1b646874427899a0dfc32b8d5b1a120fdc2134657899a134408d83d707560ff432b842d06a20d5450083f51b822c4c6e4850d0d96372a32bc3d70b9e0c646dd43438af20d0c32b86ed1cde1b7c69d46ed86e2135a36fc3d906a210b41e587090cc23bcc028c20300a1195e1a185790996195a36ec4290bfe3dac03080488db70f541eb8d3c8caf34ec1eb8e6f040611a473343438af20d0c26b8209085a0dc436d86dd07aa357432b8d0a8dbb0eac2e783191a091b6e104842d06e20f5c7bb87091de63b8c17a831b06320eac6de8bc313ca065435a46d9887a1b62311c3f70c462bea25ec3d507ae35921a1c4bd1a120d0c6b244bd89960f5c1d58dc107ae371c10184bc893325b424c448f95f6123c38445798af237f236cc2690bfe071c0c881050086019a2dec4c7023a16f46e946d786fe264a2bcc5791bcd1b2e21482690bfe3db47c046c181023bbc2f2c6b300cd15e62bc84cd0bc91ace15b81048bcb17941eb8cfb1a3218d61fb83190cb618d4375835514a917961d584090bca35da355c3d7081115e62bc8de68d1306c435a45bd8da607ec4cf45798c9e0eac6bd4499838a12622a4c7f315990376659811b0b7a03746618ccf0a5e1ba434483ad05ea0bdc18c85490af11a2626684d119b615e453b40dd996616f406e450386b611e659a86e288ef10d42978713078d037606e84cd09a2046c23c8477198e32242c88cc088f311e41eb8c8288ef046c34483f70a061bb41eb84768d133344647859119cd04861bf812114a51a1e1eb8685863219de17a86739f3e196a338c3191de63b8c38f812314ee148629084f08cbb0c640ac847b09d2224232dc3f7060116f606e84cd19be332432d83190b7a0f5c64183f70c6a0c041aa86eb1dc629da32dcc8f0bbe3272229c4530bfd109e78d8303085a1bac1a88ee306aa29da022cf6b008a109a2f1c26505d5177e1eb83aa884f11941a840b7816a02dc213801e8b9706bc7d645a7894a12bc1ff42dd808e012c2378f6a834b06940c84125824a178416e445d886a11722bcccdd06b6333a2b2c3b306e915861a9834f09021184221454b871e0daa295c69913c9037609280dd05b9126e1ad8a5281bb0eb406e4475869e120c22140dd999211d426580dd0936046c2958ce1191a336c2bc8ccf0632152c1a0833714a514ae281852a893732b46558565192d11d606e847501ba126c6708cd719e232542e58ca2893703742ef8cdf03fe046c234847919a6169c24d85608bc3131c0fc8b8903220a2410b45df995a32ac6588c85192e172e1ad8efe88bb17841e540dd81ba08242168f0506fe132c0ff845d1952332c6618cc50bc6322222ec45d0af3265c66d44b989620e7206eccf503fe03746548cc308b2331a06ec0dd03fe11a466e83ab193d05be14487ee81bb135c6568cb1155a07fc2638b8901ba32dc2638499038605ba06ec5dd09722dc421687570dce0372291c5dd0b9511d62bc8ca888bb0eac2ef445988ba116423a44bd8a460bdc37486e50dce12f232cc9bf009d04961d681248caf0c641fb86348cab23242e94639805e0d6c18d8a528c6b0d441a7842d06fe0f3478b82fc8c37143c2c446058a1e0d6c1f444178322105c4c88375009d105e0c88991009e0efc02342a985520baa1b5c36b082d179e2e685e68bf7150c02785f9850e2b2a2f3c2870be5)) (q (ReplayFast.packedGroup 6 0xfdc16a8479085a0e041a8438787aa3572022c2f9001e014c02282f9001e014c1aa849b070e193c24a82f70dca3c1c3558afb1eee0e5c21b840d1b01125632785ad19f50e1e08d849502360e1c685802b07aa3c421c3c11b07ee13fc27e831706360c541ea83d315e22bb41c34521886e1434785450387aa359224dc35505f2003c266849b0a0635dc67d850b86320f5c218450386aa133417c800f09360fdc501831909ff3be432d449b8236126c251c02b14a5126e08d831909361254682449b86320c5418d831702360fdc27e83d707a62b7c56d8387805603c476d8f1f070e19ac25180a1014a19ec24d44f18142029424dc2350165125e00186f30e26142a24ac3d700563c4223cc3f71e32196a20ac0a701290f7e4b684c7038a267c7d389890da50f6e2668d5887030d5477d43739c0e1434706428b803a006c1898155151501161a78351090613fc02240f9852217d2022c04b00920a3c02240dd87ae1752049c20307b20a2a03bc08106a2166445d400f81ba0c0c008807701261334268800f1bc239245ed8e571cb2046c07c400f86e6046c1c083db001e34dc69c80f9805e0c7c24d400f886a00bc0078d9701f23662007c11b01520b1c30e86970c7e0f7c0ae8a11001e065403785cb05b90f7e5878e6087b72ebc5ee8383886a00bc287835b08f2284a1c0cd3317b2364c3228e4a86e7377c6898bc91bc6379421a802f01f30f5c28180f8812701dc181809286b328143ae428b812a3dd43ae4093898e0f9c14583590236024c1c0838306e634f21c1c11b070616bc6ce4383805e046c2d78645161e39942658e6887032f845d783d7086a3ddc38486611de63b8c4b1805086b3377c3278d131ae22f2405485cf023a1eb46e780b504a63e9a145cde11c9234d46ca8bdb1cba046c054802f04060f742b38094812734cc5ec8d931ca202a410183d90c8a15e404a8e4b0cc6199426586950eae125c726407786060b9c03b84d10ac9004606e830305160b9c0498359099a13441c0811b07060f6c31c815d0022354c01786710c39004618e815d02360f7c3208011173212521efc02f0c410f6e08d8b8d0e862fca1c1cd4317ca368473a8e7702ba0c7436f86410c861a4437087391422148417943819bda16f45e68df91bf600bc18e849a86b337f408d867306b236d46818bc1005e1874771841486b337f43398bf507be0e0c1c0811b0db2355c5698ad7005e14bc18d82c714a61ba439d82f50d2e0d6c1ac83db1aa61c8c265874f1aa20574508881b09e11b66054811b005e14bc30e86e90c7e1cdc36f86dc8ce739ec6a1872517c9105618d897e81270374181828b05ce024c26684d1082a046c33986d90e4e0c6c38b8d070e8700bc24d472782362eac2c88bc48db3133426885310ce719cc5df8d011b4636940ae831d07ae19c44488709032a2d8429c8dac8ce719cc29a8d451a8e057418e86710dd6196a339cbb10d0e2f9a20ac4150ce62ef46bb8d79086a00bc59c85038a1e140a339c6d9175a346468d831d0ce62ce236cc3f70a6a2df45e844159a2a35cc29a8bca8127024c08d84150a621b641b98d0a8db3105436c8717823600bc30e8ee306361bc61eb82f48db3046c2d78bc68a63046c223c3f70a61105620a8bbf1b52340410183d9098e0c6c22384b31b0a05547d34415882a2ec46a5831b0c530f5433b4415882a14d618d848f87ae19da20ac3f702362fb4538820307b2105457d80a70e161c2438986690cc23bcc3908003012e1d744f2855d017a05540ca85a3014a06440c7821903f20964062409397a6024c6bd83f7086a0f343848ee30c9e14d2049cd151ae637d41fb80a907b20f2438587090e2619a433080a1012603bc05e89d31f363742173c6c1094a12a425388bb05c60c9c265837485c70204171428b86060dfc1458629099a13442b2848f02361b6438b8639063a0bfc37582e71dc62ce46a942e782361bc46d8802f05cd18e631c8e9a8e2f350c38b8da08db32f945f886d917e518a6145837f060601dc24786290e4e0f7e08d83de8e7f132c6a846dd89963a7c10186dc8e6f0c6c17a87750e630f7475347279cf6350c392cda1040602a436e47179cea1bc618e8f2f0dbd1b7618d8af88c53046c5d98bf717ca00bc297862d0dfe1a5c4d289e517f6169e0ca853984d20642247cded0b7a0f7c5e64077855a0c0c03b856487bf14bc379831b05fd0a2e2fd828a86e70f542e7428b8516046c1bf830306e613342b2848f0a72169c1ef86288db30d6c77e46299a8e35140ae86570ce21baa2d3c3f706360f5c7cb448f891e2f145d58bbf14260d6c21a802f0dc61be41a2448f8b4e0f7c5f38319091d0dce145837f060615941b945cf886a00bc31445a797620f7e1fb85a686e7046c1b983df0a7116be21a802f07b218a229cc31b091e34043028d06891f0f5c4c943df82360f7a20ac3d904062bec4bc809487bf0fdc18d8f9705fa0f541eb86f30a5e352a1b9c37302362f145e38bab177e143c1ef437387ee046c1b98bb917620f5423b437387ee046c1eb847717da123c5f4428b86fe0c0c14584cd09a215941b9853919f60f5c20a453987ee14e22d3c4351e3514e620a831b07ae0bf468d8d150dd60d6c771884486e72eb45e78bcb07ae0c6421a85ce85c70b8c072c0e5003d0a2e18185ae80ef132c181808100ca) (ReplayFast.packedGroup 6 0x209426884cb1b79217657d870b1da62174431c3190cb5217626584d31c09215e21a8853863211e2426ce07099e1a147594825904a36e22e5c5cb09a2132c74f45cb8b963a6a425ce75099639da422c6d9106f3c3c3bf4825899a370a1edc3db09a2132c6ae43db87b6358a40dcda509a236a240aced90cb51fbe6d184cb1b491d6e3708ed30cb61b9c01e875b09fa35ca3c7cd4b09a2351a3c5c78b09961334746478b9d02134474247899a8a132c6a34787805e10d4482877f87aa220a3bdc03d1be51dd61b2834386863bda173c03d05f20b9a255c4ab1ddd1d6e01e86e10dd23b4c7ce865b19360f7c6c245659cf6352c6d486871d090b9e2b282e68c833cac27e45e5807a35221cbce75099a39ea022cd4b099a351201ec641004e19041cb803d099e134c3ba804518de00ac610831918160f744c9837f06a60d3c230837d09520efc2f280688dbf014c07885790f661744081849106a515e60788f1f0c6e1a0412d80d3032610b42bc4641807a133c2698775072e011432086df0eb61dfc3bd83651d351d6e2aa811d0f121d2a36fc397008a31bc605875b0dbd190601e84cf09a61dd42aa8397008a19043c38e9b0efe354c3c4c3e70e8e1e123c3c6410eea15541cb804506ca1dec1f387471aaa1e1606d83dd0f711dee01e84cf0eea0e5c3bf877a8c83014c01e84cf0eea15541cb8045186231bc0788c2106321dfc1f383dd0c82264a3c0cdd307be32b23bfc0030b311dee6a8877987ba3c423bac397007a1dbe26a8eaa807b0e5c01e8dfc8ed71dac6ff84d31d4d1dae26a84d11bf51d6e7cd85988c9b193401f467382aa029c33947539b6a13346d7458f8b1e13f23a8ce2d07be33723a7c491020919ce18980208b97133475345bd9aae13346a8403d8b9616f408d83970ce61a5c3ad803c8ce7046c34d403d807a132c2ea8d50807b009c01e85d587ba15a201ec11b0c3a3b8c77386491aa60d940cc8a530ce600f409183130ba91d2e64683df1a4d16f608d8397008a16f41cb80450e96132c637474b808a0e5c2e58c710ce230822e5c11b0e961d6c2e546dd99c20f7c71845cb8e96046c1cb85cb1d3e355c01380db09963b9c753864906ca066401f45cb82360e5c02284cd09a2172c74d802701b60d940cc8b8e8b971344266811b1ab21b74013836503321a5c7738a5302461924189831b0b951d2e08d8397008a31d42668c6f0b7b163c2de84fd18161b7e1ef8c4a825704ac29c46d787b215a2206c7570d2e1032293c1990a4d199601384968bbf0f5457d4397808a0e5c27384cf099613341f386650bbe1b5c1eb802701b61b7c2b48d790e8e0d943dc8f108ad3009c08d82030ad11b7e6be8dc302360d9478846d78ec6342c1ea87651a0d177e2ef866507560f543a5873b02360d940cc84ff06260c6c0138bb90c3a191c77987508ccb011439386d7182e30e4615866518691b5e022874e872f1b7c3a9839707ae011436b876f07ce1dac3a380db0f711dae3b7876b09a635dc6de8203004e15a23b7c4d509a21dac08d8d768ed736e43b2c3651e250e5e68283190eca13541cb8d0a8ecb1d6c3b1c11b19f51d6e2cc8759804e000a3a9c5df0c6a009c3ac84d509a234643a98d588eb30e1c1d5475386ca046c0cc84ff0c3a0c4c18d86471de62ed43a8c03d0baa048a36fc0450dbe305c1eb8c330daf0c6436b46df808a1b7c26a874f8e4e0eaa36fc5df008a308c60c811b0b1e16f427e86de8e9b06644f2474b87ae193c2668d188e8f039c142c285136118a618c86288e870d940138a52824304847db473b87ae0f546b1438787ae0e1a39cccb507be376a39bcc0507be30f2393c3d707aa309a36bc6d70d551c9678880030e470d543898af506a11c7e6dc84d31aed1bc63788db88e2f0f6457d46f186321bc236fcc0107be306a36ec69b18451b661ea88148d37009c31645cb82aa2ed42e5803c8d2b32541ef8d2c8c8728946db464186fe1f5c2e88352884f109c1a9458f86323cac373858e8af30d4c2b0c1b706fe1892274c4e9005603c41bf8ee71dbe0d4c33f8195085a064412d80d689e7132c78282090362273c7a58483123a15e45ca8442808b011432084cf0c8606ac2bc8eab031e06dc55487291e02131c4c88f370a2a14e40fd81f9018a0f7c04080610ac204c412a81550b3e1a5409f8e9d1d5a1a6c18c85a50e3e13ca34ace2b1a4e2f5c59d8e328c83190408f8643008a0be40088eab023600ac7938f1f0d2e198c6aa83dd00a23c42339c2f7108a0f745d9405186aa0142338c3dd0ccb080c234464587ba3aaa321c4d5008a37f426a82f900221334022811b0b7a3a72320c0451bf913a60158edf09d2189231fc02b0c5d18e618c8a528bab05542e5c06f003d17160aa8ece8b7b0c640158f9d14a61bcc2d6c3550c2e0bfa2ccc3190de61ba42c7c2ff0c3229da2bcc36f06a2119402745678c5a13f228ac1ab1e0207ec13082dd01ee163a27ec1590d2e1a8424dc12309d2223a24ac1b7147d10361ec8f98870308ac513875c808b0e041eb86ab06fe265c2068045099e36ea21fc22b087d10c6788871306aa14547bb440d8bbe0e021cbc3d508610e061cb834f06aa0e0418c8045081a0f547d8440d89aa35921cbc04509aa0e0418c837f05fe1bbc78386eb1dc635941ea85c505e10e0602284cf1ab50b5632d86ef1e0e))))) (q (q (q (ReplayFast.packedGroup 6 0xd3c216837f01ae18543124503823a046c6e7441b87ae19c21e3cf9d0c350bc6263835b086a011437a86fb1dc63c1c1788ae7078d0d2626385b28643131c56e834880f3131c1ea83ad15de01e2173c32108360b9c2878d490986135426385b31aca1b6464942e78e46140c1738d488a07140c19084d50e46352c34a835b005e10d477845038642135420d83e7098e014c01580f10a061cd431745038642135428147238836131c2d98c930642135420d80f10a06131c2d983e70e461cd63eb871711711c8e19084d50a0619c228ac4c703562aa40c787290a291c7e1608d2c8e2f124408146d987aa19c60158f9d0e463c42190c3211a39031606282e28643046c30283208cb7020402443219a3a106c190811b0ac213f4316802b1a92131c2d98c928ac3352426385b315d234ac2b08c9287d300ac2b343218642143c1ad83e9023619c22a5c0030c350c8620d85130cb6135c2a5841b0cb60c841b284c71aca0f5430d88b91f3a1b64378c12518010c86289841b0cb6135c190854b898e046c3c9805d146e2192190c41b0a26196c26b84c71aca0f5417b886711721b941f68f07061e0f2c1898321085a128c2a586d9872235222a5caa71916152c3a18c008cb713346ad464386b6143c26383468c731a0406b405f836e017a314c4c7005a0d1a30dc4c70ac9152e1a9854b06a1177e26a8e6e8b670e447768a368ac328dc2b082c08acb1c4c37485648b3f0f5c26386e70e22159657982f48a630fe4484452d86a60e0c1a7450599662c9c03c44b3997a2cf403c448f81960f3222cce1700220f7c664443f898e10fc22c84cd19ea2e4c03c445999d22e1403c443f9cc613347374375898e0dd220dc0111a750e0e1a68919083609fa1bac4671f690d266478079965a0e4451a403d898e119c5ae83e2802301e46d980790022135426784d3007a0d241ba83831b8620dc378438386ea00f400884d309aa01e41c1834887770d6c50986e30df201121bac03d00f2369a1a4cd011a0e342c173c50f0c35031625784b706ea22ea03cc2e70022133c269811f007a01e46a9876b1d3639dc1ee802f0632264c17a83850dd23e6c3a8407985ce004426a84cf09a600f417c80790a1e0d6c06283e7005e0d2418c86390a0a047436e83dd102e20741dd8375095e0c9a1a4c2e70022133c74e40c580f20d6c28782e70022133c6a88319005e1414529811d0e9501e6173801109aa133c01e84c71a862d6c73d8e7507ce0f7418c82f50dc21ba4769830100f20fb473e8349004e00ac6308ccf03562aa40c781fb03f20314535859e86930be40018f9b102e387421f832a85cf004426a84d3023e0b9c39d884c85cf0fdc00884d5099e134c08f803d06921a1c29a845906be0d6c1b28be718c60b9c0d58aa919a214e412d802b01e23d4c744445987ee2df42b243498692177c38686f90c522194227c02f086a143c77543499aba352c18c802f086a143c1ad8348808b00bc2d940118022113c6ba844f0022011401e8cfb1af235cc26884cb1afa1c7c24786d8889f0044022803d089e345c3b58dfb1bda0f74265802f1bf20c6417a89930dd20e147cd8780889f0044022844f07ae2174426444f9a361344265864f0d0a3462008c045098e004422c8d031b6213442658db51b5e080c1ee8319089e0bd42598d870dca05540a887350456190a22cc0450022116408d83d70a62123c17a83190a5914c629884cb09a20114008811b007a15943f783190eb61b62298c0450022116408d803d1b4a123c37884e70a5b16bc412448f8dca3c1c2964459807a340468384d10996342c4228d0480231164008811b008a0be432d85310632123c268802f0a5e294c37986e906ba0bfc17a838507ba003c63a448f808a0be4017852f14a61bcc1ae82ff091e31c2298c11b0b960f7433184cb005e15a478f861d1e2214c4637466387ba046c01785691e3e1874788853118e1196e22c80110236011417c8d530a5e132c37986e91aa229dc18c835d05fe123c61045318cc63bcc02844598a62004608d8045007a0be422c865b1cee350c2688e7b06320f7417a85690dd20044630465b807a212a22cc045007a116434386290f1d116601e804502360be43c587890aaa0f6422c87170ad2132c389801118c9011601e80450cb635d467d83831ae51d4e1ec83ca8cb701146fe865b10ae196c1fb804516fa19c62878d19099a186c68f465b808a1dea31cc35b0c710d261a48ee50cb5186e1ad878688b3046c01e82f91d0a35141ec87170ad21c4c0088c62808b011422c45e582b22b8222cc11b0bca1164287835b005e1e1c3bc8d0288b3179401e8da108b23402008cf9d002111661ea820308b117962f2811b005e0d6c30286390ea5179608d803d1b4234046d483d7099a368c18c875b05e9123e1c2801086bf0fdc1af4045808a11a608d861a808b011401e84690ce2350a234c11b007a0be41fb83d50bbe11a4433871304060d947ce800f183d011601e8e790236011418c848f0bc901161fb803d05f201141eb8a0115f60d943898f9d001e31a42668c628e3b3a442668e828e071c0c38e488587ee1dca441ce2310ff0f7c66a487d9a4a0f7c6454879870a189243ac87509a6135474648759be213446fa487190e2133c26a8dbc90e335dc2668d7c90db35cc2678da290cb34542678d44904b) (q (ReplayFast.packedGroup 6 0xab608d812f8a1e0d6c3144125807a38ba03cc0111cb500f601e807909a6049419d812f07aa00bc6ec811d055904be19d812500f21344269812e85cf17ec45c42ad85ce3c42097cddb023a00f432785ce824b0cec03c84d109a600f409782ad07aa1dfc3848ee302760bdc1ae873707be0492156c12f067604ec03c84d109a61ce2097c12f00f2134401e84c7055a0f9c2e786d9117104be029833b00f21344269803d002237a421a80f107aa344c1f3812f0b5d0d2e08d854a86770ab408d85cf00790bee373871106750b9e001845b0e650ab603c84d1097901e603c82ad007901e600882e700f2331c17d803d07be3854188c11d0b9d0c0e21a834b1e8a3dda156c2fb098e22e41bf81439462173a069c11b0c5d01e601e82e700f2034c26a802d098e1cec0a140d380f200f401684c701a6050e45c861b06fe28c400140d380f200f401682e7098e0f5c1e883d31a362b9421a80f10236000c77387130cfe1dcc06b80d307da0fcc138830f0626128c1ae83570ea901e601e82e7002201e426a8e6907aa014c69c83e70b5e10d4078812f905a17443eb407985ce00446f2811b007a0b9c00884b30b9d00f61738079007a134c745403d825e0d2426a84d305ce00f439d861b028633c46488515181e1d1c28c4143825e135426982e70e76102401e8458825f0b9c00884d309aa39a418883d51a720f9c1568cc707be385408e84490e3239b437b853904d217fc62c812f036e009c0a181fc855b1b6420d4079855a0b9c263830300f20f1c43a8df119560f5445c861b07be17ec6e88c41023a1d621e3c2ad060601e4173844d05ce0f6c30d86330d32199c26388b90936132c26883df0bf6159c30a837510fa0f1c62446158f12164636b8c628acf0b9c3c5878f1c4a167c27e449b85ce3a2a226ccd3191613441eb8cd70c36080c3338ef7024a30221bac159093501e6173834900f232c455684d1089a32d4204861b07160e3c1ba8c8509e61d1c60285198f0a1d62190c4371e1501e603c811b06920b9c2e4861b0cce33bc26884cb09e60c842b387570d2e046c00184fd004e1bc428c83808acf1d64609432186920c846758c0d078f080c77b407985ce0f5c1a4807909a23242181c2ad05ce131c181856710ea15541ea88b907ce1b641e34567855a159c08d83c68acf0c0c17383db87aa0f5c3c74303855a0c0c01e83db0812116636c85b287b70b9c1eb8d1b09a2193a181c11b0b66046c15682e7098e0f541eb82fb09a213cc1ed8aef184e28dc012837f0c5a189427e81b70e3d0bee1eb82e71ac10ab6173801106060ab47268ddf09a239441ea800f1a6615a462a42ad8022379c173859109a20f9c26580110966003c22c85670622080c2e482ad0d2e1d5c3ae89e50abe15740ca827d0c1e09040c8818f03f607e448e8a89135624944d98859053e13ac17d4567823600446658c5d1cca0f7c01385671c31116600882e70966322469b83df08b2348a2c8c00f0022331c69c8de518b20f7c08d80271c2a1b5c3168e6909fa133473044b387ae1b6c2688d3888b3172427e430385ce00441818e4d1bbe34cc26884cb02360f5c0158e511c9618741ddc20309dd0c0e173801106060f5c22c84f30e8e0eec61f802b01b61b7a1ddc3d7077511660088de50777046c2d9430385ce00446898d39023616cc26886da85cf0b9c1eb83030776130c287850d0966116430d8e950a72000c0d5802718cd12ce25983bb05ce11642cf850f06061644273871d081a37ca2c8ce231d0613f46f944b385ce0f5c1dd84590c36143c26183031f3a21fa22cc3bb0a1e0c0c0088e4e87fb14e41fe85fe887f14e42ff8cd107fb06540db82e887770ff418182e7087e0eec08e8882887f0b9c2c882e708b20b9c18183fd07ae004421f85210c5e395401385390356315221fc011001e377c62a81990e850ff61fe82e707ae131c45c84b309aa0f9c36c843e89670b9c1eb83fd098e22e41bf861b0ca60c0c21f811d0002046c3c984b3058206dc7b944b385e2374221fc6fb07fb00441738303087e13541f383fd00a614521fec3d70a260de41fe881d06b60d9462a43fd87ae1bd41fe8c54887f004430a863e87fb00b4587430385ce0f5c00883fd0a1a102439a83030692186c67c86990a7217fc0ca81e1087e14543a18c10887f09a456084c719661c5c091812719ea10fc0ff815903fa12cc4b4822b04462b342f682ea860714342898011060613546648e730a721bdc3a543038a1a00446648e73060614e43a5cc5b032a1d0e01387228e6b0b9c1fe84c308351c8e1b280db0c9b193417b45df8e261ba478882f506aa0c4c1a8830f085a3b1a282c6a102810ff617383d70a260ff401e83490a0a1554188838f0bbe040c3eb805d0a2a1d1c07887851821017608d805d09ad0e062aa84c7024a1cdc60a8381180d1c5e2aa8cb30e9a0494608450587fa0d24173803d07ae131c28284d50e2e22e428a87470f721b6406d8c128e2f13541a485b319e914161fe82e7007a0f5c26385df023622e436c85048df7116417346f586ca009478845df85ce0ff422cc59f09890ff617383d700220ff42aa831107ce177c08e84590db3014c07887170fad1a5607887d68bbf0f5c22443fd8022177c00883fd0c2b046c6f343fd85ce0f5c00883fd1bcd16ce01580f11e3e3c44340835506a2) (ReplayFast.packedGroup 6 0x2e2400a412f825e3552157c2af0c110bc654f81ab1e01050e4b681c5058104be007812f024a137c0a184c31bfa2dcc54f8c7301b6009c1788cdf0af236ca178c61f05e1050e09284df09c604bc6fe814313863b8c178863f19bd0bc6289800f07223bb45968353153e0d5423082f306fa0c4c173c4a9096e100418542ad896a12b42084199823a18fa097c12509c604bc2878e78825f04bc0a1c11d1c5d04be2c48e78824b003c26440c183561e8409c81f9041e3e040c540778d7e0304469405d9eda234c11482ea801f0044007405186aa01da007c00f1b3601440078d0880a3014408d800f00ba04bc092882507ba152c6d884cb1b5d04be02e800f005e009c015812f07ae050c1a48c9f09e6300a0a1c00f025e131c64d8da505ce30ba097cdb11b4213cc6184125861a0f5c0978125061a0f5c02e80510236047c00783e9055a066426883e70bc2050c21a8f770e120eec6e3414387ae139c028800f1612206c160820302862ca44d9859f09d61d5c2ae42ad87ae36146c484d106063632092c30d07ae0174028811f001e0bc409d82ad0692327c2688ca3040604942cf86670d321d5c77b8f8707010ab6178830d07ae0174028800f07be0ab464d830384061172178c30d07ae139c02e8051023e003c26382ad0aaa080c0a184d7024a22e427781590cce1c2464c8ef70efe0d242fd8c2e855b003c1568198828701443ae8699024904be028811b098e000c2ef405d801e01741a4812f00563282097c051061a0f5c1a5405d861e0c32028c00f1a12014400784c700ba0f5c18184d311720dfc09781431b4904be007805100ba0c0c26982f107ae13541f38349193e00ac28a812f18690c0e007805100ba0f5c2638d7909a235f445c837f066200bc21a83030efe14443868d810df209a41a289cf06ba30aa198c051001e35e4268805d07ae35f41f38d730692325c01584f3185604be3a387850a9501766ba84d31b610146289800f098e0144438855507ba0cd409783e710da22e4092834900ba133c1ee800f0a2a30cc3a3833080bb003c64b805d1f390cd66ba84cf1b5d014628984e7061a0f5c028855509ae0f9c1878349001e14543a38c3706631e143b2430f825e003c6d34051801e0142186c00f1b650bc66e184d51af101460288d7a855b13446e34199801e3702097c50f07ae0bc2092c3d70c35014626a8dc6807b0474788400f80a2047400784d509a6049401e80111a6a396472e83dd0eca315c0d58aa90a72063c0fc8e5f036e04c438c8a7c801f0044092800f1bcd049601e8d55001e00f46fe8051023a003c01e84d3099e04943b583dd025e0ccc01781991e2206ac5548355055a013c12d8cdd01b203c431b412f807a014408e833b0b6639da092c4d507ce014408e803d06620c34286864500a20474198803d024a1d94187812e866300bc321430d89aa00f475584d507ce00f41ee8125061a009c187851518150c3e26784d3069231840d582ac825f302c0978aa8861b014409ec11d0c5d04be1348ce4824b014408e84c700a63e74078802b0dd23c7c17a866b06260c34187837f07da242c31280a5036e04f44bd891480f30c7c529405f8022348c64383491a49014602f802f00a1017e092805f00a201e401e83df19be0f7c19f855507ce0ccc007803d1bfa134c28a8379025e0f7434a81998c863c441ae8c70825f00f46a980f106b61f4c321405f80a20ccc03c800f007a1dac02f851306b60f7c0cc812f01e20cfc3e983790a2a37f2097c03d001e04bc3b5405180f200f426380510aaa0f9c1988d271c3a2ccc1ee8349146e116465d43318aaa0f9c19884d300f200f41ef833f0a2a337c3a3855507ce00f46aa83dd066a39dc63087850de90cd607887d70b650cc603c800f007a131c68b8b210f0237b41ee8459146d06663c084d50db9017e6e984d51c61014601e800f0ede37f2007c199066200f4028805f001e00bc08d862d0c3a190c34b8661066a080c1ee866313ca1d7477b8f11012e132c0ca815906aa03640278c6e866b354c27e873e8663017c017803d00a2003c08d84c707b618b427e83470b95003e08f8011001e34d462b833104060f741a1433186ba0f1c1ab850f1dba192432586930dc61d0429382f280bf017c01e805107e50ab62638191031e105c13084af09620b74040806106620c320ccc03d00a20f6a02fc03d00a2047c008800f1a6a315c013849b007a0044028811f001e315c661811b078e0d5c0cc85e507be384a028c11b005618b434b862101e201e401e84c7072e01441568335032a27940918d5302aa132c02f8d5109fa349a028c397023600ac30e86610c5a1a5c01e84a3089a0f742b48f1100a23182251c03d1aa90e5e08d802b0c5a1a5c31080f100f200f42638397055a0cd42e5819509fa048c0aa805f1c6213447164397823600ac316803d094613f42de844d072d128e01e84a3089a39e2251c11b0ac201e601e80788937046c30e86610c5a1a5c00883dd0ad23c440288c5686870d741a1444d8056046c27485b3012215e2224c50f1c45102604082dc867f044c08081c305810cd608d802b1e3e1a040788191031e096c0db80d70c4a0cd419f862880bf05440a7821900bd0fce66f83491cf10d1e1ad850f068d0f6e66f83df1c5d0f1e72e84cd1cad0d5e72e84d11cb10cee73b834919b9))) (q (q (ReplayFast.packedGroup 6 0x2732121c02101620f5c05684030486363c70d8e2707ee07b2121c02101620f5c056840304860fe41eb81ed1c45090e0588d911b0a360c219851107ea20d478541ed886a20d42e740e3823a106a010c6ab06fe0f5c05681ed004239c43118dc880430f5c05680210486038c6cf4243886e3c746cd402187ae02b410e83f90c460f2438587090cd23b2c77180a302820bd405380a902aa0c4c0108bde83db1aac1bf80ad07b60d541a8842d1b16257470b40ad824a07b429c85ff03c209a417483d709c6137c05682430d56105c1838309071e0e2c51c81c9109e17642e982cd05a625a4216843b03fa3ddc26081ff042e1c242b1856b0cc2105421541ed824a138c26f82e9015a090c036800f0d56105c1c7837507b60d540f684ef067d0f6e1eb8a0105ee1b9478383db07f22d846c843db96c2391a1bac0ad024a0ba4355838f082e0f5c27184db048601b4007811d067e0f6c0f6835514020bdc1fc86e10dd21b9476586991e0e2d846c083751b7d07b61a881ed0823118c22143db801e049426d80ad05d21aac1c5854d00da105c08e833f08ba0f5c26f872505ce00ac60a43579b8a11a46e64243801e090c0368417067e047422c433f87ae19c467742e9824a138c056841106c2137c26d8d2b1a1234746b3825d0d2e1a841ba8d5a84bb0cfc31640ad824a136c17484e309be126c1eb806d015a128400784bd04ba047408d83da84bb0f5c26b835b1be60d5c5b08e9304ba3a0c385821d02b23cca1abce291d120d5c74c44d79e1610dc6d685311d3112f609284db05d2138c26f849b07ae01b405685cf09670474251c11b1bb112861f484ef0942128a056c0ad07d20114251ce8f1b4a128c7104045801e10d40228f0b06ba04743c98a9f1899126e0368d61093635240178d1d023618bc2888d6885d3049426d84df09c601b425984bd0a7209a42ff8195036e13a40d8846907ae13cc1748dd1023a135a174c51505d2164474245159c4e361471283f9140d135e6b98dd11882135c6fb44f387ae10d47bb87091dc60bdc1ae84f3023a046c61e44f3805e311462785e518f513a627784e91d0238841748df089df047408d8dd689d300bc7038e390bca3aca25ec3d7015a14e413485ff035606dc3a3807707ce12f408e87b901b6313225ec4bd1d1e36947108c6509af28fc0138ed6897b003c19c86331b823aec51f84588967049426d84df09c601b46b0849b0a7209a42ff819508d206dc1b08d6507aa173c68a8d4505d23492251c11d0a610ce61eb87130dd21ccc7bb833905ed0f066838ac7073d0d8608e811b1a210b9e013872483db136c26f85450a7a07b41e08f8d05ce1542114c22911a509761b08e22836708241b881b30cb209721a1c5eb068512760d889cf04120dc42e685448937003c12180ac867f0fe43368711067d11a67b78192868715d42b78467068511760d883710a811046271800f0822090e1cf8eed0485116659e839f1c71105e1eb8391165a0d4c1aa842d082d11362f5857484870e7c0d682d305ca1caa059c2430165105e3be8f7687e702a405140ad801e0e7c056800f073e06b41f9441180da35821f9c4b5097e3c044d043e99d16144475e4045886a293c02243db96620e7c6e843c7977614445d843bb8a2235221cfc1ad142d0e5e21a8e28870334c42888d2486b7372c2888da6868f137c264434388420f8a0dec6330d320dd2036c1bd024a136c26f84e3068601b41a3835b0a1a0e047178ead1d3a3abc10e81590a7205040ca8f208703049426d84df09c60d0c036811b07ae172434b86a106c20dd475b8eb506c712542ff436187ae39041fc8a0107920d543898b2d1f3a32f21adc11b0e660d2c3198e2f1d5a0e7c74e434b87ae14ca1a3c11b1b7636cc6c5815907ae14842e48dcb0d2e169c09141bd824a136c26f834300da0d2c0de83471cf23a4c74183d706af0fe410e815907921a740a041bd9b4e06f46d9434b824a138c71781bd1c450d261eb85c686870d0c6aa434788d201b21a1c34300da046c0078d090692132426f84db1a56356c6b3815907f208740a083350d42324c38886e7068d0d260de8d488687003c063433f891e290a19ac02b01e20d1478f41bd80da046c302412f805603c431c8f1e80db06f409783d70bd201b409284df0a260cd408e8e0b067e0dcc2ff81b71af628fc1fc849c867f14cc48483f91ae50cd6036812509c637620dec06d1a3902ae58b8a9f187501b6097806d07ae0cec09284e3001e0d0c08e8521037a0cd41fc821d14020f241b083630e1619a43a48a430146161408580f301ea02ac3068a28866b137c1a441bd801e0cfa036c12509be138c097800f1a5604746b38d0907f206f4286850f1a920d2c1e487650e1619a47658a43147e03bc07881b7066a0e44036434b87aa35946b485ff04d201da0dec1251a12137c6b384e31a5604740978ef51e6219ac783862b1d960fe45218a3f043a2e042c280f301e203d40a085fd039e1e3435d81bc816702cc33d8790868f0e44596835306aa10b41a382f286932e5c54f8c7e868f0f341898b18819b1f5c40780cd017e20b45a587b8868b19ac0524343967a2a7c627433b801e009c19d433f96262a7c61b433b8eea27e4391433595822a7c6084331804e00ac608430f83fe0252186c50d1d2903260648002861715cc067856e8607) (ReplayFast.packedGroup 6 0xeac7a780cf19a1030e3208862812b046c028c03d07ee11dc0108afb0e161c243898ecb1dc63e743ac82f506260c6c02883ab06c632e45ea8c4904d2273c062405180c62bec3848ee305ea0c6c189862307560dfc66c8bef00a231aa031cafb0e123b8c17a831b06261c2c7698863001e252c31183ab06fe33446318be700a30374360403d807a018c04a80510186008405683d707aa344c69e8a2104d22b3c55240c380c6025406183f9007a014405684030042003c1e4871304d217fc26486d30386052c08081fd0192038e1f3856b0caa2de2064c9df129a20ac06440c3815a003c69f8b5501c637ac1eb8a9f04b10146056800f1c3601440a083f906ca2c5204ac0ad0e2a030c1fc8095023602b401083c90e263e7466480cf838a17fa061c06305d1025601e80ad1c2d018e056800f160200f470b40519b9e2cbc54f8c46807b00f41eb80ce807b00f4013802f004202b4007805100c62d1c62a8a9f07fa377a031c0210b921a84028803d015a09a42ff81b71d9204fc10c81fd03fe34ec031835514020bdc575830e80c7139c010834f06a22474216843d0796018c38486611dc60bd42768095012e0264061893c80a300f40178021015a003c0288e4b1296394c1c7821d0d423d0c7644051807a009c01583a7071e1a8401080ad001e01442ff81b7147e0cfa1c7c0ad0dce1c4417b8355071d014601080ad0b920d9c34b86a10cce14e42ff83c7032a06dc1878a41147e219c5f18ccd00a2317a1e3c5ff092a34fa1d3c0ad001e252c731430f84d217fc0db8ec90432027418781fc807b04740018713007a0d5405685cf079610b41a88e4e871f04742e783c907960fe421683511ca50e066e384131b91090e1218d8885870b0c175437587ae3e6c21843678dd21c4c2e3434b829a3d940c7433f9bd62d5454f8c5e86431434291430996be3a041cf8dee85cf2c5c6e2839f1afd090e57f839f1add050670a8b2f073e373a071cb55061239aa06ec4a705c5029e25383e2804305040718021014e049427084d901ba340467e835b023a16220a0c0cf01c7003c26480e30042029c27084d90282047412186871c6d090e053802101c6138426c8141023a362a0a0c3d70b9e05043438e8282830d6c1908dac81c7003c01080a7099213841eb80ad01c501162f4804481c7385c1888e4e814f0084056800f099213640538d3b1a1203766b48d5b086e214a053c6ab06fe0f5c010800f0992136405386231b9636ec21b80dc814f0f5c010800f0992138405680a7023a1e4c281839f153e385419d8c46814f0f5c0078021099214cc27086ab015a385c73980e30e32332417385fb18b500860538d670042029c0a08dc9016202b420183d705d21a1c1fb853503da3a64121843710690c261cf8dea860f0f5c3924141814e359c355837f07ae029c0a0862305d302b473842598676317a0a0cdc9014f029c0568403028202c468483f904b220d421b84351a9d09661fc8d6917020eec784414187ae029c058800f004202b4201814107ea0f2438587091da63b8c50f82f5063207b41218835086e3d3c744424387921c4c7ce8beb1d06335426e81751f4d05061eb80ad02820fe4121883503da10dc72a424387f22424739817d8a22393a0a0c3d7015a003c6c98307160a17a408d8d99073e35c2053c0a7004202b42018d09019e05f46b483f9086e3cb441a837f069e1184221848713a605043ec417d801e05f426484dd0c6a357a0bec3f917023cb4389837f06a60d3c7ce84610886121c4e98c92828303c464940cf815a34ea053c6ab06fe0f5c19980ad0806033c1fa8a0107920d543858f0706a23b4c241865f08860c54225846708c6119405340cf819e1aac1eb8333015a100c0078d9f160e2c0c5b087091dc60bdc17a8355074e0d4424184430896119c231846502fa2d8478380a702820fc41f7870282fb2c1408d87b91ae2036c54f8c2c82832d84386867f1e0e10dc2908ef506ce036c78685c311f5029e4158a2d11ee3bd406d80a6819f1aac1eb80ad08060fe4500835506a2120c221844b08ce118c2328a2d11ee0f5c0568403105628041e487091dc60bd41d3835506a20ccc06d834b014f145c1b387050f060acc2dd85c3145e05f44ef4021804202b420180a7019e04740a08d3f1a1a35b46a683f70485050608e80ad028233fc6878d0107ea090a0a0c3f9043a047405880ad001e09640a083cf07aa0974350875f147e160c0db85a3032607ec0fc89cd0ae610dc6b54141823a0f2448486770e160c4c18d86691d960f1c05185c5028109666a08d3304872e042888f08819f02c42018d2319fa0e046928d2f07ea10d444288351e11029e01080ad0806090c6b38d09001e029c1ea83cf07f2087408e800f04ba1a843af8a3f0b0606dc2d181931aca07e42b940a787f208741e4870b0cd23b2c3a480a3147e05042c180a7036e05542d189b7031e064c0fd81f904ca272412c83e708ce0f8c2b784bb019e069c17542439a5600861eb80ad08060084121811d05d20c242e78daa861304741eb80ad061214d457d83f70e262804484800306aa116c74c8bef0a423e740138e8f19b21a2463543098b9e394a174c11d01620f5c05682e9060e0fd41ad8908860f367c2288d9285d304741eb821d07f20f2438587130cd23b2c0018a43147e06dc0c981fb0196)) (q (ReplayFast.packedGroup 6 0x474003823f0192057c13a826f0d4a1ffc40886c303ea087c4054047894a07943cf81e710760ec40f181e105b201fc7b5804680ff129c25287ed0fca0b7c16c81cb023603b43de803304f6066c358860b00fe001400380bb0f6101ee25282d91ed501661d281cb0236047402c82a503761af435d860b0d9e1e3403d838908fa00cc1fa87ed034632b2090c7af101202643ec40e38562079c17540dd8832176a06ccd6708263592065c4df047903260ed82ee818b134c1cf40c389b60c8a00fc081003d03063ab8f98815b134406340ab89c21c02053c61905e5025626e817502a101762f58544807b3cac2d6402180ba008401e809507ae17a46d3405d812a029c02e802107ae0cec355837f007a003c285865107ea36ec4a580aa814f017404a802107ae1aac1bf85c9007a142c32883f51af636ec206838080bb02b401e8d9a8043017401080c1007a003c13485ff0a72132405381ad162101760078021007a030408f805d0a720f0412181ad07ae04742e78da481830174052c095001e00842648539032a17fc134803d014a1b4c0a581fd03fe35ec01e811b024e1a5c34c8f270672326a052c09507ae00f400780a51ae60c4412140a5812a0f5c052802104d2046c06085cf007a36ac6d283f5139e0f2461787590e25030604a83d7014a003c0108539032a17fc0db8269007a252c27489cf09e6361432e8da2814b008429c819504d200f40568d9319fe366401783d7139e30b406d835d0c99025601e8d0880bb003c010803d012a047c26482690bfe14e41e081ad1622017401380a7014a090a053caa50296082c0fe40a5823a0dd204ac0a5004202b400780951602029c1eb84c904d217fc20186d30386052c08081fd03fe03041fa83c90e12198404b80d901c6030a060c3d7004200f400780c10d320d9a053c00f00420254580803d1a0e1d8c686849d07ea199460b4095804217fc0db80c5012a0f5c01e80a71b1235e423d8db8814f02541eb80210b921a5c29c8195001e00f424e80c9048630ac08e80a68193279409381ff0686371a062c095001e252c01085ff04d20f5c01e800f0d5617241bf8a390d2e17642168f1d0181030e4ef88f7017e2532060c539032a09a417389e506ad029e0138374812b008401e800f19fa341c3b1849d182e009c04a849706320fd4682894b1a19029600780a716020292059cf751ded029e056803d19fe0f5c010800f014a252c29c8d831ae2365c0ca836702b22b62052c0ad007a33fc1eb802104d214e46b88d9908d206541b3852b1b390256013812080bb30d45888a9e80a31c4c37483d50b8d01164fb896f02d6216c0d182c2807b008401e804507aa01740538051012a0f5c05280b30f263594060843508f20c646ad40c19a2a28841348aa4814b00f41eb80a5023a349442b8d28814b0f541eb83f7088e34546a68d251a8a352c10e8319014a1afa053c051012a01141ea83d7079e00f40078f4f0992029c08e8d2a814f111c6b280c11a29014604a804507ae00f41fb8021001e029c31a8d1900a20e1c79a8497023a1afc2ff81471a5101460138050814f01141ea83d7079e003c053811d099213741b080c11a59029e04a804507ae0f3c01e83f7001e125c0158027014e291468e80c18d7e084c27b8572814f0f541eb800f0c9e309c57780c1075901760538021008a0f5c1ea800f1602017401e80b3888e3522053c021008a0f5c1ea800f1602029c02ec11d0f260d84696853904d2068c0d4805c814f003c010894b012a01141eb803d07ee125c0158027014e10b41a8835306aa0dfc32b86eb1dc629dc05940a7801e252c0f640a582aa1d9a04ac04507ae00f41fb800f0236111c0618f4f012a351418c8863102a11e437586ef0056032c779866b191602940e2821906950256007803d1e9e031404a803d07ee046c24b802700560f441e983d507ae029c216842f01960d441a9835506fe13fc32b8efd01b903160078b010189030e06180c9028107b623c831b014d0506056800f01eb139426440a788f20c6405340c9807a01141eb811b088e352401e8095007a0fdc08d804507ae030c24b84e707a20f4c1ea80c5019210b421780cb06a20d4c1aa837f09fe195c06ec66f062a1bbc10d866b0c563eac27886790cea1db438d85ab0c1a1602064c045018600f41eb80c507a20fdc01085b9079a1c2c334874900c634aa062c3d71acd030e01e811b088e01141eb800f1296031469280c31a89031601e8095007a18d401e83f70236003c24b80270056252c1e883d307ae029c216842f01960d441a9835506fe13fc32b83150dde19ac7d584f10cea2b7c38d40a792ba0dfc6118bb5084e323a04ac31b05a9011601e8685015a003c0228b0108060fdc43380c5012a173c0f6882b08be029c2204095808a025400780c9099213746318def16be2a7a064c045012a003c1b284c909ba0c22059c5391c0a06ac63d406387ee087452185850b06028c07a80f30165014656e8d19153e308a022c03d012a0fdc05680c5008a100c028811d10560f9c01082690bfe11a403b8dd70bd23742022c0c5007a2bec3858ed310c60254007894b00c6130c08e87931c3e37541cf804480c700f457d871307ee1d6423b8f9d00c502ce05985fc818b0eac01e4095812a046c01e83f708ee00840078afb0e161c4c7698f9d10c6) (ReplayFast.packedGroup 6 0x1ec411a8099011e087a05dc60d0216202c4088295023a068441e82370af60884047c6c30da202fc13980ba810b015c0fe807f808e0104005879304ca0624175820b026205a412987b100161e4c13282eb008e01040c4820b026205e43ff87ed023a003c0fb80830f3e039c3de80330116306a02bc0470082002c3c982b100f60bac105824700ae204402cc1890261015e005804105621e4c023807b05d6092c41e861100ae1f6c14c805880f7098441040598fb6042c02082b1008e004c005879305d608bc105824b048e1ffc41e807d107e01641348189026603ec26a85f080b31f6c4088aa9017e1ef423880ec80af0ac4080404780ae046c02c8c9700b2046c3ed8aaf023a329c555804700260104005879301e601ec175822f0446202c04c87b104ae093c129883d0ffe1f9403f826d04ea20440c487ec80ff046c08e86311ece18ec3548f550d8e058410385a5044101f608d82790ab21ab47b3407b8fb6098440880bf050a1ef202cc04700161e4c02c807b04460bac0b7800b008e1e4c02c807b04460bac02081450fca08ac00987ff04720404130881104d6046c3ed810b053201f47b386cd017e097c3de85b90526180c537884080fb03c457e407b808e004c020800b0f26046c40580570fb60a7c03d826103120bac3f6822f01fe1b2436286a90d5e3d5403e87ff04ea066c102803101b6051a03ec22f053e046c08e824f04a209343d8883d0fca0264308815f02c201fc00284eb0f3e0cb441d407b80b2015c3ed880b008e002c3c9811b00e60bac03d815109c613840fe840304a220d441e809f0afa35fa039c16f03f9015e08080478082046c08e82b703861f6c65380f11add004e020800b02360474009879f03be075c41d87ed008e01f415b81c30fb6329c0398057187a20a40d88a5080fb004c3cf81db0fca01040eb87ed0312011c03d881100161e4c175828f0f7a040405f87da80f7046c16782d704a609343d887ff02021f6c403808b011e1ef4416846b1ed5011e02080130f3e076c3f2800b008e0b3c0b481c8808f004c3cf81d70fda076c3f28129035201040c481df10761e4c07181fc802701040058793023a011c41d81d903ba1fb43f2807b035204a40d587ff010a020c25884a9002605e40b587b102060bac07687db05621ef4405808b013233f203dc04103121e4c02c814503861a2c0fe40598236047465380411ade03c43ed82b70201011e00583c5010a011c4e7854e808f0cb400580410f26046c08e826104ca062478a82eb0fda1f6c0ea87e50026091c0b881790f62202c04c8d6e80831fdc02081d303a220ec023879e80831fdc02c800b0f26046c08e80410f3e01f43ed805503721ae435386c700f6098413282eb045e03fc405824704921f943d8800702bd03fe117811d043e088404f80990aee20d43d88257107a15ec420848b055d03e60b284711e9603b203dc7f7023a0164020879f00fa1f6c02a81b90b3a044400585ff0f26204405f87bd01fe03e441f860f04e61b44117807b05d503fe147818c80f71fdc02c807d0fb60474020879f00aa06e440880bf0f7a167408885ff059a01ec405881101f220fc30782730da208dc11a883d03421ec207cc16508e2273c076407b90221fdc02c80410f3e01f43ed80550bfe046c08e82b5044e21046538cbf0b3602fc03d8a6e80fb3c540c94059854a0a8c42087d50fb501063fb811d008206ea023c00b078a1bf2020c5ff0b3a1d14005818f008e02147a58043008206bc40f87bd134620ec2ce87450f26184c1d485470a3a20fc2f885f5094a040c3ed80590bc602fc4084059821a08bc10686d104ee1ffa023c4b107420efc1e2881f1076151c289851d01f220fa005c2d103960b64023800b0f3e07cc0f581ef0fca016408087da80b31fb43fb811b023a042c15181bb0d6e01647af80311e96066c29c827d04f620fc03dc1650f79016641d86130fda046c35b859d1ebe01643de827b0da2066c0ce8239048200e4289851f0ffe20f440f883f0ac6274202cc7ed023603b42378471107e1f9c13e819c8017011c3fb82d90396047400587e503d207c43f6883b00b21f6c02a82a303721af43058507006200cc01b87bd141a207a005c2d102020b7c0058155008e1fdc0e5811b023a1f6c02a82a303721af435c860b0d4e01ec653807d02c6057c0a783af09ce09042708819084a20f2005c00700161ec203dc0470fee04740e587db00aa0a8c0dc859d02220b640d187ed057e2acc03d880b04660504368407b8fda011c3fb811d03961f6c02a82a3037216740888ab300f607d43ff827504721b4203dc0470315016602387f705a21f54083884108e61244246807b105220d402c87bc808f0b440f0804701fe210429c8606828f039c3de40ff85a2011c0f081e50f3e078c3f281e71076184c08387db054e1fb407f81ed0f620264064880b04ea09bc0a387fe83db07840f2879f03c61f940f3883b0c2604443f682df05b2072c0a0800b017209040d0883c8173046c08e86d48017001400580b9103103fe23f82a70f3e04443f682d90396046c08e814103da1ffc11c86d10c621a3435486af01fe057c038819a83db0b643f681cb0f3e05040f687bd05ba039a0f6c2a70222046c019819b1ebe3d9c11980bf1016051e0fa8810828309f413d80bb907e2b2c3de407f8236)))) (q (q (q (ReplayFast.packedGroup 6 0x2c0238269001a016c03b801304c206ac50c804e811b1554009804704c2002c08e8269001a016c03b8075146638e203bc461069a111202dc00d008e09a4026800a80af084c26a8132809b015c0584013823a046c6ec80470016235c026804704ca09843c98013038a259402d822302920bac0f78fa680b70134009896513a60ee40e2800d008e09a4132826100161e4c08d89d9029a267c1ca81ef09ba0d3417589f504a6110c257845f065e00843878d75179a02a468b404d808e01340054013801a011c134826504c2096c00587930236004c0db8189037e0bac111805b109e05440b98b2b0162110c296838308c60dfc3f38543196219f46bc405b808e0034134800b00b6110a039c7d70f921e543e887a70f660234162405b896211841ce834f0161004e3c982c100b6004c00683fe80b7003402382690016046c25784b7088a0e741a7818f196601cc3cc4013801a1e4c08d807700b602d41dc83b50402004c05dc11b0fb21fd43ce8055196502e608d8012816b0b041ce405b80ee046c13f805b002735ec70583fb1bcd00360058487090612a40238269023a02c41a7800d00fa02e410580b502f202ec0c481ab1f421e640098cbc8177003405c800f141502e6023800d04ca09843c982eb0346286c0fc8130816b12a42528a4b026101f613282610f260afc175822304ca09843c982bf05d605a4105807d098e04da03ec79304c203da006c00b09021214259800d00ef08ac27085a0801b002c25984830f26011c13480b10a5a046c6fe811b1c16002c24384810906274c08d800d143a016e08d87d9104e1fd402d8cb2801b002c2408487090a011c13282610f26046c0c481bf05d608bc1118a1d079a1f6441c87eb10121c2c085860d054e15ec769880d04a2095412b87fd0fc61ebc13a81d50172026400683011ae101ce02188e880d70f640664059802a14e2023c11d0016064c03580590946064c0e181bf0f2601cc17582231ec2002c035804700b2046c03e85b9017601d403b8b89137e094427084e31192100c0768807019202fc05a83d90aae203470040c9996a03c46be407d8326070c0df879300e60bac111800b00d6011c02c811b00fa14e40fe8b890d1626fc127825109c2138c46484031532273c1e180830192201c08d87c501e61ed43e087bb013e15ec6bf40c98f9e1f843d987c70f4e1e5414d860d04e20322039c0e700e501f608d8cb71c06383c6c080bb00fa348207cccb301e235ea05fc0bf0f8503ce06d8c2b01b603c460240ed93321f3a074c2911f5902fe05f881281cf064c0a581248123046c3ef87c31062200c048880681c702d42ad8557100102ee22f840b07c902d640785bf106501663c98059038606fc042807b05d502161058077844607f202cc79300b2031441087cb010a084c26a88d300ee15bc2c684c8810b0474047882115522dd41f38084815704741f38085011f023c5ab8d26811f0f741eb8e30810b1f5c3dc80bf101d01663c980c5104214e40d180590416084c54c82b905d501663c981fd05620164175407d87b21a52023c1930f2601f40238821010a3e0203fc07f03f902160078137048e07f2023c047032501fe0e381c50f2620840628f8100fe08942a4407f9eda01da03ec193038a12cc3c9882104163e02035c1930016121c3594057888611841a740138952120c7d0806a8017015c0c9800b00fe015c41080130f263e041058059848e003c09b405780fe004c005805704ca09843c9822500b101a6032874f00d1015e132826100fe002c3c9805700b33e043d282ea80af09a402c87f700fa0a94151805680fb004c12387e500b21fdc0e782490f62043c125883d0c2208bc0fa87ff04d209840058053023a06e403e859d107e1b4407c82770f790166009824703ea016403fc4b3001607140c9800b038a004c111822701561e4c08d826105d635ec705807f052e01940f781491f4d01fe08d883507f237f2009c00b0f26046c405801300fe17fc04280ab13b205340c9818f04ca2604201860304a620d442087b10afe02746bf4085802612ca03fc0130016011e08d811d038a3762020c2650325004e405800b00a61e4c08d811d0026083c10582131f021fdc2ff829d008206e435c86a70d8e011c3f2823302be058410f8221000a139c2bb80b50b621ec441e80990109015e03f87da808f002c3c9820f04163e04094818e8083073c0e687e502521fb2009c80b0016014c3c980e903fa099402080130f62015c35c80470fee3e040c482530261011e3c9811d0372011c0e582ea80af004c3d8880b03fa010413487ff0462047436382210aee015c12b80ff107a02163ed857b00ff08ec420405783fa004c3d8826501d21e4c17581a3026205dc05a4013901607f402082650ffe08c4074800b00a61e4c08e810f00263e0417587f70396068c0dc87ed0262167413a81f10da2184c41d4013901607f402087ff0462002c029811b00261b2436286bb1eaa011c3fb81890fda04c413a8255040a081c41e808b0ab21ef42fc883e808f0b7c08e81b9039e074c0e887e510761e7c0bd83c50aa10106134826505420a7c42087db0926181a009c265023a03fc10f87db013a041424688348017011c02b80e900ae202c02380130082002c3c9811d00fe204414a808504160bac15b82b90fb62104085860d0176) (ReplayFast.packedGroup 6 0x2904439886b0d2e02f4163412f8042065408c8113022a045c4b28a7316422b5455c8b0b0152040c01580f10dd2042c7d9886880ff008403f8b2082530f7404341218232045c04580e106263bcc507802280030004183411d80021d6208dc00104b90446000869a80f3000403c410f80020cd2086c0011dd1042e0008ede820f000443c410380023e72080c001102903fe00085ce81f3000429740f78002111a057c001015d03ce000862e81db000478540e980021cb2073c0010c4d038e000862081c3000430e40dd80023b9a066c0011e3d03260008732817f00044e140bb8002131205cc0011e61000e0008002816b000476d40b1800218da055cab5160a0296000812e812f0c6c045409182ba056c58e408f800227fa046c355011700045294089800218b2043c0011e210216216825b001101fe08c8117051501f60f4818480ef05a4105837a80eb07bc0444073899e0e8a035c28d0be5017e263853c80b714dc2fb4059834605dc09a4055848a0aa2023c3d912fa3bda009c5eb1f1e174c242845f088100361ec875d13ca3bdc04b855f03aa09f40cf8f590565002e26d84c880031e4c000800b04d2004c00686d30bfe3e0402a8047041601fa02ac0130f26003400585ff1f0214e4000842d04d2175c2ec835306a228e4236853b1eda17da006c0130016000421682690bb21e4c006805503fa0ad40c88b250325015600585ff001a002c000842d04d217643c982b900b10036006800b059e0b7c7a44047823604746e884351ba50036009800b000210b413485d70bb21e4c3ea800d038606fc175805504463d840fe85e1049e14e45808a390fe60d4c28981b10a76000408d8047014a37b2023c11b086a35d4621835d0f55004e0058001085a09a407485d6801b17fc005c00d0016000408d8e0d087237ca006c013000210b41a983511f2a015c00681c5072626dc0c78047020a2592023c793008607ac7d082eb044627d2006c001085a0d4c0098057024a26d427184e109ba00347ca800b02360e74253849100be011c2da825700d635d47008de100b60fec3ec406b823601ac21b8d8080d7046c0908a1d07ee37aa02fc00d002600042168353024a138c7ca839d0922138400582230296052405c80ba808f046c023400d8026015c000842d06a20d4c005879309120034082807300be064c0c886d31316059c18189b5012201ac20e8401045607f2035c11b0ae201d47018e0f00d6348203ac571023603b407180c880e71384271840280bf000421683530026015c0fd8261091204143c9800d1f2a0d440058153133e05440df8189073a0bac182822f04a605c404382dd141a01cc02dc11b01f1011e02d84371aea38040238cac80b7046c7088d81196e011e078804680af09944c240478f9a1f742bd87e08027002c000811b023a377421b8dd28017002c105805f00261cbc12a8b0c8027015c0058055008e004c02f820b000206444c883e700b5015e0058055008e0004216811d00ae06b40d58a4b1f260de202ac07d0109011e009804700be002c1058001085a047402a835108ce262c02dc11d011e20c43dc87fb0ab220bc12b87ad011634c421b8d26808f01d402f8001085a047402d835306a2119c0c7836f08de2a24023843718a61e14698407580be002c1058001023a06b42698a3302660db40b4805480bf002c10582d700ea17c42f981ad09a6017c0b4813280eb002c16b804f0bea288402f404f841603ea005c7930016013c130826505d60afc02f85f50be6084c07d405f800210b408e846d00af0d4402a404f8016015c410849f0be1002e027800b0f262a92005c04f0016017c25484a5000210b408e805506a2292c0c8404f80021e4c08e826104ca0bac15f8055001609943c9826105d60afc00981a3009e063c0f38f7a80171e4c02b826104ca002a02bc19309aa084c3c9807500ae208417581a30271015e03a879304c2062417581e300ad01d613282b111a5017e000842d0f26047402f81a303520bac13280411f023b540e1805506a2262c055405f80f61e4c03a805f1ef6063c0f3872905d501d63c982bf05d609944c3405f80020474009804f00a9016e000811d00ab015471a84391c39015621b8396809f00042168793023a0d447ca8191031e099417581e503ce0b741be846f08ce011c21b8e3d18a61e5c4fd83d50f7e147c3f44047823a38b471a89fd1895004e000811d1c8a10dc718400d88ce0372005c2eb0346286c02b4001801a011c134800b0822004c005804704d2003402d80550002013c03b8a33023a110c22f82bd18a238ec1b2808f10390156009807d008d0006023826904c2002c2aa8075009e2dd4006805b00ee0474000808d00aa02d43e1882300721fc202ac00b008e09a40588013008e0994130879303460bac1058001011a002c134800d00b601dc2aa8075009e2dd408e8333017e1f0c02a83b91f420384504805301b6017a05fc11d016b17741b287b701b634c202ac7c3104600d43d140018026002c0238269001a016c03b82610aaa01d4519804f16ea099412d8793000204742618a8d1522314c62683210bba1ddc3b887c30d061cf406b80b5032a06240d185250ff20bac15181d3045e082c40182770c621aec0dc805300aa03843d140b58026002c0238269001a016c03b8a330fce063c1db8ee0809f)) (q (ReplayFast.packedGroup 6 0x52003c281000d023e24183b30045018603085a8811b1264757408b9e561b9c05382fe810f091c00d4085850e006a03fc28300f3099c00d407385020aac00d4063877201d202ec05d0e761cc202ec73b1aa501562418196800f001c02a405b800e031201fc00706d500e600386ca806f001c5524035800e3e02019c00703ed005600380148047001c260401b800e0baa00cc2f700133b8c05f40078066001c00c801b06e2002426d8f24801300cc003801b06e20064776803500462a5455d800901b62b72011c033000e006c1b880191dda00d41aa807900460c4c7a88a6114c625d40044023800e00d4046401b896a12fc003816106f90066003807f097e12d400c8f0106f90066003807f0032134c09a80190066001c1b8801b152600d41aa8155004629b403c8b49059205b401b8b548047001c03f84bb023212fc08b80730139006600d803505c20b9458f803f00320b2401c81828033006401a801b007e001c1aa8119022e008c536807905922d2200cc035000e0d5400c403f8066001c1b883550232045c5aa803f02aa00e4597808b02ae257c536403f952600dc01cc033000e01fc2568119022612fc0c8896504b602ac1ce8528806f2c4c5978111043a141200dc0350232045c01b80030dd200e400d82c9007e0c4c01181750232045c589803500061bcc374803f0626008c0aa80e31d96016c446837f16c62e2c55889770011016e003807f0a022d0a01fcf5b000d006e01a8037007e104c00186e9000e0d5400d831b062e29fc17b8b1300060fec07186690ec21c4c5228a7309ba0f5c5c0806314d100fe5898035000e0d5400d831b14f60d7c53940398066001c1b8835500720524045403980061ba400383550232045c1798313003900de003835500061ba453b800706aa021c7ab8b6e806b058c7914033897e12d4003816306ed006e046800680132c4c06686810035001e01a8033095a12fc1a7800700120e72019c03516260b84089811505a6045c02d802701ba19fc003803906ba00dc0198aa701b604a4452886f158a026c04c8f3511de234420280b480670d74589811d0dfe044c08a80f10066229405680db035a2b8c2278ad48073009c5898ad1156e036c00dc0f101a2021400d4037804e0384323811d0dd200dc5568aa7156e3b7417b80db157e103c01f819500b900de0138b13022604540788033114a023c06d8a6502422b22019c1190226045401b88a50066215201bc1190226045401c803710910176268805c80b700d4003805b1626058c54180a5085a059202dc25b028100d601a80bd153500d6013809100b6044c25684b5088a2c4c08b803501ae027c5bf843501a9027e288809e81af016c04884ad096a111401a8b6b16b62c4c0898117086e03560a789490136222201acb130232045c1ae8b6b01ba19fc5ad8437029e035406b80350136211a05ac5970459027e21c80e6812302444b6805b004e037433f8351085a03544bb834f06fe04443508091013e29d4766409f804e2c4c06e867f01223bb402d8351085a035c04f80b516a1024658980311e8e016c1a8842d014a0242095c3f9029d02b608c8113022a246c44d803510a102460a98aa680b7096c156401b81e23ea406e40198626022a004c00705ca0b4c2ff89cb0bfe001c17282d30392132429c826905b612d40048019003608ac02d8acc803707f45ce812d0bc10066264853905b60b9405684d5036a01fc05e40098bfe132400c8269001214e400384ad05b612fc172827f07360d3400d80ad09aa02f40da401b897612b417082db096a16dc37682bb00b6174a00cc5ff04d2006c00382db096a136c27c8a45003202447ae815081230b9416981c88037001c17282d3003608047a4401b8036136c52284b505b6132400c84cf000e12ec25682e505a609a42ff85d3080216540e485e103f9006e25d84ad05b60b9400d820109c609a429c8401059608ac0a88091036a138c4b782e105ca061c09584c881230b8408c811505ca3cdc7a881868037059c003c01b000e046425d84bf022e024404ec3270039006e0038119022e007427c801a800f001c048ceed04d20502033c08909f9001e589813f14f20c6c0338147027e29e408c811312ca0b8416d84b505ca056c0c28173013a09a429c800702ee02440d686bf0bee174c2c98011802213220bbc113022e21ea003c119022e2184443800712e1056e0a3815b013a05ce25684bb07fd056e03384d9028e0464089896505c20b6c25f84b505ca09a44ad84131e9a060400c854f0ba6162c2844147897612fc1944067827e051c08c811304d20024489806706fe02d20a3cf29028e2c2a09fca79160a04640898965165e09a42ff8009036e244c04486a1027e28fc0ad815716aa2d244ad8b1e82df143c1f4416784d211520b2c2690011058e08c81150092058603f8f0082bf1a8c764415d8c2e18f2048c15d01222cda0aec15702b62c8a0a7c14f0799054e786867f01b904be09782fc829f000c389414b86ba04a20a4ca6106362a4a04ec113022e02744408877013e221a04ec09d1382026c495409d813a02644a2414787ee0fec5bd414587f602d20a0c4ad096a1104004413185fe04be00186f2817b046408a804880ff0d5425f84b51496065403f812f05ca0b840c08021022a045c5398b2115aa2ccc58580a902ae) (ReplayFast.packedGroup 6 0x4f202bc057002103c63508a7481db32cc6fe80111bb200347068d1d01d30f5c0bb4017870a005a063c16701d90256254837c8023008466f80950022031c01081871b6d025604a8021018e03a401080951cf2041c06340e99cf20e14016814501d210e47574011812a0084063810f1b42004407884dd063236ba087c021018e02540c24103886a04aa04ac02119be02540108db2812b0084063809502fe004204ac3fb0056040c087812f0b3208645fa80951d39031e010800f018e396a0c3c4e10021061608186f307f61da473c4183811a060c05e8c0a830700ac04680f282a7054c63e409f813e33520c0c0c119a905fe2708eac82f733e42868cee82f3040c028412f8636025c30c812e82630cdc0984171804e302a0b2c0211cb9054e2868c80824714345ff411f8042330a023c435008d041608f8e7880eb054c727406982ca2faa02bc0cf00ad018e01380498636012404b4057804237f40e280570326063c4db806903f606540f5814d003605540b8806302463d2c779808d017d018e0e2806900c601d408289d2828b048473c40cd87f6051451e80cc82ef040c203410589520412025c391138e012c026409d83620dc47a5809d132905be1a883531f2a29241ce4017804a005a071c4830972110a00bc071002e038a052c0a5139d056621b802702b105067828f4b06e206c40a0416787d60062052cf0506e23d2c10481b1014a0502057c437015d057e18d808b0175052e26f8f3e825b00d40c9410b87aa042a093c46108ca196a090c5111d5d047e2878ea4819b0d14066411b801e0bc208cc0391c45031671c850d1c8502f601380f2815702f4632407d826e01f409c40a38a223b0204fc51119f10266014814a80ab0b64055404b89020152022c00f0089002e08f800a80731444721400d804237f4005c02301320034025800b013e0ff473a8d510bfe31bc0178539036e02240ca86970d42279451f8e9f00723a8204fc023001a012c013808901c21a5c32383fd1cea354413485391dba065474d89e500263a7a04cc00d0096008c6d780c51b41003604f83fd001e012c00580230b7235146d184c90bfe06dc08c8e870236392c1fb8099001a3a1204cc5ff0382071c29c82690072004c04c812d03fa1634090404b8096027e13485ff0a7206dc0ca802f02cd012e0118021001e252c09380a30095003610183d9149a1c2438886611de61c8404f800c80972f9473e8da107f6012a051c00f129617fc29c8e7d1b4206dc0ca83fb043a3ce4051867302bd05962878bfc82bb0d0419e879a82a7143c733410b80061592047c15d0d69012e0258a1e8017002c011810b005e054c010808e82a7019c674411b801e0d1a085c43f0056022435084531d05002e011800b0236042c66f802f086a0564007894b19ed046e0858ccf001e326c7a181191296336208cc11b02a5042e007802b00061bcc0b2816f023210d4085894b1b9105be6d981078bfe06dc0834165804239e2005c021001e002c72d41278042392403684db1e9a39da085c38512b903562e984630bed03062878cee811f030474e40478406011a024c619026100fe18d808a8047034406a808f004205942c7817502de10a401184a7095e0be409d803f17e2049413488bb0d8213941a6803907c100fe0248bf48047008c1a78353087a00fa011c393004600fc2a9408f80420594047858f1d39023e007802101aa04ec4a58db304d214e42ff81a5032a06dc0e4896903fa07fc093810b0d2200ac7658a3f19c5012e79580d6809309a4025812509b20204213817f0726007c7be8325011e01220aec313032a283c00f40d5804205dc06a83fd18dd03560bb8021001e252c63b81770042003c4a58c3102ca08741fd85ff01aa06dc0ae4177804e05da0b3c0890d42059a0bbc0890d4209a429c85ff032a06dc0b3cec90432059c0fe41758636022c06b417398160d9466e416187f605820b7c20906e23c144e78f4b036217340a04165804205920b6c59303f9059e0ff810a82cb049472d813b02ca137c13485390bfe03540f08b2d0392213c1668969025a07f4234821682cb131c26d849d07fa058e0368e9a81ab09a429c85ff01aa28ea0b0c21d021d056e00186f301c23b8c18c8f7901e505661fa814e82a71a8451f40ff87aa03fa0a8c3f9043a0fcc34f8b8a802b00540c94109863604220a4c1ad0a71051e266800a803b108c20f801c81cb039400e41418a8a150c265891c80470e34011413f80ae006a096cb410325002600482f282530f7400c41218bda15ba08cc3f50ed102f62878c66814f029c18683e8802b07040e380150179045e0158c06822b0564075411384c2006a086c38b06d20d3a078c02d070a04c2073c3d701fd037607080e31de63b2c27a40d78d2e1a8427a40858556021206ac2910a762d02011c393004503460108dfc818b00bc03340c18056019a05ec073032102d61ac8752815b070c00d40ab83c2079416e40a381461a7c764404b832610a401a40138026012a053c33302dd023e230808e814b118c2f3409f8d2e030204ec1e51429026e2eb84850ba5012e025853909a217ac2b682510512069c00d82670ba6064c15c801481330834108801a807b0c64086803d017500ce26989cf00663d2a025c4d10899012602484fb009501861dc806080ef088c03b40918416))) (q (q (ReplayFast.packedGroup 6 0x9a4003400b8016016c006400b800a004a003c2bf0b3620840564005800a006c0178024800b001c002801b001600ac6a74007800a00ac1dd40058036011400d800d0276013c00283310049001600d800d000e00147b88391138e005c76888d7032606440db8195006900ae00180d1001600ec00380d70e221b9c01280030276003400280510056012c1a4810e8077014c01d85110092002c0a280f71ce5014e005835a8077002c1ad80530092001c05480d7004a19b4388800b00760fdc24780a080930124073805380160512024c00b028a001c0ab800b00920184029815106b501861ec806080a73a4c00680cb1d2101260038157001600346d6815101523a6404980cb1d2d01160058044802300440ae8006802300440034001800238ba015c00d005a0144015404580060112015c02b008b0344012800d005a0144022802718b50116003817501a100ae0158006806b250c003402d801a019402b402b9c2e018c627402581ba001a00bc10d001b006400b80690019005e00b801980ae0afc03d8077027d005e0628019000e003400b80d70006008c0028089005605ec02581708033001c0068175002f000c006802306e5003600b8019001a01cc012818107be071436982f1031e096c0558195006a3522012c02d020a00ac0128075002e04046d3402d804a01d418d8006804b003403980170032050c27181050302046c79a80ab1d2200940854017814e006401682bf0a1e005c26384dd09c60bc4759807518fa01140678180808b001c18e800500a60e14038839901060cac42f4017803200b42878017031e0644421802f1d66056c0248074802f0064016850f000e06ac63e8029008a1b4c0c980c1036e012400b807480933cd4082810b1d71011613480a6805b00340394019801a015c0394011863604c404b400d814e000c0064007800e016c00c4007802200b400380c48023001c02b8065009205ac0078045026e004412281c50299019615f81ad09a6063c0c8884300ca02140b48133042a01aa032c4d3035a243c5194049800e059a016c003003301bc03284990032015c0168051009201bc07680790662396c03e80671d3901f663984db047a3aac2ea8d5480f30064076802d009201bc66f858f1d3a0b2475681611b6501be016801900ae001c037817b00a20cc40008c9280df00b4015800100560124032802d003203b402b8067176e00ac21b814f07da14346b08d5b00a2030c6128d3b02b205e406c4065800e006467c802b00ca00b2024c00700ae006401680c500a2012471780011a55019675780011ad100b6003835b00ca14440168e73000e03dc090402d800e0d6c00c809f00ca00b428880a7028a10d409580ff0146032c75f40659a92001c00c809f000e051400380e91d2900ee0be8e54806b036c01380e10162191c077803b00de019200cc019001e132426f80d109b2015c00380211c5e051474e858f1cb5006601080570032001c7178dfd011a35546d98ead00a231cc08885d5004e13f475580351d3a051c72d4019800e00840a24007800e015c0038077057e0062003c00700d300dc0018022806f0084717400780fa001c03f4019803200da003c007002100661318078800f01f404382bf07be0714369818f035a006403489f5000e2822043c07d00ff000c02d807280fb003403e8057002701cc6e882690a3614e46928c49002638740ca8e2513ca080c1ec80b280fb015c03980479bb2002c28d8c4f04d2004c6958e2f008e38fa039c4491c71018610180b50eba170422b405988ea0d42028cf4b02820dc41048f0508c6265404e808100c1013e0528f71013a17bc0a04049804e045a020c0c9037a066466d403f81921a6407e89e306aa023a01ec7271705007e05c80eb1da63b2c0aa8ec9003e06dc18984aa806b087404480f10199006e00180d0803306a403f400380060524001826900f6006426a88d30bfe0ac409680870d7d0066001807b04d2035400d80190c121fcc04d401980060064092401b857217fa00cc26900f614e42ff80d5025e02440b640038276000c26a8213099203ec10984d500321afc09c84f70615006600d821309aa1afc00c81388037084c07d84d500b205dc09c81a90616006c0bf8265045216d200cc07d04aa0c2a001c13b000606b4269818f0322099400c80350266078c0e4403589a6082c039853e803301ec0d6818f009e00d2001c00f000605dc178803f00f600d4010808d03320eb40b980188007046c0208003030600f402487130dd20d9c02883490e7614346b54049823a054a01ec199075a031a001c0410236012c04c804b007a054c0b88027000601241b381230e7500f605f80bb1dc61c441a4803d129604440844099811a02ec08881348083046c0538041017603cc05e872705f602ba020c099019202f40204099827a057c6a98e7701323a9a020c0f918c100fe03d818f0346010400d403d807a34f469b8baf063e1a3a01ec0bb007a00fc5da4109984e30745d18109185105fe25784210bea0af20bbc20b141102be6308c6d18d202bc60f407383ce01ca0b8c7191ce5059e0918bfc82bf31e42868c70827b143c2868e7e826b2e940af8c5682270994089412d834604d40f1818a80d714fc2a883bd096201ac519407f80fe04b2097c2670c02035606a85d8821f00ac0b84107804e) (ReplayFast.packedGroup 4 0x2046714007802200840038371000a009c6394013800a0094013803c800f00846aa8021000e004c72d80370042003c0368347028e3aa401581628027004c036805d0049004e0168164800f00dc0108019001e0be400980f50036001c012802907ba00f41d68eb1043a007a00dc03700060044011880500322914017836f0036010c01a801d07c500d6007856d1efe13dc05b402f806e000c0088023100a003c06f803b0071004e00880370b1e0084007894b1d39004600c80210022000c0078013006900460108dfd1cf200bc008402b843a00aa01dc5751efe00560fc8014806f006401b403982de038c1a7804d08c2025201ac2f118950006000803e80670004020401f8002007a016c001025100ae0008114805300040cc4025800203f200dc18f03221ca402a82610812072200bc0010191004e013800480230004069400980020022006c0010175002e0008586800f0004083400581e600060068007002200041998005001a011c00080050016385c7178d8b001a00cc0a58c4f1c8200a40814011800200140168038800f001c02b400b802200060098057001a002c02880008027002c00681b3000e00060028d2b189e009c000400b801a004c00580050232001e03b8007057e044a009c00b000a015c08c400b8016015c005800d00ee)) (q (ReplayFast.packedGroup 3 0x1641a8800f000a002c00b800d0052009c0de8f2b001200640008c57024e047a000c00d1e560d541a7837f011622341768c770002338a004cbdb17e222344a58bf8800f00dc010800700162fd2003c037000600440118021001e001c1a7835100b2120c2578009068e2cb420080c30065002600880370006008c003805908ce0d4423184b1069e120c0078019001200c400985751efe00541ce401980220d4401b80030046016423184b1095e0d3c241800f12961324547839d064e017c09380e515121ea2004c021006e12bc1bf800900520064189811f05c6315a00cc0370042003400480291e560c4c44680e518ee) (ReplayFast.packedGroup 2 0x4236cc0108037000637f401b80030022008c010800f000e0d541a7835100b2120c23284af096200041a38b2d0802002406180050e0e043a004c0210022000401b800706aa2cb401940018042004401b800706aa0d3c1bf80030046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28740 : (runProg 6 (evenMask 217) (s28740,get4 s28740 0) p28740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4525 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 51] [63] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6215 := (m.poolC false [9, 53] [63] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h13 h34 h50 h51 h55 h57 h69 h73 h74 h77 h85 h89 h98 h117 h119 h121
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u75 := (R u89 (R u73 (R u65 Z446 65) 73) 89)
  have u105 := (R u89 (R u73 (R u65 Z452 65) 73) 89)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s28740 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z4457,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1324,Z5775,Z1324,Z1324⟩,⟨(R (R Z2238 u75 75) u105 105),(R Z6884 u74 74),(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,⟨Z3250,(R Z7550 u105 105),Z3250,Z3250⟩⟩,⟨⟨Z380,Z4992,Z380,Z380⟩,⟨(R u96 Z1546 96),Z6026,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2428 112),(R (R Z7033 u55 55) u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3446,Z7803,Z3446,Z3446⟩⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z5184,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6244 u75 75),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2673,(R (R Z7180 u74 74) u75 75),Z2673,Z2673⟩,Z3672⟩,⟨⟨Z1036,Z5410,Z1036,Z1036⟩,⟨Z1978,(R Z6652 u105 105),Z1978,Z1978⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7319 u75 75),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z3877⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4605,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R Z1382 u25 25),Z5823,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R u112 Z2280 112),(R (R Z6910 u74 74) u105 105),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3319,Z7607,Z3319,Z3319⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5062,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1579 32),Z6096,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2468 48),(R (R (R Z7064 u55 55) u75 75) u119 119),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3505,(R Z7821 u105 105),Z3505,Z3505⟩⟩,⟨⟨Z894,Z5230,Z894,Z894⟩,⟨Z1852,(R Z6374 u105 105),Z1852,Z1852⟩,⟨Z2750,(R Z7214 u74 74),Z2750,Z2750⟩,Z3761⟩,⟨⟨Z1121,Z5504,Z1121,Z1121⟩,⟨Z2030,Z6708,Z2030,Z2030⟩,⟨(R Z3051 u121 121),(R (R Z7370 u75 75) u105 105),(R Z3051 u121 121),(R Z3051 u121 121)⟩,Z4033⟩⟩,⟨⟨⟨Z287,Z4705,Z287,Z287⟩,⟨(R u32 Z1431 32),Z5856,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2343 u77 77) u105 105),Z6951,(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,⟨Z3352,(R (R Z7628 u55 55) u119 119),Z3352,Z3352⟩⟩,⟨⟨(R u13 Z622 13),Z5100,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u32 Z1629 32),(R (R Z6154 u55 55) u119 119),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2487 112),Z7137,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3566,(R (R Z7851 u55 55) u119 119),Z3566,Z3566⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5266,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1887,Z6440,Z1887,Z1887⟩,⟨(R Z2783 u117 117),(R Z7264 u74 74),(R Z2783 u117 117),(R Z2783 u117 117)⟩,Z3816⟩,⟨⟨(R u85 Z1177 85),Z5666,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u112 Z2073 112),(R (R Z6772 u75 75) u105 105),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3113,(R (R (R Z7388 u55 55) u75 75) u119 119),Z3113,Z3113⟩,Z4177⟩⟩,⟨⟨⟨Z336,Z4862,Z336,Z336⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5954,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u112 Z2376 112),(R Z7009 u105 105),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3412,Z7782,Z3412,Z3412⟩⟩,⟨⟨(R u13 Z679 13),Z5143,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨(R u96 Z1653 96),(R Z6212 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2616 113),(R Z7155 u105 105),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3633⟩,⟨⟨Z1011,Z5325,Z1011,Z1011⟩,⟨(R u34 Z1936 34),Z6608,(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨Z2984,(R (R (R Z7283 u55 55) u74 74) u119 119),Z2984,Z2984⟩,Z3857⟩,⟨⟨(R u96 Z1229 96),Z5733,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2183 u98 98) u105 105),Z6853,(R (R Z2183 u98 98) u105 105),(R (R Z2183 u98 98) u105 105)⟩,⟨Z3179,(R Z7532 u105 105),Z3179,Z3179⟩,Z4249⟩⟩⟩,⟨⟨⟨⟨Z159,Z4489,Z159,Z159⟩,⟨Z1333,Z5786,Z1333,Z1333⟩,⟨(R u48 Z2243 48),Z6893,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3262 u119 119),Z7558,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z405,Z5024,Z405,Z405⟩,⟨(R u96 Z1556 96),Z6046,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2432 112),(R Z7044 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3455,Z7807,Z3455,Z3455⟩⟩,⟨⟨Z777,Z5189,Z777,Z777⟩,⟨Z1808,(R Z6262 u75 75),Z1808,Z1808⟩,⟨Z2679,(R (R (R (R Z7184 u55 55) u74 74) u75 75) u119 119),Z2679,Z2679⟩,Z3697⟩,⟨⟨(R u85 Z1070 85),Z5416,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z2002 u55 55),Z6664,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z3031,(R Z7327 u75 75),Z3031,Z3031⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4629,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u89 Z1399 89),Z5827,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u112 Z2287 112),(R Z6915 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3323,Z7611,Z3323,Z3323⟩⟩,⟨⟨Z567,Z5067,Z567,Z567⟩,⟨(R u96 Z1599 96),(R Z6106 u75 75),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2474 112),Z7086,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3512,(R Z7825 u105 105),Z3512,Z3512⟩⟩,⟨⟨Z920,Z5247,Z920,Z920⟩,⟨(R Z1866 u98 98),(R (R Z6388 u55 55) u119 119),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R Z2759 u50 50),(R Z7221 u74 74),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3765⟩,⟨⟨(R u85 Z1126 85),Z5585,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u48 Z2044 48),Z6746,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3077,(R Z7374 u75 75),Z3077,Z3077⟩,Z4081⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4751,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1445 96),Z5864,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R Z2347 u77 77) u105 105),Z6963,(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,⟨Z3375,(R Z7769 u105 105),Z3375,Z3375⟩⟩,⟨⟨(R u13 Z632 13),Z5114,(R u13 Z632 13),(R u13 Z632 13)⟩,⟨(R u32 Z1638 32),(R Z6178 u74 74),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),(R (R Z7141 u55 55) u119 119),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121)⟩,Z3577⟩,⟨⟨Z971,Z5280,Z971,Z971⟩,⟨(R Z1896 u33 33),Z6578,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R Z2865 u55 55),(R (R (R Z7268 u55 55) u74 74) u119 119),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3828⟩,⟨⟨(R Z1199 u119 119),Z5687,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6797,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3121,(R (R (R Z7393 u55 55) u75 75) u119 119),Z3121,Z3121⟩,Z4193⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4904,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u89 (R u85 Z1510 85) 89),Z5978,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨(R u112 Z2386 112),Z7013,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3424,Z7788,Z3424,Z3424⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5147,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1657 96),(R (R (R Z6218 u55 55) u74 74) u119 119),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2645,(R (R Z7159 u55 55) u119 119),Z2645,Z2645⟩,Z3641⟩,⟨⟨Z1017,Z5362,Z1017,Z1017⟩,⟨Z1953,Z6624,Z1953,Z1953⟩,⟨Z2990,(R (R (R Z7289 u55 55) u74 74) u119 119),Z2990,Z2990⟩,Z3861⟩,⟨⟨(R u96 Z1238 96),Z5741,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2187 u74 74) u98 98) u105 105),Z6858,(R (R (R Z2187 u74 74) u98 98) u105 105),(R (R (R Z2187 u74 74) u98 98) u105 105)⟩,⟨Z3184,Z7536,Z3184,Z3184⟩,Z4341⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4533,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u89 Z1340 89),Z5807,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u48 Z2255 48),(R (R Z6897 u55 55) u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7566,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z478,Z5048,Z478,Z478⟩,⟨(R u96 Z1560 96),Z6051,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2436 112),(R Z7048 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3489,(R (R Z7812 u55 55) u119 119),Z3489,Z3489⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5197,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z6274 u75 75),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u49 Z2698 49),(R Z7202 u74 74),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3704⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5464,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z2016,Z6686,Z2016,Z2016⟩,⟨Z3042,(R Z7331 u75 75),Z3042,Z3042⟩,Z3886⟩⟩,⟨⟨⟨Z247,Z4665,Z247,Z247⟩,⟨(R u32 Z1414 32),Z5843,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u13 Z2310 13),(R (R Z6925 u75 75) u105 105),(R u13 Z2310 13),(R u13 Z2310 13)⟩,⟨Z3327,(R Z7615 u105 105),Z3327,Z3327⟩⟩,⟨⟨Z590,Z5071,Z590,Z590⟩,⟨(R u96 Z1603 96),Z6118,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2478 112),Z7090,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3533,(R Z7830 u105 105),Z3533,Z3533⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5258,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R Z1870 u98 98),Z6418,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2775,(R Z7226 u74 74),Z2775,Z2775⟩,Z3773⟩,⟨⟨(R u85 Z1131 85),Z5624,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u48 Z2050 48),(R Z6756 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3100,(R (R Z7378 u75 75) u105 105),Z3100,Z3100⟩,Z4101⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4769,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1452 96),Z5870,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2351 48),Z6968,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3385,Z7773,Z3385,Z3385⟩⟩,⟨⟨(R u13 (R Z639 u9 9) 13),Z5129,(R u13 (R Z639 u9 9) 13),(R u13 (R Z639 u9 9) 13)⟩,⟨(R u96 Z1645 96),(R Z6202 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2553 113),Z7146,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3614⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5298,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R Z6586 u55 55) u119 119),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R Z2891 u119 119),(R (R Z7272 u74 74) u105 105),(R Z2891 u119 119),(R Z2891 u119 119)⟩,Z3832⟩,⟨⟨(R u32 Z1209 32),Z5704,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u34 Z2138 34),Z6801,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R (R Z3152 u117 117) u121 121),Z7493,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩,Z4213⟩⟩,⟨⟨⟨Z354,Z4916,Z354,Z354⟩,⟨(R u32 Z1522 32),Z5998,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2390 112),(R Z7017 u105 105),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3432,(R (R Z7792 u55 55) u119 119),Z3432,Z3432⟩⟩,⟨⟨(R u13 Z735 13),Z5160,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),(R Z6223 u74 74),(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7164,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3649⟩,⟨⟨Z1023,Z5376,Z1023,Z1023⟩,⟨Z1960,(R Z6632 u105 105),Z1960,Z1960⟩,⟨(R Z2995 u121 121),(R Z7311 u75 75),(R Z2995 u121 121),(R Z2995 u121 121)⟩,Z3865⟩,⟨⟨(R u96 Z1245 96),Z5745,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2201,(R Z6863 u105 105),Z2201,Z2201⟩,⟨Z3206,Z7541,Z3206,Z3206⟩,Z4361⟩⟩⟩,⟨⟨⟨⟨Z187,Z4569,Z187,Z187⟩,⟨Z1360,Z5813,Z1360,Z1360⟩,⟨(R u112 Z2269 112),(R Z6903 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7602,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z518,Z5057,Z518,Z518⟩,⟨(R u32 Z1575 32),Z6084,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2461 48),(R Z7055 u75 75),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3496,Z7817,Z3496,Z3496⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5211,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u34 Z1821 34),(R Z6288 u75 75),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2743,(R Z7209 u74 74),Z2743,Z2743⟩,Z3756⟩,⟨⟨Z1114,Z5491,Z1114,Z1114⟩,⟨(R Z2026 u119 119),(R (R Z6696 u55 55) u119 119),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R Z3046 u121 121),(R Z7365 u75 75),(R Z3046 u121 121),(R Z3046 u121 121)⟩,Z3993⟩⟩,⟨⟨⟨Z267,Z4689,Z267,Z267⟩,⟨(R u32 Z1424 32),Z5850,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u13 Z2315 13),(R Z6929 u75 75),(R u13 Z2315 13),(R u13 Z2315 13)⟩,⟨Z3335,(R (R Z7623 u55 55) u119 119),Z3335,Z3335⟩⟩,⟨⟨(R Z616 u75 75),Z5086,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1607 96),(R Z6142 u105 105),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2482 112),Z7099,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3539,(R (R Z7843 u55 55) u119 119),Z3539,Z3539⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5262,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1879,Z6428,Z1879,Z1879⟩,⟨Z2779,(R Z7260 u74 74),Z2779,Z2779⟩,Z3799⟩,⟨⟨(R Z1169 u21 21),Z5648,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u112 Z2065 112),(R Z6761 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3105,(R Z7383 u75 75),Z3105,Z3105⟩,Z4161⟩⟩,⟨⟨⟨Z310,Z4831,Z310,Z310⟩,⟨Z1463,Z5879,Z1463,Z1463⟩,⟨(R u48 Z2362 48),Z7004,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3394,(R Z7777 u105 105),Z3394,Z3394⟩⟩,⟨⟨Z671,Z5138,Z671,Z671⟩,⟨(R u96 Z1649 96),(R (R Z6208 u74 74) u105 105),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2603 113),Z7150,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3618⟩,⟨⟨Z993,Z5306,Z993,Z993⟩,⟨(R u34 Z1929 34),Z6598,(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨Z2959,(R Z7278 u74 74),Z2959,Z2959⟩,Z3852⟩,⟨⟨(R u32 Z1216 32),Z5714,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2146,Z6848,Z2146,Z2146⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R Z7497 u55 55) u119 119),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩,Z4229⟩⟩,⟨⟨⟨Z374,Z4932,Z374,Z374⟩,⟨(R u32 Z1532 32),(R (R Z6014 u55 55) u119 119),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2405 48),(R Z7021 u105 105),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3437,(R (R (R Z7799 u55 55) u105 105) u119 119),Z3437,Z3437⟩⟩,⟨⟨(R u13 Z739 13),Z5173,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨Z1765,(R Z6232 u74 74),Z1765,Z1765⟩,⟨Z2664,(R (R Z7169 u55 55) u119 119),Z2664,Z2664⟩,Z3665⟩,⟨⟨Z1029,Z5401,Z1029,Z1029⟩,⟨(R Z1973 u98 98),(R Z6644 u105 105),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z3005,(R Z7315 u75 75),Z3005,Z3005⟩,Z3873⟩,⟨⟨(R u89 (R u73 Z1286 73) 89),Z5751,(R u89 (R u73 Z1286 73) 89),(R u89 (R u73 Z1286 73) 89)⟩,⟨Z2205,(R Z6867 u105 105),Z2205,Z2205⟩,⟨(R Z3233 u55 55),(R Z7546 u105 105),(R Z3233 u55 55),(R Z3233 u55 55)⟩,Z4413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z4461,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨Z1327,Z5776,Z1327,Z1327⟩,⟨(R (R Z2239 u75 75) u105 105),(R Z6885 u75 75),(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,⟨(R Z3259 u119 119),(R Z7551 u105 105),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z400,Z5001,Z400,Z400⟩,⟨(R u96 Z1547 96),Z6030,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2429 112),(R (R Z7037 u74 74) u75 75),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3447,(R (R Z7804 u55 55) u119 119),Z3447,Z3447⟩⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z5185,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6257 u75 75),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2674,(R (R (R Z7181 u74 74) u75 75) u105 105),Z2674,Z2674⟩,Z3675⟩,⟨⟨Z1037,Z5411,Z1037,Z1037⟩,⟨Z1988,Z6656,Z1988,Z1988⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7323 u75 75),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3878⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4613,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u89 Z1388 89),Z5824,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2281 112),(R Z6911 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3320,(R (R Z7608 u55 55) u119 119),Z3320,Z3320⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5063,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1580 32),Z6098,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2471 48),(R Z7065 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3506,(R Z7822 u105 105),Z3506,Z3506⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5236,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1854,Z6378,Z1854,Z1854⟩,⟨Z2754,(R Z7218 u74 74),Z2754,Z2754⟩,Z3762⟩,⟨⟨(R u85 Z1122 85),Z5505,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u48 Z2038 48),(R Z6714 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3052,(R Z7371 u75 75),Z3052,Z3052⟩,Z4041⟩⟩,⟨⟨⟨Z289,Z4713,Z289,Z289⟩,⟨(R u32 Z1432 32),Z5857,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2344 u77 77) u105 105),(R Z6952 u105 105),(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,⟨Z3357,(R (R Z7629 u55 55) u119 119),Z3357,Z3357⟩⟩,⟨⟨(R u13 Z626 13),Z5101,(R u13 Z626 13),(R u13 Z626 13)⟩,⟨(R u32 Z1632 32),(R (R Z6156 u55 55) u119 119),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u49 Z2501 49),(R Z7138 u105 105),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3572⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5267,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R Z1892 u33 33),Z6442,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R Z2784 u117 117),(R (R Z7265 u74 74) u105 105),(R Z2784 u117 117),(R Z2784 u117 117)⟩,Z3823⟩,⟨⟨(R u85 Z1185 85),Z5671,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u112 Z2074 112),(R Z6773 u75 75),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3114,(R Z7389 u75 75),Z3114,Z3114⟩,Z4181⟩⟩,⟨⟨⟨Z346,Z4863,Z346,Z346⟩,⟨(R u85 Z1501 85),Z5958,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2377 112),Z7010,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3417,(R (R Z7783 u55 55) u119 119),Z3417,Z3417⟩⟩,⟨⟨(R u13 Z680 13),Z5144,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R u96 Z1654 96),(R Z6214 u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2617 113),(R Z7156 u105 105),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3635⟩,⟨⟨Z1012,Z5339,Z1012,Z1012⟩,⟨(R u34 Z1941 34),(R (R Z6614 u55 55) u119 119),(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨Z2985,(R Z7284 u74 74),Z2985,Z2985⟩,Z3858⟩,⟨⟨(R u96 Z1232 96),Z5735,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R Z2184 u74 74) u98 98) u105 105),Z6854,(R (R (R Z2184 u74 74) u98 98) u105 105),(R (R (R Z2184 u74 74) u98 98) u105 105)⟩,⟨Z3180,Z7533,Z3180,Z3180⟩,Z4289⟩⟩⟩,⟨⟨⟨⟨Z160,Z4493,Z160,Z160⟩,⟨(R u89 Z1335 89),Z5787,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2248 48),(R Z6894 u105 105),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3264,(R (R Z7562 u55 55) u119 119),Z3264,Z3264⟩⟩,⟨⟨Z471,Z5028,Z471,Z471⟩,⟨(R u96 Z1557 96),Z6048,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2433 112),(R Z7045 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3456,(R (R Z7808 u55 55) u119 119),Z3456,Z3456⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5190,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1813 u67 67) u97 97),(R (R Z6266 u75 75) u105 105),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2680,(R (R Z7185 u74 74) u75 75),Z2680,Z2680⟩,Z3699⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5417,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z2004,Z6672,Z2004,Z2004⟩,⟨Z3032,(R (R (R Z7328 u55 55) u75 75) u119 119),Z3032,Z3032⟩,Z3882⟩⟩,⟨⟨⟨(R u13 (R u1 Z205 1) 13),Z4649,(R u13 (R u1 Z205 1) 13),(R u13 (R u1 Z205 1) 13)⟩,⟨(R u89 Z1401 89),Z5840,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2292,(R Z6918 u75 75),Z2292,Z2292⟩,⟨Z3324,(R Z7612 u105 105),Z3324,Z3324⟩⟩,⟨⟨Z569,Z5068,Z569,Z569⟩,⟨(R u96 Z1600 96),Z6113,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2475 112),Z7087,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3515,(R (R (R Z7827 u55 55) u105 105) u119 119),Z3515,Z3515⟩⟩,⟨⟨Z922,Z5248,Z922,Z922⟩,⟨(R Z1867 u98 98),Z6392,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2771,(R (R (R Z7223 u55 55) u74 74) u119 119),Z2771,Z2771⟩,Z3767⟩,⟨⟨(R u85 Z1127 85),Z5591,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u48 Z2045 48),(R (R Z6748 u74 74) u75 75),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3078,(R Z7375 u75 75),Z3078,Z3078⟩,Z4085⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4757,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1446 96),Z5866,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2348,(R Z6964 u105 105),Z2348,Z2348⟩,⟨Z3378,Z7770,Z3378,Z3378⟩⟩,⟨⟨(R u13 Z633 13),Z5116,(R u13 Z633 13),(R u13 Z633 13)⟩,⟨(R u32 Z1642 32),(R Z6182 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2549 113),Z7142,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3589⟩,⟨⟨Z980,Z5284,Z980,Z980⟩,⟨(R Z1897 u33 33),Z6580,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2866,(R Z7269 u74 74),Z2866,Z2866⟩,Z3829⟩,⟨⟨Z1201,Z5692,Z1201,Z1201⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6798,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z3130 u57 57),(R (R (R Z7394 u55 55) u75 75) u119 119),(R Z3130 u57 57),(R Z3130 u57 57)⟩,Z4197⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4905,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1519,Z5980,Z1519,Z1519⟩,⟨(R u112 Z2387 112),Z7014,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3427,Z7789,Z3427,Z3427⟩⟩,⟨⟨(R Z721 u77 77),Z5152,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1658 96),(R (R (R Z6220 u55 55) u74 74) u119 119),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2646,Z7160,Z2646,Z2646⟩,Z3642⟩,⟨⟨Z1018,Z5368,Z1018,Z1018⟩,⟨Z1954,Z6626,Z1954,Z1954⟩,⟨Z2991,(R Z7291 u74 74),Z2991,Z2991⟩,Z3862⟩,⟨⟨(R u96 Z1241 96),Z5742,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2188 u74 74) u98 98),(R (R Z6859 u55 55) u119 119),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3189,Z7537,Z3189,Z3189⟩,Z4345⟩⟩⟩,⟨⟨⟨⟨Z184,Z4545,Z184,Z184⟩,⟨(R u89 Z1342 89),Z5809,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u48 Z2259 48),Z6898,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7598 u105 105),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5052,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1561 96),Z6066,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2437 112),(R (R (R Z7049 u55 55) u74 74) u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3491,(R (R Z7813 u55 55) u119 119),Z3491,Z3491⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5198,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1818,(R (R (R Z6278 u55 55) u75 75) u119 119),Z1818,Z1818⟩,⟨Z2734,(R Z7206 u74 74),Z2734,Z2734⟩,Z3706⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5476,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z2018,(R (R Z6690 u55 55) u119 119),Z2018,Z2018⟩,⟨Z3043,(R Z7362 u75 75),Z3043,Z3043⟩,Z3977⟩⟩,⟨⟨⟨Z261,Z4669,Z261,Z261⟩,⟨(R u32 Z1418 32),Z5844,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2312,(R Z6926 u75 75),Z2312,Z2312⟩,⟨Z3328,(R Z7616 u105 105),Z3328,Z3328⟩⟩,⟨⟨Z591,Z5072,Z591,Z591⟩,⟨(R u96 Z1604 96),Z6119,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2479 112),(R (R Z7091 u55 55) u119 119),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3534,(R (R Z7833 u55 55) u119 119),Z3534,Z3534⟩⟩,⟨⟨(R Z931 u81 81),Z5259,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1871,(R Z6422 u105 105),Z1871,Z1871⟩,⟨Z2776,(R Z7257 u74 74),Z2776,Z2776⟩,Z3774⟩,⟨⟨Z1140,Z5634,Z1140,Z1140⟩,⟨(R u112 Z2058 112),(R (R Z6757 u74 74) u105 105),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3101,(R (R (R (R Z7379 u55 55) u75 75) u105 105) u119 119),Z3101,Z3101⟩,Z4121⟩⟩,⟨⟨⟨Z300,Z4773,Z300,Z300⟩,⟨(R u96 Z1456 96),Z5871,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2352 48),Z6970,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3390,Z7774,Z3390,Z3390⟩⟩,⟨⟨(R u13 (R Z640 u9 9) 13),Z5132,(R u13 (R Z640 u9 9) 13),(R u13 (R Z640 u9 9) 13)⟩,⟨(R u96 Z1646 96),(R (R Z6205 u74 74) u105 105),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2555 113),Z7147,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3615⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5303,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R Z6588 u55 55) u119 119),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2892,(R (R Z7273 u74 74) u105 105),Z2892,Z2892⟩,Z3842⟩,⟨⟨(R u32 Z1210 32),Z5706,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u34 Z2141 34),(R (R Z6802 u55 55) u119 119),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7494 u105 105),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩,Z4217⟩⟩,⟨⟨⟨Z356,Z4921,Z356,Z356⟩,⟨(R u32 Z1523 32),(R Z6002 u105 105),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2401,(R (R (R Z7018 u55 55) u105 105) u119 119),Z2401,Z2401⟩,⟨Z3433,(R (R Z7793 u55 55) u119 119),Z3433,Z3433⟩⟩,⟨⟨(R u13 Z736 13),Z5164,(R u13 Z736 13),(R u13 Z736 13)⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R Z6224 u74 74),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7165,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3651⟩,⟨⟨Z1024,Z5388,Z1024,Z1024⟩,⟨Z1970,(R (R (R Z6638 u55 55) u105 105) u119 119),Z1970,Z1970⟩,⟨(R Z2996 u121 121),(R Z7312 u75 75),(R Z2996 u121 121),(R Z2996 u121 121)⟩,Z3866⟩,⟨⟨(R u96 Z1247 96),Z5746,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2202,(R Z6864 u105 105),Z2202,Z2202⟩,⟨Z3207,(R (R Z7542 u55 55) u119 119),Z3207,Z3207⟩,Z4389⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4577,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1370,Z5814,Z1370,Z1370⟩,⟨(R u112 Z2273 112),(R Z6904 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7603,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z519,Z5058,Z519,Z519⟩,⟨(R u32 Z1576 32),(R (R Z6086 u55 55) u119 119),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2462 48),(R Z7060 u75 75),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3498,(R Z7818 u105 105),Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5213,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u34 Z1822 34),(R Z6290 u75 75),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2744,(R Z7210 u74 74),Z2744,Z2744⟩,Z3758⟩,⟨⟨(R Z1116 u21 21),Z5499,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R Z2027 u119 119),(R (R Z6698 u55 55) u119 119),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R Z3047 u121 121),(R (R (R Z7366 u55 55) u75 75) u119 119),(R Z3047 u121 121),(R Z3047 u121 121)⟩,Z4017⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4693,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u32 Z1425 32),Z5851,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2329,(R Z6930 u75 75),Z2329,Z2329⟩,⟨Z3337,Z7624,Z3337,Z3337⟩⟩,⟨⟨(R Z617 u74 74),Z5087,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1608 96),Z6146,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2483 112),(R Z7100 u105 105),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3540,(R (R Z7844 u55 55) u119 119),Z3540,Z3540⟩⟩,⟨⟨Z936,Z5263,Z936,Z936⟩,⟨Z1880,Z6432,Z1880,Z1880⟩,⟨Z2780,(R (R (R Z7261 u55 55) u74 74) u119 119),Z2780,Z2780⟩,Z3800⟩,⟨⟨(R (R Z1170 u21 21) u55 55),Z5649,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u112 Z2067 112),(R Z6763 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3107,(R (R (R Z7384 u55 55) u75 75) u119 119),Z3107,Z3107⟩,Z4165⟩⟩,⟨⟨⟨Z320,Z4848,Z320,Z320⟩,⟨Z1466,(R Z5887 u74 74),Z1466,Z1466⟩,⟨(R u48 Z2363 48),(R (R Z7005 u55 55) u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3395,(R (R (R Z7778 u55 55) u105 105) u119 119),Z3395,Z3395⟩⟩,⟨⟨(R u13 Z676 13),Z5139,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u96 Z1650 96),(R Z6209 u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2604 113),(R Z7152 u105 105),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3619⟩,⟨⟨Z999,Z5309,Z999,Z999⟩,⟨(R u34 Z1930 34),(R Z6602 u105 105),(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨Z2965,(R (R (R Z7279 u55 55) u74 74) u119 119),Z2965,Z2965⟩,Z3854⟩,⟨⟨(R u32 Z1218 32),Z5720,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u34 Z2150 34),(R Z6849 u105 105),(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z3158,Z7498,Z3158,Z3158⟩,Z4233⟩⟩,⟨⟨⟨Z377,Z4942,Z377,Z377⟩,⟨(R u32 Z1533 32),Z6018,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2407 48),(R (R Z7023 u55 55) u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3439,(R Z7800 u105 105),Z3439,Z3439⟩⟩,⟨⟨(R u13 Z740 13),Z5176,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6238 u75 75),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2670,(R (R Z7174 u74 74) u75 75),Z2670,Z2670⟩,Z3666⟩,⟨⟨Z1030,Z5404,Z1030,Z1030⟩,⟨(R Z1975 u98 98),(R Z6646 u105 105),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z3006,(R (R (R Z7316 u55 55) u75 75) u119 119),Z3006,Z3006⟩,Z3874⟩,⟨⟨(R u89 (R u73 Z1292 73) 89),Z5757,(R u89 (R u73 Z1292 73) 89),(R u89 (R u73 Z1292 73) 89)⟩,⟨Z2209,(R Z6868 u105 105),Z2209,Z2209⟩,⟨Z3234,(R Z7547 u105 105),Z3234,Z3234⟩,Z4441⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z4477,Z141,Z141⟩,⟨(R Z1328 u25 25),Z5780,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R Z2240 u75 75),Z6887,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3260,(R (R Z7553 u55 55) u119 119),Z3260,Z3260⟩⟩,⟨⟨Z403,Z5007,Z403,Z403⟩,⟨(R u96 Z1548 96),(R Z6034 u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2430 112),(R Z7039 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3452,Z7805,Z3452,Z3452⟩⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5186,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨Z1796,(R Z6258 u75 75),Z1796,Z1796⟩,⟨Z2675,(R (R Z7182 u74 74) u75 75),Z2675,Z2675⟩,Z3677⟩,⟨⟨Z1040,Z5413,Z1040,Z1040⟩,⟨Z1990,(R (R Z6658 u55 55) u119 119),Z1990,Z1990⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7324 u75 75),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4617,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u89 Z1390 89),Z5825,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u112 Z2285 112),(R (R (R Z6913 u55 55) u74 74) u119 119),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3321,Z7609,Z3321,Z3321⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5064,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1581 32),Z6100,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2472 112),(R Z7067 u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3508,(R (R (R Z7823 u55 55) u105 105) u119 119),Z3508,Z3508⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5240,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1864,Z6384,Z1864,Z1864⟩,⟨(R Z2756 u50 50),(R Z7219 u74 74),(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3763⟩,⟨⟨(R u85 Z1124 85),Z5508,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u48 Z2039 48),(R Z6724 u105 105),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3054,(R Z7372 u75 75),Z3054,Z3054⟩,Z4049⟩⟩,⟨⟨⟨Z293,Z4725,Z293,Z293⟩,⟨(R u96 Z1440 96),Z5860,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2345 u77 77),(R (R Z6955 u55 55) u119 119),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3359,Z7631,Z3359,Z3359⟩⟩,⟨⟨(R u13 Z627 13),Z5104,(R u13 Z627 13),(R u13 Z627 13)⟩,⟨(R u32 Z1633 32),Z6158,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z7139,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3574⟩,⟨⟨Z967,Z5271,Z967,Z967⟩,⟨(R Z1893 u33 33),Z6448,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R Z2785 u117 117),(R Z7266 u74 74),(R Z2785 u117 117),(R Z2785 u117 117)⟩,Z3826⟩,⟨⟨(R u85 Z1186 85),Z5679,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u112 Z2076 112),(R Z6774 u75 75),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3115,(R Z7390 u75 75),Z3115,Z3115⟩,Z4185⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4875,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u89 (R u85 Z1503 85) 89),(R Z5962 u74 74),(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u112 Z2378 112),Z7011,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3418,Z7784,Z3418,Z3418⟩⟩,⟨⟨Z697,Z5145,Z697,Z697⟩,⟨(R u96 Z1655 96),(R Z6215 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R Z2626 u119 119),(R Z7157 u105 105),(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3637⟩,⟨⟨Z1015,Z5347,Z1015,Z1015⟩,⟨(R u34 Z1943 34),(R (R Z6616 u55 55) u119 119),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨Z2988,(R (R (R Z7287 u55 55) u74 74) u119 119),Z2988,Z2988⟩,Z3859⟩,⟨⟨(R u96 Z1235 96),Z5736,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2185 u74 74) u105 105),(R Z6856 u105 105),(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,⟨Z3181,Z7534,Z3181,Z3181⟩,Z4293⟩⟩⟩,⟨⟨⟨⟨Z161,Z4501,Z161,Z161⟩,⟨(R u89 Z1337 89),Z5788,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u48 Z2249 48),Z6895,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7563 u55 55) u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z472,Z5036,Z472,Z472⟩,⟨(R u96 Z1558 96),Z6049,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2434 112),(R (R Z7046 u74 74) u105 105),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3460,Z7809,Z3460,Z3460⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5191,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1814 u67 67) u97 97),(R (R Z6268 u75 75) u105 105),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u49 Z2686 49),(R (R Z7186 u74 74) u75 75),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3701⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5453,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z2007,(R (R Z6676 u55 55) u119 119),Z2007,Z2007⟩,⟨Z3034,(R Z7329 u75 75),Z3034,Z3034⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4653,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1411 u75 75),Z5841,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2295,(R Z6923 u75 75),Z2295,Z2295⟩,⟨Z3325,(R Z7613 u105 105),Z3325,Z3325⟩⟩,⟨⟨Z586,Z5069,Z586,Z586⟩,⟨(R u96 Z1601 96),Z6114,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2476 112),(R Z7088 u105 105),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3528,(R (R (R Z7828 u55 55) u105 105) u119 119),Z3528,Z3528⟩⟩,⟨⟨Z924,Z5253,Z924,Z924⟩,⟨(R Z1868 u98 98),Z6396,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2773,(R Z7224 u74 74),Z2773,Z2773⟩,Z3769⟩,⟨⟨(R u85 Z1128 85),Z5603,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u48 Z2047 48),(R Z6750 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3080,(R Z7376 u75 75),Z3080,Z3080⟩,Z4093⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4763,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1450 96),Z5867,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2349 48),Z6966,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3380,Z7771,Z3380,Z3380⟩⟩,⟨⟨(R u13 Z634 13),Z5122,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u96 Z1643 96),(R Z6184 u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2550 113),Z7143,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3591⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5292,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1899,Z6582,Z1899,Z1899⟩,⟨(R Z2887 u119 119),(R Z7270 u74 74),(R Z2887 u119 119),(R Z2887 u119 119)⟩,Z3830⟩,⟨⟨(R u32 Z1203 32),Z5693,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6799 u105 105),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3141,(R Z7395 u75 75),Z3141,Z3141⟩,Z4205⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4910,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1520 32),Z5994,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2388 112),Z7015,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3428,Z7790,Z3428,Z3428⟩⟩,⟨⟨(R Z723 u74 74),Z5156,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u34 Z1723 34),(R Z6221 u74 74),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨Z2647,Z7162,Z2647,Z2647⟩,Z3644⟩,⟨⟨Z1019,Z5371,Z1019,Z1019⟩,⟨Z1958,Z6628,Z1958,Z1958⟩,⟨(R Z2993 u121 121),(R Z7292 u74 74),(R Z2993 u121 121),(R Z2993 u121 121)⟩,Z3863⟩,⟨⟨(R u96 Z1242 96),Z5743,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2189,Z6860,Z2189,Z2189⟩,⟨Z3191,(R Z7539 u105 105),Z3191,Z3191⟩,Z4349⟩⟩⟩,⟨⟨⟨⟨Z185,Z4549,Z185,Z185⟩,⟨Z1348,Z5811,Z1348,Z1348⟩,⟨(R u48 Z2260 48),Z6899,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7600,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5053,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1573 32),Z6078,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2456 48),(R Z7050 u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3493,(R (R Z7814 u55 55) u119 119),Z3493,Z3493⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5201,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u34 Z1819 34),(R (R (R Z6280 u55 55) u75 75) u119 119),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨Z2736,(R Z7207 u74 74),Z2736,Z2736⟩,Z3708⟩,⟨⟨Z1095,Z5478,Z1095,Z1095⟩,⟨(R Z2024 u119 119),(R (R Z6692 u55 55) u119 119),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3044,(R (R Z7363 u75 75) u105 105),Z3044,Z3044⟩,Z3981⟩⟩,⟨⟨⟨Z262,Z4673,Z262,Z262⟩,⟨(R u32 Z1419 32),Z5847,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u13 Z2313 13),(R Z6927 u75 75),(R u13 Z2313 13),(R u13 Z2313 13)⟩,⟨Z3331,(R Z7617 u105 105),Z3331,Z3331⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z5077,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u96 Z1605 96),Z6134,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2480 112),Z7092,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3536,(R (R Z7838 u55 55) u119 119),Z3536,Z3536⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5260,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1873,(R Z6424 u105 105),Z1873,Z1873⟩,⟨Z2777,(R (R Z7258 u74 74) u105 105),Z2777,Z2777⟩,Z3793⟩,⟨⟨Z1147,Z5643,Z1147,Z1147⟩,⟨(R u112 Z2061 112),(R Z6758 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3103,(R (R Z7380 u75 75) u105 105),Z3103,Z3103⟩,Z4141⟩⟩,⟨⟨⟨Z308,Z4775,Z308,Z308⟩,⟨(R u96 Z1457 96),Z5872,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2360 48),Z7001,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3392,Z7775,Z3392,Z3392⟩⟩,⟨⟨(R u13 (R Z643 u9 9) 13),Z5133,(R u13 (R Z643 u9 9) 13),(R u13 (R Z643 u9 9) 13)⟩,⟨(R u96 Z1647 96),(R (R Z6206 u74 74) u105 105),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2557 113),(R (R Z7148 u55 55) u119 119),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3616⟩,⟨⟨Z989,Z5304,Z989,Z989⟩,⟨Z1924,Z6594,Z1924,Z1924⟩,⟨Z2946,(R (R (R (R Z7274 u55 55) u74 74) u105 105) u119 119),Z2946,Z2946⟩,Z3847⟩,⟨⟨(R u32 Z1212 32),Z5707,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u34 Z2144 34),Z6810,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R Z3155 u117 117),Z7495,(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z4221⟩⟩,⟨⟨⟨Z366,Z4926,Z366,Z366⟩,⟨(R u32 Z1530 32),Z6008,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2402 48),(R Z7019 u105 105),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3434,(R Z7797 u105 105),Z3434,Z3434⟩⟩,⟨⟨(R u13 Z737 13),Z5167,(R u13 Z737 13),(R u13 Z737 13)⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R Z6228 u74 74),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨Z2661,(R (R Z7167 u55 55) u119 119),Z2661,Z2661⟩,Z3661⟩,⟨⟨Z1025,Z5389,Z1025,Z1025⟩,⟨(R Z1971 u98 98),(R (R (R Z6640 u55 55) u105 105) u119 119),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R Z2997 u121 121),(R (R Z7313 u75 75) u105 105),(R Z2997 u121 121),(R Z2997 u121 121)⟩,Z3868⟩,⟨⟨(R u89 Z1281 89),Z5748,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2203,(R (R (R Z6865 u55 55) u105 105) u119 119),Z2203,Z2203⟩,⟨Z3208,Z7543,Z3208,Z3208⟩,Z4397⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4593,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1380,Z5815,Z1380,Z1380⟩,⟨(R u112 Z2274 112),(R Z6908 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3317,(R Z7605 u105 105),Z3317,Z3317⟩⟩,⟨⟨Z522,Z5060,Z522,Z522⟩,⟨(R u32 Z1577 32),(R (R Z6088 u55 55) u119 119),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2466 48),(R Z7062 u75 75),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3500,(R (R (R Z7819 u55 55) u105 105) u119 119),Z3500,Z3500⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5217,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1828,Z6350,Z1828,Z1828⟩,⟨Z2748,(R (R (R Z7211 u55 55) u74 74) u119 119),Z2748,Z2748⟩,Z3759⟩,⟨⟨(R Z1117 u21 21),Z5500,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R Z2028 u119 119),(R (R Z6700 u55 55) u119 119),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R Z3048 u121 121),(R Z7367 u75 75),(R Z3048 u121 121),(R Z3048 u121 121)⟩,Z4025⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4697,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u32 Z1426 32),Z5852,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2335,Z6946,Z2335,Z2335⟩,⟨Z3339,Z7626,Z3339,Z3339⟩⟩,⟨⟨(R u13 Z620 13),Z5091,(R u13 Z620 13),(R u13 Z620 13)⟩,⟨(R u32 Z1627 32),Z6148,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2484 112),(R (R Z7103 u55 55) u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3542,(R (R Z7845 u55 55) u119 119),Z3542,Z3542⟩⟩,⟨⟨Z941,Z5264,Z941,Z941⟩,⟨Z1881,(R (R Z6434 u55 55) u119 119),Z1881,Z1881⟩,⟨(R Z2781 u117 117),(R Z7262 u74 74),(R Z2781 u117 117),(R Z2781 u117 117)⟩,Z3810⟩,⟨⟨(R (R Z1172 u21 21) u55 55),Z5658,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u112 Z2070 112),(R Z6765 u75 75),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3108,(R Z7385 u75 75),Z3108,Z3108⟩,Z4169⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4854,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u13 Z1482 13),Z5943,(R u13 Z1482 13),(R u13 Z1482 13)⟩,⟨(R u48 Z2364 48),Z7006,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3397,(R Z7779 u105 105),Z3397,Z3397⟩⟩,⟨⟨(R u13 Z677 13),Z5141,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R u96 Z1651 96),(R Z6210 u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2605 113),(R Z7153 u105 105),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3620⟩,⟨⟨Z1005,Z5310,Z1005,Z1005⟩,⟨(R u34 Z1931 34),(R Z6604 u105 105),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7280 u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3855⟩,⟨⟨(R u32 Z1219 32),Z5727,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u34 Z2156 34),Z6851,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z3163,Z7500,Z3163,Z3163⟩,Z4241⟩⟩,⟨⟨⟨Z378,Z4947,Z378,Z378⟩,⟨(R u32 Z1534 32),Z6020,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2409 48),(R (R Z7027 u55 55) u119 119),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3443,(R Z7801 u105 105),Z3443,Z3443⟩⟩,⟨⟨Z743,Z5178,Z743,Z743⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6239 u75 75),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2671,(R (R Z7175 u74 74) u75 75),Z2671,Z2671⟩,Z3668⟩,⟨⟨Z1031,Z5405,Z1031,Z1031⟩,⟨(R Z1976 u98 98),(R Z6648 u105 105),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z3009,(R Z7317 u75 75),Z3009,Z3009⟩,Z3875⟩,⟨⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5759,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R Z2236 u105 105),(R (R Z6874 u55 55) u119 119),(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R Z3235 u55 55),(R (R (R Z7548 u55 55) u105 105) u119 119),(R Z3235 u55 55),(R Z3235 u55 55)⟩,Z4445⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z4485,Z158,Z158⟩,⟨(R Z1329 u25 25),Z5784,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R (R Z2241 u75 75) u105 105),Z6888,(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,⟨(R Z3261 u119 119),(R (R Z7557 u55 55) u119 119),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z404,Z5015,Z404,Z404⟩,⟨(R u96 Z1549 96),(R Z6038 u75 75),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2431 112),(R Z7040 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3454,Z7806,Z3454,Z3454⟩⟩,⟨⟨(R Z774 u77 77),Z5188,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1797,(R Z6259 u75 75),Z1797,Z1797⟩,⟨Z2676,(R (R Z7183 u74 74) u75 75),Z2676,Z2676⟩,Z3686⟩,⟨⟨Z1041,Z5415,Z1041,Z1041⟩,⟨Z1995,(R (R Z6660 u55 55) u119 119),Z1995,Z1995⟩,⟨Z3030,(R (R Z7325 u75 75) u105 105),Z3030,Z3030⟩,Z3880⟩⟩,⟨⟨⟨(R u13 (R u1 Z199 1) 13),Z4625,(R u13 (R u1 Z199 1) 13),(R u13 (R u1 Z199 1) 13)⟩,⟨(R u89 Z1397 89),Z5826,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2286 112),(R Z6914 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3322,Z7610,Z3322,Z3322⟩⟩,⟨⟨Z565,Z5066,Z565,Z565⟩,⟨(R u32 Z1582 32),(R Z6102 u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2473 112),Z7082,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3510,(R Z7824 u105 105),Z3510,Z3510⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5242,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R Z1865 u98 98),(R (R Z6386 u55 55) u119 119),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R Z2757 u50 50),(R (R Z7220 u74 74) u105 105),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3764⟩,⟨⟨(R u85 Z1125 85),Z5537,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u48 Z2041 48),Z6743,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3075,(R (R (R Z7373 u55 55) u75 75) u119 119),Z3075,Z3075⟩,Z4053⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4746,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1444 96),Z5863,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z2346 u77 77) u105 105),Z6962,(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,⟨Z3372,Z7632,Z3372,Z3372⟩⟩,⟨⟨(R u13 Z628 13),Z5110,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u32 Z1636 32),(R (R Z6170 u74 74) u75 75),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2506 113),Z7140,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3575⟩,⟨⟨Z969,Z5272,Z969,Z969⟩,⟨(R Z1894 u33 33),Z6570,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R Z2864 u55 55),(R Z7267 u74 74),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3827⟩,⟨⟨(R u85 Z1188 85),Z5686,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6776 u75 75),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3120,(R (R (R Z7392 u55 55) u75 75) u119 119),Z3120,Z3120⟩,Z4189⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4903,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u85 Z1507 85),(R Z5966 u75 75),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2385 112),(R (R Z7012 u55 55) u119 119),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3420,(R (R Z7787 u55 55) u119 119),Z3420,Z3420⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5146,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u96 Z1656 96),(R Z6216 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2628,Z7158,Z2628,Z2628⟩,Z3639⟩,⟨⟨Z1016,Z5350,Z1016,Z1016⟩,⟨Z1948,Z6620,Z1948,Z1948⟩,⟨Z2989,(R (R (R Z7288 u55 55) u74 74) u119 119),Z2989,Z2989⟩,Z3860⟩,⟨⟨(R u96 Z1236 96),Z5738,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R Z2186 u74 74) u98 98) u105 105),Z6857,(R (R (R Z2186 u74 74) u98 98) u105 105),(R (R (R Z2186 u74 74) u98 98) u105 105)⟩,⟨Z3182,(R (R Z7535 u55 55) u119 119),Z3182,Z3182⟩,Z4333⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4525,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u89 Z1338 89),Z5801,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u48 Z2254 48),Z6896,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7565,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z475,Z5047,Z475,Z475⟩,⟨(R u96 Z1559 96),Z6050,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2435 112),(R Z7047 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3488,Z7810,Z3488,Z3488⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5192,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z6272 u75 75),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u49 Z2687 49),(R (R Z7187 u74 74) u75 75),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3703⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5459,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z2014,Z6680,Z2014,Z2014⟩,⟨Z3035,(R Z7330 u75 75),Z3035,Z3035⟩,Z3885⟩⟩,⟨⟨⟨(R u13 (R u1 Z212 1) 13),Z4661,(R u13 (R u1 Z212 1) 13),(R u13 (R u1 Z212 1) 13)⟩,⟨Z1413,Z5842,Z1413,Z1413⟩,⟨(R u13 Z2308 13),(R Z6924 u75 75),(R u13 Z2308 13),(R u13 Z2308 13)⟩,⟨Z3326,(R (R (R Z7614 u55 55) u105 105) u119 119),Z3326,Z3326⟩⟩,⟨⟨Z588,Z5070,Z588,Z588⟩,⟨(R u96 Z1602 96),Z6115,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2477 112),Z7089,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3531,(R (R (R Z7829 u55 55) u105 105) u119 119),Z3531,Z3531⟩⟩,⟨⟨Z927,Z5257,Z927,Z927⟩,⟨Z1869,Z6414,Z1869,Z1869⟩,⟨Z2774,(R Z7225 u74 74),Z2774,Z2774⟩,Z3771⟩,⟨⟨(R u85 Z1129 85),Z5621,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u48 Z2048 48),(R Z6755 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3086,(R (R Z7377 u75 75) u105 105),Z3086,Z3086⟩,Z4097⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4767,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1451 96),Z5869,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2350 48),(R (R Z6967 u55 55) u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3384,(R (R Z7772 u55 55) u119 119),Z3384,Z3384⟩⟩,⟨⟨(R u13 Z638 13),Z5127,(R u13 Z638 13),(R u13 Z638 13)⟩,⟨(R u96 Z1644 96),(R Z6198 u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2552 113),(R Z7145 u105 105),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3613⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5293,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6584,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R Z2890 u119 119),(R Z7271 u74 74),(R Z2890 u119 119),(R Z2890 u119 119)⟩,Z3831⟩,⟨⟨(R u32 Z1206 32),Z5700,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2136,Z6800,Z2136,Z2136⟩,⟨Z3147,Z7492,Z3147,Z3147⟩,Z4209⟩⟩,⟨⟨⟨Z353,Z4912,Z353,Z353⟩,⟨(R u32 Z1521 32),Z5996,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2389 112),(R Z7016 u105 105),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3430,(R (R Z7791 u55 55) u119 119),Z3430,Z3430⟩⟩,⟨⟨Z724,Z5159,Z724,Z724⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),(R Z6222 u74 74),(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,⟨Z2648,(R (R Z7163 u55 55) u119 119),Z2648,Z2648⟩,Z3647⟩,⟨⟨Z1022,Z5372,Z1022,Z1022⟩,⟨Z1959,(R Z6630 u105 105),Z1959,Z1959⟩,⟨(R Z2994 u121 121),(R Z7307 u75 75),(R Z2994 u121 121),(R Z2994 u121 121)⟩,Z3864⟩,⟨⟨(R u96 Z1244 96),Z5744,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2192,Z6861,Z2192,Z2192⟩,⟨Z3201,Z7540,Z3201,Z3201⟩,Z4353⟩⟩⟩,⟨⟨⟨⟨Z186,Z4561,Z186,Z186⟩,⟨(R Z1359 u74 74),Z5812,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2261 48),(R (R Z6901 u74 74) u75 75),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7601 u55 55) u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5056,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1574 32),Z6080,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2457 48),(R Z7054 u75 75),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3495,Z7816,Z3495,Z3495⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5203,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u34 Z1820 34),(R Z6286 u75 75),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨Z2742,(R (R Z7208 u74 74) u105 105),Z2742,Z2742⟩,Z3715⟩,⟨⟨Z1112,Z5480,Z1112,Z1112⟩,⟨Z2025,(R (R Z6694 u55 55) u119 119),Z2025,Z2025⟩,⟨Z3045,(R Z7364 u75 75),Z3045,Z3045⟩,Z3989⟩⟩,⟨⟨⟨Z263,Z4681,Z263,Z263⟩,⟨(R u32 Z1420 32),Z5848,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u13 Z2314 13),(R (R (R Z6928 u55 55) u75 75) u119 119),(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨Z3333,(R (R Z7619 u55 55) u119 119),Z3333,Z3333⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5083,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1606 96),Z6138,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2481 112),Z7094,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3538,(R (R Z7839 u55 55) u119 119),Z3538,Z3538⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5261,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1874,Z6426,Z1874,Z1874⟩,⟨Z2778,(R Z7259 u74 74),Z2778,Z2778⟩,Z3794⟩,⟨⟨Z1148,Z5644,Z1148,Z1148⟩,⟨(R u112 Z2064 112),(R (R (R Z6760 u55 55) u74 74) u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3104,(R (R Z7381 u75 75) u105 105),Z3104,Z3104⟩,Z4153⟩⟩,⟨⟨⟨Z309,Z4779,Z309,Z309⟩,⟨(R u96 Z1458 96),Z5875,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2361 48),(R Z7002 u105 105),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3393,(R Z7776 u105 105),Z3393,Z3393⟩⟩,⟨⟨(R u13 (R Z644 u9 9) 13),Z5137,(R u13 (R Z644 u9 9) 13),(R u13 (R Z644 u9 9) 13)⟩,⟨(R u96 Z1648 96),(R (R Z6207 u74 74) u105 105),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2574 u98 98),Z7149,(R Z2574 u98 98),(R Z2574 u98 98)⟩,Z3617⟩,⟨⟨Z992,Z5305,Z992,Z992⟩,⟨(R u34 Z1925 34),Z6596,(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨Z2958,(R (R Z7275 u74 74) u105 105),Z2958,Z2958⟩,Z3848⟩,⟨⟨(R u32 Z1215 32),Z5712,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u34 Z2145 34),(R Z6811 u105 105),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R (R Z3156 u117 117) u121 121),Z7496,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩,Z4225⟩⟩,⟨⟨⟨Z372,Z4927,Z372,Z372⟩,⟨(R u32 Z1531 32),Z6012,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2404 48),(R Z7020 u105 105),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3436,(R Z7798 u105 105),Z3436,Z3436⟩⟩,⟨⟨(R u13 Z738 13),Z5172,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R Z6230 u74 74),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨Z2663,(R (R Z7168 u55 55) u119 119),Z2663,Z2663⟩,Z3663⟩,⟨⟨Z1027,Z5391,Z1027,Z1027⟩,⟨(R Z1972 u98 98),(R Z6642 u105 105),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2999,(R Z7314 u75 75),Z2999,Z2999⟩,Z3871⟩,⟨⟨(R u89 (R u73 Z1283 73) 89),Z5750,(R u89 (R u73 Z1283 73) 89),(R u89 (R u73 Z1283 73) 89)⟩,⟨Z2204,(R Z6866 u105 105),Z2204,Z2204⟩,⟨Z3210,Z7544,Z3210,Z3210⟩,Z4401⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4601,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R Z1381 u25 25),Z5816,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u112 Z2279 112),(R Z6909 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3318,Z7606,Z3318,Z3318⟩⟩,⟨⟨Z531,Z5061,Z531,Z531⟩,⟨(R u32 Z1578 32),Z6092,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2467 48),(R Z7063 u75 75),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3503,(R Z7820 u105 105),Z3503,Z3503⟩⟩,⟨⟨Z883,Z5224,Z883,Z883⟩,⟨(R u34 Z1834 34),Z6366,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2749,(R Z7212 u74 74),Z2749,Z2749⟩,Z3760⟩,⟨⟨(R Z1119 u21 21),Z5501,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R Z2029 u119 119),Z6704,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R Z3049 u121 121),(R Z7369 u75 75),(R Z3049 u121 121),(R Z3049 u121 121)⟩,Z4029⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4701,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u32 Z1430 32),Z5855,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2342 u105 105),Z6950,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3351,(R (R Z7627 u55 55) u119 119),Z3351,Z3351⟩⟩,⟨⟨(R u13 Z621 13),Z5097,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u32 Z1628 32),Z6150,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2485 112),Z7106,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3564,(R (R Z7850 u55 55) u119 119),Z3564,Z3564⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5265,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1885,(R (R Z6436 u55 55) u119 119),Z1885,Z1885⟩,⟨(R Z2782 u117 117),(R Z7263 u74 74),(R Z2782 u117 117),(R Z2782 u117 117)⟩,Z3813⟩,⟨⟨(R u85 Z1175 85),Z5661,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2071 112),(R Z6771 u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3109,(R Z7387 u75 75),Z3109,Z3109⟩,Z4173⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4860,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R (R Z1488 u21 21) u25 25),Z5951,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨(R u112 Z2375 112),Z7007,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3399,(R Z7781 u105 105),Z3399,Z3399⟩⟩,⟨⟨(R u13 Z678 13),Z5142,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨(R u96 Z1652 96),(R Z6211 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2615 113),(R (R (R Z7154 u55 55) u105 105) u119 119),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3632⟩,⟨⟨Z1010,Z5322,Z1010,Z1010⟩,⟨Z1934,Z6606,Z1934,Z1934⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7282 u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3856⟩,⟨⟨(R u32 Z1221 32),Z5732,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2159,(R (R Z6852 u55 55) u119 119),Z2159,Z2159⟩,⟨Z3175,Z7531,Z3175,Z3175⟩,Z4245⟩⟩,⟨⟨⟨Z379,Z4950,Z379,Z379⟩,⟨(R u32 Z1535 32),Z6022,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2411 48),(R (R Z7032 u55 55) u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3445,(R Z7802 u105 105),Z3445,Z3445⟩⟩,⟨⟨Z749,Z5183,Z749,Z749⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6242 u75 75),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2672,(R (R Z7179 u74 74) u75 75),Z2672,Z2672⟩,Z3670⟩,⟨⟨Z1035,Z5409,Z1035,Z1035⟩,⟨Z1977,(R Z6650 u105 105),Z1977,Z1977⟩,⟨Z3018,(R Z7318 u75 75),Z3018,Z3018⟩,Z3876⟩,⟨⟨Z1307,Z5760,Z1307,Z1307⟩,⟨(R (R Z2237 u75 75) u105 105),(R (R Z6880 u55 55) u119 119),(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨(R Z3236 u55 55),(R Z7549 u105 105),(R Z3236 u55 55),(R Z3236 u55 55)⟩,Z4449⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28740 ok28740)
