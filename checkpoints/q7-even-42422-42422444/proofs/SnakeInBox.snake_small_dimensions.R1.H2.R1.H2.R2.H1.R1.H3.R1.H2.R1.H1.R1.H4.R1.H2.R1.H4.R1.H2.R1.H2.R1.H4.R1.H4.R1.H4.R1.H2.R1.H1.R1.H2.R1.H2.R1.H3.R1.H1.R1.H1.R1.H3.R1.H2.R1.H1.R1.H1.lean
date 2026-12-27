import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s42056 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 3178789) (lf 693636809342795798) (lf 2113542)) (node (lf 105014031999119) (lf 1080959579020197934) (lf 105014031999119) (lf 105014031999119)) (node (lf 954875284611965122) (lf 8043618171436002656284) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 8523604055) (lf 141298250317844) (lf 8523604055) (lf 8523604055))) (node (node (lf 42334217805837) (lf 3293523) (lf 129753378816036) (lf 42334217805837)) (node (lf 130304812884133) (lf 1144026468625399884) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551710733) (lf 9371864810638310735902) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127639757) (lf 13154656324) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 114910844559503) (lf 734172510832263184) (lf 114910844559503) (lf 114910844559503)) (node (lf 65424633258007) (lf 6862900443329807499280) (lf 65424633258007) (lf 65424633258007)) (node (lf 8855378520966094717072) (lf 7822347328837284118582) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 69827109511255) (lf 78074452492296) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 32437673631771) (lf 1116982328255512604) (lf 32437673631771) (lf 32437673631771)) (node (lf 12684992669) (lf 7527046284777389129752) (lf 12684992669) (lf 12684992669)) (node (lf 9076798002144061571222) (lf 9127862280) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1056889) (lf 9529622542) (lf 1056889) (lf 1056889)))) (node (node (node (lf 882795696314450053) (lf 3457325) (lf 891795194289471510) (lf 882795696314450053)) (node (lf 1319057) (lf 1080962877555081268) (lf 1319057) (lf 1319057)) (node (lf 963883583378350274) (lf 9371927859933582409756) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 778333) (lf 141303619682324) (lf 778333) (lf 778333))) (node (node (lf 112711552835717) (lf 3490145) (lf 9076743930354720194596) (lf 112711552835717)) (node (lf 3288719405) (lf 1144030864524427348) (lf 3288719405) (lf 3288719405)) (node (lf 130306155323533) (lf 9372080983420424912926) (lf 130306155323533) (lf 130306155323533)) (node (lf 16174932143) (lf 15838748780) (lf 16174932143) (lf 16174932143))) (node (node (lf 1243039678521868309) (lf 981891930814890000) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 3825639449) (lf 7822257235954015617040) (lf 3825639449) (lf 3825639449)) (node (lf 8043744303020015894674) (lf 8043744288718243676218) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1144050661371822294) (lf 90169080578056) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 120409073885339) (lf 954870333990141982) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325087) (lf 7896107267041817853976) (lf 12819325087) (lf 12819325087)) (node (lf 14564384969) (lf 141296639574028) (lf 14564384969) (lf 14564384969)) (node (lf 3416479) (lf 9002749776382260445198) (lf 3416479) (lf 3416479)))) (node (node (node (lf 40133852274697) (lf 3408193) (lf 9076897045045469675542) (lf 40133852274697)) (node (lf 810742502000967812) (lf 1135007172595253302) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14564270279) (lf 9297933719155262193694) (lf 14564270279) (lf 14564270279)) (node (lf 1777825) (lf 1157559254720086038) (lf 1777825) (lf 1777825))) (node (node (lf 9961593105864873598982) (lf 3277173) (lf 115462009143366) (lf 9961593105864873598982)) (node (lf 16174686381) (lf 1135039058432458864) (lf 16174686381) (lf 16174686381)) (node (lf 14027448463) (lf 9298140892434703007788) (lf 14027448463) (lf 14027448463)) (node (lf 1974481) (lf 945863679390810145) (lf 1974481) (lf 1974481))) (node (node (lf 100615582834835) (lf 878304192119652376) (lf 100615582834835) (lf 100615582834835)) (node (lf 499771) (lf 5829873772398985314328) (lf 499771) (lf 499771)) (node (lf 134704738771141) (lf 9372026966613175435342) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905641107641) (lf 78074720927756) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 33537051025421) (lf 954870334661230632) (lf 33537051025421) (lf 33537051025421)) (node (lf 96718788214909369626001440) (lf 7379409283991684235292) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087635) (lf 891801246301208588) (lf 6376087635) (lf 6376087635)) (node (lf 3408145) (lf 882787994900283412) (lf 3408145) (lf 3408145)))) (node (node (node (lf 756688309946753156) (lf 3162443) (lf 909811792090644506) (lf 756688309946753156)) (node (lf 19998818348) (lf 954873083104755784) (lf 19998818348) (lf 19998818348)) (node (lf 120410416455883) (lf 9150404802561591132190) (lf 120410416455883) (lf 120410416455883)) (node (lf 16644964520) (lf 11007172644) (lf 16644964520) (lf 16644964520))) (node (node (lf 1187857) (lf 3342715) (lf 909835981346619442) (lf 1187857)) (node (lf 64324987412501) (lf 7600743184681767469072) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436448841) (lf 7896044232040197341236) (lf 5436448841) (lf 5436448841)) (node (lf 136905641320661) (lf 1157559257941311558) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 48929945346069) (lf 1144003925751349272) (lf 48929945346069) (lf 48929945346069)) (node (lf 4094124077) (lf 6715326495137909162008) (lf 4094124077) (lf 4094124077)) (node (lf 135804250415315) (lf 88519813898248) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389500989) (lf 7305649320498383061004) (lf 8389500989) (lf 8389500989))) (node (node (lf 52228882915351) (lf 981891932693938220) (lf 52228882915351) (lf 52228882915351)) (node (lf 9445588753034933305504) (lf 6862972507520915324956) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241869909) (lf 738678859104550926) (lf 6241869909) (lf 6241869909)) (node (lf 3522841) (lf 14093533204) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1204363) (lf 3326245) (lf 738672805616582678) (lf 1204363)) (node (lf 8191075032088930599054) (lf 1144009973803499566) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 954875284410613892) (lf 9371783744745506291740) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8523603999) (lf 2105364) (lf 8523603999) (lf 8523603999))) (node (node (lf 86321394720907) (lf 3539285) (lf 945846087204618276) (lf 86321394720907)) (node (lf 1062952877965025444) (lf 1080977171206242382) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 59928551661581) (lf 8855392005370522796062) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091565) (lf 13288874054) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7674638256168252850316) (lf 774708755769425936) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 104465954168982) (lf 7822131135164449013776) (lf 104465954168982) (lf 104465954168982)) (node (lf 185823237144659) (lf 9371909859828724056118) (lf 185823237144659) (lf 185823237144659)) (node (lf 8523800631) (lf 9126969352) (lf 8523800631) (lf 8523800631))) (node (node (lf 1270046982769180699) (lf 774708756708950046) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1564735) (lf 9371720692151699734552) (lf 1564735) (lf 1564735)) (node (lf 1777753) (lf 882794046778015752) (lf 1777753) (lf 1777753)) (node (lf 2105593) (lf 82472901722126) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1543626759) (lf 3522863) (lf 1107967979624480790) (lf 1543626759)) (node (lf 1315079681447624741) (lf 837769597188259894) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1646665) (lf 6420223629252828135454) (lf 1646665) (lf 1646665)) (node (lf 761937) (lf 738672804677034006) (lf 761937) (lf 761937))) (node (node (lf 7527046280383705464964) (lf 3244397) (lf 13556596786) (lf 7527046280383705464964)) (node (lf 3288703017) (lf 1080981569252753494) (lf 3288703017) (lf 3288703017)) (node (lf 1062963875027697804) (lf 9372026945722454507560) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 139654084772014) (lf 17248993398) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 17044108140551) (lf 734172511369134104) (lf 17044108140551) (lf 17044108140551)) (node (lf 8120639513) (lf 7822320286348798918672) (lf 8120639513) (lf 8120639513)) (node (lf 1744981) (lf 9298140900131284402234) (lf 1744981) (lf 1744981)) (node (lf 1144050111280234678) (lf 9127215112) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 120407194820747) (lf 981891931754414110) (lf 120407194820747) (lf 120407194820747)) (node (lf 17114325175) (lf 9371864807339775852568) (lf 17114325175) (lf 17114325175)) (node (lf 16711885013) (lf 725164211797442572) (lf 16711885013) (lf 16711885013)) (node (lf 3547567) (lf 111060204470286) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205143287027277830) (lf 3522881) (lf 7748371185964799000602) (lf 9740205143287027277830)) (node (lf 1333096279248805896) (lf 918836589504331834) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 119310502109321) (lf 7822203200455068467230) (lf 119310502109321) (lf 119310502109321)) (node (lf 1990891) (lf 10805788698) (lf 1990891) (lf 1990891))) (node (node (lf 96217938927759) (lf 3375481) (lf 115462277578826) (lf 96217938927759)) (node (lf 32439284441139) (lf 1144050655733727352) (lf 32439284441139) (lf 32439284441139)) (node (lf 122609439694991) (lf 9372080991117006307372) (lf 122609439694991) (lf 122609439694991)) (node (lf 16443662547) (lf 1157554859760517188) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782161559) (lf 927831143637172248) (lf 118209782161559) (lf 118209782161559)) (node (lf 3959840795) (lf 6862891440528599253016) (lf 3959840795) (lf 3959840795)) (node (lf 134154714497220) (lf 9372062998708729348180) (lf 134154714497220) (lf 134154714497220)) (node (lf 8523849787) (lf 1062926485121302540) (lf 8523849787) (lf 8523849787))) (node (node (lf 85837127537679366701088780) (lf 1080956280485314600) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564833) (lf 7895918118056491204636) (lf 1564833) (lf 1564833)) (node (lf 50033349713947) (lf 1157540562351046668) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522833) (lf 738675003700232212) (lf 3522833) (lf 3522833)))) (node (node (node (lf 900812294652559497) (lf 3342667) (lf 1107970178647736346) (lf 900812294652559497)) (node (lf 3288703013) (lf 1080973872671359048) (lf 3288703013) (lf 3288703013)) (node (lf 120410282221707) (lf 7527109338470707314718) (lf 120410282221707) (lf 120410282221707)) (node (lf 1941739) (lf 882795697723179044) (lf 1941739) (lf 1941739))) (node (node (lf 44531361898505) (lf 3441021) (lf 945866977925742642) (lf 44531361898505)) (node (lf 93091568025198314593337380) (lf 9371630615761105649680) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436416017) (lf 9371864822732938641460) (lf 5436416017) (lf 5436416017)) (node (lf 134706483601589) (lf 1157554860163170378) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 84628054252200188107210760) (lf 783715955829489692) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094074909) (lf 7600770210677578252312) (lf 4094074909) (lf 4094074909)) (node (lf 122609976631495) (lf 108862456733766) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153060609204256956) (lf 107761535320076) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 34636696838159) (lf 1144008874291871788) (lf 34636696838159) (lf 34636696838159)) (node (lf 1728707) (lf 7379508363183486566428) (lf 1728707) (lf 1728707)) (node (lf 6241820749) (lf 891801246435426318) (lf 6241820749) (lf 6241820749)) (node (lf 3326235) (lf 108856349179924) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1597587) (lf 3522857) (lf 10066739222) (lf 1597587)) (node (lf 1318945) (lf 918833290969448500) (lf 1318945) (lf 1318945)) (node (lf 43435608825863) (lf 9371864809538799108124) (lf 43435608825863) (lf 43435608825863)) (node (lf 17114587355) (lf 108856349040660) (lf 17114587355) (lf 17114587355))) (node (node (lf 112710479093899) (lf 3539287) (lf 7748524313849688014884) (lf 112710479093899)) (node (lf 8707709976289488437388) (lf 963886879429279828) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082885) (lf 8855401012569777553438) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135039063399415980) (lf 13557047370) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 14161207443) (lf 819744752043212816) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974287310998) (lf 6420241635954756255760) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 118211795902611) (lf 9372080996614564446262) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905775538391) (lf 6051207670890045292552) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 87421711769747) (lf 810737553727979550) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228309039) (lf 7896017195049270280216) (lf 4228309039) (lf 4228309039)) (node (lf 5973401625) (lf 945844441561317384) (lf 5973401625) (lf 5973401625)) (node (lf 3195139) (lf 693632411296284686) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1122313) (lf 3309875) (lf 7453376400973216923670) (lf 1122313)) (node (lf 99517413531813) (lf 954863187500105782) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120453641) (lf 6420241643651337650206) (lf 44535120453641) (lf 44535120453641)) (node (lf 663585) (lf 88520752775190) (lf 663585) (lf 663585))) (node (node (lf 1171471) (lf 3375473) (lf 16509747250) (lf 1171471)) (node (lf 7583703081) (lf 1144031964036055126) (lf 7583703081) (lf 7583703081)) (node (lf 52232104534087) (lf 7527091331768779194412) (lf 52232104534087) (lf 52232104534087)) (node (lf 1974385) (lf 115459526115378) (lf 1974385) (lf 1974385))) (node (node (lf 47832447000599) (lf 756694357796782104) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622839) (lf 9298059812248247402512) (lf 16711622839) (lf 16711622839)) (node (lf 64327135158293) (lf 9372026963314640552008) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710259286072) (lf 115457848393736) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 8043492070650799079562) (lf 1144003926154002462) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9371806279240076607646) (lf 9372062965723380514840) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16711884953) (lf 1157515273583230988) (lf 16711884953) (lf 16711884953)) (node (lf 3211529) (lf 135249460641806) (lf 3211529) (lf 3211529)))) (node (node (node (lf 92918464454789) (lf 3260741) (lf 108861986488346) (lf 92918464454789)) (node (lf 101716168319113) (lf 963872585778118714) (lf 101716168319113) (lf 101716168319113)) (node (lf 7969930299079227113608) (lf 7379508364282998194206) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1990819) (lf 882794047985975322) (lf 1990819) (lf 1990819))) (node (node (lf 113810124955787) (lf 3473785) (lf 129756465823826) (lf 113810124955787)) (node (lf 168229171806259) (lf 5829855753602429288464) (lf 168229171806259) (lf 168229171806259)) (node (lf 13893165199) (lf 9371783754641110941742) (lf 13893165199) (lf 13893165199)) (node (lf 68727597867093) (lf 1157560357318737988) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 819742003801809042) (lf 963859940656201752) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 104466222637210) (lf 7895909108658213191704) (lf 104466222637210) (lf 104466222637210)) (node (lf 65426781003847) (lf 9372081014206750490710) (lf 65426781003847) (lf 65426781003847)) (node (lf 207816154382394) (lf 6051225687487578062860) (lf 207816154382394) (lf 207816154382394))) (node (node (lf 103914386186381) (lf 819749701120606252) (lf 103914386186381) (lf 103914386186381)) (node (lf 1548449) (lf 9297870667660967264284) (lf 1548449) (lf 1548449)) (node (lf 122610245066907) (lf 1107974028415385612) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326229) (lf 891802890870751252) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10403045515) (lf 3490125) (lf 8707755000186771390490) (lf 10403045515)) (node (lf 4094009357) (lf 954875282128011340) (lf 4094009357) (lf 4094009357)) (node (lf 8043708269824413548682) (lf 8043618172535514284062) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 68727060930637) (lf 945846087204503585) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 82208726765350394861289480) (lf 3359103) (lf 1108019656671526962) (lf 82208726765350394861289480)) (node (lf 103366442524836) (lf 7379400270195359711248) (lf 103366442524836) (lf 103366442524836)) (node (lf 16174948559) (lf 9372080995515052818484) (lf 16174948559) (lf 16174948559)) (node (lf 139104664330421) (lf 1098993768604794962) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 119309428007063) (lf 878304192388087836) (lf 119309428007063) (lf 119309428007063)) (node (lf 8389107741) (lf 8855148807692109463576) (lf 8389107741) (lf 8389107741)) (node (lf 118211661586583) (lf 1157502079175065608) (lf 118211661586583) (lf 118211661586583)) (node (lf 14093889002893308837950) (lf 129751768203276) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 86441664369572614550798350) (lf 900815593925050414) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1459212463857270853) (lf 7896026204447548293148) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6241755165) (lf 1157554856136638478) (lf 6241755165) (lf 6241755165)) (node (lf 3473693) (lf 945863679390810132) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 13221568645) (lf 3309867) (lf 115458787917846) (lf 13221568645)) (node (lf 270353) (lf 963869287243235380) (lf 270353) (lf 270353)) (node (lf 5302181895) (lf 9371909845535072895004) (lf 5302181895) (lf 5302181895)) (node (lf 14967038111) (lf 141301337702420) (lf 14967038111) (lf 14967038111))) (node (node (lf 112710479126669) (lf 3375457) (lf 7748542328248197529636) (lf 112710479126669)) (node (lf 11879702671) (lf 1080980469741125716) (lf 11879702671) (lf 11879702671)) (node (lf 112713566560397) (lf 9150566932148176764958) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114734827) (lf 14093918290) (lf 17114734827) (lf 17114734827))) (node (node (lf 46731190542357) (lf 927831143100301328) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825655849) (lf 7527055287578597376016) (lf 3825655849) (lf 3825655849)) (node (lf 120410953375891) (lf 9298077849736501100602) (lf 120410953375891) (lf 120410953375891)) (node (lf 140204310421719) (lf 9002686722688942260232) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 102814874558611) (lf 900809546275553310) (lf 102814874558611) (lf 102814874558611)) (node (lf 8523341871) (lf 7527109335172172431384) (lf 8523341871) (lf 8523341871)) (node (lf 8120901705) (lf 1157559253780561928) (lf 8120901705) (lf 8120901705)) (node (lf 3293443) (lf 7748326143371455447054) (lf 3293443) (lf 3293443)))) (node (node (node (lf 22541666164743) (lf 3359031) (lf 9076707893861119770646) (lf 22541666164743)) (node (lf 6641602578041397330052) (lf 981884785264377910) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 119310502125765) (lf 7600833264370896437278) (lf 119310502125765) (lf 119310502125765)) (node (lf 2105567) (lf 945844442500841494) (lf 2105567) (lf 2105567))) (node (node (lf 43432789811215) (lf 3482023) (lf 129755526299716) (lf 43432789811215)) (node (lf 11879702673) (lf 1117012565295038554) (lf 11879702673) (lf 11879702673)) (node (lf 14027448523) (lf 9371783753541599313964) (lf 14027448523) (lf 14027448523)) (node (lf 1657395039200477232) (lf 141303753916466) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 10256632915856673923078) (lf 878297595049787416) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12416524441) (lf 9371864802941729341456) (lf 12416524441) (lf 12416524441)) (node (lf 102762974726248130400518164) (lf 9372026965513663807564) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16712130777) (lf 1098953083654127624) (lf 16712130777) (lf 16712130777))) (node (node (lf 8043618172539877081226) (lf 837761900606865448) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 466993) (lf 6420178592157042720796) (lf 466993) (lf 466993)) (node (lf 6241869899) (lf 882782497342234636) (lf 6241869899) (lf 6241869899)) (node (lf 3293453) (lf 7748542316153569624078) (lf 3293453) (lf 3293453)))) (node (node (node (lf 92919001391241) (lf 3424585) (lf 134150754304026) (lf 92919001391241)) (node (lf 12416524425) (lf 1080966176089964602) (lf 12416524425) (lf 12416524425)) (node (lf 1486237360290627659) (lf 8043591150937750011934) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16712081577) (lf 1098966830100152346) (lf 16712081577) (lf 16712081577))) (node (node (lf 927828394321764490) (lf 3219847) (lf 135255768875116) (lf 927828394321764490)) (node (lf 33538661834773) (lf 6641512492847125954576) (lf 33538661834773) (lf 33538661834773)) (node (lf 5436465229) (lf 6863008549512073887796) (lf 5436465229) (lf 5436465229)) (node (lf 1675407239156768852) (lf 1157540566243360838) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 963870386419851410) (lf 1080953530968047640) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12617998490) (lf 6198817661073102192664) (lf 12617998490) (lf 12617998490)) (node (lf 65426780905495) (lf 9372081016405773746266) (lf 65426780905495) (lf 65426780905495)) (node (lf 2072701) (lf 8707556834106585333772) (lf 2072701) (lf 2072701))) (node (node (lf 103364831715468) (lf 927836092177694764) (lf 103364831715468) (lf 103364831715468)) (node (lf 2105529) (lf 6641602571436743295004) (lf 2105529) (lf 2105529)) (node (lf 999919527894007962) (lf 725164211931660302) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3408153) (lf 409620) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1155085) (lf 3162451) (lf 107763145932836) (lf 1155085)) (node (lf 97318390243469) (lf 1080976071694614604) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 9371783745845017919518) (lf 1679437) (lf 1679437)) (node (lf 1639378441600868428) (lf 409633) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 82209907429036952849055752) (lf 3506559) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 134153036538020) (lf 6198817656675055681552) (lf 134153036538020) (lf 134153036538020)) (node (lf 14027432081) (lf 9371846809433940754486) (lf 14027432081) (lf 14027432081)) (node (lf 1135041812513849524) (lf 630578715964833800) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 972878685320454294) (lf 954852741669879836) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 16980091067) (lf 7379454317788934766616) (lf 16980091067) (lf 16980091067)) (node (lf 135804653068439) (lf 725162012505718792) (lf 135804653068439) (lf 135804653068439)) (node (lf 1153061708849987774) (lf 7748515293456293724172) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 122606218076311) (lf 954870335063883822) (lf 122606218076311) (lf 122606218076311)) (node (lf 117111747322053) (lf 7527109337371195686940) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376087631) (lf 88521021014036) (lf 6376087631) (lf 6376087631)) (node (lf 3440927) (lf 1099008059235991572) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 1138821) (lf 3227941) (lf 7305604289999667413014) (lf 1138821)) (node (lf 122606218043535) (lf 1080971124630487086) (lf 122606218043535) (lf 122606218043535)) (node (lf 7822338331541218279556) (lf 8855274910680699322396) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6376054815) (lf 270356) (lf 6376054815) (lf 6376054815))) (node (node (lf 1206988891270283277) (lf 3342675) (lf 134151425392676) (lf 1206988891270283277)) (node (lf 130303739076749) (lf 954876383787122766) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162629) (lf 8043708244528061857822) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639725) (lf 13154394180) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 97316510998665) (lf 734173610343907344) (lf 97316510998665) (lf 97316510998665)) (node (lf 11437512784544570728470) (lf 7379409277394614468624) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 1728595) (lf 7896161326730020814902) (lf 1728595) (lf 1728595)) (node (lf 69827109511223) (lf 7305550239107557474312) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 50029859676187) (lf 1144003926019784732) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091053) (lf 7600833261072361553944) (lf 16980091053) (lf 16980091053)) (node (lf 9076770979996205891734) (lf 17248092168) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1056881) (lf 78068681179150) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1006706695) (lf 3506477) (lf 909809593067388950) (lf 1006706695)) (node (lf 1351843) (lf 1116991674574110772) (lf 1351843) (lf 1351843)) (node (lf 113263121064130) (lf 9372026939125384740892) (lf 113263121064130) (lf 113263121064130)) (node (lf 778329) (lf 135250735710228) (lf 778329) (lf 778329))) (node (node (lf 112711552966797) (lf 3514795) (lf 9003074047650059616292) (lf 112711552966797)) (node (lf 3288719401) (lf 1144030866671910996) (lf 3288719401) (lf 3288719401)) (node (lf 130305886822541) (lf 7379508369780556333096) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114685647) (lf 17248911468) (lf 17114685647) (lf 17114685647))) (node (node (lf 1243039680132481045) (lf 1080953530431176720) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 8120639541) (lf 7896044212248988041232) (lf 8120639541) (lf 8120639541)) (node (lf 8929188018558074372242) (lf 9371909862027747311674) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1144050661371822262) (lf 738665109035188232) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 102815008776339) (lf 963859941058854942) (lf 102815008776339) (lf 102815008776339)) (node (lf 17114325179) (lf 9298059816646293913624) (lf 17114325179) (lf 17114325179)) (node (lf 16711885015) (lf 725162012774154252) (lf 16711885015) (lf 16711885015)) (node (lf 3449251) (lf 9529868302) (lf 3449251) (lf 3449251)))) (node (node (node (lf 40134926016521) (lf 3440961) (lf 90170288537626) (lf 40134926016521)) (node (lf 1384489) (lf 1144014371850010678) (lf 1384489) (lf 1384489)) (node (lf 13490512009) (lf 6641611579735509680158) (lf 13490512009) (lf 13490512009)) (node (lf 2105553) (lf 1157560354231730198) (lf 2105553) (lf 2105553))) (node (node (lf 87420906365067) (lf 3309941) (lf 129755660517446) (lf 87420906365067)) (node (lf 11879653521) (lf 1144046257687216240) (lf 11879653521) (lf 11879653521)) (node (lf 13893198023) (lf 9371927868729675431980) (lf 13893198023) (lf 13893198023)) (node (lf 1974449) (lf 945863684692525124) (lf 1974449) (lf 1974449))) (node (node (lf 118207768879251) (lf 900809545872900120) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228341811) (lf 6346382606463792283672) (lf 4228341811) (lf 4228341811)) (node (lf 1098997070630109380) (lf 9372081009808703979598) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16711884985) (lf 8707502790911056789516) (lf 16711884985) (lf 16711884985))) (node (node (lf 51129237069837) (lf 963862690173468712) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564861) (lf 7526983236581629083676) (lf 1564861) (lf 1564861)) (node (lf 52232909840411) (lf 909815644810723340) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440913) (lf 891795194289242132) (lf 3440913) (lf 3440913)))) (node (node (node (lf 900803498022609028) (lf 3244363) (lf 945840589646479386) (lf 900803498022609028)) (node (lf 19998916652) (lf 963880282359513160) (lf 19998916652) (lf 19998916652)) (node (lf 129206509478091) (lf 9297978755151535980574) (lf 129206509478091) (lf 129206509478091)) (node (lf 16107765928) (lf 17248321572) (lf 16107765928) (lf 16107765928))) (node (node (lf 9346855575561) (lf 3375485) (lf 1062958370958917682) (lf 9346855575561)) (node (lf 64325255864341) (lf 7895891089861657165840) (lf 64325255864341) (lf 64325255864341)) (node (lf 7583965261) (lf 8043618184630142189620) (lf 7583965261) (lf 7583965261)) (node (lf 136905641320629) (lf 1107994370789785670) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 48929945329673) (lf 734173611149213724) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094124061) (lf 6862900447727854010392) (lf 4094124061) (lf 4094124061)) (node (lf 119311441748119) (lf 88520082333708) (lf 119311441748119) (lf 119311441748119)) (node (lf 114852675792886373586534460) (lf 7453223273088327909388) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 34636696870927) (lf 1080958479508570156) (lf 34636696870927) (lf 34636696870927)) (node (lf 1614019) (lf 7527055294175667142684) (lf 1614019) (lf 1614019)) (node (lf 6241869901) (lf 10805690382) (lf 6241869901) (lf 6241869901)) (node (lf 3244315) (lf 15838576660) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1335435) (lf 3424553) (lf 7453223278585886048278) (lf 1335435)) (node (lf 8191210140627843104918) (lf 819754099167117364) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1630279) (lf 7822338307344378200092) (lf 1630279) (lf 1630279)) (node (lf 105785658223678075989245982) (lf 10804936724) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 95117487743115) (lf 3359063) (lf 1062939679261081636) (lf 95117487743115)) (node (lf 1062946280693858444) (lf 1117005968225271886) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 100344827939109294114947140) (lf 9150539910550412492830) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057627309) (lf 17248600134) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7674638256168252850312) (lf 783715955024183312) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 135252682408119) (lf 7895918111459421437968) (lf 135252682408119) (lf 135252682408119)) (node (lf 185823505580115) (lf 9298140897932261146678) (lf 185823505580115) (lf 185823505580115)) (node (lf 69826975031351) (lf 74770146295816) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1270064574955225115) (lf 878296495940796446) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 4228341815) (lf 6715425574329711493144) (lf 4228341815) (lf 4228341815)) (node (lf 5973401685) (lf 1157532865501102088) (lf 5973401685) (lf 5973401685)) (node (lf 2105585) (lf 7453160223793056235534) (lf 2105585) (lf 2105585)))) (node (node (node (lf 4764852231) (lf 3162419) (lf 7305793441184017317910) (lf 4764852231)) (node (lf 160531650773029) (lf 900819991971561526) (lf 160531650773029) (lf 160531650773029)) (node (lf 44535120453701) (lf 6862945487022662680606) (lf 44535120453701) (lf 44535120453701)) (node (lf 761889) (lf 738678859641421846) (lf 761889) (lf 761889))) (node (node (lf 7527046286980976582794) (lf 3309933) (lf 14093533234) (lf 7527046286980976582794)) (node (lf 3288702993) (lf 1080981571400237142) (lf 3288702993) (lf 3288702993)) (node (lf 1062963875027648652) (lf 9372080988917983051816) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 131957100495022) (lf 107762944606258) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 30238650343447) (lf 878287699444989976) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639157) (lf 7896107262643771342864) (lf 12416639157) (lf 12416639157)) (node (lf 48933972369477) (lf 9371927876426256826426) (lf 48933972369477) (lf 48933972369477)) (node (lf 2039929) (lf 107761266884616) (lf 2039929) (lf 2039929))) (node (node (lf 120409073901723) (lf 1080953531370700830) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819226783) (lf 8043744270026546003992) (lf 12819226783) (lf 12819226783)) (node (lf 14564368537) (lf 1157509776025010188) (lf 14564368537) (lf 14564368537)) (node (lf 3358983) (lf 115458251046926) (lf 3358983) (lf 3358983)))) (node (node (node (lf 9740205152083120300038) (lf 3547567) (lf 8707601877799440515098) (lf 9740205152083120300038)) (node (lf 10920724719606218129416) (lf 927843788759089210) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 13490495625) (lf 8043564129339985739806) (lf 13490495625) (lf 13490495625)) (node (lf 1925315) (lf 17248239642) (lf 1925315) (lf 1925315))) (node (node (lf 113810124972175) (lf 3408249) (lf 129755928952906) (lf 113810124972175)) (node (lf 1378133375436881971) (lf 1144052854756982908) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 13893197967) (lf 7896044228741662457902) (lf 13893197967) (lf 13893197967)) (node (lf 16577880275) (lf 1098986072023400516) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615985488019) (lf 927848735823216664) (lf 100615985488019) (lf 100615985488019)) (node (lf 483379) (lf 7379400274593406222360) (lf 483379) (lf 483379)) (node (lf 134154915848388) (lf 9372081013107238862932) (lf 134154915848388) (lf 134154915848388)) (node (lf 8389353531) (lf 82472767504396) (lf 8389353531) (lf 8389353531))) (node (node (lf 85837127663781805736280084) (lf 1116985077504344104) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2105535) (lf 8043492070646436053020) (lf 2105535) (lf 2105535)) (node (lf 6107586587) (lf 1062926485121409036) (lf 6107586587) (lf 6107586587)) (node (lf 3178773) (lf 10334978068) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9597722763) (lf 3391821) (lf 7748515301152875118618) (lf 9597722763)) (node (lf 3288702989) (lf 1117002669690388552) (lf 3288702989) (lf 3288702989)) (node (lf 129206375243915) (lf 7600896314765679738910) (lf 129206375243915) (lf 129206375243915)) (node (lf 15906726091) (lf 891802890870751265) (lf 15906726091) (lf 15906726091))) (node (node (lf 26939175837705) (lf 3473789) (lf 1062960569982206002) (lf 26939175837705)) (node (lf 93091568025198314593222676) (lf 5829873768000938803216) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7583965201) (lf 9298122882434240004148) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028053) (lf 1107996569813041226) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 84628054252200188107194376) (lf 810737553593761820) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107765) (lf 7822131139562495524888) (lf 8389107765) (lf 8389107765)) (node (lf 135804653068499) (lf 141303082745889) (lf 135804653068499) (lf 135804653068499)) (node (lf 140754468896956) (lf 108861046964236) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 86440483642843358226989070) (lf 810743601377476654) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1613893) (lf 8043591149838238384156) (lf 1613893) (lf 1613893)) (node (lf 8389369941) (lf 909815644944941070) (lf 8389369941) (lf 8389369941)) (node (lf 3375389) (lf 129749620244500) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 873787397950750852) (lf 3162411) (lf 107762206408726) (lf 873787397950750852)) (node (lf 270367) (lf 927840490224205876) (lf 270367) (lf 270367)) (node (lf 5839069255) (lf 9298113862040845713436) (lf 5839069255) (lf 5839069255)) (node (lf 14967070879) (lf 108862456250388) (lf 14967070879) (lf 14967070879))) (node (node (lf 112711552835723) (lf 3211615) (lf 8707755005684329529380) (lf 112711552835723)) (node (lf 1433647) (lf 963886881576763476) (lf 1433647) (lf 1433647)) (node (lf 130306155323595) (lf 9150548917749667250206) (lf 130306155323595) (lf 130306155323595)) (node (lf 1080994218401956012) (lf 17248632906) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 14161240211) (lf 837759150552727568) (lf 14161240211) (lf 14161240211)) (node (lf 135252682399894) (lf 7600833256674315042832) (lf 135252682399894) (lf 135252682399894)) (node (lf 120410819158163) (lf 8043681238323460374586) (lf 120410819158163) (lf 120410819158163)) (node (lf 140204444672215) (lf 82472499068936) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 87421711769739) (lf 819744752982736926) (lf 87421711769739) (lf 87421711769739)) (node (lf 4228309023) (lf 7896026202248525037592) (lf 4228309023) (lf 4228309023)) (node (lf 5973385289) (lf 1157540562082611208) (lf 5973385289) (lf 5973385289)) (node (lf 3227907) (lf 7231817309306648477710) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13745036271623) (lf 3326259) (lf 9076689879462610255894) (lf 13745036271623)) (node (lf 95119098552453) (lf 954870335600754742) (lf 95119098552453) (lf 95119098552453)) (node (lf 48933166964745) (lf 6862963501421172195358) (lf 48933166964745) (lf 48933166964745)) (node (lf 106390194915959185433296928) (lf 882787994900373526) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 17043571204103) (lf 3408241) (lf 108864805060676) (lf 17043571204103)) (node (lf 7583703057) (lf 1144031966183538774) (lf 7583703057) (lf 7583703057)) (node (lf 43435743043599) (lf 9371765739143089799212) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657395039200706640) (lf 141303082745906) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 30238650327047) (lf 774708756306296856) (lf 30238650327047) (lf 30238650327047)) (node (lf 12416622761) (lf 9371846788543219826704) (lf 12416622761) (lf 12416622761)) (node (lf 64327135043605) (lf 9372081006510169096264) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872528070710125068344) (lf 129751499767816) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 8043618172539944263826) (lf 774711505823563816) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 516145) (lf 9372080980121890029592) (lf 516145) (lf 516145)) (node (lf 9150562459341049888920) (lf 10805673996) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3178765) (lf 909805195020877838) (lf 3178765) (lf 3178765)))) (node (node (node (lf 110510650499205) (lf 3293509) (lf 111061009776666) (lf 110510650499205)) (node (lf 12416524453) (lf 963877535123947578) (lf 12416524453) (lf 12416524453)) (node (lf 1663051) (lf 7600869293167915466782) (lf 1663051) (lf 1663051)) (node (lf 133056612024482) (lf 891801247240732698) (lf 133056612024482) (lf 133056612024482))) (node (node (lf 113811198697611) (lf 3506553) (lf 134154512400466) (lf 113811198697611)) (node (lf 1482805) (lf 6198790635077291409424) (lf 1482805) (lf 1482805)) (node (lf 14966972559) (lf 9371927869829187059758) (lf 14966972559) (lf 14966972559)) (node (lf 68727597867061) (lf 909835981346619425) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 963857191877664914) (lf 963877532842246168) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12752224443) (lf 8043483061248158040088) (lf 12752224443) (lf 12752224443)) (node (lf 47834326425623) (lf 9298239996915272777818) (lf 47834326425623) (lf 47834326425623)) (node (lf 1702429936700833850) (lf 84671790792716) (lf 1702429936700833850) (lf 1702429936700833850))) (node (node (lf 87971467575436) (lf 837764099630121004) (lf 87971467575436) (lf 87971467575436)) (node (lf 2105533) (lf 9371657643955939688476) (lf 2105533) (lf 2105533)) (node (lf 122610245001371) (lf 88520215658510) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162391) (lf 909817289648668692) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13624270987) (lf 3359055) (lf 9076689881661633511450) (lf 13624270987)) (node (lf 7315234829) (lf 963882481382768716) (lf 7315234829) (lf 7315234829)) (node (lf 8634004080183119200394) (lf 8855274911780210950174) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727060930605) (lf 1062939679260966945) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 82209907356971112272592904) (lf 3383707) (lf 7748524331441874059332) (lf 82209907356971112272592904)) (node (lf 1098981675520925860) (lf 7600761199080276983824) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14027448465) (lf 8043618185729653817398) (lf 14027448465) (lf 14027448465)) (node (lf 1135043461982863572) (lf 1108000967859552338) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 119309428007049) (lf 900809546141335580) (lf 119309428007049) (lf 119309428007049)) (node (lf 12685107381) (lf 9150296712871999160344) (lf 12685107381) (lf 12685107381)) (node (lf 135804116164759) (lf 725157614459142152) (lf 135804116164759) (lf 135804116164759)) (node (lf 17114783967) (lf 134149814779916) (lf 17114783967) (lf 17114783967))) (node (node (lf 86441664369572614550765582) (lf 918829992434565166) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 178125984563269) (lf 8043600157037493141532) (lf 178125984563269) (lf 178125984563269)) (node (lf 8389369885) (lf 1098966829294845966) (lf 8389369885) (lf 8389369885)) (node (lf 3490077) (lf 909835981346619412) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 11074117765) (lf 3326251) (lf 129752439291926) (lf 11074117765)) (node (lf 1319071) (lf 963877534721294388) (lf 1319071) (lf 1319071)) (node (lf 5839052807) (lf 8855419025868775440412) (lf 5839052807) (lf 5839052807)) (node (lf 17114587343) (lf 129753177489428) (lf 17114587343) (lf 17114587343))) (node (node (lf 112711552868493) (lf 3408225) (lf 8707773020082839044132) (lf 112711552868493)) (node (lf 12819226767) (lf 1117009266760155220) (lf 12819226767) (lf 12819226767)) (node (lf 130305886871693) (lf 9298140884738121613342) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175161551) (lf 17248698450) (lf 16175161551) (lf 16175161551))) (node (node (lf 46732801155093) (lf 954852740864573456) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825655833) (lf 7379508356586416799760) (lf 3825655833) (lf 3825655833)) (node (lf 133605092909203) (lf 9371864826031473524794) (lf 133605092909203) (lf 133605092909203)) (node (lf 140204310421687) (lf 84671522357256) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 120407060603027) (lf 900827138461597726) (lf 120407060603027) (lf 120407060603027)) (node (lf 8523341855) (lf 8043618169236979400728) (lf 8523341855) (lf 8523341855)) (node (lf 5973286937) (lf 1107974028146950152) (lf 5973286937) (lf 5973286937)) (node (lf 3318163) (lf 90169483231246) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40133852209159) (lf 3473719) (lf 8707809041183276679190) (lf 40133852209159)) (node (lf 810742502202319010) (lf 981891933365026870) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 13490512069) (lf 7822194193255813709854) (lf 13490512069) (lf 13490512069)) (node (lf 1826977) (lf 1062938032812687382) (lf 1826977) (lf 1826977))) (node (node (lf 43433863553039) (lf 3506545) (lf 134153572876356) (lf 43433863553039)) (node (lf 16174686383) (lf 1117012567442522202) (lf 16174686383) (lf 16174686383)) (node (lf 114912858300559) (lf 9371864818334892130348) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577380161132188794928) (lf 891820483057057825) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 10256777031044749778950) (lf 810737553325326360) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 16711622825) (lf 9372026932528314974224) (lf 16711622825) (lf 16711622825)) (node (lf 119311307530437) (lf 9298276018015710412876) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130745) (lf 1107960283043086344) (lf 16712130745) (lf 16712130745))) (node (node (lf 1286173) (lf 900812295390167080) (lf 1286173) (lf 1286173)) (node (lf 466977) (lf 6641539521041959993372) (lf 466977) (lf 466977)) (node (lf 51133398212635) (lf 882794047046451212) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326221) (lf 738672804676943892) (lf 3326221) (lf 3326221)))) (node (node (node (lf 110511187435657) (lf 3457353) (lf 135250265948186) (lf 110511187435657)) (node (lf 828759099802157192) (lf 1116994973108994106) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 181424653697099) (lf 6863008537417445982238) (lf 181424653697099) (lf 181424653697099)) (node (lf 16174882985) (lf 1107974029354909722) (lf 16174882985) (lf 16174882985))) (node (node (lf 927837190414786698) (lf 3244411) (lf 135256305746036) (lf 927837190414786698)) (node (lf 64325524299827) (lf 6862873421732043227152) (lf 64325524299827) (lf 64325524299827)) (node (lf 5436465225) (lf 7896026217641687826484) (lf 5436465225) (lf 5436465225)) (node (lf 1675407239156768820) (lf 1062958374515998790) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1253401) (lf 1116982327987077144) (lf 1253401) (lf 1253401)) (node (lf 12752216218) (lf 6346391613663047041048) (lf 12752216218) (lf 12752216218)) (node (lf 103367511432038939215151126) (lf 9372063014101892137072) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566573) (lf 90169349013516) (lf 8389566573) (lf 8389566573))) (node (node (lf 1302559) (lf 954857689941966892) (lf 1302559) (lf 1302559)) (node (lf 1450145) (lf 6862963500321660567580) (lf 1450145) (lf 1450145)) (node (lf 122060489244826) (lf 693632416597884942) (lf 122060489244826) (lf 122060489244826)) (node (lf 3424537) (lf 13153894420) (lf 3424537) (lf 3424537)))) (node (node (node (lf 24740957921293) (lf 3195219) (lf 108862657576996) (lf 24740957921293)) (node (lf 130304007577765) (lf 1117004868713644108) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551710789) (lf 7600977379558972555294) (lf 59928551710789) (lf 59928551710789)) (node (lf 1639371844329504812) (lf 1056818) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 79724190736521) (lf 3539327) (lf 79724190736521) (lf 79724190736521)) (node (lf 1098981675520925860) (lf 6346391609265000529936) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16174948553) (lf 8855355989767643299894) (lf 16174948553) (lf 16174948553)) (node (lf 1135043461982617780) (lf 76974940848136) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 7969822190145161576584) (lf 954870333855924252) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12685058221) (lf 6641602569237720039448) (lf 12685058221) (lf 12685058221)) (node (lf 135804116066455) (lf 725164211529007112) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105473) (lf 8707754992490189996044) (lf 2105473) (lf 2105473))) (node (node (lf 105014032031887) (lf 963865988708352046) (lf 105014032031887) (lf 105014032031887)) (node (lf 112713432342661) (lf 7600896313666168111132) (lf 112713432342661) (lf 112713432342661)) (node (lf 8523604059) (lf 141297579147284) (lf 8523604059) (lf 8523604059)) (node (lf 3473695) (lf 1108015258624950292) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 1204357) (lf 3260709) (lf 7453178242589612261398) (lf 1204357)) (node (lf 122608365592727) (lf 1116988376039227438) (lf 122608365592727) (lf 122608365592727)) (node (lf 918844288368394372) (lf 9150422815860589019164) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8523604047) (lf 1318932) (lf 8523604047) (lf 8523604047))) (node (node (lf 1207006484530069517) (lf 3391829) (lf 135250937036836) (lf 1207006484530069517)) (node (lf 130304812884109) (lf 963883583041880142) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535388872717) (lf 7896161313535881281566) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900154029) (lf 17248583748) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114908697043081) (lf 878288798419763216) (lf 114908697043081) (lf 114908697043081)) (node (lf 135802102669463) (lf 7526983229984559317008) (lf 135802102669463) (lf 135802102669463)) (node (lf 50033618231379) (lf 8043735279319965663286) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528440148023) (lf 9002650693891923230728) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 50031738724379) (lf 756694358199435294) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091037) (lf 7895981166252251250712) (lf 16980091037) (lf 16980091037)) (node (lf 9076798002144061472918) (lf 88519813251080) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105599) (lf 1098956382188765198) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1543577607) (lf 3359023) (lf 945838390623223830) (lf 1543577607)) (node (lf 1351717) (lf 1135006073083625524) (lf 1351717) (lf 1351717)) (node (lf 117661167575234) (lf 9372062967922403770396) (lf 117661167575234) (lf 117661167575234)) (node (lf 778273) (lf 141303753916436) (lf 778273) (lf 778273))) (node (node (lf 6346382602072256233604) (lf 3539297) (lf 13153894450) (lf 6346382602072256233604)) (node (lf 3288719377) (lf 981902377450422358) (lf 3288719377) (lf 3288719377)) (node (lf 1062963875027697860) (lf 9371765736944066543656) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17114456239) (lf 17248977012) (lf 17114456239) (lf 17114456239))) (node (node (lf 1243039680132513813) (lf 1116982327450206224) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 3825541145) (lf 8043618164838932889616) (lf 3825541145) (lf 3825541145)) (node (lf 8929206032956583854226) (lf 8855419042361449857082) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1117028513516011702) (lf 7453223270889304653832) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 120407194820755) (lf 963877533244899358) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819292335) (lf 7822338305145354944536) (lf 12819292335) (lf 12819292335)) (node (lf 14564384921) (lf 675616918576742412) (lf 14564384921) (lf 14564384921)) (node (lf 3482023) (lf 107761669537806) (lf 3482023) (lf 3482023)))) (node (node (node (lf 40134926082057) (lf 3473729) (lf 738675004639838234) (lf 40134926082057)) (node (lf 10920724719606218129416) (lf 1144021519950659638) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14027399365) (lf 7379481342685233922078) (lf 14027399365) (lf 14027399365)) (node (lf 1712289) (lf 738675003700289562) (lf 1712289) (lf 1712289))) (node (node (lf 96216999387275) (lf 3342709) (lf 134153707094086) (lf 96216999387275)) (node (lf 16174686377) (lf 1144046259834699888) (lf 16174686377) (lf 16174686377)) (node (lf 113813078204559) (lf 9372026947921477763116) (lf 113813078204559) (lf 113813078204559)) (node (lf 16174948529) (lf 1157540566109143108) (lf 16174948529) (lf 16174948529))) (node (node (lf 100615985504407) (lf 918823944382414872) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228341787) (lf 6420169582758764707864) (lf 4228341787) (lf 4228341787)) (node (lf 118761551708356) (lf 9298140914424935563348) (lf 118761551708356) (lf 118761551708356)) (node (lf 9445854497302812229816) (lf 9395404812) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 51129237020685) (lf 981877088682983464) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564857) (lf 7600770212876601507868) (lf 1564857) (lf 1564857)) (node (lf 6376087579) (lf 1157536164304470028) (lf 6376087579) (lf 6376087579)) (node (lf 3457297) (lf 1098960780235292692) (lf 3457297) (lf 3457297)))) (node (node (node (lf 900812294115631236) (lf 3260747) (lf 1062934181702942746) (lf 900812294115631236)) (node (lf 19998916654) (lf 963880284506996808) (lf 19998916654) (lf 19998916654)) (node (lf 113813212455051) (lf 9371765731446508404766) (lf 113813212455051) (lf 113813212455051)) (node (lf 16644636840) (lf 90163309215777) (lf 16644636840) (lf 16644636840))) (node (node (lf 26939175854093) (lf 3391869) (lf 1098987168514752562) (lf 26939175854093)) (node (lf 33538661720085) (lf 8043465042451602014224) (lf 33538661720085) (lf 33538661720085)) (node (lf 5436448785) (lf 9297996781644673400884) (lf 5436448785) (lf 5436448785)) (node (lf 139104664576213) (lf 945866977925742625) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 84626873552489231146975240) (lf 878288799225069596) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8389107771) (lf 7379409281792660979736) (lf 8389107771) (lf 8389107771)) (node (lf 119311441649815) (lf 88520216551438) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664527037) (lf 8707601870102859120652) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 52228882915343) (lf 1116987276527599660) (lf 52228882915343) (lf 52228882915343)) (node (lf 1630403) (lf 7600842270470639566876) (lf 1630403) (lf 1630403)) (node (lf 8389369947) (lf 88520215904270) (lf 8389369947) (lf 8389369947)) (node (lf 3277083) (lf 16375513108) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1597579) (lf 3457321) (lf 9002749780780306956310) (lf 1597579)) (node (lf 8191210140627843104910) (lf 837768497676632116) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 47834058006599) (lf 8043699236229295472668) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967070935) (lf 17247387668) (lf 14967070935) (lf 14967070935))) (node (node (lf 112709673787531) (lf 3424599) (lf 7748515306650433257508) (lf 112709673787531)) (node (lf 1062952877965025420) (lf 1135020366734786638) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 100344237589254090412032012) (lf 9298113863140357341214) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127393965) (lf 13556596769) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7674638256168252833928) (lf 878297594512916496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1107989974287310998) (lf 8043492064049366286352) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 185823505596499) (lf 9372026953419035902006) (lf 185823505596499) (lf 185823505596499)) (node (lf 7986667575) (lf 891787497707831304) (lf 7986667575) (lf 7986667575))) (node (node (lf 1270064576834273307) (lf 783715955963707422) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4228341807) (lf 6862999526919656341528) (lf 4228341807) (lf 4228341807)) (node (lf 5973401673) (lf 891801246032773128) (lf 5973401673) (lf 5973401673)) (node (lf 3162371) (lf 9076473702282449567758) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764917767) (lf 3227955) (lf 7748515298953851863062) (lf 4764917767)) (node (lf 160532187643941) (lf 918834390481076278) (lf 160532187643941) (lf 160532187643941)) (node (lf 48933166964805) (lf 8043537107742221467678) (lf 48933166964805) (lf 48933166964805)) (node (lf 729169) (lf 10805755926) (lf 729169) (lf 729169))) (node (node (lf 7527046286980775231620) (lf 3342701) (lf 15838576690) (lf 7527046286980775231620)) (node (lf 7583703085) (lf 1117010366271782998) (lf 7583703085) (lf 7583703085)) (node (lf 1695823) (lf 7527055302971760164908) (lf 1695823) (lf 1695823)) (node (lf 139654084542638) (lf 108862456250418) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 47830836387863) (lf 734173610880778264) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416639145) (lf 8043681215233716191248) (lf 12416639145) (lf 12416639145)) (node (lf 64327135158341) (lf 9372026955618059157562) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872528070710259515480) (lf 108860778528776) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 120409073868947) (lf 1116982328389730334) (lf 120409073868947) (lf 120409073868947)) (node (lf 17114325167) (lf 9371909843336049639448) (lf 17114325167) (lf 17114325167)) (node (lf 16711885001) (lf 738667307118895116) (lf 16711885001) (lf 16711885001)) (node (lf 3383707) (lf 129751902421006) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740205152083657170950) (lf 3178821) (lf 10335174682) (lf 9740205152083657170950)) (node (lf 97318121808009) (lf 954865386523361338) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027399305) (lf 6715425577628246376478) (lf 14027399305) (lf 14027399305)) (node (lf 1925283) (lf 88521021210650) (lf 1925283) (lf 1925283))) (node (node (lf 113811198713999) (lf 3424633) (lf 134153975529546) (lf 113811198713999)) (node (lf 168228903354419) (lf 1144052856904466556) (lf 168228903354419) (lf 168228903354419)) (node (lf 14966972615) (lf 8043618181331607306286) (lf 14966972615) (lf 14966972615)) (node (lf 135256306770130) (lf 1157559257807093828) (lf 135256306770130) (lf 135256306770130))) (node (node (lf 118208171532435) (lf 954852741401444376) (lf 118208171532435) (lf 118208171532435)) (node (lf 3959840795) (lf 7526974227183351070744) (lf 3959840795) (lf 3959840795)) (node (lf 1761367) (lf 9372026971011221946454) (lf 1761367) (lf 1761367)) (node (lf 8523571259) (lf 7305586270103599759372) (lf 8523571259) (lf 8523571259))) (node (node (lf 85837127663781805736280076) (lf 1144006675268616232) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548473) (lf 8855148809891132719132) (lf 1548473) (lf 1548473)) (node (lf 6107521051) (lf 1157554856002420748) (lf 6107521051) (lf 6107521051)) (node (lf 3277077) (lf 84665750994964) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10403029131) (lf 3440973) (lf 8707745992987516633114) (lf 10403029131)) (node (lf 3020201997) (lf 1135017068199903304) (lf 3020201997) (lf 3020201997)) (node (lf 129207314800843) (lf 7822257243650597011486) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925323) (lf 891802896977936420) (lf 1925323) (lf 1925323))) (node (node (lf 44531361882121) (lf 3506557) (lf 1098993765584617522) (lf 44531361882121)) (node (lf 134702591025317) (lf 6420169578360718196752) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027448525) (lf 9298140896832749518900) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028021) (lf 1062964971585765458) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 101715094462601) (lf 819744752848519196) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094009373) (lf 7895918115857467949080) (lf 4094009373) (lf 4094009373)) (node (lf 122609976631447) (lf 134151224172660) (lf 122609976631447) (lf 122609976631447)) (node (lf 140754468831420) (lf 111060070252556) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 86441664234464075638292494) (lf 819750800632234030) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 46734412161093) (lf 9371756723147742019612) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820701) (lf 945844441963970574) (lf 6241820701) (lf 6241820701)) (node (lf 3391773) (lf 135247849472020) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 9463472261) (lf 3244331) (lf 108861718052886) (lf 9463472261)) (node (lf 270365) (lf 954862087988478004) (lf 270365) (lf 270365)) (node (lf 4899528711) (lf 9371900838335818137628) (lf 4899528711) (lf 4899528711)) (node (lf 14967038159) (lf 111061479538708) (lf 14967038159) (lf 14967038159))) (node (node (lf 112709673787525) (lf 3318163) (lf 9002902910864219226148) (lf 112709673787525)) (node (lf 4228243471) (lf 981901277938794580) (lf 4228243471) (lf 4228243471)) (node (lf 114912724082829) (lf 9298122870339612098590) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135037413930401964) (lf 14093533217) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 115459056910483) (lf 900809545336029200) (lf 115459056910483) (lf 115459056910483)) (node (lf 1515577) (lf 7895981161854204739600) (lf 1515577) (lf 1515577)) (node (lf 133604958691475) (lf 7822338323837052616762) (lf 133604958691475) (lf 133604958691475)) (node (lf 140204444672183) (lf 675614714251886600) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 102815008792731) (lf 837759151492251678) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341879) (lf 9371765728147973521432) (lf 8523341879) (lf 8523341879)) (node (lf 8120901717) (lf 1157554855733985288) (lf 8120901717) (lf 8120901717)) (node (lf 3252619) (lf 7305604285601620901902) (lf 3252619) (lf 3252619)))) (node (node (node (lf 22541129293831) (lf 3391797) (lf 7748542320551616135190) (lf 22541129293831)) (node (lf 99517145063557) (lf 963870386754863158) (lf 99517145063557) (lf 99517145063557)) (node (lf 12101460473106039095304) (lf 7379472335485979164702) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1827033) (lf 882794047717539862) (lf 1827033) (lf 1827033))) (node (node (lf 25839664226311) (lf 3441009) (lf 111063828348996) (lf 25839664226311)) (node (lf 11879702701) (lf 1080983768276009050) (lf 11879702701) (lf 11879702701)) (node (lf 12322848423588720623630) (lf 7527109346167288709164) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1657395039200706608) (lf 134151224066098) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 47830836371463) (lf 878296495538143256) (lf 47830836371463) (lf 47830836371463)) (node (lf 12416622745) (lf 7600977371862391160848) (lf 12416622745) (lf 12416622745)) (node (lf 102762974726248130400632900) (lf 9298113888429124780108) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130805) (lf 134149546344456) (lf 16712130805) (lf 16712130805))) (node (node (lf 8043618172539944263818) (lf 810740302842593320) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 499761) (lf 6198817663272125448220) (lf 499761) (lf 499761)) (node (lf 1794139) (lf 17248124940) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 1098956382189010958) (lf 3244301) (lf 3244301)))) (node (node (node (lf 92919001325701) (lf 3342661) (lf 115459056353306) (lf 92919001325701)) (node (lf 11342749833) (lf 981886984287633466) (lf 11342749833) (lf 11342749833)) (node (lf 50033081294923) (lf 7822230222052832739358) (lf 50033081294923) (lf 50033081294923)) (node (lf 974919) (lf 1157536165243994138) (lf 974919) (lf 974919))) (node (node (lf 113811198828687) (lf 3539321) (lf 135254024044626) (lf 113811198828687)) (node (lf 31339638579221) (lf 6346364587667236257808) (lf 31339638579221) (lf 31339638579221)) (node (lf 8191291231262545068174) (lf 9372026949020989390894) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 66528305913909) (lf 909835987185123398) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 963870386017198226) (lf 981874339165716504) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 104466222637210) (lf 9297861658262689251352) (lf 104466222637210) (lf 104466222637210)) (node (lf 65426781003799) (lf 9372026973210245202010) (lf 65426781003799) (lf 65426781003799)) (node (lf 207816019886138) (lf 693631311784656908) (lf 207816019886138) (lf 207816019886138))) (node (node (lf 103364831715482) (lf 900814494413422636) (lf 103364831715482) (lf 103364831715482)) (node (lf 1515697) (lf 6862945485923151052828) (lf 1515697) (lf 1515697)) (node (lf 120410684874907) (lf 141296773791758) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277079) (lf 1062939679260966932) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13624369291) (lf 3440975) (lf 7748542322750639390746) (lf 13624369291)) (node (lf 59926403915789) (lf 963882483530252364) (lf 59926403915789) (lf 59926403915789)) (node (lf 8634058123378647646346) (lf 9150422816960100646942) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129722466349) (lf 1157554857613033508) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 82209907429036952849072140) (lf 3441023) (lf 8707809066472044118084) (lf 82209907429036952849072140)) (node (lf 134153036562613) (lf 7895909104260166680592) (lf 134153036562613) (lf 134153036562613)) (node (lf 14027432137) (lf 9297996782744185028662) (lf 14027432137) (lf 14027432137)) (node (lf 1135043461982863540) (lf 1157559260491448428) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 828750302635278472) (lf 918823944650850332) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12685107373) (lf 9297870665461944008728) (lf 12685107373) (lf 12685107373)) (node (lf 135804653068487) (lf 88519813005320) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114783935) (lf 135249326424076) (lf 17114783935) (lf 17114783935))) (node (node (lf 87421577519247) (lf 927837191689322542) (lf 87421577519247) (lf 87421577519247)) (node (lf 178126521434181) (lf 9371765730346996776988) (lf 178126521434181) (lf 178126521434181)) (node (lf 1826911) (lf 88520752545812) (lf 1826911) (lf 1826911)) (node (lf 3359007) (lf 1098987168514752532) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 13221601413) (lf 3375405) (lf 134150485868566) (lf 13221601413)) (node (lf 1319069) (lf 981883685752750132) (lf 1319069) (lf 1319069)) (node (lf 12027664488512367419398) (lf 9150566931048665137180) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 14966972575) (lf 141303082745876) (lf 14966972575) (lf 14966972575))) (node (node (lf 95118293049477) (lf 3440993) (lf 9002920925262728740900) (lf 95118293049477)) (node (lf 104465417232526) (lf 1117009268907638868) (lf 104465417232526) (lf 104465417232526)) (node (lf 130306155323589) (lf 9371927861033094037534) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114734799) (lf 15838576673) (lf 17114734799) (lf 17114734799))) (node (node (lf 46732801187861) (lf 963859940119330832) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639543) (lf 9371765723749927010320) (lf 8120639543) (lf 8120639543)) (node (lf 133605361344659) (lf 8043708259921224646714) (lf 133605361344659) (lf 133605361344659)) (node (lf 135805995245751) (lf 7231817306008113594376) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 102814874558603) (lf 927831144039825438) (lf 102814874558603) (lf 102814874558603)) (node (lf 12819325111) (lf 9371783742546483036184) (lf 12819325111) (lf 12819325111)) (node (lf 8120901657) (lf 725157614727577612) (lf 8120901657) (lf 8120901657)) (node (lf 3326211) (lf 7453223274187839537166) (lf 3326211) (lf 3326211)))) (node (node (node (lf 40134925950983) (lf 3350935) (lf 9076743922658138800150) (lf 40134925950983)) (node (lf 774711505958748292) (lf 1080963977066709046) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 110514274869385) (lf 7895981169550786134046) (lf 110514274869385) (lf 110514274869385)) (node (lf 1777873) (lf 1157554856673509398) (lf 1777873) (lf 1777873))) (node (node (lf 43432789794823) (lf 3539313) (lf 135253084520516) (lf 43432789794823)) (node (lf 11879686313) (lf 1144034163059310682) (lf 11879686313) (lf 11879686313)) (node (lf 14027448519) (lf 9371900847131911159852) (lf 14027448519) (lf 14027448519)) (node (lf 1974509) (lf 891820489163980868) (lf 1974509) (lf 1974509))) (node (node (lf 10256777044238889312262) (lf 819744752580083736) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 16711622809) (lf 9372062961325334003728) (lf 16711622809) (lf 16711622809)) (node (lf 134704738771155) (lf 9372062994310682837068) (lf 134704738771155) (lf 134704738771155)) (node (lf 16712114393) (lf 7748515291257270468616) (lf 16712114393) (lf 16712114393))) (node (node (lf 15944730714125) (lf 918826693899681832) (lf 15944730714125) (lf 15944730714125)) (node (lf 1056825) (lf 6715326497336932417564) (lf 1056825) (lf 1056825)) (node (lf 6241869851) (lf 1157532865769537548) (lf 6241869851) (lf 6241869851)) (node (lf 3244303) (lf 10066509844) (lf 3244303) (lf 3244303)))) (node (node (node (lf 110512261177481) (lf 3490121) (lf 882790193923768346) (lf 110512261177481)) (node (lf 3959808045) (lf 1135009371618508858) (lf 3959808045) (lf 3959808045)) (node (lf 181425459003467) (lf 8043600158137004769310) (lf 181425459003467) (lf 181425459003467)) (node (lf 16711753897) (lf 1157560354500165658) (lf 16711753897) (lf 16711753897))) (node (node (lf 927837191354318991) (lf 3277179) (lf 1062957271447273522) (lf 927837191354318991)) (node (lf 29140480991253) (lf 7379382255796850196496) (lf 29140480991253) (lf 29140480991253)) (node (lf 7583965263) (lf 9371765743541136310324) (lf 7583965263) (lf 7583965263)) (node (lf 1675405039931916340) (lf 1157554859894734918) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 13745439023113) (lf 1134996726496591896) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548349) (lf 6420178589958019465240) (lf 1548349) (lf 1548349)) (node (lf 103367511432038939215052822) (lf 9372081028500401651824) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389566557) (lf 738667308058443788) (lf 8389566557) (lf 8389566557))) (node (node (lf 17044242358287) (lf 954870334929666092) (lf 17044242358287) (lf 17044242358287)) (node (lf 2105521) (lf 9297933718055750565916) (lf 2105521) (lf 2105521)) (node (lf 122060489179290) (lf 1157509776159227918) (lf 122060489179290) (lf 122060489179290)) (node (lf 3473689) (lf 13288128532) (lf 3473689) (lf 3473689)))) (node (node (node (lf 42333143965709) (lf 3227987) (lf 111061680865316) (lf 42333143965709)) (node (lf 130304007577741) (lf 1135019267223158860) (lf 130304007577741) (lf 130304007577741)) (node (lf 42336231399437) (lf 7896125284738862252062) (lf 42336231399437) (lf 42336231399437)) (node (lf 1639378441399271468) (lf 2105394) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 97316511015053) (lf 734170311808974864) (lf 97316511015053) (lf 97316511015053)) (node (lf 1499191) (lf 6420178585559972954128) (lf 1499191) (lf 1499191)) (node (lf 14027399313) (lf 9298077847537477845046) (lf 14027399313) (lf 14027399313)) (node (lf 2023543) (lf 7305541231908302716936) (lf 2023543) (lf 2023543))) (node (node (lf 972878685320454280) (lf 963859940924637212) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685058205) (lf 6862963498122637312024) (lf 12685058205) (lf 12685058205)) (node (lf 9076798002144061571270) (lf 738678858701897736) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1056895) (lf 9003074034455920082956) (lf 1056895) (lf 1056895))) (node (node (lf 122606218076303) (lf 963877534318641198) (lf 122606218076303) (lf 122606218076303)) (node (lf 117111478853765) (lf 7822257242551085383708) (lf 117111478853765) (lf 117111478853765)) (node (lf 6376087583) (lf 90162369667092) (lf 6376087583) (lf 6376087583)) (node (lf 3490079) (lf 1108019656671526932) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 1335429) (lf 3309861) (lf 90170020102166) (lf 1335429)) (node (lf 7010483411371519295630) (lf 1135002774548742190) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 954873085387358340) (lf 9297996768450533867548) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 6375989279) (lf 1056788) (lf 6375989279) (lf 6375989279))) (node (node (lf 1207006484530167821) (lf 3424597) (lf 891802890870865956) (lf 1207006484530167821)) (node (lf 846773498580074636) (lf 981897981551394894) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 51132458639373) (lf 8043735266125826129950) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104396091597) (lf 13288128545) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7674566190327676371080) (lf 756694357259911184) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 135802505322647) (lf 7600770206279531741200) (lf 135802505322647) (lf 135802505322647)) (node (lf 1522266157846528083) (lf 9371900852629469298742) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 8523800663) (lf 738665108095533064) (lf 8523800663) (lf 8523800663))) (node (node (lf 50031738740763) (lf 878294296917508126) (lf 50031738740763) (lf 50031738740763)) (node (lf 9298010295745849426076) (lf 8043555118842196099096) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9076798001593970114710) (lf 141296371384328) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105597) (lf 5682272792713718054926) (lf 2105597) (lf 2105597)))) (node (node (node (lf 4764803079) (lf 3457327) (lf 1098960780235522070) (lf 4764803079)) (node (lf 29140078370853) (lf 1144013272338382900) (lf 29140078370853) (lf 29140078370853)) (node (lf 117661570228418) (lf 9372080982320913285148) (lf 117661570228418) (lf 117661570228418)) (node (lf 761945) (lf 1157509776696098838) (lf 761945) (lf 761945))) (node (node (lf 7526974222789667537028) (lf 3178861) (lf 13288128562) (lf 7526974222789667537028)) (node (lf 7583703087) (lf 981902379597906006) (lf 7583703087) (lf 7583703087)) (node (lf 936861435992506508) (lf 8043618178033072422952) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 139654084772046) (lf 16510099574) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 1237015) (lf 1144003925214478352) (lf 1237015) (lf 1237015)) (node (lf 8120639529) (lf 9371783738148436525072) (lf 8120639529) (lf 8120639529)) (node (lf 8929206034056095482002) (lf 9150566947541339553850) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1144050661371592886) (lf 9002749773083725561864) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 102815008776331) (lf 981874339568369694) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819292319) (lf 7896125281440327368728) (lf 12819292319) (lf 12819292319)) (node (lf 14564368585) (lf 1157507577001721868) (lf 14564368585) (lf 14564368585)) (node (lf 3514795) (lf 108861181181966) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740061028098951421958) (lf 3506497) (lf 7453223280784909303834) (lf 9740061028098951421958)) (node (lf 1333096279248805924) (lf 900822190994817082) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 14564270277) (lf 7527055295275178770462) (lf 14564270277) (lf 14564270277)) (node (lf 1153043564894748832) (lf 738678859909857306) (lf 1153043564894748832) (lf 1153043564894748832))) (node (node (lf 113809185431691) (lf 3252619) (lf 135253218738246) (lf 113809185431691)) (node (lf 16174686353) (lf 1135043456478969976) (lf 16174686353) (lf 16174686353)) (node (lf 14966972619) (lf 9372062976718496792620) (lf 14966972619) (lf 14966972619)) (node (lf 16577896691) (lf 1062957275004371012) (lf 16577896691) (lf 16577896691))) (node (node (lf 118208171548823) (lf 918841536568459288) (lf 118208171548823) (lf 118208171548823)) (node (lf 516155) (lf 6641530511643681980440) (lf 516155) (lf 516155)) (node (lf 134154915848402) (lf 9372026969911710318676) (lf 134154915848402) (lf 134154915848402)) (node (lf 8523849819) (lf 891789696731086860) (lf 8523849819) (lf 8523849819))) (node (node (lf 85835946946058649289785356) (lf 981891932425502760) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564849) (lf 7822131141761518780444) (lf 1564849) (lf 1564849)) (node (lf 6107586635) (lf 945844441829752844) (lf 6107586635) (lf 6107586635)) (node (lf 3490065) (lf 1107967979624251412) (lf 3490065) (lf 3490065)))) (node (node (node (lf 900812294652502148) (lf 3293515) (lf 1098962979258777626) (lf 900812294652502148)) (node (lf 1417261) (lf 981894683016511560) (lf 1417261) (lf 1417261)) (node (lf 129207314784459) (lf 7379535385880762466334) (lf 129207314784459) (lf 129207314784459)) (node (lf 136355549610152) (lf 882795691481792545) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 26939175854089) (lf 3416479) (lf 1107994367903711282) (lf 26939175854089)) (node (lf 64324987297813) (lf 9297843639466133225488) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965257) (lf 7822338320538517733428) (lf 7583965257) (lf 7583965257)) (node (lf 139104664576181) (lf 1062960569982205985) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 84628054252200188107210772) (lf 774708756574732316) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094074925) (lf 7526983234382605828120) (lf 4094074925) (lf 4094074925)) (node (lf 135804250415255) (lf 10805583892) (lf 135804250415255) (lf 135804250415255)) (node (lf 140754468897004) (lf 9395650572) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 52231030431771) (lf 1135001675037114412) (lf 52231030431771) (lf 52231030431771)) (node (lf 1663171) (lf 6862999529118679597084) (lf 1663171) (lf 1663171)) (node (lf 6241869853) (lf 882794047180668942) (lf 6241869853) (lf 6241869853)) (node (lf 3293467) (lf 16509747220) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1335443) (lf 3506473) (lf 9076536757075279380502) (lf 1335443)) (node (lf 8191210140627843072142) (lf 900818892459933748) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5302198343) (lf 9298077833243826683932) (lf 5302198343) (lf 5302198343)) (node (lf 14967070927) (lf 107762944606228) (lf 14967070927) (lf 14967070927))) (node (node (lf 95118293049483) (lf 3473751) (lf 8707745998485074772004) (lf 95118293049483)) (node (lf 1062952877763625100) (lf 1144027565989544014) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344827939109294114897932) (lf 8043744273325080887326) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135039063399416012) (lf 13557309514) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 10403111059) (lf 810737552788455440) (lf 10403111059) (lf 10403111059)) (node (lf 135252279746710) (lf 9297870661063897497616) (lf 135252279746710) (lf 135252279746710)) (node (lf 120410953392339) (lf 9372062982216054931510) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204444672243) (lf 1098953083653881864) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1270064576834289691) (lf 878297595452440606) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4228341791) (lf 7379508360984463310872) (lf 4228341791) (lf 4228341791)) (node (lf 8120901719) (lf 909815644542287880) (lf 8120901719) (lf 8120901719)) (node (lf 3187075) (lf 84671925010446) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9666409158693288476679) (lf 3277107) (lf 9076680872263355498518) (lf 9666409158693288476679)) (node (lf 160532187676709) (lf 927841589735833654) (lf 160532187676709) (lf 160532187676709)) (node (lf 40136939708425) (lf 9297915704756752678942) (lf 40136939708425) (lf 40136939708425)) (node (lf 729121) (lf 17248206870) (lf 729121) (lf 729121))) (node (node (lf 7527046286980976582788) (lf 3285391) (lf 16375513138) (lf 7527046286980976582788)) (node (lf 3288670225) (lf 1135024764781297750) (lf 3288670225) (lf 3288670225)) (node (lf 44535523139599) (lf 7822230229749414133804) (lf 44535523139599) (lf 44535523139599)) (node (lf 139653681889454) (lf 111061479538738) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 30238247673863) (lf 878288798956634136) (lf 30238247673863) (lf 30238247673863)) (node (lf 12416639129) (lf 9150485859658302554128) (lf 12416639129) (lf 12416639129)) (node (lf 46734814781461) (lf 9372080998813587701818) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955258445950812216) (lf 111059801817096) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6862900449933387776138) (lf 1134996726899245086) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 17114325151) (lf 9372026936926361485336) (lf 17114325151) (lf 17114325151)) (node (lf 14564270233) (lf 738678858970333196) (lf 14564270233) (lf 14564270233)) (node (lf 3178761) (lf 134149948997646) (lf 3178761) (lf 3178761)))) (node (node (node (lf 84122371432581) (lf 3227973) (lf 107762474844186) (lf 84122371432581)) (node (lf 11879653541) (lf 954870335869190202) (lf 11879653541) (lf 11879653541)) (node (lf 14564270217) (lf 6862999530218191224862) (lf 14564270217) (lf 14564270217)) (node (lf 1990851) (lf 141297579343898) (lf 1990851) (lf 1990851))) (node (node (lf 96217938911371) (lf 3449251) (lf 135253487173706) (lf 96217938911371)) (node (lf 168229171789875) (lf 5756068777307456864272) (lf 168229171789875) (lf 168229171789875)) (node (lf 122609439662223) (lf 9297996778346138517550) (lf 122609439662223) (lf 122609439662223)) (node (lf 2007157) (lf 1107993271278157892) (lf 2007157) (lf 2007157))) (node (node (lf 118209782210711) (lf 954870333587488792) (lf 118209782210711) (lf 118209782210711)) (node (lf 483355) (lf 7600761203478323494936) (lf 483355) (lf 483355)) (node (lf 52232641470487) (lf 9372062999808240975958) (lf 52232641470487) (lf 52232641470487)) (node (lf 207816154382426) (lf 9076473701182937939980) (lf 207816154382426) (lf 207816154382426))) (node (node (lf 85837127663781805736230924) (lf 810742501865848876) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1548465) (lf 9150296715071022415900) (lf 1548465) (lf 1548465)) (node (lf 122610245066955) (lf 1098966829160628236) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293461) (lf 11006148628) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13624254603) (lf 3457357) (lf 9076680874462378754074) (lf 13624254603)) (node (lf 7315234853) (lf 1144024267454660680) (lf 7315234853) (lf 7315234853)) (node (lf 8634058124478226456770) (lf 7896044219945569435678) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1941613) (lf 909817295487451172) (lf 1941613) (lf 1941613))) (node (node (lf 44533509398537) (lf 3539325) (lf 1099008059235991602) (lf 44533509398537)) (node (lf 134702859460773) (lf 6862891436130552741904) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027448521) (lf 9372026952319524274228) (lf 14027448521) (lf 14027448521)) (node (lf 136905641074869) (lf 1157554860700041298) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 119307280507017) (lf 837759151358033948) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107757) (lf 8043492068447412797464) (lf 8389107757) (lf 8389107757)) (node (lf 135804116164807) (lf 725156514947497992) (lf 135804116164807) (lf 135804116164807)) (node (lf 2089087) (lf 115458116829196) (lf 2089087) (lf 2089087))) (node (node (lf 86441664369572614550798358) (lf 837765199141748782) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1459212463857270853) (lf 6863008536317934354460) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8389369933) (lf 1062938032275816462) (lf 8389369933) (lf 8389369933)) (node (lf 3440925) (lf 891820483057057812) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 11074084997) (lf 3260715) (lf 111060741341206) (lf 11074084997)) (node (lf 270361) (lf 954870335466537012) (lf 270361) (lf 270361)) (node (lf 5839118407) (lf 8043744272225569259548) (lf 5839118407) (lf 5839118407)) (node (lf 17114587351) (lf 115459526115348) (lf 17114587351) (lf 17114587351))) (node (node (lf 95118293082253) (lf 3342687) (lf 9076689887159191650340) (lf 95118293082253)) (node (lf 1360121175547961358) (lf 981901280086278228) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 130305886871749) (lf 8855419026968287068190) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135039063399170220) (lf 14094180434) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 29139004497941) (lf 918823943845543952) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825655861) (lf 9371720687753653223440) (lf 3825655861) (lf 3825655861)) (node (lf 133605361377491) (lf 8043699252721969889338) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905775308983) (lf 7305586267904576503816) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 120407194837147) (lf 878304192522305566) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228243487) (lf 7379535382582227583000) (lf 4228243487) (lf 4228243487)) (node (lf 5973385241) (lf 1098966828892192776) (lf 5973385241) (lf 5973385241)) (node (lf 3260675) (lf 7453178238191565750286) (lf 3260675) (lf 3260675)))) (node (node (node (lf 40133315338247) (lf 3424565) (lf 9002920917566147346454) (lf 40133315338247)) (node (lf 99517413499013) (lf 963877534855512118) (lf 99517413499013) (lf 99517413499013)) (node (lf 12101460473106039078920) (lf 7527046288075924013086) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1827025) (lf 909809593067249686) (lf 1827025) (lf 1827025))) (node (node (lf 25840603766799) (lf 3457393) (lf 115461874925636) (lf 25840603766799)) (node (lf 11879702697) (lf 1080983770423492698) (lf 11879702697) (lf 11879702697)) (node (lf 12322848423588720590862) (lf 8043618180232095678508) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 13577380161132188794928) (lf 141303619682354) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 47832447049751) (lf 783715955561054232) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622837) (lf 7896125277042280857616) (lf 16711622837) (lf 16711622837)) (node (lf 102762974726248130400632852) (lf 9298140910026889052236) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775554777) (lf 135249057988616) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 8043618171440365453450) (lf 819747502097350696) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 499745) (lf 6346391615862070296604) (lf 499745) (lf 499745)) (node (lf 51133398278171) (lf 88520081686540) (lf 51133398278171) (lf 51133398278171)) (node (lf 3260685) (lf 7748515294555805351950) (lf 3260685) (lf 3260685)))) (node (node (node (lf 110511187370117) (lf 3342663) (lf 129752707727386) (lf 110511187370117)) (node (lf 11879653513) (lf 981891933633462330) (lf 11879653513) (lf 11879653513)) (node (lf 1486237360290627659) (lf 7896017198347805163550) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16712081609) (lf 1157540563290570778) (lf 16712081609) (lf 16712081609))) (node (node (lf 783713206245908618) (lf 3187075) (lf 134156257230956) (lf 783713206245908618)) (node (lf 33538661834789) (lf 6420151563962208682000) (lf 33538661834789) (lf 33538661834789)) (node (lf 1712209) (lf 9372080992216517935150) (lf 1712209) (lf 1712209)) (node (lf 68727329169461) (lf 945864784204152902) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 963870386419859607) (lf 981891931351760920) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 104466222637210) (lf 9371648634557661675544) (lf 104466222637210) (lf 104466222637210)) (node (lf 65427317907479) (lf 9298276025712291807322) (lf 65427317907479) (lf 65427317907479)) (node (lf 207816154103866) (lf 7231817308207136849932) (lf 207816154103866) (lf 207816154103866))) (node (node (lf 846764701413228684) (lf 918828892922937388) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1515681) (lf 7379454319987958022172) (lf 1515681) (lf 1515681)) (node (lf 122060489244874) (lf 725162012908371982) (lf 122060489244874) (lf 122060489244874)) (node (lf 3375385) (lf 1107975676205760532) (lf 3375385) (lf 3375385)))) (node (node (node (lf 909811796654784651) (lf 3457359) (lf 11006263332) (lf 909811796654784651)) (node (lf 90673421238059478307602444) (lf 981896882039767116) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8634058124478159274122) (lf 9297996769550045495326) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68726792233005) (lf 1098968479837356068) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 82209907429036952849072136) (lf 3473791) (lf 9002920943954426413126) (lf 82209907429036952849072136)) (node (lf 134152768102564) (lf 9371648630159615164432) (lf 134152768102564) (lf 134152768102564)) (node (lf 16174948557) (lf 9371783759039157452854) (lf 16174948557) (lf 16174948557)) (node (lf 1117027414004367540) (lf 1157560360003092588) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 972865490711134344) (lf 927831143905607708) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12685107357) (lf 9371657641756916432920) (lf 12685107357) (lf 12685107357)) (node (lf 122609976533143) (lf 141296371138568) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204310257855) (lf 1062926485121548300) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 105014032031895) (lf 954858789453594670) (lf 105014032031895) (lf 105014032031895)) (node (lf 178126521466949) (lf 7379535384781250838556) (lf 178126521466949) (lf 178126521466949)) (node (lf 6376087639) (lf 141297310679060) (lf 6376087639) (lf 6376087639)) (node (lf 3408159) (lf 1107994367903711252) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 13221798021) (lf 3391789) (lf 135249997512726) (lf 13221798021)) (node (lf 1319065) (lf 981891933230809140) (lf 1319065) (lf 1319065)) (node (lf 118211393167559) (lf 9298140883638609985564) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114587295) (lf 134151224066068) (lf 17114587295) (lf 17114587295))) (node (node (lf 112710479093893) (lf 3473761) (lf 9002956954059747770404) (lf 112710479093893)) (node (lf 1450033) (lf 1135023665269669972) (lf 1450033) (lf 1450033)) (node (lf 114912724033677) (lf 9372026940224896368670) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114734767) (lf 15839010924) (lf 17114734767) (lf 17114734767))) (node (node (lf 1243022086335823893) (lf 963877532305375248) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 3825639465) (lf 7527109330774125920272) (lf 3825639465) (lf 3825639465)) (node (lf 8929206034056162730178) (lf 8043735281518988918842) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140204310192311) (lf 9076491713382424199176) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 120407060603019) (lf 954852741804097566) (lf 120407060603019) (lf 120407060603019)) (node (lf 12819325103) (lf 7822320290746845429784) (lf 12819325103) (lf 12819325103)) (node (lf 14564384981) (lf 88520081440780) (lf 14564384981) (lf 14564384981)) (node (lf 3350935) (lf 8707601871202370748430) (lf 3350935) (lf 3350935)))) (node (node (node (lf 22541666230281) (lf 3375425) (lf 9076861016248450646038) (lf 22541666230281)) (node (lf 810740302977712260) (lf 1116992774085738550) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14027399367) (lf 8043555122140730982430) (lf 14027399367) (lf 14027399367)) (node (lf 2105561) (lf 1098966829831716886) (lf 2105561) (lf 2105561))) (node (node (lf 43433863667727) (lf 3178869) (lf 111063962566726) (lf 43433863667727)) (node (lf 11879686289) (lf 1117024659922944112) (lf 11879686289) (lf 11879686289)) (node (lf 114912858267791) (lf 9371909854331165917228) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175177905) (lf 909834887673495620) (lf 16175177905) (lf 16175177905))) (node (node (lf 87421443301523) (lf 837759151089598488) (lf 87421443301523) (lf 87421443301523)) (node (lf 1531963) (lf 9372080975723843518480) (lf 1531963) (lf 1531963)) (node (lf 134704470319301) (lf 9372081008709192351820) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712114361) (lf 6051171644292049518604) (lf 16712114361) (lf 16712114361))) (node (node (lf 51129237069845) (lf 927833893154439208) (lf 51129237069845) (lf 51129237069845)) (node (lf 401441) (lf 6862900449926877265948) (lf 401441) (lf 401441)) (node (lf 52232909905995) (lf 891789696731193356) (lf 52232909905995) (lf 52232909905995)) (node (lf 3375377) (lf 82466727706644) (lf 3375377) (lf 3375377)))) (node (node (node (lf 110512261243017) (lf 3539273) (lf 891797393312727066) (lf 110512261243017)) (node (lf 163831125229612) (lf 1144016570873266234) (lf 163831125229612) (lf 163831125229612)) (node (lf 181425459019851) (lf 8855256897381701435422) (lf 181425459019851) (lf 181425459019851)) (node (lf 16644964552) (lf 11006148641) (lf 16644964552) (lf 16644964552))) (node (node (lf 927837191354310794) (lf 3309947) (lf 1098986069003108402) (lf 927837191354310794)) (node (lf 64324987412517) (lf 7526956208386795044880) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436465169) (lf 7822257255745224917044) (lf 5436465169) (lf 5436465169)) (node (lf 1675407238955171892) (lf 1098987171535028294) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 31337759301653) (lf 1135014318682636312) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094124085) (lf 6641539518842936737816) (lf 4094124085) (lf 4094124085)) (node (lf 119311441748167) (lf 9372081032898448162936) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566525) (lf 7231862344203410636812) (lf 8389566525) (lf 8389566525))) (node (node (lf 34636696870935) (lf 963864889196724268) (lf 34636696870935) (lf 34636696870935)) (node (lf 2105505) (lf 9371720694350722990108) (lf 2105505) (lf 2105505)) (node (lf 120410617757850) (lf 738668406630522894) (lf 120410617757850) (lf 120410617757850)) (node (lf 3490073) (lf 13556596756) (lf 3490073) (lf 3490073)))) (node (node (node (lf 42334217707533) (lf 3277139) (lf 115459727441956) (lf 42334217707533)) (node (lf 103915460010125) (lf 1144026466477916236) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132458688525) (lf 8043699237328807100446) (lf 51132458688525) (lf 51132458688525)) (node (lf 132507057873101) (lf 13153894433) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 114908697059465) (lf 878285499884830736) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339772796951) (lf 6641539514444890226704) (lf 31339772796951) (lf 31339772796951)) (node (lf 16174948497) (lf 9371864823832450269238) (lf 16174948497) (lf 16174948497)) (node (lf 8523817079) (lf 5534662808028219293704) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269787) (lf 981891931620196380) (lf 1269787) (lf 1269787)) (node (lf 16980091061) (lf 7379472332187444281368) (lf 16980091061) (lf 16980091061)) (node (lf 8191327264458147414166) (lf 9127075848) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1056893) (lf 9076897039547911536652) (lf 1056893) (lf 1056893))) (node (node (lf 122608365592731) (lf 981891932828155950) (lf 122608365592731) (lf 122608365592731)) (node (lf 117111747289221) (lf 7896044218846057807900) (lf 117111747289221) (lf 117111747289221)) (node (lf 6376054863) (lf 90170758299668) (lf 6376054863) (lf 6376054863)) (node (lf 3522847) (lf 84672461881366) (lf 3522847) (lf 3522847)))))))
set_option maxRecDepth 524288 in
private def p42056 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26c0518b1d17ea086415985f306e233e43e087a10fda07340e792110a8a163c2ce8d09172a14448a39214a43f1e143c48d0f0c7e0f7c1ec8329243e48760be8b94a42f1e143c48d0f1a0e16543c38d110da21e2c68686b50ce233fc3398cb319ee1dec1ee83d30e6623343d187c3242e48046cc8b1d05661bec67c82910462198290bc7850f12343c68385950f0e3444368877b0e6623343d187c30f16343435a867119fe19cc6598cf70c86485c67c844b095533e603c809b163a086467c46b599ee1e143c48d0f0f1634343c38d110ef6365490b86b5116a1e8c466921f243a341c36885950e6548763c287891a1e33dc6ca921f0f16343490b86b5116a1e8c405921d0b3a2e5402f82491949487e1938329194a017c5ca521d99ee365422587850f16343490b86b5116a1e8c46687891a1e1dec31f921b8e664866367854a8d6b1e143c58d0d0ef61ad290bc2b10566329402e8b1ca42b18fc1ef83d902f9484e67b87850f1634343c38d1107f233fc338844b1b2948460bf8cf70f0a1e24687878b1a1a1e1c688877b0c8618fc1ef83d30a9607543678bf50e66481c0de88cd0ce619c43d18cb319fe1f0c255809b163a48261598cf989d603e267bc6690f0a1e24687878b0f0e18fc3478cf7241216542cc8d0719f20fe42a2520f856613ac35d520b86d61d8a904ccf70f161e1c334868f0d221e141ef83d32412482c906cbf501460762905c66f0f0a1e24687878b1a1a1e1c688877b0c7e0f7c1ec85f306e21d8c90388e507720c9c19487a1194a2e54459817d0d76017c2738cf8a4131e143c48d0f0f0e344431f86cf0da2151c683520786e217cc3998763240b232c901c8e711c9480632183df07ba026c08651ff8da216542f587330a6e46444654cf799ee47ea8fed1f907ed47ee3c4878b0cc147e642a8809045d3ade4038853912a214a67bc78b0f0e19a434887850f12343c6888a43148a0f641e983cb23ee45ec66e86d31d6e33da8fbc6c90ca51f863d487e099ef0d4c67b4eb786963ada8facdcd04da39d28f9c3df07a607628f8c3d307960d528f7c34b224d47b603881b8a3d71e2c3c386690d1d47a61a981b8a3cf143443fc00110fe22bc3cb51e583ea06c28f1c15d000201343c687af91ae1eba8f0c5cd19e5477e2b88880a3bb044c0388012a3b70b9c11751d98b8e142a8ebc34b059d47563c2861b0c8d069e1d081a704192f7615e823104b50d968ea836506c22f728eacbdb06de301a8e9c7810b1e17dc31951d18b1e1e0418e83910e0a473e1e08731239b465c42151b589ea46d28d0c6390f0a46828e5c4ef002645c41f18450833b0f2c31c820c833306740cc8012a39301b405451c786fa471610e81d4a32718cc8c98538a38718cc8ac88f1113147061f4857ea37f08741bb839d07c146f61d28308a3770f548dcc3c5053946de15a828ca36b0fe422851b380da004a0dac5a70a8d06ce0da8009036510e61f184ef0c1e10e432384610b4e10226decdbb1b7a0f828d8c3f9094d38067008dff07c146be23084d4a35b21041e0443989de10e432351ab8bba14828d4c3e3080d469e111825aa34b0c045c951a38d8e1c8a21cc43909a9468626a866d0d51467e03680a4a33b1df43c08bb0a3370d2c16851998f5222928c4c3952311465e3d188cca32b18cc3f688e71135464e44d919191ce2212450c7a7114218ca850d0970aa642828c7c36f2315463631a84d4a31717bc33b8277091e208c438c8a310e1462618b870b0782456441f88f191e623c28c3c50b230b063c8c1c87d0fc7231c3f14db1857a0dec1188daf9b6236bc1f05181857a0dec1188286a2ff087c8b3863f07c120de0e782eb0fde233c41b517d8126004a8bdc23106f60bca0bac21f02e9081e10d8206a2f31e9c42351779c0a38241f05175831e45bc1315173873a0d428b8c3e5002545be3f2916d915e205a8b5c47908b545a622d910fa21e098a0bdc21f0b5e05ea8b3c21f02f545961f18012a2c7142c8b0c45d22bf218c43e515786e2455a8aec8c70f791dc63be86010ee110861f28420a2b71df43028770a2b31df43b851578efe17cc1e081cf1082455647387eca2a71e0c35c9151878222dc45c8844a29f219422f514d90fa236e46388da884f0034213488b91e6222a439c8f310e522061f284268f37142c44086df0f36230a8a5c813114f235c453514990261e3c453867c8fab22bc3ea41a58c720f7c1e581a50bb6044410551478c86004c00c8015095545168a08264a28744543f1512380d6448a3cfc79f1035450640c879980021e6c3cc513f88be443c132513d8ae2056289dd11708bd1e4e3c98000a27300640094863918e218a40ac84d11ae20aa3cac81504561e5440148098f3e202289bc3e7003a126420451359002204a899d10b10f144060009101045d1f2e46b87caa26306f40c6512f859e4494285512d912a2202895c8af10fd44a621d865ea24f14341689125910222544185123803a004a890c82b1003235c400511f85e21bd288ec2df059d1ece46b87b2a23722bc417511988ba445e0008863222b231c3c9511380d6036a888d10d07e5443e40c8867912a219a886c8612217235c42651098f121e142b78720a20f01ac07d80daa20b08b4881c0012203200446b878ca1ff01ac00950fd918e205287dc5710a4d43e627382b10d71) (q (ReplayFast.packedGroup 6 0x327c91a84630292353430192310f0e1e143c58d5d06e217cc10a83d3079607343f587ad0fea07bc1c7922ea46b1e1c3c2878b1aba0dc42f982150c720e4c91a81cd0fd61eb43fa81ef0bfa48de2ee8d54a46b1e143c5923387a60f2c918c181245f0d44696483991e620e2916c63f07be0f6400a817ca4570f7c1e99229021e0752175c3df07a60baa914c3df07b218fc0bc5227842a060c2fe9195a32a0732912c78b0f0a190c1ef83dd07a6129c234807300ea11946aa810903ae06746a08b3b1846327c05c81831bb9488e194872f02d64886469921f91461f7a90ecd99085e3b3290cc0730025485e33486a6a4270dc40e7520b8da6482a8f7ceb31131477e31987c58fb6233c44e47a58f4a1f1277bc8b11d6723cc3fa4e758352004a6cac6690d5135ae0b59147039d34f63c487870f0a1b1c39087230dea153417e82d31a73142489282cc9a3738f475983d907960c3477b830108c5341e036819c99d31e243c283d907960c2418586c70af61c8259cc7890f0e194437a48358f161e1c3c288351672357265dc5c723dd320675b83f4847f088c11f4c1197621c145d64ba98f121e1c3c28d5f0e0a354259cc67519912a063c5878707ba0f4c1438696906b1e2c3c2883491d70ca490348378f161e2433348358ce219dc66241e983d247ac3c2878b1a721e1c69f88350ce6341c65d4835a3d63acc0f48e750f0a20d467482dd1c3920d61ec83d305e1207e2258404903b3adc11643438f521f220f4d1fb0f121e2c0f4865e85d31e243c3863f0dea1bec364854483d3484403c82250f0a1e1c69f878b1a720ba4018805d1672086415984eb01f21f043d0881f03d233a41188cbb0ce60dbc13b41e98f0a0ba402f8ba900ba2ce43c48d3d0f0e34fc36981e885d31e143c48d3d0f0e34fc1ec83d305d21b3c36982f519d10ba6908801b00f208943c487851a7a1e1c69f86430c7e0f7c1ee83d905d22ce4085806b0686304405685f306e208c467483230f46045c90947a3842a20da1a1c64307ba0f7c08580b1242201e411291eb0f0a1e1c69f878b1a721dec31f83d907a6025c65d82ad0ce60dbc6b58d9504ee207441087ad0f4a1fd4475817d1c3a07543b18ba902ba05fc3108e3d03da07d464042e9a422006c1ef83d301c20ba411880af01520bae03681d485d31e1431f83df07b233a490981e98f121e1469e83230f0e34fc1b5878b1a720acc10c9211003608945408a7f0ef60f7c1ec83d3079616740f481171822075403682eb0f4220d417483430782210c3d188cd0e5e1bf40cc80131a36043c164830d08c50d0e3c291df190206541a18d1aa3bf1e145408a7f071e477a175c7890f0a34f419187871a7e0dac3c58d39056608645408a7f0ef621041e081990026346c0c8838f190107a63c487851a7a167419187871a7e0dac3c58d3909d60acc10c921100f208943bd863907be0f2c17588350f421f043ec884101ea059c1e080b1024e07a41078c80a42b190c1ef83dd00ba0432909c17d175148468f58ea307a647ac1ee87850f1634e43c38d3f0ce60a3465d520d87e63adc11551df8332346a8a3c7ed11ce1f6276ec7a5116d343e04580129a1b16749034d0987ba0f4c6848237002a0a42684c3dd07a6004c683823100ca022c1464d0787ba0f4c1444cff8f161e24330805f0cbd33de3c487850e453376089801290b7234445c885a97db046c08c8bec9967006c0094ca5802a004a522c43707d6152a408c7a91021118e23186b58f161e2432f446399ee1e143c48d0f0f1634343c38d11148a118c67f86710d6a341c3688ef5172a3b2437986c91dde14bc70e4b958f121e1c1ec83d30df6102400f82f08d6b2e541f587850f1634342318cff09c61e1c68886710bde1e24687877b07b20f4c35a8079091e21ac43787a10f4a22cc47586bb076a0ab415887631966329436786d319ba2c7611882fa8d6b1e142318cff0d6a00c432183df07ba04348a38b1c972b1ad4018863f0c8611443c2878b1a1a1e1c688846319fe19c467b83df07b238740be8545172a057471e81110ae205525fac10f0025118e5fa8cf7241a3bd423c8463085233dc3c287890f0e18fc31c86fb0de60b4c36386c91dee3bbc75982cd10561e3c42683f31d9210ec76e857d0aa23422231ccf717ea483477a86b500621e145218a450c8618fc1ef83d907f246d42528e1d02fa15145ca86c902ba194c71e846323bd48363c287891a1e1e1c688863f0d9e1b44683920187f2152a632c06f00252fd635a803119ee1e143c58d0d0f0e3444321863f0ce6487c6599201163a4834255807901462fd49088d072426486463252138d6a00c43c287891a1e18fc1ef83d90b3a4872632c7870f0a34441b885f30f16343427582b304321e24687877b07be3192908c7870f0a34441b885f30f16343427582b304321e24687877b07be1b442ca8c658e66232c46687a10f461fb43e1889d039a03d4319817f03ca02c40ce8c64a41b1e143c58d0d0f0e34443398cb3243e1ad401887891a1e1dec31f83df07b20f4c1f583f91a0e1b442ca85eb0e66232c3d088850a7205f45ca81192419451e3c2878b1a1a1e1c688867119ee373403e91f317e933e603a80128d6b33dc3c287891a1e1e2c68687871a22290c52286430c7e1ad43398671196633fc90f921724261294255806f00f2) (ReplayFast.packedGroup 6 0x1eb431f920081cf1eb4073801701ca1e8444287870f0a1e2c6ae85f3029a2b0c3c48d5b0c860f741e98cd509560fac1fc8d470da2165429c8119175e017c146823c99ab07a473a81e9029a0f741e98cd51b9939d60a6878b0f0a0f741e98081051a33126d3c7df0f4e234c3994cd5851a20d2654c66f0c860f741e98075051a12a441a81e897eb01c45fa47ad81ce095441b40e781ca1e843f687870f0a1e2c6ae85f3042a05343c48d5b0c860f7c1ee810d1676335436786d319de1eb4909807b198a08c441b87850f1603943d087f701ce351a3d6c78b0f0a1fdc6a3864307ba0f7c0a6810d167621ac3c38d5d0be618fc1ec87ad02fa152c5d783eb07f207a403e84e51952123a66ac78b0f0a03943d087f71a8e23943f687871aba0dc42f9877b0ec619bc66a80e70f5932a641a8d71046200fc65447ad8f0a1e2c1ef83d90c7e05f45d7811719de190c1ee814d021a2cec69888370f5a08c403d8cc499ab1e143c5864307ba0f7c0a6810d16761e1c6ae85f3042a484c03e921109560fe469888418f0a1e2c32183dd07be05340868b3b0c7e0f640be8d7700822eba3fbc7850f16190c1ee83df029a043459d88e5110a1fb43c38d5d06e217cc10a87891ab61dec36885950ec619bc09f92130a7201f41f584ab242104fe3c587850c7e0f7c1ec8119027d1eb63c2878b0c860f741ef814d021a2cec31f83d91ae2010409fc17d175d039e3c2878b0c860f741ef814d021a2cec07287a110d61fb43c38d5d06e217cc10a863901ce0fac1fc81e900fa13940e6848d02fe114c2ee87ac81cf1e143c5864307ba0f7c0a6810d167603943d088e50f0e35742f987891ab61dec31f84510cc2039c03d807d198a484411884ab19de19bc90540e78c7e0f7c1ec8da702fa15142a581110ae233a40aa40e58f0e1e143c58d5d06e208540a687891ab61dec321863f07be0f743ec88cb01ca33bc0738baf0b3a0ca40b48167006204640868d47167600fc0208ca91a6204fc1128231198a01ec90d82ab07d60fe40f484e5231504fe3bd83d907a639d2073c63f07be0f640bc814d0f0a1e243c5864307be0f740738b3b021a016402d866681cf1e143c4878b1ab6039c6a680e519de1fdc4208327027e32a2420c7850f16039467780e71a9a210410a87870f0a1e2c6ae83710ef6232c3c48d5b0b1e1fdc1e0889b0c7e0f7c1ec83d302fa04fc66a80171ceb0bec367873299ab0f7c1ec863f02fa03843c287890f16356c2c78ac3158a1dec1e9806519aa004c91a82f50d9e1cba66ac7850f121e2c6ad858f0f0e35742f98215029a1dec32186391cea327c30183970c66335427284df2422350491280d308ca10f426a4e758f161e1431c83df028a118c1c583911a5a335406781a6827f0f7c1ec863f02fa00c43c287890f16356c2c7889b0f821e1c6ae85f3042a2b0c562877b00be015469884e90c66474c07b86031aaa02c464f813f1cea0672073c7850f1621043c38d5d06e208543c48d5b0ef6051c0a48c9f08c60c741c983c10f0a1e2c0728cef0f1218fc1ef83d902fa039c3fb8b3b00b2199a3fbc14d0f161e1415782ab1952460466240e78f161e1402d805f16760abc65440e590821fdc3ec87870f0a1e2c6ae8371042a05343c48d5b0ef6190c1ef83dd064648ac5d7923f0c46163c2cc8d4d1a6248a40a38149193e118c1c983c103e602c40848b3b01ce1e2c3c2863f07b20ecc15780e5195207cc02f8c9f028e459a073c7850f161e246ad923f0b3234c42c78d4d0c461f649158baf064621043fb87871aba0dc410a814d0ef6369c0a38149193e118c1c983c103e60abc0738ca900be35c291fc7850f161e246ad83230f0e357436988cb24731dec39952358f0a1e243c58d5b028605046a6870508c548ae19182150b3a045c0b3521d842e17cc08b9212901b22e44064d6b842e35aa8d1c56f06193b863c4878523453ae63c487870a7e1b243794e5d821e46ca3edc8cf0fb5341e90e8ee099ef210c1e04bed87be01ac68342eb87be0f4c0c881d4829b1e2c3c28ac3158a1e246ad923919ee48d4009810f05d6327c0a5814d08c6353439387051cba3ae48f8834d1a590bae3c2878b19ee48e45628ac3246a004c1758baf17da1b3c3c48d5b065216743bd922b247b1e844658732a4571e1c3c2878b1aba0f4c67b9239158a2b0c91a8013021e0f7c0ea8c2306e217cc1758baf0222085c03c86390fda07340c185db1aa92fb63c387850f1635743c48d5b0c7e0f7c1ec83d30222043c17a854703aa33bc6a38bed0da6388267bd2390f0a1e2c1758baf15862b141ec83d31c5e48d4009923d05ea1e2c3c487870f0a18fc31c83d9079648ac18486f308c604c46a6851119ee160291ec78b0f121e1c3c28cef247a1e1c3c2878b1aba1e246ad86d31d4948f637a922b8f161e1431f863907b20f2c36386c906221604915523b87b20f4c17d52398f161e241ee83d90036005412d8660a46b1e1c3c2878b1aba18e41e983cb00da01bc1ab85dd1a5a1d2c6aa52318d9e0bd28e6d1cd078146863c587850c864684356522d8fb6233c3e1522b9a9a04c423147ad8b9a3552175d22905d61e2c3c287891ab604fc91581430282043c64f8c231a9a118c393870524663972175d22d2452049c03c878b0f0a2b0c56283df07a60f2c009806b00da01bc175819d1846))) (q (ReplayFast.packedGroup 6 0x31e42f983710ec617f41cb818311de07c43d4c7a90ffd23ae3c28b3b11670d2c727484180ee01cc05883d307be06940eb80030d9e0f943c587890f0e1e1432186390796210432486f3158a19bc34b84a7236217741ab8eb90846109406380d3106e22cc5d788eb1b8a36ac6e4825d0b9234aa475c7890f0e1e143bd863f07be0f6457b817d00f62cf459f8b3315d216644754baf8f0e1e146648cc30e9632e257bc21501ca0a9c3c487870f0a1dec31f83df07b200c403181790292118c57b84eb00f603dc6648cc70f8e0dc48bc8dfa95ef1e243c387850ef62cf459f8b33063a16649034ac580e60f9432183df07ba12a40f487f7106a04340638ee91b9a108c23e843d1d91210603983d307be075c321846b09521fdc063884088d71e2c3c3869080ef0f4c1ef81a503ae190c1ee8109158a01dc3fb846508d621023fbc78b0f0e07a434b88350fed22ce07287870f0a1dec6138af717be0d9427582b30ce62ebc47287a111661aea5d7c7870f0a309c3bd86390ec617942ee8c20967706140c08c9c95030f943c587890cc2108c21d8a80962f0d348934a818c86129c540823105d12a061ee83d315020a42562c1a50f161e1c1ee83d300ee0a34335868f08ca2102442c34f04c521063c587850d4d20de3c3878519ae334c3a58cd0834b190c1ef83dd07a632a4038810903b206940f491eb0fef1e141ee83d31b9a0a343f6c7ed15ee020458b47ed80fa01fc5ef41a580ea190c001878b0f1206948d8865e834b190c253814d87ca10ec20340e58f161e141ef83d3029a03940ec8c22827f10f403140e5829a1e143c5864307be0f741ec83d30796039409381a5021a45fc59d8baf027e07a403e8d7102ba36822abc697106a373209fc7850f121e2c6ad83dd07960f4c1ec80e5024e06948bf8baf0c860f7c0a6810d167604fc3c38d5d0aae1fb436886d31a8e33bc8d88d31106e01046b8807b163a33123f6c643029a04fc254866f0f0a1e243c58d5b07ba0f2c1e983d901ca049c0d2917f175e0ca42ce87871aba1dec90345578c86053409f84a7095219bc3c287890f16356c1ee83cb07a60f640728127034a45fc5d783290b3a0f7c0868b3b0f0e35741b885f3042a1dec31f86390d9e3ae43b188e50f42226c465872f0dfa16046a685550aae37246c980ed0c65069609f80e5024e1e1c3c2878b1aba0dc42f9814d158a1e246ad877b0c8618fc31c8031034a351c66a8baf0b3a0ca442086cf0fda48448d884a9094e19bc29f876311ca1e84465872f0dfa16046a685550ab2109476c47ed842a1e1c3c2878b1aba17cc1b887f70fda07340a683dd07a60204662828d0f0a1e2c3c38d5d0be60dc466a8baf0f12356c2ce832910821b3c07281270ef60f641e5866f0ec623943d088cb0e5e1bf41868463109b0c0473e48418f0e1e143c58d5d0be60dc401887f719aa2ebc3c48d5b0b3a0ca4236811719de0f641e982f48fdb1e143c5803119aa2ebc3c38d5d0be60dc43fb87891ab61674194846d022e33bc1ec83d324621fb43d088cb0f0a1e2c66a8baf0f12356c2ce8329247111b610a846c8fef04fc07281270f161e1431c83df07961fda0d2c13f01ca049c3c2878b0c720f7c1e581a50fef05fc1058c9f030648da0d2c7850f121e2c6ad87871aba039409383710be618fc1ef83d90fed04fe07281270f0e1e143c58d5d06e217cc3c48d5b0c7e0f7c1ec888502fe04fc01881a51a8e1fde420871d8b2a0854194811908db05ac8a381ca834b04fc442878b0f0a34b46aa85d500ea039431f81a50a8a1e2c3c28ac3158a44e20d2c5d5024e1e2c3c28ac3158a18fc31c83df07b20f2c00281a502f2151464f8baf025604b42318d4d061a15fc38e8653087a119c202413f910a1e2c3c28d2d1aaa01d40728127029a2b0c562864307be0f741ec83d3079604348bf8b3b175e04fc0d28c9f025604b42318d4d061a1c74329866b08da119c1468d4101b207a441a878f817237c209fc78b0f0a1e3c09f8d468f1f1e143c4878b1ab60f741e583d307b20394093917f175e0ca42ce87871aba1dec368923d0fed04fe3c2878b110a01d45618ac5002614a43c2878b07ba0f2c1e983d901ca049c8bf8baf0c860f7c0a6810d167622146968d550baa462c69880411ae2364c03e850b242221e409f878f1b1621341fb518b8c7e0ff42a24d2d8f0e1e143c58d5d1cea1d2c6964e7587a60f2c1a94dfb863a0e441e048858f161e144428d550f0e1e143c58d5d07a60f2c3a5922e910b039409387850f1618fc1ef83d9108222143c2878b079618e4072812707be082c64f812d1a9a37ec6a3850f0bb537ee08c8dfa99ab03940939228910b1e143c583cb0c72039409383df041648cc64f484182f22eba3d6d2050e5d14e62878544827f1e2c3c2801907f60ffc6988d47027e2102073c3d307ba0a1c3c5878703d21a5c41a91f481cb1e1c3c2878b1aba0dc42f987891ab61dec1ec83d301ca1e8447280e70a7219bc905876319de1b3c17d453981ce05343c5878507ba0f641e983cb0522331429c87ad04de36ba3d6c5390f0a1e2c0a683d307ba039c1488273198914e63c2878b01ce03943d088e50f0e35741b885f30f12356c3bd920b0ec633bc367923a81cf039c8f5878b0f0a1e1c6ae87891ab60dc407287a111ca17cc3bd80e70cde1d8c3688d470d9e) (q (ReplayFast.packedGroup 6 0x1dc02b86b5055a076461383fb17660ca42ce8733119a233c3e188b5052248543304291842a00c407287870f0a1dec1ee83d3167e018415984eb241e095414880f887f733fc03b42ad80ee1e1c3c282ad19fe2eca156c07900ee00c436787870f0a1e246af80e50ef6085c194859d0e66233446787c3055a482459f42ad8f1201dc35a878b00ba198202bc07700621b3c3c387850f12357c5658acd01ca1e2c3bd83df07a6001400c801505d20764613821500ae34cc33384e70b3201540288bb3167e0ca41598733119a233c3e188b501f2483c03d866f1a12332202bc7870f0a0f4c1ef801503b2309c10a801700621b3c3c48d5f01ca1dec1ee805700a62ecc59f83290b3a0acc2758733119a233c3e188b501f2483c148c07b0cde0a4466440778d9e1e1c3c287891abe1dec1ef86430c7e0f641e9817d17661ad4156812716660fec174845100ee107c00d82f0883f1e143c38bb315962b341ef863f07a639740ea8c270232352c2a281110ae2004c5f6815287f71e1c3c287891abe0f7c1ec863f02fa2ecc2ce83290d9e1dec39988d311461f7c10b82ad024e05a435a88cd119e227446588e710d62b3432183dd07a60fac75c83fb083e0fe469f843d03b204346138b3f245600fc03e8cf1195646042ab443d81ca138c3c3878515962b343bd83df0c720f4c03c8e5d03aa309c2f88633091a114c2ec8d590b7e170c72b441f8f0e1e1456686b507f61dec36783df07b218fc0be8bb30f12357c156812716660f4c6a584090232309c0ea81d90122043c37d43fb87f60ff45ca42ad8d6a1e1c3c287891abe1b3c1ef83d90c7e05f45d983290ef6167439988cd119e22d4235843b23f610f420f8d4301ca137417487870f0a1dec1ec83d305e208c466482ad0d7110f63c2878707be0f6431f817d17661e2421e446b8d6a1e1c3c283df07b218fc0be8bb30c86114475c846a8f431e243c2872088d718fc31c857f0f121e1421ec1a50d8e1c820d2c7870f0a0f641e581a486df0c9c1948cab00be2eca0d2c30d034908de0368cdc834b1e8468840d18be6484c57b876280ef08dc068807707ca1e2c3c387850c860f7c1ee83d303b20694087843d03d21a5c2ab87ed021204340fa836f08d6004a1b7c7850fda0064027836f0ae2054a21ec6fb0879155e3c587870aae07a237dc7890f0e0f641e9846b00260ffc00f82f10df511ae1ec83d304460bc459c41a5834a33a4231436f906a3bbc70e87850c7e1514764852f182a020465e41a5846e0bf477081a51d7210f40f488350f0e1e2c1b7843d8c86129c255866b08d50dbe34b8d1a834b0bf477083df07b218fc0bc83d303b208dc36780e50f121e1431c858106de1e843d38673087a30940d28c188f4f1e243c28cc7197e069638281a4887b0bf4770863f0c721604367823707a60f7c0ec83d902f20dbc3d0821701a205fc1f2878b0f121e1c3c2877b087a2c9c6a781190262352471e8545106e1a5a3d0c7870f0a2ea40d28d50887b1dec540436f81ca1e243c387850ef62e245ab8bb117662eb4459836f0be60c74339858f0f5a1d8a11bc0d100ee1b3c1f287890f0e1e143bd863f0c720f7c1ee83d907a60a34143866f0446076411b8013021e044c59e817916762d5c5d88bb30be60dc43b188e50f42232c21e84631dc20c742c08bad1166163c397443d8f0a0f7c1ec83e500ee03441e983dd050e18fc11182370026043c0bc81d9167a2cec5ab82150f0e2ecc2f9837102fe0a3433786cf0ef61d8c47687a70fe60734089864307960c3421e86c70062194c086868515d201f40f44b3d81a201dc1f283d307ba0a1c11182370026043c7174b3b82b60f4c1ee828707ca01dc0688223046e004c087811316760f7c0ec828d0cde1b3c3c487870f0a1dec31f863902ba10f42318ee1026216046a88d4f1502306221ec3d307ba0a1c11b87890f0e18fc1ec83cb061a1b1c37a86f3230214a42a2843d1b2634f46c34b3b8f121e1c1ec83cb1c1a37dc70c8b3b08c60c343638d3d0a521bca59dc2fd06023b847124b33842e0ca42ce8da702cd2c9e2f983710ec6072c57bc8ed158b228c3f94a8186523432475c6c70ca510f621e806691671e243c28c10906f0fe42124237846e007c17441a58262390a068d1f101a106760ce8c211812061c5e9419d967631e40c18d2a81cf0f9432940d187a60f7c0eb807707ca1e243c387850c8618e41ee80d10bba176c0d286c914be039c37a86f30a26004c00b8237033a04343fb419d8c86119c2358eb90955039e1e983dd050e03943c387851a5e32e433980e723ea119c23540d187a60f7c0eb87850c860f741e580d1034a34ac4598109033a2c9c63c81831bba02dc14e883691671e140d28d2b07a60f7c0eb80d100ee18fc31c83d9079622cc4758e550b8e395c42081790416389c5ce8c79025604b423191a31a4523ae1f287890f0e190c262847108ee192433584230de60fe425548b38f0a34ac31c83df0796060c63c820b1082172c6e481bd1c3121061f281110d9243ea0d2c34f116503463c38785158901de36783df07ba0f4c0d281d700ee01cc420828d01a22a023ffc78b0f0a034e14986ac81a30f4c1e5835100e623ac05887870f0a034406988370ffe2b166138c210e963022475c6390bb91ffe1e983cb06a219bc47582150f0e1e143bd8d2f1a56) (ReplayFast.packedGroup 6 0x453428648b7821e07d40ac481b90361d5c41e88e0916707d406f48378f0e118c679874719e9015e3a6874b00ad20d63c381e91a321d1c68b481f9b6a09cc75147f796322cd405f8b048feb02e405d8c4a8f7b077401480c1000244543de47f3842a0464192816a8dcb1b9432946bb8f060ac435d47ed857e04223efc6170af91f2627f82c702151f1e1c2876c8f8b13b48d747ad802a074a3d3c4f50c8d1ae63c186b88f4313f4084478f8de21daa0ecc21d03b11dee15f828c8df73acc3eb45c38032207a2abc149065e023a28ac637095114462d0861509de191a235c6690d5d10f632b865900c9107e1f684e1091d0ff631991ef03e50fee2c8812d02cd0f7e10a836d00f6073a175c77f0bd61b5c3b141d585be0b9c7f441b58002450c0c441a58652167431987c502cd03960378470811f16940bc405787f60ff4047806b01621e1c3c28acb159a03941ef83d300ae00c407d8013167e06d410c82b309d603dc61387bf03aa0664175819b11e605fc6978ca11ab21fd41c785fd03e1015e02b83d907a61e143c3863f034a152c6a587891abe155c3c2878707be0f6431f817d1766015c0d2854b1a960ff45658acd07a63664710811902ba309c7208e5d03a90ff60d28015003610f21fdc7870f0a47cc61381b5834a015c3c387850c7e0f641e9854b1a9606d408e83fa836b1e1c3c280570c7e06942a58d4b0f12357c1ec83d30aae38820d2c08f01621e1c3c280e50f161e243bd83df0c8618fc1ee83d907a602740da81a500d601c403981d7184e085420f810d167e0acc275846b0cde483c45d88a30f8e03dc03b807d1a7e0ff40be8bb30082046469991b51a9511ae32183dd07a60a3425487f6883f112c32f43fd811e06d40d2806b1b42015c71087870f0a01c41e983df03ae309c04e87891abe190c31f83dd07b204340be8d77167e2ecc01f804100fa01ec6558d331a7e33248da9181083d06d602b87870f0a1e246af83df0c8618fc1ee83d907a6006400e801f03b2043417d817d184e2cfc6788bb3022e38846bb86d50082352c1fe8d32834b1e1c3c28acb159a004c0da80570f0e1e143c48d5f07be18fc1ec83d30d6a3884225817d176606942e141b58f0e1e141ef863f07b20f4c35a844b02fa2ecc0d28d4b0232309c0da81d8834b015c31f85470a2a144408887a1034902763c587892251023e04e808f0d6a110c21d843d80ae1e1c3c283df0c7e0f641e982fb02fa10f42a58cf11766388408d8d4a813b023c3c387850f121e2c1ef864307ba027459f810b0886197a04ec08f013a110c04e801701c20dbe12a8064813b023c02b87870f0a1e246af863f07b20f4c04e807900360dbc699846b1c4210ec2a585c39a96155e36a83fa891b1b2c884446b8f0e1e1403c836f1a660f7c1ec863f02fa2ecc0478057036a309c08c8d4b0876152a1b7c7850f0e0f7c1ec863f02fa2ecc02b87891abe0394020848d1b3211ac6bb409d8f0a1e1c1ef83d90c7e05f45d9822500ae0f4c0ec809d184e046408b8d4b19e2152c1b7807b199208c48fd436f87d61e1c3c287891abe03941ec83cb1ae2123401f8d3319560fe46d88556811f015c3c3878507be190c31f83dd07b20f4c1b7810b167e023c0be81d91766309c04e811707f70bd4678409d9b4235dc0718dd48123126403780a6811f1e1c3c2808f184e01e432183dd07be0dbc0858b3f0f12357c072863f07b205f45d98091013a0fac2468d330b8600fc65583fb1c11170e1b787850f0e190c1ee83df02162cfc0478c27013a18fc07287891abe01e41ec817d17660fac2468d3301221e2c6bb83fb0cc112362ce84eb0566086402080f9086e1f24425885e813b1e143c383df07b218fc0be8bb300ae190c228854b1a66352c02081191aed024602b87870f0a190c31f801d0036114421e8d071a65023e3c3878515962b34048848d1942023c04e8012891b1e1c3c28acb159a0f7c31c83cb041e083472e809d803a027c04e85c3199102463c38785091a34cc32183dd07be0dbc0858b3f000a015c3c3878515962b341ef863f0c720f641e9817d03aa2ecc72e8113033601042a3857f1ab2364c6a585051aa1023e3c287870c860f741ef836f02162cfc072878b0c7201bc047809109aa332434b8d3f1a8619d43c7448d86de18fc3218451003a06d43c2878707be2b2c566863907b20f4c1e5817d03aa2ecc72e820f1bee328409583091a2106d602b87870f0a2b2c56683df0c7e0f641e9817d03aa2ecc0368013022606d417a8d4b023633c21fdc0570f0e1e141ec83d3184e046408b8d4b19e20fe417d8231015d0dbe3c387850f12357c35a836f0d6a123422583fb0f0a1e1c3d388b7117223443c48d5f0ef61bec655805f04aa2ecc2ce843d0e651e9e072877b0d711bee12191fa8b871e143c38d3f00ae03943c582670cea1a5c77a8ec908d638722dfc1190bda35aa1fdc03100ae1e1c3c287891abe03941ef86430c7e0f74316862909d6138c59f8d3f0212017402d809b013201e46558bb31992309c193836d1ad604641fd448d81ca1e1c3c282b1056632ac02e8b3e88d7015c3c387850c7e0fac29983fa887b015c3c387850f12357c31f83d907a60bec2a5841f99e21b546a543fb8a96352a156c8bb0523228c3e34077856613ac07a40578d9e1e1c3c287891abe1e2c3bd83df07a6)))) (q (q (ReplayFast.packedGroup 6 0x10946fbc54d1bed45ee43e888321fa45e64198bde810b09cc042516d84aa110c331516587de4586284915788521534212514388f210226afcd5f10d144e61a48b389ab3112c6ac512987ee14a429251238b6a445622e886122160fda889c47b07ed44260128c238f2637544318c22815f446c3cb40ab815e000c0555103a20608aa87dc5e107ed43e600a80669fd30dfc3b44f5d86621d12774cee9014d10fe25e843f08453bd618082d09a8712b46a184229ddf200c87e82628627098c41782ce861f0c4c1e2830e9dd30e041444ed98876101272bc5b50a4a14a472acd2d07ed393e014879c9c8714fc2044e41903238f6429886707e6308e611845a9c5f198c32f833b0e89389e12c87449c4b19548604e099c12149207ec0fd2225388601487989c3b00742024e198a7e38362918e09800a10226fdd10b07e537de284887d10f2218c885845b18460fba6f8d1610a1937761398f5c9bab34b41f94dc5804a1e4a6dac0250f2d36c622f915f0a1536ae0d8821d0c8d369e88d82ce9b43457c22f4d9980320192698c3011a61364e43f85089b170fcc0428d878f7621526bbc881084a35c625684292222116a6afc79f04c1357619488489ab710ec2114d59803246a2566cacd052d35560138f129aa31ff41e04d4f895a076c06f4d4d90ee225a6a5c43b0849352600e91a90b3e191a6a3c5a30e89350e2148cc8967b116c23c8b3d0801350616f8fe49a7f0b747ed4d3d87c6194a699c47b1992443422d4d3185be0b32697c6570d5134b688580009a570c2c19781529a3709bc1174d1981f60192688c01f225a219c686c5c908ba142c23c85290811342e011879c9a131f543cb4d0780461e6267fc79910620b3267ac79d10d2116a678c1f501ad33be88d8bde99af0b841664cd5870a0762669c8991055332623d83f2998f038c0424cc588f614bc1fb4cc3918e32fe22f854d095a220265ec5c908461094256854d08be457c4634cb9884621f4256886308bd32ae0128798995344b44034ca189a2108a64fc3830ed1306616e8c18984f14c41708d38984b0a4c1304c23885212b42114b278a5e2c9a610c02301c61e4c3da808498330b3460ad121045d30461a48b3e9813213c44d867c97db01b400e916497bf0d245eec2cf04c60b4c5e9c26704812ece1ba828c8cf31d64358867897630a5c413878c975f007c2044bad84e6120433e4b33803e0902593c50911e744cc1fb48e787ca397246cc48108b5235e2e4834908be0b44467c83310d1231e2e4850c9183219c22f48bf8d6e3b7444b41a5842e0692068c21501a11e8e1b487a291731e0491148af8bce489a454c32d237922961f491aa8b7f165c2df471d8bda1c72451c215164d227e3bf91fe912b08548ab47f38b2e1fca42ec78116650fee10b83fa883f17a420f484b8f02482a399c7810e651cc63c087308e5b1e0439641cd842a07320e5c2150395071e10a81c6839308540e441cf842a073a078c21901e103ce10c80f28e5f1e0439740f9843203e207ac21901e91ace3c186b282d7085c0b54167842e059a0b2c21702c905a610b81688ec71dfc3b146b78f061ada414c84b105120f6451885c8ffb228c3fe479d907a1e72419c83d10651fa641e87e88fa320f43e847bb907a1eea3f3c8950fcd1f3e44a87ce8f7322543dc4877917221da437c8b910dd209e45c8826904322e4410488d919e2232443c8cf110d2166467885890d7239c435402f91e600ba44ec8af11811f9645787e48f9b22bc3e6489b918e22a23dac8c70f691eae46c87aa8f6323643d8489991ae22fa319c8a50c65225e44f8632912722743194847913618ca422c8990c65182e44b860a8f57224c30543c1908e0f023c6c845078100be3d5802e80031e34000479d8f3a00025d4c3e3224507b610981ec83df084c0f741f1842607c20f5c21303d503de10c80f683e7084c0f946bb89ce1aea3d6c21d0f591f1630787c48f1f1e1c3c747c78f0e1f1a3f6c2210fd91e8611087a081230074048408f843e023a203c01f080d03961f380e485d70dac1754077843201da5cec783241d069e10d81a6972b0ccc5ee4b89866645ea086c2210219041e110810682170884085440587c61012084c2210211074e10e81d283af08740eb447387ce11ca107c21b041d082e10d820a88070f8c201440987c61022291c3e90a4514861f485208a3f0fa428f4b578f0643e2200c3e3080110961f2842488470f94211452587d21492293c3e90a4d11be1f3846e88ef0f9c23b417d843e05f20bbc21f02ed05e610f817888e30f9c238447587ce11d23a2c7890e8908f6111823c8473088c11c423b844608ea120c2230481082610d8208841b086c10647798f0a1de23b6c7870ed91dae3c3876a8ed31e1c3b447678f0e1d9a3e4c2210f91170e1f185c28aaf087c2ab484384920f04421880b919e202a59fc2d1105e098a424c3c10c6646644244b3d8a52142241fc83f07812cee1e0884b10912ce61688265105f45b44174b3583ea036258cc4d111012bde03580fb01512ba608781f523d922ce03888b2959b22c4412c8f310491e5e3cb80009597005472e47918f220002540c2df0451223e43b88b9111d237645788dc906f18e42ee81130bad118e41b80570f0e118c41b87491a1523962e6845e81a712b4069484d9c5e213475448cd8eae) (q (ReplayFast.packedGroup 6 0x18443bc4ed18b421e22766c45f22be1432762c3770342471275cc3a7029e18641074ea98c3a187c3574ea5895a038406d4ea3857a0dd41ad4e9b8a660fd2749ce49037a3812745c3f71d0b44cc2854e7d86a606ba73ac2210436035a731c01f06fe1a1c3c784089c971a4470ec37f0ed536f60138f2e9b5718641044d838c2a0f826abc47b08b5354e1d086130356082a6a4c06b01f600546a2caf7014e34de1c091c499fb1a9c06686a899f71c5c7ae4ced8b3e143c2c04ce9822215cc365852299a320441234ccf822e16440b34cc18be645541a781cc99630c8c369872e8e3f185c1d4871f0ef132a624b924a983f0e0c346876c981b16c419e817c972b16842d78154909b16c40bc4841802a076241bc57b110120d62518e1c903b1af43ff83ad0d4d1ffe35e86aa8f4f1af4349405780ae35223c5c0571b551e2602b87a68a23015c288443980ae10e2323c057237d0f8602b864686b7015c1f0435986960d3c7e642f986b20f0c1ad42f785f20f3417b4787813601923c2cc1f19351ad60c18c0680af015c3c587850cda498c3544643999e33443a38ccc8c7f44b446146399952142a246c833059d118e40e83f487bb12642e143d984e609821e9cc0d18fe060468b423584e645a20f4cbb7187e0614619409d81f6018a02bc7890f1619841ee865f00ae110c1ec825b1b0608d41e98463013a1d6c752409d8c861ad402b809d094a3a4c23d81e90f121e1c3ff446380ae027474243d3846a360c32186b500ae0274252878b0f12197c22186611d261e1c31f863907a63b44766848d0eb6175c2a18ec50b8e34dc6a98d571a8a19d436a8cc1172a33b21e9ce9300ae027432186b5094a360c11a87870c7211ec7548ea5091a1d6c2eb8e9b0b8e34da1e5c3290b3a1cc4174c6b91dba234211acd8300ae33a477086430d6a0274252878b0f12197c22183dd07b219848d38e930f0e18fc31c83d3079620d436482e90de605f4118823506a6118c41b85dd24d6055411b884d1b7a33ec67e86731961118e6748ee11082118a41ace930c72175c41a85c71d3520d602b86430d6a02742528e931cea20d423d8e849b071ad47514d3b804a478a069c45f095a034c440481f91b643f413186770ea91ffe37f8d3a8e4f0d3c13240578e4e1e243c586611d263a2c73182551b06009c3cc87931032015a393c7ff000a099c3c587890cbe198474986b50c8618fc40f8e6304aa090439384508fff1e2c3c4865f0cc2190c31c87ff09aa3a4c35a863f103e398c00d806b044609548e54d5f8526357a3ffce930d6a1e2c3c486430c7e198432f8e6304460954228801f0ffe099c40f824123422ea4393ce7d1c961c9a73ec3d907a63ae417a47278c7e18e42bf87269c97007c1f182231d2639740888e4b1d3646c473e47ff9d263a2c3c4878b0cc2398c12a8d83004e1ffc90751a187960f7414e91a09cc71ad4751878b0f12197c214866104860f741ec8e6304b609bc22592811d091c9e3938ea90caa3a2a881c26f22053b2642983f4966b01c459a47278f121e141ec83cb06121c9a6e6c2430cc1307e6948181183d20d63c381e91a6e1d2441a4dbd87ba0f641e983cb1b9a12046de847b1b9b1ad4764847d1b994a0623d920c95ef005457b527f8b92142a93ed1971125443e887845ca4f720041174b178b962c5a93cc89b0cf549de03980dea4eb01d42ea8474a4e731bc62d813116c531e63a38c78a4e301bc24c8472a4df0a2405251eb83b206ba8cac21506da02048ca4d95854a3652069c54d0a19015e43180570f161e1413080d308bd36560f880f70f4a1fea35acd9508521ad26cacd9505261e2c3c4878723d6027432f844b0cd21a441338e8b1b0609840139140a4d30b9c11651eb8f161e243c386430c7e198432f824324d2114412a866923d61a4423c82671d0a4834731526d90a2171c895850aa4d718e428785d69abf357c22d52699b2a1e2c3c283dd07960a7433484d10d4d499e3348652a4cb442c1fa52638f161e141ee83cb053a132c35352618696451240dc81b04c9497e46e88168a0f14b4283525d8446194a3cac79504c5496e433845ca4b3014c0865203a406211a92bcb9d055a01da460c8c11031495623c8baf8a522eba929c5c70a19015e02b8262a4a311842eb4463909a118a6f8c5c71be1493e335806f093611ca47bc87711ed49361a58b3e9b2b1e2c3c28d94a49719ac23952498432225c44987a50fb603dc1dc816aa48f007c202524587020a32921c3ab0419490602f833902f948fe2148662a47b0e9491dc32f061548e606f80d9246f0ae40865235847a08fc919c26705a60c4a918c5a502f948be87e8dc4a45311ec1fb845d0a5216d42925227a282098a912c1bd010e1ed43c95223817603da90dcbd304c508de1f48236a3bb0fa48ee418b8f2e1f940c5521580e206da909c0e3010948460118c229b9337246e383e0a41f4504130520b8a5a1b7a8bfc48108f63da26fbd17f109e218c22d84ad1bee2202904c52d1fc9481e000910b22254816809852d203948062d58178a3ff095411f51fba32e1cca8fac26704c547ce431845ca3e31aac16380daa3df3f746968cc4a3a7094c8dec2ed047d46d627c87eca363007c688cd11235f20644188bdea357006c87f51a38a66444a8ccc4291ba9462e434879f19de21928bfc3ef0852) (ReplayFast.packedGroup 6 0x34742ce804109d202e444b92490f4a06f407952fb843a30041e8876d1a5217cc1b8821b18e218241cd821f17360884592877d04224bec59d88fb22b24bf469286ff1a4e195c68984e90b36212297ec211167622f4110922d16494bee10d8c710c12087c5cd8221164a1df410883250652329c69386591a4a13ac32e86b91a2622ec2cd88a0a5f304ac18d8d5103e54bde10d821d0e9a1d243c252f5843608743a386b58d6a31da937c3db07a20874110926ea5e7108c44084290a9a4a8a978c44319794bbe136822aa5db085410c821315d6016c5e052eb8c1a15fa974c2150432020a973c5ab02f94b962ca86d10e5d4b8e0a78619041543e608490f902154b8605181d88a8315041f052df892e11d296ec26f04c54b6e21284ef110144d689a822ea5b30dec17852d787060ad41435185a57a172c8c252d588ea13b423b52d384e612048874e6385064afc25186931cc61a52968c3e90d924972967c86908bd4b3614589d6a3cb001400191e4a5970fd48bbc8512256359a8a6c61f0ef13a9e32485269d171bcc19b86f89c5712642384e018a7646a26b3c52f0a1530563368476880f0f8c2034be9802a43fa5ecc50b229a1d525ebcca90c1e11d25d1c221043a0f4432283db094a02ac5cf8288974300140534b9f8442087400d80a696f7087410f8b7b02322f625cbc2dd0a5e44ba5c7c52d2542141a5bcc555224d2cc632a8ea6965f14bc7454b2d8442086c06c4b2b8442086c26280d8965337b42ea8dd8963710a40314af18eb614cc17386de95bb0f5c1e883db079237242ea8da8910f394c2178d7a9037118406c47ef85ba1fae60a82ce8de310bc074462385ba0b3a29cc7350de903a632082210436087410f800516f236cc00d80e915e22b7458186230232045c5948b1b0a961bbc37886cf165e2cc4194859d06e217cc3f58539165a060c0e691fb0fdd1fae110821b1606087c56e821d15e2054c595812d1c5638d496282430cc918b63ed8cf68c470f5c1e883c907b645da295c609073607c2074cdb3002a2f5c6ba80e9007e00cc1e883d700360f6c1e48e0116f2383c110821d00023754400847917d208aa074c21f043a2d2c10d8b6501d205fc0c08b97026b0f441e4835681d3087c10e8b4b17ae2de40028003043637e40d881350bda03a209ac21f04362d947078b9f07ea14e48858153174237d409a800081d336cc00d83d707a2087c07486cf05f61dac5c786d7174503a65eb821f043a2d2c0e487f10f4a1fbc44387eb1d6603a42818df904362d9400280030a6e188c316852b03e20ecc07a452b843608740d885d51c2a16d410f8b65016602e489d40e98006001410e821b17ae37e40d8863b0bae2f5c10f821d16962de46d986410a8a2e7c2f681c922aa385c707852b0006001410d8df9035e0cfc0d885b516ca359c00a8d7504224b2c05b80e91036182442352cb8436000c5eb82211ba64b1e26580d897af2f5c10f821b16ca08745a580050006328c0d78b9703023922651c3d107920d4a5f4c26701552f5e6d9801500362de40028ca317ae3624019815d1c6a2fa416e8eaa97d3087c10d815105fa33fc7554bd79b66006c00a8ca317ae2fa408b92c7043636cc00d83d707a24b3405992caa59b00fc157832501e21f0c4058248a5970bc462852c98e6a19925f4cdb3003600545eb803f19460f5c10e83d117d23612963c221043a1e740008dd510aa200423c83f50156046c133822e97af328c1eb821d07b64b145eb4be985e20b745f44ca387ae08741ed8d7d007e2f5c6be803f07ae0f6c08b8ca307ae0f441784ec99d9220c26b7c221043e090c01f80691add4b1608c811708c514e63208538a58715cc1854daf8e461a6432f4b7987ae088410e83db043e007c00c801d1ade2de45788b4b007e2f5e12d8bd696f3006400e8d6f1b5e090c5bc4daf803200746cf801f07ae0f441ed8daf022e0bc4651c25b194536be00e801f1b5d4b063d8879096f3007400f8b79258236be6cf83c907b60f5c1e88daf043e0bc46db82dd171d4b066cf83d704420f4408b803f05e22c6a5bccd9f07ae0f4410f8b79022e0bc4651528f89e64a3a01dc7cf10a61e64091803b07e94afe00d828304814af62e5850ca57701c40fa810f23d51b8e2218422851f198419b86e305e90a2e14583cf051d4ae601584b319e9362e23e8d8aa56f0cac11f52b580ce01842d084fd07c14ace15b82bb0cc148b615984eb0d71161e194859d02d248b407b45838b0e18d42c152b187d20f941f3861509aa18f42be52af87d20f942d0857ca55b0f941f384ef09a94aae194872ea553187c10752a780463cb2952c5cb0a1509fe2d3859f084909ee140827b06b509e613c827f06b54a8e28492a1a2660fd23c7c37f0f1d4a7e03984c508e54a7633684cb08e54a6e2a98508a5331f4442a529789fa042a94ac15d023d4a4e2d08580a5230ebc30f820ca51f0ae40668108a51b186c945c3a90ef14a2630683e10b42167c2035287803e102423a92470b4e183c27783e0a50b4044087904ca507108c4408ed18c1a3b42940c47d07e549ae3ad86dea4c7171c6d8524b84820ccc11e520f802e094411e51e3802e094411f47e98fd221a28e5c23d06f608fa8dfc373048146c61be80aca34301640be515f885e0fca026c15d00993b362e38ecc9f9b183c30a85269dc3))) (q (ReplayFast.packedGroup 6 0x1a401f8d9687734c3c63581cf07f200cc1108b25043e2e6c10d8c7114aa295c077866f04220874693819d0efa4c6469282b3037e2cec313859711de347c3b186eb1a51073e1fc803304422c9410f8b9b043631c498780ef0cde084410e83bd06360ca41908bef183a338c5ff819d0c12073c37686ef0f0a347c2f9859702321d8c06888ed00f601f44508cb707a613ac3458d24839f087c5cd8329183a0c9465383b907a21964692876b039e1e121fcc3d10d9e0fe4341c76b1a510fe63f88c1d0da2347c3698ce3043e2e6c19486e704422c943418cb700f60aac3678033261e03bc337864107ae0f4417d854b044a0fe413b8d1317e6208a3f8c221164a1a0c65b82ab039e34943bf8033043e2e6c987821118d6196432b8ca71a260c945f983c08dcf08845928683196e0aac0e78d2500f6087c5cd821d1a2e02ac3738c1d0cb2195c6b78ca68dcf088459284e50d0632dc03d82ab0d9e19041eb83d10da61b446718d1f05f6152c11283eb231d1a0e3678221164a0f5c1e881c10f0a077c15782b3194e349432c8c1d0da62c7467141df83821e141108b25043631c407781cf1a4a1a2c68b84e500fa1a0c3d280f5016e02e40ef468384422c9407781c10f0a073c692868b1a2e01f410f8b9b07ae0f443f8921d05ea338a0e7c5f30efe00cc1108b25043e2e6c10d8c71261e03bc3378211043a06942758c1d18d62e7445d88bd1dba0a4459d93290636329c5f7865d17fe344c0ce859b0c12225a0e0c03304422c9410f8b9b01de1a243468d251a2e01f42f881c10fe2073c341811719c51a0e1eb83d105e907061108b2509d60acc077866f1dba1ada019d30f04422c9410f8b9b01de0ed41b681c106d20dc465b8ce31a521a246928683007e00cc65386cf17111a0e1108b2509d603bc337822981f20a4445d86b6806732dc077868319c60884592821f1736295452b803f0066329c3cc8231100e08a432986e71ced325e3b184e52405211e34392f481db086c10e930f01de325c29b8183132e2654693819d0bf61df41108b010bce4c0c36782110dd61bb46368c4f0b2e046419080ec8a6f4c3c64b930301de1b3c110821b042208744b7897115de2efc69385fd033a1df497a86eb0dda2ff45f385e10b2e0c8408d80ed8b9a172c70a85370cd64c2c44491911b3e1f8442380ed02d5325e077930f043608740c2818712c62594693874d0339306e10d821d1836060464b5329807e0c9407c81c11675349e31d83c90ef2316e33488ea983b4c3c60e8d268f0b4c3c10d821d0f092fae0c08bea983b086c10e8c1c97df4c3c10d821d19e6316c0c18beea64f01bc23a53258d7a197a991c43b10694c8614980dca63f1de498ec6690d7a1aa298dc6cb0ade149a8a8c2b309d6454498853198d7a03ba98bc4cb18294c56110821b00160362989c7fd11f24562988c2b30d6d22fe15984eb117d35762ce8d5ca61f086c10e81b31c914c36335930b80de126c23a530980f62fe297fc3e724b949ce32283e707c61292077c21b043a06cc0778e48910f088410f825500c103a672886410c8a221c22880e8a39f095411e4e3b8e6a197a64ac7350cc1318e10d821f16ea318c0988c94993b0ca42ce91ce98f331e43a58749193931e663c8c70965b01ac5964e31843a086c10f8b410b2216745e48c17179d348634e8bc491a31f841a188d083cf13ac2748c730cae319a0f0c39b072e067434f8ccc83bf34743508ccc837f077c27582b310920f040df81c30522487c03b81dd02cd077e15981de834b0acc2ce832906e206940efc1e703ca07841e08291243e4bfa0d2c3710be613ac159859d0652212431981e303be0d0c03b81bd034931ae10d8c71043a0e6c1c9819d17fe33ca5f9d21f0522166c5f94c178c760f24389877891232ffc0ce462d864a0abc01f83c10c5a0a444484bff8c760f2438a877897e7010427488d182d622460de80f88c5b00fc157862d02d5190e1e8876c81df18ec10d821d0792087c321877911a21c54389815701de22441a692fb17fe060460b8bf3026e38c25ffc21b043e055c62e8c8f026238c2448c21b043e055c1e8876d18e234a46908cf3026e38ec3ad87351c7d03be31d83c90ef21bf41e8876d0436084410f85bd0b96171498093030d6a1dfc077818318d649cc63785910ec3224c446855a81df1dfc10d821f02ae0884108821d177e2bbc5f78bff02560c6c1c985910ab638ec448888b0ec21f8441f884501de05a2980c21b043a4c22468c64307a21db410d821d11a24c04984c187030a1d2c5e853018c760f243bc86fd04420874982930118d6060c57784eb09be300c34e8bfaa6034c0498153078442086c58082b318e54c1610d821d18ea060c60246b58436087435a4c6b8442086c58084eb09be31cc34e8c6aa607086c10e821f1692060c5b153018b8a16f41089248a5ff01dc0de816691a318ec1e486430ef21bf41e8876d069e234260ecc1d0302326297ec1810be6326a97dc21b043a087c5b7818116a549263c083290b3a49f439848d18442086c108821d043e31c45928d2918022e6c693877f0be60ca42ce873111a2234c76e922d1a4a1a7468e860709be2282321c3d10eda088410d8211043a087c0ce877d25ee4bd46388b251a5230045cd86090be64bec15982af054a349465386430cb2196c3508d271a26) (q (ReplayFast.packedGroup 6 0x2cc194859d0f0208440b281bf11a623544508b3b09ca13ac5fc8c030d161a1c1b241bf8b3a069637f92aa82cb08741108aef261e00cc981816500822fdc01f8bd50566196c60141658436087498780ef01da25bc4b88d27033a00cc5df85fd04422bbc36780b326060ca42ce87810cde08440b281a5180606fc1da82ab17b61a2c3448bf9192e1ad20dfc21d04224c0c1108aef04362efc2fe81a5180606fc272884717f1069615984eb037d059698785bd006503b6019930f07a205942f280ec82cb088410e8033261e05940c18aef034a300c2fe80b3260616743c080ef0cde084445f41a584420874019930f02ca060c57785fd01664c0c194859d0f0203bc10d821103ce06945ea81e30c6622841a188ed04ee2f6c15581e517f21a1c35a83650e8e21240ce83970d3e2f8213bc1e7043a19bc1eb83d10d121ad44258b1d17cd0796110821d15de0aac03f80f90082196c5fb41e380664c3c0b28183043a0884577821b09be2fec34e81e2834b03bc98780330306079c110821d15de17f40599303065216743c0821b0422079427284df17f22fec34386b50e8e06920f3c21d0bca178c35a868717f1079601f82af037f06fc319834301ed078e0ce83d10ed64bd20e1c21b04422c04108865b0385077e02084e9039f234431941658066086c10e8bbf0bce088458080b3261e4c0c2ce878101de19bc10881650d7a070e45f8c7282cb4c3c2e2803281db1dac35a40b380664c3c077866f0442086c108821d043e02cc0c185e7030a2c045b18c7501da197432c8c6703ce31cc983859b0f062e7445d8bf311420c6c2fd889117dd03b6019930f0166060c10d818518ea265c4ca80ef043a30ac0b28d2701da4bd40ce4165a61e00cc0598185043e086c0c18b6304422c0401f82af18ea265c4ca80ef0cde19041eb821d0e8a079c0b280f900f601f40f48c690d1a1a1432986b50e1e31e20b2c21b04422c0432081e7043e2d8c01f82af0f860a443ed885911761fcc35b8c6d18e6195c633859b148902ce019930f01de19bc110821d038614dc05981cf26062bbc0b281df09d613a4601865717ed077e110821d15de2f5401f82af03be03da0b2c221043a2bbc5ea803f055e0c9410d8bbf07ae19bc10883d103ba078c35e8c030f062e748a888bb117a487c40881650496089417282fb17cd07862bd842483bf088410e8aef17aa00fc157821b177e17f43208211043e1f0c148834310b222ec35b8c030cae01a45fb8d610b3610dc31983eb0bc2152c5fe41cf80664c3c077821b043a061c5da81cf0d7a2f320e7c21b043e08749878033030e2d041108aeb007e0abc19280ef0cde2e740e0c8bd10220922059d30f0066070c077866f038219740e782210436084410e930315de2efc6018bf70bfa1e0c15984eb173a166c02088bb052220f445080f7086e178c2f080b31ca9073e019930f01de19bc110821b0422087410f818715d62d045e68bc10f060acc2758b9d0b36010445d8edd052220f407b8435086e00ac3ce8855039e225c2f190fa839f00cc987821b043a17ec2fb819d182e2f220e1c21b043a4c140c38bce838308740e0865918090706019930f043608740c38659179d06fe0ee81e523be05a2019c21d006630041a7930e834b1a740ce4033a61e00cc0df81c1068a06920e0c22104364c3c0198181161a03bc10e87830efe306c64d86870d1231fc055807d1ac506fe110821b261e00cc0c08b0d054a0acc6258c1b0d3e088410d930f0066060458682b3183603bc10e82ab03d21a2463c8784834b086c987803303024bec10e83d1034a16442cb859d191e321c60e8c17033a4bdc375876a834b086c987803303024bec10e81a506360ca41908c5d183a31645ff819d25ee0f44376876a834b088410d930f00660604586836325f603bc3378211043a1e348d683c1104221bc76e915517e6069431681bf0382212497e85f107a61a1c8a88c1a83834c3c01981810436088458680ef0cde188435b8c1b03821e1463c869d0d3e1fd464141c18442086c987803303022c341b192fb01de19bc10e86890d0e07a463f807b04ee0f7c962848e837f08440198363235a06943c68edd0f4a088410d930f03022c34077866f043a03d403d807d03d20f4c345931118350696110821b261e00cc0c08b0d06c603bc10e84e509d60f4c60d86870d161e140f4807b198100ce98780ef07ae088410d8211043a0f2410f8a5714aa31c45cd8b250066073c1dc8c1d0f0216740d28d27033a0e6c30481bf1a4a19a40e08d1d0d42333447582a5016e4be41858bee83830844987821b18e20884592821f17360ee460e87810b3a073c019821d01de069452a8a571a4e06741cd81bf1a4a18241fc866f09be02e40e082ab196e1a243c285f3114223b43b141c18f1a21243d281c301e9069610f8b9b077230743c08221164a086c638930f04220f440e08d25034a1a0a0e0c21b18e24c3c10e81e1077230743c081cf07f200cc1108b2501de19bc108821d03822cec0ef88ef196e01ec6e780ab0d0e1e142f987628383087c5cd83b9183a16743c083f900660884592821b18e24c3c077866f0422087415582a5196e33340e0868b0d3e1e1468b819d0be61d8c272860924050ee60e783f900660884592821f17364c3c077866f042231ac1dc8d6d22a2349432c8657194e) (ReplayFast.packedGroup 6 0x19a66dc37b0511334e10e8221014933460168798999f0dcc1794ccd8b92458a660c75b0ea932de117867d1963226c4014ca7a24a1422652c0af059d32762178dd499370d245954c99875a1c8a64bc4a50159316624a83e097d7029c69b80a89777325c5f58bbb030a31625f5c18717d5325e5f38ce30306313a649c349059d324623b92d51b05323676482ce99170b340988122989b18d42a54b8b99b631340968b8a971b3384627812d1719320e30982089723320c62b812b1721322635f86a6990b0cbc0bc4c83826e04c45af4c7f814e0e040544c798756083a63ac2b90215307660e8f8505ba3ed2639c55f18e311042124c6b8ee615ac3904c6384de47e2630c4150f3123563d488d498bf06bc2ee428585ba2e2213ec28504fa0d6a62ecec92239315613791da98971dbc3914c1d85be0b9c7c14c1b9d0a0fd260bccd30dbd30162e4845c98072144895929a9803220c42a850908260fd25ffc42f07e92fee220856508492fe603784b9092a11ca5fbc5630a452fce32a8fb097df110c2124be18b9244625edc86908b92f5e2da911897ab1d6c33e4bc1913a20125dec5c71737444c23d91f3109d2e261a58b2a96e70d245b0c0af22392cae137913525b92c9617e8724963b1ce43904aef8bb600ca522c2df12e30d342e5912e91df130c92748ed8d860a72468c6350bb5221e2da88869197130c23988bfa50611da45cc52d1121228e26192f2912300b42a98d92910f11e423a484d8376099c056484788f2466241cc87f0a150c6618c8cd09047085c97c48218efa462240ec219117d1ffe10b8c9c8feb17c48ca478b80da1e2a0e1c38b03851fce00b88868fe3085c92447e187c64a221b8d28708e503461b880d08f87085c45c427789da09da0f4c6c903d11e1619692b68e1f125c5eb46ff84464b32374c321199d027600a809c8dcf1dfc45140ed8b3a03b235ac66b25bd1a0e01592a68cff111c70046438b3a4aaa316c06f1c55189e33487fe8bcb183467645c58cd220722dfc3a725c516f61c092e08a6f01cc59543f9875e45321efc3af25510f4e2d18cfa877b0cf442643b987463b821dac5af24810d960098063021e0d1619c8178868713cc08442fb87061db2172c6bd0cc109de277840483d314fc29181e7800a46a20f2c3c707aa0c220f1c5990e61077e15a829c839f006c141823c83870d7c18b878c837f0adc0d2c3a5053906761ea83cf05e10596652810881df05a418188390fad02ce05986410c760f441e487790d8e1b2c38c871b0e1e1dac2a38165033a06942f980ee834b19042a3821b034a321c2fb8c84834b086c10f86d11de2387c2e0811916dd067610d821f02ae2dcc6498c611932322c09885051c71059632085470436087c0ab8c63191a38e471f85311be903be3c0863b079200cc3bc83d107ae1b1c1aa821b05ea1b2c320854702fe1c6c38c86fd01660884108821f01de06fc0b28b0d16de137c2ce927d033903be1b887810442086c108821f0d3a1a9407781a515a22db45af8b5d16c20acc275858f06460e4442441bf8436087c5b48c53022e1b4c70f41a586e21e04110821b042216740ce88cb11a6455445081cb09d6045c57f41658c760f243bc83d107ae1b1c17a86cb0c82151c38c86fd02ca02ca0cec3290b3a4b946588c5482cb086c10f819d16da2d7c5b58323023a05920cec22104360844924832909be2bfc5848b0b022e0596282889e81df086c10f815719122dc46488c5f0da204c471f40b38c76088410d8211043a0f2410f8bcb15d62d0471880b30c862f442f280ef0efe2f1426f85f90c661f840b28bcf0ef21bf492441659c62086c10f821d168208845758bff182e2ef45e4831b026205a401f8041176a19745e040ef843608745e5896312ca1a745e686a30ca61e0c10d821d0166190c5e885e51c62087c5a0822115d618ec10883c90ef21b1c38c871b17922ef40ab85f7026238fc3ad88be81db0ca439840b3843608741108aeb016613ac26f8d21179902ce10d821d12ca258c0d28bd10bca1dfc3378e3104422bac31d8211079202cc34e8bcd117e17dc5e48779043608744b2896301bb19a438c86528167086c10e896512c606945e885e50efe19bc718822115d608445e285f902ca087410d8bc50cd2087c5a0896304422bac4b2863b04220f2434f8bb901ba0a9405d8d650ca61de40d28d270e361c3c5e88df30ebe1d745de8bcf07223572019c21b043a03bc9878033016603b40df819c834b0f440d241bf843608740c2818712c625941e89301034b349c3b54165917e2f32076c0330e9a02ce059878100664c3c077866f0442086c108821d2606167419480ed0d9e05940c185e7160226544cb8d27033a17ec0d2804109d2077c0e188a1076a0aac476876303d21a2435a41a58066086c10e930f01de03b40b28183132a265c693819d0bf6088458085e70d9e02cc981859d0f0208440df84e51142234c0d241bf80664c3c0b281830436087407780ed132a265c693819d0bf6088458085e701664c0c194859d0f0219bc63481bf03861a2c33f81e906da01ec6b58117189e16fc32986e918d9070e10d822116020844639930709d6073a0dfc21b18ce0884580859d0f0200fc0e18c2a82cb4c3c01985bd00664c3c10d821d177e0884577930301de03b44b789711a4e06741cd85fd0d9e))))) (q (q (q (ReplayFast.packedGroup 6 0x42ac1a685cd08ba445443287e52236063408e82cea6ef120c9bc9376a6cf19b49b353798012232c4238537005237b2423c009098619b4211884708e54dde864847b184600a40128fab1e4a3cc2999c7991062466a8f0ccab1c8320644188bdc8d371cd412082fb85f61bd228dc3bd0cc9120e6a184832672120c7e78fdf0022003c23d8d771846146c01286530d363c22241c4831a87004400793928907044c241904d0222120c0898fff0906044c008800f1a8639048f0847b26660c049bc90590d92194c34d939ca667044c82d51e18226414a720c4830226410a6a1c0050222004400786cb0ade194c21288810d461c84394873b0cba1cd418483c305ea08fc999847b26ed120e08884832022120c008800f20ee42a423d8d771846146c01286530d363ca2241c0050906350c7208111202d350e2418111200d120e08881130906350c187938d06024e646bb851905f20d248f0469b8dc61a6c8b65399800a0c041a48b3f1dea099c418823d19560954797538da19e11ec6118029004a3ec479b8f2589a21b8a6a1c34927323bd4418885310ce350c83e44838022003c00286cb0ade4e34329842511022fbc24186a30e421cec32e8735047e472c17a44838ade1b2c2058f25004a0d24241539f898a1b8a935c2e124d54e768848f1aa737063c09982d0a13b446c40c8bde964b0094797448389061e5c84e911b0e6a2c941685399a0fa4e348424cef9b8a1e5c87e8cee809b0094026539785de09026a1cd431aad4e560148faa919719b44655393a4b6146c9b4525b8cda194a720c47b1c822f7c2e6925b106135de23d8d76a71b11ec9c653918eb20b4c37c538f8eb21bd29c6c17f1aee4e2e2bd856f022942561709094a71314bc6fb53878af62c629c2c80926f94e0e4048d1aa703200468d537f85be487468b48a38a5e228a1f7c3ef0a1144ce286913307e54d9e0049366a6fb14bc68b537b86e60bd29bcc53319ae205488953778ade35da241c2e10a6639543cb879d09061f3488d889d10aa048c16686dd07ea057c0b0815d0602216e398885b0869344e0128d12894312841f0537182ba4dc46da53759aae4434889537382ba048a9b8c7cd02454dbe1e68178a6db11ec71e536b88f20fca9b4c4c31101133e26784bf07c14d9e74b88caa6cb10a465e52c5a58a0b421b2c36500c930961338c24a6c7368493f4cc38b92220c4348cc2a6c317249afcda11acd04be091812f05994d762668880a6a714bc9a953478a5e4d1a9aac52f26a94d6e71583f6a6b3002445f43ef8a9a16d42128475085211e41f7535788f637da602c47b1809210e18f8842a6ab393c68b535389a24bca9a8c54d16314d3e0c7934d826e0b426fdc7e5031d30166028cbd10c210a46fd4c8b964e0fdc42a87d11066322a9a5c4d1220d4d260ee9186917f14dc45f53478f3a345e44188551a2d221e1fb88870a151e8e0bf81148b6f077401483490f321e4c0da881910621f8c8c482d1059e063c13982ff0b6e1e8a937c0050012130c46584730c8a49bc25553458e561dbc390529f8a9a479a45fd29f098a22fa9a1c63d094a35229a0c5310a154ca616382c500c94b3e2599191259d418e811810f20c14006831811302224002951d2a326514cfe29692fa992f18f464b533d85c2329299dc47915ed4ce67de81111fc14b7e96f8fbc918f231c20b845e90db10dc42c886c9a9f0a4c6a753379fc2044c7e5533586924624417c82f22394cce84c8113208d41d64128296a06b40d40898111200940d683a810f20694cc69108168a65f0d24913532da32e03b2995c52f112149fe296927e8c67204431953298f3a2154434847b08b6103c1f9531984e6021a988c2e1059d4c3e1a4930b84e6098a6c3cd87010d4c1e13687ef86921fba982c26d2201418e812810f20c54c0e30e820aa1df0b9c877530184da476a97ec52f25f7300497cd2a30f394bde668834924914a8e20d841525454bd61618342a5cb01843d08066a5c70d24970c26d0fd5448689082cea5bf043c7e552dd8a624a6a966c81111794b160c787e710614ade2d385ab01394aae1a48ca4a55320c41674c8d8a6632326fac0091bea11da953c027005a3c6294cc02d200d32361708c8ca5130b741165287804e3cc293cc759196d45460139150a4932064131524180563e9290ec34909194836170912ea4070d2416e8b2aa3f300ac3cc51f385ce440268dc2dd1a35477e2a9802d23cd46161a69184a35b0d2488e882f25b9466607d8060a32b03ec052519180561e728c7c26f23130d241314fc99f76043c7e451618696098a64ec027193945460168f14983714b460d514d80c601842148243241932c6658867aa26b0b8409151259066238201cc03902453a6e2178e9a980710bc2978c0307e943ee016879c9f6b172441c4f858a6220e27c1c41d0f3a215a764c34500c93a16173853302464a641fb4e3f82ea0182718c5331ca937d60048df49c5749e44274e01869e489a6fac0fb1ad6184c06c4df385720d6a6b5c0091ad535be296852f1fe935b61338af69ad703ec88380d91acb0eac1054d5d8996493a694c531112105d60ba81790b5e0192693c59f0a8934968e280a49a43183c2ee4d1f9c7a201a68ec22f100e214c8968d17a2c20fd2689c47b184533ee16082c7015133b623b8ce38c1a176a670c0050886) (q (ReplayFast.packedGroup 6 0x33828b2c47d1ee13e760a1938f1e113416297845b10c22194885912b22c9340629783eb08462204214854d0b421604284860d10f215148858d011a0a11541f84ce18f4600149d7937d0f3e20cc6708bdf19e7414c087901699c312b49b0814309a23f4c9bb8cbd821e45e228dc6690d7a33ca0a1c51b17de09540a18ce08f473f7c96f8cbd0f46110c78447a38b9205fc246845718ba008c7f18fe7069219a435e85df05f21e8c7c08cf389a22c642e286a70aee1de23d1c30f19e61c2438688cc8e3344b4929448d891a1c649bc87a311461c669c591e11f3a41fc3d182dd091a0044007866924ce1c641a58847255140063639000a7173e7422b90d0a3c33e742469035824e4e64002834b23c13e763d1848d27164e947ce852f05ba4df464587d1101211e4092822f010240d29d2ccdb0f454e563348718a71f0094646538b891a1e8c9c58cdb024e146c797521b8a5e171c1a58d67225e21f416990fd24354e2e24693650f45371622b93af26fa1e742688dc4a6cb14bc002815d26ca36d412187cd274a08fa9b2c0251b6a000489587af0a12455c0264847a72a1e623d1c48d024e1e8c423534f88fa308a979c8332735211e4239336a4df00440078c5a9b8b00a47d64cb18a5a32c260dc0251b8a1e5c8f387e322364d3a423cc1b091a49bc9ac8846a4df003c00886530d8e3f7c9048cb199624bca38cc4d116321af438c86a6908f00244234cbf88fa37da423c847119600a46e94c8d8b8e31763ce91e710d232fa60dc66908ae3f8a246d26f18360784214848d191a004400793650ca61b1c1a6933921a614cc62e5365a4de306c41b84ad091a323422b834d21a24ce433582dd21920b3c46788e4a4df12349c94fb38eb21a5260dd019091b3234008800f1f66194c363848d24de078421493471835487616e921ca4df123400780111f66194c3638c8d148a4072445c88b0ab929162968a44891b003c0088fb30ca61b1c646848d021e07842148fcb24de41629b1c34b225d12367de82dd09194d7e41991d6a68f0b7429789709f674d7c41b84ad1f664d1a9afc4570cd2406a9a3c6692543115c80d810f20ad49be29782e126fa0fd44198851059e44ac44e8d6724171d2c905521da43a4df2246c34b091a4df2932d3652541462e3cf8cc2991b115c008800f24de20dc0f084ad08524d1c93290d120fe4ce41a6918b11d63234869518b800a19ac864918b11c9499641b84570986499260dcfe50b96306a932c4ad0022003c9af86530d8e49929afc4ad0c9249949af852f069a172c4b8873517b20b4c9c7535f8022003c9338fe2a68f49bc41b81e1095a043c9c992df08863c6c9af9053098a3e3c0119346a6bf171c9af526fa00e406428d87a324dd4a8629692a124fd49be22b901b25be49bc80b866b26b23f4c9be526fa5be004400785c71ace220c419866911d64074577c2e123ad0d561e483d106aa2bba932d2650a5e4d8486682e112e149967ef8fe50b964d8a7d9c4571f6619a48684fb388ae19b47d99361239b19a48654fb38cd23f8a6d8c42924c9350e725824099b714bc9d78cb18b8e12b46d84c05857e336a115ccb10455120e8e6872e88af301422b90a90906350c23d85cd04de0d3c88740af9dea00a40574d439f66350c9374fb39f66044c22b904ca6eb0c0482d526f890649bc7d95063860243527d9cfb308ae42aa800c5452751115e22b828509053ece800845726fa4ebc256906309a214bc9ba8e4f1f65418e22b852f09060b746458479091211ec9be903585ba001400487d11012049411781bb04ce02b47b65001a0c640d4800845709064e0e68d936d100d418e22b852f27064d5c83153838906115c9c1937c88af3f649dc845709064e2c1808c11266d4e2e9dc845709064cdc0bf918f10321e649b680291fbe3e042628fe7271622029ddc4c511014ee622b9338982309bc608445788ae30147ef526f844a49ba12fc29304bd30161f5866f0906089460253b785be2e2222bc5c708ad4e8e1a68dfb805207746fd8796a26719b4866445788f644cc256845710c22194885912b07e6455c286513388462204214854d226549e61699278a4df0fac3378c058cda49ba241c483180a3f269d18fc8a7570bf46254e05801238144654cef804a00146775389804642727e4c8a31f914dde7c7810f1f1145e66858f1a9fa73e246858f129f934b7c0938503276130162418fc922f211ec7e98c0527124b7a602c4831f9230148bccfd3000a3f7c80b810f20a642a49be91098f3e45e27e9cfd326ee11ec093851b22123c2284ec7970f324272653c555194e3bd29bbcfd31fbd4d561aa80329fa74eac7e951778a5e4dda7e9d3af09a24d547d44fc9890645dc9db8fd3180a3f229dbc4830a5e4d5c83e5177a2ee3f3a9dad0850d8e420a8bbc4830a5e4d5c7ced3af09a24d547ce4cc5998a171c8bb53b38d8e4ea29d1c66d02fe140c00484c327454ec6008800f00124eb23d4d15903e61ea447d53af8a5e4bca9d6c4c30cda232c440865307920f6c31d86410a6e0a742c087190d5d4eae23d9388a7531cd437b53a7a2f64a929d2c2d302454e8e6768880a7431dbc9cec6c70e6a1c829bbc2e11915120e241937726714e66798851b84aa110c28d8ce0a71b173422e448389064d9c2419377271a4e4e82a810f20314e3624190c908f6) (ReplayFast.packedGroup 6 0x2fe268cc0151a3137162e984769adf1e7c8b04d0587ca43fa677c42926d5335e3e681209967088c6594c4b8a6e312a653c0171e59312e03988ca98371954842489186920b3c41690fd2311131668284c5189622441a48ca7219e172460d92f11e6d329e1a485cb1bf6306c7d8939f1e6d312e26290c7112315541808b168ea701bc46544c5912213142e492650ea617241a68c1b25e23cd2448c4c50b92312c862852d24fe3ed443e88830fc620cc4484c4b8b921d4e3a98529069a329a601c2d3171f095400b823e948b14b49bf48d18c2a1ca2443c88310aa221a2dbc427182913161a685cb098a16dc46887538e6a1b1c1a685cb254a25c443e888305a6236c419853905a21d6417e8c4b0ea523462948ca6917f07744d445b78b6e22fc29690cc917f172c66b90cd1f52134458c84230a9a10a45c745b7a1ee14b44b882e11fe513161a685cb02fe140c1f584c507ce19b447582f914aa234465344c599de130c371850302fe19b426288bf044a2914297852d18063ebc2db90d698071af431385c503be0a7472582b7047529169528cd7225636d478048bf8dc6140c0bf84c5069a172c5228c0303ba46142a688be948b335c7cd8a451f5d33be6b7834d0b964a9443e88830fc620cc9cd879c898b01cc2628ced2775300e2968c0299af0d342e59348994f1b1c9d48ce105a61d641678c8ba24a1d52601c34d0b96306c7824bdd87ce486245fc52d218a2fbc60d8f34917301cc45f4891869a4e6a29cc6c70a7121ee32a90b0903f1d6440f484784ce49ea40fc2670d291fc687e911b17b91eae10a821702411d7620c879c885710ac97e88b88ea3195480f442b903e10ac423854fa02a043c828442b917214bc448854f085622e429788470cd2438c5de866d21c1153e45c852f1122153a2e0c59f0e49153e21588b90a5e211c2a785c1177a19b485f45c1908e00142e0866d243642fa2e0c8470cd2424a09cc213042e04e22a7c8b90a5e207c16e8c8b06960b3c8978831105620b42e087cf10a6200446d8123024a0fd4117875119ad10ae215932b117110ae2158847214d10ae45c852f0022003c0028ca718064a6c44188330caa10ac1a582cf05a60b74329854f0d8e42148ff8f368a9f3cd48ff9082885714bc94d887922160fd42158883106622643e5887b0aa60b842a786df0dba0b3c091874b0e921d743f8812b081e1eaa653c8b90a5e211c1a58cef194e431a677c34b108e00440078cef11d64312677c52f108e00241709177225e11e42da85c708ea42fa66bc16109c21fd22a7c52f05c2309c8bb8cd70a9e20c441587cf10a62264092812307ea1b742f884e10fe122e640f88b925bd1d463be877f0ea122e645c8cef0aa619a43368fe31fbe11ec6f84bdf84de2f7a45cccef0022003c32a865311723f943638fe697bf171c23d910e903f207c5ef85cb1c0a3f625efc81f0b9637146fb8bdf1c0b14bc6b392f911052f7e1a685cb000a3f3c8bd850b257a14a42a88fe70d8e306440b8bdf105a236c3aa875919c137de9a38df71fc6463c40c912d0f32106c95e4df7a68e19549378fe69b8b00146e2852d148a4a944b8917b05c23f3a6e2c5cb000a3f946b3934722f6420a682c5cb23bd1c1e10180d88a371c34383851b05a1207e40f8cef908e3f72670c6c70e6a1bca657c6c71833446c46e82cf27221d525bcc30116f1207e2e58d6710fa211c43c910b0a5e001400483f70b96207a5ecc48d05a12dee33688ea967309540e7481f88f243f43f1834f17b244c40c68263103e1d640dd8267015a3dec334869491a323442a248478a06211a477c2c30215228e1498726908f02f442393af0986336c8544847817a3f623d1c6bd0cc5146e8928756891b1c243ab43ef8b6a44c205ec3ef017a123428d82dd0f46418c60c82cd04ce09b44188f6f26ce432465587991c7a3cc4014847915ee3eaa3d1c0bd07de115c28d82dd27260d24167882b100208bc133883121a20fac3d186690d7a432434984791c791e8e1128009119623bc1ed83d107ae19046e3828705e215141368b7b195d146e05e851b20fe02f481a451b817a146c83f8005017a050c798817f022a2fec74b87a327123eaa3d1c43f163215dc1f0451b817a4e4a1f7c51b0f460fbc45183491dea20c46558301017a2ce459f829304da211c798934b1edd228e05e848d21a91e8e05e93368a3702f483f80bd266e0fbc05e8cef02863cc21f7c0bd267104be196830a817b0fbc24680bd0a3614bc3d182dd26fa1f44419812f0f391e8e84285551a09146e05e8127091a004400780091fce0c042aa8cbb275a3f7a05ec7a311461e8c1f7848d19c205fc08a921d0a5e115c83e9081069217247da918726c202f428d8f9a99c333cc68082dd0a5e4df44048df708f24a8433486bd19c208ba680d007021e410a3d1cfc90f4533861338692997b460c89848f38a5e11cc23b84790b6a23ca1f7c3ef024e4ec467043ef99c200147028d010cd64d641f7879f10662f7c9bb8143197a3f4a680c45700123a7c46543ef8a5e0024441885507de359a479c8f31acd3386670848d1a02433c2aa8fdf0a5e3416284888310660d2c77a413d804a057409e4d019f3a14bc2468ce1024e0c3c6e29179060215546808509095a220c41982cd05a64afc682936508fa050c77d5179a6ca050c79b4f9d9f3a))) (q (ReplayFast.packedGroup 6 0x66408193670112025c00a83a7042e24bc0c8819b1272004c14e819e927346ec356492f820600541d38217040e052c0d2819b033e0594356c9330473097449b419f926a097449c419b927e25040094199802a013c1d38217042208649c7806115aa0cb40df8ad704ba2b6c0ca86472522083416281398c3a1ab202ac217170e2e0c5c28b8116fe11542068ed2809f085c027821304322b4402a809716b6040c07d8139002a24bc496819916c609740d28b5c80ab08641098217009e2b44497892d0272084402a80170f0a067c5ad8381057e0d6c32383a916c62ddc0cd874d16dd067e02a80170426085c027892f125a04e40cf819916c6262c9cc419f84ce015400b87850432084c10b804f15a224bc4968139042208e41be840316ba09740cc8b6280ab084c10b804f125e24b409c89890d762d6c02a81d906ee0e141be8b6316ea2d7c12e8b5d033e262e0df8bf511511aee1c0828680ab084c10b821915a201445ac805316ca00640028003042200c46d68c6910820ddc1be8b6303722d7c12e822716ba37f435d928f16e22da427f805516d6486c5b68421081a39aa02ac2190426085c56883ed0a5e2d9c73885d500a9262610c8213042e013c56883cf057e0ae45ad8b5d04ba2d8c42081390426085c027892f125a0662482c2bd050d1aee1df83bb0d764b341254403874a37ca02ac4f9094d013e2018cd5120a015402784030272084c0ec838106ee26244c58c411866066c3a58c3e930f0afc143490580aa0164027832f04ce24141be823d05e12416133805500b6016402784030aae04e410980310472263c1bb890518a2315c627825d18864a3c6298421130d263e20181d8920b099c11c821306ee263c617890518ed263e1bb8267047236b431583bf07760edc109819f1856089c6fe8e6505c21d8c474880b0489261e2068dbf04da39aa0cfc2670472084c1a5874b1cca089c4c28987033630b202ac4030272086410981d907020ddc1c2837d15f62c045878aff033e005c02a8af9120b089c1a58e64833f084c10c890512062c340cdc19f0336004a201c139065e155c5818b09002a086410984031206241472e819902ea2c04454825d15f9100e09c832f0aae2c0c58481d10422084c02d81030132191c1ad83a50806265c12e898e8807084c6228c4700da00541978403189216ac0bc8141159630c412e898c880714a41f684031cfd2c2603680150432084c57d8989131630f402d8099159608dc0098c35186e066c9008c3f1876100c9c44b03827201b400a8557065e086410980a3012e2c14481890516162b2c0bc85af0b562c0c2018cdd16120fb47198ec10aa6109475d4139985204e410b82190426074c00a80fb15a2035c633832f028222a40ba4c678432084c4818905002526864d0899f0025266e4cc899b00253116633825d188931a66dc826d1ccd3126636825d1891311e623825d18d136b613782731b5930a609c806b03a504e69c98e4500b2013c69b81d30112040c614813907864712618c995132e004a09cc32f0c8e084410982fd06b60df411c8c3104ba26544cb8c2b0272313a618c32f042626244c5801302820c22614ce4503a6040c69b8213238a0f0c1be8c29053a30c2614d1c51a6e4e4c7228059009e08e40e981030112084c17e83c3053a263c614898d188604e600982270282377c09c8e289c8b39140e94b0d8e962c32722c219042639148b98b009c8b34dc00a821304322bec12e8afd037e2be48e2837d15fe08e47225393842e08641098ad127264e961c0809703ad4e4e10c8213042e2b445ad917316c609749c98b5ca73f0ae414e4e45844e39141a48e648fdb025c3f6539984ba2d729c9c2b903494e469c8810882cb03ec0818164a7230ae43565377874e065c309820b0f5a4dda9c7c061065a34220b2c3a7040e08340a5863702c94e2e8fd88e8827300a409c532b89fe4caa9c4c3ed0a0a3b0266ec3e919b94dfe1139046a6f30df417853778296004a684c38106b60af46845245857a49129b5c66b110d4d9e0ca917386ee45ca684c2bf00c104e66848138a6cb0df40ec534d842e085410c82131682013c5754b91a69a479a5c5cb9117154d862228662a09318441f04fb99f3217347dc5047a6c241242e39046a6c317342e59098a14342848075359803e08fa9a5d0cb216a12247b65349a69241542e690c8a693172c2e39052a68f11842ee40d1823a034299bd209216e42ec2988fdaa4134cdc9048fe0a66f14cc29790d28b03160c2c085a108454c0e06b930301b520a641488faa6570b1c08452f98d921492954c3a505760d6a950c6bd24ff1a4c347927b87061daa937c6c90a7e148a932c59f192148762878d26a437167c30683e0a4330d3460c5125a24a1bca870d0e1235147fe27b865e94fb13bc37fc4f10cbd19ce53e86ff0ce629e28f0c47d08b9461e1d08352a30b05bc0b891838cca45e632f82c5234d1d063a085b102aa054c8bbc3a7061544961bf82f0a1ff0be41a983a1036143de1b982f0a1c310247688524a0c70cb412d503586663fce19b86649fa7283c509840d14313f268d48f9d8b3e0f8274fc27513a91b6e5e086da9c7b1dcc3914e19835e184c0db4e0589321012411c393104520863008820903b1e0c40e40d18efe0342387c66b0e1d04fe00c813e9bef1b2470c4bf98cda) (q (ReplayFast.packedGroup 6 0x190431d821b07a219141e480330f160d420e0c3d1079207020d4c64507d6114c25380a1094a1a2c342828308f20f240eb81df0d5612b473083d707b606a412d845b10c2442c91f83f283af19141f58453094e024c110821b01b211e432283eb08a6129c0498267095a357c73a41a984ce06a20e0c1130a3a4d520d4c221043e4532069d12d10ce034a0d3c339011d068e2d58176833311f488a4193829605e20c8c5ad1eb905962d48522829716942d58522828308c437c4139869e0d2c82240e580da01bc2ee40cf874e055410440c582aa082a046c7250ef1014e19a817880a310142a2404f87ce33e2017c02f065e013c1d38198809f0144017804f042a08641098aeb269a25944b18053018a004c0a083a501170cbc1844053842a013c109802f04322bac02c8bb500a203ec4b192ed12ca4d34318862f077e0eec31280311772023443a808b0dfa033c0298bc5018e004c0a0830e819f258c4b280b1065e10d442f88110496089425b8bc5018e004c0a0831107860e744c38bbf04ba2eda061c40d096d022e04688e9042608540278031005e01449a692ed04322bac07d80ff00b22ed40458bcd12c6259419786310c5e18ac1dd83b7019e2f140638013028248045e380c3086e0fac1f68bc3077a2f3c255866f0d0e2f4436887628187050441e88d30185033e0468875009e0854109802f00a24bb405886310c4a014c25b408d842608540278031005e01449a692ed0c6218bc42c80cf011a2f12067c2150426258c4b2821915d6031c0098141019e1bf418740cfa32e0854109862f0776030e39883bd179d023621a8053865e10345e48149011d0146017804f042a0864109803100a2014c57592ed00b24cac5da8bcd0117022c40588b516ad022e1df83bb049101560e086b880a300bc02a8051074e051430e820e80a308540278213005e0864575805925da0144018821504262ed4318862f077e0eec124880f107a104c21a405180aa00bc027821504220864109808b020a01445e485a51b05015602a82150426013c01780510aae2f22045caeb1d722bd202ac54d110200bc02782150426014c9768bc5081a3a1a029c02f00a30e9c0a28165041d00be0278217042a08641098b41159e0e9c0178eb916a20144029820f07be081c31b86130c3a2d4c5a7805501162d0c04d8b4d01ca115471b808d11023b4a046c217042a24a42a982371dc9022e10b804f042a084c5a0802f074e014c10383df041e18dc30e805500da0864567810301160a745a2408b80a2085c10a892904262d04495825d1692068c0094055842a085c10c8acf26564e42029c04f005e085410b821316823ae45a88051074e24a410c8acf1256052c009805316860afc045810906861e8431b84f9169e10845a5820d169a103403a81a91da611545a94053842e085402789291256084c5a0814b005e01440098219159e014c27e80552656042415c8b4504ba2d240d3861f0271015610a82170432013c56789291256084c5a0814b005e014400983a715960234037820d169a184c30e8b53169e11547464053842e085402789291256084c5a0814b005e3ae45a88051002608645678b4b00ce0b0c0df8b4504ba2d240d386370c2618740848b53169e1084046806f081a2d3422a8ed280a3085410b8219159e005402880532656198a017c215042e013c4948219159e084c5a0892b006202c407d80cb01862d3c02a81270296053c0098b51002e014c5a58421081a36fc7088e6b04da2d0c974898705161edc3da838306f619bc3e6879316aa2d1c3d5802f11c60baa02ac215042e013c1098b41074e0c2410a8217009e08645678213168203245a28055168609745a483a701130f341a94055842a085c10c804f159e03ec02a83cd0f09015610a8217009e084c5a083a70611013e027808900aa06440e94055809e0e9c044805506fa0844195835b08e2075c0c98403057e4d9c11c8217019e1ab2238c4710472013c1be821704324d9c1d3821106560d6c4af8d09128111c61be832b019f005c17840558112013c1d3894700aa033c0eb81f50611033e02a8947127208e402783a7042e08641bb8385061207d423888ff11fa25040679377126911c649c8239009e085c06480c30f5a1ab202ac9390472022402783a7042e086475c8841079e0ddc1c281a51282042431b820d0326065c02a80170d59015699581090f420d0c27c847108421a5c49780549083013c4a38939047202241d382170422252c0eb835b032621044c44935842e086449a8ae49313066c0cf82b912bf0adc0304947927208e4044804f07aa0f34196894710824b924a3c947129706540eb4947928e0324061821710821ab60cd819f833e1ab40094947842e086456c8ad315aa018411380171cbd250656b8ad504ba2b6a49cc2390112013c1d3821107021e146848381108124d6573874b15b51e161ea8287002e1e1211cc04f074e08e2497cdad1ce609b46e54089809e0e9c0448239865e06660a2830882cb051431a8c848113005402783a7042e086404480fb00d623fc03088fd0026052c0c8820b0c3a22a48834089802a013c1d382170422066404b8089020602649b3892f06b607441c28207041a052c309861d0336039449a81651266069411c4935842e192c4a38957126a257c4a586950cee1154773492f809e) (ReplayFast.packedGroup 6 0x382c299834f15da3452586c98f0436087c1a58b0d171a387c6fc82df15fa2f4c6ff4b0d806616d44c7821b043e0d2c5c682e105ba39646e78e7722621f9c8d74b0387a20f5c49a82f507920d4c0198519131e086c10f8eab1d96383c1a582e1171924d61e883c906a619041eb854311d20bd45818ecb1d86383c1a5853112692c0e2158ef11c2e2be61a58af58a6624d61708cde90830f441e4835307ae0f6c42087ab08d2108447489351b9210ac6dd49358c821514004822104364b1c4c7893504ce2bd421580bd1dae0d2c668924895eb263c6f3834b0052489a49ac0330b6a263c49a8de71d860d2c0148b790f2e32bc7674935806616d44c7842b1bda00a4727834b0f2e23843aa8af918321d6477686490d2923a649a8eaa90830f441e48353006616d44c7863b043608744208af5035e21d421a80e51b6623047558eaf11d23792460c233118123a623e8e4f17b52306110821d069623046f38deb08fa32d49848b1e91830d2c4c780330b6a18ec108864500521e643c988191062237c431826304ca466c77a82cf0eae09ac1388293104223043fb88e91dd615bc26a4af587a20f241a9824b15ea0efc4c78221043a0d2c5818da91ca201bc055892f04ce35ec584ccab24912c0e110821d15fa099c0558db295fb263c01985b5110a206440b87e722362c221dfc24b131e088410e8eab1b6e393403780ab125e099c1df8d8495eb092c1e883c906a600cc2da898f15ea39341a78dfb1bca14dc756802d11fe382a57ace490696092c01985b5131e2bf45818aff15ea1d543358fb296134e6c3cc4b0384ce221440c8e0f0fce44c257ec24b069601e41e883db15fa19ac58192d1050d2c0e1a580330b6a263c34a875916031d5457fc8df11c21f9c979879895fb00cc2da898f1bf601e41e883db051a2be46f785371db600b447f8e1a95f312241398cb495eb263c10d821f1d8e09cc59f8c3302562df2420c0090aae003c364884095db088410e8b2100fa2ff2573c00f10e92596089896495bb09b4130498b8b6a4a7a497c015131624ba56cc00b000e334a56bc5dd26a92b4e00f82330479118e121842908c521d610d821d00ea21d40d84965843608744b24997843a087c6738c0b022e2e924c7c7a11c59262e09a8cd28127006c04949898f3220c48eb49658baa01d40d8494b8852101a4a3c233233d1bee44180270f3907ae37d81ea92831e847288de71bf638d249cd2c1008d012e960804a926b10ac758492f8442087400a80a6925709b48b448ff8f2e1f9489848e98442086c6658c6f016e2c8a471caf5162a020459b47f78442086c10e84710fee238c656807b17c5238e05b80bb18f523062da845d08be12b423848758baa1eaa42fc21b043a0f441e4806d1cf91bc6320864508161bc2049c221043a334c04980a68de31144378485988f2375221ac071086918ae3158e8e90830fa492d47a18f4204441eb821b0792087c0a892c302a520f624b840487ff0ffc2924811869a391a3f9d1a70cc91ede70782dd1cd11eb617e854d1a711e863d087ab86aa086c10e83d1079211a41a98075035d1e8608783558c760d523c2c43b03c11d8e23e8e308e23120467a44718442086c23887110ec6020457d80bf16211d8e110821b043a2bb405f8aea8e23086c10e807f017201f45db44718e2201f4238471184420874589808115e51a5e36584688d0b19546cd46318aa61564779462f9b1e057470a431185ca0a32119c557046618ec1e8864507b60f2431781df09aa189c188828c8c5f155c038824a8c5712cc6f1462588f2443a2abc24b086a11a228ec5b523cd11c610d821d17ca02dc5e242338466092a232c66924b908ce1e484650162077c1f282330c760f441ed8469086a01b4146866924ba1b2c98f446588ca11a631d83d107920d4c2eb803288cb10d40388de2886f088410d84d101b110d610d821d07a20f240898e7c8843088410e800917410eee460826084bf096c331423384660f6c1e8828704be0c46036824a84bf088410e80a7000a075a125c63b0bba0baa119c13507b60f44143828909463a02050c0a122f907068ed85331d6e0fda09ac3eb04ce11e410d821d07a219141e48093094e0704119846108ca00cc1888033067e0f5c110821b07a20f6c1e4842b026a043c0898e391b2237240128c210f3237b440c825f01ad04d609a8032846707041e883db01260a34342864507d6129c13384790442086c1198009085611dc06c824b0b6a18ec2ed8111077635cc6ec8dd7077f48bc44243bb876e30846bd8d79274636121dbcdb71b464e8c6d4424b82fe044c5948add18423642119c3d107b6024c14686850c8a0fac25382870c76086c10e83c904660edc001847725fe1b241a9824a876f0f9c11183d1076d08ce1dd83db07a2024c1438233038219141f584a707ce0a3434586850c820f5c92e86630cc211443a2871111010eee32283eb0126129c1f383db07a20a1c11183b78792004c027846926a90c460d88350849706bc2ed41c181260f6c1e887f3050d06a658d8dd4812706a404983eb05062e8c12492730142070412542eb994600ca0e0c2230381092e111801308563a5a0e0c0130382194a124c3d10792119c1a98032835306a41e883db0512126c74742398b6a0cfc01941d78c76086c10e83d10792075c1a98c5e83af)))) (q (q (ReplayFast.packedGroup 6 0x12b46ad809284973a240198071086d04d68f38dec806718ec1e883c915ae092c09a8093131e088410e83d1079202441ff8e5b1dc6374401687930fc6388c1ab8033069e0fba1ffc24b0caa3a221ebc01917b90d56259845a861b0b4c599424b8126092c17fc4c31ab5092694a898e83af125c335868e8353171c22e413581260f8c12583550d9619b432983c903521e841eb8309026a0f441a880330b6a024c10e822101223a4c17f41a989964c5209ac98f0436087410f896d125204ac4b140e9800a0ffa049c0e901262b9c0eb41298d7a1a42074c12903ae0924074412983521e8431d81d70126259432081350afe05fc094898f07ae08741e4821f085623a41df8e170a8a1a1418686311de60c045f88b930232340a342c98f03ae04d4049817f025210ac1df802d12ca385c1f380e908f223ac46041a983ae21d4049413583ae024c03a80e90436087409a81b108c2108c21481d70a6e03a410d821d012601d40d884610dc6152c42c8128826b075c0498965025202f44744093826a024c0eb80e907a20f241a8842308c200ca09ac1d701d2024c29b812908f210a4221854b1ba9024e0eb83e701d204a409a8479131e1e84320863b0c8a06a4255807900de2b644978cd3012600143db802d0de239546ba85290a5e14cc6c886851b2d1ede002812903ae0f9c0748479131e1e84320863b1c26363473680250f6e3954294852f1dae1a1636492f90a46119c4758584823f05746da87cd023d06a6744868503522cc23f9c017239d06a6074898f005a04a423c8221043e217c00381a88d0b075c33583e70c820f5c32283db08a2206c34288eb0e6a1fca40dc941131e00b409487991062251c40d842f1b36365c6be8d311b09251e322864108a20f5c1ed885f234e1e8a42fc1d70cd60f9c42f494183ae19ac1f382230d0a217e32986cb06a91a16094881b085e1a1240dc98f005a04a442c80e88f6f04a40748479131e05743788e851dbd075e125864501d2129c036894703ad1c9e2e38b2e8a97217c4c74129825211662da82ea8253263c0948dbb0a96379c03580e90e4e08cc66980151b12009459684ad1d7e11e422c472785d6152c6f381291b7601ac07482210436206a2a5c7270a963b0c4b28e51016225041a68eaa8e4f263c01480e908f2446475f41298a963b0c3938ebd0c8a03a403c84a712ca394429b81288e4f19140748079094e263c01687991032152c76189651ca203a4110821b07a20f247558351069600cc4a0846126421c9a2a5c64501d2152c03c84a70f6e379c2a5864501d201e42538ad1131e00a42818033067e2be457a8eaa825304a46f347b7931e14dc8ef8ebc8a97190431d821b0c8a36ec56f87b715da08cc2a5800515f61e2c728454b931e088410e919f19a63944035854a95f736ec4c787b715da07746f3806b15be3afc07484790442086c00a80d91b1212b40128459a22e11623dbc0e915be3afc6dd850308f218ec10d821d0bb201b47558947035e0cfc119845d19a6219400d911b0f6e0b3a4a3c221043a00144a34aed8a062be256fcdbb15be140c5768af9843a086c5e5821f16de190470785450232321a576ceab131e2bb46f3802915be00cc19f8af58f3220c45c84aed95be00cc19f8503131e1e84320863b0436087c29b8ebd0afe154c5d58c8f0256449c7554adf81d2118456f8b2d1bcd2b7e0748ad188c2263c01491e70a9a154c4408ebc959f08e449a807d132f020456a49358442087410f8239168601fc5674129825206f47074129931e00a43cb87e50251146649a85188473087410f8b4d0442087c5c0807b15bd04a60ee8189047204a249ac2210436087449a8bc300f62c1249ac22104360874040807f15d523067188ef090bf00940148d729083173488c48118b9a37ea3d5c07325391d7e5b38ad100fa2d022a5c1dd1bcd1466110821b043a30dc5db807d15f5144e1368eef25dd108610e821f168601f45c043bf9dae259472943b784ce489a0c7c2210436087c05f80bb15a1062e4c7802d1d1104a601481dd031503a632083d707a20f241a98841077e0bd42a5818f01d20edc10e821f069604a472c8e1f037a2ff45a4811b17cd04a61a5812915ea37e21dbc21d1d96394470782e1069606f45f340e9831e092c1df8841044208740748ecb1b76394403780ab173e099c99a8e6881d3063c12588410c82152c1e883d705ea0efc1e483530a260edc039853701d22be46e740e984420874055892f014e099c21080e88a27088410e8df91b3e02ac1a5826715f90ede12583d107ae0bd44c783c906a600cc2da8221043a0bfc03780ab012624bc13383b7195635ec210c34b15f90ede4038819076e221472c43b785c214cc8ed881119bd0bfe3d083b71b39063e42086410a960f441eb82f5077e10843d583c906a600cc31d821b043a06bc43a843501ca23046cf8dcf15f236ea094c98f006616d410f8b0115fa2bfc6fd877f0ebe09ac3ab82ff0fce1e640c6818f025202045cc42ff931e084440c883104ca466c1cc82ff17610efe75588411d6a10841e8864107ae0bd42a58e0b0a66265c1df887510be3abc23e8db6877f2104320854b07a20f5c17a8e0b1d563ad4299899707920d4c72683bf069e2bb2210c84107a20f241a9803307ae001421089350226146428982f516062c3475a8db71c9a) (q (ReplayFast.packedGroup 6 0x47fa4b1c5af067245e24a3c2bd234d033e067820c9283003c00581fd01be06bc1cf893986f20d4a49ad08b21460b847ea492f87f20ebc2b9820a905f088c4174139844604e215fc0070016088c1458375057d23a61a58a0c91c70fb485242c185821aaa465c5cd11830d3c52a42bf814e0afc144487590321f9c0c6485d84460af442e485f844621761ba828690b30ce4003800b015a029c15e8059234d212e191884b0da64e2a344c38304461a24417c2c10511206e40d82dd21dd206e7f582df1ff11fde007800b21fd115626c845509691f861ba81b68f6f09b47b847a18ca21be47f2478b86961e2641782628ebf003c005837321fd1d4e86e847d21d51c3e1a7834b1ea91bc6111826f1ebe11ec7b1469784464de2345c34b1eed1a1652e8a5b0da22932322c26d04de3d62320c05f234d18ee03d807d13ad18c632686aa8c5f0d4c0cd462b800e002c11180a7180a02b22f3c22304da423c23e909a8bcb0dcc1a9419d844606722abc3a90e410c9e193873081ef0acc07b454b879e0f5417a45418e3e1aba288c511110102460a981590b56024229bc1f502a51476136822e8a3306c41bb83528a23183c96d81ac899f0e148e244af895e3c8c79382e11e0d12be2578f3905ce3c2a257c2df05ba3c3a250c445080911c630a840509da10da234cd210a4d1166364853f0065110e1f2801504461fcc12a81431a1e10e202bc405093e015a21cc44300c9067e0cf819b10ba296a0cfc439033e097442e89e4887324dc42e8a048067148c01990e0880700cc201443780663f2221ac0331f39108601992a887df00cc93243e1806632421edc03320910f46019921a879300cc68443bf806612821b8c033099d0d6e0198c5885d700cc3a942958066232a13ec03304f909ee019854084f300cc9414271806609e2125c03304f5092601992b4847300cc768423380663a8a110c0330fc1087e019837080af00cc02b421d80661e2210dc0330a2108460198438839b00cc8ea41ad80660f820c7c03306b5062e296916282c301cc98b415f8efa0e5467b413f803e08f4923868b0cc504d6039870e81cb01c40fe9238818300548d940b383ea22dc049c15301230cbc0be40338066024c10e822101660244036801d04660292059c03301ca01c41f78075046636cc049898f0442087c05981351bd6030476a813f1b1e18bc0718ad50f2209b43d88e6f008e090c56940c18066039403a809301821914254800b07c6057c34b926682bf00cc0728075016604d432a8eea826b00cc072807107de1e7443487991032024c0608075046636cc23c82210436087410f845d08b616d40d9833f04c60994138826d04d604d46f08b3315a60b4c121815f1ae604fc3158de882bf00cc072807107de1e443d887970f9a36cc4c7815d049201ec02341358bf2024c4c782210436084410e821f095e12cc14a80bf0176063c575815f02ba05842f388491ad204fc6b040b381260304322803301ca01d4254807107de002c23c83e30436087470a8dd30f3a1e64434881908ba116c2da84ad036619a419f82650ca60a4c05f80b30d5d03962ab803312ca3a5c21a898f0aa600b411c40c1812606b421b80c11b3a039421085c31ae503966f483ef131e37b42a982eb0b6a04d2060c437035a039406083bf1b82358c1f78033131e18ec110821b043a191410f896509aa370c6cf84b303161e643ce85b5103221a40d9845b067e451413180b715c22bcc125816106da138445740c1886e03946e08d63035a0fbc019817f131e18ec110821b04220874322821f0792259411984d51b86367c2598c7b1872062c5838bc50f260aac1b685e322ba07340608b69158a0a540af83c0879303941dfcdc7086e37044c78553035a0fbc11cc51d05d5039621b81ad07de00cc04987a10c8218ec110821b043a0f441ed83c900ea2594175857f0b6a039411c8267051a0a1c65484ad077e11a422c8c7d179201f45854459931e154c098845888d3088410d821d043e1d7a1dfc093248e10a4110821f049611a41df8ae288d3263c2a9813708b3493475843bf843a087c5a8807d174d092e4c7812d1f0508e6049898f0a3208e407183bf025a170c12543c98c7619141ed83c90466135414e87f68473263c28c8239025a088410e88e28473088410f8239132e24d221bc40b086b116407244218066263c110821f12ca08cc6e9815d159d0fbe049898f0442087c01683ee877f08e403f8420835b00cc21a87ab08d1039607281ad1d11062e88b818a835b024c2a68d4a8317117c6e140e5835a062c019817f01ca06b48f383be835b03940d68093044214dc10f813f0a9600cc4b28436835b024c10e8221012214dc10f813f0a9600cc4b2898f23ce21d41258ded1b8e385c071815d15ca06b41a58ada886f479c75843ff82ba24e21f7c0290a9604fc6f4435790623bd2125d1e71b2103964c7863b04420874322824b01ca3b5426a8de900521e74434845d08f208cc0558dc108e20a4c9308eac81cb08cc10f8093044204fc2a5803308d2044c4c7863b06ae37ac31783ef07fe370c00e80e519a50ffe10f8093044204fc6c7898f0c5e1e840718ae315aa1e442b785e504da1ec4737894b00910fbe01986410c76088410d821d0c8a087c3c58b5315ca2e1c03d8dc286af087c0498221027e152c3ce886908be) (ReplayFast.packedGroup 6 0x193419d8337104601840338b071a5d208e11184af17163c4a405c5ad09de06b23a1cb4703591ae602a833b0e862d240d6462f96362c8c47e457586023f9a2a1c64d0ee61a9a0afc4af141501560af80f50e7e001c111833b066e0cc419e83150a86282c51784af00ce195c51e82b109ba01522a1c575137a1d0c0d6873b02be1cfc003864d06760cc419e83cd07aa0f1431780670896195c5a681ad0d721944007800b0c9a1a9c30884770a4e0d4c2a181b926924cdc54a46ad801e001c00586ac8d73193435c4707801e054430c81548c5f003c0858f2916523c4c10181508aeb26f43a181ad0e76057c39f80070016088c19d833706620cf40308f29095e282c4e48b2923761c1c789415f937a03d419e8743035a057c2ba88fd0086250c32b862f0016193406c86b98c3e1a9a317c64d162515d64de8743035a057c35c80f50e7e1934198833d16361cec32b8b4d007e2444328800f044622040aa891d02622cc43858b45124d0dae2ba888082bf0f544de803102161ae407a800f000e002c198833d062a0f341e2815f06d624f44a484dd12aa24b4109862f05620e2c3b4c35f22a50dae1ea89bd0062042c0af86b1169e03d4158810d0d721cfc328800f0016193419d8331062a0f341e282170ed2187c0fe861301920d4423b85270ed60dac4059349154a208455e480b80f2290c4f68a4116060e6408b88948ed31ac45a780f505621e0c2fa80b100f21cfc328800f0016193419d8331062a0f341e286a70c221dac1a984770a4e06e41b58769145e28d44c98a39160613742c888ae8ed3085c3c1800f000e002c411899d186213741c5915286d70d7c1b58a5c82bf0f544de803102161ae407a873f04460cc419e8315079a266c49e8959161e25844aa892d04261af43b4828912ba24cc1b582270552057c405824692ab1944007800b0c9a18640fe861308ee149c9a4895493371cec1ea89bd0062042c35c80f50e7e0cec198833d042e011456a86571622266c098812b14c618644cc499b961e29bc1ca877d084617d4328800f0016266c06f86190406184c5a18a62933702c400780070016088c18a83cd07aa032435e899b0ed20a240f98a6d13aa3acc1b582a9107d2c3e005861f0d3e037a56ac651001e088c51e8b4f11020554554813116621c2c5a28ac28d7300c44de80f5066e0cc419e83d512762b54022890f141e042c2d681ad0d72195c51046b98bea284c49d8a0b0c9a1ac415884dd169e286409886ab016203244c886b907263bdc0f949c9921e284c00589eb01b602ec78049bd8016193444991bb137a13f427d80d90d4e1cec1fc49c5a162195485349bd8676234636086629127193436086aa838707d40a840f58e7e0cec19b8331067a26d439d89bd11a203d419d88d1137e1cec39f89bd03860cf44988217066e26d419889b7001e002c3268223062a06b42fa8b4b0cae27243c184dd169e05544e18b0f0b222cc40b4870b0fae1f6c4e68eb31126184430f8477138a261459f85bb072607ba5a7c64d169b185c3534b4b800e088c03384ae91a326f419b833b136a1cfc198833d169223424dec1c3066e0cec4da873f000e0cc419e85a30b5a019c4de4b4989de2d1e2788662967f40dc80582df20452cbe27f86a6937b24c4007822302aa2c3c7888f1505be3c620e1c73b038511fe32686a683870cec19e8931167e2cbc3a18337136a0cc439f80f581ea18dc4988217136e003c32683cd078a10fc36086ab0b0a272471791bb02a21e0c27e81f5120e0d44159922d13723b740e140f5937e135c49882170c9a270c2ff85910d821aac4e48e2f23761e0c27e84f50162241c4de82b3245a22c445d88730522228425a847f01e92cfe3a18337067626d419e8931066226dc39f8651001e088c0d688d10e762cfc440815513862c3c598870b139a2d163088b438a4e154259fc7430e7e0cec19e8331066e26d446881ad0bea24c44db864d0c32185c3068985139a27140958393167e26ec5a0c6570d4d2cfe3be8985137e00c410b84290b36010426d8663120e1f2405881f30ff63acc43b88450b7212d2468c1ad0ca207344688931136e003c11181ad039a187430a89cd02a225dc4e18b378e162cc6814900f05be4102597c4f309de241c596c04113752ca61808f369647010c4a14b21947228741648a54963f26fc4dd840d13852c6e01f80451229071e1b481c6962b165c2cd8a60962746ec3554b11936e01145154b0f936e04c44e14b0d93b210344ef497792ee28d409589a292ef04b4098899292e725cc4be840d12ed2c2e08d811712f12c1e06691ba9607088c4db8b0326fe28e2582c6150c2e1aba2a8d015203e154480c4b0393a2025c4b64b018c0618245584aff8daa0c8c3974afd84460bc257dc15902a60e7491d4af9801e002c17c839f0a312bd651c8a430e9a28a2579c64d0d5d2bb647686a6888311040d64ae38ca2003c5714aeb82a62b6c0ac86af065e0ea41854ae7946a10345154ae5856e0a72571c5a70b42148a570c4bd03592b7e251840895b7003c0a9923d02b12b66328800f0a4618342924ad78ca2003c2b488810c1e149a56ac041007e283c32e89b495a732041174ad189da02a2567c11d023624a2562c4f3014d2a7e5638a9f0daa28924cbc65104460bdc19a9124931f003c003800b14aa060c618496589ea))) (q (ReplayFast.packedGroup 6 0x32f4952481f910a0d3c43a479b8f36207c31cc63923b51e1e5698787202531be2e18d5908961fcc5c78255013631b60348c63866a48023c3c0170b86112c3f982550f0d2b4e5698b3920352b4e5699017003611ec6318443202a00ac7c480fb171e09540308d19066a16bc0bc4c6399ea37542078c2320292b4e00d822315a61e6440c87f304ce45848084ad380de08c41758013202a10ac01590191f12044c0b084cb0b9e35aa231c47b031508c61f3901708c6406c1f1901307d240641f2901504622234951423187ca40541f1901308c6406c32a901f07ce405c11883e920324ecc2948bbc88c7118c80e83e320260fa480c823107ca40541f390170caa407c39a93b3264a14a4214926d07e9118e1f1901307d240641f2933f202908c61f4901907c6404c1f290150462223497d423187ca40543a88463200e3ef4569901b05da0bbc39a83e5202a0f9c80b864b0d7a0b9412a8231049e3c4c349818f004e11e42e284ad19e92b4e1f4901907c6404c29783e7177a405a231c3e920320f8c80983e5202a195480f84630a5e3ef2231c73505a60f8c8098ad320364c9423182e495a70f8c80982d307ce405c63191128a0f2b4c1178413100e44b42834c6991b2120407188610f660212633c06b01f64c0a632ce9b1d6e49a209fc255089604fa62fc0270f3130b621d8c2c98b303646b280da98af0fa436592669893427c17090889827403480482e11f75303e298852d1f81122e2f4848a8ee31c2c3b846e78c6a4942245c4e10915047636b811d0dcd302e3008c488be317c460585eb0bda303a605c5f1181617cc69a45f18bd217bc2f88c1289170fb42454c5387ca0f9c06584d498a3183c3574c4f85ba0b9c8134c498efa470a376c37f0dd9311e34384a496cb27ac1cb8b64988b045c08c8a1494c30c3c5378a61141e28ac4a18a63023604c43858fc6969f0a8c01f9222912f13842f48b4e90df17a42c9889710de107a446d20520311dc61ca87708ab722342ad4c438efa180438591c28d031a043b646ed866e1bb41794c418b4213d42b581ac987f16842d19324987b18dc31e857e892312440d64c3b8c1e184c06f4c398e6a38ec33282c504b509ee29f92f8826b04d4039827b097632a23cdc53105ce1e6a61bc47b2222117261ac4ef09fa0362619d1a91c7613dc13d4c2f897611ca616c42508e2108a02bc01d00ad30ae29f86c9080203a48d4441d885e009c20e845f0a9a16d41fa85290a412e7e088856302de055256acad5173e2ba2614c5d1133530162d581ac86e301bc1b84ae1899a2b825fec00305292fc603a829497cf109496d8b9503592e662798b9897cb4b040244be38f5e1f4a5edd1cb05192f4e2bd936897a3171c9b14bcf8abe06b2463c5c910ce44b44634bcd8c1a1772189c34b06252f2e05586952392133a5e4c3e718c92f1e31e918c978b184c2ed4bc3856a0a249278286977f184c9214bb9883a141422f427f91024b6c307827f03590f06154836707812db62d785ab0c7a46a425346e9873e08ca1b4c05b16d9072e08b83690dd2451c0e54bb78c1e13b40d64bb58b5a1d125d8c615086d09de00c8bef1ab21b8c2cf861504ee06b22e0c5a90b812eae24c87aa974f128c2e14ba587860f3c14e467d891209cc33e494b803e2ccc11e82d304864dcc026852912952e8e36585230ac206b25d0c1b903622e7e1bb81d89733033463a4b93a61a493c307849b003a20f413b84091723169c0d64b8d856e46e412d4b8b80ce48042034b87892e40b25c2c4970f55223644688f4970701541828724970306c458781b696ff1aac5ae86a696fb16d48944b7787de14925bac0ff01b12dc644092db03992dbe30785d696db0ae494b4b03875e2c0a5b5c145041d18a6162832d031d188605b83970c4218a46ca4b6980b605ea061c4db01850c8e36a832296cf032c1ef4b658c1202fc3d44829a2b220a414b4b638672096a2bac5751f792d7e3648e0896bb0eb43bc4b5b8d1e4b5c34946b984e608bc403880310ce43f444d86b908b92d662d081ac96af0de40c74b5587d20f9c156c6110bad03de91682ad01ed2d4e008861d0c2a054a5a8c33b031d2d3e2c983ed23252d2e22391a896931ce40d64b458b62197a5a1c7791c761d9a59fd3250ecd2cde39e81ac96471ce43bc438f871e07c258dc6eb0e8919163228f5104e6412a57fc12b063605a22cac59515fd1d8628285f70ec104361e7810c96230cf42d89166961f0e841074b07828a2c0e30f820a95ab47945fa4abd802a01ac57b8381014d030e2ff80c2952b1c4c6a340f789d603da51cc9c9212609cc7b049c984de09b47bd49bd8b4a06b2191c3230e65266e365856b0a4d25561b9839f031d22be88d912b11ba0b3c28586d70ea9225635e9216887f10fc63981ad0ad24d72411cca90d6a084441e473f8a7606b235cc273175a1d2c13143718cda126410f40f58eae09943b7829308d5015619d833706620cf400786510e7e03d402a86b90c6e18d4307861d0c361854383852710460dc449e8b110cae22521b8c6510e520dc44bb892d026e25421b8c22306e222bc01f893b12c22cdc4a848af8446249c48e8b37121d0dc601883d502160dc41118551200e404480e82df14312256018864d07aa24f401f891119fa042a411c6b90e7e0cc402a861b0c2a0cf4383861d000e) (q (ReplayFast.packedGroup 6 0x6f498c42ad87f20ab40dc4e39804e3c8271bd1371bfa49c42d38e35899206b2716cea9041138a67148f89005238b2719c5a5013938be2e585cd21d138b60118f129c5300a40128f009c4723bc0324e1f85ba44849444da19b424d0270dd18b1109385e2e3913a9c2b076c06b4ccd88f23332709c0090529384623d911307e614a421486789c1f18740674e0b8d861982702c5a707b50146287805098030ad415c8d2497170d2c3ad8c0090530e644144b4380322e2a3b0c6111685162e2c5876081df0c6c0774be5804a2f926ffd3751ffd156e300855a87830c7c1e040b3821e02ca072c63701c936ee33492a09a8f14a46dd4d159a8e34525a7c4df169d18e62988638925f187c4974b7b87ce2dea4cfc39b133d1b9e3738bb698a718746294c4789ee311a5afc53f16bd2dae1d38b6a960f0e9c5834b1b8b522c6a29bc10f0a6d37f600e8e049bf3183c9a34df386f21db26f7c5a7043937b639a86c70de60dfc9d94deb821e054a477c28b057a3ba202ec4fd00ba23ba5f2c15d17c937a60028c2c9bcf0c0485e4de58e521c8c61e86191bc7168c0d64de18caa42f26efc4810b8e44626ecc3ab074a05426e4c6a10cbd24b619982f0912f37244968943129a46744b088971289375e18d8329147d374e27a866291db0e7c4764c7598ea09b41378f429ba310bc07b4dcf869245126e5c9cf1266046c4ed4dc98426085c4964dbb9b762a7c3688a229b8f11842524db9801619340d68b2f15ca36e2597c4c1165e25aa572c39f15c9370e29285809b831dfc3c08ac69b7f18ec40d486b844621aa6ddc6d7153d342600380651a1234c607f8d309b731aa427886ae933f18240f9436793b627dc4cf8a31129a2a6c550836705420e4c3818db78f021ffa6d9c00f02a226445058a15127604ac44649bd80ca092427989bc9b5b168427e81ac9b53168c2d2872302a216026d1c993145e02fc4f64b4d8c2a2d32540c947132b015432f49798b42168c4a38c3f0cbe0f3441746db85be1b6c540496b81b22466269898e920710dc25347d99206267448c80b713e90c8e4ca8913016e27ba0e4c7d9243e455446981c912d6260419189789b3f06b42d28109020e0b0c124486b9eca3ddc16f8f7c8f8303cc92b87c114d22a6453c886b083d288648792571441367638985849b3740d48c14d97800e002c34486870151365615e86629b23194411186f305ed363e0d685a30cc917e62ce85f908a9311615382b312152c2e5858c4512d532f638b866483ab32f487281d5210d363611182f712a2256c49d894312ba2524369840d197a4392396c72d06524cc2062c3af0b621c540624d898b62258a6c1c2191b05361634e865e9b07085c47e49e5940a296c12e89e49afb002c326829923e11d862f08760988b2c2c622893a9af71bdc5674b2d801e05545ca85b1230924c637e85b112ea259a483c62f120e2cb44984d79a66e29344ed825d13ed35d649d894d125204744ae4acf801e05543288725159e35d44ad893b129a1b545858fe49aeb35d451f8a0b14621b5408d8ffc9aeb04c480f4acf955a2a4450c86d5159e3f926b9d03316623f4a6b5c8810aa135a606590f89acb32d40d64b0b959e2c2c4a64d6380aa199265ac5a70cc908ae2a88a18810309bc115407b80f602044eb4ac98c9a1aa435384c1075613bc14e82b70cc525d61d3923a92cf259c5648aac92cf32d45588703146924061d3812e82cf0ca40b3419f801e001c005819e8b0f00fc2c3467792ce273c08b8932810301ec040896680f7240403d86769203240403f897493c7244416489128cef020448b463b8cee278a040c63b010224226b0c909008224ca5c1c2230586016412d49e78ca22e0a33ac07f0cea495a4f1c9e30ce2279a6afc33919ed34e627f8d389a9b088c48e8909123224542068a389a8f1b04330865f056e13bc4494d398c9a13cc69880c90d5534d65c686aa9a631934279939f0d55115622a85e31a9934be01880f69a331304005864d01b613fc35541018982002c14c810101b5345636082230cc2197c226825a96eb002c11182b704b62dd414e49039a2a263405d89029a2b02fc05c890a9a1f13fc003843c9a13001c27f84fb00c926164db81371309340e00580d709e6037a538c4f70d5517be2f585ef14e133e632684ed09e21a3a2acc6510b621c94007814b084a15422aac9970ded15462a88555218e154c86a45558aaa15648604c8f991e25dc496496392c6199267bc66509f61982673d2011521337e8048cdd989e3efa669ca090e022812667ca5f0e02296a665ca5b04ba281265eccbd05ba0b7c7fa4cbda12a3f4265ac7010e0a290a564cac90e1628fa288c4250b5a1442657c13706922942656c4250b5e1442560c5ed0bd225d249ac3a50d5d222e2c6840d09b6222c42246778cea19dc560481b8446206c49a4ca989e601924d3c223199d263e26081ac830b263c0c28181134d328e3c18781157d32461ce830a991f076c2a68977026e24f2643c63d094d225e3048896990b18340d64c81a0a231f632a905a98f716c41de81590c2606b260bd033207212cc7c6455b8e16156c3b8416781da167491081668cf3338433c8e3a9803305c1674bb98f3a215c4348bb9180131de00a8d0498eb3cfc1398f9e907b125c41e85a7081131ce38a928a95a71b2c29348758b96) (ReplayFast.packedGroup 6 0x108c2a589f1085e24bc93b89f7069e0d047c887d909f2367c72e80991cbe28144b4871d126d2c3630885db0a1e37e4352821b13e727cc4fb83ed13e109fe46086110bb60cc4328800f00161934291827f0a961c3c23986a513f62b5c20989f095af13bc5c8470f9182176c00786510a4609fc2a581390662088c2308def16ee3a8c1ad8ad71d621c3c145827516192dde460800f0ca2148c13f854b044614f417b8ec11fa52b5e1118ea306b63ac4387828b1d3d2306198870105f2413446085cb21551c06328800f001619345bb8526866342a41988651001e1c0423486150bba3b1a198c3310e03177c76385df05f2418456b8e2f14a90cc6198870115ae3b1e17c88cb20992b5e1a790608e030cc417c8a552152173482643318bba18443068ad715b20be41988ab114a2152c3a48aaf0e024e7443d43319d8e0cc2767c2f914ba29b4206854a9d8f0be49ce87011d963b3c7638a5c9d9f0be4765841721ca1d6c44a90e29d97292c547874915191c0644a876686630be48588ecb14962a3c3a4870b0e022a345178a8b06622c6a765c417214d3b1e20b854a9d87001c8d484090b420872760c139069e3b041ac4cdf84460bdc0078007001628346188a51033604b466f4ec185ce419a75fc22305ee0be42a58ebd83aa283275dc4a31a911126003800b0c9a37f424c927108ea084422484ba9d6f1944007814b0ac63ad6067815287df1b2c29283ef15a51c6e30d871a9d630d2c1a79064915f22bc8a7414d829a3abe23c852922c53ab66a58d5b1d4f15342568ecc9d2f07e40d64ba38d962e8c2e785249ccb01bc5f54e3582263a9c93a4e2b803a02b20ebc66b03ae49ec3494e1389de0732671c66b24fd12ee25d8e34989704442b68203012130be27f80da97fb044489e4bf185c22e2a5f1ce0504221aba5e9c66d08e611d425c8eaa8127024c0ac4bb382220242452c1ad0b4616a44524b87983e1db41bf8b328a970d3c1a5905e851b152c1bd828c96ff06f440f451f8a7e1b2428f498b8196018a466cb3324964dea451c2bd1765191610d8dfc8b6f006c5e44569827a2f8c02643e18cd6124c64283e0898701cc617446f8d92499a15ccbf500e222cc06c82b924b1110633487a70c4e1af42e2824b16b5109e67485730a52448c56942ff90d23992175c34f11990b061ef8de483134b6c220842481bb19b4261818911021534213866d09862ff423782eb01ba108c5e985690cb60b0414a80750c8a062417f85b70d6210a47a9856f20ad16de82788810a9a109a237c2eb01ba062433684c30b6e228c60a807526d2153417f846f08f2312c2138f931eae41b41398c210dc63c72466c5cb1199228e26186e326d2312c714898b03111c6e38d928a8b6f2fc40c493690b6e15346258b7f23ce2e1c4518f86970f00a47ff4b7f898619b42da846f08f2130c2db84230852312c7ff8dd5114700a47c744278b96109a2dbc1890b96130c336818926d21534213c34f257a233443e876f21fa228c35741898312130c21385b70cda11bc211842908f2312c3718e291ba916de261842708464da42d0866d1d2e11ba160c23d23960b022b7c4890add109e14a8075084e338c9b4456f9c560fca2b4c4c30cda1aac35385b716b914863bc829d0d5d06260c4842796fe130c29084230c6e130c33684f509f611cc35586a7084e15bc5ae4521970e384c2908569179d3aae2e781ac970f130c2e781ad0abe22020c4c0dd098619b40c4846f08e616d403a806f05fe43d47bc906b04e60d3c13188190fce44c47f84189831211e42618c4b052a0bac17f807521ea3edc7bc906b04e60d3c13188190f72484c3718f3c83130624261866f170e22042b28e96831303740c44ea3892606b25bfc4c30cda108c9b485690a1e37bc237418983120bfc261866d1d5611cc237806f0b9e108c9b485a10ade3a8c27d8b7e9d574da426184230ad2157c1ad84f5095509e61a7834b20b906262618c4b1d5609e460a806f00ea0bfc8358fb71ef207741a7827304c620643f38189037a3fc213cc4c304f23aac261866d189611cc237806f00ea16d417f906b1f6e3de40ee834f04e645d2755c2ff21e92e1e5c3903a9d4706b4255860d08dd361e6c383f298930b9c6244e97884622042bb821c81bb130c31388950d7a16dc5ae84c3112a0f9c14a9369001603722dbc4c30cda2d3430885b69d270b7498242c1a36e0b041464e8f85de063a55ec43b194120f607d8abc826b125c41e8409026a151a744d3b324f2338228dc5c70696146c1a585c719761c244664e87865205a2742c5a30cbd3a062a391a896a30af45a84e7d802e08f273bc07302c2132c45980df0406176a73ac5c7216d39ce7ba86551ed51e5613787949ce31afc3544e6f974a1aaa736c29322893026889847b18110f6e36585230a4e0fa4475939d0e6a14f434c83db089a197a626c611273a31326d8c8791b6232e2055c02508f244049b8811f04ce0fb40dd8be501c202aa208c41108b539ae9c292889a3f11f468f92ee9cd300545e44e678f261e744318e6590aa48a2730c619028e082a72fc5a519092d5e1cf8b569cbb168c27c8c84988716346214e5b87ca470272cc3392341395602c81509ca7181c0f84e51813646d2726c60703dd392603880de9c8f16842bf47a78cd21e9a312c0a5014e099c3124e458902)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c00580070c9a060c23b8bbf1862194452f842114521ca40ac81370e16407a0c1c2f91496074c328800f000e002c2888c31030617745e68cad0c22294452f8a07084228a43948159026e1c2c60b4a07830617743088af2830714440e98a070b4a060c30b81ad1472169444981ac9473185c8dd8b5d075a1c4c5ba8cf68307074c50385a505f22954525800f0016001c2888c310c0e297c579839b23761084514870f11f21ff40c181788e1f0be452a8651001e45643a386fd0e0629749a48a5b163614920c1c127174a0e6c17c8e4d03061c3a503c00f0ca2149c207451183a627d42078651001e14440a3852683a719340e988c111c7238c35749f58c261772471c00f0c9a376457648c1801e4a442c8c1530a831c7c0a8450f8d5e10863268ba52376108435341d383a60be400780070016193428785030a2211840cd8c310a8229542ee8bcd0c22294452f812d0b221abc315855b8ab628a22a0c2f91496003c0058511000e30c446089ef017e16d42a08a290256238c4658f8a8a83003c32885270c9a1502460c5b5001e002c17c8511000e30c45d2862b145204ac46088e38272003c8028dff1f0e12cc98d900291830614387d1c512dd18ae0f281a48a2319440078c831b56149a287c1d3081d11861a58138881f177c09c82f926920d2c52a41d382720be4328800f0016193423b81d30bb633b430886131102054c20787290aa2294451a83491bfd103e005864d03a633b400784770bb6184c0a9861103ca069435741d38c9a002c23b84730b9e074c10e8007035a13e4031822309ee198c5c6889284ff241c77f41d38c9a002c2398651001e088c0e9853d0a46168c37b86f306fe1db417886871625074e57184230c9a002c23b85cf1d6e074c2a5863d02721944007800704460bdc13f85231fa616a41648331061e079439083a906120cb403390f9120e12ba198cae7145d09fe11182f70c9a002c23b85cf1d6e074c571850f0ac209fc58591c507860f3c290427f861e108c2a581390aea28bc2078a2a83a72b8c211864d001611dc09c82f9001e001c1118a470336292c0e982f71d7e28342068a510a1e1584526830f023615d451441d38c7a04e417c8651001e14f42918ba3149a168c18786f31452133c2ba811912dd04e617c8651001e002c3268331118204e414981d304fe118423986ab0d5e13dc3089291035a176c387814b1d6e148c29e8cde88c309fc0e988c106620be4328800f0016088c3078df90bb62f4c291814b0a7a3adc06782f719be3b0450c893b132204b4808427f8662132c0e9800f0ca2230409c829304fe176c29183310c9a22e417c800b08e6036c3878def09f2291c5258a51035a103429e8ebe84ff002c61d41d3866223040e98461027218342ed850f0526003c32682230d561abc27b8e5f17461de41e183c505e2471447141d386621eac460860d0bb6194400781390a2206b40a5800b0c9a11cc10d827f0a1e001c32f86650d8618ac6cd8979021602a40e988e28c570be419888c10c1a176c287800f027214445d181ad0ac60c3c14987ab0412002c3268473043609fc32f869d07621b0c99286650ca2001c0a5825900c6063c6cf862b0fda0df47ec89f39b960a4c12e86ad12d3293408d8a0c8c5718ac471cb0b1fb11446005864d097211ca13fc00b0b462f4c30685a3035a0a4c326846114e104e6460833105f2002c3268223027209fc306851108e6238c2d183e106b627ca471c13905f2230413f800b06621934288847314b6238c4b28c8491c7230413f860d0bb60be409c89ef0ac2158c5ae830f14be1c74514451185f204e4460827f0c1a176c2878a4d0ca2003c00380331bf2086c52488e3148d09fe46083310ca2003c13f85110c1e12e42ed816582ca06b2288c96904fe19345a0851093e70a2c4e989f31bba422a4f9c26f04da3dda288c13905f2292c52888c104fe1444523840d214d25a6460827f0a220be409c8a5113de0cc4328800f0016193411186110d4a176c2398a4b0a4637bc2d48a471d460d6c2068a3906b30a2c4e9427f85f204e44f788c106621944007800b0c9a09fc30886a50d3e176c23985231bde197a13fc2f9027229443288721199e42c209cc8c106621944005864d04fe04e44b484730e1e184c4fa83590e422b6c187896713e50d6600583310c9a11cc387863700aa11fc32b8a070d0e1d9c3b687c70e6a0f0c1858358940f220417c8ecb0a96281c3a48ecf155d281e558840d14dd0d6602a88c1001e088c3768b1b18f62c2c1ac49f5827225a4440854b13ea105c4fd4969827209fc46083310ca2003c3078df90bb6148c4b48a090e92281c58685a90dd606b43b384f119c52c3609c89fb04fe19443908cd313e70d3c834496991820cc4307800f0ca2176c2918ad7097206b42d48dc8827323041988651001e001c30685db0a1e00cc13c81391bf2086c4f984b9035a168c6e4471d8e0642c209cc8c10c1a0cc409c827f0016193423982390e3a06b42d184790cbe1994358824312d2126c0408eb092d3230430681ad0ca2176c00780070a1e00cc61f84aa8e3b002c3268473068313dc353427f91820cc4328800f000e002c32686110bb609fc287803304f22c34239834116ba2e8c38989648683194446086110bb6003c003827f0a1e00cc13c8b0d00160cc432684730472) (q (ReplayFast.packedGroup 6 0x84c11183a515b60a64185812f02920f3402a832b1372066c52d8a0d0b3a3a1c1e0922b007e274c4b78913012e0a1a0c2c00f00160be40038c31073618243b780cf016204e432683010e161c0c4cf8a5114b61ff42d1805511f206144b58b2f019a06b43068c150e1d04ce007800b05f2001c618839b0c12033c058813922b223e43fe899f03e2049c1878a29025604cc657893f0b4a39b40c242d78f020b7c16b84828647003c695830e852b0c3c3288b03074e1c8402a8308841b0bc437b41858016037c68186150359060e09382f90b1215942b3859f0b4616847618a5b148e1c0c07790bd085e431a067c2f908c2033c0c1821b0c2a0da425c81ad0b4606146e489ee830b0be423080cf030618541b484b9035a167c52685a30436001c5d8800b052a0614007819b041a36ac6188323145204ac52383430b061c046fc901307da29221a1ca5b0ca21bf4391869d14b20a9c2734323830a0be4003800b001e11840cd8183019e086c523859b041a36ac618861506d21c7c315830f0e2e297c4f786fd14b60e643048329097245640d688f50b3e465c526872f0b2a1b3c3428e1d1419033e1b48183098e06140c182f90ca2003c06783e10646148c56b846114a204b4523820d08264052191c00f030a033c17c832308c204b60078007001604b40cd4323841a060c0c2800f019e0da41ad81ad092a12f40f2862b0c9a002c2ed847505f2088c230855b09321ad41a1828b064631d44e9455b8ca2138c288c7210d3a1dd4184832d0cc1139e27383ca89c716a439b888d149912f632887390e4912561f0820d05f211842a88a50891f25dc647895087c34da41b4420d830a060c007848f03060f8410d8b4707c2060c30a8185001e12f40a8820d078e0f1410d81ad1ad2168c24a43e1830618540c2800f097a054410683c7078a0f0c10d83e1024e04e417c8651000e088c12d806309e606b417891c51d6e167c2d186f71616176c32f93250ed62c84417819f153e1d2c34244bd8306086c1b48185000e12f427984f106b6018c2b98663065a469c1e3812e897b060c30a821b07c206b475b85670b4612f4266c32d0cc912f61b4864d0016060c30a85db08ea06b42d1859f0436001c5d882f90ca2088c18583c3078e125472882f10dee35e224ac185000e088c031825b0cc90f861b481850306003c8dd84b91bb2131c10681ad02a605442b3830a86d3060c690818507c213bc00384f300c60da41118b8d120e0be478d88cb1e5d124e74281ac86d30da41f0c3e1081d123e707815287c3060c328800f03a611a45e784d4825b29440968c3086d3060c0c28651001e18dc31e836911822b841f08d9d08d2103a210c19b148e010448943e194fa060a1b4c18309e2061e32686a8830b060c32681870c3a4a4492181850842082627886a8830b061c948865103061874104814716d61ca40078be7030a001c005864d09720f840d684750b5616bc498816f08f246a4839906f193a3c7a0c3c369030e060c25c86a1098e06b42d78b4486d3061c0c28183091e118417c832309e60f84263870114aa06b482a85a50b560da2247c185030604e417c834b098e12e41f081ad0e0229542d285ab1f320da652885051499061e0c2818305f219440078007001634840c38461186229544f782130bfa0e5c2478f9703e2376c2e385b91d663ee40e9846906d2108410d8f9509ae13cc2788a47108a244c52c843301ed123e0c382f908c2060c19184f30925061e230818686d3133425e8420830f060c35086a5174a348417c800f000e002c32682231862295452f8a5904260e6c24a851108f2178c271818706d2244c5ce874711762974438876d091e01e45ad451185f214440c1449585f2060c007800b000e30c424a8511949213b4249c4930841125617c81830d4a297c1cd82130d4229646908a550bc6138c1b4849512250da63528a5f23762e942798369080610845238a290c2a310c528449585f22e940c186a114b2061c6908a550bc611e43528a5f0bfa46ec0c28651001e103c0a584690a4a2b8410d8a47103a10b42cc874720e2296c52e8dbb1c762c6a0c3c66f0ce21db452e4185830604e417c8349092a061c690842109e614440c2896f0ab60c8c5d291c48ab70be409c8349030e060c6908495084213cc2788a5909da2924288818512de244c33a8d3713a514460c18495030e1084278864d2522490c3544187892a060c328800f030e052c25c81ac830f125409c834905f219442ed835b14aa06b42c485a50b5616c45288a4d14b61414288818512de471c0c386f70daa434a288c49502720d2417c929104122dac52f81270ab512560c184c70306124e0e9840e884306b426a85a50b5e10921f0c60f0a210d6e005864d0c6e176c96a4187941a26440c38a1c83a719440078fcc830711840e982f9001619341118a4b030611cc23b835b13de0f845038511092a124c2108358940f060c005864d08ee0d6c30886ae8a23194400785db029606b2210c2671102002c32684730446125427c849309ea10846a643e18016088c72f85a507c2125427c828b1226274c210c0bb18e90d6e326800b030611dc23982f91496074c1118ba51786274c1ad86a7084213dc72f435b801e002c17c8007177e30c432882230c220eb42ed939f0296244c1ad8ea3017231d2210c2f914a2) (ReplayFast.packedGroup 6 0x13cc0d3806485430a842da80cd095a0abc0a482d7120e3ca41a5913f09963cba16bc223056e372402a825a85430354021800f054247b20a4c61502910ac673a90b4855f001c00580d5019a018c2d2896a81130f1404442a181aa2be214acd850e4507ce1ce835303e30f3418441e3861e1c5c0cd86fd0e3e02c4021817f001e001c4c5806700c647b445484f307a2281449b8a09131a2c54194852b11aa1cc20cdc6150b4a060e37f81ac829316944c7413986964082099c3390c8104b632686a71646197a076c5af0cc9033e27e88d0818b0dfc6c8404388c2010a061c64d1d5101de00584f1185d010e06782f90ca2003c0058133025a03b43b98775008634640d6807714b21a7406f8b030ace031404640778266194409680ed0ee6033c0218d19035a1704007864d0d621aac2658d210a4a103a021c2f9025a28a40678299026603b43ba87730ca2052404680550d3e296406181390192244c05881831372003c06281ad0c9a088c91680f7117622f402182910632291c03b84f500f209b45ad8358830734bc8d340c385f203b43528a4b029229442ff81330ee619440968775011a28a406780b1001e001c0058c31072604dc0f987fb10ee030c52385ad186a06b20a4c2f901da1a94525869f14b213743c181330ee604b451486fd019e02c4007800700161c4c52d831d029230c406c82130c0e0e4c6d68a4703c6166446488d310e63acc45084b503e2114c2dd85dd14a9052607686a500161934497814881db0be40968a2902661bf40678651001e001c005864d14be1ca4391877d01da0e5402a89ef05320a6c0c7835d0306032473080d51226066c52586a722b619644dc8d83063623ec1578b3a83070be452f80ed13de04b432881330e461ca42d180cf001619344b58b2f019a06b42b5814999da103a096c1330dfa033c05882f9001e001c005812d0766052452d81830e3e16fc52f8c3101da18244f79159053623d447c87fd133e049c184832f265a066a0a4c13305f21c540a48a5e830704b409982f90ca21cac39081830d4a1a744f782a714b1060e09986510e561c843ba812d019e0be40058183052a0c2406f832d0d3e26e41588a5883070be452581330ca21cac390877314a2163c09686fd019e02c4007800b024e082c52381830272054c61a85af0359060e32689ef0d560a8c32d89b88273033c17c869f019229641598912825b04cc37e82f9001e001c005818314be1c7c38a8a5114b604b4583819b05422c0c093858f02661dcc37e80cf01620be468c81ad0272292c1058a4715c639dc207420b8bfe1034061888f0ab904e610b8b03024e1e0409986fd019e0be4265869d0196348452c891314aa13ac273858b148e169c526412d85f204cc0c18a5f0e2a296c38f8a510b1e033c3ba800f001604b418481530272037c06b869d1706198209cc1330dfa033c17c800b0d4a1a7c52580d914b22e0c26e89b905d20c9a096c00f00160be40038c310266060c52f871514b61e0438f8a510dfa033c0588139062a0cbc195819b025a2834105839713de0a86352869f1496296426e83ca8417180c10981f30ff23acc3ed883f05b20fea0c1c1330dfa033c058813905f21944007800700161dbc3be80ed13de0a6c0a48a5b0e4216fc61882130c120e6c8ac88f511f223c48cb87fd133e049c1848315065e0cac41f819b141a0b6c3214149819e0be407689ef053604cc37e80b1001e001c00580550e2e0c2452881270c0205241018c3107361ea20a4c76f019e1944007800b0c9a052429385230bba16a425d847306823aaa0a4c0cf05f2176c52a8161269103b63b781330dfa033c17c864d05260e6468c86af0996134c69081ad14aa17ec8ac88f5232e1ce417c80cf09a606b409986fd0ca2003c003800b14b61c842d280ed033504ce067813905f21944007864d044604cc1fc8a5f029227bc7548d190d5e0e640d684cb01961624690891314aa08641528183145216fc8bb8a5108d20c5402a832b208e296c66782d71419060e17c813307f2297c32681490d5e033c2658d2114aa17ec4f780cb12260a9468c8ea90162003c414840f0e06229452d41498266033c17c8651001e0eac0c1812704161864309814883070be409980cf01aa292c064891309be02c400780070016060c4ba91771202066c02a89b914b60abc2c3418385f204cc06780d5149603241fc8a5f0162003c0058a29054231641a181ad172a291c0c18a510ee223dc061418385f204cc1fc8a5f072a003c003800b028e060c0cd434385f204cc1fc8a5f072a033c06a8a4b0192244c26f82190c0a1934353877d0162002c27d84f7148e11cc52489f514aa178c22a8c430b3629440a3893e85430be409980cf0ca2003c30c8613040605265288b19030904ce17c8651001e04cc52f814916ba18d430b861116e2294456d81858a4e15420a4c2f90266297c007800b000e30c4067813913de037c68184cb09a61a740e68d212516296452a8a29054e17f40a49375025632bc2d2893e82930be44f78397019e02c40f987fb104e0a5a099c00f00160be40038c31019e02c4326876f073604cc0c28a29061e049c4cf87fb104e05244f780df0d52132c6908a550e8e297434489d305420a5a0a4c00f00160be40038c31019e02c4099818514520c3c093899f0ff21f6c3fe839b0efa))) (q (ReplayFast.packedGroup 6 0x24f40208910852b360c14a895111fa256c49f82a505d10a563288725052a01041528a6314d6291c174c35f23a10a5648e89e3026240a20b2c00700c6282c507893b121e0104150410b8392059403b8055065a0f1404481a70ca21c943bc896706660f5411182590216032c2478fc72052403c16e88e883a7069c021800f000e002c4c5834082cb015437f415f82ca1bfc0b2865100ee07241a1832d0e4a0ccc174800f0a4e010c2ea852303a6109411184d5035a14f414a82a102bd0a5604483cd0086003c003800b05290d0e0b2800f00ee194429380430baa148c0e981c9084a001c111917900c6197c27984d5035a262c29e86bd0d3a1c84187848f12ce4104814900f276e40fa0b2c2e9039201dc003800b0c9a015432c816509da13cc03191a7128e0f3c34980a9064f1db418cc1491e650ba603b81d30392001c005864d00620b5c18c80550cb205948d3894709da13cc1e383cf03ca1a4c054876d02920c9c68c82e920350c9e32687790d510c660e4803105ae003c03b86510a46074c1218425044645e432f83cd065a0224278869d0e4a06b44b3853b0a7a1af441786ad063205747eb8ffb1ffa4edc7f643199f8e40bc820903318ca403a0e4c3270632072403b83430cca01540b28309074a340a1a1c31903920d0c0214327863207cc0e48043001e0c9c8f6834383f6358c184432783920c640f981a7064d0d060dc83278996175a18cc07703920c6406584f3000e019c212866506360d040b280458aa2270c4a8804514c50596328800f03a6059218dc6510e521ce40e643198392001c03380770016241c332866306321a8406b431989e2010c328822303fa1a7418d41c9800e019c0e4890700ee198c27883190cca0c9c1a0c48f1e250c9e32882230c3a0f7c18dc1ad0e521cf415082f702bd0c6633184f100ee194418781f3034e06b434e8b1c85d3194439483df091d0abe0f98728839301dc32684f31732042c3e483c7079e07941a981a7035a1aa425e8778834f010c007800b0c1e18740dc40778c2a01dc6c78b4700ef069c03b416b8bce36fc4e741498c9a1a4c31d867280ef01dc00386150086003c0058223029206b427884ed09e6018c540865f0152015412d83c7079e083c1a991ea8293167c2d185890c7a052403b800708e21854021817f0ca2003c0058223055e45e401880631b92197c6cf807906322c3c10783c305e21bdc3b5831b17022c2c17480ad0be220bc0e4866f02d635d218dc6510dee010c00781970fda14946bc411b93e61ab44fb811b13d50c6630a85a3055e45e432f869d000e01dc31e80631b3e01e412b8dc90062167c0a484710ca2003c11181e306320f0c17886f70ed60c6c76287ed0a4a36cc99b83668637167c2d18589008605fc007800b03622c2c17485f1063607240b5cdd702d50c66021800f000e002c0c7823306ee06c405682e98f8a157c37341e38086003c00581af0762078a157c5a30c7a01dc00384710c2a010c007800b078a0f541e68089041e06e40d781d904b2042c32f86bd12f2371c054419b93e224dc020890a829301dc00384710c2a010c328800f0016088c3158eb9061e079438b81f3065a06e40d7825b0cbe13c40d683d10b4a158403193250fda1f1c3798d7880ef010c00780070016088c03b830f03ca1c5c0f9819b02920cb412d8309131602741e191ea829301dc65e830e80ef18540038077137a052432882af0cb21a7439142db8d5a1f0c4f242af8c2a130424940778c2a01dc2d1898e80ef01dc8c1414980ee185415781ad0b4605248c142a185423ca20f1c1d1031d052630a82af035a16942d1807703c60a4c003898b0cbe0b6c0a4869d076105261e181ad0b4a0274018822307460bc40d6859f0b4a168c2c480b1008605fc328800f000e002c37b81d90ed606c458581490a061754481831b1bae05ac17487d703d63acc2958a4285b7185415781ad0b4a001c033807704ae02744c580310b3e168c2c480b10086003c0058779031e0d7416d837306f20ddc0d88b0b0292140c2ea89030be20c6418dc94d1a8e225a18cc04302fe375c174846d03d625b216dc0770c2a0abc0d685a5000e019c12b818f131600c42cf85a30b12078c14980b1008605fc007800b23da06bc1e4837d070a052428186ad1bae0ba40f58a3f141628c416d8a4085d3003c003800b135a26444d089af05b7046c44f41498c9a160c45c85d680ef078c14986150086003c003800b079a022403b8149055e06b42d28295931602748f541498c2a010c00780071a32132c0d685a50ac2262c2eb91ec80ef0154328829500aa052403b895b127a022449f83c50c2a19443bc82af12c206b4381859f129a1994199893b0dee0b2436a90f080ef015403b8664855f185431e84bf0b090a865948f1280ef022402a81e30526185432883330cbe01dc34e81ad0e46167c15082af14522834526811b0ae90abe1a582a1a0223ca40ae8fd883c7194415089f103c6052449b82af13da0ba416d805506660224502865f13d627bc34e82c914121c8c38e42e98c2a19942d1874285b7088c12d83c7079e0b0c1a9890b13de01041a58f28855f088c18781e50e2e418c33241e3854227c4058804302fe001c01882af1316019c49b898d0b3607ac4f681e3073a0cb418441eb872604ac0f58afe855f185400385a5035a) (q (ReplayFast.packedGroup 6 0x314178405f8436003c0208b950ca2017c0448c91030a1c820c4c6510d4a46ec390830a80bf169c32886f70082010c10d85af1bd6003c5ca86610d3a1c848bb83cd0ed6017c0c481c99a8e2a7c3698a9a8313194437b81370ca21c8437b8a51199e24fc4b48ffc826f0d2c8574077869643c202fca0d144e1d24512404180be0c3c3288041043607cc0d3880b0a21017e020821b0ca2017c39487250c36202a02fc0410436017c1218077026e16b44b381858d3a198209bc077008213bc10d864d039a06b44b3860f026d01de03b80410436062431a818483130104277821b035a187408e804109de06b40d3808902f104ce0218651035606543af8d7a823b123c80f405f808213bc10d8133136e19740c48967203e04740d6861d034e123c044805f02f50476020821b026626dc32e818912ce407c03b8a3f0c6a16bc08e893d191e083c06580d5122227b4152865b147a13ac1e5418989de186c0e6811d0ef104ce03b804109de086c099861d035a061657181890aa104ce03b80410436010c007800b030a183c30d81a703620ddc1a983c70266407c4b3870b0cba2732099c48f026626120c2c077008213bc10d880b035a16bc647901f12ce1c143bc89cb023b088c1e283c7023901de02084ef0436194411180771562186c0e6880b011a1a741e283c71b9a270c08ec44f04b501de020821b0c9a1dbc03b811d12ce202c09bc6570c3a069c57c86a8823b010410d80770ca21dbc39484ef0016047408585af035a069c30e808915f2268c5b489fb123a035c05b8fb0823b2a94021800f001606dc3fb83790e8e2aba085caa5052a2a942fd8a35072a010c0bf8195091e268c98981ee819b13bc021800f0016088c0db87f7036202241e7861d04b6113c0d640778ca2010410d876f0e5213bc307880b035a259c2d785a712a22a4403b897d02323f9a03bc6510ede1ca402181a1032e2944247834b20510106021817f000e01dc02080cd02160ce45c181c9023a0ba442e82f3080a04dc531891d156229cc4ef84e50efa061430781ab0342268c4be8b010fea16246dc418586722e0c48e8a7300fe1df427282190016193423a8aa50de217ec4378ce6826f2174328872906722e0c212800f03c6290c53f8a6f124e27a4270858d00fe0614021817f035606844d889830c0604dc6d287f483c72174328872906722e0c212804303c61c2c18d81a100f63dd218dc651001e06120f1c6010efa001c202804302fe002c3268a2b122228b44e8858d09c2086403f87f512da078c0d0886f08ea1bc2179c10b00820ce417942e98082042c19c82e905e705e40e4804102160ce45c180cd00ee194400785890b62052c2d589670dce265c2ac8a63123a2ac45568a9114322a9427482190efa16542f085fb24f90ba608e804102160ce45c18077084a010c003800b0c9a21648e4819503421ba406b8475178e05e208ec1c90082042c19c8b8300ee010c32880070016088c174811d18fe472457e88ef02f248041de86f70cde16243b58559155e2ab450c85ef10950ba60d381c90082033403b8651001e13b40d6814b0dce15645528ab1052b1d3452841e3a40228c208ec11d00ee0724020810b0ab20d1208ec0770082042c19c8b8319ce24745318a73000e1014021817f0016088c1f681e313be0af44779181050e1aec1c1866f143225f408e8aae83c701fc7b441c98216033403b86510c9a0c3c45487210cb21aa20b2c48b07da21b2085c665077a0102066c041019a042c0afc5b10cc9042e03b80410c36033408583c5000e06b4654916682171944085808b0119042e2d88b111a1206b2066c041019a07342d88d84819b010419c863d02f1010603b8041021613cc066815f0c360e8c0b2415f819a07cc03b815f0c3a123c3078af90ca21ca40e4864d0d5219640e9415f819a07cc32880770e520cfc0e48223021613cc0af82430c9a06b40f18b0f15ca123c14f86a90d7a259c81f8795201d078e06681f30ca201dc39480410392088c08582c304b6057c003898b091e0a7c0e9c967203d061e1369226819b01040e4822302160b0c12d84f302be01dc0d381ad052a061c18780cd03a6078a14fc187061e123c00382230b521cf48d482f7053d078e0d382c3041e4bd414e81e2830f194458e40cd87860a5408584f3034e06b402081c904460b0c12d815f00ee10940218651061e03346e4865f0b660ec40fd84d526561af4224876d223e1522066c30f07860a5408584f3034e06b402081c90446057c03b80070cb216a439e91a905e6061c0668c79091e0a7e6d9888d16622a44518870b15410a5608584f3034e06b402081c904460b0c12d815f0086003c003800b0d4a2d9c0dc81af0dce101434e865f03a616a439e87ed1af105963288309011a0c6c3bc410b8082057c0e480770086003c003800b00c60b5c8d39179078e0f3c0f28353034e042c18d8d190972083c5b781b8821701040e4800700c6469c1e383cf06a6069c0f282c5053e251c16b80770ef2042c0ce81648217001c031800f0016042c150819b0842001c03182a11b060d7c14a825d1ac10a56537882114c5042e6c189ed145624f45148911147a13a4190838d0ed101060e480770ca2001c1e28055065a02241998725034e1de44b389950d42042c031816500820a8479d834b145101060cd82951456) (ReplayFast.packedGroup 6 0x15402f80670197095c2e2818e80bf010c02082230dda01443758b0b0e7a06b44a08055001e001c8d4805d0eda002c326805f234e0b0c32c8947078e467c3498353094e174c0db405f800e002c33187c90d121a1c053807b033901760288043001e002c1c28379035e06dc3098b3680a301040218651001e002c326876b0ece0f0c1c28379035e06dc30981ad0b5a168c2d485230bae11cc343812c8083010c007804100ba015402f80510196062407c80cd035a168c0b285371bd605543b58767174a45dc38a931c819b033402f8051000e032c02e822301f21bb402a864d09e213b4279819b0d26018c03d87670eda1bac1e78b0b04b606764838ef8819b017c0288007019603e40c4868907061dac0b281ad09e6018c066416580ba010400785a30e6e1d0207cc0cb0312017c028805d00aa0104021800f01f2067467c8164833b032c0c4805f00a2017402a80410086003c111828b02ca066e0658007001613b456240f9833633e407c419b8196062402f805100ba01540208043001e05960d685a31bd6055408dc73922ed03e60658043000e13c427684f32392072a065c0f900be014400380cb0c2a01742d181ad09e6018c278805504460f3c12f40f980be014400380cb0c2a01742d181ad09e6018c27684f10016076405480cd9502198a065c05f00a2017402a80410086003c005864d1bd605540fc819722ee032c96a8b488197017402a805f00a201040218deb001e05548bb871503f214dc21284d509e22b2202fc05d0436017c405405180ba16c40208043001e001c005864d033a18540a381ad09e213b42798051014e06bc0658cf90d260de406640cb801601040ce81470086003c02881af00ba16c430a81ad09da13cc15f8df300f6001c0058615035a13b427980a709e2066a028c05d0b62067430a81ad09e613b42788041028e010c328800f000e002c326811b0372032c0e88381070a0df40a480510d261be4153881b00fd032e02e85b1033a18540d684f309da0154003800b0446032c0ec80a91c4605f2065c05d0b62067430a81ad09da13c432682230d26032c6ca82868197193402e85b1033a18540d684f109da1a4c13380cb0cde003c0218041028e002c08d81b90b6a13cc26b8055095a01e40be8031034e245448d8923122e164c07c816505260eea0d3c219034e1a940f182b30451078e54c8ac314d226ac53c877d0c1221ba0d3c7c101f226ac05b8a00823701742d8819d0c2a06b42788041028e010c326811a833b01742d8819d035a017e0d3805f06ee06220cec041033a01742d880550086194400780070016088c27884ed09e6101403281e305221f1c47791c926ca07640a483c306ee0a9c03f881b0df214e42a2830b0a4e065c0ac42c793a2274c4eb82c90ea501fe48789cf00fe2842153c2231eca3ddc3458f4905ba2832148c1e3000e0674279806509da101427884d7008200c402e85b1024e010c0bf8651001e1934111866f19f21a4c065838519aa1bb4291876b16a201e4800838903ee2b6c0ac83a9005e03e45548ac314d226ac50089230b1a1df430080b70c420ff207ccc450d6e22ec148887101f2245448d841f122d078e003819d09e6019427684f10016193411180a703c633e434983831209078e0208007001613b427980a709e2010c007864d04460a2c03d819b0eda0f0c1bc81af036e07d43b08ba50d51066e111828b0335072e03d819a833b303402e419b82923dc20c4c0410086003c00581f90c1e06c2065c4ed09e201743268cf90dd649fa02fc0410086003c0fc81a702b20e741a9405d833a017400380cb00ce096402f80410196001c02e80670312066c16380430ca2003c0e581f703ea1a740c792f503a24c940f181550b3e031458586f70ece3f9414acd47039228520f1c6511d721c8448041cb83360104003805d0196019c6e4805f00861944007800b1bd60544238859f0ace158c0978c91078606bc57e86f703b2025c6bc40cb8336062402e8041001e1f2406581510cca067e19691788337017c02e8041024e19440038223039616942cf806303c60b5c8bc9035079a022437b876b12f207bc25781c9033627cc0cf41ef941a27ac12e89ce83c7017433241cb8312017402080430ca2003c0ce8deb02aa1a7439089010cc9067602f805d230a01020c4c05d0cbd060e28c81b880bf010402e804300be07e40c1405f80ba017c044818880bf017402f8189834e060a02fc05d00be18540c14167878e0f3c1a9411b86ee06841a98af907461aa2066c85f078e0d4a02fc0410ca2003c0ac8c910e4234540e6405d8082010c328800f043613bc02e81cd035a1c840fc8afb034d017610d8041024e010c0bf8651001e001c00585af0b4e2b8c5ca85371bd607dc0c4805f065a04bc02e86fd0e42360c34e80cd155a256c54d81e30dce06ac0cb80a7158207bc4c091810396288a066c0430082086c2d7853700be31c45e381271bd6003c5ca832d03ee04bc37e86510e421a740c48295019a06ac22785a70b5e469c4a3811b033a25345858166852b328c2d385af0086002c3268195032e11d42de81ef153229344fb894d13b60a9c1c683610ffd07be227811b8b4e16bc32891a7079e067437b876b1a8e046c0cf41e399462ab454d8abf15722494275858a80bf01040078b950b4e088c02f832b030b)))) (q (q (ReplayFast.packedGroup 6 0x74405186111c0a02341e282f10dea072409c8ebc8393010411183311fa6304c66e8c4f0ae9069e0208881044635ca051c6510e4a123c0218deb00822204028821b12ce06b481990290b4e0d2c7658a47081a294204cc0431bd6194400782230de6148c17b81a70146123c39282a70132086c4b385d7207a2cc48209137181e285204cc0430342088c17b8041001e002c3268611055a2d74239913701be02646d987d9183a304a051c2230ca21bcc17b800f0a460104021800b0c9a07cc18781e5035e1c840e886110752175c0c784730146026406c91bb0fb207bc0e48c1d1f41069e0218deb0ca2003c00581a703e307cc18781af0e4207641d481f0834f010c6f58651091e1c9415381d903420f0c1c081a6854f1944392822305ee010c007800b035e2b3c1dc8966834f069c770896684bf18345ac41078082010c08392371c9108a62d08664841f193447141e380821944007859f1b85069e1119029201e3d3c1a5826d13a50616187800f0086002c0dc861912ce0b0a08ec3a30d5d0316021800f00163862029c223030901460d3893900a2010c007800b044604740db83850f8e014c178833305c9014e00781a71272010c005811d036e0e143b587c700a2014c06281ad0ca21bdc2d39324823b078c0d38053018a04742eb41e380a2069c02980c5035a1de45718229167d047602881a700a603140d6877903c6010c328811d079a0dfc10781f5061202342e086f7187e1d9a107c11d06fe0f3c00580410c9a11cc60f81a700a603140218051035a1de40f181970dfa162449c8651041e0a7409385670d561c943438b6b0ece1b3c37b8e050cca067c01882db0d5a19dc3968cca823b069c00580410c9a11cc028876d0d0e1aac08e8041034e014c3b6876b00a219446be818f04be1bdc702932484bf0ccc33041e392720104021800f0016078c0d783850f8e1dac11485d7249e0762114c651001e2b8c2b0814b0a7a16ca08ed2b30539031630f861103c5014e028804100861934029811d04520a9c30c81ad0b42169406281f511c5031602086190ca21c8c021800f0b0214942da819704be01042118665018a2c2c16bc6551fb9031611180c51259097e020842304be3f9c70e8b0a854f08a43288051023a1c8c0d38939001e148c4b382a7057d042e0858ab0854f0474029804303f22cb40d64229823a014c021800f04520a9c0fc8c0502a90a9e08e805100a608a44b3804111021e3c3288723034e24e411182c3035a0a9c2d390c71fa642c484282df21b50b0e328800f0c26149c15fc04111021544858834b14a10a9e0208881001e06b42d3853d0b5605540f590c71fa642c40208881044615d416482dd214229420f5c0411102088c50583311fee439c16e9096823b014c0d38051008619440f5832d023a08a4390830f03f23592114c619086907ae328830b0612053c390411d8ca20f3419586f70ed5014e0d3893900a2010c328800f001606bc1c2876b00a606b408e84350dee07ac195830b0ace0c220f5c00b001e010c49c81af070a1dac32886f7023a16942d085890d9e1f1c02082a7057e0b0c16b81eb15161c0c54741eb808219340f580b1017e08a4644829c85af26b438189b083d70e2c021817f1ca623540f542c394b61c0c52f41eb808605fc161895b03d600c46cd42c3863a1cca15fc00b001e010c49c81af070a1dac367804102fe28bc49e8a3f1452290c4c986051bae0afc1c791fb0ff10afe4c98041145e02c405c8da3273e2442153c00f02a21944391800b008624e40d783850ed6010421181e30b6a097e328901f2162431c1a5802d041b30643cb411d8ca2003c390832302b2259c0b2811c80a7002c0078043034e24e40d783850ed61f1c0f180510ca2001c32686350c1a1744390821b0646056402986f7034633549008545106a016c07c91bb17c5078e021800f001606c40dc838506a5069e02880410086003c00583c3078a0f1c3b681a703c608340d6829104be086e02186511bd61c84187821a8523010c007800b0c220e8c0dc425f8c1a06e45ab846a84532824502870313d9086e3288e3d0e0e123c0e9420d83c60f0c3b5876d078e0f140208043001e002c31a820d0a7a086c92785d703722d5c1d18af28437069c0f18043041a167c6f583c3078e0f1402880410ca2003c00581d9035e2d5c1ce83a301be1704247896702121f647c6420d87861dac1e280510ca2088c1064219853639220f1c3c30eda01041d783ab08d5069e1e1876b00a2010c0d381ff02ca06b20d3c3c30ed61db41e280510082010c007800b02ca06b40f19201034e06e4306861102b20e9423541a7878a0f0c3b683c700822d5c0d341e387861dac3288554834f0e8c23541658ca216ac2aa405f8c6a05f202ec04303f2003c00581e280a3059402886eb00ba1db402f85ad035a062456c86570082010c007800b034e0d4c1569216834f01740d3876c83c70d4c18581b90c1a05620d3c0410b89032e020854280bf01743b6805f01961e8a0cec043001e002c0ce40cb80aa0104065419d87460ab20c4c0410086002c3268dc480bf303402e876d00a2017c0ec873d035a062404c80970f4d066e020842305420cc478b418980821db4003864d0446018c6cb80f91a6a198a0b2c73500a103e60208043001603360fe80d880bf001c020805d0eda) (q (ReplayFast.packedGroup 6 0x104318411b801e010c005810b0372014c02a811b035a07e40ff81fd0c3e030c18481310cae1f2448382a115e904c6020847e8237003c021800b021606e40db809900a6014432885a30a4e046c02a822326f2001c2d685a92352010421185a30ca2088c37c873907f20c3c530813103aa12bc19881c9085e379c86f41318082108c115411b801e168c020863500861934574815518e6143a085c05300aa045c0858613035a04c408d8b2c8263010c085819700a6184c0d6809900a2010432681310d5e1ce41fc4131800e16a42d680550082088c63c80c91afa018c12d890702621cf417b41318ca21be45858f0e8217014c08b80550082010c0078007001619340d78deb02620c2409986110d5e1a9c32c82bb0cae019c0c7810b03a20392099c053022e010c6f5805502620c242478099035a16b42d4812d02661de414f41318086010410c83c70086014c08b8deb0082001c32681310c220ea41d681ad091e16b4355865921f2019c3ec827e8267001c2d685a923521cdc271834b204d04c61e3804300a6045c6f580410c9a028c1d2810b0d4d045e3068de28217014c32c8651000e1ca4247865721f2019c483819a81470104579409980a6028c36780988187042c020836b00861944061410b8086003c61440c383f207fc0fe83090581028e05186cf00a6088c09682f7018624ec50a82170b2e3f847ec82230d9e0bdc50a852d00a228942f580411426010c003800b0c9a0d2c1678831105a219c89690fd11b6042c7ef84770ba616d40d6850d0b5a105c21191a91fdd042e1a585c724a6146c132845d0eae0e6426c8c0a8187028c06182df1fb1030e1118fce81471b3c029822305ee02640518a1505c20b9c83b40a380a61b3c04c812d00a2088c17b80a3018614cc2988c4900a604b402a810b022e1d12096c0430ca2003c29285d11bc6148a08bc93b00a6194408581ad022e18343088728822f1bf40208a1300aa010c007800b022e186454a81b91322289c57c812b16c9045e32887730e51042e02080070b5a168c21191a91fa643ca051c6cf00a60154020804307a6028c6f581f522ee1c5410740c39416290436b8a308133015400785a9013206b42a3899b0e89028e02980550082193418783090e2a24d204cc0430b5206b42e8854680a70144021809901460e9c02981f306120f34196832b018607f40d6810b196a0a52085c6510dea3f9465a80430ca2003c58581d3032e076429281170452042a08bc0072331042e1a580411102409c87290ed1e72154c0ae895081870c3c3288eb907be1c82029c0a301320144021865101860c1408586f300a60a547f28b0b032a0792085c0990146010c0fc814f01860c1437e81ad0b12010409380511b82088c2d3810b05ee1a5c3678d9b006200bc096872d12a225244a1895d022e24a2096cdc100822a2c4c08aad14d62b1c08bc5ff0be6222a085c0a301861bf4021809903f206b42c48041029e22040fa83a700a2194400382230dea363408b939f037e018c48384af0215045e02080a30132053c44080510ca21bd46c6804303f206b42c481f5024e001c32682230d56045c03381390f920c943178169095e1f7450989eb121e1e945a741178082028c04c814f1102014432886f51b1a030c37e804303f206b42c481f5024e0e9c0bf80070446067c31482c50062018c084807903a2042c0ea832112e605a408b9147038d042e0208fd31426288c507832909b6216a061c043013207d4020864d0185028e04c80410086003c32680a303f207d40aa81ad0ace030e1fc88e28147026402880430ca2030c0cb8613035a042c37a80a30b820a545858fe48147042c04c80c30c2606b402181971aa601441fc812d07a22c2c051412d8ca21bd4020888112ce2b3c2d38d8d034e07ac0988a51155a2abc08eca190da601da085c0990186184c0d68d5300a2194411182f71b2214f41e885c107f2259c15f40c3813201440218651001e002c11180c305ee1bcc08581ad0b4e04743af81b6823b40d434b410b808619440ff861f1c7a17940c240c381320144328800f0dea030c31a861f0c3238f42938967030a151c09940c38132030c1d58051035a047402086510e461c942d0869f0259030e02886510132042c06181ad023a170414a81e396161e8208ec651001e0fe40f18527023a2abc55887471549042e04c80430ca20654085861f1c7a0612085c0990086065402886510dea010400581ad02161c8c39285c10ac20f7c76180db1af207c61118381012e261a085c651001e0fe40f1852712ce042c08ec0411ad502660208043001e002c3268099036206e457c8377023a0d4a04cc09907a2014411186510de60bdc14a8fe500a202641e886510de6088c17b829500862c2c0d081e5826e074e4b4893e814719443798fe51fb20d2c3424099808619446f580990146123c39281e503a507be16e8ca483cb19443928043001e002c1dc8611035e02341e181d88147010c328800f001607c204cc0510132010c6f58651001e002c05181f3061e07940d7872103a20ea470284cd031d04e611182f7008222044da8b1f03a9028e0288099008637ac02088810ca2003c0058223091e1c9405181af01120ee410d8967035a40cc7e39029201e169c16e90f71fa5028e3288725091e014404c80431bd6010444082230342) (ReplayFast.packedGroup 6 0x18dc020864d0d561a9c5ae83ad000e002c1118c950cc201540c78c7f08820a2c3b3831880a3003c022863d22ce2c446af400f808a1b0402880450c6e0104021800f0c9a1a9c3558b5d075a01dc0fa829d056e022c0aa871319ed00fe4998909007e26ca045c0450c6e31cc67b407780a2010c00785411bd5017e0208043001e001c005864d0d4e1aac5d283ad06a6077c0d791c903b1014602880538d820112028c05300a2011431b80410086003c005864d0d4e1aac1d687790ae6017c59a84f908e6175c03b405f8082193435386ab075a011431b87790e2646ec68a4053801e01440ac80530082011400586c509fe03640d280450082224a029c00f00a205641978045008218dc32686a718e63452028c0450c7a014402983d502f9014e020804303ee07d4022829d112501460a3804303ee05140fa865100a21ca402980c480bb0b744c44053808a010432686c50d4d014602080450c6e010c32880070c9a02346878d390d562e9414e81df056e342427a91c90d2607643b681ca808b010c00780450132014402e805302b205bc74b405380ba010404c8053008a010c328800f000e002c32683bd0e4a022c04983df00be06b43bc814b0b5616bc0b283a3033a46a40d784730b7a35e202fc63526de017a049c0a301170264328805d008a0ef43928053001e46ec0bc81930c6a16bc5ae815f12ce2b9415f405f8086003c00582910c2247a202ec053008219342878045065e0144021800f00160ea4184816f028a06b430881b90362059c323405181320114328805100ba2c4439087250752022a02ec051008202640298043001e002c32689e700ba017c0d680c302b206e4308850e80bf01142d885af12c50176022822302ce2d8c02e81ad0b6203b202ec09900a2279c02f804480a302640228043001e01442d581ad034607e40494051808a0174028916702f63622028c65100a2011402e8b110de60c3c04c83c501120cd4064829512ce436a02ec099001e194429180450082010c005864d00ba16bc0d6818903f22b6c0ac832f19220ab4357405d808a032c1e383cf07aa01746c481ac819702640298041001e193457580c58082010c32681f903ee148204cc0450082010c007800b0c9a16940d686190c1a185c0dc8af90d5d014e02280410086003c00580530b4a06b430c860d1c9201de57c81b880a70114021800f00a616bc0d681fd01f2016c049817680a7011402880410086003c005805300ee01542d881ad0bea03140fe80f9037239245c1861101322b6c1de40998082010c72481f10162194437e8729074a100c184835d06fa049c065877f021604b404c8a6f0e92291a03bc053008a01040218651001e002c03b87250e420cbc1d4830915d207d44598b350c2206bc20181ad03a205bc08340778082010c005810900ee07ec06f407782120e941d680768213014c02280c900ee0cbc8bb832280ef259c03b40c98086003c00583f90ef218440dc407780a2010c45b80c900a60114328810914a22ab408d8c630de62a44368807682372ab432886f50239042602188b700a601044408045001e002c2ac81ad03fa06e42e88550819301044408a8d155e29b45208ac7081a1c14863405380a6059c044804500a201040218651000e002c326810903e61c9408d86af12ce0e7c4aa83530dea0ddc1ba8131035607f40648477035a467c2d58b6d052a01ec7bf41318082014c0448045001603645c186648237010402183f907722be4724410980a602240208045008619440fa88b315b62cd43908b830d3e198a029c167011202c402280510082010c0bf85b1035a17d408d81fd0cb239241cf8af90d3e25541a9835d06ea014c0f98c91024e1bf4065877f021604b404c8a0f133229bc4dd810913a904b6020804302fe2a3c4ce8a13137e04244ec410b808605fc4d18ab11432277c4e18109842607b41cd831f05523542065c041151a29b455780998b1a082a029c045001e31ea022c0510082010c003864d0446014c02a8109008a19640b3825b0cba1b8c04c809d0236217c0d686910b4616a439e8b4b0e7214dc09689a70956052440d822a8133014c0228109008219643268ae50d550116084809900a60144020800b019606b42d4810b0262037c39c80448263042c021839f15f217940d081e28217010c0ca81ab0ebe078a022c00f00a6032c0d685a30212015464881550b5204b4003810b00ce01042118b0f0089032e003810b00ce0104211810900a6015432680cb19221c1c331813111da1f2448382a1145e24444f680bb1e062c1419841318212014c02a80cb19221c1c003810b00ce0104211804303fa392457c81170ba2011624780450335032e084805300aa010402186510186032c724811b15f21a7c08b8deb055d032e02980550186001c08580670212026402080cb11da1f2448387d90e6a3c12085c10900a616b40d686570216046e0208043001619340fe80d91c922be43088cfc8217014c0848657008219340858e6f06a5042e084804107460e7c579410980a6010c00780070016042c0dc811b026606b430f810900ce195c098410980a6042c08d813300aa003c021800b037206b40fe81ff036e001c32e825700c6063c0e881088267003c021800b03720104003864d0b5a019c39c865907f21a9a08dc05300aa046c32c91a7056e))) (q (ReplayFast.packedGroup 6 0xbaa1c7c379098a034480b438181a242d21bfc06920f90de621f90c901a309dc792806901a24bc41bbc43f215503461bb92f1087e41fc1bc85cd069a0dfc41b81e10af612b42148d7708be0d0c430886522161f9488d88dd07ea0634649911d01a21d521bfc34d087e3eac21f881120310de61a685cd087e1b8c256845f10ca446c46e8bd921a90dde9788373887e42da1b5d17f22c90da60de811e86cf17341a792d286cb17341a7913086c309bc442435b863a41f218dc62716ba225218cc31905ba0c6a1acd0af1ece3f649809076868b099c4a5424d849a39f2055c0ab18450d0e23e911123c10d069488207074e1ca2198cbc115e10ca606e9016864f0b7464943238d9604ba190cbb50cc10c7e16e92aa863b0b747ef431b85c2420a18ccd411f9d0c3611f924504810bce46c848107b202ec04240f5895a03d2174c83110320d2c13182cf04ce0c3216dc6c902ed0a0635e86690f4e1a3c140876a8597379c99941438d9605da034c14307ca005c03480128133008c04c42c789ee12a2162c6c70d35011e012804685870e7c1a941d7892e075a160d21d18990afe1e78c008573120435c42af8baa38d20d5c3e903550aae2798c52854f18d46d442a18a621e6a14fc52d0a0d0a561a7881085234714053404782ba011a0e3cc35038d0a2e2e483492272235c6a792c4850f209c41d427f80e207ca114c4290451071e0fa81c684af2c1472d424b8f3a21a423e8e5723c108de3138c250f4d08ae6d88d6683e70f8c0f9408b837e022a114c52903cd02460488522842f170c10b8d5884471724967421b803a30b210ccfb50a52102423c8be0842f14a46664211803a08446fe421389363992107c3e71bea05ea105c499098638da0fec01d093249c49938211080907e60138f1a83e7006400941f185ce4dc20f6c3bf0f4d07a60118c5c825b11f495c40cf8d821352063c52926e1024e23c87a680a7414c063812d00a607a48288093019d07ae131925f1981033e82c80cf0a623f2a067d1d924c61d7444140938126415c067904283d301dc82c843b0b8e32e49a08fca80a704b482180c720aa014c82c81e320ae4edc82641e38d960422096d053018e078c821904f025a414497e8fca825b04b46589058825b0f94363812c83c7078c82a41e58d96399a0f1c0c70d960fa482181e320b241349db81d883c7031c821904f20a61b2c1f4812d825a07660bb905683a7356475785c280f7112c03d407784ee10ec03b40538d96057c29f810b1bda338422384450d02014c12f8e0883971b8c7538bee80bf1b1c02f88370af61a8c9ce41c990fe4762003c0070b6d071e00382b88357001c8fb41a7800e2f220d1c00718ed06860038c56833f001c56a419d800e2dea050c0070141030600380c08337001c1eb404f800e013a0cbc0072355064e0038d048323001c5ee4189800e0d920c2c00718b505ee0038be882ef001c933416b800e2b2a0b3c007046d059600391dc82bf001c69e414f800e2fb20a5c00717e9052600388e6828f001c3724139800e23aa099c00722e104c60038ba88027001c009412f800e194a096c26f023b11ec7448529181247f43ac82d30a7101462b9811100a1046e0018c2c821730ac5e681e88213001c1f19266820f1e8c7139324818f416c06390530a364132080c8950c4e22045a68b5c81f3189c946931c818f031c82d40ed90a6039e12182670f4633bc3d340c988f60d52063c0c920864154073800707d2499c06386c9074a04bc04540c9a086415406480e7a0ae033e82682851f95032606490430196416482682f906960b7c33486bd019e0b2c66c882b108e392a067c70d0e1237fc2b88bfd07f2348a065c00707d211ba064c65520a1031e98e871b0c4d03161258e4b1665030e3348e6281470b4c8eb409986962d82049c00707c6316a046c2670f4d022e3d1819105c901fe10080d680f70064033816f1d0101de00383e30d8e1cd44758c390cca0cb46d74069802e0954371844322da10e4063932a80bf001c07340418e6a01049ce4055971e356463182550b86112c09f8c6f0a2a1cfc27c806880a7147c0f48df7273a184410e4051800e0f6a022cded05e24eca021c01f1859010639283a923a60c2201fc53d1745003e0038e6880173b2403140078016011401f84f5000e13e4031800f0c7a3b2201fc03f0082014c32686ab0d4e0eb40058d31008900fe020805300160114226850080170114360800f008a18dc26b80410086001c005864d04461aac3538b5d0dfa00fc5c688a9056e014405891a7079a0154044833312ca197c27e8c351b06017c03c91c9014e23bc0cb866f00ee01ec3599257116a23f4996892480f7328c02284d7008225645448abf0bf22ad203bca7924ae245a02fc0450cbe111427e800b008219344b284730dfa135c111828716b61db40a4853900be01fc0b582c7128a29e448b8a7b05560f2a02fc86b144100fe02280cf00a200fc03b80410c9a1aac00780450c6e31e448384f500bd01de020864d0d4e1aac1d6803f03be2e940228043000e198c27a91c90d260c9a01fc0450082002c326803f1ba611ca01fc0410016011408086370c9a1aac3538b5d075a001c1118077120e13d464a866126c201540c78c7f08820a2c3b3803f02923dc403d85e706fa206c5084077808a198c27a80450202) (q (ReplayFast.packedGroup 6 0xee20fecbab03f9082e10582108157089405543d180ea0f42060c453018102f621f80bc87b70444213405f80be3e6a11ac1f7031d017e11a84bb00be424406e83da80bf12ec83d80dd20fa171c7e7805f20f2359c44181cb0a55017e06e907d04ee017c790452b9a163c82202c5310809074e2e381d2868336ac1a04521a2962eb2080c6bd0cd204020a6c5c7029a3b6225dc23520fe12ec29084b30b8e117c432912b0a5641e46b38fce8a57195484286cf276a12cc08492630a520f5a290c4bb1836067483e44bb846a41fc25d9079267e420a25dc23520fe41dc25d908320fa0d2c25985c7115d12ee83b84bb03fa3d6a25dc34b00560ddc0eb9080846b08d421cc43f20f508d611a866d087212ec60d45198342306a11ac43920ee306c83e84b30d960424840834b046a3d6c00e851921060c6417b87670eb62e2c672852905f2044c01945198a7e0f5a288c4510a1f18dc277831a887310fc83d84390d960fa428784bf20f9143e283908120f200ac06488612216229c83c8507210211ec21c8e11210638c47e74507834210e621f8c1b20f503e629484388117022c07c4235890208d2280c4b318d1131e24981d68923131c24844ff8d96130a0e0c26d038113f620c841b1d9913a62518dba89cf195481444e58e6a4c92271c02b0966385a270c2cf102a3a6a26ec02709b71e5c89585c724a6105c89d44af84ce12ba26cc1bb023d135e1a59226899b0d3c0f544c9896610bc69941d78d7a075a262c66d0271130e1f384bf8cda04ba25ec2df192512ee365815e897312cc47244b58b9a44c2257c49b0f4d07f633681fc895715fc39244a786964b82157c4990baa0abc322862c89430d2c1379226893f322c88e44958222003a249c66d0355012e011804a891f007456f448d803a116223ac0232609012e071804a842300249388499042211d2245c0dd0395120e2e6841e88ff19fc0d64477800a3432239c47b193911c62e6938d08f211a2237d33b08b911b6013821881a70014167912f106214a443380d288d7043c0294469800a00241a78885109a0632230c79f231d11561a58440889b099c8b4444986960e4a1edc3db2111111e23e8c9c88870d2c1bb444185ba4b8221dc26d161110e61739372886b02941be8d24811302240dc442381f6005471f442181f60054030441f84da2dfa20ec1bd0b96207a198c33123b50c861908662881f06e432381b0881b176c0398637099248e21d8c11107611016170937087fb14c489a43e18b9a0f821fdc01908b10f868f087e922610f6e01a909887af33846f6876c8293052445943d38b9a4b3a1ddc3e902220eea02bc6cb003a044c019853b00ae2b4c2e881ad0767127c25040578ad60ecc02b425f888a097a1e8c1130baa0fba1e5c6491062237c16893ab0ead0f2642b886910aa10721e0c6c9077b14f45fb43bb80e6004a0cfc3e9033d0ee627c8bb716690ece2228434876315cc569439b87c600640a584a300d603ec6a243998a522fc21bbd14126150dce1a685cb226107b6298926a83d31e641398819110904d60028009026a208a01fc66d00de2fe41f7803f1d5507862da88fe829348dc59a410d803a069a059c79d0165034e8a1845c815702ac75680348167220c434843b1a96356c2a684ad167902ae05580350a360d2c2e38b971fcd02ae85e851b0069017e2e381e8807314bc735937d0fa200e43ce403d86ee078201ac43f20fe017c01a843f1ede09b422980d31e6200f401180251f56406403881f51fc20b74117880321fa2b741318293067e22cc06b92bb097e043201ece931fc100d601a932308a6034c01a805f003a05241cd843f203232ac40390d11a363f8201ac3b1015610fc85b8f6f08fa09b468f8c23007a00d46c540ab80be0dcc1d880ab087e3f8416e8312815710fc85b8fe105ba02ac80c845301a6099c1cc80231f562fec059857703d90e66133809318450dce21f8fe1216e4e0c86840ab804a02aa02fc43f20fe114c029805f073210fc21d88351ede09b41b98890873310fc1a490d116560dce16e8fe080bf10fc229805306920e641d883b306e63f8416e82cf106232ac01d901900be4cda1d9c43f21aa114c9a486690d7a0ecc7d584d116322d3418d43b38692341c01188df091a4cca1d8c45301a60e6e21f8f308733114c029843f21a2463c40c936d216d0e0623e92108397072c06090a886ef35c441b40c184ee01a41bb81cb0182034621590a481830344029837703960f9406090a5071e3d9a1bbc377039701a40e540b5816a1eec04241cb84ee072a1adc34b2615072e0e580d101a6414c21f83e5216a41f405e80c11eda09b47ef835b0a5e34720e5c0d3087e4322069c27701a5062631e84f90311034e0698381039610fc1f280bd01823dbc23e834b00d21b8c83f84ad12550e06068806900a5034e1c08fdb087e42dc1f28e750696034c85c818521764cdc90640d3869610fc73a90b7050a41e400b80d31c810e06068904f070242f421f90b707ca3f6c16e8e7506962de41679013105a05ac87e8f69072709b4131438f8b8e11f41a191571be10e06034907885e700a47278e21000221a440c87b305e50bae403851c81a309dc17580d121510dfe2978379869a21d2175c2eb01a20dfa175c379070229141c780d1219a03441bc805f219e2fbc2a68b170e12) (ReplayFast.packedGroup 6 0x62c7808fa508b23e0417084950f0a4dc47c444958156118e021805e88b301447d585311f01062e0c58fae816738a4059429f80a23eac2e3829f1e824784432912b1ace3e0214fcfa31f02028e0288fab0b8e14bc6b38bbd11063eb441980a3257d062e0288cb11f5502360288fab0b8e062c23c84631f5a023414f42c18caa078e0ce8fb0821b037431640f98036159a028c43f1f4e2fcc21f8fa700a2001408881131f123e8c7c78f81005a0d340f7856700bd01467c0805103c63e2478080f91f5212540868f4119560b0440c845900bd12560288f01087e3e9c0138fa5092a3ebc6968e9a892b03e42628fa881f30144780843f1f4e009c36583e90f3a215407c8fa51d36399c30040f980a23c040f18f891956206421f8fa7004e00043e586cb0582017c07c801d1e8211662248fa281f3116401980f91f5d0b0621f8fa7004e007c2b38fa283c73e8c674843f1f4e014478080270696078c7d2853f1f5e4cf47c041e39f460d2c1d885b519d214a42b9843f1f4e014478086cb07d210bc0f181771f59078e1fa884f11b633043ab93a11f5d01460f18fa503423eb4365843f1f4e0b047a0827300a23e2401684951cce3ea2028c3b100a23e8c2da8faf069607aa24ac1a11f5a09cc21f8fa7005a38047c7866d07a10b060f182c1097e3e22160c495058112fe0d08fad03c63e94365843f1f4e0fa40168e67097e3ea2160c3e919d20ec40b582c10bb9078e00c84591f5e1b2c01985290c5e078c7d6462f9f022fc47d1462d8caa3e9a036c06d19650d5e1a483568c57061486345d382a2056491883350ba516ce01385b28c53195485f4627866a0ce411f41c3821e070a312cf6b00563d02310c02d0bfa3e9a30fca3712a604ac4d246178b064cdc2a88a92878304441e0458589fe05842e78584820f356422593250b52041a246c113091904a63b581288c2714f498f4607993e3fa4599447f85d2171c23f46039e26052c78d45b380463e9a194c603202a0ca43039013202a030421f90190c2611f47a5801b0b6638a42b346138e4e3ef2303d0072026405421f90190462037480b8607015640740c2901b0c230d2c5ef4609887e405432a81a1203d181e80a86070c07180c80a46079962404a301c329157a09dc714843f01664062300cfad030a3eba2ffc2851f0117f60158029202917ee47780a88bf310fc01a90c8893f17341a6849e8beb47e47d545159bc242ca0fcc1f920a10a867ee82a12189111600c85c3089614546198445095103f614c80fc877b03ec00a806b0b9a0d3c1de45f380be10fc55e908c8be314bc965446f88964b221dec6250376063440f87e504ce2194237419f9c2e1e743cc819e835303dc55b419f895a21a440c81a9046d03362ef80cd0bad03fe03886c9033e07d42e883bd035a03fc4b544c587d213122c5c7990f3a1e4c40c88690f6a162a2f7cce90ae60ec46258bb303ea1772074c5b501d117ae00d85e104e24e5c126420f8cda132c10742c58e6a1b1c2f2801b0eea0b141eb939d0e460b4c29487ac8b1b0d2c2c642ed85da094c11d45e7874a32622f2c01b23a609c42a38241049e3a3a066c06d01f6134c06645e3970e1be22f0c2512379176e12a8b8f0b86356422586ef058e199a03dc255171e112c7f9807a8ba70ce411d45c1889609543f985c31ca236622dbc3e90b6d16ee60187f30627099c18945b985c214c45c545b78222065a2d9c0bd032516c603591948b5b0fa463787f30b86044405045ab85c214cc5c545218eb614822a3c01b0a8d05d612a842302e9111631e84451d0110de61e8e47086d136616984d8881b05240b08bc50819169e361824f051d06a623c81a8838f01c40e343459b6a1e4491387cd0f620d122cdc53103910c3600f93650619166600b81648b2f173488a459585fe1eec7224593873e09360c782710499163e29986de8aef005c12a8bdb0fe50ee609f83b882eb005c12a87f3171e472c2bb877b066a05d2295c2550fe62e3c22585c31ab2394463644f580e2035c0fa8e3e8773005c12a87f30896472c3bd80648623005c12a87f30e6a472c7058310851b044c1464109892614fc72191a909ea0424254428d803e01d42ea852b051a4d941dc81b681231b2c2b980908293132c3d581610422052207ac79910321e74470834b0b8e03d470b43b586964cf2172cc0d264a0ed417240e5821e013a001c003087e13446508b19038e0394949458d8d8e1e644188ca505a20b4c17e93b30b8240022c5c00307b2120446c82931d4a02122c4c01f08b1161e23e8726838f07d41f28ca109a2071a27cc14909f22cd22c2c4cb063516063f99233171d15ee33685708ac311f42b04577847a472c3bd80608aeb09542aa432387d20c8a290c52106b515c61f486cb24b915ae1338e00876f329416983b70481159e3cb879306961fc2156c7750559159629493a68a830a0c2a092be8ac30d3c2e6910e8a8319a42a0455990a6219c2ac455f8e6e1bda2aec3d90f3e0bfa2adc5b50761156623e8b7d23c115563d18bb505c9151e138823c80ff0a6c03f407b80f612ea2a1d38d119e324a2a0c6bd1c9514f6313861b263914ee03881828a5b0b7c253452b84824d6418688a3036d12ee12a844b168511fe433912d08ba49548ec407b84aa01ea213c01d08fd0dae1f5836a8773007c46642118c7a))))) (q (q (q (ReplayFast.packedGroup 6 0xf9c0058053008a0f943258231030611640468bc703ba078c12b81be83c7193c1a083e907ca192c1f3830907521aa427884d50c1e07369a489a8837f0fa432783e70e52177c9a48775040d060e1f3800b00a601141f483e500f200c42c1830f0aa227f40c180b101f603c20c1c3e507d215442c182310c9602340ee8e2d134903361f3800b00a601141e280cd18ce0fa41f380ef8bbe0fa41f3852a819b0f1400583cd06a201141f483e70062049c0b680890dfa0c1439d85df26922aec4ff8a571476255c2ce838d01dd02265a98011013a4ac475a400b808a00441f2800d0c960f9c0058105020603ec15584d5178e2c14307861b011202961f480110c9e0f94006840f02b21ca411881790aa2187a005c00b008a0fa432783e5001a01e401880a50162035c67881fb019a0c240e680f187d20f942c18551123e28dc15280f1072241d43df40cd87d20f8c0f192b70a89029602283e9002200341f38015014a0f0c1e283c705e203341d182ac819b0f941f38bc707d200441f1864f001a192c35484f109aa3aa4582860f0a8a103c0ac8729092902961f283e7178e011400a80a507aa0f34066828901aa384c98e40d580ca0ce403140cd87ca0f9c008800d0c9602a427687c509aa3aa40c140a587ca0f9c5e38045001a192c00a80cd04fa2f2c05283bf03a2186c738818e819b011400883e5001a192c1f380cd09aa3aa43078182819b003400a84ed09de17ec032400b808a00441f2800d0c960f9c00a80cd01aa06fc0dc81b71d5207441488bc709aa4ab4276806500c6002c0548339057a08d2148c011019a00340df81b703a2192c02281b91d52035448683e907c6005403c80b1098233c40fd81ad256e27e499b82910152078c0c782bd09e9078e0f182c1053e125a148c3e30c9e0f9c252866f24ae280c62386bf1d16063a0dfc60f032b0fa41f385d681ab00441f2800d07ce041407d82ab09aa183c0dc40cd808a0fa41f183e50c960f9c19f80cd020a03ec26a808d178e2c14307854513fa27fc4fc8505218200ac8a240cd808a005406a83e5001a192c1f380d7178e03340e88195015206fc35483a31c2601940318339046506fe0068cfb0d3a4c74144419587ca0f9c00680d707c613b4252853d09a90336008800d019a06c206ac00d05560e840ca80a506ea0d4a066c3e5001a029c06b87c4808b005402283e5001a0f9c1d582ab01aa18740ef8ad109a9011600883e5001a0f9c0228105020603ec14e84d5073e183c1c281b900a50116008800d05220114269860f174a0b0c0dc40458d420fa400883e307ca003432583e7002a03345e392ad174a13540328063001613b419c81bf02b215142fd92b10d1e01143b540cd85220fa41f3829b019a004429d4291802a0f9c00683e507d20f8c02982bf070a0a4414d86a10c9625ac2ec8d4926864adc2d880a5099e1a422d8c3e90c9e0f9c346827d1d16157e9a4842285232e9426a84ed05210e163508293095a004432584d3169a02340d287bd0709125624a8496844f0fa41f385df2692089a295d349040d131618e90a8892f0fa41f1864f07ca1bdc30b442387d20f8c99b8549152d081e0468231040e22fa1c2c15904610cb61f4801107ca003406c81590c2a15f204ec0fb0022108404e8385255e0554196814d06150e16006820316a6036219ec3e907c61512196c01102da0cb40aa433b87d20f8c00683e70a7240043b28385192d0a7e1f4864f07ca0b0414f87251c7a15fc7238e3285830cec19e8420839b37941848011001a005424b82c109821a741f1864f0c960f9c0c7842305e20af40e68af7256e1294348855f0ed5125e1f4864f07ce125a25fc3e90022193c00683e703a206c424bc5d716aa183439444958016197471f445987d2193c1f2800d01f6319c06b814d1606379219ac335074e2e9416143a7802a0e9c14e8103056e38fa1d3c3e90022193c1f2800d074a1dd41d585e70e5206e42d192ea866b0fa4008800d07ce005414c829b019a063c160c1d10fc216c2113ca1f138e089c4f0429f865e0cb421041e3866a0ccc210418b86fa16c20a6c00d074a0e9c06b410da5fa3f7a051ce2521a900a6014808d9f46078c0a68fa5021a3ea404683e503160a7c02f8185015502360288fab021a3ea42e38fa3029a3e947d38f811ace21f443c8863100247847a080a300be0b742f892890caa023421482431f624b247d741e39f463eb40288fab03c6017c0a68fa5021a18447d441e3829a3e94086829f1f5105360868fa900a23eac0f18495003e05320f1c1e303920f8c7d38655030a3ec20f1c2c11e020724367810d08b2078c24ac05f039204347d4807701563e8a22cc04305823c040e486cf021a078e7d38fa3092a2fca0e4cfaf021a3ea416084590391043624b810d01ba3e9c1608f0103fa075c0138f411f46110c7d6410d821a078a24bc0511f563e9406e8fa725fa3e02160c2c1097e3e8a160c5c308f2356429482771f4e01447d58f890a56017c2628fa9092e0f747d68f4104ea4a6c43e82c111362f547d744c580a2074c7d544bf80a23eac00c8d5903a614a47d480e507ba3e3c7c083791e8112567d68faf1f5212fc262849500bd13162ff8fac897f16cc0288fab1bbe3d0224ac051058a3eaa0e4cf010b663ea40288fab1f0214c402881c91f5511667d186cf0182) (q (ReplayFast.packedGroup 6 0x255c0ee81191f9501fe008800d0c9631440dc4067801601141f483e300b601940319337002a1cd4033808f04aa0922032c3e907c61524032873500cf193c2ab872480cb0fa41f18d2680c70f9c1f183e9001601143c3802900b61fcc1418063216e432490390d080c70f9c1f283e307d2192c03280632165019601483e507ce019485f91ef218501961f483e50c960f9c031c553152630f43ba86af160a135202dc00b07d20f8c2f58271049a019c0448ba50a924cdc4fc8a4f04ba2772022c00b013a0194325807f008a07dc10283ab075e06fc357404580ca0fa400883e5008a0294031800b07d2019403f864b00220f8c32783e5001a005406a81591caa0544153823d00b615f404d80970c1a06c42a280ef005e1aba077c3e900220f8c00683e7019e295c54b8a7714ce0fb413c40d58786192c20186ae814b018c082806500fe0f1c00583e900220f8c1f2800d07ce2f1c95884d502b2054c307861b073a016402d8545014a033c0e78a6714ae2a5c252827907da29da031c3e900ca01fc046801107ca003432583e700c605641d283a9073a033435484f109aa183c06789ff135202dc49040cd8c961aba031c065002a03340b785a100c5033695883e9011a00441f2800d0c960f9c2be860d019a033c0178b04819f06e49a440cd950e26a405c892080ff004407d8201029a056419685a502a10196006806501f601fc044c00b002a09c4126818b0481019600580650112027612a85468113193c1f2864b07ce0c1c3ba87290d5e1aa458280ce80cf002c00a8271237e0932032c00b07d20044327800d07ce2e94017824d075a0eac2f383070e5215e40ca81b926921cd4211402f80162e942c9400b87d20044327864b001600bc04e80b100ca1abc3538ba505760a740d283c507560e7c39482a700ce15e417883e907ce175c1f383e900220f8c00681b92692400421140678016193c032802f07d20274058864b0d5e1a9c15d81a50e52004414e83ab054e0e7c1e283e507ce08c41d392eb00a607740e64065813a02c401787750ee60334081806500ce063c06a83090111035601780cd0ee60194082816f035902261ef84bf0111019e1f4864f07ca05b40b9873b065e12aa032c02f0ee61dd404e80b107d2004400683e700ca0f341a98067060a0f7c04485d7037102261f483e701de014a033c02f00ca005439d808900ce03343b9864f1b5a1c92032c02f0eea0334081818f002a02240338773001a019417b80d51bde37b2032c02f0eea0334081818f002a0224033864b001601943558773013a02c402f83e907c60f9400683e701e6060c0568383089e14e419e8144830702c402f83e907c6193c1f283e7188e37bc37c8145a66e285c54181d509661312079c1d1274a089a044c0cd02060414325800b00ca1aac01787730eea0fa41f1800d07ce005435e82590cb2063c2eb84a501aa02240e893a526920cec211408987d20044327800d07ce02b417d808881ab4b648d840cd8c96002c03286ab002a035407980cc81ab192c00580650d5600bc3ba83e3001a0f9c00a932901aa063c63f86c10d7a1292044c233011103ce325800b00ca1aac01787730b5e13ec0d64089836e157a032c02f0ee61dd404e80b1001a005414e82b7056a02240818065015216bc10e409d80160fa400683e70062023407d910701b2027459a814501e62f149a48920828b0274005800d01f6036432580150d4e060c0a280cc8307192c00586a701f600bc3278015087a1c8a079c3e707d21a7c5e293490351027600591070536003407d80d9005e0fa432783e5053e0c246f28335160500be00583e907ca01e4018802f016203ec883809d0b060c3c2a88a85146e247c26f80f30f7e23c4439818315661a7c07b8aaa830718141ca915b0caa12da04ec00b005e441c14d8299001a03ec06c864b013a080c0b7816d031e20f40c186a709ee06b20c1c02f0016003407d83f901b101161d4818302b205bc3ef402f808a00bc1f4801107ca078c0b7816d0fbe081c1d783a902b1081e1f483e50fbe004418583f902b1078e01783f9002200bc2c8804483070ebc1d48150819b018c32d8060811300541d6829d0206257a022c02f07d2023400583e50b0615441ef8a85134a02fc05c89fd123e0eb4081829c805f002c32586af0d4e2e9415d81a5053a0e7c1e283e9011a017c1f283e705e200bc2c18551150a28dc5298a1b0592131425990a6805f0eac1cf83e900220f9400683e71bb205640b7857d0c1a06e402991c52692081a005c3e900220f9432583e7008a002c02980cd030600bc044805f011a4ac40df8ea90c1e056418583c3073a47141788bbb2692131452b92cf0a9502260c1800b005e02240b78918805f060c00580450c9e00343258079005e02c407d80d7040208d435481e31cc216fc21086590e4508d61f3805307d20f8c1f2869d0bbe0be49a48a5712422adc13c83490a96495c6e88c372151078e07d864f0c960054354843d0e4100be0c180cd07ce002c02283e900220f8c32783e5001a192c00a8031178e078c0df8ea90c362d4c0ac86a90e4200bc1838545087a040c02c818f06ba37b499b82f713f2268450b8aa313820e5c3be82a31085081e52b89a9030225fa0dfc3e5001a0f9c00a81be83c70f9400683e7002a15e40dfc4d509e613b45f54183819a) (ReplayFast.packedGroup 6 0x4c1202ccdbd005609fc046404b807641f402280f32169011601d907d0073018c01c8fde807700ec85a808f009243240228f6d019e012a01dc0451eda01248648067219a0274025803b217d012603f80458092011485a40498036016403280c32196018486690c9012e42a2022c067219a011486480a500ce433421590a900360894797810d217e064c0244045887e1b2485f8fdf00fe040400d85e5216a02e43f9823d1e5e090c2178655219e1dd439a80450e4615342b982fd0ad2405a05cc07f003642a421f90bf04ce0d2c0348dbd244d01a612a923480cf08940338fdf017200ee0348f2f00763f7a033d0c9087e019c85f404b80963f7a067c09d219a01e48648225019d027603c807f013a4322052c0690149027608190b5021a027485f404b809642a2081c0f3020641f2079c0f3103242a403284491ed903ce082808d01e63cbc62f8abd217d04160798d071e5d040e854801f01e630b485f8dbd0acd019600e80592152016c080810321964324162806482070f8c99190bf0caa0614867410180c214fc24790ca81e7040c08080f3020709dc85f4101820241f400c81030186432485481cb217e195416290ce81e70404079907c8207018472190cb094601fa080c1011fbe016c8548103089613942224103974e0a1486540f1a0a60d240e590bf1fbe131407881ef193600ac8658ebb0119040603090cb0342016a079c13f0bb6432c030807a81e33db485480e3898a4b8a03fd0a9087e42fc07190b50b7601fa077c255069648d2071c3b9087e42fc6de808881af008c0464097812e41f406b810d2169035e06190cb01ae0b847ef40d7971614c47ef40978d9e025c85a84e901ab4edc86540cfa0fa033c79781cb217e4cfc1dc90b4819f42a47ef907d019e42fc01c80432169033e83e810d18be0ba485a40cd821e3f7c066814f007242d2066d0a903963cbc7b680cd038e0232066c2df08e902fe05f90bf03963cbc2028fde817f154c7ef80cd219e0c0461380bf2199033636390cd05c24b749af8882817f1b1c02d406380c642fa04bcfdf2152433429982e7012e215442887d1101220cc44e865502460494116822f059e0b3436e836d05520e2c6db4097a19a14cc1fa842907ee11e404b87a70f464c9433486bd04ce090c395868f0eb21b6a04bc0972195018e32a90cf2152043486481a100c6432a03fc05b07d23cbc1f586cb02ee01fa033d07d00b6019c8e6857081734bf485f40a5821a42fa04ec3e503963cbc8548185044a01242688100813709cc9ad83f7109e1ed487e8085198e098498580eb245a0e34566403b887e43242979353011a008c3ce8d9310aa153404d83f4807342a40e58f2f087e432401c803b05c2433402483eb20fa027486582d3257e3db4215852f1a2e1e7c419879d06fe0d2c1688b2520a6098c17e901704ce07d42e9403b887e43240e58f2f215214bc9b8803b202e20c416782cd1a2e0d2417e87d10f3a414c091802302b6070c046403983963cbc854843f2192131401c409da16a19bc112842b1e5e027485f83e5014a065c9a59351164d0296297808d0092008c3ce90cd10722314170920b2679027697e90b4812f0a14854408f808642fa025d2fd216a01e4281804b088a016a025cdbd0886432a024c08d1fbe008c26b80230f3a220c83e808f216a359c29785090bee153442a80010f5e3a447468267012e006c7b680e304d6026c02583f100920c941238487090a058c319409b885210bc21290be812f0bb43cb87cd0f3246bc120823d20a60b4c177824f26e633fc091818f202e0bf40ad81f702ad023e01180898f320ba203fd34b1939019e7ef8061216a14cc5f890a880c342a40308065a0fa018e18e8b8880c3018486786cb215219bc7ef806300ca43341a58bf1059e14a44188ce91ab2405c6558f2e80cb19bc03090cf003e14fc7218b8719c1018e00f82d305c2433429f85e31c85018621f862880b719548674059985a42fa022c7350e4a0ea49ce400b801605ea017c5832349003600a80130017005401883e307d2002c112800d078a0c541288627241e17848f1842100c2099c04b8549266e0cac19b81df12f627e4519894f13822a7410a839105461e042ce8245101e203490f878d02d20d8c0149226801b0f9432583e7008a016c033800d07be0eac066861d00c9003600583e900ce02341f2804500c615442c1805b0f0e00441f1800d002a26940ee807f150a02fc05c89fd123e00bc1d28a370256254c5b4805914ca08fc11e8c63012e026c54981af14ea0fb4827407f8016019c1f283e7002a01fc26a92ad020a0dba03fc3e507ce019c5e383e9008a018c2c1800b0aa2269402d8787002200343078aa7019e0e7451b812b02f2254a033c05b053603ec02d814d01620f9402283e900c615442c18079006203c44fe406380b60114006806301f6019c06b81fb08b1019e031829b00b5018e02d83e9001601143c380110c9e0f9400683e7011a018c01783ad0756179c1d283a70e5230f42d181171cb6033c30a8a5713522a1c2a581dd0966414a032c20909a9018e1f283e90c96011402d864f00c60e741d187230e52168c582857e80c7002c022878700b60f0c327806500c6019c31a877702f201fc0ff834080ff0f9c1f48011001a01fc8e280890b6a033a044c08d07d20f9c2ef89a912fe))) (q (ReplayFast.packedGroup 6 0x1b2c6354001805a00043e587af0f261f8c3ce88691cf239ec1b2904d019e3ca44a5834526e20334133834706be0b4c17181c504c24d64121804d008e10cc21882a500fa2124258845a81c710fc8539011005a044c8268fd90f3a1e4c43487e321fa11c41b28f66803b10fc249810508f2007407185890222044c02290a72022045c82640e3803a124c854801d020a11e424980e30d9214fc21f80e90216014c11c85250222040208bc02d108103a600e810508f2038c21f8113091a0fec13d85b508ba218443187b301d2158c642849d0422017c7b38f291f46012c66340e982061e4a00ec53f1ab2041423c849301c61b2429f843f003a16242038113008a31040868c80803b041423c84930d9214fc074801d02ce014c022810d8b9a0432074c1050926038c364853f087e0d2c07481110ada158c13d8bb70b6a177427c820d0d060142074c34b022e03cc074810983de061c7a240e986960414364853f1c720424074820c822f10fc83d843f022e3c342208efc822f045c7e1843b1e8d045e16e81ef25c200947a6410581c614fc200825f16bd040e8a890a681c71b2429f851f1c1a038c022926f022614fc3648e0d0a3e11e42da8103021a0414029410da71a4864432410588ba219c1744103a4de044c826926f022214fc3648e0d08f210fc080d38d10d2429c87d901081eb429c2a1905081e700b46aa40e59fba0b7485340e388ce06aa067c5c3089600b43c9886308f20d54046807100320f8c2298079031204fc25440cd82ba335c6da40b9803e4272052c349004e0eda049c375230d024699f8062811f0b745c490c280cf18ac861406584e607aa031c08f2106018485d806300ca43140608f3507ca016c86980cd21ae119407986cc80cb016c86980610171018e857834b00b6011406e90c500c242ec0318f35085e009c0328f7306ee1e7491390d710aa099c99b809307e1019606e90c50696018c79a8027011e420c00d83b680c7023c2c0908280b7018c82c843f218a018485d808f2106019480e811100b600ac013808d1e6a16dc00b87f31ee6064413385610089016e21f90c50f3a016c032901d0222018485d86cb03420c8c86b82ff226501960319059087e431403090bb011e420c016879d1c02215413387f31e6a10bc32a90db03420c8c86b8cc92265018e031843f00ce4312031c43f218a019480e802d0226018485d80630caa079486d4063887e018c8624065887e43141f480612176023c84180651e6a005c0b2816b01ca02347b9812d00890196089843f218a00c4032808d03ea024402d4065887e43140328067808a13fc02d4065887e431403090bb0992018e03390d680c3023c84183e3003e027486b806320b2019421f8061218a01140528f35019e3dcc071814b0a020232071c0e3014a3cd40678f7300ca10fc862802700c2011403190590226027486b808f210640747f2830d068a0bcc19f92150119038e0328061008a027486b80cf1ee612040528f35087e43140138bd681ab06ec2de8baf0241033e032806320b210fc862805700b50296032808f210616b404783b921050196047908300f63cd406790c5004e027486b80a500ca3dca052d0d3011e420c1b880a4819f434c047908301ba0296067804480c702740479083014a01141b880611ee6018c86985cb103e06f47f240a5811e420c00f80d5014a434a06ac08f21060d3c06a886510d2446c3cf826304ce2ccc1698c93215d03560479083013a435c1b38f731fca0d3c21f90c502fe12e49c6808d08f235242db8f35203a4a9c1a2409d811e420c0eb8045013a434c067c47f215d027604e90c500cf19a4033409d811e420c00f83e3087e037413b90d3008a3cd404e8023004a023480e814b20b2029668890ae813b0374022843f191a434a047c0a5011e3cd406a90bb019e011407190c5013a035485d80a5011e3cd4067804501c64314079c43f21a60f940bb9395011a03c6011819e81c7009c32a842f193a1e6486d84791032068411b90d3095a2ee206ac0a501aa075c02240d5814a023c79a80d5218a10fc8698c8d00462af404640d5804e195486d81a1215e03d4869408f811e0114067c0dd218a0294334865521b613fc0eb90d3215e42ec1a580cf011a00ac0c39227095e3dca067c073099623cc7f2408f814a19a404790d3087e019c862408f811e074c85d408f8182023c86240cd887e48249ab40bf85460e341af88428173023c85d40a5a1ae089485783191711027605590ae812f330c022408fa5fa3f9203fc4150f39019e191805a80c3018426390d700ce3dcc0378499055e41641a7922704ce09bc7159083238a0df45994067898e435c030806584e604dc91340639ee609cc86b4061887e43140158027005a023479a901d00320eea02dc65521b501661f5865500b2037432a86cf2182075c33689c921861d6c85382df045e32dc4028479223649d4649905080b317cc83d404b84de1eda022c045219210fc85f80610d96016a022c045216a42a401d907d0096433416f805920a603c40318f6d255636f410d90be80c700ec83e90a900b2038c829405980b2018602590cd007641f48548045216a0f8c0bb80d480b342a401d907d0096433405f9017019a42fc02c80971ed9016602290b502fe42a402590cd017e33cc01d907d202e033485f805905be) (q (ReplayFast.packedGroup 6 0x276855809d01da02f486040ed823a430204ec0ed20fe3f8485582dd013a01a2076c069005a42ac067c0050acd01063638069024e001402040b9834221ea052c43f214d02760168988812f37a40348127000a1b1c39a8e3d086e1c92034c09d012e01a408781112672033c82a80a520fe0b7405c8c9b21a102e60348111012e4ce404e80cf216e043c82a80a520fe0b74193834d10621fac0768e1e814b01a40888097013a033c85b80bd2182043c82a80b91e62001405240b980d2044404b810f20aa027409680ce813b01a40888097024641fc04e8371012e01a408890ab021e4154091907f1bd2430408280b8824701a4088809d026a025c868810f20aa42ac9019338813b027404b8069021e04448559055008a41fc05c80690222025c08790551bd24304943802b011a0ef404b8069022237a4860810587724a1a04ecde9012e01a40878111044a014c860933921560b7404e92870056023464d92e321a20e6c7b7409d812e4ce40348111063e42aa04bc105000a30b4215812320f201a408880cf021e413c082809d012d048e0348111019e10ac7ed810f209e041416e8349059e20cc04b4121a5ce05f42d781e6820b10ac034810f022204841128105209e3f2c94282dd024604d45c49056824711ac0344105824204dc08280450246231c40c918904d20d2413280090446231c046883105160b3c32a831707220a5c1438302824704dc082804500d2044406780050432009c10b8f28820b048c2158137024204a48528fdb020a0d240f782dd2172009c9208891093635b47954123824204dc2158123214a3f6c9838f68824701a408881350096048c85687ef1fc5048e0348111026a012c0918fd9083a3d9a091c22506924cbc64d8795004e0b7418c865504863c242378fe6824310ac09081231a0241dc7e7805f20f20d245d58b8502c23d6c84085b5261e45bc8984123826e10ac034810f0246053c827837100d2043c215904f000a159c1dc81f8829f048c002917b257a106c2b3412380d2043c08880cf209a3f6409a90ad0b96053c294913702463d9a0a7c34f0b96142c43a887d1ece1f8c87e849908d1048609b8069021e044400280450242053c067904d02a211b47944151829e0114034811103a6033a0a7c137008a053c2158069021e11fc827414f800a231c8d74121808a10ac0028d011f9e017c83c85c9024208640de8e39028b0ef47ad4137826e429c215854f0692001485f90b31fba172468880d305ba41ea09bd0a70a9e001409b91af1fba1f9c0a283731ed5051621590b3214e00142b29136826f429c215854f069201a4088907b2166039409a8b2b21850276002910880d301a48098145028e02748088005025a03cc84e412d971e1fcc16982671121027603490130856404480c9007026e4ce416e8c9b0c12406a034d011013a053c089801d025a01a40299007231e46b440993811f8901a60a781131ffe053c00e805b069202740a7843f025a00148d787b90fce219c03490311f864c44722882d1e9a43f42384069800a0d2403480f3076d027604e901a829f0274096901720364064808847f200e0a147de414d84b62e341e38612813b02740a3c3292021027604e80f30ea204b480b81a103a6406204ec12d202e00143a881a1013a406410c92de813b04b480b80110342061480c859b013904b60a383290caa04b480f414781ba4084273812d825a051c0d08134828f051c803819d202204b4004866d043e11e4105806320363d2c0a5c75b04e645241ad4147825a19b40ce901100c6082c16f84a71e95051621581379ffe044c80c412d825a05142158329026d051609680dd205504de812843f204101a68088005069201a2096c655025a406427f901e825b10ac809412b891e0f5a094c66d041504861a781210319048e0de8273103d04863f187e510fa219423b411d9bd242da08cc1392179045e06e80448217006c7b44107887e1452082d0a504de34fc448409781ba025a01ac43f006a42aa062c063069603141e28613052609947ee881705c2369a062c479008a3dac35e86690aaa090c08290b30a2641ec062801f0b8a350c256844c820b15541218f6b07d6144c643907b0e8a15d4288932481eb429c03181a10cd2150483d834b05be1fac13387a7025211e41e183cf079a03d4309855502262e94005825a82030f141ea829d0c2503a625180c320f619a408090c1172603a40224101803a13a2074c0e90b8e0a82074c669018641ec251848f07c6051c34a90a701ca0c4a071c43920fd033e06890aa80c3041c79b403d9f9e00f47de806101563f62030cfcf087e0fac0678f4504ea047403040cf88f6115c0678d131e11033e0d18029184500f620580cf1f9e11ec7ec803d0155033e7ee807d887e3f8422b83e508f6114c61181cb1e12008c0468197071e3d12030cfdb1fc2018c99b933f197e3f72026cfe7087e0b5a023c15f06660cdc19586610d321c8a01dc03b000300740308001087e429c22983e30caa42c43658ce9076215cc0bb85290b6a42b43ad8047039212cc22f886110ca226446e86d9268a1d3a023c11107c6065c1dc85ee8003000421f90a719a24042000cfd901c610fc8539011003e000429480330d9621ea000c8c310320074030843f214e007c0008f67018642b43ad86550db242c41d984270e56) (ReplayFast.packedGroup 6 0x7c009413188f60dac0058f32825f0d341f0412d8926018a094cfdd18be3c22091cf6911fe3f6a006c65500fa42f2002c005001901b6002806c824300142ac40ff800a03fa08fc0050b290476002855c807f001401f4119800a09fa08ac0050791044e00281f282230014733410f800a0fba084c00505fd041600281a681f700145d040a1800a0282076c005033500ce002803281d7001497c404f800a013a070c005032d0356002819281a700140c8400b800a002a068c00502a9033e0028522818f00142934013800a004a057c005036102a600281b6814f416c32a80dd20a1024609c8090812f3dac24490c280fb327479b407b83fa3dba034c3e70231016e002824a800f0014003400f800a003a02ac47d10a6219c3cc84112501000e0018010808f09543d186630d8615da020c7f3171e0954097837b051e169c35e8576805f14c40f84029800a04c2008c00500e204ca004c07d1fc500160028047185a00442818055005e0024014907b00f63cb2014c02f00c6015402380290022140c03480050aa60104022813500b6112c6ac807b1d02420418c82f70ece167c3ad8cea80b7004428180470082011409a8009005e018c01480691e123ccc96e863f03d90106023801103a6002402a8047002200a423f8f20801300240028047185a3f740178063000a011c61680290022140c034815d0a620ff43e787cb118621e40f691d9218604d4022402f800a011c61680290022140c034812700b600c405391d3024202a47ee815d00820c3c2a8802f218d0106034815d0022140c0938047000a474c08a8c2d0082025c2a68437187a088430c82fd061204f41ce87d303661ebc3e580d5129502a6004805a814f01540028047185a41ec004c6fb0011016e02a8005008e30b4034805b20f600b443f800880b701a40028047185a049c8e984bb1e5a00b42b38028801301a40088553008e0014004929b24a6143429480450b6a10245a58491182901560028047185a00a402a805b218602761428fdc80b701a401680290696061c02d8045013a07bc7a2409d83fa011a041c1fd1ee9015602380110a0604d4022805500b7195403480110aa6011c01485030b8e0d2c0e992531976034c37d82fd05be3cd404b8f3680ab00442818047026a01140028c2d005201a4074834b03a63dac21d8f2c808f00442158503008e42cc06e82b100d2004421580472166122c795802501ba317485a4047805201a4002802d0ace01a4016801108563f6c014805d20f100a60148005185a429c32a90b10052001461690a7002201a40238045033a018c6948fd8808f01a40088029000a30b4853855324a6074c37d8f2880530344008c0a9013a00a407680111f9e01a401680ce802302a4034809d005203b40168113008e0044790805f208601a4093834d00aa0114107816103c23d6a02ac34d00be173447f8144802303b40088069005a001484e401182263c6c07580450022044c02a904f00d200b459c905708f6481c6ea8c7d1c621e4c294842900b6226c33c4011822601548278069005a049c00880051ea603ac022876308fa1e4c02d88630d9217841aa808d02ee05d202ac113015e01a40938054808f02a4034809d005203b401681130106007403182e1014e031c0708c7d26e208a402340e1803a018c170806902ba00b40028db50f26329408f93710faa218c0c08529027644dc204841722d60112063d2ab2085029e00e806305c203b40898069014e410c1b48f5a814f007403182e100d200b4955801d00c60b8403480a70852031c0f340a78226195482d80478d96007403480051a76090c11f91cb008e0bd2041c0a900d2027401480ed005a001404180a70ace03b42178069005a044c004904300be3d6c0de83491b9e2f940da829301c23852053c0ed085e01a40168113024e001400480a72086017c6e792f717ca0a4c13380e11a4a0f0c98140eb822602ba053c42f00d200b4002800901d634ec6ea824308f208fc26c80a681d701a421780e117c903361218d3a810702a4034809d005203b40168113000a41e48278e831cfe020c7b480cd048203ac11e80e104860ffa075c113000a002421a40cd84ce4bda041c0a900d2027401480ed005a00141b481bd0f260b4c17082d505b203343da8241047e016c294826704861b240a09225010634ec37b83830bd203ac2198b510a6a0e2459d8888815301a404e802901da00b408980051fb2413483b80fb1e5202a47b38369037a0b4c0668241047e14a41338243244a34ec23c842f08124292054c069005a3f6407d8f290226413405490a5069e0d12054c069005a3f64089904d0f3a21540028009085e2f948af80e108f215ac05440fb80d200b4089904d0ad61fca076c43f214e10fc83d8113087e41441a48069000a46bc91a8cab04aa3cb2014c09d087e00a4853887b00520274034843f214e044c8268cd1103206841b090ac8053089404e8113087e00a40299051015f13fc63e4029813a0d2401480ed021200a41a4806901f60114057808d25ee1e6413788311dea357408240af81f601141a4806925ee02bc6fd826f0b6a4c34082c4ff21b103ee014879d0f321e5c43488190fca11c2076c09d00520d2421f80bd83de3f72014c349022610fc0348005005200940168f2d01ca4b845958f6b218603ec10983bd0089)))) (q (q (ReplayFast.packedGroup 6 0x6ac03182df223a20c44158853100219a419190bd0fd6039c116403387d2050c858402d805a00cc018801d0caa06840304033807e029400e843f00b500b601f801d087e00cc016805b80c603a42968f6a805b00cc016803f003a018c04686550cd20c8c04c8f36806702e4052402d80b602e433480050b0a00a401f801d00c600cc016807103ea03ea02dc03f044a007421f80a50052075421f84a71ed500fe21f803f00b604fc83d405b807e04fc28c403f887e131c01f80a5008a41ec7ee80e91e5a007c1a582e91ed60edc3f383650b660594828403f803a0114000803f0186007c0028127087e0fa4174834b0ace1f9c8fc80270252023477d84b50c0500fe71c806c8003000483b40338066174433483e9064605dc35e831b0a2e49fc29b8bb702de0b92019c58500c619a421f8323138a00b61128053008a0b7c25e849f0692150c416875908f243f48fa8694802700fc033400580b600cc002801301be03fc335810b005a10fc1a58187064639ca085c58500bd03fe01680ff1eb6110c84040ff805a0d2c0c38f7101e70a147a240df80660014016805b019f19b40d580630caa0d2c99e80bc8027004c007805a818f19542b890bc8027016c0038012817b15ec7f340138026016c05e808d00be026409640bd8026016c0198005005a02f45d5805a817b124c0b087ab00c6175423c8c9d20f22dcc827401380660014016801300b502d61428f3280270d2c0038f2103de3c22002c05b006610fc009806f016a00940028f2c816b10fc1a58503016a02f407140b581f2004e21f805b00663dac009843f1ed610fc1a58799244e20c41398ef52186431c3358322802710fc02d803307d2140c0a2802500e63cb4009834b002e038c07292e080b700cc21f80b5008a033c83d80df00b641440638145004a329c0b240c7887e3dac3cc883106960ba477a90b3018e431a02dc43f1ed603cc012805a81e710fc79680171ed646bc3f383651fb9016e1a4843f0f3220c477a90c70d9646bc00f805b2165037e05a843f019e41ec07c843f07d203840a240cf887e02d40678f6b04da019c3c58062819f02d421f80df1e5a002c21f80330c421e6406740df806632ac067c831069644740338062816b019c0198045016a00b43cc865510620ba42b38063005a2bbc00d8fdb1fce3d14063c6cb00b502d6016806d86322622019c1470066011427f8750806701b40198329016a006c00b8f4b088e3c4a05ac06d065202d47ff80f30acd02d6036803306520d248d783b70c12219c20c8d57203500ce0369013003a018c00f83290caa182480f901b0d9600cc1cc8fbc80db3ef480382dd0c122e2480d405187d21b240bb801d087e014485c90a521660d2c2dd8f2b004e0ddc085856680a30fa402286c902ee033c063805100da10fc86190ad0b7612cc8c881151e6501b636483e900da11ec05a8110818f019c1e086c9018e06b436083e901c203fc0fa8071098217bc61a80d901be198c72c829b04a60c2c0e140cf808a1b241f4811d00a2038408f810d209a033c856410d8d9210fc08690570b7607e4088410d86d617341a683e1021a3dc42948b9a823f3f2c7a283671fc5047621f80eb087e047486185bb0d06044208ec4b3005644ec08885cd20ad03ae82683d3214d033e7ec811f1ecd02d621f8625021202d408e40cd887e42cc7b490b9248212cc38840c78ada1744063408f8caa4362033c067008a023c06786c9003a0fa4079814f00ce023c02280cf01e600741f480cd20261e4c87e80eb2172159c1ad810a81d7061416540cd80ce023c02280cf0d92033407540f3887e03cc2cc8144819b0d2c1f481770b7603cc0889227194a406c799826705a610bc066823a81d7023c0338045019e1b241f48fbd005a04440bb8fe2819f10fc0a390a702a63cb400b856702ca0512047c0450a06033c07180cf0d9210fc1f490a71fba05dc04740cf803a10fc06780eb01e600b40a2800b20223ef48098f4b05ba015417540eb819e1b2400e83e901d642940bb801d0241048e68d8fda8243128485c40eb8f2e446c3648111019642b41a586231fc5033e364801d07d24a6483c811102ee4202033c04500ce033c7ff802d02a1033e03380eb024200b4067801d069e1734091801b0ace4292067c1210196019c0aa80cf0a52173487d911510aa2ffc098412181960074809901b08f6033c294859680cf0554364801d087e011482890b3202a054c796800b1ed60294090843f06920fa440c8831261e3bd40334153803a10fc85986c907d20094088815282ab01140aa843f00a2414414a901482ab0144022802b07a60546364801d07d2413c08881d8829f42940888177215905162fe808c81d7140c02986c907d203ac0a2818502a201140719007029e42020a8c3e9030a1b24022815502a240440a790ac82a30fa40c286c90692054480d8cd106461cd42e683ca82ab10fc85390c302a3118408441458d92014c0758145087e0fa40228151214e051c86383011822054e0bb90c282a31b241f4865502ee407c86c814f805a04420a2c50301c6401c83b908519a20d5a075c01d20f20074029843f202642cc85292f719a20d2413788311dea42e40d090bc819f1b240678bcd01d505060e98044827b213c1f9813b882a1e4a09bd33f1fb504d623e8efa807b00f47f1413387c6) (q (ReplayFast.packedGroup 6 0x1fcc5c780470622099c169842900c6098c1a1874b0b1d012640c880725de14741c980bf15b900c600083e701a619b43d58017027211e483f81c100c500b601f865525fa00ec01680d302c219b400b85b500d241e4031826d0c7100b601d803f0062005c01640318062429201dc00b007500fe000800b1e8a3dbc97e8f690077170c225801901da4c94163865e8073195479b86551fce102c00292fd0a2a170c225847900321994992865f0486095486c86b10102306a00cc0010032356422585a91d021b842618140806f030424082731842023400180110026162a019c001216d00c683c80450892003440c841b0e3100b685280ef1e56009c2b3402387ce19b4048401d991a004e2058023004a02349c38146801b136c0224005814600060098045003a000421f80310d9200b413780052166429c6b78108800b00c4016800500261b2400e8045001a02340158111020d00c6031802d00024edc0028048805b016c002c013008a0034046802d087e0014861802b096600c485640058d96004c022800d011a00cc23d810907b6001472790108067004c022800d011a007421f90b3096600ac01890a480270074000866d0356018c01c93b7214a000433681ab00c600e49db826f003a0cc40098001007209bc019866d07a206ac031806f021e3f2c2da84cc8067016c33681ab00c60134000826f003a0cc40834031800a156c89d401d803a018c00082250a0600c427f81fd00b601649db90b0806300740318001006200cc9db8fd8806700b47f14031801a0234018802b000200b4019805d215900ce00e806300020b9c0188655008a0034046843f276e0ae485880eb00ae3d9a018c01d00c60004016843f21864edc8534001801a017c0008033008a00b40468031019a006c852803b006d00c6006805f006601440318045006e0234016803f1fb200c4856403f801a017c0468045006e019c01dc02b0acd00ce01b800d00be00ec01f803300c6012c02d86550b5602f2025c03b10f600da01fc66d001a017c01b8001018d00ee006857b00bd00de21f8fdd000242cc01980630a66429c016843f17e2430a019c00d007e017a000c00d00be007c01980450002023421f85c10d06159a019c00d00be00740168371051a0074016800d00be181c27f8371061a018c21f82f9006600e43ad8037180e3f7482881bd1ed500e627f805a806f0034046802b087e0ddc739403386960d3c8264031819244348d1400d806e00c40168033210200347b8843f218600e485c90ad0892015440c4039806e114c016800d006200cc8408f71007201c402984831fc500e600e8063005a003401880332102012c21f90c302263ccc01391f31fc500de018802d006642040068f71008a05842ea85b520ae107c7f14033806600c4006803700723d6c00e80630a42000201cc031006e10fc83d804509fe306a01bc033003a018c006802d009600dc02281610baa16d427f81eb069e029a01bc033001a007403193b71ece0ae41738fd880670034009800d006200cc0798f5a80670d2c01880b104e64c2c913881910261ee44298801114e00cc0919078806709cc24483f3010a19ec01b80f6806300340198005007e018c0188039069600ec032814b0b6a12241d88106807700cc0068031007200fc0318f690b563d1201cc03f00c600340198031000a10fc00f83b901a617bc02285211ce500c6016843f21863dc401c83b900620ba201cc02d087e430c01c90b88067012401984ff007500ce01690ad001a004e8528f6700660292006c3e901c200a4030800d008a004c005802d00d6436479b8473217901ae32a8061805a10fc28190c3214e0274071405b805a10fc04790c2809321ec052400d80d605842e784cb0baa1eac082809518b22fe4755856301fa036c14d8493000e0bdc04f802d0ece0fa405082f9070e063c0b880d105fa004c06c81db175611e42da800b014e0d3c962800d0149004e27f83e901c2002c2f7843f000a004c0818799100e00b483b90ad1fb231540314039805a00cc002865521b233a41d884ff0a5216d40cc80488067122413980331b0e021c3da813a806700cc24480390cfa22ac4298c6107e500e6139848900b6021401c856f0cf601fc456405b89121ed409e4039891200e41f9805b00c24c2a02dc48900720fcc02d806198c2206202dc7490e96122401c83f3085a0f646e884eb0efe17b410a80bb016e48b445d88a12322104c30540398566213c42a90fd07b24c2c1c6922d116220948c88296806709cc24483f726b6213c42a87b5010a026c8c880f68063317c799402d80660294002802d006216dc0d0843f0b0a014406282808063068401980a5005a10fc1a583e9011a05dc08086c900c615d4341933d1fb900b6019843f005a41ec21f8033014a0fa47b5834b04da1e2416d8062805b00cc016843f216600c421f8033019603d2018c0310b0a0112018c0cb00be00e40d080310d7a04040a68320807300cc0528005087e068401c808b173e3cb201cc02d087e04043a293250a1e11440078038806702e4019802d00b6141c0228061034237840d080050b6e10fc32a8e7308fa16ec03e4061811a00ac030856700cf12cc015801b002e464467a8115026901860d08de080b7161402f8585011a00ac067403f8d92130c02840338caa00cc1a5802d0cd2) (ReplayFast.packedGroup 5 0x45ea005c001000a002c031800d1fba43041708531001e25c4828400f800200542da800f008a001400690c10016018c7ee80750d6a16e486140158002001400690c10016018c7ee853105c24d8a007c0010016001400680631fba0b84860853117a1003602180dd008a072c2fc8abd00be02ac3c280b280170004002800b1fc23f7400680dd08fe0112006c001001600147ee82771e123f847e780dd008a0074055400b8002001400590c1001a431c28d804503fa3dac22a907b003e0ee42b38f2d0b6601cc099400d800243041f1819d030a0114861847f050a41ea005c3e30016061402180dd04ee17e400680b51e41003606e801d0089002e06e804501562af4231400580020014031800f0016009c00683b51fc100160068001002a0f8c007800b004e102c0028fe1030a43443cc828505d241fa00ac001001e002c013840b001a1634002400d801a003c00580270caa102c00a8fe7000a4bf428a80830f323a4c1748c1a802b00041f3866d0272018c007800b0696005400c81d700463f8485b82e109c1008e0058063001e009c4c482e1026d0066007800b004e4cf47f1401580c6003c0058027002a00047f085ab088601ec85b401580c64edc22185b91f9e03e47a2400f8002002c0138655002a3f6400c90ab216206740fe879900c6075c7b388071f0a42b40f4837706b216d4826833f001d006602280012156137400540159fb2000485592fd2149003e03a830d0151002e000800b1e62003c00a8019001b011427e800c803300047988161081a16d48ef8f12802b000477d8f0908163cc497e8f2b1afe3604046868323f2012402f80891e51003e000800b1e123cc497e8f2b007207f402285c70052023425992631b4214a4095806280170004005808d0056003c7f080190046017c00080150ace42aa011c02b0002017485540198002003c7f0800b011a00ac7b78019216e170483f8e932155006600083eb001e3dbc74c8e950016023401580390bea1e74024885500be011c1888429266e0fd2007c00b011a00ac01c800f00460032007c00f1fb6002c2e08fcf1c0e380c046802b00323d143cc804880330f740a0400f8016023400784e30089003e00580190cda0f9c7418e7f011a47e40078f690082012483c401980160234015844b00321704332932500be090c0e99103220a47e40228ea11d3a0b741ee80491ecd002e000802d00623f6c01f8fe11c0e380c0058039267e018c1888fcf033a012402a80448063000401d8fe0805b000401f800b005a00c485b80ed02320ee40229055090641fa018c001007200b474c8e95007e002c018804500aa2064461804920fe))) (q (q (ReplayFast.packedGroup 4 0x6a00ec005000e00643c2801680373f640178f288033000400590aa802f00140038117000a001c13780c101563ca470d821b209a00dc7b3400d8006002400a800d1fb100560008013800642aa007c0dd00130014003d0a7000700040058007000600cc06e82b1008a072c28d8f2b217a004c62e4003800e045c0008003001e0d2c004800719b600d4798801b01aa035c1db40038002003c004800701ba011466d8f311ede04bc82a800307020232001c0dd008a000c009934e801f122c003400d998a045a004c007001a002408b400d800e045c0008fe1000e0f9428d8fe7196206140314009801200f2003c001000a3f74860800b216614bc0038bd1001a0112003c005001e41ec1698006801b0004002800d20a201d4007907b06963f74860800b216614bc167912f106220cc2da87cf10a6221c09283f70cd606ec23c8097015202bc00d80930159003e000800506963f74860800b216614bc16e87eb04de4b848978bd121863dac2da930d0089001e0008005069600348288fdd2182002c859852f000e3dac2c3804500ea013c00b800f06ee1e749b590c2801f00040028f2d1fba43048598f6b0b0e011401285b30292051a003c00121824afc8618cc5000e0112006c001000a3f74860800b216614bc4b88379254a03947b5907b0036) (ReplayFast.packedGroup 2 0x5400080031ece00a47ec8cdb2149000603c80150002003c0048011008a072c1128ead004100060008013002e002c00b904d0b96002400690ad1fb2107c9918f66802f000c852904d0012172c7ec81170a5e08aa006c017001a006600190a4802f089400280070032005c00781cb003a051c03b80630006)) (q (ReplayFast.packedGroup 1 0x1a001c0190006003c0224003802a000c97e8cdb000d000e0018fd88003000c000808d001e011400481cb002a003485680f11e510006004800f008a) (ReplayFast.packedGroup 0 0x20014003800900be2af40014009800604cc00180050236)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42056 : (runProg 6 (evenMask 217) (s42056,get4 s42056 0) p42056).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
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
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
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
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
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
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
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
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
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
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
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
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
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
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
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
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  intro h2 h5 h9 h19 h21 h50 h51 h57 h61 h67 h74 h83 h85 h89 h110 h114 h116 h119 h125
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u19 := negOk (f:=f) (i:=19) (fun eq => h19 ((cell (p:=z) (x:=18) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s42056 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z3488,(R Z7296 u89 89),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z767,Z4406,Z767,Z767⟩,⟨(R Z1759 u114 114),Z5143,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2407 48),(R Z6180 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z267,Z3704,(R (R Z7496 u19 19) u83 83),Z267⟩,⟨Z1139,Z4620,Z1139,Z1139⟩,⟨Z1934,Z5284,Z1934,Z1934⟩,⟨Z2768,(R (R Z6410 u19 19) u83 83),Z2768,Z2768⟩⟩,⟨⟨Z389,Z3978,Z389,Z389⟩,⟨Z1376,Z4773,Z1376,Z1376⟩,⟨Z2079,Z5680,Z2079,Z2079⟩,⟨Z3005,(R (R Z6735 u19 19) u83 83),Z3005,Z3005⟩⟩,⟨⟨Z621,Z4178,Z621,Z621⟩,⟨(R u96 Z1559 96),Z4957,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2238,(R (R Z5979 u19 19) u83 83),Z2238,Z2238⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7040 u19 19) u74 74) u83 83),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3531,(R Z7344 u89 89),(R Z87 u74 74)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4454,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1812 u115 115),Z5186,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2456 48),(R Z6224 u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z292,Z3762,Z7550,Z292⟩,⟨(R u32 Z1203 32),Z4670,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1966,Z5312,Z1966,Z1966⟩,⟨(R u119 Z2823 119),(R (R Z6431 u19 19) u83 83),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4032,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1425 32),Z4852,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2131,Z5738,Z2131,Z2131⟩,⟨(R Z3046 u115 115),(R (R Z6793 u19 19) u83 83),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z654,Z4228,Z654,Z654⟩,⟨(R u96 Z1601 96),Z5015,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2273 112),(R Z6036 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3331,Z7092,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z159,Z3615,Z7395,Z159⟩,⟨(R Z934 u114 114),Z4506,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨(R u116 Z1852 116),Z5220,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u112 Z2483 112),Z6284,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z326 u5 5),Z3847,(R (R Z7598 u19 19) u83 83),(R Z326 u5 5)⟩,⟨(R u96 Z1242 96),Z4714,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u119 Z2013 119),Z5501,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 (R u116 Z2872 116) 119),Z6541,(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨Z541,Z4080,Z541,Z541⟩,⟨(R u61 (R u21 Z1475 21) 61),Z4904,(R u61 (R u21 Z1475 21) 61),(R u61 (R u21 Z1475 21) 61)⟩,⟨Z2176,Z5834,Z2176,Z2176⟩,⟨Z3094,(R (R Z6888 u19 19) u83 83),Z3094,Z3094⟩⟩,⟨⟨Z679,Z4288,Z679,Z679⟩,⟨(R u32 Z1642 32),Z5063,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u61 Z2307 61),Z6066,(R u61 Z2307 61),(R u61 Z2307 61)⟩,⟨Z3393,(R Z7178 u74 74),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3661,(R Z7436 u89 89),(R Z188 u67 67)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4562,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1899,Z5255,Z1899,Z1899⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R (R Z6350 u19 19) u83 83),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩⟩,⟨⟨Z353,Z3872,(R Z7697 u89 89),Z353⟩,⟨Z1317,Z4743,Z1317,Z1317⟩,⟨(R u48 Z2041 48),Z5602,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2975,Z6592,Z2975,Z2975⟩⟩,⟨⟨Z569,Z4118,Z569,Z569⟩,⟨(R u32 Z1521 32),Z4925,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2218,Z5875,Z2218,Z2218⟩,⟨(R u61 Z3167 61),Z6950,(R u61 Z3167 61),(R u61 Z3167 61)⟩⟩,⟨⟨Z737,Z4352,Z737,Z737⟩,⟨(R u96 Z1658 96),Z5104,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2349 48),Z6114,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3439,(R (R (R Z7220 u19 19) u74 74) u83 83),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3496,(R Z7309 u89 89),(R u65 Z28 65)⟩,⟨Z772,Z4418,Z772,Z772⟩,⟨(R Z1763 u114 114),Z5147,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u48 Z2411 48),(R (R (R Z6184 u19 19) u74 74) u83 83),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z275,Z3715,(R Z7515 u89 89),Z275⟩,⟨(R Z1143 u85 85),Z4634,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1943,Z5294,Z1943,Z1943⟩,⟨Z2775,(R (R Z6414 u19 19) u83 83),Z2775,Z2775⟩⟩,⟨⟨Z403,Z3990,Z403,Z403⟩,⟨(R (R Z1407 u83 83) u89 89),Z4777,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5697,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u51 Z3017 51),(R (R (R Z6751 u19 19) u74 74) u83 83),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4194,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1572,Z4965,Z1572,Z1572⟩,⟨Z2242,Z5990,Z2242,Z2242⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7055 u19 19) u83 83),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3543,(R Z7351 u89 89),(R u1 Z99 1)⟩,⟨(R (R Z905 u17 17) u50 50),Z4470,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1818,Z5194,Z1818,Z1818⟩,⟨(R u48 Z2462 48),Z6237,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z296,Z3813,(R (R (R Z7580 u19 19) u83 83) u89 89),Z296⟩,⟨(R u32 Z1212 32),Z4678,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z1974 u110 110),Z5414,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u119 (R Z2835 u115 115) 119),(R (R Z6444 u19 19) u83 83),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨Z517,Z4050,Z517,Z517⟩,⟨(R u32 Z1432 32),Z4861,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2136,Z5745,Z2136,Z2136⟩,⟨(R Z3051 u115 115),(R (R (R Z6807 u19 19) u83 83) u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z659,Z4236,Z659,Z659⟩,⟨(R u96 Z1605 96),Z5028,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2280 112),Z6042,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3339,(R (R Z7099 u19 19) u83 83),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3619,Z7404,(R Z163 u2 2)⟩,⟨(R (R Z1014 u19 19) u52 52),Z4518,(R (R Z1014 u19 19) u52 52),(R (R Z1014 u19 19) u52 52)⟩,⟨Z1859,Z5228,Z1859,Z1859⟩,⟨(R u113 Z2515 113),(R (R Z6298 u19 19) u83 83),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z334,Z3858,(R (R Z7605 u19 19) u83 83),Z334⟩,⟨Z1255,Z4726,Z1255,Z1255⟩,⟨Z2018,Z5508,Z2018,Z2018⟩,⟨(R u113 Z2927 113),Z6552,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z548,Z4090,Z548,Z548⟩,⟨(R u21 Z1483 21),Z4910,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R (R Z2187 u74 74) u110 110),Z5851,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨(R u61 Z3109 61),(R Z6912 u74 74),(R u61 Z3109 61),(R u61 Z3109 61)⟩⟩,⟨⟨Z693,Z4298,Z693,Z693⟩,⟨(R u96 Z1646 96),Z5067,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2313,Z6076,Z2313,Z2313⟩,⟨Z3399,(R Z7188 u74 74),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3670,(R Z7442 u89 89),(R Z192 u67 67)⟩,⟨(R u21 Z1096 21),Z4574,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1906,Z5259,Z1906,Z1906⟩,⟨(R u119 (R u113 Z2708 113) 119),Z6362,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨Z360,Z3876,(R Z7705 u89 89),Z360⟩,⟨Z1329,Z4750,Z1329,Z1329⟩,⟨(R u48 Z2048 48),Z5624,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2982,Z6612,Z2982,Z2982⟩⟩,⟨⟨Z590,Z4134,Z590,Z590⟩,⟨(R u32 Z1531 32),Z4929,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2226,Z5919,Z2226,Z2226⟩,⟨(R Z3206 u125 125),(R (R Z6961 u19 19) u83 83),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨Z741,Z4366,Z741,Z741⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5117,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2359 48),Z6134,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3449,(R (R Z7239 u74 74) u89 89),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3515,(R (R (R Z7321 u19 19) u83 83) u89 89),(R u65 Z32 65)⟩,⟨Z777,Z4434,Z777,Z777⟩,⟨Z1772,Z5164,Z1772,Z1772⟩,⟨(R u112 Z2430 112),(R Z6197 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z282,Z3724,Z7532,Z282⟩,⟨Z1147,Z4650,Z1147,Z1147⟩,⟨Z1951,Z5299,Z1951,Z1951⟩,⟨(R Z2782 u114 114),(R (R Z6419 u19 19) u83 83),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨(R u65 Z447 65),Z4002,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1411 u83 83),Z4799,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2113,Z5707,Z2113,Z2113⟩,⟨Z3028,Z6765,Z3028,Z3028⟩⟩,⟨⟨Z645,Z4202,Z645,Z645⟩,⟨(R u32 Z1577 32),Z4985,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2249 48),Z6002,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3319,(R Z7071 u89 89),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z141,Z3560,Z7362,Z141⟩,⟨Z920,Z4486,Z920,Z920⟩,⟨Z1825,Z5208,Z1825,Z1825⟩,⟨(R u48 Z2469 48),(R Z6250 u89 89),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z300,Z3826,(R (R (R Z7586 u19 19) u83 83) u89 89),Z300⟩,⟨(R u32 Z1219 32),Z4690,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1988,Z5445,Z1988,Z1988⟩,⟨Z2840,(R Z6506 u89 89),Z2840,Z2840⟩⟩,⟨⟨Z522,Z4058,Z522,Z522⟩,⟨(R u96 Z1446 96),Z4866,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2146,Z5785,Z2146,Z2146⟩,⟨(R Z3077 u52 52),(R (R Z6811 u19 19) u83 83),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z666,Z4250,Z666,Z666⟩,⟨Z1624,Z5055,Z1624,Z1624⟩,⟨(R u112 Z2287 112),Z6048,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3352,(R (R Z7105 u19 19) u83 83),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z179,Z3637,(R (R Z7414 u19 19) u83 83),Z179⟩,⟨Z1029,Z4530,Z1029,Z1029⟩,⟨Z1866,Z5237,Z1866,Z1866⟩,⟨(R u113 Z2519 113),Z6310,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z341,Z3862,(R (R Z7613 u19 19) u83 83),Z341⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4734,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2022 119),Z5541,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2958,Z6564,Z2958,Z2958⟩⟩,⟨⟨(R Z559 u67 67),Z4098,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R (R Z1513 u85 85) u89 89),Z4915,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2203,Z5862,Z2203,Z2203⟩,⟨(R u61 (R (R Z3127 u53 53) u57 57) 61),Z6932,(R u61 (R (R Z3127 u53 53) u57 57) 61),(R u61 (R (R Z3127 u53 53) u57 57) 61)⟩⟩,⟨⟨Z705,Z4322,Z705,Z705⟩,⟨(R u96 Z1650 96),Z5071,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2334,Z6094,Z2334,Z2334⟩,⟨Z3420,(R Z7206 u74 74),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3677,Z7456,(R u65 Z231 65)⟩,⟨(R u21 Z1103 21),Z4594,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1919,Z5263,Z1919,Z1919⟩,⟨Z2748,Z6373,Z2748,Z2748⟩⟩,⟨⟨Z374,Z3880,(R Z7730 u89 89),Z374⟩,⟨(R (R Z1354 u74 74) u89 89),Z4758,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u112 Z2064 112),Z5652,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2991,Z6642,Z2991,Z2991⟩⟩,⟨⟨Z601,Z4148,Z601,Z601⟩,⟨(R u32 Z1535 32),Z4933,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2230,Z5956,Z2230,Z2230⟩,⟨(R Z3236 u55 55),(R (R Z6966 u19 19) u83 83),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z748,Z4382,Z748,Z748⟩,⟨(R (R Z1734 u2 2) u33 33),Z5132,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2363 48),Z6152,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3455,(R Z7250 u74 74),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3524,(R (R Z7325 u19 19) u83 83),(R u65 Z65 65)⟩,⟨(R u48 (R u32 Z797 32) 48),Z4446,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u51 Z1784 51),Z5182,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u112 Z2434 112),(R Z6208 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z288,Z3758,Z7539,Z288⟩,⟨(R u119 Z1184 119),Z4658,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1957,Z5304,Z1957,Z1957⟩,⟨(R u119 Z2815 119),(R (R Z6423 u19 19) u83 83),(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨Z472,Z4018,Z472,Z472⟩,⟨(R u32 Z1418 32),Z4817,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2122,Z5723,Z2122,Z2122⟩,⟨Z3037,Z6776,Z3037,Z3037⟩⟩,⟨⟨Z650,Z4214,Z650,Z650⟩,⟨(R u32 Z1581 32),Z5003,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2259 48),Z6020,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3325,Z7075,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z149,Z3572,Z7375,Z149⟩,⟨Z930,Z4494,Z930,Z930⟩,⟨Z1846,Z5214,Z1846,Z1846⟩,⟨(R u112 Z2475 112),Z6266,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z309,Z3830,(R (R Z7592 u19 19) u83 83),Z309⟩,⟨(R u96 Z1235 96),Z4698,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u119 Z2006 119),Z5463,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R (R Z2865 u52 52) u55 55),(R Z6528 u89 89),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨(R Z533 u9 9),Z4068,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1456 96),Z4875,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2162,Z5813,Z2162,Z2162⟩,⟨(R u116 Z3086 116),(R Z6836 u89 89),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z670,Z4270,Z670,Z670⟩,⟨(R u32 Z1636 32),Z5059,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u61 Z2303 61),Z6061,(R u61 Z2303 61),(R u61 Z2303 61)⟩,⟨Z3378,Z7145,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z184,Z3654,(R (R Z7420 u19 19) u83 83),Z184⟩,⟨(R u116 Z1035 116),Z4538,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5242,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u116 Z2672 116),Z6338,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨(R Z348 u67 67),Z3868,(R (R Z7625 u19 19) u83 83),(R Z348 u67 67)⟩,⟨Z1313,Z4738,Z1313,Z1313⟩,⟨(R u48 Z2032 48),Z5587,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6576,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z564 u67 67),Z4106,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),Z4921,(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,⟨Z2209,Z5868,Z2209,Z2209⟩,⟨Z3158,Z6941,Z3158,Z3158⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4338,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u96 Z1654 96),Z5089,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R Z2343 u110 110),Z6110,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3433,(R (R (R (R Z7216 u19 19) u74 74) u83 83) u89 89),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z247,Z3697,(R (R Z7491 u19 19) u83 83),Z247⟩,⟨Z1133,Z4606,Z1133,Z1133⟩,⟨Z1924,Z5267,Z1924,Z1924⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R (R Z6405 u19 19) u83 83) u89 89),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z379,Z3885,Z379,Z379⟩,⟨(R (R Z1358 u74 74) u89 89),Z4768,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u112 Z2071 112),Z5671,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2997 u114 114),(R Z6714 u74 74),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z614 u74 74),Z4162,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1549 96),Z4942,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2234,Z5966,Z2234,Z2234⟩,⟨(R Z3260 u125 125),Z6994,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z763,Z4396,Z763,Z763⟩,⟨Z1749,Z5139,Z1749,Z1749⟩,⟨(R u48 Z2403 48),(R Z6174 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3463,(R Z7284 u74 74),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3491,Z7298,(R u65 Z20 65)⟩,⟨Z768,Z4408,Z768,Z768⟩,⟨Z1760,Z5144,Z1760,Z1760⟩,⟨(R u48 Z2408 48),(R (R (R Z6181 u19 19) u74 74) u83 83),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R (R Z268 u2 2) u5 5),Z3706,(R (R Z7498 u19 19) u83 83),(R (R Z268 u2 2) u5 5)⟩,⟨Z1140,Z4624,Z1140,Z1140⟩,⟨Z1936,Z5287,Z1936,Z1936⟩,⟨Z2769,(R (R Z6411 u19 19) u83 83),Z2769,Z2769⟩⟩,⟨⟨Z391,Z3982,Z391,Z391⟩,⟨(R Z1385 u19 19),Z4774,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨Z2083,Z5687,Z2083,Z2083⟩,⟨Z3006,Z6739,Z3006,Z3006⟩⟩,⟨⟨Z622,Z4186,Z622,Z622⟩,⟨(R u96 Z1560 96),Z4958,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2239,(R (R Z5980 u19 19) u83 83),Z2239,Z2239⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7042 u74 74) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3533,(R Z7345 u89 89),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4458,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5189,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2457 48),(R Z6226 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z293,Z3763,Z7558,Z293⟩,⟨(R u32 Z1206 32),Z4672,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1969,Z5342,Z1969,Z1969⟩,⟨(R u119 Z2827 119),(R (R Z6432 u19 19) u83 83),(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4034,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1426 32),Z4853,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2133,Z5742,Z2133,Z2133⟩,⟨(R Z3047 u115 115),(R Z6795 u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z656,Z4230,Z656,Z656⟩,⟨(R u96 Z1602 96),Z5019,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2274 112),Z6038,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3333,(R (R (R Z7096 u19 19) u83 83) u89 89),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z160,Z3616,(R (R Z7398 u19 19) u83 83),Z160⟩,⟨Z989,Z4510,Z989,Z989⟩,⟨(R u116 Z1854 116),Z5222,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u112 Z2484 112),Z6288,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z328,Z3848,(R (R Z7600 u19 19) u83 83),Z328⟩,⟨(R u96 Z1244 96),Z4718,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u119 Z2015 119),Z5502,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 (R u116 Z2873 116) 119),Z6542,(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨Z542,Z4082,Z542,Z542⟩,⟨(R u61 Z1479 61),Z4906,(R u61 Z1479 61),(R u61 Z1479 61)⟩,⟨(R Z2183 u110 110),Z5837,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u116 Z3098 116),Z6896,(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z680,Z4290,Z680,Z680⟩,⟨(R u96 Z1643 96),Z5064,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2310,Z6070,Z2310,Z2310⟩,⟨Z3394,(R Z7179 u74 74),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3665,(R Z7437 u89 89),(R Z189 u67 67)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4566,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1900,Z5256,Z1900,Z1900⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R (R Z6352 u19 19) u83 83),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩⟩,⟨⟨Z354,Z3873,(R Z7700 u89 89),Z354⟩,⟨Z1323,Z4745,Z1323,Z1323⟩,⟨(R u48 Z2044 48),Z5603,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2976,Z6594,Z2976,Z2976⟩⟩,⟨⟨Z580,Z4122,Z580,Z580⟩,⟨(R u32 Z1522 32),Z4926,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2219,Z5879,Z2219,Z2219⟩,⟨Z3184,Z6951,Z3184,Z3184⟩⟩,⟨⟨Z738,Z4354,Z738,Z738⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5106,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2350 48),(R (R Z6118 u19 19) u83 83),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3445,(R (R (R Z7222 u19 19) u74 74) u83 83),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3510,Z7312,(R u65 Z29 65)⟩,⟨Z773,Z4422,Z773,Z773⟩,⟨Z1765,Z5158,Z1765,Z1765⟩,⟨Z2427,(R (R Z6190 u74 74) u89 89),Z2427,Z2427⟩⟩,⟨⟨Z276,Z3716,(R Z7517 u89 89),Z276⟩,⟨(R Z1144 u85 85),Z4638,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1945,Z5295,Z1945,Z1945⟩,⟨Z2776,(R (R Z6416 u19 19) u83 83),Z2776,Z2776⟩⟩,⟨⟨Z404,Z3994,Z404,Z404⟩,⟨(R (R Z1408 u83 83) u89 89),Z4778,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5700,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3018,(R (R Z6753 u74 74) u89 89),Z3018,Z3018⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4196,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1573 32),Z4979,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2243 48),Z5992,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7060,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3553,Z7353,(R u1 Z101 1)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4474,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1819,Z5197,Z1819,Z1819⟩,⟨(R u48 Z2464 48),Z6238,(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z297,Z3816,(R (R (R Z7581 u19 19) u83 83) u89 89),Z297⟩,⟨(R u32 Z1215 32),Z4680,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z1976 u110 110),Z5417,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u119 (R Z2836 u115 115) 119),(R Z6494 u89 89),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z518,Z4052,Z518,Z518⟩,⟨(R u96 Z1440 96),Z4862,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2138,Z5746,Z2138,Z2138⟩,⟨Z3052,(R (R Z6808 u19 19) u83 83),Z3052,Z3052⟩⟩,⟨⟨Z660,Z4238,Z660,Z660⟩,⟨(R u96 Z1606 96),Z5042,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2281 112),Z6044,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3340,(R (R Z7100 u19 19) u83 83),Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3620,Z7406,(R Z164 u2 2)⟩,⟨(R Z1015 u52 52),Z4522,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u116 Z1860 116),Z5230,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u113 Z2516 113),(R (R Z6300 u19 19) u83 83),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z335,Z3859,(R (R Z7607 u19 19) u83 83),Z335⟩,⟨(R (R Z1275 u9 9) u17 17),Z4730,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u119 Z2019 119),Z5536,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u113 Z2933 113),Z6558,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z550,Z4092,Z550,Z550⟩,⟨(R u61 (R u21 Z1484 21) 61),Z4911,(R u61 (R u21 Z1484 21) 61),(R u61 (R u21 Z1484 21) 61)⟩,⟨(R (R Z2188 u74 74) u110 110),Z5852,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨(R u61 Z3115 61),(R (R Z6919 u19 19) u83 83),(R u61 Z3115 61),(R u61 Z3115 61)⟩⟩,⟨⟨Z694,Z4302,Z694,Z694⟩,⟨(R u96 Z1647 96),Z5068,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u61 Z2314 61),Z6081,(R u61 Z2314 61),(R u61 Z2314 61)⟩,⟨Z3412,(R (R (R Z7189 u19 19) u74 74) u83 83),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3672,Z7446,(R u65 Z221 65)⟩,⟨(R u21 Z1098 21),Z4578,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1907,Z5260,Z1907,Z1907⟩,⟨(R u113 Z2713 113),Z6365,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z365,Z3877,(R Z7707 u89 89),Z365⟩,⟨Z1333,Z4751,Z1333,Z1333⟩,⟨(R u48 Z2050 48),Z5641,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2984,Z6622,Z2984,Z2984⟩⟩,⟨⟨Z591,Z4138,Z591,Z591⟩,⟨(R u32 Z1532 32),Z4930,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2227,Z5934,Z2227,Z2227⟩,⟨(R (R Z3207 u110 110) u125 125),(R (R Z6962 u19 19) u83 83),(R (R Z3207 u110 110) u125 125),(R (R Z3207 u110 110) u125 125)⟩⟩,⟨⟨Z745,Z4370,Z745,Z745⟩,⟨Z1712,Z5122,Z1712,Z1712⟩,⟨(R u48 Z2360 48),Z6138,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3451,(R (R Z7243 u74 74) u89 89),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3517,(R (R Z7322 u19 19) u83 83),(R (R u65 Z34 65) u67 67)⟩,⟨(R u48 (R u32 Z787 32) 48),Z4438,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u51 Z1773 51),Z5176,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2431 112),(R Z6198 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z283,Z3752,Z7534,Z283⟩,⟨Z1148,Z4652,Z1148,Z1148⟩,⟨Z1953,Z5300,Z1953,Z1953⟩,⟨(R Z2783 u114 114),(R (R Z6420 u19 19) u83 83),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨(R u65 Z450 65),Z4006,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1412 u83 83) u89 89),Z4805,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2116,Z5712,Z2116,Z2116⟩,⟨Z3031,(R (R Z6766 u19 19) u83 83),Z3031,Z3031⟩⟩,⟨⟨Z646,Z4206,Z646,Z646⟩,⟨(R u32 Z1578 32),Z4996,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2253 48),Z6004,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3321,Z7072,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z146,Z3561,Z7368,Z146⟩,⟨Z921,Z4488,Z921,Z921⟩,⟨Z1827,Z5211,Z1827,Z1827⟩,⟨(R u48 Z2471 48),Z6253,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z305,Z3827,(R (R Z7588 u19 19) u83 83),Z305⟩,⟨(R u32 Z1221 32),Z4692,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1990,Z5453,Z1990,Z1990⟩,⟨(R (R Z2861 u52 52) u55 55),(R Z6516 u89 89),(R (R Z2861 u52 52) u55 55),(R (R Z2861 u52 52) u55 55)⟩⟩,⟨⟨Z529,Z4062,Z529,Z529⟩,⟨(R u96 Z1450 96),Z4867,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2156,Z5788,Z2156,Z2156⟩,⟨(R Z3078 u52 52),(R (R Z6813 u19 19) u83 83),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z667,Z4254,Z667,Z667⟩,⟨(R u32 Z1629 32),Z5056,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2292,(R (R Z6050 u19 19) u83 83),Z2292,Z2292⟩,⟨Z3372,(R Z7120 u89 89),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z180,Z3639,(R (R Z7415 u19 19) u83 83),Z180⟩,⟨(R u116 Z1030 116),Z4532,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1871,Z5239,Z1871,Z1871⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),Z6314,(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩⟩,⟨⟨Z342,Z3863,(R (R Z7615 u19 19) u83 83),Z342⟩,⟨Z1307,Z4735,Z1307,Z1307⟩,⟨(R u119 Z2023 119),Z5580,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2959,Z6569,Z2959,Z2959⟩⟩,⟨⟨(R Z560 u67 67),Z4100,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),Z4916,(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,⟨Z2204,Z5864,Z2204,Z2204⟩,⟨(R u61 (R Z3128 u57 57) 61),(R (R Z6933 u19 19) u83 83),(R u61 (R Z3128 u57 57) 61),(R u61 (R Z3128 u57 57) 61)⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4326,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u96 Z1651 96),Z5072,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2336,(R Z6102 u74 74),Z2336,Z2336⟩,⟨Z3422,(R Z7207 u74 74),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3680,Z7459,(R u65 Z233 65)⟩,⟨(R u21 Z1105 21),Z4598,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1920,Z5264,Z1920,Z1920⟩,⟨Z2749,Z6381,Z2749,Z2749⟩⟩,⟨⟨Z375,Z3881,Z7734,Z375⟩,⟨(R Z1355 u89 89),Z4760,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2065 112),Z5658,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2993 u114 114),Z6646,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z611,Z4150,Z611,Z611⟩,⟨(R u96 Z1546 96),Z4934,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2231,Z5958,Z2231,Z2231⟩,⟨(R u119 Z3254 119),(R (R Z6968 u19 19) u83 83),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z749,Z4386,Z749,Z749⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5133,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2364 48),Z6158,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3456,(R Z7257 u74 74),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3525,(R (R Z7327 u19 19) u83 83),(R u65 Z67 65)⟩,⟨(R u112 (R u96 Z813 96) 112),Z4448,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u51 Z1785 51),Z5183,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u112 Z2435 112),(R Z6214 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z289,Z3759,Z7541,Z289⟩,⟨(R u119 Z1194 119),Z4662,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1960,Z5305,Z1960,Z1960⟩,⟨(R u119 Z2816 119),(R (R Z6424 u19 19) u83 83),(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨Z475,Z4022,Z475,Z475⟩,⟨(R u32 Z1419 32),Z4828,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2125,Z5724,Z2125,Z2125⟩,⟨Z3038,(R (R Z6780 u19 19) u83 83),Z3038,Z3038⟩⟩,⟨⟨Z651,Z4216,Z651,Z651⟩,⟨(R u32 Z1582 32),Z5007,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2260 48),Z6022,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3326,(R (R Z7082 u19 19) u83 83),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z150,Z3577,Z7378,Z150⟩,⟨(R Z931 u114 114),Z4496,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R u116 Z1847 116),Z5215,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u112 Z2476 112),Z6274,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z310,Z3831,(R (R Z7594 u19 19) u83 83),Z310⟩,⟨(R u96 Z1236 96),Z4700,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2007,Z5480,Z2007,Z2007⟩,⟨(R Z2866 u52 52),Z6533,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R Z534 u9 9),Z4070,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1457 96),Z4900,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2164,Z5814,Z2164,Z2164⟩,⟨(R u116 Z3087 116),(R Z6837 u89 89),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z671,Z4274,Z671,Z671⟩,⟨(R u32 Z1637 32),Z5060,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2304,Z6062,Z2304,Z2304⟩,⟨Z3380,(R Z7174 u74 74),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z185,Z3656,(R (R Z7421 u19 19) u83 83),Z185⟩,⟨(R Z1036 u83 83),Z4542,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5247,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2673 116),Z6342,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R Z349 u67 67),Z3869,(R (R Z7630 u19 19) u83 83),(R Z349 u67 67)⟩,⟨Z1314,Z4740,Z1314,Z1314⟩,⟨(R u48 Z2035 48),Z5592,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2968 u50 50) u57 57),Z6582,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z565,Z4110,Z565,Z565⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),Z4922,(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,⟨Z2212,Z5870,Z2212,Z2212⟩,⟨(R u61 Z3163 61),(R (R Z6946 u19 19) u83 83),(R u61 Z3163 61),(R u61 Z3163 61)⟩⟩,⟨⟨Z724,Z4342,Z724,Z724⟩,⟨(R u96 Z1655 96),Z5091,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6111,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3434,(R (R (R Z7217 u19 19) u74 74) u83 83),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z261,Z3699,(R (R Z7492 u19 19) u83 83),Z261⟩,⟨Z1134,Z4610,Z1134,Z1134⟩,⟨Z1930,Z5277,Z1930,Z1930⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R (R Z6407 u19 19) u83 83) u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z380,Z3886,Z380,Z380⟩,⟨(R Z1359 u74 74),Z4769,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2073 112),Z5676,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2998 u114 114),(R (R Z6718 u19 19) u83 83),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z616,Z4164,Z616,Z616⟩,⟨(R u96 Z1556 96),Z4953,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2235,Z5970,Z2235,Z2235⟩,⟨Z3264,Z7004,Z3264,Z3264⟩⟩,⟨⟨Z764,Z4398,Z764,Z764⟩,⟨Z1751,Z5140,Z1751,Z1751⟩,⟨(R u48 Z2404 48),(R Z6176 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3464,(R Z7285 u74 74),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3493,Z7299,(R u65 Z21 65)⟩,⟨Z769,Z4410,Z769,Z769⟩,⟨(R Z1761 u114 114),Z5145,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u48 Z2409 48),(R (R (R Z6182 u19 19) u74 74) u83 83),(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z3708,(R (R Z7499 u19 19) u83 83),(R (R Z270 u2 2) u5 5)⟩,⟨Z1141,Z4628,Z1141,Z1141⟩,⟨Z1937,Z5292,Z1937,Z1937⟩,⟨Z2770,(R (R Z6412 u19 19) u83 83),Z2770,Z2770⟩⟩,⟨⟨Z392,Z3984,Z392,Z392⟩,⟨Z1396,Z4775,Z1396,Z1396⟩,⟨Z2084,Z5688,Z2084,Z2084⟩,⟨Z3009,Z6745,Z3009,Z3009⟩⟩,⟨⟨Z628,Z4190,Z628,Z628⟩,⟨(R u96 Z1561 96),Z4960,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2240,(R Z5986 u89 89),Z2240,Z2240⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7050 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3536,(R Z7346 u89 89),(R u1 Z90 1)⟩,⟨Z883,Z4462,Z883,Z883⟩,⟨(R (R Z1815 u67 67) u115 115),Z5191,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2460 48),(R Z6228 u74 74),(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z294,Z3764,(R (R (R Z7578 u19 19) u83 83) u89 89),Z294⟩,⟨(R u32 Z1209 32),Z4674,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z1971 u110 110),Z5362,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u119 Z2833 119),(R (R Z6440 u19 19) u83 83),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4038,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1430 32),Z4854,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2134,Z5743,Z2134,Z2134⟩,⟨(R Z3049 u115 115),Z6798,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z657,Z4232,Z657,Z657⟩,⟨(R u96 Z1603 96),Z5022,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2275 112),Z6039,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3335,(R (R Z7097 u19 19) u83 83),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z161,Z3617,(R Z7400 u89 89),Z161⟩,⟨(R Z1010 u19 19),Z4512,(R Z1010 u19 19),(R Z1010 u19 19)⟩,⟨(R u116 Z1856 116),Z5225,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u112 Z2485 112),Z6293,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z329,Z3849,(R (R Z7602 u19 19) u83 83),Z329⟩,⟨(R u96 Z1245 96),Z4720,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2016,Z5505,Z2016,Z2016⟩,⟨(R u119 Z2876 119),Z6544,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z544,Z4086,Z544,Z544⟩,⟨(R u21 Z1480 21),Z4907,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R (R Z2184 u74 74) u110 110),Z5845,(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨Z3101,(R (R (R Z6904 u19 19) u74 74) u83 83),Z3101,Z3101⟩⟩,⟨⟨Z689,Z4294,Z689,Z689⟩,⟨(R u96 Z1644 96),Z5065,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u61 Z2311 61),Z6072,(R u61 Z2311 61),(R u61 Z2311 61)⟩,⟨Z3395,(R Z7185 u74 74),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3666,(R Z7439 u89 89),(R Z190 u67 67)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4568,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1901,Z5257,Z1901,Z1901⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z6357 u89 89),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩⟩,⟨⟨Z356,Z3874,(R Z7702 u89 89),Z356⟩,⟨Z1324,Z4746,Z1324,Z1324⟩,⟨(R u48 Z2045 48),Z5606,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2978,Z6601,Z2978,Z2978⟩⟩,⟨⟨Z586,Z4124,Z586,Z586⟩,⟨(R u32 Z1523 32),Z4927,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2224,Z5883,Z2224,Z2224⟩,⟨Z3202,Z6954,Z3202,Z3202⟩⟩,⟨⟨Z739,Z4358,Z739,Z739⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5107,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2351 48),(R Z6126 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3446,(R (R (R Z7224 u19 19) u74 74) u83 83),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3512,Z7317,(R u65 Z30 65)⟩,⟨Z774,Z4426,Z774,Z774⟩,⟨Z1770,Z5160,Z1770,Z1770⟩,⟨(R u112 Z2428 112),(R (R Z6192 u74 74) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z277,Z3719,Z7524,Z277⟩,⟨(R Z1145 u85 85),Z4642,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1946,Z5296,Z1946,Z1946⟩,⟨Z2780,(R (R Z6417 u19 19) u83 83),Z2780,Z2780⟩⟩,⟨⟨Z405,Z3996,Z405,Z405⟩,⟨(R Z1409 u89 89),Z4779,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5704,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u51 Z3019 51),(R Z6755 u74 74),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4198,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1574 32),Z4980,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2247 48),Z5994,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3317,Z7066,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3557,Z7355,(R u1 Z103 1)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4478,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1820,Z5203,Z1820,Z1820⟩,⟨(R u48 Z2465 48),(R (R Z6242 u19 19) u83 83),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z298,Z3817,(R (R (R Z7583 u19 19) u83 83) u89 89),Z298⟩,⟨(R u32 Z1216 32),Z4682,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1977,Z5422,Z1977,Z1977⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z6498 u89 89),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z519,Z4054,Z519,Z519⟩,⟨(R u96 Z1444 96),Z4863,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2144,Z5749,Z2144,Z2144⟩,⟨(R Z3073 u52 52),(R (R Z6809 u19 19) u83 83),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z663,Z4242,Z663,Z663⟩,⟨(R u96 Z1607 96),Z5046,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2285 112),Z6045,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3341,(R (R Z7102 u19 19) u83 83),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3632,(R (R (R Z7412 u19 19) u83 83) u89 89),(R Z165 u2 2)⟩,⟨Z1027,Z4526,Z1027,Z1027⟩,⟨(R u116 Z1863 116),Z5235,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u113 Z2517 113),(R Z6306 u89 89),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z336,Z3860,(R (R Z7609 u19 19) u83 83),Z336⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4732,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2020 119),Z5537,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R (R Z2942 u89 89) u125 125),Z6560,(R (R Z2942 u89 89) u125 125),(R (R Z2942 u89 89) u125 125)⟩⟩,⟨⟨Z551,Z4094,Z551,Z551⟩,⟨(R u61 Z1485 61),Z4912,(R u61 Z1485 61),(R u61 Z1485 61)⟩,⟨Z2189,Z5859,Z2189,Z2189⟩,⟨(R u61 Z3121 61),Z6923,(R u61 Z3121 61),(R u61 Z3121 61)⟩⟩,⟨⟨Z695,Z4310,Z695,Z695⟩,⟨(R u96 Z1648 96),Z5069,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u61 Z2315 61),Z6084,(R u61 Z2315 61),(R u61 Z2315 61)⟩,⟨Z3417,(R (R Z7191 u74 74) u89 89),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3674,Z7448,(R u65 Z225 65)⟩,⟨(R u21 Z1101 21),Z4582,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1911,Z5261,Z1911,Z1911⟩,⟨(R u119 (R u113 Z2719 113) 119),Z6366,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z366,Z3878,(R Z7715 u89 89),Z366⟩,⟨Z1348,Z4754,Z1348,Z1348⟩,⟨(R u112 Z2058 112),Z5645,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2985,Z6634,Z2985,Z2985⟩⟩,⟨⟨Z599,Z4142,Z599,Z599⟩,⟨(R u32 Z1533 32),Z4931,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2228,Z5943,Z2228,Z2228⟩,⟨(R (R Z3208 u110 110) u125 125),(R (R Z6963 u19 19) u83 83),(R (R Z3208 u110 110) u125 125),(R (R Z3208 u110 110) u125 125)⟩⟩,⟨⟨Z746,Z4374,Z746,Z746⟩,⟨Z1723,Z5126,Z1723,Z1723⟩,⟨(R u48 Z2361 48),Z6142,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3452,(R (R Z7246 u74 74) u89 89),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3521,(R (R Z7323 u19 19) u83 83),(R u65 Z62 65)⟩,⟨(R u48 (R u32 Z793 32) 48),Z4442,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u51 Z1775 51),Z5177,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u112 Z2432 112),(R Z6202 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z286,Z3756,Z7536,Z286⟩,⟨(R u21 Z1162 21),Z4654,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1954,Z5301,Z1954,Z1954⟩,⟨(R Z2785 u114 114),(R (R Z6421 u19 19) u83 83),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4010,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1413,Z4807,Z1413,Z1413⟩,⟨Z2119,Z5718,Z2119,Z2119⟩,⟨Z3032,(R Z6768 u89 89),Z3032,Z3032⟩⟩,⟨⟨Z647,Z4210,Z647,Z647⟩,⟨(R u32 Z1579 32),Z5001,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2254 48),Z6012,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3322,Z7073,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z147,Z3564,Z7370,Z147⟩,⟨Z923,Z4490,Z923,Z923⟩,⟨(R Z1843 u52 52),Z5212,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2473 112),Z6254,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z306,Z3828,(R (R Z7589 u19 19) u83 83),Z306⟩,⟨(R u96 Z1229 96),Z4694,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2001 u55 55),Z5455,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R (R Z2862 u52 52) u55 55),(R Z6522 u89 89),(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨Z530,Z4064,Z530,Z530⟩,⟨(R u96 Z1451 96),Z4868,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2157,Z5800,Z2157,Z2157⟩,⟨(R u116 Z3080 116),(R (R Z6815 u19 19) u83 83),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z668,Z4262,Z668,Z668⟩,⟨(R u32 Z1633 32),Z5057,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2295,(R (R Z6052 u19 19) u83 83),Z2295,Z2295⟩,⟨Z3375,(R Z7125 u89 89),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z181,Z3641,(R (R Z7416 u19 19) u83 83),Z181⟩,⟨(R u116 Z1031 116),Z4534,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1873,Z5240,Z1873,Z1873⟩,⟨(R u51 (R u49 Z2589 49) 51),Z6320,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z346,Z3864,(R (R Z7616 u19 19) u83 83),Z346⟩,⟨Z1310,Z4736,Z1310,Z1310⟩,⟨Z2025,Z5583,Z2025,Z2025⟩,⟨Z2962,Z6570,Z2962,Z2962⟩⟩,⟨⟨(R Z562 u67 67),Z4102,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R (R Z1515 u89 89) u125 125),Z4919,(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨Z2205,Z5865,Z2205,Z2205⟩,⟨(R u61 (R (R Z3130 u53 53) u57 57) 61),(R Z6935 u89 89),(R u61 (R (R Z3130 u53 53) u57 57) 61),(R u61 (R (R Z3130 u53 53) u57 57) 61)⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4330,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u96 Z1652 96),Z5077,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2339,(R Z6104 u74 74),Z2339,Z2339⟩,⟨Z3427,(R Z7210 u74 74),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3683,Z7461,(R u65 Z238 65)⟩,⟨Z1114,Z4600,Z1114,Z1114⟩,⟨Z1922,Z5265,Z1922,Z1922⟩,⟨Z2750,Z6384,Z2750,Z2750⟩⟩,⟨⟨Z377,Z3883,Z7749,Z377⟩,⟨(R (R Z1356 u74 74) u89 89),Z4762,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 Z2067 112),Z5661,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2994 u114 114),Z6680,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z612 u74 74),Z4154,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1547 96),Z4935,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2232,(R Z5962 u74 74),Z2232,Z2232⟩,⟨(R u119 Z3255 119),(R (R Z6969 u19 19) u83 83),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z761,Z4390,Z761,Z761⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5137,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2401,(R Z6170 u74 74),Z2401,Z2401⟩,⟨Z3460,(R Z7262 u74 74),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3527,(R (R Z7329 u19 19) u83 83),(R u65 Z68 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4450,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1787 u33 33),Z5184,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2436 112),(R Z6216 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z290,Z3760,Z7543,Z290⟩,⟨(R (R Z1195 u83 83) u85 85),Z4664,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z1962,Z5306,Z1962,Z1962⟩,⟨(R u119 Z2821 119),(R (R Z6429 u19 19) u83 83),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z478,Z4026,Z478,Z478⟩,⟨(R u32 Z1420 32),Z4848,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2128,Z5727,Z2128,Z2128⟩,⟨Z3041,Z6783,Z3041,Z3041⟩⟩,⟨⟨Z652,Z4222,Z652,Z652⟩,⟨(R u96 Z1599 96),Z5011,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2261 48),Z6030,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3327,Z7087,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z151,Z3613,Z7381,Z151⟩,⟨(R Z932 u114 114),Z4498,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨Z1848,Z5216,Z1848,Z1848⟩,⟨(R u112 Z2481 112),Z6276,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z318,Z3832,(R (R Z7595 u19 19) u83 83),Z318⟩,⟨(R u96 Z1238 96),Z4706,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u119 Z2009 119),Z5493,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 (R u116 Z2867 116) 119),Z6534,(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨(R Z536 u9 9),Z4074,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1458 96),Z4902,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2165,Z5815,Z2165,Z2165⟩,⟨(R u116 Z3092 116),Z6841,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z676,Z4278,Z676,Z676⟩,⟨(R u32 Z1638 32),Z5061,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u61 Z2305 61),Z6064,(R u61 Z2305 61),(R u61 Z2305 61)⟩,⟨Z3385,(R (R (R Z7175 u19 19) u74 74) u83 83),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z186,Z3658,(R Z7434 u89 89),Z186⟩,⟨(R u21 Z1044 21),Z4546,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5253,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2674 116),Z6344,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R Z351 u67 67),Z3870,(R Z7692 u89 89),(R Z351 u67 67)⟩,⟨Z1315,Z4741,Z1315,Z1315⟩,⟨(R u48 Z2038 48),Z5597,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6584,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z567,Z4114,Z567,Z567⟩,⟨Z1519,Z4923,Z1519,Z1519⟩,⟨Z2214,Z5871,Z2214,Z2214⟩,⟨(R u61 Z3164 61),(R Z6948 u89 89),(R u61 Z3164 61),(R u61 Z3164 61)⟩⟩,⟨⟨Z735,Z4344,Z735,Z735⟩,⟨(R u96 Z1656 96),Z5100,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6112,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3436,(R (R (R Z7218 u19 19) u74 74) u83 83),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z262,Z3701,(R (R Z7493 u19 19) u83 83),Z262⟩,⟨Z1137,Z4614,Z1137,Z1137⟩,⟨Z1931,Z5279,Z1931,Z1931⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R (R Z6408 u19 19) u83 83) u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z382,Z3974,Z382,Z382⟩,⟨Z1360,Z4770,Z1360,Z1360⟩,⟨(R u112 Z2074 112),Z5678,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2999,Z6722,Z2999,Z2999⟩⟩,⟨⟨(R Z617 u74 74),Z4166,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1557 96),Z4955,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2236,Z5974,Z2236,Z2236⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7028,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z765,Z4400,Z765,Z765⟩,⟨Z1753,Z5141,Z1753,Z1753⟩,⟨(R u48 Z2405 48),(R Z6177 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3465,(R Z7290 u74 74),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3495,(R (R Z7307 u19 19) u83 83),(R u65 Z22 65)⟩,⟨Z771,Z4414,Z771,Z771⟩,⟨(R Z1762 u114 114),Z5146,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u48 Z2410 48),(R (R (R Z6183 u19 19) u74 74) u83 83),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3710,(R Z7513 u89 89),(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1142 u85 85),Z4632,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1942,Z5293,Z1942,Z1942⟩,⟨Z2774,(R (R Z6413 u19 19) u83 83),Z2774,Z2774⟩⟩,⟨⟨Z401,Z3986,Z401,Z401⟩,⟨Z1405,Z4776,Z1405,Z1405⟩,⟨(R (R Z2105 u9 9) u33 33),Z5692,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u51 Z3016 51),(R Z6750 u74 74),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z634,Z4192,Z634,Z634⟩,⟨Z1570,Z4961,Z1570,Z1570⟩,⟨Z2241,(R Z5988 u89 89),Z2241,Z2241⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7053,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3540,(R Z7350 u89 89),(R u1 Z92 1)⟩,⟨Z894,Z4466,Z894,Z894⟩,⟨(R (R Z1817 u67 67) u115 115),Z5192,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2461 48),Z6236,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z295,Z3810,(R (R (R Z7579 u19 19) u83 83) u89 89),Z295⟩,⟨(R u32 Z1210 32),Z4676,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z1972 u110 110),Z5368,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u119 (R Z2834 u115 115) 119),(R (R Z6442 u19 19) u83 83),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨Z512,Z4046,Z512,Z512⟩,⟨(R u32 Z1431 32),Z4858,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2135,Z5744,Z2135,Z2135⟩,⟨(R Z3050 u115 115),Z6803,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z658,Z4234,Z658,Z658⟩,⟨(R u96 Z1604 96),Z5023,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2279 112),Z6040,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3337,(R (R Z7098 u19 19) u83 83),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3618,Z7403,(R Z162 u2 2)⟩,⟨(R (R Z1011 u19 19) u52 52),Z4514,(R (R Z1011 u19 19) u52 52),(R (R Z1011 u19 19) u52 52)⟩,⟨(R u116 Z1858 116),Z5226,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u112 (R Z2487 u110 110) 112),Z6294,(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩⟩,⟨⟨Z330,Z3854,(R (R Z7603 u19 19) u83 83),Z330⟩,⟨(R u96 Z1247 96),Z4722,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u119 Z2017 119),Z5507,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u113 Z2921 113),Z6550,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z545,Z4088,Z545,Z545⟩,⟨(R u61 (R u21 Z1481 21) 61),Z4908,(R u61 (R u21 Z1481 21) 61),(R u61 (R u21 Z1481 21) 61)⟩,⟨(R (R Z2185 u74 74) u110 110),Z5849,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨(R u61 Z3108 61),(R Z6908 u74 74),(R u61 Z3108 61),(R u61 Z3108 61)⟩⟩,⟨⟨Z692,Z4296,Z692,Z692⟩,⟨(R u96 Z1645 96),Z5066,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u61 Z2312 61),Z6074,(R u61 Z2312 61),(R u61 Z2312 61)⟩,⟨Z3397,(R Z7186 u74 74),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3668,(R Z7441 u89 89),(R Z191 u67 67)⟩,⟨Z1095,Z4572,Z1095,Z1095⟩,⟨Z1905,Z5258,Z1905,Z1905⟩,⟨(R u116 (R Z2679 u115 115) 116),Z6361,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨Z359,Z3875,(R Z7703 u89 89),Z359⟩,⟨Z1327,Z4749,Z1327,Z1327⟩,⟨(R u48 Z2047 48),Z5618,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2979,Z6609,Z2979,Z2979⟩⟩,⟨⟨Z588,Z4130,Z588,Z588⟩,⟨(R u32 Z1530 32),Z4928,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2225,(R Z5887 u74 74),Z2225,Z2225⟩,⟨(R (R Z3205 u110 110) u125 125),(R (R (R Z6960 u19 19) u83 83) u89 89),(R (R Z3205 u110 110) u125 125),(R (R Z3205 u110 110) u125 125)⟩⟩,⟨⟨Z740,Z4362,Z740,Z740⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5116,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2352 48),Z6130,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3447,(R (R (R Z7225 u19 19) u74 74) u83 83),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3514,Z7318,(R u65 Z31 65)⟩,⟨Z775,Z4430,Z775,Z775⟩,⟨(R u51 Z1771 51),Z5163,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u112 Z2429 112),(R Z6194 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z281,Z3721,Z7526,Z281⟩,⟨(R Z1146 u85 85),Z4646,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1950,Z5298,Z1950,Z1950⟩,⟨(R Z2781 u114 114),(R (R Z6418 u19 19) u83 83),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R u65 Z443 65),Z3998,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1410 u83 83) u89 89),Z4782,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2110,Z5706,Z2110,Z2110⟩,⟨Z3026,(R Z6761 u74 74),Z3026,Z3026⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4200,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1575 32),Z4981,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2248 48),Z5998,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3318,(R (R Z7069 u19 19) u83 83),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z113 u19 19),Z3559,Z7360,(R Z113 u19 19)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4482,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1822,Z5206,Z1822,Z1822⟩,⟨(R u48 Z2467 48),(R (R Z6244 u19 19) u83 83),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z299,Z3823,(R (R (R Z7585 u19 19) u83 83) u89 89),Z299⟩,⟨(R u32 Z1218 32),Z4686,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1981,Z5436,Z1981,Z1981⟩,⟨(R u119 (R Z2839 u115 115) 119),(R Z6502 u89 89),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨Z520,Z4056,Z520,Z520⟩,⟨(R u96 Z1445 96),Z4865,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2145,Z5752,Z2145,Z2145⟩,⟨Z3075,(R (R Z6810 u19 19) u83 83),Z3075,Z3075⟩⟩,⟨⟨Z665,Z4246,Z665,Z665⟩,⟨(R u96 Z1608 96),Z5053,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2286 112),Z6046,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3351,(R (R Z7104 u19 19) u83 83),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z178,Z3635,(R (R Z7413 u19 19) u83 83),Z178⟩,⟨(R u116 Z1028 116),Z4528,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u116 Z1864 116),Z5236,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u113 Z2518 113),(R Z6308 u89 89),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z340,Z3861,(R (R Z7610 u19 19) u83 83),Z340⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4733,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2021,Z5540,Z2021,Z2021⟩,⟨Z2946,Z6562,Z2946,Z2946⟩⟩,⟨⟨Z557,Z4096,Z557,Z557⟩,⟨(R u61 (R u21 Z1486 21) 61),Z4913,(R u61 (R u21 Z1486 21) 61),(R u61 (R u21 Z1486 21) 61)⟩,⟨Z2202,Z5861,Z2202,Z2202⟩,⟨(R u61 (R (R Z3126 u53 53) u57 57) 61),Z6930,(R u61 (R (R Z3126 u53 53) u57 57) 61),(R u61 (R (R Z3126 u53 53) u57 57) 61)⟩⟩,⟨⟨Z697,Z4318,Z697,Z697⟩,⟨(R u96 Z1649 96),Z5070,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2332,Z6090,Z2332,Z2332⟩,⟨Z3418,(R (R (R Z7202 u19 19) u74 74) u83 83),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3675,Z7451,(R u65 Z227 65)⟩,⟨(R u21 Z1102 21),Z4586,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1918,Z5262,Z1918,Z1918⟩,⟨Z2734,Z6370,Z2734,Z2734⟩⟩,⟨⟨Z372,Z3879,(R Z7724 u89 89),Z372⟩,⟨Z1351,Z4757,Z1351,Z1351⟩,⟨(R u112 Z2061 112),Z5649,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2988,Z6636,Z2988,Z2988⟩⟩,⟨⟨Z600,Z4146,Z600,Z600⟩,⟨(R u32 Z1534 32),Z4932,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2229,Z5954,Z2229,Z2229⟩,⟨Z3211,(R (R Z6964 u19 19) u83 83),Z3211,Z3211⟩⟩,⟨⟨Z747,Z4378,Z747,Z747⟩,⟨(R (R Z1733 u33 33) u50 50),Z5127,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2362 48),Z6150,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3454,(R Z7248 u74 74),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3522,(R (R Z7324 u19 19) u83 83),(R u65 Z64 65)⟩,⟨(R u48 (R u32 Z796 32) 48),Z4444,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u51 Z1782 51),Z5178,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2433 112),(R Z6206 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z287,Z3757,Z7537,Z287⟩,⟨(R (R Z1173 u19 19) u55 55),Z4656,(R (R Z1173 u19 19) u55 55),(R (R Z1173 u19 19) u55 55)⟩,⟨Z1956,Z5303,Z1956,Z1956⟩,⟨(R Z2786 u114 114),(R (R Z6422 u19 19) u83 83),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z471,Z4014,Z471,Z471⟩,⟨(R u32 Z1414 32),Z4812,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2121,Z5720,Z2121,Z2121⟩,⟨Z3035,Z6770,Z3035,Z3035⟩⟩,⟨⟨Z648,Z4212,Z648,Z648⟩,⟨(R u32 Z1580 32),Z5002,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2255 48),Z6018,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3323,Z7074,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z148,Z3566,Z7374,Z148⟩,⟨Z926,Z4492,Z926,Z926⟩,⟨(R Z1844 u52 52),Z5213,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2474 112),Z6261,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z308,Z3829,(R (R Z7590 u19 19) u83 83),Z308⟩,⟨(R u96 Z1232 96),Z4696,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2002 u55 55),Z5459,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z2864 u55 55),(R Z6524 u89 89),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z531,Z4066,Z531,Z531⟩,⟨(R u96 Z1452 96),Z4870,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2159,Z5809,Z2159,Z2159⟩,⟨Z3081,(R (R Z6816 u19 19) u83 83),Z3081,Z3081⟩⟩,⟨⟨Z669,Z4266,Z669,Z669⟩,⟨(R u32 Z1634 32),Z5058,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2302,(R Z6058 u89 89),Z2302,Z2302⟩,⟨Z3376,Z7130,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z182,Z3651,(R (R Z7418 u19 19) u83 83),Z182⟩,⟨(R u116 Z1034 116),Z4536,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5241,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u116 Z2671 116),Z6324,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨(R Z347 u67 67),Z3866,(R (R Z7624 u19 19) u83 83),(R Z347 u67 67)⟩,⟨Z1312,Z4737,Z1312,Z1312⟩,⟨Z2030,Z5586,Z2030,Z2030⟩,⟨Z2965,Z6574,Z2965,Z2965⟩⟩,⟨⟨(R Z563 u67 67),Z4104,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R (R Z1516 u85 85) u125 125),Z4920,(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,⟨Z2208,Z5866,Z2208,Z2208⟩,⟨(R u61 (R (R Z3131 u53 53) u57 57) 61),Z6936,(R u61 (R (R Z3131 u53 53) u57 57) 61),(R u61 (R (R Z3131 u53 53) u57 57) 61)⟩⟩,⟨⟨(R Z721 u110 110),Z4334,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u96 Z1653 96),Z5078,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6106,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3432,(R Z7213 u74 74),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3684,(R (R (R Z7490 u19 19) u83 83) u89 89),(R Z244 u85 85)⟩,⟨Z1121,Z4604,Z1121,Z1121⟩,⟨Z1923,Z5266,Z1923,Z1923⟩,⟨Z2754,Z6390,Z2754,Z2754⟩⟩,⟨⟨Z378,Z3884,Z7773,Z378⟩,⟨(R (R Z1357 u74 74) u89 89),Z4767,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u112 Z2070 112),Z5662,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2996 u114 114),Z6684,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z613 u74 74),Z4158,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1548 96),Z4936,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2233,(R Z5964 u74 74),Z2233,Z2233⟩,⟨Z3256,(R Z6987 u89 89),Z3256,Z3256⟩⟩,⟨⟨Z762,Z4394,Z762,Z762⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5138,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2402 48),(R Z6172 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3462,(R Z7263 u74 74),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3528,(R (R Z7330 u19 19) u83 83),(R u65 Z71 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4452,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1796,Z5185,Z1796,Z1796⟩,⟨(R u112 Z2437 112),(R Z6222 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z291,Z3761,Z7549,Z291⟩,⟨Z1201,Z4666,Z1201,Z1201⟩,⟨Z1963,Z5309,Z1963,Z1963⟩,⟨(R u119 Z2822 119),(R (R Z6430 u19 19) u83 83),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4028,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1424 32),Z4850,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2130,Z5733,Z2130,Z2130⟩,⟨Z3044,Z6791,Z3044,Z3044⟩⟩,⟨⟨Z653,Z4226,Z653,Z653⟩,⟨(R u96 Z1600 96),Z5014,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2269 112),(R Z6034 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3328,Z7090,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z158,Z3614,Z7390,Z158⟩,⟨(R Z933 u114 114),Z4502,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨(R u116 Z1850 116),Z5217,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2482 112),Z6282,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z320,Z3842,(R (R Z7597 u19 19) u83 83),Z320⟩,⟨(R u96 Z1241 96),Z4710,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2010,Z5498,Z2010,Z2010⟩,⟨(R u119 Z2870 119),Z6538,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z539,Z4078,Z539,Z539⟩,⟨Z1466,Z4903,Z1466,Z1466⟩,⟨Z2170,Z5816,Z2170,Z2170⟩,⟨(R u116 Z3093 116),Z6887,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z678,Z4282,Z678,Z678⟩,⟨(R u32 Z1639 32),Z5062,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2306,Z6065,Z2306,Z2306⟩,⟨Z3392,(R (R Z7177 u74 74) u89 89),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z187,Z3660,(R Z7435 u89 89),Z187⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4550,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5254,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R (R Z6349 u19 19) u83 83),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩⟩,⟨⟨(R Z352 u67 67),Z3871,(R Z7694 u89 89),(R Z352 u67 67)⟩,⟨Z1316,Z4742,Z1316,Z1316⟩,⟨(R u48 Z2039 48),Z5601,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6590,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z568,Z4116,Z568,Z568⟩,⟨(R u32 Z1520 32),Z4924,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2217,Z5872,Z2217,Z2217⟩,⟨(R u61 Z3165 61),Z6949,(R u61 Z3165 61),(R u61 Z3165 61)⟩⟩,⟨⟨Z736,Z4346,Z736,Z736⟩,⟨(R u96 Z1657 96),Z5101,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6113,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3437,(R (R (R Z7219 u19 19) u74 74) u83 83),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z263,Z3703,(R (R Z7494 u19 19) u83 83),Z263⟩,⟨Z1138,Z4618,Z1138,Z1138⟩,⟨Z1933,Z5280,Z1933,Z1933⟩,⟨Z2763,(R (R Z6409 u19 19) u83 83),Z2763,Z2763⟩⟩,⟨⟨Z386,Z3976,Z386,Z386⟩,⟨Z1363,Z4771,Z1363,Z1363⟩,⟨(R u112 Z2076 112),Z5679,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u51 Z3004 51),Z6732,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z618,Z4172,Z618,Z618⟩,⟨(R u96 Z1558 96),Z4956,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2237,(R (R Z5977 u19 19) u83 83),Z2237,Z2237⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7034,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z766,Z4404,Z766,Z766⟩,⟨Z1756,Z5142,Z1756,Z1756⟩,⟨(R u48 Z2406 48),(R Z6178 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3467,(R (R Z7294 u19 19) u83 83),Z3467,Z3467⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42056 ok42056)
