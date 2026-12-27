import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s16212 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 134148203511834) (lf 548875) (lf 548875)) (lf 1459208065542299714) (lf 3277077) (lf 107761266884616)) (node (node (lf 1243022086335823893) (lf 13153894436) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 1089990970954121427) (lf 3391829) (lf 76973062012940)) (node (node (lf 22542605918217) (lf 134148204101682) (lf 22542605918217) (lf 22542605918217)) (lf 1925349) (lf 774708756708950046) (lf 882783599538503694)) (node (lf 30239992635415) (lf 1675407238955171892) (lf 1117024657037197379) (lf 945863679390810132))) (node (node (node (lf 110511187435657) (lf 409626) (lf 110511187435657) (lf 110511187435657)) (lf 127008023109831) (lf 3195173) (lf 639588114242846732)) (node (node (lf 48929945346057) (lf 135247849947172) (lf 48929945346057) (lf 48929945346057)) (lf 134154714497220) (lf 3178861) (lf 9002956940865608237068)) (node (node (lf 7181033483) (lf 9003056050843736145988) (lf 7181033483) (lf 7181033483)) (lf 135255501365446) (lf 783720897659125804) (lf 135249460641806)) (node (lf 16711622809) (lf 113643749955258445145505848) (lf 9298113875234985246772) (lf 884756))) (node (node (node (lf 42334217805837) (lf 1044950569250865178) (lf 42334217805837) (lf 42334217805837)) (lf 128106595131529) (lf 3326251) (lf 76973061865484)) (node (node (lf 10404369013426501148682) (lf 1098986069003108390) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 8120901717) (lf 3375485) (lf 945833992576466958)) (node (node (lf 4228243495) (lf 1098987168515063878) (lf 4228243495) (lf 4228243495)) (lf 9150634525732254580904) (lf 963869287243235380) (lf 108856348983316)) (node (lf 8389107771) (lf 16980599029) (lf 7231763262812585050120) (lf 1125982378402201622))) (node (node (node (lf 113810124972175) (lf 108856349081636) (lf 113810124972175) (lf 113810124972175)) (lf 1695823) (lf 3260741) (lf 9395453964)) (node (node (lf 270365) (lf 107759387836466) (lf 270365) (lf 270365)) (lf 1745101) (lf 1134986279256612880) (lf 882783596853886990)) (node (node (lf 1378133375436881971) (lf 134155988795496) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 13429788191944845393964) (lf 1135009371618508858) (lf 3355754516)) (node (lf 17114325175) (lf 3285391) (lf 9127018504) (lf 9002956946363166375958)))) (node (node (node (node (lf 1335443) (lf 107756703236122) (lf 1335443) (lf 1335443)) (lf 125908377215173) (lf 3326231) (lf 8560235080896750436360)) (node (node (lf 1237015) (lf 1044943972181000228) (lf 1237015) (lf 1237015)) (lf 1089990970954113170) (lf 3318163) (lf 76973062111244)) (node (node (lf 57727112224777) (lf 16778215474) (lf 57727112224777) (lf 57727112224777)) (lf 1990887) (lf 918823944785068062) (lf 7748524301755060109326)) (node (lf 135252279746710) (lf 9298262528114529304756) (lf 8855247886883911794712) (lf 1098986069003108372))) (node (node (node (lf 900812294652559497) (lf 945863679390810138) (lf 900812294652559497) (lf 900812294652559497)) (lf 1646665) (lf 3326245) (lf 8559928838321111941132)) (node (node (lf 10268885128) (lf 16778215460) (lf 10268885128) (lf 10268885128)) (lf 47834326425623) (lf 3178869) (lf 127552744914956)) (node (node (lf 1342130966160048138) (lf 134153572876356) (lf 1342130966160048138) (lf 1342130966160048138)) (lf 62129453998121) (lf 954857689941966892) (lf 82465788182548)) (node (lf 3959840795) (lf 2056315) (lf 3355713562) (lf 16509747220))) (node (node (node (lf 9887797121271134789642) (lf 1126015363751493658) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 15772377295) (lf 3309875) (lf 675616913275142156)) (node (node (lf 10478020867438799962132) (lf 14093533222) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 67626341195859) (lf 3539325) (lf 1098956382188765198)) (node (node (lf 12752117902) (lf 1044950569519480914) (lf 12752117902) (lf 12752117902)) (lf 1007723) (lf 1135006073083625524) (lf 213012)) (node (lf 8389107741) (lf 17114808510) (lf 74769340989448) (lf 10066624534))) (node (node (node (lf 113261375783055) (lf 134148203528228) (lf 113261375783055) (lf 113261375783055)) (lf 5436448841) (lf 3211591) (lf 76968364376076)) (node (node (lf 1315079681447624741) (lf 945864778902454322) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 1679517) (lf 837759151089598488) (lf 9529753614)) (node (node (lf 1482805) (lf 16778215532) (lf 1482805) (lf 1482805)) (lf 16175136944) (lf 1117002666804314179) (lf 7248068628)) (node (lf 96718788214909369626001440) (lf 3350935) (lf 9127100424) (lf 1098960780235997206)))) (node (node (node (node (lf 13221601413) (lf 311322) (lf 13221601413) (lf 13221601413)) (lf 1026932878649892996) (lf 3277083) (lf 127552476479496)) (node (node (lf 1252047979033067543) (lf 1107994367903711268) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 46734814781461) (lf 3162467) (lf 1125976880844259340)) (node (node (lf 3959808045) (lf 9002902928456405270596) (lf 3959808045) (lf 3959808045)) (lf 1089999768121016482) (lf 774711499381112872) (lf 9002956941965119864846)) (node (lf 3825639465) (lf 140204444672183) (lf 7527082322370501181480) (lf 1044950569250865172))) (node (node (node (lf 1812062219) (lf 1098986069003108378) (lf 1812062219) (lf 1812062219)) (lf 40136939708425) (lf 3260711) (lf 76967558938636)) (node (node (lf 32437673631771) (lf 7248166950) (lf 32437673631771) (lf 32437673631771)) (lf 118211661586583) (lf 3252619) (lf 1125976880844734476)) (node (node (lf 3020201997) (lf 9224471022924181962820) (lf 3020201997) (lf 3020201997)) (lf 128108608430249) (lf 1135001675037114412) (lf 1044917583901540372)) (node (lf 94905178124558541550665754) (lf 69827243499579) (lf 5239505895649074839560) (lf 82465922433046))) (node (node (node (lf 918828891648401540) (lf 884762) (lf 918828891648401540) (lf 918828891648401540)) (lf 15705260236) (lf 3350935) (lf 76968230076428)) (node (node (lf 17044242358287) (lf 884774) (lf 17044242358287) (lf 17044242358287)) (lf 1794259) (lf 95668450910254) (lf 78067875921934)) (node (node (lf 16174686383) (lf 1108000964973789266) (lf 16174686383) (lf 16174686383)) (lf 68726792478765) (lf 900822184887869498) (lf 3355738132)) (node (lf 12685058205) (lf 1056881) (lf 1044909887320129544) (lf 891795194289471510))) (node (node (node (lf 79724190736521) (lf 7248166948) (lf 79724190736521) (lf 79724190736521)) (lf 1522263958689046594) (lf 3424585) (lf 945832893064970252)) (node (node (lf 1315079681447624741) (lf 115455969345586) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 6376087583) (lf 756694358065217564) (lf 945833992576712718)) (node (node (lf 64324987297813) (lf 137455463252086) (lf 64324987297813) (lf 64324987297813)) (lf 16846348531) (lf 1144026466477916236) (lf 108856349179924)) (node (lf 1548473) (lf 3326217) (lf 945830694041829384) (lf 2550431770)))) (node (node (node (node (lf 1188989885655154697) (lf 108856349179930) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 1468216364308684866) (lf 3440925) (lf 134149546344456)) (node (node (lf 118208171532435) (lf 127550597431332) (lf 118208171532435) (lf 118208171532435)) (lf 14295916741) (lf 3309923) (lf 108861046964236)) (node (node (lf 7181131821) (lf 9002956971651933814852) (lf 7181131821) (lf 7181131821)) (lf 134155989721284) (lf 900812289283219496) (lf 9530343438)) (node (lf 16711622839) (lf 9150697582724241866934) (lf 7822230230848925761582) (lf 1126015363751493652))) (node (node (node (lf 15944059559947) (lf 1044943972181000218) (lf 15944059559947) (lf 15944059559947)) (lf 99135754527527676485861384) (lf 3195179) (lf 882782497342128140)) (node (node (lf 50031738707979) (lf 945863679390810150) (lf 50031738707979) (lf 50031738707979)) (lf 135254360342678) (lf 3449251) (lf 78067875872782)) (node (node (lf 59926403915789) (lf 9224317901636362715206) (lf 59926403915789) (lf 59926403915789)) (lf 136905372803241) (lf 837768497676632116) (lf 2416132116)) (node (lf 1548349) (lf 9298289549712696230074) (lf 7231754255613330292744) (lf 1044917583901573142))) (node (node (node (lf 43432789811215) (lf 16375513114) (lf 43432789811215) (lf 43432789811215)) (lf 1679557) (lf 3522881) (lf 891789696731136012)) (node (node (lf 10671538318) (lf 16509747238) (lf 10671538318) (lf 10671538318)) (lf 1794261) (lf 774708755769425936) (lf 1044913185855062030)) (node (node (lf 11879653521) (lf 9076897078030818508882) (lf 11879653521) (lf 11879653521)) (lf 62129722466349) (lf 954865381221621818) (lf 127550328438804)) (node (lf 4228341815) (lf 3219847) (lf 9224047651573859532808) (lf 1098960780235522070))) (node (node (node (lf 14094090387) (lf 891820483057057828) (lf 14094090387) (lf 14094090387)) (lf 118211795902611) (lf 3227987) (lf 1098955282677268492)) (node (node (lf 161631833538599) (lf 127550597431346) (lf 161631833538599) (lf 161631833538599)) (lf 12987084340326780502048) (lf 918823944650850332) (lf 1098956382189010958)) (node (lf 16376103093) (lf 68727597867093) (lf 981902377450422358) (lf 409620)) (node (lf 581699) (lf 3326221) (lf 1098953083654127624) (lf 115454224138266))))) (node (node (node (node (node (lf 17314627594) (lf 135247849357338) (lf 17314627594) (lf 17314627594)) (lf 1459212463588810818) (lf 3293461) (lf 9002893888271801679880)) (node (node (lf 1243039678521868309) (lf 1098986069003108388) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 981902380739747986) (lf 3473749) (lf 882782497342373900)) (node (node (lf 57727112241189) (lf 137447141638194) (lf 57727112241189) (lf 57727112241189)) (lf 1990885) (lf 810737553727979550) (lf 107761669537806)) (node (lf 65424633258023) (lf 9298276040563618513108) (lf 1144052854756982908) (lf 1044942872669356052))) (node (node (node (lf 110512261177481) (lf 134148203626522) (lf 110512261177481) (lf 110512261177481)) (lf 126457663258823) (lf 3227941) (lf 639588115316588556)) (node (node (lf 84628054144109948558278664) (lf 137447141638180) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1761367) (lf 3244397) (lf 9076743917160580661260)) (node (node (lf 7181131787) (lf 13154222148) (lf 7181131787) (lf 7181131787)) (lf 1908841) (lf 810742501865848876) (lf 137448483930126)) (node (lf 4228341811) (lf 136905775554793) (lf 9298113886230101524552) (lf 134148204101652))) (node (node (node (lf 9887652997286160605194) (lf 115455969345562) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 127556839325892) (lf 3162419) (lf 9395404812)) (node (node (lf 1286173) (lf 1107993268392067110) (lf 1286173) (lf 1286173)) (lf 5973385241) (lf 3391869) (lf 1044913185855012878)) (node (node (lf 3154436111) (lf 134153707094086) (lf 3154436111) (lf 3154436111)) (lf 1925227) (lf 981883685752750132) (lf 115454224056340)) (node (lf 4094074909) (lf 2089087) (lf 78074452492296) (lf 882787994900398102))) (node (node (node (lf 113811198713999) (lf 115454224154660) (lf 113811198713999) (lf 113811198713999)) (lf 13893165199) (lf 3293509) (lf 1098955282677186572)) (node (node (lf 270361) (lf 13153894450) (lf 270361) (lf 270361)) (lf 2072789) (lf 774708756306296856) (lf 891790796242845710)) (node (node (lf 168228903354419) (lf 135255500439656) (lf 168228903354419) (lf 168228903354419)) (lf 1974385) (lf 1144016570873266234) (lf 107756703236116)) (node (lf 12819226783) (lf 3293443) (lf 1125974681820807176) (lf 9224317875248083648534)))) (node (node (node (node (lf 10872832132) (lf 108856349081626) (lf 10872832132) (lf 10872832132)) (lf 125908377247941) (lf 3408153) (lf 115457848393736)) (node (node (lf 47832447049751) (lf 108858899480612) (lf 47832447049751) (lf 47832447049751)) (lf 1744981) (lf 3375457) (lf 9395650572)) (node (node (lf 101166882300040) (lf 1126034055449444402) (lf 101166882300040) (lf 101166882300040)) (lf 1990891) (lf 981874339568369694) (lf 108861181181966)) (node (lf 135252682399894) (lf 2023543) (lf 9297969744653746339864) (lf 1044943972181000212))) (node (node (node (lf 1006739467) (lf 1044942872669356058) (lf 1006739467) (lf 1006739467)) (lf 44535120453701) (lf 3162407) (lf 639588120148426764)) (node (node (lf 12349284502) (lf 107756703334438) (lf 12349284502) (lf 12349284502)) (lf 65426781003799) (lf 3277173) (lf 9003056020057410568204)) (node (node (lf 1342130966965354506) (lf 135253084520516) (lf 1342130966965354506) (lf 1342130966965354506)) (lf 66527500509225) (lf 963864889196724268) (lf 82465922400276)) (node (lf 8254873651) (lf 69827377979483) (lf 8657453082) (lf 16778215444))) (node (node (node (lf 112710479126669) (lf 127550597431322) (lf 112710479126669) (lf 112710479126669)) (lf 128657491869900) (lf 3326259) (lf 7231799293808627335180)) (node (node (lf 10478020867438799962124) (lf 1098993765584617510) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 67626072694811) (lf 3359103) (lf 7231799294908138962958)) (node (node (lf 3288703017) (lf 127557442535506) (lf 3288703017) (lf 3288703017)) (lf 2056427) (lf 1144013272338382900) (lf 134148203429908)) (node (lf 12685107381) (lf 17114775742) (lf 74770146295816) (lf 1044917583901671446))) (node (node (node (lf 113261375897743) (lf 107756703334436) (lf 113261375897743) (lf 113261375897743)) (lf 7583965261) (lf 3260743) (lf 76969169682444)) (node (node (lf 160531650773029) (lf 108858899480626) (lf 160531650773029) (lf 160531650773029)) (lf 2072733) (lf 954852741401444376) (lf 1098956382188896270)) (node (node (lf 29140480991253) (lf 1126035154961088620) (lf 29140480991253) (lf 29140480991253)) (lf 16577896691) (lf 954875282128011340) (lf 311316)) (node (lf 1564861) (lf 3449251) (lf 882780298319020040) (lf 135249997512726)))) (node (node (node (node (lf 1122313) (lf 134148203528218) (lf 1122313) (lf 1122313)) (lf 1026937276696404100) (lf 3293467) (lf 9224416946743304585224)) (node (node (lf 1252047979033116695) (lf 115455969345572) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 64327135158293) (lf 3195235) (lf 7748515293456293724172)) (node (node (lf 3154485259) (lf 9224263857341322543172) (lf 3154485259) (lf 3154485259)) (lf 16443580645) (lf 810740302842593320) (lf 1044913186124136462)) (node (lf 3825541145) (lf 136905775308983) (lf 7822230227550390878248) (lf 115455969345556))) (node (node (node (lf 122891) (lf 1107993268392067098) (lf 122891) (lf 122891)) (lf 57729259986953) (lf 3309863) (lf 76968230027276)) (node (node (lf 50029859676187) (lf 409638) (lf 50029859676187) (lf 50029859676187)) (lf 135804116164759) (lf 3342711) (lf 135249326424076)) (node (node (lf 7315234853) (lf 945864780647383110) (lf 7315234853) (lf 7315234853)) (lf 136904835899593) (lf 837765192699297838) (lf 82470620020756)) (node (lf 12752224443) (lf 13946306040904549089338) (lf 630578715964833800) (lf 82466727739414))) (node (node (node (lf 918828892453732493) (lf 134148204101658) (lf 918828892453732493) (lf 918828892453732493)) (lf 15705260238) (lf 3408193) (lf 76968364294156)) (node (node (lf 34636696870935) (lf 134148204101670) (lf 34636696870935) (lf 34636696870935)) (lf 16846119123) (lf 98966985793588) (lf 78068681228302)) (node (node (lf 11879686313) (lf 134154512400466) (lf 11879686313) (lf 11879686313)) (lf 59930564993069) (lf 918836589504331834) (lf 107756703219732)) (node (lf 12684992669) (lf 3162371) (lf 74774038609928) (lf 1044917583901769750))) (node (node (node (lf 96766755192968) (lf 409636) (lf 96766755192968) (lf 96766755192968)) (lf 1522266157712302146) (lf 3457353) (lf 1044912086343516172)) (node (node (lf 30239724216359) (lf 14093533234) (lf 30239724216359) (lf 30239724216359)) (lf 6376054815) (lf 774708756574732316) (lf 1044913185855258638)) (node (lf 93091568025198314593337364) (lf 16577880275) (lf 981901277938794580) (lf 115454224252948)) (node (lf 1548465) (lf 3178765) (lf 1044909887320375304) (lf 3355738138)))) (node (node (node (node (lf 1188989886728896521) (lf 115454224252954) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 1468220762355195970) (lf 3490077) (lf 135249057988616)) (node (node (lf 1253401) (lf 15570108452) (lf 1253401) (lf 1253401)) (lf 16443416787) (lf 3342691) (lf 8560235083095773691916)) (node (node (lf 7181017099) (lf 9224317900536851087428) (lf 7181017099) (lf 7181017099)) (lf 16577798375) (lf 954855490918711336) (lf 1098956382189486094)) (node (lf 16711622837) (lf 2039929) (lf 7379517383576880857140) (lf 127550597431316))) (node (node (node (lf 24740957921293) (lf 108858899480602) (lf 24740957921293) (lf 24740957921293)) (lf 128106595147973) (lf 3244331) (lf 891789696731086860)) (node (node (lf 10404224882845128286218) (lf 1044942872669356070) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 135254360244374) (lf 3187075) (lf 78068681179150)) (node (node (lf 12617908397) (lf 1044943972449714246) (lf 12617908397) (lf 12617908397)) (lf 136904835670185) (lf 900818892459933748) (lf 2550349844)) (node (lf 4094124085) (lf 68727732084845) (lf 7748263089678137262088) (lf 82470620053526))) (node (node (node (lf 9961593105863934074890) (lf 16509747226) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 13758931085) (lf 3547567) (lf 945832893064888332)) (node (node (lf 12751986838) (lf 16778215462) (lf 12751986838) (lf 12751986838)) (lf 1794253) (lf 810737552788455440) (lf 9529671694)) (node (node (lf 16174686377) (lf 9224471030620763357266) (lf 16174686377) (lf 16174686377)) (lf 68726792233005) (lf 963872585778118714) (lf 7248052244)) (node (lf 4228341791) (lf 3227907) (lf 74770146344968) (lf 107762206408726))) (node (node (node (lf 29139004497941) (lf 945863679390810148) (lf 29139004497941) (lf 29139004497941)) (lf 120410819158163) (lf 3277139) (lf 1107962482066227212)) (node (node (lf 1384489) (lf 15570108466) (lf 1384489) (lf 1384489)) (lf 876611) (lf 954852741669879836) (lf 7305793436785970806798)) (node (lf 1499191) (lf 68727329169461) (lf 1135024764781297750) (lf 134148203626516)) (node (lf 680003) (lf 3211535) (lf 7748515291257270468616) (lf 127550328438810))))) (node (node (node (node (node (lf 1204357) (lf 137447141048346) (lf 1204357) (lf 1204357)) (lf 1459212463857246274) (lf 3211543) (lf 9224254817156718952456)) (node (node (lf 1243039680132481045) (lf 1107993268392067108) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 1089988771796639890) (lf 3359063) (lf 945832893065084940)) (node (node (lf 57727112241161) (lf 16375513138) (lf 57727112241161) (lf 57727112241161)) (lf 1876131) (lf 837759151492251678) (lf 9002893891570336563214)) (node (lf 65424633258007) (lf 9298276040563618513076) (lf 6641584554839210524696) (lf 107759387836436))) (node (node (node (lf 900812294115631236) (lf 137447141163034) (lf 900812294115631236) (lf 900812294115631236)) (lf 126458200129735) (lf 3260709) (lf 639588116256112652)) (node (node (lf 84628054252200188107210772) (lf 16375513124) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 52232641470535) (lf 3285391) (lf 9224317869750525509644)) (node (node (lf 1342104577880981514) (lf 1098986069003436100) (lf 1342104577880981514) (lf 1342104577880981514)) (lf 66528037642313) (lf 837764099630121004) (lf 9224470993237368012814)) (node (lf 34638576115739) (lf 136905708437688) (lf 107756703195156) (lf 137447141638164))) (node (node (node (lf 9887797112474236461066) (lf 14093533210) (lf 9887797112474236461066) (lf 9887797112474236461066)) (lf 14698537165) (lf 3195187) (lf 1098955282677137420)) (node (node (lf 15944730714125) (lf 108858899480614) (lf 15944730714125) (lf 15944730714125)) (lf 8120901657) (lf 3416479) (lf 78072573493262)) (node (node (lf 12752126127) (lf 135253218738246) (lf 12752126127) (lf 12752126127)) (lf 8255283307) (lf 1080962877555081268) (lf 127550328356884)) (node (lf 4094009373) (lf 14093889002893577273406) (lf 74768535683080) (lf 891795194289356822))) (node (node (node (lf 95668115996815) (lf 7248068644) (lf 95668115996815) (lf 95668115996815)) (lf 13893157006) (lf 3342661) (lf 1107962482066145292)) (node (node (lf 270353) (lf 1098986069003108402) (lf 270353) (lf 270353)) (lf 1745053) (lf 810737553325326360) (lf 945833992576598030)) (node (node (lf 168229171789875) (lf 137454523727976) (lf 168229171789875) (lf 168229171789875)) (lf 1974504) (lf 1144016568389754938) (lf 115454224154644)) (node (lf 17114325167) (lf 3318163) (lf 882780298319003656) (lf 1044917584170647574)))) (node (node (node (node (lf 9463472261) (lf 115454224154650) (lf 9463472261) (lf 9463472261)) (lf 1026937276964864197) (lf 3424537) (lf 9224317867551502254088)) (node (node (lf 1252030385236410391) (lf 13288128548) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 48933972369429) (lf 3473761) (lf 1098955282677383180)) (node (node (lf 127555161366664) (lf 891820485607211076) (lf 127555161366664) (lf 127555161366664)) (lf 1925283) (lf 1134996726899245086) (lf 9002902898769591320590)) (node (lf 1515577) (lf 1684412239320891446) (lf 6641584557038233780252) (lf 108858899480596))) (node (node (node (lf 1812045835) (lf 107759387836442) (lf 1812045835) (lf 1812045835)) (lf 48933166964805) (lf 3211559) (lf 78074720927756)) (node (node (lf 12349284488) (lf 108856349179942) (lf 12349284488) (lf 12349284488)) (lf 103367511432038939215151126) (lf 3309941) (lf 9396125708)) (node (node (lf 1342130966965370890) (lf 137452107808836) (lf 1342130966965370890) (lf 1342130966965370890)) (lf 1621357445551554600) (lf 981879287706239020) (lf 82466727706644)) (node (lf 67623924949019) (lf 69827377979451) (lf 127552006717476) (lf 1126034055449444372))) (node (node (node (lf 774704907479523460) (lf 15570108442) (lf 774704907479523460) (lf 774704907479523460)) (lf 14631420108) (lf 3391797) (lf 675616917167456268)) (node (node (lf 10478020867438799912972) (lf 1126015363751493670) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 1558312547588464722) (lf 3383707) (lf 82472901722126)) (node (node (lf 11879702701) (lf 14093746258) (lf 11879702701) (lf 11879702701)) (lf 62129722712141) (lf 837769597188259894) (lf 137447140966420)) (node (lf 12685107373) (lf 1056895) (lf 882780298318872584) (lf 10066640918))) (node (node (node (lf 1187857) (lf 108856349179940) (lf 1187857) (lf 1187857)) (lf 1728595) (lf 3293511) (lf 882782497342259212)) (node (node (lf 160532187643941) (lf 13288128562) (lf 160532187643941) (lf 160532187643941)) (lf 1135026967093543068) (lf 981874339165716504) (lf 78072573640718)) (node (node (lf 64324987412517) (lf 135256305746036) (lf 64324987412517) (lf 64324987412517)) (lf 16846332147) (lf 1080976071694614604) (lf 134148203528212)) (node (lf 1564857) (lf 3178761) (lf 9127116808) (lf 137449020801046)))) (node (node (node (node (lf 40134926082057) (lf 137447141064730) (lf 40134926082057) (lf 40134926082057)) (lf 1026937276964839556) (lf 3375389) (lf 9127690248)) (node (node (lf 100615985504407) (lf 14093533220) (lf 100615985504407) (lf 100615985504407)) (lf 64327135043605) (lf 3228003) (lf 882782500026875916)) (node (node (lf 7181033517) (lf 945863681135755332) (lf 7181033517) (lf 7181033517)) (lf 15638241477) (lf 837761900606865448) (lf 127552879132686)) (node (lf 8120639513) (lf 140204310323415) (lf 9297969753449839362088) (lf 14093533204))) (node (node (node (lf 221195) (lf 1126007667169984538) (lf 221195) (lf 221195)) (lf 99135754527527676485877828) (lf 3326247) (lf 76968364245004)) (node (node (lf 50029725442059) (lf 134148203626534) (lf 50029725442059) (lf 50029725442059)) (lf 135804116066455) (lf 3408249) (lf 78067070566414)) (node (node (lf 7315234829) (lf 115462009143366) (lf 7315234829) (lf 7315234829)) (lf 128108474212521) (lf 918829992434565166) (lf 1098960780235292692)) (node (lf 16778756283) (lf 9372081034555501134042) (lf 630578716367486984) (lf 882787994900316182))) (node (node (node (lf 918828892453707908) (lf 135247849947162) (lf 918828892453707908) (lf 918828892453707908)) (lf 1679437) (lf 3440961) (lf 76969169600524)) (node (node (lf 86441664369572614550798358) (lf 137447141638182) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 2056411) (lf 102265520676922) (lf 882783596853805070)) (node (node (lf 11879686289) (lf 135254024044626) (lf 11879686289) (lf 11879686289)) (lf 68727060930637) (lf 918836583665786938) (lf 108856349065236)) (node (lf 16980091053) (lf 3187075) (lf 9126969352) (lf 82470620250134))) (node (node (node (lf 96766755176584) (lf 134148203626532) (lf 96766755176584) (lf 96766755176584)) (lf 1522266157846519874) (lf 3162451) (lf 76973061996556)) (node (node (lf 161631296618535) (lf 1098993765584617522) (lf 161631296618535) (lf 161631296618535)) (lf 6375989279) (lf 810737553593761820) (lf 78072573739022)) (node (lf 12617973941) (lf 16846315731) (lf 1080980469741125716) (lf 127550328553492)) (node (lf 1515697) (lf 3244301) (lf 74774038855688) (lf 107756703219738)))) (node (node (node (node (lf 1188989886728962057) (lf 127550328553498) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 1468220762757849154) (lf 3359007) (lf 137448081276936)) (node (node (lf 13745439023113) (lf 884772) (lf 13745439023113) (lf 13745439023113)) (lf 134704470319301) (lf 3178857) (lf 945832894810177548)) (node (node (lf 3959808011) (lf 1044942872938086468) (lf 3959808011) (lf 3959808011)) (lf 15638257863) (lf 1080956277062393896) (lf 1125977980356362254)) (node (lf 12416524441) (lf 66528440393833) (lf 7822239241346715402292) (lf 15570108436))) (node (node (node (lf 42333143965709) (lf 13288128538) (lf 42333143965709) (lf 42333143965709)) (lf 110514274869385) (lf 3260715) (lf 945832893064839180)) (node (node (lf 10404368998033204142090) (lf 107759387836454) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 5973401685) (lf 3219847) (lf 882783596853755918)) (node (node (lf 11812577420) (lf 127556637229126) (lf 11812577420) (lf 11812577420)) (lf 9150666052579048063176) (lf 918833290969448500) (lf 3355656212)) (node (lf 4094124077) (lf 14020102025499227619388) (lf 8559919828922833928200) (lf 10066542614))) (node (node (node (lf 9961593105864873598986) (lf 16778215450) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 1679501) (lf 3178821) (lf 1044912086343434252)) (node (node (lf 12751986830) (lf 945863679390810162) (lf 12751986830) (lf 12751986830)) (lf 2072795) (lf 837759150552727568) (lf 1125977980355690510)) (node (node (lf 16174686353) (lf 15570141288) (lf 16174686353) (lf 16174686353)) (lf 13429788193594314407980) (lf 981886984287633466) (lf 294932)) (node (lf 8523341855) (lf 3252619) (lf 882780298318921736) (lf 891795196839772182))) (node (node (node (lf 46731190542357) (lf 1044942872669356068) (lf 46731190542357) (lf 46731190542357)) (lf 120410953375891) (lf 3293523) (lf 1125976880844144652)) (node (node (lf 26940786663461) (lf 1099005860212703282) (lf 26940786663461) (lf 26940786663461)) (lf 23757406274) (lf 1134996726765027356) (lf 7748515294555805351950)) (node (lf 34638307680295) (lf 1675407239156768820) (lf 1135026963804553306) (lf 135247849472020)) (node (lf 1613893) (lf 3244303) (lf 8560172030501967134728) (lf 7248052250))))) (node (node (node (node (node (lf 1335429) (lf 3355754522) (lf 1335429) (lf 1335429)) (lf 125907840344261) (lf 3277079) (lf 7748524298456525225992)) (node (node (lf 1243039680132513813) (lf 945864778902454308) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 1089990970819895442) (lf 3359067) (lf 1044912086343630860)) (node (node (lf 57727649128485) (lf 16509747250) (lf 57727649128485) (lf 57727649128485)) (lf 1925351) (lf 837756396606275614) (lf 9224254820455253835790)) (node (lf 65424633159703) (lf 9150688575524852891828) (lf 7527082313574408159256) (lf 13153894420))) (node (node (node (lf 900812294652502148) (lf 891820483057057818) (lf 900812294652502148) (lf 900812294652502148)) (lf 126458200178887) (lf 3309861) (lf 7748272099076415275020)) (node (node (lf 84628054252200188107194376) (lf 16509747236) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 65426781003847) (lf 3482023) (lf 1044912086612508684)) (node (node (lf 1342130966965370924) (lf 1107993268392394820) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 66528037642281) (lf 918828892922937388) (lf 82465117093908)) (node (lf 4228341787) (lf 136905574121656) (lf 107760797122580) (lf 16375513108))) (node (node (node (lf 9887797121270329483274) (lf 1098993765584617498) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 15772278989) (lf 3277107) (lf 675616911664529420)) (node (node (lf 33537050976269) (lf 115455969345574) (lf 33537050976269) (lf 33537050976269)) (lf 1794139) (lf 3506557) (lf 9529622542)) (node (node (lf 11812593806) (lf 137452242026566) (lf 11812593806) (lf 11812593806)) (lf 893035) (lf 1116991674574110772) (lf 7247970324)) (node (lf 8389107757) (lf 140204511772862) (lf 74769206771720) (lf 82470620135446))) (node (node (node (lf 113260302041231) (lf 311332) (lf 113260302041231) (lf 113260302041231)) (lf 5436465169) (lf 3162439) (lf 1125976880844062732)) (node (node (lf 29140078370853) (lf 1126007667169984562) (lf 29140078370853) (lf 29140078370853)) (lf 2072781) (lf 810731500307120152) (lf 78072573624334)) (node (node (lf 168229171806259) (lf 16375513196) (lf 168229171806259) (lf 168229171806259)) (lf 1974448) (lf 1080973869248479299) (lf 127550328455188)) (node (lf 17114325151) (lf 3326211) (lf 1044909887320260616) (lf 127553416003606)))) (node (node (node (node (lf 13221568645) (lf 7248068634) (lf 13221568645) (lf 13221568645)) (lf 954875284611965060) (lf 3244315) (lf 1044909887589253128)) (node (node (lf 1252047977422454807) (lf 1098987168514752548) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 64327135158341) (lf 3514795) (lf 1107962482066341900)) (node (node (lf 127555698237576) (lf 108864805060676) (lf 127555698237576) (lf 127555698237576)) (lf 1990819) (lf 1134993975838007326) (lf 115458251046926)) (node (lf 3825655861) (lf 140204444672215) (lf 7822320292945868685340) (lf 1098987168514752532))) (node (node (node (lf 106507) (lf 13153894426) (lf 106507) (lf 106507)) (lf 57729259987013) (lf 3227943) (lf 675616911396077580)) (node (node (lf 17044376608779) (lf 115454224252966) (lf 17044376608779) (lf 17044376608779)) (lf 135804116164807) (lf 3211639) (lf 1098955282677858316)) (node (node (lf 1417261) (lf 9076897070334237114436) (lf 1417261) (lf 1417261)) (lf 136904835915977) (lf 1080958479508570156) (lf 882787994900283412)) (node (lf 8254873627) (lf 68727731871803) (lf 16778272890) (lf 82465788215318))) (node (node (node (lf 918820095555379332) (lf 1099005860212703258) (lf 918820095555379332) (lf 918820095555379332)) (lf 15705161932) (lf 3391803) (lf 9002686724887965515788)) (node (node (lf 1302559) (lf 15570108454) (lf 1302559) (lf 1302559)) (lf 1558312547588464666) (lf 94568939282476) (lf 78067741704206)) (node (node (lf 11879702673) (lf 1098993765584830546) (lf 11879702673) (lf 11879702673)) (lf 68726792478797) (lf 981884785264377910) (lf 2550431764)) (node (lf 12685058221) (lf 1056893) (lf 891787497707831304) (lf 882787994900512790))) (node (node (node (lf 9346855575561) (lf 127550328553508) (lf 9346855575561) (lf 9346855575561)) (lf 50033618231379) (lf 3342663) (lf 891789696731217932)) (node (node (lf 160532187676709) (lf 1044950569250865202) (lf 160532187676709) (lf 160532187676709)) (lf 6376087639) (lf 734173611149213724) (lf 882783596854001678)) (node (node (lf 64324987412501) (lf 137455329034356) (lf 64324987412501) (lf 64324987412501)) (lf 16443662547) (lf 1135019267223158860) (lf 107756703334420)) (node (lf 1564849) (lf 3211529) (lf 882780298319118344) (lf 9076897045045469675542)))) (node (node (node (node (lf 1188972293469110281) (lf 107756703334426) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 1630279) (lf 3391773) (lf 1098953083654602760)) (node (node (lf 118208171548823) (lf 1098993765584617508) (lf 118208171548823) (lf 118208171548823)) (lf 12544182333624451366932) (lf 3260771) (lf 107761535320076)) (node (node (lf 3959791627) (lf 115461874925636) (lf 3959791627) (lf 3959791627)) (lf 16443547845) (lf 837761894164414504) (lf 9224416950041839468558)) (node (lf 12416639129) (lf 9372063017957968363734) (lf 7822230229749414133804) (lf 1098993765584617492))) (node (node (node (lf 1155085) (lf 945864778902454298) (lf 1155085) (lf 1155085)) (lf 99135754527523827993837576) (lf 3162411) (lf 76969169551372)) (node (node (lf 50031738724379) (lf 137447141163046) (lf 50031738724379) (lf 50031738724379)) (lf 135254360342726) (lf 3424633) (lf 78067741655054)) (node (node (lf 59927477723173) (lf 9002956972751445442630) (lf 59927477723173) (lf 59927477723173)) (lf 136905372803273) (lf 819754099167117364) (lf 1125982378402168852)) (node (lf 16778772667) (lf 9372081034555501134010) (lf 630578717978099720) (lf 891795194289274902))) (node (node (node (lf 1171471) (lf 137447141638170) (lf 1171471) (lf 1171471)) (lf 59928551661581) (lf 3506497) (lf 882782497342177292)) (node (node (lf 86441664369572614550765582) (lf 16375513126) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 16846119123) (lf 116559171977283) (lf 945833992576516110)) (node (node (lf 16174686381) (lf 137453047332946) (lf 16174686381) (lf 16174686381)) (lf 68727060930605) (lf 954865386523361338) (lf 115454224138260)) (node (lf 1564735) (lf 3195139) (lf 1125974681820758024) (lf 10066739222))) (node (node (node (lf 14161207443) (lf 137447141163044) (lf 14161207443) (lf 14161207443)) (lf 120410953392339) (lf 3195219) (lf 9395535884)) (node (node (lf 161631833489447) (lf 1126015363751493682) (lf 161631833489447) (lf 161631833489447)) (lf 8523603999) (lf 837759151358033948) (lf 9529868302)) (node (lf 16376070325) (lf 2007157) (lf 1135023665269669972) (lf 7248166932)) (node (lf 565315) (lf 3293453) (lf 9127215112) (lf 108856349065242)))) (node (node (node (node (lf 92919001391241) (lf 7248166938) (lf 92919001391241) (lf 92919001391241)) (lf 118211393167559) (lf 3178789) (lf 9224470989938833129480)) (node (node (lf 31337759301641) (lf 134148204101668) (lf 31337759301641) (lf 31337759301641)) (lf 16443416773) (lf 3211625) (lf 115458116829196)) (node (node (lf 7181131823) (lf 127556503011396) (lf 7181131823) (lf 7181131823)) (lf 16577781959) (lf 1116985074618228776) (lf 134149948997646)) (node (lf 16711622825) (lf 113643749955258445950812216) (lf 7822320306140008218676) (lf 1099005860212703252))) (node (node (node (lf 42334217707533) (lf 1126008766681628698) (lf 42334217707533) (lf 42334217707533)) (lf 128106595147913) (lf 3309867) (lf 1044912086343385100)) (node (node (lf 10404369013426366930954) (lf 13153894438) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 5973385289) (lf 3342715) (lf 891790796242714638)) (node (node (lf 12617883788) (lf 13288439878) (lf 12617883788) (lf 12617883788)) (lf 8855486620552901755048) (lf 954862087988478004) (lf 107756703137812)) (node (lf 4094124061) (lf 14020102025498824900668) (lf 630578721870413832) (lf 1098960780235325462))) (node (node (node (lf 96217938927759) (lf 107756703236132) (lf 96217938927759) (lf 96217938927759)) (lf 13758931085) (lf 3227973) (lf 76973061914636)) (node (node (lf 270367) (lf 1044942872669356082) (lf 270367) (lf 270367)) (lf 1794205) (lf 918823943845543952) (lf 78067876003854)) (node (node (lf 32439284441139) (lf 1099005860212736104) (lf 32439284441139) (lf 32439284441139)) (lf 13429734148749316948012) (lf 1080966172667043898) (lf 134148203511828)) (node (lf 17114325179) (lf 3260675) (lf 1044909887320178696) (lf 9002902903167637831702))) (node (node (node (lf 46732801187861) (lf 107759387836452) (lf 46732801187861) (lf 46732801187861)) (lf 133605092909203) (lf 3342675) (lf 76969169698828)) (node (node (lf 31338833174565) (lf 884786) (lf 31338833174565) (lf 31338833174565)) (lf 1892581) (lf 1144003926019784732) (lf 8560172033800502018062)) (node (lf 34638307680279) (lf 1675405039931916340) (lf 1144034163059310682) (lf 137447141163028)) (node (lf 46734412161093) (lf 3178773) (lf 882780301003620360) (lf 294938))))))
set_option maxRecDepth 524288 in
private def p16212 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x276a539c13301d529c60c0816294df0fa40954a6d93162852535c1f709350526006814894d326840764a67934a29964cb816294c7118c1014a61865203aa4e8c9d10405297e248835e94bb07e41f24a5b934203ba52cc9930409295e12d824e94ab06ac4cc4a53820603d2528c17101d926de4db81648883040c075844101e9293e234821c949b08bc4bf4a339466080a22ec45d04050f761ee812a88b706ac017845a936f26dc13949a9935210821f8c01b13d20fc42374a4b805e0f8a22cc13108b1288e1178a2293ab27544f44a2393d2288c23349b5845e26d20a8c15106cd29260f180dc80d701ac033814f829e01d2523c0770fad29160c380f694870a8c1458280948306140b34a3f81b601aa51ec28f070128ee0c1816286fb0e741be476d851e1db251cc2a7043528de1638272946b09c4519c22905460892509c2ff044509061208a12887710ec0b2419983320e92518c20113a3274407549f5884625ec09541ed87a205920c5c2870502001415189f48313062c0f68188945f06a44d34a2d845e0802515c04f029a074c09d4a29820a03da17cc47305f128965128286944f268450a4a25800a0852511c99304010f561ea820094430a4c1384a1f86da0c4c1884a1d830a281a50dc3f908c92866007823d0425285e18e823b0445285608080ea9427003c4e54a0d863a2832508c18701f1283e0a180f8941b08ec1124a0b858e09d2504c3150621281e0b68162940b08a4145821293f708a44fd82129407050c0944a01826603ba4ffc071004912a625482fc88d311a413849fd87c611240b149fb851609c24fcc16f02c527de09989ee93eb084c114821a93e70a3c149875293e3220c148875e93df042407549ed88fa109a4f0c16b0975276e149816f13b609c2266c0fb004d13161b683c10771128e14884a2897b05b425dc1630973268c07744b58352116a258c36d096912ae0fd8002895311f413844a587ae25f410d44a384e2127e4e08204893b058c202c405012112260fd83e4873f0f3c1cf4451801e2782102c1f70409032e07080ca8193038406440cd81c203321e2c3cd0789080e0fb8202840307dc100421b83f2086a051c0e30145029607180a4877b0f3c1de43bf879e0efa001c4510005112e228844a8813114420443f988a20fe21f8c45107e1104e24484128807122420143f789120fda238c4b908e1113e262844e890f13342434499894a12aa208c4a5082110062528400892312c425143f589620fd2246c4bd093d0fbe25e83ee891712ec25444578976127217ec49905f90be624682f887cf122c17c41e988ae07a2001c3e7000509c60fd827084eb07ec13a40d581be035210ec1f90439035e06f80d688b7059c1e8812a88b30bf44f38490888f07a422d845887a30f44223414980e201420a3c14703de05224f5c97d084108664c18218871b0e741c6497792ee04b24f4c1f9043111ee077841f85fa11ec20f49e78976107c07540f1820603c24c2c1f91309126e24d82fc92ff0bf44bf821893b3003c18a89d893bf0be44ef80d6837f03840df80b7019127961b5831306360c42198c3310621278e007823d0421123e263841b891e106a4f0c23d004d12d618b8310881706bc09540a781c2029c20580c8873f07241de84b5073d103625c840c93bf122c20ec4cd083912be25e84ae93bb06b44cc49db936e058a4ecc2410421129e22e8204882f124417e440b882e1314205406180c2094a239c4a708e5275e006800a93ab264c23344b5896a130e26284c293a7119421480ee93a3109c231c48908c526d6100845d85fa117423dc4bb09210f7e001847b094a0f7a1f6c4bb07d911560c083d887d705c4077433986720e9a1d0c1e907420fac22a44b785b20b6c10a445388a607a2202c9b508090fae1f584b68903131424044cb899a132a4e7c4bd08091136262844c939b11e4207c4b1081d272e18a8212887b09b403c433b86760e9a1fec37106210f46252843c80bb017421784b107f90d761e783d106b912162668484894312ec25049c9885a03d2249c49305f910c61578398880f10c4252840688db1224236412d8066050c0964441934210aa1f4c3e9088110d61f4843487f712f41fd43d987b203e24e3c1f913050f8622383e108ef0f7c001446988d212f423b49c5840a0f5622e83d507a70f4c001443b88ba12ec22143dd887603ac1ee842288530fa421449c38022096c10a427383f609ca4e0c99308e926fe01689869313000c4c480ee87ff12ec1ff49bd805a031405f447d891211f224bc2fd04e6125c4ddc4a508f526e611d833c885b0bf421684bd092526de23e8489089126d625e844493330bf44cc81669367004400543d9885a0f6422281669363031404349af82c203e44d6c973088926ae22289a987b210b407b49a78306059a4d2c49705f9268e22189a18976107a4cfc99d13320bf24cec16d02c90fce25d83f293370bf40b28999892e265e2528446932b25dc09543db87b6000a4c9c4bb08b926460d48166931f03e44c0c98108590f9617e849907c70f941f18002931b03b44c5c0031313107c25d83d2930f03140244985843a260e234898187b20f5e1eb800292ff124c4bec4bd08d125d617e8975025925ee258843a892b125417e497985620a224bbc2fd12eb10ec2588494887310e44b9c4bd0859) (q (ReplayFast.packedGroup 6 0x4bc025825b0dc21c1435d87010dde2ba4383404b800a1adc02580728dc704bc18b86e30e051b9653484668dc704bc13ec27d0d8e09540fc83010dd21b8c3728a2d08ca118c21482fd0de21c5c0b5870d0d811c5e076810315b91bc6378870d85ae1c26129826114451b960fc83130e262ccc36c46e384aa07e437186e514591b8e0fc83130d861bcc389871702d6115c36c46c784aa1b1c180825304c207e418b86e30dc21bbc35e87010df70d1c0b58b1c8dc707e418986e308c60bf45118313164d1b962318ae105f91b8e5168b2b04091b1e12283170e062cdc36346d582d6115e0d68345133509f61808265049d04be1808b49025e1b8c38686bf094e1bec12d8457167a1c22097c30114ae04bc364807704f91b2625386fc84fb04bc37286c902ee01e425386ef0daa0c0c18087250516296c13e828094b71c0438281f905ae1c1c0d68345133d12fe22584be8e4b0c0412e87010e0a09440db827b0e0e0b742d0c3bb0b411b9618086e5094e1b8422bc25b161104be1808b49094e04bc52b86bc86a309cc24b8a8108ea0d4452d412f9692129c00284570d9207e41808b4f04b6094459e871b05be0b5402a8725025e0d1423d4b4f96921b240fc86ef0e0a2d2e36a829316962aea5a6c13313c12aee0018abb08fe09ca5a5c0350da92d26180825d168701c435bc0051686094222bc3010dd6129c35b86e104b6115c3734a9784622a5a5a3c291040502d61f18087016a09ca5a2c295129d28ae03880051456052200ec3ef0039297e52f845e96870b7c02749f7931627da530c34707c90d7e530835e968300d42ee401d8466042400e4b3f806a2bb2028c12f00da014259ec29304a20b1c139847507fe26840e0c00502e2070259dc26113a92ce60f180da966f0a4454ac3011529115e12882c7068e2b521acc22f1342264c22b80eb145a0d6419642a98552086a59ac34715bd2cce1a38b31957e126a597c035021d295e1328a56965b055409d4b2b85221b0a025c04b16530b7c1284b27868e1c4a592c005047e009a591c1cf02752c861a48416963f07dc22e4b1d882e2c6e4d08a0093d703b44f589e8963300d40d48994962f08c41ea4b1583522b0213ec27d162709741284b1183520592587c1a90c1318240b24b0d87c2059237cc2d1050d1b2635d86c902d61be2585c0ed14cb299421241e583ca0f2235dc16d02e21aea547ca8f04052c064d08993091603b4101832b06fd2bfe1a381f705fa118c1808a9315a9129e253871f052a1b1a253cb0115fe0c04253825516130b441284b0784ca094a582caf3044928ce17e84a908c628ca581c2a709512c063878adf15ff0d1c38c4a93858e2a4a57ec2d905c20942505c21d04c2282c12949d593aa080a57dc34705f92abe55781b695ef07dc57b89c895f304540754af789360f94214811301d52bd60818a53139210cc21583e31342046c0754af3854612a2578c23f04492bbe0b68a7095d70ad41124abd95de2bac102846508c210a424c8abd01dd2bae1a9834f01de2bac1c04aef83ee269424d84a7093210a41c0835b01dd2bb6087849a95d712642124ae983562b02573c03503520f844ce439b87360e62572c1a913392a4e549825095c709740db4ae186920d1c38e4adf86022b6a54ac24f04a609541638a9495bb0d1c3764adb892e129c56cc2c712f3095412841c1810e0fac061c0c3025e01520b9c1c102e512a60fd84a887ab07dc1ea419581c606520c7c1bb031d043e0fc8002821b043c0fa810c832f01dc4bc4095832e02520dbc34b036d0ce60cf8338827f0c7409f41e783ce0f1a1d3c1a1074d2b5e0d080aa88d328e4153846895ab0a4c24b41f383ea07cc0ba4ad393620ffc1e94ad1892a25ec5014acf86e60abc14443a1890e0b3a162c2a7149d06560ca82c507410f1617b83c4959b096c0088acb896e0942564c34b05ae06dc1708280951301fc10249f3951209ca262c2db098927c64f989f0958f04c40754a038066280a072c0e101ca00bc0214ac582aa01d2561c03100052b060998aa2957f00d40014abd86a20e0255dc4770802265c0438ab9816e059255bc23d04492ad609e852695670a44101846113762ab2558c25b04992abe1ba81b4955b0a441394aab826226c407784010849129e0fb84a694130c6c504449783f6125a19fc31d04760c5419f4aa9827203aa4bfc23112fd2a9e1318066954b05ac551c4b902c916160b58584954307241de4a6386260e8c1a0460994c61122303c3e102cd17ee2fd8609045e181a09fc23f044504f609e81f3027d2a7e1658272938327041014a9d84c6093a54dc1e701b92a661188200803b027400e4a97852a080a54aca8f04092a2e18f8a8a952709541024a918066000a547c9c104e5289e08080f5144e10aa546c255009d29561a48a5489870d2c128439387260662159c07705660dcc142433b833e0cea0c7c1d9031e114a04ac095015511360d080ac866b057403a4331866a0cc20b9c44d098605cc0d683bc95170ad4113458d8b0a164c03e858c836f0b5c12841b585b60b84143407380aa013c0aa807282f306d40f581b682ef05e40f8817695130b1c1308252950f0954542c261049d2a0e01583e295030e04139847d095929fe4f6827294fb112c0b24a7b84b6276253cc26304a529de0fb83e4878b07741e24a758546) (ReplayFast.packedGroup 6 0xa44147864492c32cec59b4931860224764e2800304aa11fc51b825091cf0c4c33948d78cbe2b9435748358fd21eec326816d035204c4551478383f220d4525801903f21e0c18988d7068e1abc573865e8f0720d423180190f06239c1a3891c924300d41f1491d80321abc320816d052602d432f48e78032235a3c1c31711ae0d1c32086950f061a9a46bc1f9082e126c4d08b2f0c620d4c32f4835803207e4213844905fa20d4189834711ae04c4077816d02d61e8a46bc3470c821abc4ce811907d520d60fc82fd068e109c41a88e711ae04c4077816b0ed1235e21381f905fa235c473c1f915ea040c57c48d783f20bf41a380190d0120d60fc82fd068e112441a81a902ca05ac3cd4835884e00643e5813101de05ac3a2483183f2292c32e47f18c8a0d4c35747cb8c7e0d4c3534783845e2d1a2cbc257145902d623e840303f202d2105c597058e082c12843a187421302392c46515262ab238bcaef135a03da383c8970e0e253a060c0c108261122386c44902c91c2e0b78b108c130a5430446b7806a07e41808abf0d6d17d6117830108da118c2fa40bb8602030405d82c712f22a22384c11700051c1e1a987968e0b1ce43f887af02de29c222ac14308a91c061a3812a8dff26a4371460982de182237ec4290dc51bc612a81c08dcb0a5402bc1711579006612e82170602093c02b80188dc705ac07646e1830204044d480ec8dab00c41f246c981f601b401246c788920c4c363816b16211b1e3a285c10f351af6019813313111aee01983e48d6f0f542378255150a27a230cc2a305011856117860188de11942fac9e9150e28b21a2c34513b917ce16b82550e1117b62248b108bcf06a453e45d3868e2c722e0c34702662c62233c9250626247222bc8350352239a21ec1a902d62b021f8c34712450fb60b58ae886b307e457d435382d6280207bc10301ed0d461a88789062a1e7a1a8c313062e1e0a026c07100990a86044807880af015c132427d835204aa07bc18101ed09ee04d8090803b08bc148801d13a908ce044843c841f11bc23f8a0a825f0d244b44063868e23fa028c3130f3500761308a94803307e400e8301049e0984031805106260c5c097888106a2245c03b81b70d6e01b410783f10031083e2f785ff0bba173436a8604825f0c4c180824f04c204bc1a8820f00ee06dc35b806d046608c400c42338602093c13081f9046608bc4f48467134217dc13d835901da05ac2e9427b820617b2119c5f30c1e177c2e886d50c25083e180824f04c20014305823113d2119c1f689a11296042413e412f86260c04127826103f22d0c44a81b70bc225fc0fc8a4d0bcd01460318301049e098412881f9000a04bc1a985c10542115c028895300ee09ec35b806d003208a4119820f12410146180824f04c2094400285f500ee09ec35b806d003208a4119820f123d00664f4846707da268400d801900a204243b3809d0f9517d6479816d0d92252a22bc31508ae239448c8925036e20c43c486d51261115e18a85f5036e238c0b6892d1246115c41745f5862a245a150c3530602094412782a104c2001444a81b704f607e418c820f045227a44be84930bc322741a288a885430c8c15045c183f217042f443538602093c13081f906a6170411889e913aa119c1f689a100a2235c14a876a8b83182c30c85f70c2a06dc0b685e108ae18721a9c30106a609422d0c875052a1d422ccca4711e50d4e44a88a510e622740db827b02ee1d7445482dd02de0a542d04063803a0c04127826100c60c4c18b835306a222042cc85c1123a23842ff81090d8e1e122e0c1f90be9166630083f18466247a1a9c063003a0c04189825106a216641808251058e0d4c2e0823115660fc22e0c60f045e2acc2e943538602093c1308251058e07e42e08231156627a4233897d1342264c249820106a627bc3ce45c1860209441638611045e2a3c14885d48b330b1c2f4823115661d721a8c3011685018e00e812f06020944163824f04c2018c2cc83510b821aec18a86bd1202257c11981090f461b1e4f4816b0dc91af61808b3d07e3093c13086b70f3601b4119810907e11aee180824f00c6094416382610b320d444928301167a1e122e0c3010c2e2cf42e943518602093c1308251058e018c2cc81f90b820d442fac9e912fa0d1c2494351845208cc1808251058e00142fa8315041e258447d828b02da0d422fac929167a1e1a2e0c3010d7916662cc89e908d626ec13988a505261d722ccc5e904660a864408315113501460028101142a014400d4063860209441638063151e0a3c35d406386020944163824f04c2170436385f5046207f4136830104a20b1c12786b702ee0a8403185d302d60a444db8599023e125a2fac5f50d962a3a2fac2310be91b1e36386e10d77186411886ba8dc305b414783508d970a44147877a8d8f17dc4828231051e275235ec619167a175235dcab30f4d170645285e9051e08c4547401d803a1c2a23ac2fd092a105c231849113420d7c100427d803601444f7404b82d62c6c23a401d8d760c5c18983010dc6012c36386e904fa1bbc37f86bd0b821bf40b5810900ee03b4365801d084109f613e86ba8d93042411989ea8d7704bc180804b04b61bc435d8ae30d911aee2538301025e012c12d86e10e0a1aec35e86ef03f22d2a378c4a70602))) (q (q (ReplayFast.packedGroup 6 0x7e41f18449032210fc1e983f300ee05cc18981a70352070c0b2816f020e1d6a0e1c75f0f06227a0d3c705100105ce3fd817311310646328863311ce06a433c816f02c90076012801d0032064401786708323007401281f914c2224a0b9c1a9020f04d4380404783f2000c02340e5852a271202bc0310cb5011e11783010c01009600e8019004a015c317804700ee2582023c019003a009402b862f008e07e43b9817106b1015e0238025003207e40b6805700ee0d640b683770c8e06a4560883480af011c0b6801d003207e41ac816d0cb606a4560869c808f009400e8019008e18bc017813100ae01dc3d987d90e5a0c4c18b80c50fa61f3c3ea82570b2e012650d804880af006400e8025008e18bc09886491036015c478859713a608bc098802f068e095c2cb8a3108be064408383f512f61244072804902560d741b081c3018a069c0b9845280af23d418988ee808f009400c8057008e01dc32586a10d9204c4063c1a91549015e012801d00ae04c41058077018e03bc213842508c6265c0b281a90f76165c34140c782d61cd41898731018e1cca105c131041603bc213842508c6265c0b281a90b96165c421420b82d608743c980c783f225e202bc025003207e402b80770c8e17043264057803200740fc865b0b821a72012c01903f2082c0128057083e00bc1ac80c707c605c42138ac702061d8202bc025041600640fc8495005e04c41ac817100ae1dda24ac1f9000a195401a8abf07c611dc2328427080218dc14a8a9702e2294404282030b6e03ec04d85fa804b082c00c81f90bea125401780c707c6109c5638103004a0c5c45a45f5841607e418085f5005e04c41ac800300ae18542e9c8f90626240202bc1f907b60fd41f184270006119402b82570ba517d6105801903f20c0432a868d157e0c4c30a86868ba72a24024420b8032082c0fc816d06b22b9c2e9865e86b300bc0988988841700640fc820b06b200bc09883e3131205ac17e83470f410d660fc83591242198c18b865686b3109c224835911ae0c5c34a435986a61fc418b8638841707e418085f5005e000c30a85f503f200bc1f18359026226240b5800308ca11bc21f804707aa06a4095834904161b1c3d645f58032193c2fa822f08661adc07b86528c9f1b2c213864e8d9707e41f180350cc60c4c418464f8f960c4c3f84047803a00640fc80470c9e00bc1f182fd068e02d648a8317129d011e00e81f9060202d401783e30006109c3658615008d1b2e1898706816b007400c80b50bea109c34e83530c791b2639783170e691a863df83170f691a0e3df83130f71192647a831711b918be34280770c91090e31e80770c5d00960fc80c70646085c00288170ede00b406288e107b60f4c09c83f5134203ac4f7804301f617bc03682430049031e0638317062a20743ba88fd0d0623e2063c81711be1dbc016831307a6238447289a1018d1a0e0b88682885703dc081842b13421b8a341c02d02722622327c6a1062e1a4a2fdc229004d0f56425831310a5011e0fc83d313260f6c1fa81fd042e00144a4825702720f5454c804701d608a436485fa8c330c4c4a745cb90820c4c423421d8f2e0c4c3c8420b86060c040db82d704aa094c10282610516186410e40b58d420c4c34d405783f20f4c4c983db07ea001412b813907aa2a6402380eb04521b242e5401d80ae02d400c81f9060219ac017801d062e1d443f98875041621c200ec0b5003a015c435420b826a0d1c56a80c5082e0b1c1f9825104aa012202bc01d016a006402b8317027a1a0c36581770c9e05c41498aab0416207a327c02f03f2193c3bb4961805e07e432787d48d9707e420fc68902660d1c31b841f07d51a0e0fc8495120200bc327c34715d9192e32783170c95125634183170d1911d60818ac680af07e434188e1005e298200ec0b500ae007418986cb08ea12544b0887515fe21c24b0cadf15560d1c498c171120111d659a877687f304c41f5401d80ae02d41fc801d08e91e0e062813504ae012223ac475016a2cd447c43f983f20fe223ac057016a07e414883f98eea1d443bb8131068e095c23a4057816a0fe4189805687f3006405a83f88b4700b40b88ad28b1f095c4e2449585221fcc4118171157a207a02bc01912d218dc335868900ae1a321fcc63705221a1c1178960818f04e41f540b5818e163c3c181f9092a168c0bb83f9062a02d21fcc88313e205bc3fa81a91362059418cc3ff088502d600c81f9027a0c641fc816f0526082c3fe81a9016a1c32105c29306020d1c10543f9805e200444f81a907f1082e09a820b15a91256017831710fe0d1c09a84950fea25ec13e45a3805e1ce40d4875b07f30d1c09a8994818f163c017878303f2031c19185a31261031e2c7802f0f0607f40fc80c713e224c2063c7830b1e0c040fc897f07f208bc1018a8f08c2118c16389bb05fa09441a3834904aa031c3ad43f9805e1d643fd8899018a0d1c09a825700920fe424d497f83f20a442d1875b12f30d1c12b89b48b4707f414889f106261d622c7c783003207e42c7866d062e19e433a834705fa18cc328829302de02d22c7c0190c6600640fc82910ca2128e01a8930877b00c455d43a185220a3c3d140c786ee07f410b83010522128c55682a5058e094417082e705d2090c2c785a3018a031c1d083bc92d3) (ReplayFast.packedGroup 6 0x18244e08a9e8c1307dc3d286090e3911862fd86190e922164148816f0b96080c225846102ca26ec24c8aad075e28f230cc1f70e9a186436e45e78bce172a327c31f068607dc598864e8d6f06ac4bb41958d6e0c7c01380090d7e01e457582290da20c441b586df119a12440ca88ca8dbf069c3b58291040611844dd8a9f11a91b460d388c7068607dc1b086cf834e1da235fc6b7063e009c00486bf06220dac406873b102a204c2e5816f0d93112c0d581648d7f0c7c1a1864e8d6f0024013831f06e20c441a181a70ed216dc463464f834e1d1c2db81c28bdb055459141a7868e07040d38820870b0e8c2f682e30709193653286e2834f19340d381f70df50d4e21483528c9b06f43a444b582da299a113c263044d0e5e1a38133006a12d20f0c1e1072d18e614886388c930a4456d4639868e2b6a039c2e500e5186654885ca8c132b0c2e5460786960ff22f6c3a3070d172e148864c8b6f0a440fb8a328b470c744a5427f84fe0c422ccc3e1148112b6131813e8797077c1e544a786961a820d3c1bd0ffd06560d6860882ff0d2c1ba8310823306044c7402780320464013878d004e006408c87550ee21d040fb85c0804f046400c817f10760064013811902fe06541488301034e192440c41a7803204640bf87f6832b1edc03b883682ff00640bf811911d600640bf8119004e1f4403b88e905222cd20bfc17f00ee046400c8301032a069c0b589330522128e31c85ec834f046400c888a832b05fc21e8077032a0a440fb84a2832b006408c888682ff046401380190fba04640138019087a1f1208cc1190ef204640bf881f02fe046401385cb02320a4425086b70de905fe0ca8119004e166208cc1a70e9212b40b584a702fe112c0b2842901de046430c44ad834e1ffa253c1a7004e0e063de80771089069e0de87a1037a06a40d3817f089605940b5889c86bf05bc1af41a7804e06f40d3816b035200d41afc1f7161907060fb8b30837b07dc5994195868e18620bfc2910c9d02ee246832c810b06044fe40278176009c00c81f7010a1fdc4368161806a06a4076c1810c0d02160138085006600d425086ce810b02ec0428181004e07dc1f1844902c2021405d81f707c6009c1a380ed087e06a4096814989421ba2042c149010a009c438416193221ff20a4c033006a052205dc0bb004e006436f84a110c102ee01981f7004e1d741ed840f07c6112454884650ffe034443981a9017503b601387fe817702ec0b24085868e29da032c1330251009e03280ed02c205fc01a829503ee168c14a817103ee00141f1800307a62714213846507fe09545288203010a070407d82290136027401385b682ff03b43bc4161803203b440c8161006605220b0c0ed0e7a019414a817103ee0f8c1e98989138a109c1ff8255010e0704020865481db03b403281f715cd03b6032816106be07dc0768aef08920f8c01984a681db01940b0835f01da00cc25086d081db01940b681f707c60f4c4c48427089212b41ff80ed02ca058c50e873b029606f40bf8295160202141c0837f079e06521afc1f715ce006441d416180ca05841af84a786ee128425346bd813a02121afc35f0d73060432dc13309790d7e1e88019101505860b681f70d7901961af816100ca173e25086f686bf019400c88ec82c3058403288fe82c301941a386c880cb1c1c0328035030207dc1f18433089203dc394804702d606a40b040658e0e01942e7835f09421bb231dc71306261c6a2e7c70700ca0d7c21e84a10d7110de169829b05010d7e39588d080cb1c1c37e872d03ee196c0448019006a06a4099834713ee2b04095816b086e1afc2e7835f04aa095c032863a8e5b0064462872b80621ca60fb83e3087e0e661a383988cb7006432d816b03522b04393c93b06262502383c81110421c1c21587488e0f213418988588e0b0c0c564414989421b4a032c00514560524038804f00ca074c06d81ef027510b62168a0e8dfb006449f4049827200b402446cb88fe271456c8aac8093095c062804904091b260fb8873116604cc56846c794be081235bc1f71586193a250c3010bf50d7e4c98201094226841af46a185aa2c4a341c1f71389196e3c783130f15193e17f864c8bf72a7413185fa8c9b11fc232864b946a080a30cc29103ee0bfc30c83608c9318e421383528c73118c23e862f840a2b64139461984522c12300c14307b10e66099827c83c30e640f083c88bf70b6c12945f58f9e01dc46e45cb8faa01dc47845a1903601dc3d945978ff201dc3d7458f90f601dc3e144958e5e01dc3c044918e5601dc3b243d1868e0f42241c6fd093511ce42380770f7d119e41480770f69117e3c283150f3511762338317062a257a1e8c133035209f41e8899c883f11cc2414361852211721aec03514b90aa642080770f7109f601a827c843b1ca403b875684171e4c03b87328387210c03b87ba834f224c03b87c680a301443f24191913e0c4c44c41738e8601dc39341078c322522028c3130fd1011e02887a2804b07e44c182a8803b00bc01a86548033007401780350032198200ec02503f200745308870803b07e41f18449003a0094023810702de0f940b2834703521ff2083ca6110fe0c5c44f404783f20094530875a803b0074012801903f219ac023886f062621c42d0858e803b0064012801d008e)) (q (ReplayFast.packedGroup 6 0x14c4279852d0a520724088805f02f2149405b83af0196123c55041118dbe00f418786dd060a05dc1c1819b061a035e1c284c480bf05a402f81790a49017e29684f3099e02dc1d78aa1104a205442484c1098e068c137802f083a106c2958085037e1f0403e84e3012e140417880d4807b074436f81cf0dba0bb40e5805f0a4e14c4279852501ae00f426c811106aa14bc0ae836682230b540888903035e207a088c1ab0352215a06bc1cf0dbe017c29881d109e607240e585250a4e001c02a817706ee033c1d48aa1098e106c06580d706aa07cc1b3852e819f030434881a90ccd03060d781ab0ca9017e0e581cf0dbe001c0e880550dba0bb402f84fd0ade158402080cf05aa0302067c0d70df90306384867c80bf072c067855303a213e40b486dd0dbe05dc1bb8007039e015417682c70182017c1ab856d03e60d9a02fc6fd0162142454d80d70bda137c02f81110a69035e0d48688819f1b7c0e886dd05da0b540bb837706b605a436e86df03a2001c0e7805505da0b1c0e580c10786058406784f700821a240b283490765033e0d786fc8183071c187830d076e035c06784cb06b60efc263841b02c2030427f856300821c1a060c35b038e0eb427b804101961a240b28035018105860b086b1008213da265c5530ae20eb40b081350cf905860b08706878b04d40b0c1311145035e06b84f90aa615c428483ad01621bea06bc1c706b61bf41df84c10996107406b84ff09de13dc1d683c481af010438386890d021ac426a85630a0a058417b81dd0c32035a0e5c1cb0dbe1b7418783050d6e05da0e8c30f0dbe1b7418281770706066c0e84709826606ac335467d826619f2383c6b103561a2237ec6ed0ff91bee42b813310091b7e16e82e70dbd1bb609881330cbd1b7e18682508bdb00ec01e8526839f05dc0e782e705d617b20e7c1cf0dba0c3c18286b68bdb04f4003804f0bda015236ec30d15f91b4627e835b09f1017650880d100b9101e0048019062103e607c8407012518be1538019000a1114224897d08fa18ba367c8490356206a365c34b0bf50a1616c82848d7f003c005464d86960b5c129464986ea0a0231cc13113ea2b1a317c9fb1471039601680e4894b00b425240af815e0f8a304c1f901eb260407a4439820203a2096c439025916be4de840f07b513a60b5864c894b07e425244bf82022632258c23b139512a61a584b0887310e4507449783ee2b42162c1850589124e0a1844081cb07dc072445b82be03e2094c347025110ee0d781ab0fe510de0f58174885313a400543e18a0a002a0e8c1d102e90a6e14d83e083db06a40f6827c881707ec1f143ff863a0c421fecab904e50f9e1f388b911820a4c3b143e787ce1db43b243e7852a0a4446543e186de0a1a1ecc2910a510e160e5817486c3084c17082108457050c46440ed830203b41ec822a86830dd421b421983f20862162c34908b50a961a4840a825f0d1c0974275863a2bc208fc31f15d5003600689fe8233050c019811881db0f94076811f0231006e01f801a838325ec1cc41bd854e0a9424f40e384ea038c1a581c1093e098414882c50382038c1a581bd0c920d1c42a82750382038c1a58027001203bc32483470682257213ac1bd0d7d07063a481bd837a070413a877683830a44071834b03810d06148838484eb00d413a834101c60d2c3044341868209d4071834b0c710d0621d893e859f00d41f08a2e854b09845274275854a1d7205cc0b904e90a960fb85c10f4108b623f8465051e18ba115c18109260f944cc8973023a03e20e0c03503ee2472077c31b07f9038e0778343087607041a0883f0e9a0a440fb83610952105c24b822d04560a941ff80e3059e121c2d783e681df07041a080ef10090e1611789d504c2127a077c1c106821d34148882502d60e1432485e7085203ba1c2c43b03820d0441f86090e9903be08d80ee868307044108341097e0d0c3658a6b0356112c0b2816b02de05a41a182910382009c0fb8361095208bc153838481c7038407143858616200440183850ff5038e07180828d97070435fc43b107912fe1a083490c910d060e0874882b70d040ad83668383070425f81f70f562cfc1a186be8d830a9c13846bf838200d4304c29103ee043c36545e788ca11fc317440b806a102a25fc035069229da0e0c43b03820d244a3443b84da06560ca81a711fd0ece25f83b287b3048c09083d8832b06541b8c1a7129906562f3843b032a0dc4183860886e3179c21d819503ee0dc435f87ff0b96112c51746bf834e228235bc17503360e0a251cafd071110ee367829108760c1c408886702d6128a21dc6cf102210ec0d388648c130a440fb864b0c1211fc392464f939a26f224fc291093e093a325c29104c62a7424fc25304aa0b1c24f460183521802304c44b15221b6c51787208c03060c30045e7834e1e8224fc49f155911ce04e8090832b0a840ca4461851e192a21dc16b0bcd0dc60b585cb06bf10a422580ef0e1205920cac195063e009c0fb800900f22bac11484610c120c441b8836b087611cc2fd864f035a07dc1a486b7006a0d7c388464f8d8218661a486b688e71e644ad816f052a2c3a21dc173109211cc0b78295040606ac21d4609868611840d381f71662070a230c31f00f22bac11481a7004e0024327831106e20dac2fd84610742) (ReplayFast.packedGroup 6 0x29a027c01f007a013c099852304ba04f2027c01f007a013c07f813d0266148a027c03d0a7a007c1878007060a15241aa835b069e15142918157027a04ec0f881d3039a13d4027810b05b212dc1c4853f02221dbc3bd80e105a20eec14788f6822300f4291813d09a601f427280ad00e2008429d81ff11562b44377410b8a7213d42a4830f061a150c1dc80b7075e209207fc00705d6015402781d51659035e294807f09e5029e06b8171003e00f41878009060a029c17081b5071223d4099825904ba239409e83d8814f035c01e830f000e0c1418680ff0216013c02a8155027607342518171060a0c3457e89c301c20944472890b05a223d40648291014d042e1868b2881ff035c0b8803d061e0c1418684a3003e001c182830d0d1a04cc57e8ab5042a095c47240d7807a0c3c18286dd0712007c3bd813301ae0eec1bd80b10a5204f4070c30d0d41037616a825081af00f4187830507121dec00485770a6204f44e1876f051e1be43b940c98e9605ac411404d887e104c05f401f803e0c3c1728305007a0bac1c480c1003e0ba416f830f05ca00241438305000e085401e82eb071214fc02680c907422d12026c915124a0a4c3c2401f807a001c182804d01ae1b7c06e86dd0a7e03fc0a9813d0276270c0f881cd0216038416d853d009e007c01184e50a7601f40ff878481ff00f406e86dd0a7e002418783050dbe0e242a4804d0a4604c407f81b50222253c35787a30522270c49241118a7e001c18283790a8e0cec10980c9052a0a4c48a40ff800e0c1410a80550d2a1abc14a864081c3150c2a4830f061a14e41dc80b7075e215a00fc19d000e01540278153003e042a06ec0c10dbe00f41878305061a128a06dc0db02d605c447e40db8f3e05b43ba40d7807a13d436f830d15fa0c3c182838901810136186804d01ab0b74067c2e704a103360ab813a81931e141d08792818303040b5893081831ddc0b687a281631dfc0b687ac814f06bc2ab4061861a0b74128404d861a2bf4026405f800e073409e8b2d009d013601e805f00c2013429f816d0eed0136030877700c2017c01e830f060a0e24026816d0a92134c27a8513079e07241bc80fd01fe04042a380b10a6e0e4c0cc83910a82152c15e8ae701c200f406480a7083613940f4809503ba140a058c0ff01fa03840e483cf02fa07a420d8ae70191018602f803d061e0c141c481710a9213d429f837900fa0a4c14a854709ca11341d38ad7034209041d282b31229017e026803d00be018428984f100fe146a030c03d01fa03fc03080b10a9201fc2bb40b181c200f41e781c9077e13242238141016205ac0be81a3135d02c6187830507122402052c14d0289018601e830f060a0e2427a816b1201017e01e830f060a0e243d1404d807a1da402f81710a9213d4052828b05b201842a18aab016e013429c40a586ee00f429f837900fa151c2728ad7089a06841d383a504820acc1f34061807a1524187830d05c20b642a180a500c204f401b804c814b001c02a8523014704c4340405f8ed2017c051816b1161028e01e854909ea07241df84c70836032c01b8131027a148a030c3b90a720ebc40a405f8ed200f41878305116205ac0d484f50a720314026838911a501360bc830f000e0c3417082d9076a077c0d981cd00aa1a0201ec30f060a0c3436e86df02ee0e0c0cd803d01ae029403081af009a017c045c037018101860e8803d05b6017c0bc804d011602c4051803709ee00ec26e8061018304d437e40618aba0024003830d01660f840308a9a814713fc2bf8563016e0ebc05140b1811600f416d8179014a0eb41d5855c814b017c1e2804c811701340e8803d05b605e402f86df09fa15842be80b70116160c1d880a382622012045c6df0dba15dc01e82db0afa00240e88179061e06d42b084fd016e1b3c137857b060a05dc1c1819b071e10dc1e3404d8012074401e82db02f2017c18781b50dbe1b7418281770706013427e85770ac215f40e280b701961b3c0458415059209bc1d8841d0af6160c1c782b9078e079c04481d701aa1432026c03d05b605e436e80a3009a155c2b980b7075e022a051c1d1007a05e427b825d019d022e37d805e809b017c0e3803d05b60c3c36f86dd060a05dc1c1819b022201340ba81eb01460ebc1d6850b0afe076c05883c701960e3c1c884150af2153c20e82f301160352051c30f0dbe1b7418281770706066c088804d02ea07ac02f81c7007a0b6c0bc855d0a0a0eac17880b30ac6032c1e3841507160e3c1c884850ab61534137808b057a0ab2026c11100be00f40bc830f0dbe1b7418281770706066c0f9817503d6036c044804d04ba071c0048007019a1064051840d0026042c06084290a2a01f41618193014903360048007019a030403e8428814700240038419081a0304214807d0586028a026c1d1061e1b7c36e830502ee0e0c0cd817503d603740e780ad009a0c3c36f86dd060a05dc1c1819b02ea07ac088803d05b605e4060855d07560f242b1411180be071c0e8803d05b605e418786df0dba0c140bb838303360ddc0e78aa10982131c243841b0196033403e817503d604442ae84ed016202b428580dd019e0136003804c8223002400380b7016610a41f08ad7012e156c177826f0599017e01e82db061e00240da81d102ee0ddc36f81cf0dba)))) (q (q (ReplayFast.packedGroup 6 0x12f4585809f01420054069814b026e114c2cf8481052d03565038445139e0c4c013847303921772057c603125e1e2404e818502d61272009c0a705fe089413c82af038e0234189817704da0224013818901aa058c0098027003205b42ce859b015e0afc14b841f046d03560c081b4815f0bfc11282a3140e0444274408d862605dc013801905fe001443c88830fea1d4c0b7885f030227e42228449139e25cc046822505460abc06a8091110a179404d84cd148902362018753011208fc2f280a9013a139c04680af0101035604e82a3055e22140c2840513f1029e01380d5014e060442f40d5814e060401388bd014e06040e38313004e035446041cb87a2209a06ac02707a22022053c1c70626009c05380d5122a196c48c40d5814e071c013801901a9058e1898027003224443c4827502d613a41518163022303ec22281111649035618981cb01aa196c5a6878881ab117406085ff0f0a0a4c06a41cb83961174486878514ea09d20e5c1fb068e04cc4f084b506a1072630183d10bfd029e0e38313004e21ec0e485e511061d4c053816f01a9072601383131106006443c82750546276c3a941c7804e247a0e2c0e30385056e0ad833c837f1c0c0ddc143117d00f603b803c809b00d4026405f863a017a02ec03100b901961a3806482fb0a4c0be407d862a01f203dc29d00f5025e1ba809681ff0dcc07f40b380ee02ca06bc1fb01ad06e60028144836b061446141b3806600bc31041b1827228520d1c1ff05f208d20c7c18f026204cc315419f82de067a0d0c183030a1f320cfc16b1149067609986ac81c30764070415d8286233a01dc03509110086010815d0075066e0ab85fd020617aa0ccc4b91339064e1a582d70495063e31181350dcd0636165864f153d013615281af009905f653f83ea82eb0a7c10a4065806601920a2c23b028905860db834b0be5019e0338b3900d1057608081090ecd055e2f2887d020a217a010c5d10042171a0aac101020618420a9c1fb082d053617f8309070d051618a836082830c1400c800a811f0f5c4e7808e827703441c68093081212ca088c9cf04f503e60c380f8821700b40fc85ae81ff0014055c2af015503860dd815f031e113c0d840dd862a090417089e281af0f7c13840d582c60c6435e40cd82da04c425d40cb830628a2064c9e9150e0802059c2b1015b0c0c055c2850511025e16b8286812b07ec016847681170d2c06e407f93c608f4509407d84760a7c12c820c80f70c5c1b78a2480c30a640308a2506160942038c10103061bfa030c30104a1017e18a89b9067e067c1d2405984c6093202ac6ed0115013e06f826700b20bd44ef404193860b64558403d85622bf4141403b8e9e04143ac40218206172200fc1010c11001e1868afd0dbe008400f803d061e0c141c4804100761d7c003804f01ae015405389c302790156010803d0012010418783050712007c01d875f000e01fc14382d302f2018427b404f807600f418783050712007c44f8021007a0024020830f060a0e2400f803b0ebe001c03f81350da219e40da89c3014d001e00f830f007a0c141c4803b0aee001c44f813506b6017c33c4007807a0c3c1828389003e00ec44f8529009e0d8c010803d000e010418783050712007c01d875f09f601ec27584d710d20d1c09e80cd15a2270c0f886eb110602b436380711519013e01e830f060a0e2400f803b0aee15d4027852900aa0d5409e805f84ba15aa02ac01f061e00f418283890076227a027c357113d00ee020803b009e0974176404f807a007c027830f060a0e2401d89c3014e01542ab82d500c10156003803b00820b6c02f8054809f008400f830f00120a1c169817900c215841bd85568077010403e804f0042007c09e8529007604d40b7887080fb008400f837b09fa01fc09e803b0a61013e010801f0c6605bc3354041861a0b7c174825080431b7c00f803d061e0024003830500820e2429f802105d20b7c10a8287014d008601e80410a7e0c3c1828389003e001c0278179004212dc16980a6804301040278179075200f4003800909ea14fc18783050712152400f8543050e0bb4053825f042604f4291803b00fa139401085030166022e04586508043007c01e8095004214dc0c681a10a8e0de4160839f10d2060c43a403b8eb604d43194021803e00f405580ad012e00842a084db04de00ec338404f807a001c020853f061e0c141c4801f0a72013c25b80a705a6018621d8060814f27c443d8897052a1d5a030c87703522012027c03d0a7213d42a4801f061e0c342a183b9016e0ebc4024041803e00f4187830d05b20b94020853902160ee40d481ab1009010601e8549007a0b9427a82e10a7a007c003805f0a4601541ad80410ce9007e1868afd003e018401e81330a4604f4027825d0a79013e182801f00c200f436f81330a4604f44e1853f061e0e2401b8549009e0d542a2815706d204ec19181b903a6073427a8539035206ac0658419083611c42638aa106f2151c19c83370a2614ec0ff82bf04d208e4080880880c3013c0b5816d007a0c3c182806105ce0b841c487a680c30c3457e801f00c203fc027816b02da00f41878007060a08541c4878903ee17040644061803e04cc027816b02da00f41878007060a2ad403086dd042a0e2432282570f11013e186804f01aa) (q (ReplayFast.packedGroup 6 0x7e4557893480f7096403d40d580ce01d40a781ef147d034e0fb81fb122d03260688702817b07dc49440bb82f214ca05cc2af0795025e0fb809702f202d428340a98336055c0548109117502de4e484170226279a05ac457035e06ac40b40b3818a1e02056c1ab08a902a608081568137026c09440a182d60d6202ec8bf12561f6c02e882e81371a5c09c8880812b04cc1ee409385221902047c349030606ac0964073854e083a027c1f706bd00a604d8028808f011c0498009060a01cc4eb804e80e7064422e81f700e60d62028c13114d9011e054863b01421c9c023809508ba0bfc02885cb020d014622e81f7001202cc05683d500a20a8c04740a1812a1194237845d06020282054c09508ca11bc22e83010bf61c9c050c2310191025622e81f7157e0f52049c6170626183a039c5d302d6011a027c6af06261a9a022c033028603d2020c02f07c90096004800504b6270c012824d13c6098c039402580122b3412480408027024c440830700120014009825b1595004e00280a90ffe004c00480a1045202d4145821504aa1d741498095016e16b4339886f005a0094062828d03f6129410c847707a609bc20883f30b5e02f402281a5009d02de00987ff0152028405a828b0eba0a4c04a831b04520c1c45381fb054e18bc51c820f094a11ac334866b1376000c05c89a6812b22243378861111e0c6c197814d112205a404a8997147621b205ac013111a028411480a908d202a43ff8307016e0c6c05a867a816f02a43ff83070ce602d6016810f043211fc4f940a181521ffc0098009000a084c145888d01420a9c33b802d01ad02be0048acc8153225404988810012001414c825904290286453831b1135024e3ff889b0636229c43981f7059e219a009c013009722740d388808033038c3fa40138372226a004c0a90012012c009889500ee1f22004c019015e004c0048317114a1ffc0cf80a10526024a057c0130eb9012e02580a9802621ca047c0d10062027404740198032004c446404b80260064446801300120c5c18a88a5113602bc05488a7030a012c44a80a1055604ea025c01300120c5444d8317114a0e7402583030eba05bc4fc8445088612bc245838d06fe0df4151828b07760a0416988a88153002418b8013114a0bfc18a83650112012c1818233112a05dc157875d044a2adc0b78207041217a40548281013a0b742c3858906aa162a057c0130ffd02860098148812707ec1de404b80262272013c035005e1962009c0270032004c47640278026173c0098779002623fc0138347002604cc1f5842312f6280c45940278026002418b8904802b29444f68a2080270054009802707a21d22013c027011a040c00a871700261b8c210897314a6268402581fb07a6048420b404b87a20e02013c08d002a004c1e8801502da002418b831500320bfc01388390e8a0aa41498177009628841518225156e082408685930202177a025c009062a1d140258012804f005435c8012802b004c0048317062a00544278009062e0c5406d8b14802b0234004831710b2040c0098009062e0c5400a80270142024c1148207047a082408680af02ee1cd4054816b0dc616342c8842105d612342ca8355065902be004831700ee10f43cb40a180120c5c00c893700ee1f7a049c009062e0bfc11280930142060c1cb40a192b201dc3f74093855e047c3f04027802603dc0e0842e802b09b403c8009062e00644a1801302060054004831702ee07ec18a82ff156e08940868229040e009c0b584830dc61644210834d0175009e00483170f4d00560fd8009062e00540c1834509d21eb412c808a802b002418b80191286002418b82b512d9004e0098009062e259a009c02701a602bc046816d020600540bd81830026024c07880a102ca267c2228973022a294a050c1a90e8d024e081801502f6060c0098747084a265c572401382da0c0c17f82930dc6109c212847d0932004c510837f01422152013c0d300120c54046802702da02d44a4807710961f940428031012502d605b802780120c5c18a80270169034e0048317062a009c0fd808d01a602d64af80b500ee1e8c21587e881a707ec05780b78e2e040c10581c30dc6268c38540af80120c544ae409f8002024424d409380120c5400c893b09421c4a048c12302362a8a046c76b11a205ac58a88108013009c04980770122023404f8009015e10ac45f40af804e2202053c103014d027e01387da8127009c48b809f012600cc0fd802707c607ec1f882fc814f262c37140a185460e6a04fc4a1013d021e1a38086813f009c00c890e8127009c3814091804e238a043c29302e200d409983eb02fa109c211840312f6021c05b812a811b009c3c340159356281a009c425132e109c201829307fa021a004c1c70626009c00c80a7011a002448681cb1221002617f8027014e071c0468013047e0c0c199800906020cc400a808901520c4c0bb8313004e024404986030f12027408085848127009c0b68b0b020217740b68313004e2c2c08081c881230c4c01388bd10120f44460401582f606040c284311185004e0e380a7011a0c4c01382ff044a0a8c1578013015e00540c2883307a2249a00ac1c7014e0234013831305fe089415182af002602bc0b6827902ee09b45038445139e035422f85cd0e7e169c2d280910126) (ReplayFast.packedGroup 6 0x11a04dc04d01a2033c3658035081610fc096846508fe06640df809b124506661a581230d96118438f81978696048c191843f02860194023814712da18044824155806a102c2138155158e1aa20c8c40b084e06440818475008a18b20c8c155008a1c52067c0d1069617ec068831f009a065c06786f70e420644316418f806a102c213818f01d5065e01a831d0e2a102c21f831d028605b409886a882db04940d488fa82bb05b40d4819881a300d449f80cd868e008a05bc347016d013606880cd02ba0d2c0cb85a303362a74026419b8206095434f802d158e04c421383f7130e1e520cbc2ff06962b341b88916809b1a7c026870e832311d44d18a2e82bf04f44a6415d819a24d2067c1030089033606880cd06120b5c1a5825304422bf414040cd819a0b5c1a580cf064203e618483c106820e541da40cf86960c2418d80cf07720f2c1da40cd819a0c8416b834b06122bf41408395019e0ed2066cae3063623b434c89451286060c066407585c20aec03a40d181a203e449a86cb0e1e05740a389550c0223ca0aec315122e25341a38133092d0346068815d0d9603e4387814314a610bc4bd80651299057649a80f98292002455740d1927a1b2c4a5871505ae057c0a487e700121c140688acf0546258c0ae80f883131cfc215846682ff02ec21f415f86ea0292070c15f0b5616a4070405d86de01720bec133020a0fa4380417b81761c320bcc3a306d60ad40f04177817610ca05bc0f1134229ca000c001016d028600080a082d3000422c4041800201020b2c00114d9058e0008b20814f0004053404580020112003c0070951056e000842c82b300042414051800201420abc0010b3105460008974829f001c35f414d80022a0a0a5c001059d0216000808481df001c0774119800204620a4c00702fd051e0038606827b00042e0413b8002186209cc0010da904de0008358826b0004573412d80022afa095c001158504a60038a088247001c50f411f80020f5a088c00107a5043600083da8213000423b41058002126a07ac001134903c6000841681db000417e40038002000a06fc00108f5036e00389e481b3001c18840d7801e08f41b040d3800212fa059c007016502ee00083e2816b00044cf40b38bb6275c32a40a58562065c03b8284812b000435d408b800203b2044c23b023d0176003805c80ff000453340698002295202ec31307fd016600389d680a718cc31f86370c6a1c5c322404d8262124a011c3e50003000406d805d0046098c126804d154e01a40f1805905be029402940598046098c02e80f5049a000406c404d80ba008c07a8263049a0b1c045800100b2013403f8ac5029e0252026c1f703f6246c48a88290d2604d4059804c80b307ec0fb8001017a245a011c1470046000409e80948047008c0a384d101120162005c3050012002a04ac02303f60254290405983f607dc48b800180ba034c0008059036e02d202cc0f504c6016205ac05d00c2051c01181f7016a02ea02cc27704990006168805d04a2017406981f700c206dc05a81790aaa008c299855903f20c2c126828104c607940a88001043e29242b280590a2e154428383cd05ee09ac15f832901be068a069c05d00c203c2037c1ad02c901660fb81088047008c0fb81fb122e0b440fb802303f2243c02e806f00b21c0a037c02303ee06ea011c02303f201740fd80611269008e088802300ba07ec07a80d2804701bc0888123021a0174000802313c608f42288317074e035a011c111000201bc09181fb017a2534464860b112a1a7c09c810500450366163808b03f61e544ab88950d3e211409880d8824707ec4a5411180ba018207ac0f515390436037836481a708ac387406f80ba07ec18a89d9047608341088011142e28340458001067e0cd414c82e3053e098c037895680eb0b4c324405d80ba01d406982d105c20322084c0b502f2157a083ca7901eb0c1c11340c981920a0206cc0c50099017612c80f104b2098c0fb870300ba098c0fb81be80bb01d40698247048a00f413081f705c20a041b9805c80df07ec4a6860b12a61a7c037870e80eb07ec0fb80f501b209640458075125a245c157825d12561a5c16288e281eb096407840d984b207dc07a813501b103d60fb82591245036612e8696804704f4288400180460964011800100c30b4403040c98616094a000c02301b6000405ec025012f0044033c0070015000600081fb0116255c0d78844800307ec07d800105f6025c0338894812f1a7431c8892812b253409a869e811300944d94023804603c403ac1f703f6245c15887da80cf000417d80948047022c0fb892d03ee07ec48b80f1012e0b441838089017a098c033824d04460564011825d00e902f6044808b03ee036405a81790192141a04bc0f1020e17ec00380f505a20a6c05e808901b207dc491882f0e060eec068809705c6143a083c221020d0326064882e820f094c16d824e81eb002413f40f183ee07e4487406f877601bc27040d781ae16042b483290a3d035e06b8519064a147206bc32b064e159a05cc31d04760c540ad408b81720dd404540b98696035c16a80f1076a0ee405c808b8116034e12c80d281e30b9c04540d781ae036c1ba82d306960ed417381b681b707e40fd893481af035c15b80d7155e01dc15d40d7872a001c303800903f6))) (q (q (ReplayFast.packedGroup 6 0x1fac0c1806900da1fb203dc07b11b20604034806d12e101ee0d0808b00da01a446d406d808a098c326404580c2011202ec3490045011602e86f700ba011401e87d6808b017402280ff000a241c55789091166061c1a4815a80bb0174036803d0d9901b602280ff00ba00145578721030a01a4391405d808a01740368005155e03fc01e87eb011e1fb2036c05d007a1f3202ec119008a017407f88d880bb02140228005155e236a01ec0a506160b4401e4045808a017437b89091166208401a8143069201ea02ec04500ba1ba4454886701061f2403b806d011e229a041c0ad0dd101760228067012201dc02e813b0ed6020c408405d91b621743f68031023e25cc084899701ee2bbc4b2896f00ba0d0c09c409b82d601ba049c99701e9024638181a70e3102160d5803302ad020e0b58031035a05ea022c34b05ae2abc00482530292011457e864880f706bc0a8407587e6044200cc0190b2d01ce18e817880e30714416406d86e602aa030c25900c1019617f8174802f027400b405b806a06a40b5817a80a7040c000811b02421102028c10302d1007e023801e809b00bc028404782020004090811b144d010e027809e803f007c011403f82fe09f200fc165022a007a014c31b14c5009e0bb80ca80370a8c5064013894e009c16b801b069600fc5578a790086004c3fb80290fe9004e1a5802705ae00fc55780090292130c0218a790036004c191832101f2095403b8047005219b443588830f861d4c016816f0109011e337875510f20394447403f807e006c3ff403f807e026c013403f804e00fc021c259036d00fe02181a90036009c16b8375009a052c09680bb023e011c232843f07f619dc37480530286002409282870516081412a803f00b6064a022c22104c900a61ba834b0051010e00d88728053058402140278036009c03287f8803701b4022801b004e0d2c03882d7155e06dc53c802900e601dc00480ef00e900a62538045069601c416b8a7900362abc03b806d107a022c014802f0c8d01ce12c8189105501c600d802710890116253804480db006c410405582d6040c03d4027894e009c03287fe80930d1c0824027804e01240328071001e050402a806d0c62195432f816b068e037a036c02f00da04dc1b680cd018101c603880730c6219542da865d02d6040403dc0a701220562039c131005e04444d08475103a1d142ef816b087101c61a5831501de01cc31886550b6a01c4332407386960c54077802f021e033410782a710a901b61a5802f021e0444237847f1342036423a885b02522132013c0450d96019401380cd107501260228065069601b432b80730cb218c41a582910092199403d865d045e040c30a89d1086a043c0898a5280f70d2c06d86ad0dca198a039c263093e18c2036c0650e920284410404580ca198403286db005e02ec21f843302620ea40a18045141e049407e80e1026d019600d8035019a227202dc26100b5014e44688a7063e051a026c02d0062188a023c01b1101010e009840680770d1c44e401b894e00ec023804d003600d4032805300861a14053869a80a718f416b8aaf00f6014c1214065806a0d2c18a80ef0176010c2248685145e1a8a023c047006a00ec20584270d52040c0ce80ea808f00ec00d804d06960c54077812d00e61aca01dc01b009a00b401d80470322010e55780090085011e026801b007600b41a5831501de010c01680bb084e10fc06b818b02960e644a84043938e05b201dc02d00360134205810d084e0fd409884750076010c4c3825509860b1c47d81a90215010e026803b005a102c21384750f3900ee016840b087e04c41a5810f00e6109c18a80ef01ae00ec1fc8047020203a40b589068077010c3be401b80361a5c00d803b009a00d4014869e8077006c34b812d00760d2c1a380930bcd012614881bc8037013400d802d0176109c21f844900ca04c44718049158d019601680bb089210fc213802902622b1c479804983520192014c34b05ae0dd40db80cf04a5006e016804d0816109c014801b009202a45634049869600b40878073081610fc09881650bde04d4023401b80520d2c016810f00e6102c21f8427003608b4023847502a9011e191861b01b603bc2fc8399008d00a6016840b084e00a40c7834b005a043c039840b087e109c024832307f224ac06d80ef11ca0e6422e40498ede010e09a8196805300b41a5810f00e61194205843f084e08b4014847500920e64050879a805300b40848401021a0fd4205842702622b1c07d8197018a0a440218203010601b41148028832f1e9c06d87a8832300b405d842708ea252a00dc11f07de0404118816500362c5a0c7c475123d062e47881b10be105b616b8375036e0b840c5412382062aa206cc6c1140a28e206bc9d905c20902024c6870eea0a4402488f8819f095413086831486261204dc2d7042e0d2c583406582ce03cc092404d894e019406886cb006a01340c8804d01a2033c3658035081601941a5812301361c7c09a86f68137065c09a868b00a217da032c0d100ca002e06b800f0015019602680d10d9600d42058433013601940df8a53123d019602680d1019e1b2c01a840b087e10cc096846508fe1184032871f0286294c355813102d9019606880cf0d9601341a5836d01b201940c781030e2901960a1806514a6) (ReplayFast.packedGroup 6 0x2b4034804900020fa4012c0f300f9008602e8053086a013c08e845a80370004014401983060182001c003029d005e0018058802b022c00e400d8026005a004c003012d00160338003800a0074002808b0005001600280ab000f0234028806d100d00161508003800e0014001801900ee002441481c510361d0c3fc801307da2122004c007000a000c00c8077001217d424a858f002605ac037891a8013001c00180cd0012087401f820a80130334003800d019a001c0028003003201dc02688870026017c0614007803201dc0018491000a0224406805b10c5001600c8077000a000c431801900ee000c00288c7101a22bc21e8490800b00140068009000e006403b8003015100260038003003201dc0af4007803201dc00280030121001600c800300ee009400280570051000e001800711650016004800500d5001e003800310cd001e0018005000e00b40a28009002a01d400d865301421cea00dc15d007a00d40d4801b02d6020406d8020802b00b401280068007000c003801900120014016801300d6032c00a8025028a020c02e89a1089600ac019809b0d861b1409186208067032c35a80550db100ae003802d00a2017400180190012001403580cb004a0514095814d0cba01543184003800e00640048005005a01ac0128145010601744d080330056000a019c0cb0de6189409186f4805b01c4071885f003201dc04480e30ec6016c404400780f201040478007100e00cc407400780f201040718009000e22fc05789c306960a2c016876100fe22da016c079008202340474007811e01e402080e3117e010403a80071162031c3b44007808201d4002813d0ec219fc043801b00f606bc45b8007005a0954032407f835e0b2c139818d08f219fc207897b04b6029a020c03900e2007403f873900261d3402081ab0e8a01ec3188a7b003e171203fc03b003a027c4284071803a038c01c873f0fea027c038407981a20214405874100261fdc41d83ed107d01860b5807e803301e4030801900721ed200cc03900321f0400987b0803300e400c80e302e616840b5804480bf017c04d4089915e038c4554085803a22b200dc0391025003600d800c80f7006c03d400180360002041c01b02a5020600d83dc80ff006c03f407d8036049a03ac1330145008e00d80b501e2008c4d0811707d5017e00d809280bb006c0824053803629da028c01b01d9013600d835c803b006c00e403f803604cc01f800c807b006c0f64039806a00a6011801b868e04bc00988d0802b00540fe812f0f56002c454801702b200a200bc1030202184a00ac07d01ba22a400a85d7009a022439b877f01621b8200ac01501ba187200ac04d011225bc4548101002e006c00a4017807a0374454879912b618343f18171020202740698a510842109c1f78403002e1af4040828b007212c400886a4809b017c05c836703ea0e92020c05300b900ce09e809f0e75007600e8029001a0104026809500a200cc07180590b850146011802f00a618a40d9831d0b6d010600e8029001a010402680e300b202142ea8101016e1e82026c00d005200f41b84041801a00740148041009a0214131813f0c8601443ce404d801a00740148041007a098c09f804d00a2252a026c0cf0019010601e8041006616ec04285b28067040457b4029801a00a401980bd009900ce006801d005200cc05e8023006a014c256882a809b02543814033817a008c0008101168100a6006801d00520104019800b0d2d00ce0198075009a00cc03a8101016e1a5203ac0410b7100ce01980750202041400084aa80eb010403a80950b6101d62de803784c6285a019c053004500a60068029007a002c48b4029801a00f448b800d003a02f401e80d7020205a434f401d801a030400e80cb010a1d7200ec083017a2202006c8ed013200ec052800d003a00dc08281fd003e04b403a80b2803b010453b868500a6000434380fb0c6e0a4458f8b03045200a4347400d813200340198a76801b026401d801d003e04140768a77025a000407d85db001a08a416880ba803b007404c4033806600d436940bb88da118c10d89e904060a8c130828b0191029601d8099003a03c44d080ed08060414009801f01760164052812d104a208c14a86f1018902ee09685da814b04b439e401d803a29da04cc08f013223b405280bb003a014c40e801f14f6176a031c063017e008a06dc29f143101d640d80e3102d00b60168075137d02664708347020a04b440b406b80ce01ac04c84b7020d036601a802f0cad035e01e860a819f00f434f40c582c60a5452c405780ae0312066c03d0329032e37488670026178404a403182d6013a015c031005502b61a480ac814b029447f402b80561952062c6d7005a189a022c3490089030e49c80e3122502b60d5817c80df02b403740bb8176018c07640c1807a225202bc02b00ad02fe01a8820815b265c1a480f4815700f404740a98e92027c4a640a7800a06bc01a82a5018602fa052c0350199027e1a98048807f00d401f40918076221a047c03b111901ee017813100f502163258291060e2bcc113406b84c6002c05e806a8107008c01a802f0ca101163648104807700ec1ae87fe807b00f4022406d806a02ea022c06d055e011418f822680f729bc082406d80f6208401a806d00ba242203dc07b0f9a)) (q (ReplayFast.packedGroup 3 0x18c0038005001a06ac015807b0052001c00280470b7d003600380050072003408080b70016215a006c00b0bc50026006807900c60014003805d0052000400f83e9001206ac022800f00d100260058063000a00242eb80310c0900360038063000a002c01480130002003408080230bad003600280070016000400a8101001a1764039861e8027018c0028007005200460d5805d0002011403483e9001f039c012400b8026001e0038005811e012c002800f0022032c00582630059002e025803b00f2032c01b803b00f2012c00488670cee229c44d802f003a002c2f4401d804e0072016ca8b01a900ae099801d0356) (ReplayFast.packedGroup 2 0x52018c00280070022001400380090002005c0014009800a001c0058009008e175a004c063000a002c004809f12d6018c0028019000d00260048017001d0026004800c801f0014003801b0007018c002800700ba0fa4225802900060084021800f02cd000e00180d8801b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16212 : (runProg 6 (evenMask 217) (s16212,get4 s16212 0) p16212).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6699 := (m.poolC false [54, 60] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h55 h57 h67 h69 h74 h77 h82 h83 h85 h89 h101 h110 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s16212 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z7408 u77 77) u82 82),(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R Z1735 u2 2) u50 50),Z3417,(R (R Z6844 u55 55) u119 119)⟩,⟨⟨(R (R Z480 u2 2) u9 9),(R (R (R Z7527 u55 55) u82 82) u119 119),(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,(R Z2130 u97 97),Z3708,(R (R Z6966 u83 83) u118 118)⟩,⟨⟨Z992,(R (R Z7724 u89 89) u118 118),Z992,Z992⟩,(R u113 Z2507 113),Z4194,(R Z7132 u118 118)⟩,⟨Z1374,(R (R Z2971 u50 50) u57 57),Z4711,(R Z7250 u74 74)⟩⟩,⟨⟨⟨Z185,(R (R (R (R Z7440 u55 55) u77 77) u89 89) u119 119),Z185,Z185⟩,Z1808,Z3489,(R Z6884 u74 74)⟩,⟨⟨Z574,(R (R Z7559 u82 82) u118 118),Z574,Z574⟩,(R (R Z2186 u74 74) u108 108),Z3810,Z7019⟩,⟨⟨(R u21 Z1058 21),Z7756,(R u21 Z1058 21),(R u21 Z1058 21)⟩,(R (R Z2626 u83 83) u119 119),Z4315,(R (R Z7168 u55 55) u119 119)⟩,⟨(R u96 Z1458 96),Z3077,Z5636,(R (R (R (R Z7283 u55 55) u74 74) u118 118) u119 119)⟩⟩,⟨⟨⟨Z267,(R Z7468 u77 77),Z267,Z267⟩,Z1860,Z3525,(R (R Z6912 u74 74) u118 118)⟩,⟨⟨(R Z644 u9 9),(R Z7594 u83 83),(R Z644 u9 9),(R Z644 u9 9)⟩,(R u48 Z2254 48),Z3873,(R Z7046 u74 74)⟩,⟨⟨(R u21 Z1159 21),(R Z7788 u118 118),(R u21 Z1159 21),(R u21 Z1159 21)⟩,Z2678,Z4446,(R (R Z7193 u74 74) u77 77)⟩,⟨(R u32 Z1523 32),(R u110 Z3190 110),Z6738,(R Z7306 u77 77)⟩⟩,⟨⟨⟨Z335,(R (R Z7492 u82 82) u83 83),Z335,Z335⟩,Z1977,Z3637,(R (R (R Z6942 u55 55) u77 77) u119 119)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7692 u89 89) u118 118),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u112 (R u110 Z2385 110) 112),Z4043,(R Z7085 u82 82)⟩,⟨⟨(R (R Z1275 u9 9) u17 17),(R (R Z7837 u55 55) u119 119),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,(R Z2759 u50 50),Z4546,(R (R (R Z7216 u74 74) u83 83) u89 89)⟩,⟨(R u96 Z1605 96),Z3324,(R (R (R Z6789 u55 55) u77 77) u119 119),Z7380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7413 u77 77) u83 83),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1752,Z3430,Z6863⟩,⟨⟨Z512,(R Z7533 u82 82),Z512,Z512⟩,(R Z2135 u97 97),Z3756,(R (R Z6987 u89 89) u118 118)⟩,⟨⟨Z1005,(R (R (R Z7729 u55 55) u89 89) u119 119),Z1005,Z1005⟩,(R u113 Z2512 113),Z4218,Z7138⟩,⟨(R (R Z1410 u83 83) u89 89),Z2997,Z4987,(R Z7254 u74 74)⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z7446 u77 77),(R Z192 u67 67),(R Z192 u67 67)⟩,Z1818,Z3496,Z6895⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z7563 u55 55) u82 82) u119 119),(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,Z2204,Z3842,(R (R Z7023 u55 55) u119 119)⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),(R (R Z7763 u55 55) u119 119),(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,Z2647,Z4342,(R (R Z7174 u74 74) u82 82)⟩,⟨(R u21 Z1483 21),Z3105,(R (R Z6305 u77 77) u89 89),(R (R (R Z7288 u55 55) u74 74) u119 119)⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z7473 u77 77),(R Z272 u2 2),(R Z272 u2 2)⟩,(R u101 Z1911 101),Z3560,(R Z6921 u89 89)⟩,⟨⟨(R Z694 u46 46),(R (R (R Z7614 u55 55) u83 83) u119 119),(R Z694 u46 46),(R Z694 u46 46)⟩,Z2307,Z3879,(R Z7050 u74 74)⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),(R Z7818 u118 118),(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,(R u49 (R u21 Z2699 21) 49),Z4462,(R (R (R (R Z7198 u55 55) u74 74) u77 77) u119 119)⟩,⟨(R u32 Z1535 32),(R (R (R Z3261 u111 111) u119 119) u128 128),(R (R Z6751 u74 74) u83 83),(R (R (R Z7316 u55 55) u82 82) u119 119)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z7498 u82 82) u83 83),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R u48 Z2041 48),Z3644,(R (R Z6946 u82 82) u83 83)⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z7698 u89 89),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,(R u112 (R u110 Z2389 110) 112),Z4078,(R (R (R Z7091 u55 55) u82 82) u119 119)⟩,⟨⟨Z1307,(R (R (R Z7845 u55 55) u118 118) u119 119),Z1307,Z1307⟩,(R (R (R Z2892 u104 104) u118 118) u128 128),Z4579,(R (R (R Z7222 u74 74) u83 83) u118 118)⟩,⟨(R u32 Z1642 32),Z3328,(R (R (R Z6802 u55 55) u82 82) u119 119),(R Z7389 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z7419 u55 55) u77 77) u83 83) u119 119),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1761 u97 97),Z3446,(R (R Z6870 u55 55) u119 119)⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z7537 u82 82),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,Z2145,Z3765,(R Z6991 u89 89)⟩,⟨⟨(R u21 Z1044 21),Z7738,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u113 (R Z2521 u97 97) 113),Z4255,Z7155⟩,⟨(R u32 Z1424 32),Z3032,Z5343,(R Z7272 u74 74)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z7450 u77 77),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1822,Z3503,(R (R Z6902 u74 74) u77 77)⟩,⟨⟨Z621,(R (R (R Z7583 u83 83) u89 89) u118 118),Z621,Z621⟩,Z2230,Z3854,(R Z7030 u118 118)⟩,⟨⟨(R u21 Z1101 21),Z7767,(R u21 Z1101 21),(R u21 Z1101 21)⟩,Z2664,Z4362,(R Z7182 u74 74)⟩,⟨Z1489,Z3121,Z6713,(R (R Z7294 u77 77) u83 83)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R (R (R Z7479 u55 55) u77 77) u118 118) u119 119),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u101 (R (R Z1922 u69 69) u97 97) 101),Z3613,(R (R Z6932 u77 77) u82 82)⟩,⟨⟨Z735,(R (R (R (R Z7623 u55 55) u83 83) u118 118) u119 119),Z735,Z735⟩,(R u110 (R u101 Z2326 101) 110),Z3919,(R (R Z7069 u77 77) u83 83)⟩,⟨⟨(R u96 Z1236 96),(R Z7825 u118 118),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2743,Z4515,(R (R (R Z7204 u74 74) u82 82) u89 89)⟩,⟨(R u96 Z1557 96),(R u48 (R u32 Z3284 32) 48),(R Z6758 u74 74),(R Z7344 u89 89)⟩⟩,⟨⟨⟨Z380,(R (R (R Z7517 u82 82) u89 89) u118 118),Z380,Z380⟩,(R (R Z2107 u9 9) u57 57),Z3654,(R Z6952 u82 82)⟩,⟨⟨(R (R Z909 u2 2) u50 50),(R (R Z7713 u89 89) u118 118),(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,(R u48 Z2405 48),Z4126,(R Z7121 u89 89)⟩,⟨⟨Z1327,(R (R Z7851 u55 55) u119 119),Z1327,Z1327⟩,(R u113 Z2930 113),Z4618,(R (R Z7239 u74 74) u89 89)⟩,⟨(R u96 Z1648 96),Z3359,(R Z6832 u89 89),(R (R (R Z7398 u77 77) u82 82) u83 83)⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),(R (R Z7435 u77 77) u89 89),(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,(R (R Z1788 u3 3) u51 51),Z3454,(R (R Z6878 u55 55) u119 119)⟩,⟨⟨Z551,(R (R Z7552 u82 82) u118 118),Z551,Z551⟩,(R u110 Z2167 110),Z3773,(R (R Z7005 u55 55) u119 119)⟩,⟨⟨(R u21 Z1051 21),Z7751,(R u21 Z1051 21),(R u21 Z1051 21)⟩,(R (R Z2574 u82 82) u118 118),Z4275,(R (R (R Z7163 u55 55) u118 118) u119 119)⟩,⟨(R u96 Z1446 96),Z3049,Z5514,(R Z7277 u74 74)⟩⟩,⟨⟨⟨Z249,(R Z7455 u77 77),Z249,Z249⟩,Z1844,Z3519,(R Z6907 u74 74)⟩,⟨⟨Z638,(R Z7590 u83 83),Z638,Z638⟩,(R (R Z2238 u108 108) u111 111),Z3861,(R (R Z7040 u74 74) u83 83)⟩,⟨⟨Z1114,Z7781,Z1114,Z1114⟩,Z2672,Z4426,(R (R (R Z7188 u74 74) u77 77) u82 82)⟩,⟨Z1519,Z3156,Z6721,(R Z7301 u77 77)⟩⟩,⟨⟨⟨Z309,(R (R (R Z7483 u55 55) u77 77) u119 119),Z309,Z309⟩,(R u110 (R u101 Z1955 101) 110),Z3619,(R Z6937 u77 77)⟩,⟨⟨(R (R (R Z772 u77 77) u80 80) u111 111),(R (R (R Z7628 u55 55) u83 83) u119 119),(R (R (R Z772 u77 77) u80 80) u111 111),(R (R (R Z772 u77 77) u80 80) u111 111)⟩,(R u112 (R u110 Z2375 110) 112),Z3990,(R Z7076 u77 77)⟩,⟨⟨(R u96 Z1244 96),Z7830,(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2750,Z4527,(R (R Z7209 u74 74) u82 82)⟩,⟨(R u32 Z1573 32),Z3320,Z6778,(R Z7350 u89 89)⟩⟩,⟨⟨⟨(R (R (R Z455 u74 74) u77 77) u89 89),(R Z7522 u82 82),(R (R (R Z455 u74 74) u77 77) u89 89),(R (R (R Z455 u74 74) u77 77) u89 89)⟩,Z2113,Z3701,(R Z6956 u82 82)⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z7718 u89 89) u118 118),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R u48 (R Z2471 u46 46) 48),Z4154,(R Z7125 u89 89)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z2958,Z4674,(R (R (R (R Z7244 u55 55) u74 74) u89 89) u119 119)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3380,(R Z6836 u89 89),(R (R Z7404 u77 77) u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R Z7409 u77 77) u82 82),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,(R (R Z1736 u2 2) u50 50),Z3418,Z6845⟩,⟨⟨(R (R Z481 u2 2) u9 9),(R Z7528 u82 82),(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,(R Z2131 u97 97),Z3712,(R Z6982 u89 89)⟩,⟨⟨Z993,(R (R Z7726 u89 89) u118 118),Z993,Z993⟩,(R u113 Z2508 113),Z4202,(R (R Z7133 u55 55) u119 119)⟩,⟨Z1375,Z2993,Z4730,(R Z7251 u74 74)⟩⟩,⟨⟨⟨Z186,(R (R Z7441 u77 77) u89 89),Z186,Z186⟩,(R (R Z1814 u67 67) u97 97),Z3491,(R Z6887 u82 82)⟩,⟨⟨Z587,(R (R Z7560 u82 82) u118 118),Z587,Z587⟩,Z2189,Z3813,Z7020⟩,⟨⟨(R u21 Z1062 21),(R (R (R Z7759 u55 55) u118 118) u119 119),(R u21 Z1062 21),(R u21 Z1062 21)⟩,Z2628,Z4318,(R (R Z7169 u55 55) u119 119)⟩,⟨(R u21 Z1477 21),Z3080,Z5772,(R (R Z7284 u74 74) u118 118)⟩⟩,⟨⟨⟨(R Z268 u2 2),(R (R Z7469 u77 77) u118 118),(R Z268 u2 2),(R Z268 u2 2)⟩,(R (R Z1865 u104 104) u108 108),Z3553,(R (R (R Z6913 u55 55) u74 74) u119 119)⟩,⟨⟨Z671,(R Z7595 u83 83),Z671,Z671⟩,(R u48 Z2255 48),Z3874,(R Z7047 u74 74)⟩,⟨⟨(R u21 Z1160 21),(R (R Z7791 u55 55) u119 119),(R u21 Z1160 21),(R u21 Z1160 21)⟩,Z2681,Z4450,(R (R Z7195 u74 74) u77 77)⟩,⟨(R u32 Z1531 32),Z3211,(R (R Z6744 u55 55) u119 119),(R Z7310 u82 82)⟩⟩,⟨⟨⟨Z336,(R (R Z7494 u82 82) u83 83),Z336,Z336⟩,(R u101 Z2016 101),Z3639,(R Z6943 u77 77)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R (R Z7693 u55 55) u89 89) u119 119),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u112 (R u110 Z2386 110) 112),Z4062,(R Z7086 u82 82)⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z7838 u55 55) u119 119),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,Z2840,Z4550,(R (R Z7217 u74 74) u83 83)⟩,⟨(R u96 Z1606 96),Z3325,(R Z6792 u77 77),Z7382⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R Z7414 u77 77) u83 83),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z1755,Z3433,(R (R Z6865 u55 55) u119 119)⟩,⟨⟨Z531,(R (R Z7534 u82 82) u118 118),Z531,Z531⟩,Z2136,Z3758,(R (R (R Z6988 u55 55) u89 89) u119 119)⟩,⟨⟨(R (R Z1036 u82 82) u83 83),(R Z7731 u89 89),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,(R u113 Z2515 113),Z4234,(R (R Z7141 u55 55) u119 119)⟩,⟨(R (R Z1412 u83 83) u89 89),Z2999,Z4989,(R Z7259 u74 74)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z7447 u77 77),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1819,Z3498,(R Z6896 u118 118)⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R (R Z7578 u83 83) u89 89),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,Z2205,Z3847,Z7024⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),(R (R Z7764 u55 55) u119 119),(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,Z2648,Z4346,(R (R Z7175 u74 74) u83 83)⟩,⟨(R u21 Z1484 21),Z3108,(R (R Z6307 u77 77) u89 89),(R (R (R Z7289 u55 55) u74 74) u119 119)⟩⟩,⟨⟨⟨Z288,(R (R Z7474 u77 77) u118 118),Z288,Z288⟩,(R u101 (R Z1918 u97 97) 101),Z3561,Z6922⟩,⟨⟨(R Z695 u46 46),(R Z7615 u83 83),(R Z695 u46 46),(R Z695 u46 46)⟩,Z2314,Z3880,Z7058⟩,⟨⟨(R u32 Z1212 32),(R (R Z7819 u55 55) u119 119),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u113 (R u101 Z2724 101) 113),Z4466,(R (R Z7199 u74 74) u77 77)⟩,⟨(R u96 Z1546 96),(R (R (R Z3262 u111 111) u119 119) u128 128),(R (R Z6753 u74 74) u89 89),(R Z7326 u83 83)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R (R Z7512 u82 82) u89 89),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R u48 Z2044 48),Z3647,(R (R Z6948 u82 82) u89 89)⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z7700 u89 89) u118 118),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,(R u112 (R u110 Z2390 110) 112),Z4094,(R Z7092 u82 82)⟩,⟨⟨Z1315,(R Z7848 u118 118),Z1315,Z1315⟩,(R u113 Z2921 113),Z4594,(R (R (R (R Z7223 u55 55) u74 74) u83 83) u119 119)⟩,⟨(R u96 Z1643 96),Z3333,(R Z6808 u83 83),(R (R Z7393 u55 55) u119 119)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z7420 u77 77) u83 83),Z141,Z141⟩,(R Z1762 u97 97),Z3447,Z6873⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z7547 u82 82) u118 118),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,Z2146,Z3767,Z6994⟩,⟨⟨(R u21 Z1045 21),Z7740,(R u21 Z1045 21),(R u21 Z1045 21)⟩,(R u113 Z2550 113),Z4262,(R Z7158 u118 118)⟩,⟨(R u32 Z1430 32),Z3035,Z5345,(R (R Z7273 u74 74) u118 118)⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),(R Z7451 u77 77),(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,Z1828,Z3505,(R (R Z6903 u74 74) u82 82)⟩,⟨⟨Z622,(R (R (R (R Z7584 u55 55) u83 83) u89 89) u119 119),Z622,Z622⟩,Z2231,Z3857,(R (R Z7032 u55 55) u119 119)⟩,⟨⟨(R u21 Z1102 21),(R Z7777 u118 118),(R u21 Z1102 21),(R u21 Z1102 21)⟩,Z2668,Z4379,(R (R Z7183 u74 74) u118 118)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R Z3131 u57 57),(R Z6714 u74 74),(R (R Z7296 u77 77) u89 89)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z7480 u77 77) u118 118),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u101 (R (R Z1923 u69 69) u97 97) 101),Z3615,(R (R Z6933 u77 77) u83 83)⟩,⟨⟨Z736,(R (R Z7624 u83 83) u118 118),Z736,Z736⟩,(R u110 Z2327 110),Z3923,(R (R Z7071 u77 77) u89 89)⟩,⟨⟨(R u96 Z1238 96),(R (R Z7827 u55 55) u119 119),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2744,Z4518,(R (R Z7205 u74 74) u82 82)⟩,⟨(R u96 Z1559 96),Z3317,(R (R Z6759 u74 74) u118 118),(R Z7347 u89 89)⟩⟩,⟨⟨⟨(R (R Z404 u80 80) u104 104),(R (R (R (R Z7518 u55 55) u82 82) u89 89) u119 119),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,(R (R Z2108 u9 9) u57 57),Z3656,(R Z6953 u82 82)⟩,⟨⟨Z941,(R (R (R Z7714 u55 55) u89 89) u119 119),Z941,Z941⟩,(R u48 Z2408 48),Z4130,(R Z7122 u89 89)⟩,⟨Z1330,(R u113 Z2933 113),Z4654,(R (R Z7241 u74 74) u89 89)⟩,⟨(R u96 Z1649 96),Z3372,(R Z6833 u89 89),(R (R (R Z7400 u77 77) u82 82) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R (R Z7437 u77 77) u89 89),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R (R Z1789 u3 3) u51 51),Z3456,(R (R Z6879 u55 55) u119 119)⟩,⟨⟨Z565,(R (R (R Z7553 u55 55) u82 82) u119 119),Z565,Z565⟩,(R u110 Z2168 110),Z3774,Z7016⟩,⟨⟨(R u21 Z1052 21),Z7753,(R u21 Z1052 21),(R u21 Z1052 21)⟩,(R u113 Z2603 113),Z4286,(R Z7164 u118 118)⟩,⟨(R u96 Z1452 96),Z3052,Z5588,(R (R Z7278 u74 74) u118 118)⟩⟩,⟨⟨⟨Z261,(R (R Z7456 u77 77) u118 118),Z261,Z261⟩,Z1847,Z3521,(R Z6908 u74 74)⟩,⟨⟨(R Z639 u9 9),(R Z7591 u83 83),(R Z639 u9 9),(R Z639 u9 9)⟩,(R (R Z2240 u108 108) u111 111),Z3866,(R (R Z7042 u74 74) u89 89)⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R Z7782 u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,Z2674,Z4430,(R (R (R Z7189 u74 74) u77 77) u83 83)⟩,⟨(R u32 Z1520 32),Z3163,Z6724,(R (R Z7302 u77 77) u118 118)⟩⟩,⟨⟨⟨(R Z323 u3 3),(R (R (R Z7484 u55 55) u77 77) u119 119),(R Z323 u3 3),(R Z323 u3 3)⟩,(R u101 Z1957 101),Z3620,(R Z6939 u77 77)⟩,⟨⟨(R (R (R Z773 u77 77) u80 80) u111 111),(R (R (R Z7629 u55 55) u83 83) u119 119),(R (R (R Z773 u77 77) u80 80) u111 111),(R (R (R Z773 u77 77) u80 80) u111 111)⟩,(R u112 (R u110 Z2376 110) 112),Z3998,(R (R (R Z7078 u55 55) u77 77) u119 119)⟩,⟨⟨(R u96 Z1245 96),Z7831,(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2754,Z4530,(R (R (R Z7210 u74 74) u82 82) u118 118)⟩,⟨(R u32 Z1575 32),Z3321,(R (R Z6782 u77 77) u89 89),(R (R Z7358 u55 55) u119 119)⟩⟩,⟨⟨⟨Z471,(R Z7524 u82 82),Z471,Z471⟩,Z2116,Z3703,(R Z6957 u82 82)⟩,⟨⟨Z989,(R (R (R Z7719 u55 55) u89 89) u119 119),Z989,Z989⟩,(R u49 Z2500 49),Z4162,Z7128⟩,⟨Z1360,Z2965,Z4686,(R (R Z7245 u74 74) u89 89)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3384,Z6841,(R (R Z7405 u77 77) u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7410 u77 77) u82 82),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1737 u2 2) u50 50),Z3424,Z6847⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R Z7529 u82 82),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,(R Z2133 u97 97),Z3716,(R Z6985 u89 89)⟩,⟨⟨Z999,(R (R (R Z7727 u55 55) u89 89) u119 119),Z999,Z999⟩,(R u113 Z2510 113),Z4210,Z7134⟩,⟨Z1376,Z2994,Z4939,(R (R Z7252 u74 74) u118 118)⟩⟩,⟨⟨⟨(R Z190 u67 67),(R (R Z7443 u77 77) u89 89),(R Z190 u67 67),(R Z190 u67 67)⟩,(R (R Z1815 u67 67) u97 97),Z3493,(R Z6890 u89 89)⟩,⟨⟨Z588,(R (R (R Z7561 u55 55) u82 82) u119 119),Z588,Z588⟩,Z2200,Z3823,Z7021⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),(R Z7760 u118 118),(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,Z2645,Z4326,Z7171⟩,⟨Z1478,(R (R Z3101 u108 108) u128 128),(R Z6193 u74 74),(R (R Z7286 u74 74) u118 118)⟩⟩,⟨⟨⟨(R Z269 u2 2),(R (R (R Z7470 u55 55) u77 77) u119 119),(R Z269 u2 2),(R Z269 u2 2)⟩,(R u101 Z1899 101),Z3555,(R Z6914 u74 74)⟩,⟨⟨Z676,(R (R Z7600 u83 83) u118 118),Z676,Z676⟩,(R u48 Z2261 48),Z3875,(R (R Z7048 u74 74) u118 118)⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R Z7792 u55 55) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,(R u49 Z2686 49),Z4454,(R (R Z7196 u74 74) u77 77)⟩,⟨(R u32 Z1533 32),(R Z3235 u55 55),(R (R Z6749 u74 74) u77 77),(R Z7311 u82 82)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R (R (R Z7496 u82 82) u83 83) u118 118),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R (R (R Z2028 u104 104) u111 111) u119 119),Z3641,(R Z6944 u77 77)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7694 u89 89),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u112 (R u110 Z2387 110) 112),Z4070,(R Z7088 u82 82)⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z7839 u55 55) u119 119),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R (R (R (R Z2887 u104 104) u118 118) u119 119) u128 128),Z4551,(R (R Z7220 u74 74) u83 83)⟩,⟨(R u96 Z1607 96),Z3326,(R Z6796 u82 82),(R Z7383 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z7416 u77 77) u83 83),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1759 u97 97),Z3434,Z6868⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R (R (R Z7535 u55 55) u82 82) u119 119),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,Z2140,Z3761,(R Z6989 u89 89)⟩,⟨⟨(R (R Z1038 u82 82) u83 83),(R Z7736 u118 118),(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,(R u113 Z2517 113),Z4246,Z7142⟩,⟨Z1413,(R (R Z3023 u51 51) u57 57),Z5075,(R (R Z7260 u74 74) u118 118)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z7448 u77 77) u118 118),(R u1 Z199 1),(R u1 Z199 1)⟩,Z1820,Z3500,(R (R Z6897 u55 55) u119 119)⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R (R Z7579 u83 83) u89 89),(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,Z2212,Z3848,(R (R (R Z7027 u55 55) u118 118) u119 119)⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),(R (R Z7765 u55 55) u119 119),(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,(R (R Z2651 u50 50) u51 51),Z4350,(R (R Z7177 u74 74) u89 89)⟩,⟨Z1485,Z3109,(R Z6379 u82 82),(R Z7291 u74 74)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R (R Z7475 u55 55) u77 77) u119 119),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u101 (R (R Z1919 u69 69) u97 97) 101),Z3564,(R Z6927 u118 118)⟩,⟨⟨(R Z697 u46 46),(R Z7617 u83 83),(R Z697 u46 46),(R Z697 u46 46)⟩,(R (R Z2316 u37 37) u46 46),Z3881,(R (R Z7064 u55 55) u119 119)⟩,⟨⟨(R u96 Z1229 96),(R (R (R Z7823 u55 55) u118 118) u119 119),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2737,Z4470,(R (R Z7201 u74 74) u77 77)⟩,⟨(R u96 Z1547 96),(R u48 (R u32 Z3274 32) 48),(R Z6754 u74 74),(R (R (R Z7328 u55 55) u83 83) u119 119)⟩⟩,⟨⟨⟨Z353,(R (R Z7513 u82 82) u89 89),Z353,Z353⟩,Z2083,Z3649,(R Z6949 u82 82)⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z7701 u55 55) u89 89) u119 119),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,(R u110 Z2399 110),Z4102,(R (R Z7102 u83 83) u118 118)⟩,⟨⟨Z1316,(R (R Z7849 u55 55) u119 119),Z1316,Z1316⟩,(R u113 Z2924 113),Z4606,(R (R Z7224 u74 74) u83 83)⟩,⟨(R u96 Z1644 96),Z3351,(R (R (R Z6814 u55 55) u83 83) u119 119),(R (R Z7394 u55 55) u119 119)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z7422 u77 77) u83 83),Z161,Z161⟩,(R Z1763 u97 97),Z3451,(R (R (R Z6874 u55 55) u118 118) u119 119)⟩,⟨⟨Z544,(R (R (R Z7548 u55 55) u82 82) u119 119),Z544,Z544⟩,Z2156,Z3769,(R Z6996 u118 118)⟩,⟨⟨(R u21 Z1046 21),(R Z7749 u118 118),(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R u113 Z2551 113),Z4270,(R (R Z7159 u55 55) u119 119)⟩,⟨(R u32 Z1432 32),Z3042,Z5350,(R (R (R Z7274 u55 55) u74 74) u119 119)⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),(R Z7452 u77 77),(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,Z1839,Z3506,(R (R Z6904 u74 74) u83 83)⟩,⟨⟨Z627,(R (R Z7585 u83 83) u89 89),Z627,Z627⟩,Z2235,Z3859,(R (R Z7038 u74 74) u77 77)⟩,⟨⟨(R u21 Z1105 21),(R (R Z7778 u55 55) u119 119),(R u21 Z1105 21),(R u21 Z1105 21)⟩,Z2670,Z4386,(R Z7185 u74 74)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z3152,(R Z6716 u77 77),(R Z7297 u77 77)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z7481 u77 77) u118 118),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1924,Z3616,(R (R Z6935 u77 77) u89 89)⟩,⟨⟨Z747,(R (R Z7626 u83 83) u118 118),Z747,Z747⟩,(R u110 (R u101 Z2329 101) 110),Z3931,(R Z7072 u77 77)⟩,⟨⟨(R u96 Z1241 96),(R (R Z7828 u55 55) u119 119),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2748,Z4519,(R (R Z7206 u74 74) u82 82)⟩,⟨(R u96 Z1560 96),Z3318,(R (R (R Z6760 u55 55) u74 74) u119 119),(R (R Z7348 u89 89) u118 118)⟩⟩,⟨⟨⟨(R (R Z405 u80 80) u104 104),(R (R Z7519 u82 82) u89 89),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,(R (R Z2109 u9 9) u57 57),Z3697,(R (R Z6954 u82 82) u118 118)⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z7715 u89 89),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R u48 Z2410 48),Z4138,(R (R Z7123 u89 89) u118 118)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R u113 Z2936 113),Z4658,(R (R Z7242 u74 74) u89 89)⟩,⟨(R u96 Z1652 96),Z3375,(R (R Z6834 u89 89) u118 118),(R (R Z7401 u77 77) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R (R Z7438 u77 77) u89 89),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,(R (R Z1791 u3 3) u51 51),Z3460,(R (R Z6880 u55 55) u119 119)⟩,⟨⟨Z567,(R (R (R (R Z7557 u55 55) u82 82) u118 118) u119 119),Z567,Z567⟩,Z2170,Z3793,(R Z7017 u118 118)⟩,⟨⟨(R u21 Z1056 21),(R Z7754 u118 118),(R u21 Z1056 21),(R u21 Z1056 21)⟩,(R u113 Z2604 113),Z4299,(R Z7166 u118 118)⟩,⟨(R u96 Z1456 96),Z3054,Z5591,(R (R (R Z7279 u55 55) u74 74) u119 119)⟩⟩,⟨⟨⟨Z262,(R (R (R Z7457 u55 55) u77 77) u119 119),Z262,Z262⟩,Z1848,Z3522,(R Z6910 u74 74)⟩,⟨⟨(R Z640 u9 9),(R (R Z7592 u83 83) u118 118),(R Z640 u9 9),(R Z640 u9 9)⟩,(R u48 Z2243 48),Z3868,(R Z7043 u74 74)⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R Z7783 u55 55) u119 119),(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,Z2675,Z4434,(R (R (R Z7191 u74 74) u77 77) u89 89)⟩,⟨(R u32 Z1521 32),(R Z3181 u46 46),Z6725,(R (R (R Z7303 u55 55) u77 77) u119 119)⟩⟩,⟨⟨⟨(R Z326 u3 3),(R (R (R Z7485 u55 55) u77 77) u119 119),(R Z326 u3 3),(R Z326 u3 3)⟩,(R u110 (R u101 Z1959 101) 110),Z3632,(R Z6940 u77 77)⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u111 111),(R Z7690 u89 89),(R (R (R Z774 u77 77) u80 80) u111 111),(R (R (R Z774 u77 77) u80 80) u111 111)⟩,(R u112 (R u110 Z2377 110) 112),Z4006,(R Z7081 u77 77)⟩,⟨⟨(R u96 Z1247 96),(R (R (R Z7833 u55 55) u118 118) u119 119),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R Z2756 u50 50),Z4534,(R (R (R (R Z7211 u55 55) u74 74) u82 82) u119 119)⟩,⟨(R u32 Z1582 32),Z3322,(R Z6783 u77 77),(R Z7365 u118 118)⟩⟩,⟨⟨⟨Z472,(R Z7525 u82 82),Z472,Z472⟩,Z2122,Z3704,(R Z6958 u82 82)⟩,⟨⟨Z990,(R Z7720 u89 89),Z990,Z990⟩,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z4182,Z7130⟩,⟨Z1371,(R (R Z2968 u50 50) u57 57),Z4702,(R (R Z7246 u74 74) u89 89)⟩,⟨Z1712,Z3385,Z6842,(R (R (R Z7406 u77 77) u82 82) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z7412 u77 77) u83 83) u89 89),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1750,Z3427,Z6849⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R Z7532 u82 82),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,(R Z2134 u97 97),Z3733,(R Z6986 u89 89)⟩,⟨⟨Z1002,(R (R (R Z7728 u55 55) u89 89) u119 119),Z1002,Z1002⟩,(R u113 Z2511 113),Z4211,Z7136⟩,⟨Z1380,Z2996,Z4982,(R (R (R Z7253 u55 55) u74 74) u119 119)⟩⟩,⟨⟨⟨(R Z191 u67 67),(R Z7444 u77 77),(R Z191 u67 67),(R Z191 u67 67)⟩,(R (R Z1817 u67 67) u97 97),Z3495,Z6894⟩,⟨⟨Z591,(R (R (R Z7562 u55 55) u82 82) u119 119),Z591,Z591⟩,Z2203,Z3830,(R Z7022 u118 118)⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),(R Z7761 u118 118),(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,Z2646,Z4334,(R (R Z7173 u74 74) u77 77)⟩,⟨(R u21 Z1480 21),(R (R Z3104 u108 108) u128 128),(R Z6195 u74 74),(R (R (R Z7287 u55 55) u74 74) u119 119)⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z7471 u77 77),(R Z270 u2 2),(R Z270 u2 2)⟩,(R u101 Z1900 101),Z3559,(R Z6917 u77 77)⟩,⟨⟨Z688,(R (R Z7613 u83 83) u118 118),Z688,Z688⟩,Z2295,Z3878,(R (R (R Z7049 u55 55) u74 74) u119 119)⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R Z7793 u55 55) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,(R u49 (R u21 Z2688 21) 49),Z4458,(R (R (R Z7197 u74 74) u77 77) u118 118)⟩,⟨(R u32 Z1534 32),(R (R Z3260 u111 111) u128 128),(R (R Z6750 u74 74) u82 82),(R (R Z7315 u82 82) u118 118)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R (R (R (R Z7497 u55 55) u82 82) u83 83) u119 119),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R u48 Z2039 48),Z3642,(R Z6945 u77 77)⟩,⟨⟨Z894,(R Z7696 u89 89),Z894,Z894⟩,(R u112 (R u110 Z2388 110) 112),Z4071,(R (R Z7090 u82 82) u118 118)⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z7843 u55 55) u118 118) u119 119),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R (R (R (R Z2890 u104 104) u118 118) u119 119) u128 128),Z4575,(R (R Z7221 u74 74) u83 83)⟩,⟨(R u96 Z1608 96),Z3327,(R Z6800 u82 82),(R (R Z7384 u55 55) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R (R Z7418 u77 77) u83 83) u118 118),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1760 u97 97),Z3445,(R Z6869 u118 118)⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R Z7536 u82 82),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,Z2144,Z3763,(R Z6990 u89 89)⟩,⟨⟨(R (R Z1039 u82 82) u83 83),(R (R Z7737 u55 55) u119 119),(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,(R u113 Z2519 113),Z4247,(R (R Z7154 u55 55) u119 119)⟩,⟨(R u32 Z1414 32),Z3031,Z5150,(R Z7262 u74 74)⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),(R (R (R Z7449 u55 55) u77 77) u119 119),(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,Z1821,Z3501,(R Z6901 u74 74)⟩,⟨⟨Z620,(R (R Z7581 u83 83) u89 89),Z620,Z620⟩,Z2229,Z3852,(R Z7028 u118 118)⟩,⟨⟨Z1095,Z7766,Z1095,Z1095⟩,Z2662,Z4354,(R Z7178 u74 74)⟩,⟨(R u21 Z1486 21),Z3115,(R (R Z6699 u55 55) u119 119),(R (R Z7293 u77 77) u82 82)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z7476 u77 77),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u101 (R (R Z1920 u69 69) u97 97) 101),Z3591,Z6929⟩,⟨⟨Z724,(R (R (R Z7619 u55 55) u83 83) u119 119),Z724,Z724⟩,(R (R Z2319 u37 37) u46 46),Z3915,(R (R Z7068 u77 77) u82 82)⟩,⟨⟨(R u96 Z1235 96),(R Z7824 u118 118),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2742,Z4494,(R (R (R Z7202 u74 74) u82 82) u83 83)⟩,⟨(R u96 Z1556 96),(R u48 (R u32 Z3280 32) 48),(R Z6755 u74 74),(R Z7343 u89 89)⟩⟩,⟨⟨⟨Z354,(R (R Z7516 u82 82) u89 89),Z354,Z354⟩,Z2084,Z3651,(R Z6950 u82 82)⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z7712 u89 89),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,(R u48 Z2402 48),Z4122,(R Z7118 u89 89)⟩,⟨⟨Z1317,(R (R Z7850 u55 55) u119 119),Z1317,Z1317⟩,(R u113 Z2927 113),Z4614,(R (R Z7238 u74 74) u89 89)⟩,⟨(R u96 Z1645 96),Z3352,(R Z6829 u89 89),Z7395⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),(R (R Z7434 u77 77) u89 89),(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,Z1765,Z3452,(R Z6875 u118 118)⟩,⟨⟨Z545,(R Z7549 u82 82),Z545,Z545⟩,(R Z2158 u46 46),Z3771,(R (R Z6997 u55 55) u119 119)⟩,⟨⟨(R u21 Z1050 21),(R (R Z7750 u55 55) u119 119),(R u21 Z1050 21),(R u21 Z1050 21)⟩,(R u113 Z2556 113),Z4271,Z7162⟩,⟨(R u96 Z1445 96),Z3046,Z5436,(R Z7275 u74 74)⟩⟩,⟨⟨⟨Z247,(R Z7454 u77 77),Z247,Z247⟩,Z1842,Z3517,(R (R Z6906 u74 74) u89 89)⟩,⟨⟨Z628,(R (R Z7587 u83 83) u89 89),Z628,Z628⟩,(R (R Z2236 u108 108) u111 111),Z3860,(R (R Z7039 u74 74) u82 82)⟩,⟨⟨Z1113,Z7779,Z1113,Z1113⟩,Z2671,Z4422,(R Z7187 u74 74)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z3153,(R Z6720 u89 89),(R Z7298 u77 77)⟩⟩,⟨⟨⟨Z300,(R (R Z7482 u77 77) u118 118),Z300,Z300⟩,Z1943,Z3618,(R Z6936 u77 77)⟩,⟨⟨Z749,(R (R (R Z7627 u55 55) u83 83) u119 119),Z749,Z749⟩,(R u101 Z2338 101),Z3947,(R Z7075 u77 77)⟩,⟨⟨(R u96 Z1242 96),(R (R Z7829 u55 55) u119 119),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2749,Z4526,(R (R Z7208 u74 74) u82 82)⟩,⟨Z1572,Z3319,(R Z6763 u74 74),(R (R (R Z7349 u55 55) u89 89) u119 119)⟩⟩,⟨⟨⟨(R u65 Z447 65),(R (R Z7521 u82 82) u89 89),(R u65 Z447 65),(R u65 Z447 65)⟩,Z2110,Z3699,(R (R (R Z6955 u55 55) u82 82) u119 119)⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z7717 u89 89),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,(R u48 Z2411 48),Z4146,(R (R (R Z7124 u55 55) u89 89) u119 119)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z2946,Z4666,(R (R (R Z7243 u74 74) u89 89) u118 118)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3378,(R (R (R Z6835 u55 55) u89 89) u119 119),(R (R Z7402 u77 77) u82 82)⟩⟩⟩,⟨⟨⟨⟨Z184,(R (R (R Z7439 u77 77) u89 89) u118 118),Z184,Z184⟩,Z1796,Z3488,Z6882⟩,⟨⟨Z573,(R (R Z7558 u82 82) u118 118),Z573,Z573⟩,(R u110 Z2179 110),Z3794,(R (R Z7018 u55 55) u119 119)⟩,⟨⟨(R u21 Z1057 21),(R (R Z7755 u55 55) u119 119),(R u21 Z1057 21),(R u21 Z1057 21)⟩,(R u113 Z2615 113),Z4303,(R (R Z7167 u55 55) u119 119)⟩,⟨(R u96 Z1457 96),Z3075,Z5610,(R Z7280 u74 74)⟩⟩,⟨⟨⟨Z263,(R Z7460 u77 77),Z263,Z263⟩,Z1854,Z3524,(R Z6911 u74 74)⟩,⟨⟨(R Z643 u9 9),(R (R (R Z7593 u55 55) u83 83) u119 119),(R Z643 u9 9),(R Z643 u9 9)⟩,(R u48 Z2253 48),Z3872,(R Z7044 u74 74)⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z7787 u55 55) u118 118) u119 119),(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,Z2677,Z4442,(R (R Z7192 u74 74) u77 77)⟩,⟨(R u32 Z1522 32),(R Z3184 u46 46),(R Z6726 u118 118),(R Z7304 u77 77)⟩⟩,⟨⟨⟨Z334,(R (R Z7491 u82 82) u83 83),Z334,Z334⟩,(R u110 Z1968 110),Z3635,(R (R Z6941 u77 77) u118 118)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7691 u89 89),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u112 (R u110 Z2378 110) 112),Z4014,(R (R Z7082 u82 82) u83 83)⟩,⟨⟨Z1255,(R Z7834 u118 118),Z1255,Z1255⟩,(R Z2757 u50 50),Z4539,(R (R Z7212 u74 74) u82 82)⟩,⟨(R u96 Z1602 96),Z3323,(R Z6787 u77 77),Z7367⟩⟩,⟨⟨⟨Z478,(R (R Z7526 u82 82) u118 118),Z478,Z478⟩,Z2125,Z3706,(R (R Z6960 u83 83) u89 89)⟩,⟨⟨Z991,(R (R (R (R Z7723 u55 55) u89 89) u118 118) u119 119),Z991,Z991⟩,(R u113 Z2506 113),Z4186,Z7131⟩,⟨Z1372,(R (R Z2970 u50 50) u57 57),Z4706,(R (R Z7247 u74 74) u89 89)⟩,⟨Z1723,Z3412,(R Z6843 u118 118),(R (R (R (R Z7407 u55 55) u77 77) u82 82) u119 119)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16212 ok16212)
