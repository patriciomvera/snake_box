import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s34821 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539287) (lf 90117) (lf 90117)) (node (lf 129754184654988) (lf 1144052854756982908) (lf 129754184654988) (lf 129754184654988)) (node (lf 12322848423588720590862) (lf 10335035418) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 66528305913909) (lf 130849265991716) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 43432789811215) (lf 3506559) (lf 43432789811215) (lf 43432789811215)) (node (lf 65424633159703) (lf 6862963500321660567580) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003847) (lf 945863684692525124) (lf 65426781003847) (lf 65426781003847)) (node (lf 13946306041455445753914) (lf 134153572876356) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 117659959279767) (lf 954852741804097566) (lf 117659959279767) (lf 117659959279767)) (node (lf 12684992669) (lf 8043735266125826129950) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 7748515291257270468616) (lf 6241820701) (lf 6241820701)) (lf 3219847)) (node (node (lf 86441664369572614550765582) (lf 837769597188259894) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1468220762757849154) (lf 9372026971011221946454) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1941613) (lf 82465922514966) (lf 1941613) (lf 1941613)) (lf 3309863))) (node (node (node (lf 1188972293469052932) (lf 3309923) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 130853696299150) (lf 9371720687753653223440) (lf 130853696299150) (lf 130853696299150)) (node (lf 7583965261) (lf 134151224066084) (lf 7583965261) (lf 7583965261)) (node (lf 2023543) (lf 1126008766681628708) (lf 2023543) (lf 2023543))) (node (node (lf 927837191354318991) (lf 981874338628845584) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825639449) (lf 7896044218846057807900) (lf 3825639449) (lf 3825639449)) (node (lf 135804116066455) (lf 1108013062487457896) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727732084829) (lf 129757942218856) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 32437673631771) (lf 927833893154439208) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325087) (lf 9371765739143089799212) (lf 12819325087) (lf 12819325087)) (node (lf 6376087631) (lf 9395535884) (lf 6376087631) (lf 6376087631)) (lf 3227913)) (node (node (lf 1319065) (lf 954865386523361338) (lf 1319065) (lf 1319065)) (node (lf 14027366537) (lf 1157502079175065608) (lf 14027366537) (lf 14027366537)) (node (lf 131957301805228) (lf 129752439291926) (lf 131957301805228) (lf 131957301805228)) (lf 3309875))) (node (node (node (lf 1269899) (lf 3178869) (lf 1269899) (lf 1269899)) (node (lf 11879702697) (lf 8043492068447412797464) (lf 11879702697) (lf 11879702697)) (node (lf 1522263958689046594) (lf 13153894433) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 140204310192311) (lf 16778215462) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 114910844559497) (lf 963859940656201752) (lf 114910844559497) (lf 114910844559497)) (node (lf 33539064487963) (lf 6862945487022662680606) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564384921) (lf 675614713312362504) (lf 14564384921) (lf 14564384921)) (node (lf 9445872513900345000124) (lf 1107994367903711282) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 102814874558603) (lf 963864889196724268) (lf 102814874558603) (lf 102814874558603)) (node (lf 1056825) (lf 8043618184630142189620) (lf 1056825) (lf 1056825)) (node (lf 1056857) (lf 9224470992137856385036) (lf 1056857) (lf 1056857)) (lf 3162391)) (node (node (lf 1324083581899038754) (lf 1080976071694614604) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 14631420108) (lf 9395511308) (lf 14631420108) (lf 14631420108)) (node (lf 132507191861423) (lf 8560235088593331830806) (lf 132507191861423) (lf 132507191861423)) (lf 3522881))) (node (node (node (lf 95117487743115) (lf 3187075) (lf 95117487743115) (lf 95117487743115)) (node (lf 64325524299827) (lf 6346391615862070296604) (lf 64325524299827) (lf 64325524299827)) (node (lf 119311307530437) (lf 15972810785) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775456473) (lf 1108019656671526950) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 47830836387863) (lf 963859940924637212) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124077) (lf 8043600158137004769310) (lf 4094124077) (lf 4094124077)) (node (lf 138003542139091) (lf 1044909887320277000) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153061709118619886) (lf 9224471044914414518380) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 10537361549) (lf 963865988708352046) (lf 10537361549) (lf 10537361549)) (node (lf 1450145) (lf 8043735281518988918842) (lf 1450145) (lf 1450145)) (node (lf 1990819) (lf 127552879132686) (lf 1990819) (lf 1990819)) (lf 3440925)) (node (node (lf 89464347826477860678565896) (lf 1135024764781297750) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 15906480325) (lf 1098966829294845966) (lf 15906480325) (lf 15906480325)) (node (lf 132507192107185) (lf 129752707727386) (lf 132507192107185) (lf 132507192107185)) (lf 3539277)))) (node (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 7822104113566684741648) (lf 1433647) (lf 1433647)) (node (lf 16040730831) (lf 1157552657918656538) (lf 16040730831) (lf 16040730831)) (node (lf 139104664576213) (lf 13288128548) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 43433863536651) (lf 117658683621443) (lf 43433863536651) (lf 43433863536651)) (node (lf 104465954168982) (lf 9371720694350722990108) (lf 104465954168982) (lf 104465954168982)) (node (lf 103366625961301253300994070) (lf 1157552660871446598) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204713140411) (lf 127556637229126) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 84628054252200188107210760) (lf 981871586225709086) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228341815) (lf 8855419026968287068190) (lf 4228341815) (lf 4228341815)) (node (lf 14832853205) (lf 639588115316588556) (lf 14832853205) (lf 14832853205)) (lf 3293443)) (node (node (lf 105014031999119) (lf 963870386754863158) (lf 105014031999119) (lf 105014031999119)) (node (lf 14430101703) (lf 9372026973210245202010) (lf 14430101703) (lf 14430101703)) (node (lf 68726792478765) (lf 1044917583901655062) (lf 68726792478765) (lf 68726792478765)) (lf 3375405))) (node (node (node (lf 11342585993) (lf 3309929) (lf 11342585993) (lf 11342585993)) (node (lf 1450033) (lf 9372080975723843518480) (lf 1450033) (lf 1450033)) (node (lf 1712335) (lf 2105382) (lf 1712335) (lf 1712335)) (node (lf 69826975031351) (lf 1108013059601661988) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 26939175854093) (lf 1134996725959720976) (lf 26939175854093) (lf 26939175854093)) (node (lf 8120639513) (lf 9297996768450533867548) (lf 8120639513) (lf 8120639513)) (node (lf 1108004270018969750) (lf 1157560360003092588) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 68727329366109) (lf 137454523727976) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 50031738724379) (lf 1116985077504344104) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325175) (lf 9371873825534146887724) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 882782497342275596) (lf 8523604055) (lf 8523604055)) (lf 3178765)) (node (node (lf 319523) (lf 981886984287633466) (lf 319523) (lf 319523)) (node (lf 15638077577) (lf 9127075848) (lf 15638077577) (lf 15638077577)) (node (lf 69826572574827) (lf 137449020801046) (lf 69826572574827) (lf 69826572574827)) (lf 3359031))) (node (node (node (lf 42334217674763) (lf 3211639) (lf 42334217674763) (lf 42334217674763)) (node (lf 11879686289) (lf 7895963151853741735960) (lf 11879686289) (lf 11879686289)) (node (lf 1089990970954121427) (lf 13288128545) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1144050661371592886) (lf 130849266090022) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 7674638256168252833928) (lf 1144003925751349272) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 67624193450011) (lf 6862963501421172195358) (lf 67624193450011) (lf 67624193450011)) (node (lf 2040025) (lf 8559964864919107715080) (lf 2040025) (lf 2040025)) (node (lf 69827243729007) (lf 1126035154961088562) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 120407194820747) (lf 1116987276527599660) (lf 120407194820747) (lf 120407194820747)) (node (lf 1564861) (lf 9371864823832450269238) (lf 1564861) (lf 1564861)) (node (lf 106390194915959185433296928) (lf 693632410490978318) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3326231)) (node (node (lf 26940786663461) (lf 1144026466477916236) (lf 26940786663461) (lf 26940786663461)) (node (lf 14631420042) (lf 1157560353560641548) (lf 14631420042) (lf 14631420042)) (node (lf 131957436039342) (lf 9076897045045469675542) (lf 131957436039342) (lf 131957436039342)) (lf 3260741))) (node (node (node (lf 112711552835723) (lf 3375485) (lf 112711552835723) (lf 112711552835723)) (node (lf 16443187381) (lf 6862900449926877265948) (lf 16443187381) (lf 16443187381)) (node (lf 134704470319301) (lf 16375881844) (lf 134704470319301) (lf 134704470319301)) (node (lf 9445854497302812229816) (lf 14093533234) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1252047977422454807) (lf 1134996726765027356) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4094074909) (lf 7527109338470707314718) (lf 4094074909) (lf 4094074909)) (node (lf 16846119123) (lf 9127215112) (lf 16846119123) (lf 16846119123)) (lf 2105473)) (node (node (lf 14832607389) (lf 1116988376039227438) (lf 14832607389) (lf 14832607389)) (node (lf 565315) (lf 9298140900131284402234) (lf 565315) (lf 565315)) (node (lf 1621361844068098088) (lf 135249460641806) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3408159)) (node (node (lf 127555698237576) (lf 1117012565295038554) (lf 127555698237576) (lf 127555698237576)) (node (lf 15906480269) (lf 10066599958) (lf 15906480269) (lf 15906480269)) (node (lf 9445818464107209818288) (lf 137449289236506) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3195219)))) (node (node (node (node (lf 4630618117) (lf 3473761) (lf 4630618117) (lf 4630618117)) (node (lf 61026049777679) (lf 8043483056850111528976) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040714439) (lf 2550431777) (lf 16040714439) (lf 16040714439)) (node (lf 139104933028021) (lf 15972810788) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 87420906365067) (lf 756694357259911184) (lf 87420906365067) (lf 87420906365067)) (node (lf 1107989974287310998) (lf 6862999529118679597084) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135804250415315) (lf 1157552661676752978) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204578660539) (lf 135253218738246) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 14563877015) (lf 1134996726899245086) (lf 14563877015) (lf 14563877015)) (node (lf 4228309039) (lf 9372026940224896368670) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 8707502790911056789516) (lf 14832804045) (lf 14832804045)) (lf 3416479)) (node (node (lf 855771900802154638) (lf 1135007172595253302) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 15637995717) (lf 9372081032898448162936) (lf 15637995717) (lf 15637995717)) (node (lf 62129722466349) (lf 945838390623125526) (lf 62129722466349) (lf 62129722466349)) (lf 3522861))) (node (node (node (lf 1006739467) (lf 3285391) (lf 1006739467) (lf 1006739467)) (node (lf 7583703087) (lf 9150287705672744402968) (lf 7583703087) (lf 7583703087)) (node (lf 16174948557) (lf 141303082745894) (lf 16174948557) (lf 16174948557)) (node (lf 136905775538391) (lf 13153894438) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 44533509398537) (lf 756694357796782104) (lf 44533509398537) (lf 44533509398537)) (node (lf 16711622839) (lf 8043735265026314502172) (lf 16711622839) (lf 16711622839)) (node (lf 8120901719) (lf 1126035157578367094) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672658288700) (lf 137454792163436) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 50031738707979) (lf 783720897659125804) (lf 50031738707979) (lf 50031738707979)) (node (lf 516157) (lf 7896026214343152943150) (lf 516157) (lf 516157)) (node (lf 8523603999) (lf 115458116829196) (lf 8523603999) (lf 8523603999)) (lf 3211535)) (node (node (lf 29139809902597) (lf 1116994973108994106) (lf 29139809902597) (lf 29139809902597)) (node (lf 1044949476048404616) (lf 1157552656710696968) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 62129856700463) (lf 1098960780235522070) (lf 62129856700463) (lf 62129856700463)) (lf 3473723))) (node (node (node (lf 42334217707533) (lf 3342711) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174686353) (lf 9150404799263056248856) (lf 16174686353) (lf 16174686353)) (node (lf 133055538446547) (lf 14094180434) (lf 133055538446547) (lf 133055538446547)) (node (lf 66528440393817) (lf 945864778902454310) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 14295670941) (lf 774708756574732316) (lf 14295670941) (lf 14295670941)) (node (lf 104466222637210) (lf 6715398556030482104350) (lf 104466222637210) (lf 104466222637210)) (node (lf 51133398278171) (lf 74769341120520) (lf 51133398278171) (lf 51133398278171)) (node (lf 115457138711704186634747966) (lf 9076689904751377694788) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 981886983818403978) (lf 1144008871808360492) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 2105535) (lf 9150548930943806783542) (lf 2105535) (lf 2105535)) (node (lf 1810593) (lf 78068681326606) (lf 1810593) (lf 1810593)) (lf 3473689)) (node (node (lf 26940786663433) (lf 963886879429279828) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928551661581) (lf 9530515470) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856946281) (lf 10335076378) (lf 62129856946281) (lf 62129856946281)) (lf 3211591))) (node (node (node (lf 112711552966797) (lf 3473789) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339772796967) (lf 7895918118056491204636) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564368581) (lf 16509837430) (lf 14564368581) (lf 14564368581)) (node (lf 69827377979499) (lf 16375513138) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 100615985504407) (lf 783715955963707422) (lf 100615985504407) (lf 100615985504407)) (node (lf 8389107741) (lf 8043618172535514284062) (lf 8389107741) (lf 8389107741)) (node (lf 1126020867820241050) (lf 127552476479496) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 1056881)) (node (node (lf 34636696870935) (lf 819754099167117364) (lf 34636696870935) (lf 34636696870935)) (node (lf 1459212463857246274) (lf 9372080998813587701818) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 136905372803241) (lf 9076680867865308987406) (lf 136905372803241) (lf 136905372803241)) (lf 3178789)) (node (node (lf 26941055082509) (lf 1117024659922944112) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 1157552657650221078) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846332147) (lf 1107970178647736346) (lf 16846332147) (lf 16846332147)) (lf 3342675)))) (node (node (node (node (lf 22541666230281) (lf 3162467) (lf 22541666230281) (lf 22541666230281)) (node (lf 131403519221903) (lf 6715326490739862650896) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071971074416623758) (lf 1056804) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1135043461982863540) (lf 127550328553508) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 113811198828687) (lf 837759150552727568) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825655849) (lf 9371765730346996776988) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415255) (lf 1126015366369067090) (lf 135804250415255) (lf 135804250415255)) (node (lf 1135045111048782010) (lf 130855977467986) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 14564139161) (lf 783718705078321192) (lf 14564139161) (lf 14564139161)) (node (lf 8523341871) (lf 8043618178033072422952) (lf 8523341871) (lf 8523341871)) (node (lf 14832738461) (lf 693631310979350540) (lf 14832738461) (lf 14832738461)) (lf 3547567)) (node (node (lf 270361) (lf 1144014369366499382) (lf 270361) (lf 270361)) (node (lf 15638143175) (lf 141302814277665) (lf 15638143175) (lf 15638143175)) (node (lf 132507057627309) (lf 107762206408726) (lf 132507057627309) (lf 132507057627309)) (lf 3162419))) (node (node (node (lf 10403029131) (lf 3457393) (lf 10403029131) (lf 10403029131)) (node (lf 3288670225) (lf 6420178589958019465240) (lf 3288670225) (lf 3288670225)) (node (lf 16174948497) (lf 409633) (lf 16174948497) (lf 16174948497)) (node (lf 136905775308983) (lf 15838576678) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 82209907429036952849055752) (lf 819744752580083736) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416524441) (lf 9298140883638609985564) (lf 12416524441) (lf 12416524441)) (node (lf 8120901657) (lf 7231754255613330292744) (lf 8120901657) (lf 8120901657)) (node (lf 139105067245789) (lf 135256305746036) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10404369013426501148682) (lf 918828892922937388) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1056831) (lf 9298086850338686091310) (lf 1056831) (lf 1056831)) (node (lf 778273) (lf 134149814779916) (lf 778273) (lf 778273)) (lf 3440913)) (node (node (lf 10773132748219717271556) (lf 1144016570873266234) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14698537165) (lf 1125988426656464904) (lf 14698537165) (lf 14698537165)) (node (lf 69826438094895) (lf 9002893895968383074326) (lf 69826438094895) (lf 69826438094895)) (lf 3408193))) (node (node (node (lf 81000833945388945089052676) (lf 3449251) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1378133375436873762) (lf 9371909843336049639448) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 64327135158341) (lf 17248878696) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955258445145505848) (lf 1126015363751493670) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14228553880) (lf 837755297094647836) (lf 14228553880) (lf 14228553880)) (node (lf 137451571470490) (lf 6862999530218191224862) (lf 137451571470490) (lf 137451571470490)) (node (lf 67626072694811) (lf 1107960283042971656) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204578889967) (lf 9002956971651933814852) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 51129237069837) (lf 837765192699297838) (lf 51129237069837) (lf 51129237069837)) (node (lf 2105533) (lf 9372062982216054931510) (lf 2105533) (lf 2105533)) (node (lf 2105553) (lf 9529868302) (lf 2105553) (lf 2105553)) (lf 3277083)) (node (node (lf 57727112241161) (lf 1144030864524427348) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027432133) (lf 1157552657113350158) (lf 14027432133) (lf 14027432133)) (node (lf 111225898279995991998988336) (lf 107762474844186) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3342663))) (node (node (node (lf 918828892453707914) (lf 3383707) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 34638307680279) (lf 9297870667660967264284) (lf 34638307680279) (lf 34638307680279)) (node (lf 16443416773) (lf 17249026170) (lf 16443416773) (lf 16443416773)) (node (lf 69827243630651) (lf 115461874925636) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 100066162573463) (lf 837759151492251678) (lf 100066162573463) (lf 100066162573463)) (node (lf 16980091067) (lf 9371783745845017919518) (lf 16980091067) (lf 16980091067)) (node (lf 8389369947) (lf 135249057988616) (lf 8389369947) (lf 8389369947)) (lf 2105585)) (node (node (lf 52231030431771) (lf 963869287243235380) (lf 52231030431771) (lf 52231030431771)) (node (lf 11953868503918561476612) (lf 9372026966613175435342) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7449976939) (lf 84672461881366) (lf 7449976939) (lf 7449976939)) (lf 3326245)) (node (node (lf 11068532865974057410572) (lf 1144046257687216240) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 52232104501263) (lf 1098966829831716886) (lf 52232104501263) (lf 52232104501263)) (node (lf 16846315731) (lf 311332) (lf 16846315731) (lf 16846315731)) (lf 3359063))))) (node (node (node (node (node (lf 1161964990027087876) (lf 3359067) (lf 1161964990027087876) (lf 1161964990027087876)) (node (lf 1062952877965025420) (lf 1144052852273938499) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 12322920488879407095822) (lf 10805788698) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 68727329169461) (lf 135247849373732) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 43433863553039) (lf 3539327) (lf 43433863553039) (lf 43433863553039)) (node (lf 93696104730989123407855638) (lf 7527046286976412385308) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 47834326425623) (lf 1157554859760517188) (lf 47834326425623) (lf 47834326425623)) (node (lf 13946297033705294348346) (lf 135253084520516) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1253401) (lf 954849988058832926) (lf 1253401) (lf 1253401)) (node (lf 16980091053) (lf 8043744273325080887326) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 9224317867551502254088) (lf 8389369933) (lf 8389369933)) (lf 3227907)) (node (node (lf 87421577519247) (lf 918834390481076278) (lf 87421577519247) (lf 87421577519247)) (node (lf 179225630400578) (lf 9298276023513268551766) (lf 179225630400578) (lf 179225630400578)) (node (lf 68727060930667) (lf 10066624534) (lf 68727060930667) (lf 68727060930667)) (lf 3326247))) (node (node (node (lf 1188972293469110281) (lf 3342691) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 1071961176731410574) (lf 9371765723749927010320) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5436448785) (lf 311329) (lf 5436448785) (lf 5436448785)) (node (lf 69827109511255) (lf 1108000964973576228) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 927837191354310794) (lf 1080953530431176720) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8120639541) (lf 8043618171436002656284) (lf 8120639541) (lf 8120639541)) (node (lf 1108004270019068102) (lf 1126027460996972648) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 68727732084797) (lf 130857453863016) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 50029859676187) (lf 963862690173468712) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325179) (lf 7527109346167288709164) (lf 17114325179) (lf 17114325179)) (node (lf 8523604059) (lf 882782497342259212) (lf 8523604059) (lf 8523604059)) (lf 3260681)) (node (node (lf 1319057) (lf 954865381221621818) (lf 1319057) (lf 1319057)) (node (lf 15638143173) (lf 74769206878216) (lf 15638143173) (lf 15638143173)) (node (lf 1135039063399170220) (lf 130851950936086) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3326259))) (node (node (node (lf 1155085) (lf 3277173) (lf 1155085) (lf 1155085)) (node (lf 11879702673) (lf 8855148807692109463576) (lf 11879702673) (lf 11879702673)) (node (lf 1522266157712302146) (lf 13154656324) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 1144050661371822294) (lf 107756703334438) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 7674566190327676371080) (lf 981874339165716504) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 67624059232283) (lf 7895963155152276619294) (lf 67624059232283) (lf 67624059232283)) (node (lf 1777877) (lf 675614713446580232) (lf 1777877) (lf 1777877)) (node (lf 9445872513899808129212) (lf 1108000964973576242) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 120407060603019) (lf 981879287706239020) (lf 120407060603019) (lf 120407060603019)) (node (lf 401441) (lf 9372026952319524274228) (lf 401441) (lf 401441)) (node (lf 729121) (lf 675618011981463566) (lf 729121) (lf 729121)) (lf 3211543)) (node (node (lf 1324087979945549858) (lf 1080976068271767619) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 119860593524874) (lf 10805673996) (lf 119860593524874) (lf 119860593524874)) (node (lf 140203773255855) (lf 9076743922658138800150) (lf 140203773255855) (lf 140203773255855)) (lf 3547567))) (node (node (node (lf 112709673787531) (lf 3219847) (lf 112709673787531) (lf 112709673787531)) (node (lf 64324987412517) (lf 6420178592157042720796) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564368595) (lf 15973228654) (lf 14564368595) (lf 14564368595)) (node (lf 136905641238745) (lf 1126035154961088550) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 47832447000599) (lf 981874339434151964) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124061) (lf 8855256897381701435422) (lf 4094124061) (lf 4094124061)) (node (lf 121510733439131) (lf 1071931485487153160) (lf 121510733439131) (lf 121510733439131)) (lf 1153061709118619838)) (node (node (lf 14832345243) (lf 981880387217866798) (lf 14832345243) (lf 14832345243)) (node (lf 2105521) (lf 8043744288718243676218) (lf 2105521) (lf 2105521)) (node (lf 1982626) (lf 129751902421006) (lf 1982626) (lf 1982626)) (lf 3473693)) (node (node (lf 101166882300040) (lf 1135024762163740739) (lf 101166882300040) (lf 101166882300040)) (node (lf 13758931085) (lf 1157559254183215118) (lf 13758931085) (lf 13758931085)) (node (lf 132507191877809) (lf 130852219371546) (lf 132507191877809) (lf 132507191877809)) (lf 3359055)))) (node (node (node (node (lf 2483101701) (lf 3375457) (lf 2483101701) (lf 2483101701)) (node (lf 26941189316623) (lf 9150269686876188377104) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027448463) (lf 1157554856941944858) (lf 14027448463) (lf 14027448463)) (node (lf 139104664576181) (lf 14093533220) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 43433863667727) (lf 734170311808974864) (lf 43433863667727) (lf 43433863667727)) (node (lf 135252682408119) (lf 6715398554930970476572) (lf 135252682408119) (lf 135252682408119)) (node (lf 103367511432038939215151126) (lf 1062958374515998790) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139105067229403) (lf 129755660517446) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 10330573028833030774792) (lf 1080953531370700830) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4228341807) (lf 9150566932148176764958) (lf 4228341807) (lf 4228341807)) (node (lf 14832853197) (lf 639588115450806284) (lf 14832853197) (lf 14832853197)) (lf 3318163)) (node (node (lf 720663361889681550) (lf 981884785264377910) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 14362984647) (lf 9372081016405773746266) (lf 14362984647) (lf 14362984647)) (node (lf 59930564993069) (lf 1107967979624366102) (lf 59930564993069) (lf 59930564993069)) (lf 3391789))) (node (node (node (lf 11342651529) (lf 3342697) (lf 11342651529) (lf 11342651529)) (node (lf 3288719405) (lf 5829873772398985314328) (lf 3288719405) (lf 3288719405)) (node (lf 16174948559) (lf 127550328455201) (lf 16174948559) (lf 16174948559)) (node (lf 1684412239320891446) (lf 1126034055449444388) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 44531361898509) (lf 1144003925214478352) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416639157) (lf 9371783744745506291740) (lf 12416639157) (lf 12416639157)) (node (lf 1108003719927611542) (lf 1126029660020228204) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 68727329366077) (lf 130857722298476) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 32437673615371) (lf 1134999476013858856) (lf 32437673615371) (lf 32437673615371)) (node (lf 12819226783) (lf 9371927868729675431980) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 9395650572) (lf 6376054815) (lf 6376054815)) (lf 3244301)) (node (node (lf 417827) (lf 981886979388497978) (lf 417827) (lf 417827)) (node (lf 15638143113) (lf 1157532865501102088) (lf 15638143113) (lf 15638143113)) (node (lf 62129856929839) (lf 882787994900512790) (lf 62129856929839) (lf 62129856929839)) (lf 3359035))) (node (node (node (lf 24740152582149) (lf 3252619) (lf 24740152582149) (lf 24740152582149)) (node (lf 16174686381) (lf 7895990173451506008088) (lf 16174686381) (lf 16174686381)) (node (lf 119861130461395) (lf 13288874054) (lf 119861130461395) (lf 119861130461395)) (node (lf 1144050111280234678) (lf 134148203626534) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 12147990681) (lf 734173611149213724) (lf 12147990681) (lf 12147990681)) (node (lf 67623924949019) (lf 7527046288075924013086) (lf 67623924949019) (lf 67623924949019)) (node (lf 1777817) (lf 9076473698983914684424) (lf 1777817) (lf 1777817)) (node (lf 69827243663423) (lf 7748524331441874059332) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 837756402579759242) (lf 1135001675037114412) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1564857) (lf 9371873831031705026614) (lf 1564857) (lf 1564857)) (node (lf 1810649) (lf 84671925010446) (lf 1810649) (lf 1810649)) (lf 3375385)) (node (node (lf 31338833174565) (lf 981897979403911246) (lf 31338833174565) (lf 31338833174565)) (node (lf 1679437) (lf 1157509776159227918) (lf 1679437) (lf 1679437)) (node (lf 1144046262788145326) (lf 9224480004834669281302) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3293509))) (node (node (node (lf 95118293082253) (lf 3391869) (lf 95118293082253) (lf 95118293082253)) (node (lf 16443220149) (lf 7526983236581629083676) (lf 16443220149) (lf 16443220149)) (node (lf 14295916741) (lf 17248977012) (lf 14295916741) (lf 14295916741)) (node (lf 9445854497302006923448) (lf 15570108466) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10256777044239291973655) (lf 1144003926019784732) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 8389107765) (lf 7600896314765679738910) (lf 8389107765) (lf 8389107765)) (node (lf 14698569883) (lf 107761266884616) (lf 14698569883) (lf 14698569883)) (lf 1056895)) (node (node (lf 8117414157133615939724) (lf 1135002771931029550) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 581699) (lf 9371927876426256826426) (lf 581699) (lf 581699)) (node (lf 197919610052648) (lf 137448483930126) (lf 197919610052648) (lf 197919610052648)) (lf 3440927)) (node (node (lf 1044936280432255112) (lf 1135026963804553306) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 130306155323533) (lf 10805755926) (lf 130306155323533) (lf 130306155323533)) (node (lf 9445818464106941382832) (lf 891797393312727066) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3227987)))) (node (node (node (node (lf 4630814725) (lf 3490145) (lf 4630814725) (lf 4630814725)) (node (lf 61027123585039) (lf 9371648630159615164432) (lf 61027123585039) (lf 61027123585039)) (node (lf 13893165199) (lf 10804838436) (lf 13893165199) (lf 13893165199)) (node (lf 136905641074869) (lf 16375513124) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 96217938927759) (lf 774708755769425936) (lf 96217938927759) (lf 96217938927759)) (node (lf 135252682399894) (lf 8043591149838238384156) (lf 135252682399894) (lf 135252682399894)) (node (lf 119311441748119) (lf 1157554860700041298) (lf 119311441748119) (lf 119311441748119)) (node (lf 1144052860663513306) (lf 137452242026566) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 119307280507017) (lf 1134993975838007326) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228309023) (lf 9372080983420424912926) (lf 4228309023) (lf 4228309023)) (node (lf 16980353237) (lf 9002650696090946486284) (lf 16980353237) (lf 16980353237)) (lf 3449251)) (node (node (lf 1318945) (lf 1135007169977540662) (lf 1318945) (lf 1318945)) (node (lf 13356277897) (lf 88520082333708) (lf 13356277897) (lf 13356277897)) (node (lf 68726792233005) (lf 1044917583901671446) (lf 68726792233005) (lf 68726792233005)) (lf 3359023))) (node (node (node (lf 1812045835) (lf 3375473) (lf 1812045835) (lf 1812045835)) (node (lf 3288703017) (lf 9297861658262689251352) (lf 3288703017) (lf 3288703017)) (node (lf 14027432081) (lf 130852689133606) (lf 14027432081) (lf 14027432081)) (node (lf 136905775538359) (lf 13288128550) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 82208726765350394861289480) (lf 774708756306296856) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12416622761) (lf 8043744272225569259548) (lf 12416622761) (lf 12416622761)) (node (lf 5973401625) (lf 630578717038575624) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672121417788) (lf 134156391448686) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10404224882845128286218) (lf 810742501865848876) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 516153) (lf 8043618181331607306286) (lf 516153) (lf 516153)) (node (lf 778333) (lf 127552744914956) (lf 778333) (lf 778333)) (lf 3244303)) (node (node (lf 88253503491431971867082756) (lf 1116994970222878778) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1044953874094915720) (lf 1157554855733985288) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 69826438324303) (lf 1107967979624480790) (lf 69826438324303) (lf 69826438324303)) (lf 3506491))) (node (node (node (lf 24740957888517) (lf 3375481) (lf 24740957888517) (lf 24740957888517)) (node (lf 32439284441139) (lf 9371765728147973521432) (lf 32439284441139) (lf 32439284441139)) (node (lf 1744981) (lf 17248698450) (lf 1744981) (lf 1744981)) (node (lf 66528440393785) (lf 1098987168514752550) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12080873624) (lf 783715955829489692) (lf 12080873624) (lf 12080873624)) (node (lf 137451705696443) (lf 6862972508620426952734) (lf 137451705696443) (lf 137451705696443)) (node (lf 67626206978075) (lf 9127100424) (lf 67626206978075) (lf 67626206978075)) (node (lf 115457138711704186634616894) (lf 9224263857341322543172) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 981886983952621706) (lf 810743601377476654) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1548473) (lf 9371909859828724056118) (lf 1548473) (lf 1548473)) (node (lf 1777873) (lf 882783596853903374) (lf 1777873) (lf 1777873)) (lf 3490073)) (node (node (lf 57727649128487) (lf 981901277938794580) (lf 57727649128487) (lf 57727649128487)) (node (lf 12249124504285802504260) (lf 17248141326) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 62129856913457) (lf 84665751093274) (lf 62129856913457) (lf 62129856913457)) (lf 3227975))) (node (node (node (lf 774704907479523466) (lf 3506557) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 31339772796951) (lf 8043492070646436053020) (lf 31339772796951) (lf 31339772796951)) (node (lf 16443449557) (lf 17248993398) (lf 16443449557) (lf 16443449557)) (node (lf 69827377979483) (lf 16509747250) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 118208171548823) (lf 810737553727979550) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685107381) (lf 8855274911780210950174) (lf 12685107381) (lf 12685107381)) (node (lf 1810525) (lf 129751499767816) (lf 1810525) (lf 1810525)) (lf 2105599)) (node (node (lf 52228882915351) (lf 837768497676632116) (lf 52228882915351) (lf 52228882915351)) (node (lf 11953868503918561476612) (lf 9372026965513663807564) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16175145129) (lf 9076689875064563744782) (lf 16175145129) (lf 16175145129)) (lf 3195173)) (node (node (lf 59926672416805) (lf 1135039058432458864) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306960629901) (lf 1062938032812687382) (lf 130306960629901) (lf 130306960629901)) (node (lf 16443662547) (lf 7748515301152875118618) (lf 16443662547) (lf 16443662547)) (lf 3391829)))) (node (node (node (node (lf 9740061028098951421956) (lf 3195235) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 131404458745999) (lf 6862900443329807499280) (lf 131404458745999) (lf 131404458745999)) (node (lf 1712209) (lf 2105380) (lf 1712209) (lf 1712209)) (node (lf 1117027414004367540) (lf 135247849472036) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 783713206245908618) (lf 918823943845543952) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3825655833) (lf 7527109337371195686940) (lf 3825655833) (lf 3825655833)) (node (lf 135804116164807) (lf 1157554862176436328) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144052310303523002) (lf 134154512400466) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 7969822190145161576584) (lf 810740302842593320) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8523341855) (lf 9372026945722454507560) (lf 8523341855) (lf 8523341855)) (node (lf 16980353181) (lf 84671790792716) (lf 16980353181) (lf 16980353181)) (lf 3383707)) (node (node (lf 270353) (lf 918836589504331834) (lf 270353) (lf 270353)) (node (lf 14564253833) (lf 141303082745889) (lf 14564253833) (lf 14564253833)) (node (lf 139104127393965) (lf 108861718052886) (lf 139104127393965) (lf 139104127393965)) (lf 3195187))) (node (node (node (lf 1155211) (lf 3482023) (lf 1155211) (lf 1155211)) (node (lf 7583703081) (lf 6641539518842936737816) (lf 7583703081) (lf 7583703081)) (node (lf 1728595) (lf 1318962) (lf 1728595) (lf 1728595)) (node (lf 140204310421719) (lf 15972810790) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 79724190736521) (lf 837759151089598488) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622825) (lf 9371927859933582409756) (lf 16711622825) (lf 16711622825)) (node (lf 14564384981) (lf 7748263089678137262088) (lf 14564384981) (lf 14564384981)) (node (lf 139105067245757) (lf 137455329034356) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 87421711769739) (lf 918828887084392492) (lf 87421711769739) (lf 87421711769739)) (node (lf 499769) (lf 9298239972726016966702) (lf 499769) (lf 499769)) (node (lf 761945) (lf 135249326424076) (lf 761945) (lf 761945)) (lf 3457297)) (node (node (lf 10773132750418740527108) (lf 1144016568389754938) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13893214347) (lf 1157503178955145228) (lf 13893214347) (lf 13893214347)) (node (lf 13503521126143666798638) (lf 9076680872263355498518) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3440961))) (node (node (node (lf 81000834017446539126980612) (lf 3473785) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1482805) (lf 9372026936926361485336) (lf 1482805) (lf 1482805)) (node (lf 12544200349672429731908) (lf 15838576673) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 113643749955257345633878072) (lf 1071984262045827110) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14228553884) (lf 918823944650850332) (lf 14228553884) (lf 14228553884)) (node (lf 137451705688218) (lf 8043591150937750011934) (lf 137451705688218) (lf 137451705688218)) (node (lf 12765696389844770185298) (lf 9127116808) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 140204578889919) (lf 9076743947946906239044) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 10478164998020239958042) (lf 918829986596020270) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1515697) (lf 9372080996614564446262) (lf 1515697) (lf 1515697)) (node (lf 1712289) (lf 107761669537806) (lf 1712289) (lf 1712289)) (lf 3293467)) (node (node (lf 57727112224777) (lf 981902377450422358) (lf 57727112224777) (lf 57727112224777)) (node (lf 15906513101) (lf 1062938032275816462) (lf 15906513101) (lf 15906513101)) (node (lf 111225898279995991730552880) (lf 108861986488346) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3391821))) (node (node (node (lf 918828892453732493) (lf 3408255) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 30239992635415) (lf 9371657643955939688476) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002018649834406084) (lf 141303082745906) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69827243499579) (lf 127556503011396) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 117658348617879) (lf 837756396606275614) (lf 117658348617879) (lf 117658348617879)) (node (lf 12685058221) (lf 8043699237328807100446) (lf 12685058221) (lf 12685058221)) (node (lf 6241869853) (lf 137448081276936) (lf 6241869853) (lf 6241869853)) (lf 3162371)) (node (node (lf 86441664234464075638292494) (lf 981883685752750132) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 14295867589) (lf 9372081009808703979598) (lf 14295867589) (lf 14295867589)) (node (lf 8255283307) (lf 693636809342795798) (lf 8255283307) (lf 8255283307)) (lf 3162407)) (node (node (lf 130304007577741) (lf 1135043456478969976) (lf 130304007577741) (lf 130304007577741)) (node (lf 61028197523471) (lf 1157559254720086038) (lf 61028197523471) (lf 61028197523471)) (node (lf 2007157) (lf 3355754532) (lf 2007157) (lf 2007157)) (lf 3408215))))) (node (node (node (node (node (lf 1335435) (lf 3391835) (lf 1335435) (lf 1335435)) (node (lf 129754989961356) (lf 5756068777307456864272) (lf 129754989961356) (lf 129754989961356)) (node (lf 100949364644900102929432590) (lf 17248239642) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1675405039931916340) (lf 409636) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 25840603750411) (lf 94568939282476) (lf 25840603750411) (lf 25840603750411)) (node (lf 135802102669463) (lf 8043555121041219354652) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426781003799) (lf 1126007669787672644) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204713140467) (lf 137452107808836) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 10330428900450345598984) (lf 963859941058854942) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16980091037) (lf 8855401012569777553438) (lf 16980091037) (lf 16980091037)) (node (lf 6241755165) (lf 8781695088973470040072) (lf 6241755165) (lf 6241755165)) (lf 3252619)) (node (node (lf 105014032031895) (lf 927841589735833654) (lf 105014032031895) (lf 105014032031895)) (node (lf 179226167271490) (lf 9372081014206750490710) (lf 179226167271490) (lf 179226167271490)) (node (lf 62129722712141) (lf 891795194289356822) (lf 62129722712141) (lf 62129722712141)) (lf 3408169))) (node (node (node (lf 92919001391241) (lf 3178857) (lf 92919001391241) (lf 92919001391241)) (node (lf 1071961176731410574) (lf 8043618164838932889616) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7583965201) (lf 1318950) (lf 7583965201) (lf 7583965201)) (node (lf 69827109511223) (lf 1126015363751493668) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1187857) (lf 1116982327450206224) (lf 1187857) (lf 1187857)) (node (lf 3825541145) (lf 8855274910680699322396) (lf 3825541145) (lf 3825541145)) (node (lf 972895731106496662) (lf 1157559260491448428) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 68727732019293) (lf 134155988795496) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 32437539397643) (lf 981877088682983464) (lf 32437539397643) (lf 32437539397643)) (node (lf 12819292335) (lf 8043618180232095678508) (lf 12819292335) (lf 12819292335)) (node (lf 6376087583) (lf 945832893064970252) (lf 6376087583) (lf 6376087583)) (lf 3293449)) (node (node (lf 1335331) (lf 963872585778118714) (lf 1335331) (lf 1335331)) (node (lf 14564237449) (lf 74769341095944) (lf 14564237449) (lf 14564237449)) (node (lf 138554371571884) (lf 134150485868566) (lf 138554371571884) (lf 138554371571884)) (lf 3391797))) (node (node (node (lf 42332338626571) (lf 3309941) (lf 42332338626571) (lf 42332338626571)) (node (lf 16174686383) (lf 9297870665461944008728) (lf 16174686383) (lf 16174686383)) (node (lf 1522266157846519874) (lf 13154394180) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1144050661371822262) (lf 108856349179942) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 7674638256168252850316) (lf 1080953530968047640) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638576115739) (lf 8043537107742221467678) (lf 34638576115739) (lf 34638576115739)) (node (lf 16711885013) (lf 675614714251886600) (lf 16711885013) (lf 16711885013)) (node (lf 9445872510601273245884) (lf 1108013059601662002) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 120409073885339) (lf 1080958479508570156) (lf 120409073885339) (lf 120409073885339)) (node (lf 1056817) (lf 8043618185729653817398) (lf 1056817) (lf 1056817)) (node (lf 1056849) (lf 82472901722126) (lf 1056849) (lf 1056849)) (lf 3277079)) (node (node (lf 1324087980348203042) (lf 1135019267223158860) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 13826097290) (lf 1157554856002420748) (lf 13826097290) (lf 13826097290)) (node (lf 139654084813006) (lf 9076843001849941131286) (lf 139654084813006) (lf 139654084813006)) (lf 3178821))) (node (node (node (lf 95118293049483) (lf 3244411) (lf 95118293049483) (lf 95118293049483)) (node (lf 11363716799950966136882) (lf 6641539521041959993372) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 121510330785989) (lf 17248927854) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905641107641) (lf 13153894450) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 47832447049751) (lf 981870486714081308) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107771) (lf 9150404802561591132190) (lf 8389107771) (lf 8389107771)) (node (lf 16846135515) (lf 1098953083654029320) (lf 16846135515) (lf 16846135515)) (lf 1153061709118554302)) (node (node (lf 12684861581) (lf 1080959579020197934) (lf 12684861581) (lf 12684861581)) (node (lf 2105505) (lf 8855419042361449857082) (lf 2105505) (lf 2105505)) (node (lf 1908841) (lf 130851414065166) (lf 1908841) (lf 1908841)) (lf 3490077)) (node (node (lf 127555698294953) (lf 1144031964036055126) (lf 127555698294953) (lf 127555698294953)) (node (lf 15906611405) (lf 1107974028549603342) (lf 15906611405) (lf 15906611405)) (node (lf 132507057856721) (lf 134150754304026) (lf 132507057856721) (lf 132507057856721)) (lf 3457359)))) (node (node (node (node (lf 4630585349) (lf 3408225) (lf 4630585349) (lf 4630585349)) (node (lf 61026184060967) (lf 5829873768000938803216) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912858267791) (lf 1157555956453589018) (lf 114912858267791) (lf 114912858267791)) (node (lf 134706483601589) (lf 15570108452) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 9961448981879765196810) (lf 734172510832263184) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1107989974287310998) (lf 6862972507520915324956) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 103367511432038939215052822) (lf 1157554859894734918) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139105067032763) (lf 130855172161606) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 10268893321) (lf 1116982328389730334) (lf 10268893321) (lf 10268893321)) (node (lf 4228341791) (lf 9298140884738121613342) (lf 4228341791) (lf 4228341791)) (node (lf 16980353243) (lf 78074720927756) (lf 16980353243) (lf 16980353243)) (lf 3326211)) (node (node (lf 855771900802187414) (lf 1080963977066709046) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 14027382981) (lf 9372063014101892137072) (lf 14027382981) (lf 14027382981)) (node (lf 68727060930637) (lf 10066640918) (lf 68727060930637) (lf 68727060930637)) (lf 3457325))) (node (node (node (lf 92369178460297) (lf 3457387) (lf 92369178460297) (lf 92369178460297)) (node (lf 3288719401) (lf 6862891440528599253016) (lf 3288719401) (lf 3288719401)) (node (lf 14027448465) (lf 127554154201126) (lf 14027448465) (lf 14027448465)) (node (lf 1684415537855774774) (lf 1126035154961088548) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 26939175854089) (lf 734172511369134104) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416639145) (lf 8043699236229295472668) (lf 12416639145) (lf 12416639145)) (node (lf 1777753) (lf 1108016361022341230) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672658419804) (lf 134156257230956) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 50029859659787) (lf 1144006675268616232) (lf 50029859659787) (lf 50029859659787)) (node (lf 17114325167) (lf 9372026947921477763116) (lf 17114325167) (lf 17114325167)) (node (lf 8523604047) (lf 107761535320076) (lf 8523604047) (lf 8523604047)) (lf 3293453)) (node (node (lf 29140078370853) (lf 1080966176089964602) (lf 29140078370853) (lf 29140078370853)) (node (lf 1044953874766020804) (lf 1157540562082611208) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 69826572574799) (lf 891795194289471510) (lf 69826572574799) (lf 69826572574799)) (lf 3391803))) (node (node (node (lf 24740957921293) (lf 3277175) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879653521) (lf 7896026202248525037592) (lf 11879653521) (lf 11879653521)) (node (lf 133055269994707) (lf 17248600134) (lf 133055269994707) (lf 133055269994707)) (node (lf 2039929) (lf 945863679390810150) (lf 2039929) (lf 2039929))) (node (node (lf 14295474329) (lf 711654507528044572) (lf 14295474329) (lf 14295474329)) (node (lf 11585104751533025091634) (lf 8043555122140730982430) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16711884953) (lf 84671522357256) (lf 16711884953) (lf 16711884953)) (node (lf 69826975227999) (lf 8707755023276515573828) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 981871590655615114) (lf 1135001672419401772) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1564849) (lf 9371900852629469298742) (lf 1564849) (lf 1564849)) (node (lf 1810641) (lf 9529753614) (lf 1810641) (lf 1810641)) (lf 3408153)) (node (node (lf 22542605918217) (lf 1080977171206242382) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388872717) (lf 9529729038) (lf 44535388872717) (lf 44535388872717)) (node (lf 139654017433774) (lf 10335059994) (lf 139654017433774) (lf 139654017433774)) (lf 3342661))) (node (node (node (lf 112710479126669) (lf 3416479) (lf 112710479126669) (lf 112710479126669)) (node (lf 134153036562613) (lf 7600770212876601507868) (lf 134153036562613) (lf 134153036562613)) (node (lf 16443416787) (lf 16509747233) (lf 16443416787) (lf 16443416787)) (node (lf 9445854496202495295672) (lf 15838576690) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1252047979033067543) (lf 756694358199435294) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4094009373) (lf 7822257243650597011486) (lf 4094009373) (lf 4094009373)) (node (lf 138003407855771) (lf 108860778528776) (lf 138003407855771) (lf 138003407855771)) (lf 1056893)) (node (node (lf 1302559) (lf 1144009973803499566) (lf 1302559) (lf 1302559)) (node (lf 680003) (lf 9298239979323086733370) (lf 680003) (lf 680003)) (node (lf 197920146923560) (lf 1071934784022134798) (lf 197920146923560) (lf 197920146923560)) (lf 3490079)) (node (node (lf 1044936280432255112) (lf 1135026961187029059) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 130306960629957) (lf 10067386390) (lf 130306960629957) (lf 130306960629957)) (node (lf 9445818463007429755056) (lf 1044919782925025306) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3277139)))) (node (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 11142328850567662002190) (lf 6346391609265000529936) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 16040714383) (lf 294945) (lf 16040714383) (lf 16040714383)) (node (lf 139104664330421) (lf 16509747236) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 113810124972175) (lf 783715955024183312) (lf 113810124972175) (lf 113810124972175)) (node (lf 1515577) (lf 6863008536317934354460) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 1071972170840522834) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144052860663513274) (lf 127557442535506) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 12416393353) (lf 1144003926154002462) (lf 12416393353) (lf 12416393353)) (node (lf 8523341879) (lf 7896026211044618059816) (lf 8523341879) (lf 8523341879)) (node (lf 14832803997) (lf 82472767504396) (lf 14832803997) (lf 14832803997)) (lf 3482023)) (node (node (lf 270367) (lf 1144014369366392867) (lf 270367) (lf 270367)) (node (lf 15638077639) (lf 88520216551438) (lf 15638077639) (lf 15638077639)) (node (lf 139104396091597) (lf 1107967979624382486) (lf 139104396091597) (lf 139104396091597)) (lf 3457327))) (node (node (node (lf 1812062219) (lf 3408241) (lf 1812062219) (lf 1812062219)) (node (lf 3288702993) (lf 6198817661073102192664) (lf 3288702993) (lf 3288702993)) (node (lf 1974481) (lf 141303753916454) (lf 1974481) (lf 1974481)) (node (lf 140204444672215) (lf 14093533222) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 82209907429036952849072140) (lf 783715955561054232) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416622745) (lf 8855419025868775440412) (lf 12416622745) (lf 12416622745)) (node (lf 8120901717) (lf 630578717172793352) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792886373586534460) (lf 135255903092846) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10404368998033204142090) (lf 819749701120606252) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 516145) (lf 9297996778346138517550) (lf 516145) (lf 516145)) (node (lf 778329) (lf 129751768203276) (lf 778329) (lf 778329)) (lf 3375377)) (node (node (lf 10773132750418941878306) (lf 1135009371618508858) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1044953874766020744) (lf 1157559253780561928) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 69826438324271) (lf 7748515298953851863062) (lf 69826438324271) (lf 69826438324271)) (lf 3350935))) (node (node (node (lf 42334217805837) (lf 3408249) (lf 42334217805837) (lf 42334217805837)) (node (lf 1378131176279400482) (lf 8043618169236979400728) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 48933972369477) (lf 15570108449) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528306077753) (lf 1107994367903711270) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14228357272) (lf 819744752848519196) (lf 14228357272) (lf 14228357272)) (node (lf 1126004373065261210) (lf 7895990176750040891422) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626341195859) (lf 882780298319003656) (lf 67626341195859) (lf 67626341195859)) (node (lf 115457138711704186097745982) (lf 8560235113882099269700) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1286173) (lf 819750800632234030) (lf 1286173) (lf 1286173)) (node (lf 1548465) (lf 9371927874227233570870) (lf 1548465) (lf 1548465)) (node (lf 2105561) (lf 945833992576614414) (lf 2105561) (lf 2105561)) (lf 3522841)) (node (node (lf 31338833174537) (lf 1117009266760155220) (lf 31338833174537) (lf 31338833174537)) (node (lf 12249124504285802504204) (lf 891801246435426318) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 62129722695761) (lf 1107970178647638042) (lf 62129722695761) (lf 62129722695761)) (lf 3260743))) (node (node (node (lf 918820095555379338) (lf 3539325) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 31339772698647) (lf 8855148809891132719132) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832804037) (lf 16778215457) (lf 14832804037) (lf 14832804037)) (node (lf 69827377979451) (lf 16778215474) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 118209782161559) (lf 810734798842003486) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685107373) (lf 9150422816960100646942) (lf 12685107373) (lf 12685107373)) (node (lf 6241869909) (lf 130851011411976) (lf 6241869909) (lf 6241869909)) (lf 2105597)) (node (node (lf 34636696870927) (lf 918833290969448500) (lf 34636696870927) (lf 34636696870927)) (node (lf 1459208065340948484) (lf 9372081008709192351820) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 16712016041) (lf 9076743918260092289038) (lf 16712016041) (lf 16712016041)) (lf 3260709)) (node (node (lf 33538124849165) (lf 1135039055815114819) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854109071898083468) (lf 1157554856673509398) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16846348531) (lf 8707745992987516633114) (lf 16846348531) (lf 16846348531)) (lf 3424597)))) (node (node (node (node (lf 1188963496839159812) (lf 3228003) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 104465417232526) (lf 7526983229984559317008) (lf 104465417232526) (lf 104465417232526)) (node (lf 7583965263) (lf 127554154201124) (lf 7583965263) (lf 7583965263)) (node (lf 1135041812513849524) (lf 1071965570347876388) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 927828394321764490) (lf 927831143100301328) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8120639543) (lf 7600896313666168111132) (lf 8120639543) (lf 8120639543)) (node (lf 118211661586583) (lf 1071984265468428392) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 135254024044626) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 819747502097350696) (lf 1269787) (lf 1269787)) (node (lf 12819325111) (lf 9372080988917983051816) (lf 12819325111) (lf 12819325111)) (node (lf 9298154428528259072156) (lf 7231817308207136849932) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3178761)) (node (node (lf 1319071) (lf 918836583665786938) (lf 1319071) (lf 1319071)) (node (lf 15637995657) (lf 134151224172660) (lf 15637995657) (lf 15637995657)) (node (lf 138554573168844) (lf 115458787917846) (lf 138554573168844) (lf 138554573168844)) (lf 3227955))) (node (node (node (lf 10403045515) (lf 3506545) (lf 10403045515) (lf 10403045515)) (node (lf 7583703057) (lf 6862900447727854010392) (lf 7583703057) (lf 7583703057)) (node (lf 50033618231379) (lf 1056818) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204310421687) (lf 16375513126) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 97316511015049) (lf 837753098071392280) (lf 97316511015049) (lf 97316511015049)) (node (lf 16711622809) (lf 9372026939125384740892) (lf 16711622809) (lf 16711622809)) (node (lf 1777879) (lf 78074452492296) (lf 1777879) (lf 1777879)) (node (lf 139104664527069) (lf 137455463252086) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 102815008792731) (lf 927836092177694764) (lf 102815008792731) (lf 102815008792731)) (node (lf 499761) (lf 9372080992216517935150) (lf 499761) (lf 499761)) (node (lf 761937) (lf 137448349712396) (lf 761937) (lf 761937)) (lf 3490065)) (node (node (lf 30239724216359) (lf 954875282128011340) (lf 30239724216359) (lf 30239724216359)) (node (lf 14698520715) (lf 1157507577001721868) (lf 14698520715) (lf 14698520715)) (node (lf 140203907735759) (lf 9224254824853300346902) (lf 140203907735759) (lf 140203907735759)) (lf 3473729))) (node (node (node (lf 81000834017453136196747268) (lf 3506553) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 31339638579237) (lf 9372080980121890029592) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544308438262711230546) (lf 15839010924) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 136905775554793) (lf 1099005860212703270) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1237015) (lf 927831143905607708) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 6863008537417445982238) (lf 1548349) (lf 1548349)) (node (lf 12765696389844770185242) (lf 74770146443272) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 140204578824383) (lf 9224317900536851087428) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 85837127663781805736280076) (lf 927837191689322542) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1515681) (lf 8043699252721969889338) (lf 1515681) (lf 1515681)) (node (lf 1153042465383121056) (lf 108861181181966) (lf 1153042465383121056) (lf 1153042465383121056)) (lf 3375389)) (node (node (lf 57727649128457) (lf 1080981569252753494) (lf 57727649128457) (lf 57727649128457)) (node (lf 14027432077) (lf 1157554856136638478) (lf 14027432077) (lf 14027432077)) (node (lf 111225898279994892218925104) (lf 115459056353306) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3457357))) (node (node (node (lf 1171471) (lf 3441023) (lf 1171471) (lf 1171471)) (node (lf 65424633258023) (lf 6862945485923151052828) (lf 65424633258023) (lf 65424633258023)) (node (lf 1761367) (lf 130852689133618) (lf 1761367) (lf 1761367)) (node (lf 67627146502203) (lf 129755526299716) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 117659959230615) (lf 918823944785068062) (lf 117659959230615) (lf 117659959230615)) (node (lf 12685058205) (lf 7896134291938117009438) (lf 12685058205) (lf 12685058205)) (node (lf 6241820749) (lf 1044909887320375304) (lf 6241820749) (lf 6241820749)) (lf 3187075)) (node (node (lf 86441664369572614550798358) (lf 1116991674574110772) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 14228750533) (lf 9372026969911710318676) (lf 14228750533) (lf 14228750533)) (node (lf 8255299691) (lf 7231817313704694988822) (lf 8255299691) (lf 8255299691)) (lf 3211559)) (node (node (lf 103365905588364) (lf 1135043453861691459) (lf 103365905588364) (lf 103365905588364)) (node (lf 61029271330831) (lf 1157560354231730198) (lf 61029271330831) (lf 61029271330831)) (node (lf 68727597867093) (lf 107756703236132) (lf 68727597867093) (lf 68727597867093)) (lf 3424599))))) (node (node (node (node (node (lf 1327242) (lf 3490139) (lf 1327242) (lf 1327242)) (node (lf 1062952877965025420) (lf 5829855753602429288464) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14027448519) (lf 141297579343898) (lf 14027448519) (lf 14027448519)) (node (lf 1675407238955171892) (lf 13153894436) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 43432789794827) (lf 98966985793588) (lf 43432789794827) (lf 43432789794827)) (node (lf 135802505322647) (lf 9297933718055750565916) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426780905495) (lf 945864784204152902) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204713140443) (lf 115462009143366) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 10330573028833030774806) (lf 981874339568369694) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1564735) (lf 9371909846634584522782) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 9076842994153359736840) (lf 8389369885) (lf 8389369885)) (lf 3260675)) (node (node (lf 105014032031887) (lf 954863187500105782) (lf 105014032031887) (lf 105014032031887)) (node (lf 1468220762757849154) (lf 9298239996915272777818) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 68726792478797) (lf 945838390623109142) (lf 68726792478797) (lf 68726792478797)) (lf 3424553))) (node (node (node (lf 10268844169) (lf 3211625) (lf 10268844169) (lf 10268844169)) (node (lf 130854635823246) (lf 9372026932528314974224) (lf 130854635823246) (lf 130854635823246)) (node (lf 14027448525) (lf 1056806) (lf 14027448525) (lf 14027448525)) (node (lf 66528440148023) (lf 1071984262045827108) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 9346855575561) (lf 1116971880478695440) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639529) (lf 9150422815860589019164) (lf 8120639529) (lf 8120639529)) (node (lf 1108004270019068054) (lf 1108015261510713452) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 68727732019261) (lf 135255500439656) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 50029725442059) (lf 1080956280485314600) (lf 50029725442059) (lf 50029725442059)) (node (lf 12819292319) (lf 9371864818334892130348) (lf 12819292319) (lf 12819292319)) (node (lf 6376054863) (lf 9395552268) (lf 6376054863) (lf 6376054863)) (lf 3326217)) (node (node (lf 303139) (lf 963872580610580538) (lf 303139) (lf 303139)) (node (lf 15637979273) (lf 88519813152776) (lf 15637979273) (lf 15637979273)) (node (lf 1957999) (lf 135249997512726) (lf 1957999) (lf 1957999)) (lf 3424565))) (node (node (node (lf 42333143932939) (lf 3162487) (lf 42333143932939) (lf 42333143932939)) (node (lf 11879686313) (lf 6715371531134182948888) (lf 11879686313) (lf 11879686313)) (node (lf 120410953392339) (lf 17248583748) (lf 120410953392339) (lf 120410953392339)) (node (lf 1117028513516011702) (lf 127550328553510) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 7674638256168252850312) (lf 1116982327987077144) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 67624193450035) (lf 6420241643651337650206) (lf 67624193450035) (lf 67624193450035)) (node (lf 14564368537) (lf 7748308125674411048968) (lf 14564368537) (lf 14564368537)) (node (lf 2089087) (lf 1108019656671526962) (lf 2089087) (lf 2089087))) (node (node (lf 102815008776331) (lf 1080958476085649452) (lf 102815008776331) (lf 102815008776331)) (node (lf 96718788214909369626001440) (lf 9371783759039157452854) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 663585) (lf 9076473702282449567758) (lf 663585) (lf 663585)) (lf 3293463)) (node (node (lf 1384489) (lf 1135019264605519939) (lf 1384489) (lf 1384489)) (node (lf 14631403658) (lf 1098966829160628236) (lf 14631403658) (lf 14631403658)) (node (lf 139654084812974) (lf 9076870023447705403414) (lf 139654084812974) (lf 139654084812974)) (lf 3195205))) (node (node (node (lf 112710479093899) (lf 3342715) (lf 112710479093899) (lf 112710479093899)) (node (lf 11363716799950966136868) (lf 6715326497336932417564) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14832804051) (lf 16375513121) (lf 14832804051) (lf 14832804051)) (node (lf 9445854497302812360920) (lf 13288128562) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1252030385236410391) (lf 1116982328255512604) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4094074925) (lf 9371765731446508404766) (lf 4094074925) (lf 4094074925)) (node (lf 14832853147) (lf 1107960283042988040) (lf 14832853147) (lf 14832853147)) (lf 1153061708850118846)) (node (node (lf 14832345229) (lf 1080959575597277230) (lf 14832345229) (lf 14832345229)) (node (lf 9445588753034933305504) (lf 9150566947541339553850) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 66528037642281) (lf 134149948997646) (lf 66528037642281) (lf 66528037642281)) (lf 3359007)) (node (node (lf 127555161366664) (lf 1080983768276009050) (lf 127555161366664) (lf 127555161366664)) (node (lf 14832738445) (lf 1125988427059118094) (lf 14832738445) (lf 14832738445)) (node (lf 9445818464107210014928) (lf 135250265948186) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3162451)))) (node (node (node (node (lf 2483134469) (lf 3440993) (lf 2483134469) (lf 2483134469)) (node (lf 34637770711055) (lf 6862891436130552741904) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405666967695) (lf 1157559254988521498) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104933028053) (lf 15838576676) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 9961593097067841052682) (lf 734173610343907344) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 135252279746710) (lf 8043564128240474112028) (lf 135252279746710) (lf 135252279746710)) (node (lf 119311441748167) (lf 1071965570347876385) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204578857179) (lf 134153707094086) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 12416393367) (lf 1116979577060089886) (lf 12416393367) (lf 12416393367)) (node (lf 8523341883) (lf 9371927861033094037534) (lf 8523341883) (lf 8523341883)) (node (lf 14832853149) (lf 7305550241306580729868) (lf 14832853149) (lf 14832853149)) (lf 3350935)) (node (node (lf 855771900802187406) (lf 1116992774085738550) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 14564253893) (lf 9372081028500401651824) (lf 14564253893) (lf 14564253893)) (node (lf 68727060930605) (lf 891795194289373206) (lf 68727060930605) (lf 68727060930605)) (lf 3506477))) (node (node (node (lf 1138699) (lf 3244399) (lf 1138699) (lf 1138699)) (node (lf 3288719377) (lf 8043483061248158040088) (lf 3288719377) (lf 3288719377)) (node (lf 1712333) (lf 141302814277670) (lf 1712333) (lf 1712333)) (node (lf 140204444672243) (lf 409638) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 44531361898505) (lf 734173610880778264) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416639129) (lf 8043708243428550230044) (lf 12416639129) (lf 12416639129)) (node (lf 5973401685) (lf 1126030759531855982) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672658419772) (lf 135255768875116) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 50031738740763) (lf 783720904101576748) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325151) (lf 9372080991117006307372) (lf 17114325151) (lf 17114325151)) (node (lf 6375989279) (lf 108861046964236) (lf 6375989279) (lf 6375989279)) (lf 3326221)) (node (node (lf 24741763391493) (lf 1080966172667043898) (lf 24741763391493) (lf 24741763391493)) (node (lf 972891882010476680) (lf 1044909887320236040) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 69826572574767) (lf 945838390623223830) (lf 69826572574767) (lf 69826572574767)) (lf 3440955))) (node (node (node (lf 42333143965709) (lf 3309943) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686377) (lf 8855256894083166552088) (lf 16174686377) (lf 16174686377)) (node (lf 133055538430163) (lf 14093533217) (lf 133055538430163) (lf 133055538430163)) (node (lf 66528440393833) (lf 1107993268392067110) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14295670937) (lf 756694358065217564) (lf 14295670937) (lf 14295670937)) (node (lf 11585104751533025091610) (lf 9371720695450234617886) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1794139) (lf 693629112761401352) (lf 1794139) (lf 1794139)) (node (lf 115457138711704186634747998) (lf 9002902928456405270596) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 981886983952629915) (lf 1144008874291871788) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564833) (lf 8855401025763917086774) (lf 1564833) (lf 1564833)) (node (lf 2105565) (lf 9529769998) (lf 2105565) (lf 2105565)) (lf 3424537)) (node (node (lf 57727112241189) (lf 1144027565989544014) (lf 57727112241189) (lf 57727112241189)) (node (lf 51132458639373) (lf 10805690382) (lf 51132458639373) (lf 51132458639373)) (node (lf 1974385) (lf 1062934181702828058) (lf 1974385) (lf 1974385)) (lf 3162439))) (node (node (node (lf 112711552868493) (lf 3441021) (lf 112711552868493) (lf 112711552868493)) (node (lf 1499191) (lf 7822131141761518780444) (lf 1499191) (lf 1499191)) (node (lf 134704738771141) (lf 16510099574) (lf 134704738771141) (lf 134704738771141)) (node (lf 2056315) (lf 15972810802) (lf 2056315) (lf 2056315))) (node (node (lf 1252047979033116695) (lf 774708756708950046) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8389107757) (lf 7896044219945569435678) (lf 8389107757) (lf 8389107757)) (node (lf 16846119067) (lf 115457848393736) (lf 16846119067) (lf 16846119067)) (lf 1056889)) (node (node (lf 17044242358287) (lf 1144009971319988270) (lf 17044242358287) (lf 17044242358287)) (node (lf 1613893) (lf 9372026955618059157562) (lf 1613893) (lf 1613893)) (node (lf 16712081641) (lf 7748515294555805351950) (lf 16712081641) (lf 16712081641)) (lf 3522847)) (node (node (lf 1417261) (lf 1144034163059310682) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 1044923634303172630) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577896691) (lf 1098962979258777626) (lf 16577896691) (lf 16577896691)) (lf 3293523)))) (node (node (node (node (lf 13745036271621) (lf 3539297) (lf 13745036271621) (lf 13745036271621)) (node (lf 91277957943850287122137102) (lf 6420178585559972954128) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405532684431) (lf 1318948) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135043461982863572) (lf 16778215460) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 113811198713999) (lf 819744752043212816) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825655861) (lf 8043600157037493141532) (lf 3825655861) (lf 3825655861)) (node (lf 119311441649815) (lf 1108000967859552338) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144052860663316666) (lf 129756465823826) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 14563877001) (lf 774711505823563816) (lf 14563877001) (lf 14563877001)) (node (lf 4228243487) (lf 9371765736944066543656) (lf 4228243487) (lf 4228243487)) (node (lf 16980353229) (lf 693631310845132812) (lf 16980353229) (lf 16980353229)) (lf 3514795)) (node (node (lf 270365) (lf 1144014371850010678) (lf 270365) (lf 270365)) (node (lf 14027382921) (lf 141301337702433) (lf 14027382921) (lf 14027382921)) (node (lf 139104396091565) (lf 10066739222) (lf 139104396091565) (lf 139104396091565)) (lf 3506479))) (node (node (node (lf 9597722763) (lf 3441009) (lf 9597722763) (lf 9597722763)) (node (lf 7583703085) (lf 6346391613663047041048) (lf 7583703085) (lf 7583703085)) (node (lf 1712273) (lf 137449758998566) (lf 1712273) (lf 1712273)) (node (lf 140204444672183) (lf 15570108454) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 82209907429036952849072136) (lf 810737553325326360) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622837) (lf 9150566931048665137180) (lf 16711622837) (lf 16711622837)) (node (lf 5973385241) (lf 76974940848136) (lf 5973385241) (lf 5973385241)) (node (lf 139105067245805) (lf 137454926381166) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10404369013426366930954) (lf 837764099630121004) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 516129) (lf 9371783754641110941742) (lf 516129) (lf 516129)) (node (lf 778321) (lf 130851279847436) (lf 778321) (lf 778321)) (lf 3408145)) (node (node (lf 10773096719422698307588) (lf 1135009369000796218) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1044953874766004360) (lf 1157560353292206088) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 61030076637231) (lf 8707745990788493377558) (lf 61030076637231) (lf 61030076637231)) (lf 3375425))) (node (node (node (lf 80999653353768227677749252) (lf 3424633) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1378133375302656034) (lf 8855401009271242670104) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 51132995625029) (lf 15570575464) (lf 51132995625029) (lf 51132995625029)) (node (lf 113643749955258445950812216) (lf 1108000964973576230) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 116560313417880) (lf 837759151358033948) (lf 116560313417880) (lf 116560313417880)) (node (lf 1126004373065261210) (lf 8043564129339985739806) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626341195803) (lf 1071931485487136776) (lf 67626341195803) (lf 67626341195803)) (node (lf 115457138711701987074490430) (lf 8781596042767016542276) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 33537051025421) (lf 837765199141748782) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548449) (lf 9372026953419035902006) (lf 1548449) (lf 1548449)) (node (lf 1777825) (lf 1098956382188912654) (lf 1777825) (lf 1777825)) (lf 3244315)) (node (node (lf 57728185999399) (lf 1135023665269669972) (lf 57728185999399) (lf 57728185999399)) (node (lf 100344827939109294114897932) (lf 945844441963970574) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 111225898279995991999184944) (lf 10335174682) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3293511))) (node (node (node (lf 918828891648401546) (lf 3359103) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 34638307680295) (lf 9150296715071022415900) (lf 34638307680295) (lf 34638307680295)) (node (lf 16443482325) (lf 16778535034) (lf 16443482325) (lf 16443482325)) (node (lf 68727731871803) (lf 108864805060676) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 118209782210711) (lf 819744752982736926) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685107357) (lf 9297996769550045495326) (lf 12685107357) (lf 12685107357)) (node (lf 6241869901) (lf 134149546344456) (lf 6241869901) (lf 6241869901)) (lf 2105593)) (node (node (lf 52228882915343) (lf 927840490224205876) (lf 52228882915343) (lf 52228882915343)) (node (lf 1459212463387459588) (lf 9298239990318203011150) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 136355549880488) (lf 693636808537489430) (lf 136355549880488) (lf 136355549880488)) (lf 3309861)) (node (node (lf 59926403915789) (lf 1144046255204073507) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 1071945232067444758) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 8707809043382299934746) (lf 16577880275) (lf 16577880275)) (lf 3539285)))) (node (node (node (node (lf 1188972292932182020) (lf 3260771) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 130854635831471) (lf 8043492064049366286352) (lf 130854635831471) (lf 130854635831471)) (node (lf 5436465169) (lf 141302814277668) (lf 5436465169) (lf 5436465169)) (node (lf 1135043461982617780) (lf 1107994367903711268) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 927837190414786698) (lf 963859940119330832) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 3825639465) (lf 7822257242551085383708) (lf 3825639465) (lf 3825639465)) (node (lf 135804116164759) (lf 1157555961688080488) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727732084845) (lf 137453047332946) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 17044376608779) (lf 837761900606865448) (lf 17044376608779) (lf 17044376608779)) (node (lf 12819325103) (lf 9371729710346070769708) (lf 12819325103) (lf 12819325103)) (node (lf 6376087639) (lf 7748326142271943819276) (lf 6376087639) (lf 6376087639)) (lf 3211529)) (node (node (lf 1319069) (lf 927843788759089210) (lf 1319069) (lf 1319069)) (node (lf 15638077637) (lf 137449759055994) (lf 15638077637) (lf 15638077637)) (node (lf 138554573168812) (lf 127553416003606) (lf 138554573168812) (lf 138554573168812)) (lf 3277107))) (node (node (node (lf 1171595) (lf 3539313) (lf 1171595) (lf 1171595)) (node (lf 11879702701) (lf 7600770210677578252312) (lf 11879702701) (lf 11879702701)) (node (lf 12470404365078758056002) (lf 2105394) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 135805995245751) (lf 16509747238) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 97316510998665) (lf 954852741401444376) (lf 97316510998665) (lf 97316510998665)) (node (lf 1531963) (lf 9372080982320913285148) (lf 1531963) (lf 1531963)) (node (lf 16711885015) (lf 7748272096877392019464) (lf 16711885015) (lf 16711885015)) (node (lf 9445872513900345131228) (lf 945864778902454322) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 120407194837147) (lf 954857689941966892) (lf 120407194837147) (lf 120407194837147)) (node (lf 466993) (lf 9371765743541136310324) (lf 466993) (lf 466993)) (node (lf 729169) (lf 7748515293456293724172) (lf 729169) (lf 729169)) (lf 3522833)) (node (node (lf 10846928735012546469922) (lf 963882481382768716) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 14698537099) (lf 88520081571852) (lf 14698537099) (lf 14698537099)) (node (lf 140203907735727) (lf 8560181045397803286550) (lf 140203907735727) (lf 140203907735727)) (lf 3506497))) (node (node (node (lf 86321394720907) (lf 3539321) (lf 86321394720907) (lf 86321394720907)) (node (lf 33538661834789) (lf 6198817663272125448220) (lf 33538661834789) (lf 33538661834789)) (node (lf 12544308438262711230532) (lf 17248911468) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 136905775554777) (lf 1108013059601661990) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 30238650343447) (lf 954852741669879836) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124085) (lf 7600878300367170224158) (lf 4094124085) (lf 4094124085)) (node (lf 14832853203) (lf 882780298319020040) (lf 14832853203) (lf 14832853203)) (node (lf 140204310388927) (lf 9224480037820018114642) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10478164998020239958028) (lf 954858789453594670) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 2105529) (lf 8043708259921224646714) (lf 2105529) (lf 2105529)) (node (lf 194620672196642) (lf 115458251046926) (lf 194620672196642) (lf 194620672196642)) (lf 3391773)) (node (node (lf 89464347826477860678582280) (lf 1117010366271782998) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14832738501) (lf 1157555955648282638) (lf 14832738501) (lf 14832738501)) (node (lf 132507192107241) (lf 127553684439066) (lf 132507192107241) (lf 132507192107241)) (lf 3490125))) (node (node (node (lf 25840603766799) (lf 3473791) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424633258007) (lf 8043537106642709839900) (lf 65424633258007) (lf 65424633258007)) (node (lf 65427317907539) (lf 141303753916466) (lf 65427317907539) (lf 65427317907539)) (node (lf 13946306041455445884986) (lf 130855037943876) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 963870386419859607) (lf 927831144039825438) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16980091061) (lf 8043708244528061857822) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 1107960283043086344) (lf 8389369941) (lf 8389369941)) (lf 3195139)) (node (node (lf 86441664369572614550798350) (lf 1144013272338382900) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1630279) (lf 9372081013107238862932) (lf 1630279) (lf 1630279)) (node (lf 1630370142700273771) (lf 9076491721079005593622) (lf 1630370142700273771) (lf 1630370142700273771)) (lf 3260711)) (node (node (lf 129754989985965) (lf 1144050655733727352) (lf 129754989985965) (lf 129754989985965)) (node (lf 12322920488879407095878) (lf 1125988427595989014) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 68727597867061) (lf 108856349081636) (lf 68727597867061) (lf 68727597867061)) (lf 3490135))))))
set_option maxRecDepth 524288 in
private def p34821 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dc459f81091f853f2e23f86f30df22d5c37485590a9e17742eb8421083a10942d38b491696288c1fa80bb08313f2611d823d162e00a45114f7181ba188423f86f30aaa326c1ce8c8d0952121c5a948478cde0b5a23fc47f0b021bcc37b8b590df22d5c37a8b5b0dd215542a7859f0b3a211c7e4853b0a7e12c425a84b916a62d34529837b08f617ec06680cf1532186417885ef0d6a129c435810d0e223dc441a8a23047a17727e4c8470df21bd42ce86f30dee2d645ad85550a9e3f242fd85fd169a0f8423d4fc988fe160437986f716b21be45ab86f516b61ba42ac836506c63f2454c81970a0e0bc47e386b5067e0a9c154886b10e62c5c52987110e2e20d43b285dd02be10940218a23005603227e4c6f90dea16742cf847f0b021bcc37b8b5916ae1ba47e4865b10aa215c42e87110e261c5c43588370ea63f2c5298199021600547b88a231f9b08f421285dc9f971bd43798b5b0dd203340658b4d167e13fc17586b49f930aa41518a5301962cfa7e3c2f10a0e196c35a88551f8b21b44354fc3819e294a7b8c55906ca0d8c03780c89e5b1bdc37c857686e30dc400987cd0ef206ea5a3c7770f9720243e548478df21bd42cf86f30dee2d645ad899706be2d54423447f8de6265c23f8b4716ab17cc2b148479ed6211a5a3c6f50df20d7c2cf8f6b0de61bdc5ac86f516b6211e7e18b3e8f4f1e9c42c886e8f4b1bcc37b8b590df22d5c2b38b1700563dc406c47558e321d5223fc47f0de61be437b8b590b021bd45ad86e906be167c2ce8f6b167e17fc17587a506de0dec5a684b509fe1ad443787130fea117a3d2c6f30dee2d6437c8b570ace2c5c2b285590aaa153c23d83b70056036223fc6f30df216044cb86f50b3a0f2c79685630de61bdc5ac86f916ae159c58b85590aca15541db802b14a612e415480291446109411e819b002a17ec37a8b5b0dd2153c1b2835908fe183459f82eb02161d343a787110e261e9443587390f76099435a86af01720d1c28384f900860b1c54c8b55168e05140b5447f8de61bdc5ac84b905521be45ab8425047a066c2fd86f516b626643748b4d09fe042c3a6874f0ea61c4438987170fe61ce4407885d08be117405c85490cae00441ba847f0c5a1f1443088469f8717fc6354fc18abe1f1443088189f7f00f40a94fbd888a1fb600187ed10621c1a7ddc01f1f731dec38ec8610e393d063be81c48f071e0c7a083849f6f12741c54fb5807a001a7d9c6f30ab9050e287814302d53ec62b8866c950f3ec417282e1150d3ec654082ef15513ebe1a386591f5b3e1c3dd4f9f885e3e7a7d5cf8502bd3e363798f8c9f530d440c741418282001a7d3c19f0a1e15727d2c325048208727d1c5f10ac53e8611f82029f3f0dec1d74f9d8072001a7cdc4291f2a15741dc8f9989860df22f6c6f9086a17b27cbc6f90bd93e56284850b06f93e4e3dc83468b7717442dd4f839f060d1a7c8c13b000d3e3e2f786449f1b171c20c4f8b807201ca7c4c5f50c853c6638c88168e873c643a14f878e26215a7c2c5490ebe21b4406445b89ea116a3c5c86d0f15116e28f84af087a152422d880d1c4721b43f948138e2e204c2a44e1f9c3e120c71147df902a1f7a7c1c7b710ef21e443b4f81898603627bfc8630e853df643687a49ef7099c1a387a510da1ee27bcc4c90cd53dde1658a3c8fd704e43f5875790961d5a7bac2cb1cc93dce2ba866c9ee3091c17d81fc9edf057c133876110b21e9a7b6c5f50ac53dae17d826c946b06740d08a349ed330fc61d83669853309461483669ecf0c741684f658342132c08d4f638342046a7b0c7330fa53d7e1788f568e67212c3994f5d88d63a1a7adc49b08a11eae43c87aa8daf1b64325452d8dd614b436b4f598dd61b5a7abc6ed0a0e0d1c0af87b91eab21b43af4f538de2176c7a8c347107220ec3de4f4f909621927a6c8790ff11f8e43c87e29e971df40e0481b9036157a7a4c77f0e8b20c43a24b778df21bd43798b7b0b5e2dda7a3c21117a53c4e2fb8f129e8b3cfc1c147d790121f5a381c70300053bfe77f87568e17000c384c70b0e111c3e38787829e871e0c1c38f418e1e1f62380c70106d61f441c34f3986da3ce2398c8630e613c460d48f1103893cfe3eb88090f013cee1b68f3a9e7b1be437985c49e77120479cc387088a3cde3e888630fd10de61bc8f358f8a1bf437dc6fb00053cce00981ba9e1306a47844f318af2157a3bcc70f0ef13cbe6358459188d3cb637c86f51e413cae1f1837c88870db42214f29877a001a793cefb0fcd3be60018ef903753c6e0d48f1a8fdf20243f7481f903e157a792c55f0886207e40f8f2390621fb23bec55f0efa218c40d4f2187c2167278fc36d088a096478ec7ef10121e8278dc21103893c66431879a9e2f073c0e14f15835209f4780c55f1e020962789c6f70de60d7c1a886430c8a127c1444f118efa1c043cd82589e1f3bb43cd4f0d84aa1e6c380877d03853c2e13d8bfc9e1309f412c4f07903e157a782c7990ee321843b84f0384c6095a394c8610e513c0640f879f90621e7a77fc84b0e053bf6235837c9df721843e24ef98ee2218437d4ef7806e001a77ac81b1de7218c3e847058e0a3bc640e855e9ddf12742284eed90c61df2775c1a918513ba62bc8c5e9dcf06a40e24ee58356095221fc36d087d3b8e1b1835f03c9) (ReplayFast.packedGroup 6 0x15240bd807d0156031451349958de61bdc37c8b8d05461bd45c785ff0dd2215432d874d1fb6296c4ca86f50de61be45c786f7171a17fc7e589f91fba2f2e5fd8bcb00c93f7637986f91f9627e42ac836506c604340648a27009e288c5e5cbcb000d26562b286f30dee1be45c682a30dea2e3c2ff82f10a0e3f2c1b1835f177a26540868ba103da076c58d4fdb8546065c25c810696af06645ab4f8f8dee1bcc7c74fd98dee1bd423485f30c2d3f0e7e180069faf0d1c08487bb0e9f21643a74fd58de61be44fc80069fa71eec1a34fad9f5a0d1a7c6c6f90de615647c685ca976706645d947398e9e216439c4fcf8dea1bcc37c8b8f0dee2e342fe85ff16fa033c5a147a990f21ea27e5c6f90de627e45cd4fc989e219bc3584fc380762f2a7c2c197024614947c2815c97971be437985590a9e0d941b18359077a00fc02083bb171203140b58fa916f2289c55e8b110102048c5e54f6f8b020fd2786c85d1e1720543a94ef581ea3d8a654c2f102bd329601f800699371c5c0cc87530215324e37c86f50b3d2c5e2b38b1699071d9c4054c7b8a9e0d941ac8fd301a930c62a48c0b8e9e2164407473b88a6035238ac7150e751d9e43c876696b307f42cf4b5782161f140af48498f361e9e431884880cb019437a86f70df2185c2f7859d10321c1e37c86f50b3a320c54c461f85963c0212ac1ab0dee1bd437985ef0c86191430c847d04de096c2208f1d04a91836383800283671e9c1324065836611b45a48b5915321be437a854f06ca0d641eb80390c3e15842f7860d0b3a20645a68b57021a03e4069800700ca04ec0b54b578aaa129c6058b568c3f06cc1eb861f0dee1bcc322461f95321be437a859d190620621ebc6f70de60d7c1a88289051617bc25086428367114c5a48a990df21bdc37a86f30ab215541d6861f0bde191430c857704de096c0e381b307ae2d346188c7b03523c320d9c6f90dea168c0f78eeb0365187e5a48b5908da2a642aa835f06a2128c1458039191a2d5c605861f1031323608680fc98171be437b86f3181531fe6468c93090232a25accc7f0df21bdc64d8576969b1be437a86f3169a2d645c74c9b86be0d8c0f141b3988e306c1b4801303662d1c1bb481998f632a41af83511031320e37a86f3190616342c883d7165d320e37c86f50de62e3c1eb8b4c98ff15642aa83b6986b0d8c1af81ec98172fd42c68b8d0c4e2e025fac6f70dea1bcc5c8862717092f7630c8b7381a2185a5acc591165d2d3637c86f316992d5e63f8f0b18692d362c6859316592d2e2ac8555075d2d2623c837c8e7f1c6439f4a2386c61bcc30f86f516ea1be45b98359040e288a593c1cd185d2c5e00c8bb095332a6430f83d69533187c37986f516ea1be45b98a23964e163c62f43818702266677a855e932b065c7b748578972042a41bc55906ca0d8c01480c8903330c43f9c28b04fa00e23edc8190abd1f163af886d0e991e9638a88388c3f1bd437c859c88ff0d8c1ac81fc87af0d8c1ac81fe807315643d280150aaa00e41da856508fe0dbc37986f916ae187c5a484210dea2d6c2c68503132e1ba41b283630f8a010c1eb87db0e2220d42ee823d14463bdc063403980721f16379861f16921e9400a855906ca0d8c3e2447f8de6187c5a487a5002a15641b2836308fe1f160648a99144511fe3d280150aaa15641d7803990ae1bcc37c8b570dea2d6c30f8b490b1a1e9400a847f0ab20d941b18039006e3ea460580c717ba2b9c511816f01022fd45a583890201187e23f86f3132e15642a78fc90de61be45ab86f716b2187c58b8567054e11fc37a8b5b132e1ba42ac854f169a17f425a84ff0cb6215438887f308be0dbc7e1461f8f4a00541b1835f0c3e1bf62b281ec8c3f20dc23f8fcb194a0f2c2ac854f1936187c1bd8fcf07e9187e3d2847f0de626544cc86f70dea155430f861704b617bc2f98ca9192631ec12a87990dfa1f147ea8c8307223234251848116a53f5600683749f9f00ec42b4fcb88fe1bcc37b8b590dea2d6c4cb85590a9e17f45a68fc986f63f0e1fa8b9b8076001a42bc6f3132e001a41bc6f50de62d6c37c885716ad1e9637986f716b21be45ab836306be20dc2b28567162e07b437986f916ae1bdc5ac88370ace2c5c37a8b5b1f9200ac0148a531446066421287a51692140c2c68a99008602e439b8b218e221f6c1ea4a998de61be45ab86f516b6163423f836306b22f140288fca8f4b1bcc37c8b570dee2d6441b8567162e00a4511802b14a62e6c7e4847f132e15642a7836506b23f0c1fa837b1f9e1e94590804d15323f4e0b58fd18082001a7e7c6f50de62d6c23f86f916ae0d8c1ac8bc50b1e3f2e1038b209f871bcc37c8b57084a1bdc5ac84b90332010c5d9c0b9167f1ce4389874f021520de41b86f30df22d5c37a8b5b0b1a2d2442bc58f164211fc4cb836306b2081c0348006906f11fc37986f716b21be45ab86f516b61ba45d98c9b073a0e9c7e48fcb106e1c4c42b8b9b167e2d342fe84b50cb52cfe37986f716b211fc5d98b9b19360e741d386f916ae3f247e588370e261e1c6418c8d1332114c59f84b10972294c0158b1703c2004c1c283771ee33bec3e74b9b854e0aa458b802b14a52cfe23f8bb319360e741d386f30df22d5c7e48fcb106e1c4c42b874f17361bdc5ac86f516b61ba432d86590bfe)) (q (ReplayFast.packedGroup 6 0x10c500800700be018455f8b2f0a0a20e2031c6f50de62804031800680df005437a86f30dee2e4401c83650ab20d8c29f853d084a10845148b75018a00a4013806f00da010c58e8a5d165e2afc153883985da2d5a22dca1300721bd437986e906ca15642aa836317b20eb464489f708b6176c212842114522dd41f180c488b7005437a86f3107220ec22d8a5d021a21aa22dc75110b62e6464486f50de61bdc5c886e90aaa0aa425c86590212188424380dd08b5284e01c86f50de608ec11e8b1d005228a24fbc6f50de615642d383fb08322dea2e5c55906c60d442e5499580fe087459e486b8dea1bcc1a8836503222c4c5008bd917e220de0b78fd11811172e20c82250b951cf61128b3c8b971bd43798b7b00722cf42d886f50de62dec37c8b3d0b96020c5ef463f907a175640a873c8b4708f421280b488b712a45c243d78dee1bcc321417b94522c5c58e4069854e0aa458e802b14b9019637a86f300d201940bd883714022e6a0bdc3d700d205ec03286f50de6280401c86f70dd215541b78fd908f22dfc64986170bde0e9c79484a317162e1421e8c7f172e32442ea845a87af01a40bd86f30dea019450086f70aaa2d2c7ec847916fe185c2f784a3170a3ca45c5843d18a501a603480650dea1bcc50080070dea1bcc1b2854f06b20d4401f83bd00820b440c7816b16e2168c55f406980ca01a437a86f31402001a0bdc17b00760f5c003447f8a0e32a43fa86b487af00e437a86f31402253c1eb8c930b1e18fa0bdc6f70dea05ec23f8065106e11e430b88478ac2001a41bc5590a9e324c1fa476f8dea1bcc5fa876f1709206628382f10d6a056c3fac8730ecb20543b247b98bde158a3b7c0e317f91c463888abb155604bc53d47118e222be40918b6a86e3069c1b8475f86f60fd238dc5f31ddd1c666028c79059630fa0bdc03f02f51c5e38c876e8b471bcc3888c0482f7153c1ac8365008205ac37c86f50ab20d8c1a880c508fe05ec1de83bb1e7a088c2d1859f18bd168e2a7835906ca05ac01c86f50de6168c55f858f1511168e1b28fa90ab20d8c06280390dea1bcc2d1858f14522cf45bd804d01062eea2d1c0390de62ca458f8acf165616c40918c0c82f71be437a8a990b462d340bd47139ea21772388c12902422c3a31fcf8f103105ee379836306b22f14101817b14260154510417b809e0144544403986b23f2c2a783650de61be401c8abd02d627e47e840a9832e042c3e2815a807300e40208fd480731be4379803917121bcc37c8351015203741b2818d1622149409186f5171e0bc4283819706b2056c3ae871b10061374337867705aa2dba01cc6f50de61be45c782f10a0e065c7e586e90ab2153c3dc803914b63f3c0ad8c0f0eca019438b88730d6a05ec7b740398f721bcc37c8351015203741b2818d16221bd45c786f7171a15542a780e101be2e0401c87130e222df422384f1094e18fc34a4711855212e41788507032e1ba41af83510bfa056c3af871105191c4e05486f30df20d4406e8365031a2c4406f80e10dee2e3425c87b9099e1bd45c782f10a0e065c4fb82bf106e2df42fe815b0ec2301c3898f1f0fea11723dcc6f30df20d4405480dd06ca0634588835902e604845b7886b16fa211c3dc486b8de61be41a880a901ba0d940c68b11106e296c0b78fcf1faa00fc1de806517c520de37986f906a202a406e8365031a2c444fc855501c2037c5c08039088e129c31f85628e231c4431088550cad1ee637a86f30df22e3c1788507032e3f2c37b8b8d0dd215641b283630bfa12d4358886b10de21cc38887130e2e1d3440687f50eca152422f8ca9079a288c1dc8b79083e289c0648837004e005458d8a5b054e042a0bdc2f10a0e1ba42a785fb1fb23f22054c6f30df23f2c1b18359015207f459640a98dea1bcc37c8b8f0a0e065c05487110ebe32a47e589f90ab20d941b1804d144e329406240af85e202b628380ab832e057a054c6f30df2065c37b8b8d0e9a02a452d84b90552041a054c6f30df227e40548fcf17f63f0c03240a99f961bcc37c855906ca0d8c0548a27021a0322054c6f30dee1be45c680a9170212c440687690dea2e3c28381971f961ba40568333053a00e4078810d162214ac2a48181015e02ac5d040ad90aa1bcc37c86f7171a02a45c084b1015a20343dc87690dea2e3c1788507032e3f2c374835906a20d1c7e7810d0cae189c01c80f1162214ac186854916de0b4408e8fdd02f602bc5d040ad8df21bcc19f823916361bcc37b86f9171a1ba47e7810d015a196a054c6f30df202a45a188550f721bd45c782f1032e3f2c37b8b8d0dd215641b2836301e603d45888039053a0c4c1a38fcf021a033c0648b7d144e12d411c865b163602b62b28c3481531ee43b4874d0dea1bcc37c8b8f05e2065c7e586f7171a1ba42ac836506c617fc1518fdb14b6265429a84b117022ef407980f5162200e41898347030201f40628a27015202b25decfcb0df21bcc4fc8bca81531be4379855506be0cd411c80a9163606040158b1101e63d8a056c6f30df21bdc5c6899509622e0429a874d1fb6296c15187b90ed21bd45c782f1032e3f2c3748bbd01e603d4588803906260d1c0c08239015a2c6c0158ba09fbb20343b486f50de61be45c78507032e3f2c37b8b8d0dd215641b283630c4e00e40788b110a56) (ReplayFast.packedGroup 6 0x1b4637586d08167066c059437386d20dca1bbc36906ed0dd61b483748caf1bbc32b46af8dda1aba0dbc1a7036d0e161b583848377069c0dd41b9834e06e20dac1a7036902e60cd80b8816b066c05a45d78de2175a2eec6f10bb9042e0cc810a820f0664083410583320412084c19902111ac637686b08d6b1bb435a46ad8dda1ab2359c6ed0d65176637885d88f231f0c3c847ff902a201a3dac8150ffd1db640a876c80071ed400147a38f6a1e8a3a4c7b50e911cbe3da872e8e4f1ed4393475b90121d6a3a3c8090e8d1cb6404872c8e4b2024392457f907615fa3f2c83b0fc91f7641d87dc8f2b20ec3ca478d90761e323fec8590ff9201643688048f5b21b43d6480390f2200a410c83110851d6641887588e57212c395481790c6209a38fc8630e3d20464308840901f2184412457f905a15fa2afc8210abd152640b8548901b20442a4480b901e15223dfc80d0a911ef64058548868f1efc1a3470d8f7a0d1a001c70d00051bfe37f800288830db4220444586da11120bec19502f905fe0ca817e816f066c05b4b4383563c0a12bc1ab04ad070e0d481c2837f06a40df41c1835207021c3c36b070d06060ca8180963f15f458f476f8dea1dba59fc6f71ef120de37a88368f07068c3c145a38336168a2acc4fb0ab12cf63788fcc965f130c7cf4143833e050a4fbc2b31ed51eee4fb8b768193068c06440c38346030a063c1a3018d03160d180c482d7067c0b54191833a06420c6c19d031917ae37c85ea8bd31be42f445e78df2179a362c6f50d8919b637b866c8dcf1bcc373466b8dee19aa334c6f70cd1199e37b8666831706740c5418f833a063a372c6f30dc91b8e37986e28dc31bcc37046c38dea1b0a360c6f50d811afe37a86be8767068c1d941df83be1e1e1a387bb10b21e1a3e0c3470a923c643e047b78f6e0d1a596c3470f861f02595c41707152ca60c18fbe964f06a478b4b1f8af23ac2509c03d1425089e1088e32844308841a68226963b0dac58e479390f21e4a58ec1a900dd2c6e0d58f1e93330dac0d4857d13322c6c1c349998afa0dac0d48998963727dc7a0411b8dea1bcc08d4acf83562b3a58bc6f50de613bc2fa869296273bcc3cd4b118c062e0a567c26303692afe37b86f30c8a190c137847d14b52af62438386957713ac1e44aab8dea1bcc2748692909b18ac3ea883110992a660d38f32951331cc6298481189909660d5825887070dac1c14a7b8df21bd401c8b870cea2d9252ec5791e0d20762be869f1e621a0c7a7881c94b70dac7a18ee694530dac7a28ee6905f212c41748659dda1f1a382c70510c9289e0d58f00838b0714384c0030e121e0230fc1ab0c3d288e2af80030e122082510c36b070e1f4600187d110c61bfa40fc81f08891df63be81c28fe731cc1b1835106be0d6461487f31ed1284e0c180a29047208c2af49f78b7216c401c499583523d2a435c08101062b5a42bc197054a042a304c6090ac520e608a80d8876710e412880c687630ec42a983b2906f0c1436147f9885e142c2ae45db8de2176a3c1c43701891dbe30a85130d811d4e37a82b70c2219a239ec2f10d651ba63b3874a8c9312f4214855c8b97152464181808ab3065c171812902b5153e2cd837c891312cc070810682bf066c027850502bd116e0cb82ed009a057a1ebc0031dfe04ca1b2c5f308da113a148c2a9097205ee2a48c0b020d046e2fa869480df1e0c0e1406583360aa425c8b3f016d018603086f50de62804652406197a6018437a86f314021bdc1b285590aaa0d8c1af835100de0e740638a2900ca046c0bd818f01e603c45ad864917ea2edc0538f9d179105ee030806f073a0d9437986f50ab20d8c0638a2906a2153a032c6f30dea15641b1836500c201bc1ce80c714520e441af8a5d02f6019400c81e3163905ee37a86f30dee2e4452e84b905520184037839d0ab20d8c1b280c71452066c1bf8351087605ec06e849d020e2e1407d874b031e21e43fc84890a3e13ac5c5417b8de61bd42ac836306ca0184037839d018e28a41af835103222c4c0408b7b07120f5c3b7829080df1bd437986f7172200e403785671dc62c72037c6f50de60d8c1af8c1f00de29740bd8bb103da2c9c58e406f8dea1bcc37b8b91097201ba0bdc6f50de628041b28351021a06445f88837162501be0bd801500de116a0bdc6f50de61bdc5c8803906ca15641b1835f018e07b40bd445b8dea1bcc37b8b9105522e6401c86e91762042c5098753102a20f42ed85a708b5153e4ca8b1285230a445ad43d78bee0f5a032cbab00ca2ed437a86f30aaa153c5d6847b08b22dfa29fc2a703c1116e64f8bd90dea1bcc1b18351185e084439e40618de61bd42ac836306ca01840638a2906a2172c10e8f8c80d30f8c031c03b00e9018637a86f30dee2e4401c801500c2159c58e8a13005600a452e8a29055212e42128bb3008600e437986f50dee2e440308567163a00a4514802b0ab215542b283ad140231ec02186f50de60d8c1ac837b16ea01440fe8b2e80c31bd437986f7172201a422d86f30dea0184514819b002a018c40a87530dee2e4429f8b1d0056215c52e453f838e3cb2031c6f30dea0184514806f142600e4374883d0bb6169c2e54061802a1bd437986f717220d942ac8363018a00a40138b1d14ba0a9c37986f500c62dd437b8b910972))) (q (q (ReplayFast.packedGroup 6 0xe437c84cf06b20d4437a86f30d2e0b4402083c907ee0afc08d85f118d60d7c1b18f691556314c0308c730aaa0dfc24084a30dee1f541c346f78dee1bd43cf8f2304ae11043008b108df32d6462f80391556314c775806106da1be45448c4d088a3c8c783857918ca3cf41fb8f388df32d6401c811b0be215845558c531dd60db47e38c651dd2157c3f78445088611f42298f2f1f0a0df208dc0390dea1bcc1ac83510d261a5427782d080c3046c01cc6f90de600e458b85c68073319401c80610bde3de463c406198d631e438c806116b2400a38ccb5918be1c6401c8f8d0bde3fc463c481d87960fdc1e247198072207438c89998082211a40ecc6506b20d4416986f90dea0d8c5b685af043e2cd23f9d00516191eee0918aa88e0f00c4385403996b200e462f4371966a2cdc3398b3284ab181c22187ef108900e601c86f90de63fb201ccc7904aa1eec34f867300723fd4383858f0dee1bd463586170c32114c12d837b188e0da41b88c1a8f7731e42d386f70de60d8c1af835906a201847c686430c8a11f413787f30f7630a47a38413133231323f9c5a700c23e341b18351043e1fcc1fb86f30dee190c2d3836306be0d641a8821f18521fcc55f838918991fce3dd8ae284ab169c63c86f70de60d8c1af835906a20b4c12a869f00c23e347b486430c8a06ac3f98719103a11f40d58c790af6208c2af870f0fde26dc53d84eb088a314a4dbc26f00c21be437b836306be0d641a885d10b5e31642bb81c7037e30a240ec6f506da27b42758c528fe71a7c37a89b7103909562d382551f1a1fca12acc6b1e26095280ec01306ee2d1e5a381b8a0370fdc1c1501988260f2280bc31b0da93f067e08372964721dc36a4acd955a2bec0908b5c95072c8c541812115952b265308acd02522b2280ac76502b53f060d38fc0a0270aa425c86592023176c3d2885aa01f06a43be500d83b20702805c2310b5e10942ed863f016d01be0d48487050201ba804c27b1dc9401e3e58376a00b2da40908ab8a0071a7c62f5001854e196a7ffc01306e93ff67c3880a9ff711641bb4ff99e0e2ce63cf8ee495c7018437c86f515c62ce27fbc16101b53fd601c858d00c13fce242881e9fe31a7c6354fef808213ac1e34fed962e171c6324feb95de2b740718a3c9fd319cc57c4fe780760f8c1e24fe588da11327f1c1ff00e53f8635587c08703188c1c04fdf8c421b4a7eec02f000d3f6600983729fab073c0e04c3f9e4e110212ac6f70dea17bc30b845318a6095461f4f739ee6095a7e7c1c11f9b1c3c4154f8d9f1a31927e5cf570bb13f265c48386962f1be4379836306a2087c10e84150b89046e1ac835102362c5c1684aab8bf22aaa7e3c6f90de610442e24fc3842207027d8c0350e1510fe22c843e9f5725b42d689649f533f143df4b3b8356157a571c5ad1675293e52780e115c53e167c2838a96b31bd437c859d07d22d627cfc27b144d016e018805a9f1f004c0db4b4d80622d327a3c36306be0d641a88f4718513e3663c86c918e53e161dd80069f0716a42af4f7998e61b243f94f739e3a110a7b7c7731dda070a7afc70903851c9e39387d89eaf1e9443f4b5986c60d645ac4f4b8e9e042a64dcc9b068d3d1601d83e907893d0e00883750d973dc41c14655847a10941788507032e21cc41e86b30d6a17642ee86550d960d1a7a0c5c30dcd3cd6158866a9e6705ac17e80d89e6332940c74f2d8656063a276c5f909da113a794c3251e3f0abc1454bf18fde11125f7cbf117de0d9a78cc2e51e2f1ac4782cfc51f253c0e13e81c29e03114c22647ff8ffe1eca224c47d08a6112277fc4ed17c53b8e17982d099a309fc12c4cc58c9e15b2654c4590c0d327e13e8ee49927071c0e04c9188623e5a644c24b0bd1320e2e7856a98ff1aac27c87c0978b12145e24c7b89020e1261acf830da930be23e838a983f11f41c34c0f801a3342606c79f0c19302e34d869305f21b12604c2ff0d89301e158866885272624147c29306960a3a602c5f9089d2ff60ec81c297f709f466244e189c215725fac6990d8a0d24373446988d211325f1c5f908a12f7e79a837497b3096c7724bd3801a1c0a5e5c5d10ad52f263cf8256978b0a04077472f8e5e1f325dec2a90f812dc60e68b709777002c3854bb785023b9a5dacf7f01dd2ec63b68346975b1db43d94bab899e11125d0c7ad1f252e66009800b19bd2e5e1458b91855e03ea5c7c64f0c092186430855e971b0df42298b8b870a2e2679b8440970f03b45c2c7450c192e0e3858b818f423b925bfc45308811aee2f8869b0d321b7435d836696fb133406c4b7b8d0a158a5bcc8551f8a1ac21f7c3ef06f9016e053805a96ef096c12b4b7583b62dc600581b696df0fdc1c54b6b88823c747724b5b8be21ae434c4b4d814e0024381872b00b52d2e1318abb9dca3c140dd4879801e06da436c10d01a9218e409888090c31fbc220485988823c9c1b948579dca1d0c076484b8bb2210e3d2880c9083065c7d5429183320a4223fc19708fd20ee3768fc684ab0db412a483189f63e12416c1971ead20660cb8818904f065c7af482580822aea40ac4b710ad12260cc84888e7b1bb439e48098dee3ec2403c2ad05111f0e37b8f728cb71bbc32d46598dde19620aec19702b9056e0cb815a8da71bac36946d58dd61b52367c6eb0d9d) (ReplayFast.packedGroup 6 0x67450d8425083e2bcc2de8aea870306740cf81a1145a048c51e4339866a0ccc19c84d709a606740c9819f0ab60d8425c88631026159442e883d1f2e195c34f85d915e6048c55242838cde0d3c1b886e50b4e1b8c310855106ae1b0c0d1819d0326156c1b081a105063e5c54586a515e228945b48a5516ce2d9437682f1055212e411e842507021d545968171020d1a960d1819d03260b0c1648c8b02422c2c5868a1f0d4a2c22545c1a30326067c0d08aa315722adc5088a2f156a0b0c16486a58dda0aa425c823d084a2cb41c0c85f107e195c34f85d8850719bc1a783710dc61884372855106ae1b0c0ce819f0aca0e0416582c305921a9414187a9956e04845854283991618840d18193033e1bbc15484b90cb2214c42d885f0f521e94596908310c64214090852f0a5605cc5088aaf15660a0c11785c30c822a2a842c5a70346067450f9035045e2c242df8ad6a107169c0d1819d2102048450f9035083e2c242de8afea103169c0d1819f142240d420f8ab50b7a2aba352c55106ae19bc361819d033e3ff455c86a518b93ff609085071619322e0ce819f034229040908a2e90c71bbc15484b91ffa19621c0c5a7034606740c9819f03422bc45128b69154629545b386ed0a0e0aa425c865910b621743d2903516ca16f45af852f083e204a1b8c55106ae19bc36181a3033a067c2ad83610e2241e483b8a2506e20e0411e823916ca2c64338c5731f2d0e060cf8aa30aa20d5c33786c316d2141c178819d15e214c418d86eb0326156c1b08863068e2cb4441885f1eb218848408b651f2e15941c0856f16cd0e060cf8aa30aa20d5c33786c316d2141c338819d15e214c40d08a55034628944d586eb1b56064c31184b916c6204c32d841f0d3e0e045af8389191542060c98b2d107e068452a81a3144a155c1ae8425206a1f042b284b90cd62d9a431c19d15e214c418d81a114aa068c51286eb0aae0d740c982a505360aa41508b19168a2d9c5a0907f16ca10942ba866b20d2188431c8b611eb22d8c2578862a0ff156c1b085711f2d0dc62a883570cde1b0c0ce819f0e2241e483b855b06c2169c2f48b650b5e0dc483ec361069e087a83dc0b70e2a1c325d8c0df05362ec40c05079833a067c33d86750fe541de0ce819f0ce61eee3dd8af6a0eb418c3ec8382a0e7130c16c4b5b8a162d6a615c199032a120c0744baf84f6039a5d2cc2b175e073c5d24c2b839a076c6155071896a17f432b506f8a1e05aa836cfa30dc541ae07b818ca0d30adc309866ca0cf00d4001506587c20f1a831c1a900054186214838a8b131624303505f860608fc0fe505d8bea1a6a82dc20509b21faa82cc3c7084e0f2282bc5f10d6e1a6282ac1db16ea15ac40bc8170ee5414e21585eaa0a300341ba504f88a6036a826c4270bf215742fc8be3180a113a7e0c5790fb53bc62318493089520be1b48fc08b773bc441785ba9e4b0db47925049861a0b3c5d6817e969f068c0cf802f169e0ee403a9049169e00bc0d1819d06c20d3c20a8f268e031c043f44fe383ee21e2793c21f01352d4e36c85c4887f1164793843e969f00bc583d04d160b068c0cf835706c23d147f14a57833a06845a78b0501be295a52cc19d03422d4c58380df14b12bf623e80fa947f06740d08a3f01c62bf2826c02f0346067404e9049a0922f0a825c26d01ad41260188bcea08f068c0ce904588260272821c65d0c3141060ad817d0ece1d7281fc1070e9e3f4a37bc33106661bdc055503d85e21ac2606cc0d04b140ee22980d680df0da4037420589b21112100c20106aa081281cc02d097a40de21b82d8a06b08f421285da8e730aa425c81090e7202da819c4bd094540c603f8317030140be156824103d540b61548656a0571364221502988823c9e79383768edf0bfc3b75027807e104c1e250258dca3db43735023882a0f12810c4bf0ccd3d1e01d83e31e8e3f9a80fc71d003d400e24184409feb0cbc0c74ff188a603627f6c50d0d853f362ff8db09f8f06ac0d48e2e9f4f0cb47a04f9b8d2e3e3634d85f10d893e1619486e29ef317142e68f5f848a3e5a7a3c37d078e130c284842905b13cf6775838a9e6b3ea43584f2f8e3e1f1c1bb4f17886a17aa789c4e917c53bae25e835e96232c4479a4ee987be0e3c16c4dab835630ea639cc7306e531e63f8844098e73c9c2214c6b89063ce2632c19f0342035262fc1a3034200b262cc36b00dd314e21585c1048a17aa626c56b07061f5c4144c4781de0e1c60dc7490fb1301625d82d896db1b643214b5989d20f1a59bc1a904f63d7a59ac03f078d2c5e6038b118c66158a2a1c53b0a82150c33a830f1e2d1f0e24f85f708990aee15d87c295c71e2c0fc4abf854617fc32b4aab865219043714a8987c20f1253dc3030b361b0a4f6c251019126de0ec856d1f9a070a3fcc4bd0f8b132c07e47198d861be67d186c482cb059406946f78f8a041a37ac4cd0cd91bce30585628d7713a460246498bbe17222aec50b0a22113a2aac07900ea092406344e18bbe16821b3cdaf08b236aa01cc0390d750d8e01c84e086bf00e43fc4359807219221a8c0391f350b6e01c8fa685b300e42ae411b80720d9a030c2d906920b6a01cc03915562d6437a86f306c60d7c1ac835118a60db40308c731ed21be42678697057e046c6268fc718ca3ba478a8c288237)) (q (ReplayFast.packedGroup 6 0xbc45a08cb120091b460d08a55033e2a8c0ce8af10aae064c1a38f931e163f1415d890916c2140425b86d10f8124262fd860f200a141c35842838346289411c823d163241fc5b241258162068c0ce8193033e322c141812105c6287c48381250a6a150429d84b7096612e45808b0316162e547c687110fee40ec5968239047a2424562503b8aae067415282a1158a2b6c30982ba8fef155c1ae819d110621d436986210cd217ec30787f69f1b155c1ae834f0c6a31768368668972b0674483819f06120c3c5708ca70e2104960ce82830242068c50f82e31916067c0928ac5003208e41528c5d0e222e545848425176606740cf835706c2010c026820715911aa615286a8972b068c0ce8a1f0326156c1b085e90b7a2d8c57f80a115ae107c435830b172a41ea62ecc8b054a068c0ce8121143e0b8c0c986eb061e1aa2092c19d0506048448381a3143e322c0588193033e0d5c2a88c5d024a0ccc14d82a905422b845858adb20fe2c242128ca70e221b343108639160614a4369888110263ff4658c6110d891b360ce819f0242241c65387110346287c21282e30aae0d740c987530cd6301c7fe8b0d0d2e15942fd8cb10d6221c443987a510261b3481a4ca78aae0d3c31b906d180d04961418121033a02c40cf812506160c241878ad715c21c4483e8ca71e9b0d741a7828a994f1b6463b4c898d4e1b125b1c55b06c216fc2f44125850604840d1819d143e049411e89098ce22c223fbc6b1161904961418121033a2d8c56d8c8b0346287c0c98c5d05c63f4c3a783470ce22c243b28b2d0fee21d448481251b560d5c2a88c890d8a17ec30a8b010a02326a5b1c1930506048462e82e31fa61d3c6458b630215326e085815f08be005c5ef4c8985060484058819d033e0d5c1b08ffd161a1cf42c781ff159119c62ad83610ce131760ce86f10dde2c2483f8b0a96c706741418121120e0d5c2a88b630dda1c645864b638506067409089091b56322c0d18a1f024a005c00187cd04b6241c17180b10aae064c0cf8551068e1d940af8acd16c62c041b9837b190a158c7d185f908f52d8e0cf81a120752ae6308860f01ad1aa600c823919350a0e0cf82830d522ae255fc01507692ade7c686c290c7318c62b85d118b91aa60cf855106ae1b0c36288e31f451a9e1a787b920d90a0e0ce819f14e60c340d18a111916156c34e82e505062adc15484b90d4e1a5c354856510c608d4117823d150a2a3c55a85bf1911218e34e869709720aa4376819f034628440ce8a7303260d3c59687b710be20fc3c986590c421b9c2d390811ea62ad42de85bf155e2a3c04082148d531a7415484b90d4e1a5c376819f034628440c9855b06c20d3c7cb8ab5047a1094596834710be3c2c35486591ea618842d386e68d5321d434e869701621aa4357864f194e214e2fa86988d53067c1b0855b1f2e2ad442f81a31422109425c82a90dda067453981930b1a2b3435485490da305cc08346a98972155c0cf855b0aa20d3c35484ff205a2ac4310837b0dce0fd41d6803b08220f22353c6ed033e068c508819d14e602c40c9855b06c20d3c65586a70dc61c4429886d10aca3e5c55a823d0ba230d2368c19d033e29cc29886ed034628440c986d1156a08f42128b2d0f82217c354865a8da306740cf8a730a621bb40d18a110326156c1b085e90b4e1b5443e888111063e1c596865b045e1aa454788130b82107c55746a78dda067c0d18a11016206740c9855b0c421a9c2b2865910a6217c43b8b2d046a08bc11e8a85151e2ad464485bf0b4e1b4438846a78c4202c465586ed033e068c50881930ab60d847cb8ca3156a08f42b3858f165a29fc542885f0cae2afc2fd89f715250a0e17286ed0d3a06740cf8a73061a068c5088c8b0162155c1ae81930ab60d8414186970e2232ac3538f970cd619b46518ab50c4217ec2e8823d0da221ec4418fc5165a1ac415084ff152620063098ab08d4f02c40cf81a314220dc45dc80190aea29fa1b8c1a3034215d401642838d3a155c1ae834f05061b8c33485f10d310a0e0ce819f14e6322c0d086370c6a2a5c07f80df17d502c60ce819f069e068433783710dc60a0c31b863501fe02c43538c8b100204845598a9701ca2faa400c19d034203fc5708b0301c62faa353c19d034203fc2a883570cde1b0c0d18193033e156c1b08af1144a2da45518a5516c62d14376850705e20394259852b05360c4c5f9869f17f219747cb8b65047a10943e040b18cde0d3c37186210dca15441ab86c3033a064c0d084d309b2135c19c83810f761bb405881230d4a3fac57784b30d47202c3fe848a81631bb40ce81a101fe068c0c9819f14d2283c54a8aa101be0a6c18984b309162fcc4008f4d0d4e1d543db87bd0162042219cc19d033e1a8a141c3710aa20d5c33786c3033a067c14183390d4704bc094867714f10ce6337834f0dc6188437281a3033e2a9c19c86a30d4a048c5078425083e2a942de8a9c8d470e0425c82a90aa20d5c33786c30f761bb426b84d30346064c0cf855b06c2218c409856510ba3e5c32b86a30f82420c0918a0f047a2a92841c1a3033a286c11e8af2867315441ab866f0d861eec1c0834f0dca169c371862121060ce2553c19d033e2bd40918aa68f7706740cf87baa107068c0cf86a502460c5c5078a8d084a16fc55246a58346) (q (ReplayFast.packedGroup 6 0x8bc04185fd016a0a0c57640ad833a02843af8aeb0b4e1944092838102ea2a9c25c819f14d213ec0c986ab0a921ef43f182a90aae156c05686d1002a0ed41bf83fe8ebf1944092838102ea2a9c25c819d033e028453484fb03261aac2a482a90aae156c10b80ad0da2005420883b48da31d5408546ab824a067405088f9069e147c2908aef15d61aac20886d106e21b8a368c6d90aae0d5c2a884a30bf21a64353844e8d57067447c834f0ca71b9c1b8c63b0ac502b62b280a1033a2bcc092819f14d213ec47c81a3143602c42d38909206a1eec41e88350eca3f1405642178ab60d842de85e882eb19440ce80a111f204940cf821706e205d428f852315de3e343884651833a028447c819f06ae154437586ed0e22322457b4371833a028447c819f14d204941c0855706ba12dc2598aed15de3e34388820721060a0c1b8866b0cda41a431c860f15b22b743dd82eb05420c544164371840e420c0ce8af3042e068c50d8361069e15942ba8ac1003202e42ea883d0bb6169c2d7821f15a50a0e0ce81a31436067c534855b0aa2010c027875f15d1081e2ad8361040d085e0ce81a31436156c1b08425042d05d6092819d033e028453484fb0326156c1b088130f7e15244398f551c461d540ba821795e6081e2b78f9682eb04940ce819f014229a409384fb070202c41ab855102ea17ec36287bb015b1cf42c78ac9033a067c53482f1040e010c056420786ae0d841034175833a068c50d819f14d223ec6d583570aa240f457b86c50c1e18445768ad905420ba464d40a1814215441ab8ab70506068c0cf81250246283c10b8aa5084a08f40ce80a10e221bac0ba8525070202c40c987bb0d2e13e46558caf0ba2328c1b88aa7055212e43e088130d56217432d43718346067c5078371177200642ba8a7c8507068c0cf81250246283c10b8aa5084a08f40ce80a10e221bac0ba8525070202c42ab835d03260d5c2a885a70daa21fc44087a50bb615942e586c30f7613e440984b9154e0a0c33645cb86ae15447cd42838bf621ec7e288810326067c27c86b110260bac25b8a910c262a7a10bc19d033e028438886eb02ea049409188d70a4a0e04058855b06c217a47cb85a70aca242436a87bb0d2e21f4440888309f232ac7c382170ade2a9a10bc1a3033e283c0c982a90972196c40986ab083e2cb454e822f0b822a32050c1750346067c0928123141e235c29280b10aae0d740ce81930ab60d8410b8aa50bd22d8c2de8909151a2a7405086d10f7608bc03f841f17b62f9c37686d91f462f943348be1154e19443298fe0842f05d40cf81250246235c1c080b10aae0d740ce834f03420a0c2e58217154e329c7c68a9501fe037c5ff86d918b9085e2d381a3033e048c5078a8d00fe109411e86f111b204b429283811b56064c25c86d110261ef42a48797107a1d9c39f82170bb640c405b856701be070c00b87088b9704940918175069e172a141c175024a048c1a782830b971b9c31085cb154e1b44092838109720aa40d1819f0246283c212823d0de205d4292819306ae15441b087c11026217432b85fb0d8a07fc54345cb869e1b9c0d1819f0246283c212823d0de2235c292838106ba06740c983570aa20d840d08ca71f1a2a5407f8aa101be0a6c5f984b317ee17445f7865d0d8a2fe463f87ba8507068c0cf8123141e109437888d70a4a0e040c985a70b862a7404086d105062a9c6538f8d152a2a8406f84b30b950a0e25c82828da3067c46b83570aa213e427a8aa9153e1a9e30486c48507068c0cf8a0f084a08f437885570326156c40987bd0a9220f43f1873f0bb6101405b8565037f0dfc55f41758346067c0928123141e236446b812d070202c46d5819d066a0c6c0ba8171062e0c4c3888a8d152a2d8c6538aa5154e109439c8019002e1c2c3c081bf20fa30dc36c8f4c824b06740cf812515e21a9c5b2828306360c5c3888b6316650a0e0cf81251546067457889a90ab60d843538b650bd2242480282f10a0e169c0d08a5505062d9c25c82a90da2068c51280b103263cd438885310daa22044418813165a107c1178b5f0b822cca79ac55b06c217a40d18a25033a2bc40c98b630b7a2ccc5af822f0a5e107c3e04b798a62405a585cb790cb524261ab85510e311a9e0d0812514aa0a0c5b384b905521b440cf8aa3034628940ce8af103260d5c2a883610df2401436286a702f20bb40ff8b248d4f26a40ce8af1033e0c6c353871082f305e4212823d0f820d1c0ac85d51e16168c0b7810682f308f40bc46f9847a12e415482f10df205e60bc8173207d205678581068df30bc42838425047a12e415487c102e20a42141c6d1024a26a40d08a55033e068c512819d15e202c42ab8b0b05060a9414d82a116322d145a0907f194e2d9438884250a620aec0d08a55033e2a8c0ce8af1032617ec309861116c2401428084b71e691b4609289a9033a2bc4058819f06ae15443768b9f0df24012141c12519622c2c14181a114aa067c55181a3144a067457880b10aae0d740c983570aa20d841a38f930baa3c2c7e286d11632006440a8b6112121b1433690050ade141c39e8b65084a163c05c8b250086081a368c12519622c2c14181a3144a02c483f86d1084a2d92658c9a9033a2bc40cf831b06261c446538b449617067c0928aa3033a2bc41ab855105d2) (ReplayFast.packedGroup 6 0xba41788b2516822da42cb8b650c1600640da8b190bf627da305c1a3144a10940d08a55014216042ab80b91766175425b84b9107a2d843d485dd0aca41a20dacb41034628940d08a55135226ac6d58019002e1c2c3bb81b50ac6182c6104add8d6a108c7d44713847a10943894ad9833e068c5088aa30d9e028411a823d150a165c5334ab78b2a41da421c42510862cf23dfc423009e2c843df4aa18d9e2a8405090570bf616040ce819f0342235c4258711157206740cf8a69063614940d18a0f0aae0d743dd907709f21ab4434887110ee1e9436986210cd6159459e8ab58ade2a92550c0a120ae17ec36785810aae0d740d1819d033e04a40978a0d1196212c388867b0a460c3c5488a7905ca1abc434887110ee1e9436986210cd6159459e8a958ade29d2548c1a1033e2ae2132c19d033e1b3c050905711c6212c3888a73061a322c2fd8193058641e4165861115260a847c98f7d04c9299e0ce819f156a04845844a658f72218a484c019054a02e40ab8b2c90c7155c1ae856f0cd5212e1a787b90dc51ea636787a916cd1fce367819d033e1fca416c30f0da51ea60ce819f0f511e5e367819d033e2d1456e812315291d7e01d83c68e331a6434b85f51e811bce2ef85630d861a142ce46cf833a067c0a78c028d87177c2e346ab8bee3d6a353c415079119c611e85d88cab08f4212884a8ca312e45de45cb8d9218b22a1c03b07d20f1a050c19d033e053c0508c02840f19742bb4175855212e47d741258eca1562058c0b10cee19d458740b19fd22bc2056d015068d02862ab835d034606740c9819f06ae15440d080b1024a02840978129145628340568a750de208f42128175040e169c2a187110b960c3c36186d514f221ec43f887709f20b947e287a50f7a1ac42ed84b90bf615943368a768a87081c2d38175033e0494050812f034606740948a0d015a29d421286f11196064c1ab8551042e150c81a883d0caa204a2a1c125014204bc0948217040e05d40cf81a3033a28340568a75084a1bc409880b10aae0d740c983570aa20d842b285430db21b0c53c84f905ca1efc7e286b10bf619b453b856703ca297a2a1c565042e067c0ce81a11456232c2ab835d06ae15441a786e30cd629dc15485430ca2195627c84f514f21a9c5374651842e067c0d1819d141a109437881a11456064c2c1cf4b1015150e0cf81a3033a283421286f1034228ac46588cd1b56064c1ab8551002e1c2c7d186c514f213e4172855f0f7e160c7e286b2840f05d40cf8125014204bc0d1819d025228340568a75084a08f437881a11456232c058855706ba0d5c2a882070d8a29e427c82e50a861c441878651096612e45388a770cd218c42b14651833a06840cf8a2b0aae064c3de87c110ee0a6c15486d314ce29dc3108c068a8715441ab86c5069e0a0e37388530dc9085e0cf819d034228ac46584b3097229c47c68a76840f05d40cf8125014204bc0d1819d025228340568a75084a08f437881a11456232c05881930bf6081c53c84f905ca1ac44398813096e12cc25c8a6f14e229dc3098f8d14ca1c441508542840f17ec0ba819f024a028409781a3033a04a450680ad14ea109437881a11456064c10386110c2a29dc53782a9097213d44058f870cb615944314207824a02840978129033e06740d088cb0c12035a0bac125014204bc0cf819d0252232c1a7851f0a4629c43888653033e04940508129025e067446583570aa205d417282df14f2299437986c482eb0284092812f025206740cf85230e22148453685c314c60c2c2d381a11456232c28f8a711f1a29dc1548535034628340568a75084a08f437885570326156c7a983470aca3c2c1c483b5002a042a056c125014204a4097819d033e156c1b085e9015a148c29087110b7a29b2056c125014204bc0948175015a06740cf88cb121229e427c86ed032615243aa8175033a067c0d18a0d034228ac103867114ee297c1548019021505d60ce81a1033e28ac25c820714ed02b6050819d024a04bc094819f1196156c1b085e9121229e417286ed0b4e068c50681a1145602c40c98537083e29b410b85c1040e1c445318a77061e08bc1548c348143049405881a3033a064c0cf83570ab615441b08381014229a450d88f90ca205d455382a9015a14dc212841f15e62bac2f482170b821c642d3871115a61eec18c822f05e230d2056c125070205d455384b9055219440ce819f014229a427d81a31436064c05687110a46152414186d1003219c45604283824a0e040ba8aa70972064c0ce819f014229a427d8651015a1c442918813107a21cc44085490552049c0d18a1b11f602c46d583570aa22bcc36880170e16195414185a70b961b5436786c30662193c35887ba8cab3e0c81a4283833a068c0508a1b024a0e040cf8a6902ea2a9c25c865109f6064c05687110a462bcc40980b106ae154455b819d033e1c443dd86970caa174465740ad824a0e040ba8aa709720aa4328819d033e0284534812709f6068c50d88fb016236ac0c983570ab615441b0834f0d56204c2a4885d10e602b42f486e715e618843688657002e17ec36287bb0e7a160c51140ad8ca204941c08175154e12e40ce819f014229a427d81930d56152439f881310ba0aa447c81a31436156c1b0875f15d602b47cb8b630aca2424569865b0f76))))) (q (q (q (ReplayFast.packedGroup 6 0x109420f8acd14ce2abc2cc85950fe62a1c0af86b310ea2cb4152829b055229fc54b87a90ae22c420afc6cf033a067c1a7866f0cea047e38880b58b7a1b9203dc6cf014216040ce811f191604840af8179016a0ccc1648b950f5212e403d87f31ffa1cf4437874f02161b3c08f8121033a068c50f8c8b02be05e405a80a10b020b2403d8ffd0fe61cf443887a506162b5c1848ae1002a0064562902f0aca15cc59e8a6680f71b3c08f8c8b0242057c0bc80b5033a067c1858ad706122b840d18a1f05c602842c0807b14ce10941748ac90b362bec027850507fa20f43ef83d487fb068c0ce8a1f084a0d841a786710683169c10f42e9884a01340fc878f0f16175441a80b90bba005400c8565205e2b1203dc19d0346287c0cf85950b2e2bec03d804f178505e60d1819d0d9e047c0908a1f0142067c37886ed14ce2c342ca859715f601ec0278b9282bf068c0ce86cf023e048450f80a1033e0d3c11a822f047a2b2456b8a670b2e057c2df828282bf068c0ce86cf023e048450f823d14ce02840cf82351592166457d85971ffa1fcc171858101621cf4439876502bd02d60ce86cf023e048448382e31916064c0cf83570aa202d429a853b096612dc25c8b0316021ea47c6903b0e222cb43fb866f20f2183c36040b5833a1b3c08f8121120e322c0508581033e02d414d82a905422b843d48adb194e1c440ab87f31ffa41e439e887310d221dc0bc8529160618e443186cd14cd05e60d1819d0d9e047c0908a1f0326204c21286d314ce188443141578aae0d5c2a887530c22417436040b583460674367811f0242287c1718c8b014216042ab8193033e156c3868b2d1f260d1c3d288751eaa3c2c0ab86a9016a05e43e08ffd0a0a1404566810b1602165400a837b14ce0edc2b2871282f31b3c08f8121033a2b140d18a1f05c602842c0855b06c214cc0bc85d914ce15cc2f582e90fe61acc05885bd0b7e21ac57f42e983460674367811f0242287c050819f0b2e116c564417980fa0674367811f0242241c0cf855b069e169c1fe8aff08320e2458185290e221b9437385f502b32dec34c40b58326047c1718f9302ae2cb443a870d0f4a1c540d1819d0d9e048450f80a10b02067c1a78159016a14cc026804f15922b342cd85990fe6299c35986710cde02c42d386e482af068c0ce86cf023e048450f82e3014216040cf8423084a2b34533859915920134571411f8d9e02841ae81a3033a064c0cf834f034226a45788a55144a047c17483410a821ea437784b902ae415c4258711063614c40bc8b650c16159437b8b5f18a62ccc3dc822f00fe2ec414587968def064c367819d15e2068c51281a114aa15043d486ef09720d0408f819f0142055c4d4905710961c4418d817916ca14c41748581083e02040ac8235164a165c3f98507102621cc35a41598e1a1f0438a81590169055e0d08a550a821ea425c86ef0682047c0d18a25033a2bc44d486cf0326067c1ab855102ae2d9437c817916d20c6c36081b596f61c420abc19d15e226a4367819f069e055c18d83170e222ccc2df902482af068452a85410f5212e4377834105d2047c0d18a25014216040c9819f0ab60d8430585650bd606d4596815710ea2c940268bc700f616543f985070d6906d60d08a550a821ea425c86ef05d2047c0d18a25033a2bc436780a10b02064c0cf8235045e2c9459981b50b3216fc3f98b5d0e22141c35a84230a623ea2305c6ef0b0220ec32d8b6910be165c5968235164915061a082e9023e068c51286cf014216042ab835d032632c42a08b9d0cda1594389856f16c915063678cb106820ba408f81a3144a068452a819d15e226a405085810326067c82b884b0e221bac2a08b65047a05e4596853b096e21d45b086b50c1e2da22a0c9a914c90d06174811f034628940d08a55033a2bc44d486cf014216040c9819f06820a6c15482a10f2e1ea45a08ca70e2214c42a086110c261fcc5b08507096e1ad423f8873009a013c4098b25159a10942cc8b648a83068452a82a90f520a6c3cb89a90aae2c5a174c1a114aa26a42ab85fb05d20a6c1548797162e1ea2174c1a3144a182c5928235023e068452a86cf03260ba42a0853b0972116c3d4876519620d1a174c3570aa217ec1748b690d8226a43678557033a067c37b85050a022b345b0837b08f621062fc85628def068c51281a114aa182c592804d046a17ec08f819d15e21b3c2ab819308b62d5c3b0876500321d3c58c8107057605c43d486ef068d0ba60d18a250c162c940268235034229540ce8af10d9e141c17487a909720aa441381710ded0ba62fd81a3144a182c592823505d22d942ab835d0ade19b2305c5fb023e068c51281a114aa067457886cf0142155c1ae81b50fe61bb42838157067e08e411e8b1916ca20242cc87a916ba12e4211804f015621043b081730e9e041a0abc1b50fe6141c0d18a25014216041748b650b322d74211804f02ae068c51280a1036a1fcc1748b650b322d7408f876302bd0ba637681a3144a068452a819d15e21b3c05085810aae0d740c986f9084a1ea43368cb10aca2cf441e883f0baa242415d8b18836b047c0d18a250142165c2cd8b6516ba013c28281b50ec602aa0dac1a3144a1094050858102af1f741ea411f8d9e0674578811f034628940d08a5501420cec19e82ed02ae) (ReplayFast.packedGroup 6 0x155c336815f0aca08e42ea883d0bba055a0afc42502af15bc579410580f61b3c05085810aae0d740d1819f02be2a84336826502ae0e045078105042e109455a42178346067c5078a7d003208e410b80b6820b068c0cf8a0f14fa0064152819d14d20d742ab866d0aca16040b7856f154a2cf441e8f0b0209085e0d1819f141e29f411c835d0aae19b42b285d5107a177455a415786ba155c03d8aa10cda15940ab86210d9e06740cf812f1196089452f8a95033a06840cf86cf00f604bc51581a3141a00640508581167a20cc41e88770592085c388867b10590b2678582a502150996367807b02be155c55082ba844b01ec367819d033e148c28f87111f1a29c20afc19d033e2a9c0978a7682af01ec2ab835d154219a203dc6cf0aae0d740d1819f00f6238c5518a1102ae08e411e8a7f14ce057c3d488090ae207ae3dc866a82bf01ec0ab86cf033e2a8c0d18a11047a299c0f5823914fe0cfc0ce8a73034228bc1a784b902be042406e80df100e2a5a0afc07b02ae2b643f9819f0346284411a8a8501421b3c551823d14ce1664556850308460cf41a2819d14e616040c9874d0e9e3f1440586b30a5e057c557417782de05dc618810883d7067c0d18a11047229fc0dac35d06c205e600a857303d5055e0ce819f00f629cc0d08a2f0346284455186cf059205e403e816f00fe02045478aaf058606d419d82df1526055c3d484b9020e067c03d817900fa067453981a3142201fc5478081155e0b0c55186cf0e2209940bb830d0e9621dc11241b5833a067c367807b059205e403e8a730346284403f8a8f01022abc16187110dd609940bb816f15460c340d08a2f0aae0d740c981b505d21ea419987b71fa621dc3a786d30212188425b86690c1e2ac2174c4b905523f5a161c361069e170c11141b584ca067c03d819d14e6068c508817900fe2a3c367817700fa0b24551812b061a068451788e511c636ac0c98019002e29fc38584010f521bbc15487b71fa621dc7c3845b036a08961b0834f0daa169c1124265833e068c03d8a11033a29cc0bc86cf02de0b24551812b061a068451788e511c636ac0c983570aa219bc16186c110961c44375867904ca1ea425c82a91fa61d3c1fe810882f30b240bc819f00f62a8c367819d14e604ac18681a1145e068c50888e511c636ac0c983570aa20ba433782c30d82212c38886eb0cf209943d482a90e1a1c5405b83fd802e288a174c19f00f62a8c367819d14e604ac0d08a2f034628444728dab05d2006400b870b0eee0ff417081b7182d0ff60d0819f00f628bc16481a314220ba400c8a7f08021ea415486ef15461b3c0ce8a731b5604ac47280170e160c344718193068e1edc7e9876d10ee3e1c22d8b7b033e01ec551819d14e60c340d08a2f0d9e0d740c9834f0e2241742988181176203741fe445b8342067c03d8a2f14fe10043d482a9097220a4551819d14e60c3447288e30d9e36ac1ab85510d8217ec425865b0e2214c436a8f830ad510060d0819f0aae2ae415d42e9859205e40cf807b15460674539830d03462844050855706ba064c05b85d505d210043d4866906661d4c82b8a93173e0b7c1a34401833e068c03d8a1102f2067453981a1145e0d741a7873901ba037c1fec28d152d0ba60cf81a300f628440bc80b70e6a21dc2ea8aa3033a29cc18681a1145e1b3c31082e90f521ce406f80e102e62a5c55986d30c821c42174c2c9033e01ec551819d14e60c34471819306660ff41a382df15260ba40ab43fd833e01ec47186cf033a1bac0da8b9e866706840cf807b145e238c14d82a1152e2a4c6538156859305e40cf807b15461b3c0ce8a7302560c340d18a110fe60b24299850309fe2b34558833307fa1c4434b84010a7602dc39a845b10ee3f7a29dc1a1033e28bc0d18a1111ca36ac00b8bdf0a6b0dec642445b85920ccc0cf807b15461fcc17286ed033a29cc18681a1145e02842c0855706ba064c39b85d51f8a0d1c35782a90bf619a43d44401833a067c03d8a73034628441b0834f00fa01fc547822300f6067c0ce8a73034628440408aaf00fe2a3c36783fd0e220b241998179154602842c085a70b822de47e58a6687fb067c0ce807b14e6068c50883fd155e100403f8a8f0b8641f2200c07b033e0ff455787f3059213fc558819d0d9e140c566853315460b94376817914e60c340d08a2f03462844471819317622a5c65387a905521c341a387150eda02dc0c0801501c22acc1c48b2e87fb067c03d87f3059213fc558819d0d9e140c566853315460b94376817914e60c340d08a2f03462844471819301022ec454b8ca70f520aa438687150fca02dc00a8b2f06fe1002199c7f3033a067c03d8aa311c61b3c1a7866f0cea1a8438886e30f7231a2164c19f00f62a8c3f982e50dda05e40ce8a73061a068451781a31422238c3678193059219d4388815f155e02042978bb10ca22a5c65387a882bf19bc1a7819d033e1b3c3f9807b154619d438886e30c421b942d388e302be2a2c174c62f0ac50b260cf807b15460b943768179033a29cc18681a1145e238c36780a10b02155c1ae81930d6621a4439887510ee2cb414d82a905422a5c3d48a93194e1c4429886d31026188425b88010cd105e60cf807b15460674539830d034228bc0d18a1111c61b3c05085810aae064c2a2853d0846)) (q (ReplayFast.packedGroup 6 0x23340d18a0d1b56155c25184a70712037453681090b660ff2025c19f034606745068423084a29ac2ca8a74802f01ec0ce819f0d9e0284025905700ca048c47c884b0e22148c0d18a1b09f602c41c084b90dde16040c987bf00f61b3c0328123033a067c050804b20ae23e442587110a46068c50d812709f617ec0588381055212e4377858115d2005c0f5819d0346286c0c98af3084a160a00bc19d15d223ec0d18a1b09721bbc6d585570ab6005400c801715821c2c5ef81bf020a0edc42a837b1c46117c57640658142012c82b86cf00f60e046d581a3033a067c50788d914d204b40328017017213dc27a84d315362f7c29a8a9e817301ec367819d033e29a46d581a3141e0e040328017025a236438580190142012c82b88d710961c4418d85250bf602c415484b90dde16040c980b9020a217442f8813165a108c2128a9b154a16642ca8a86820b20a415484b90dde36ac0c9865b0ad63e0c32a40b9833e068c50786cf00f60e04032801914fa08f40da8aa480cb06740cf86cf0142012c82b88d710961c4403d8a690a4a068c50785fb01620e0415484b90dde16040c9806501722a94082833d046a2a042cc859715362b743dd4105833e064c1c081a3141e0674534852501722a9418d82170846055c55b8a9a817308f4212821680cb1b3c050804b20ae01ec26984d106ca3262025c0b10d9e01ec1c082a909721bbc05081a30326067c08285250246283c08f8aa5047a10940258a8100ca085c27c84f70f76166c54d4065833e01ec36781050246012c54081a3141e047c55284250a4a02c41c084b90dde02842c085570326156c00a80650f76166c54d84f7108620342b287dd076e0dbc1e9406580f61b3c0828123033e0e040d18a0f003229f400a811f154a149405884b90dde02842c0835d03260d8427c86fd1085012e0cf807b0d9e0414091812d07020d5c2a8815909f213dc27a84d10f762a7c360815f01421b3c03d81050246067c0d18a0f023e2a94212823d11b204b40588381055212e42c08dab033a019403e816f00fe02040848a8d153a1d4416187150f4a1c4405c85d90b52012c511415f833e2a6c46b88d90346283c6d5801717be158c1bd85f9190101960d1819f141e109411e806482b3068c0cf807b0d9e04140918a0f023e2a94212823d0a4a02c41c082a909721bbc050858103260894421854914fa159439f815902ee02da0acc35d06c2056208fc19f00f61b3c08281230a4a02c41c084b90dde02840c98265023e29f40af85490eaa0e0415484b906ba0d840bc810a82bf01ec36781050246067c08f8a7d0346283c058838105521bbc050819d0846107c54d8a9d0b3215cc540815f046a1c4418d81ed02ad047e05086cf00f6048c13281a3033e283c29280b107020aa425c86ef033a064c1a782250846107c54d8a9d0b2a1eec148866f0ce6047a148c123033e068c507819307021494132822508462a6c2ca87bb0b322a1c00c82390b02055c359817110de1d3c0844265833e13e427b87bb0b2a2a6a112c0190472085e0bb85490e7e02da0abc1a3033e283c2c081930a7a108c54d85990b2a2a1c3dd8b2d10ea1aca082c0b10d9e01ec1c082a9097202840d1819d033e286c53484fb02ae2b0400c8105042e108c2128ae915e607ae2cc8ac905da01345ab4105833a055c56081a3143602c403d86cf01420d3c0828423084a1a945748af30dce1b942ca8852820b0e040ce81a3143600640cf8a6909f623e415484b90dde16040c983570aa21b4443a854909ae04120abc19d11f2068c50d86cf0142067c2ad836102ae420c11a822f15922b4c2cc8ae90846085c0f585bf0bd5055e03d819d033e29a427d81a3143602c43678381055212e437780a10b02064c0ab87110a4606fc0f682170846109420f8ae915e62bac2cc859518a62b243dd8ad305da1acc18c8f04842f1b3c03d819d033e1c440f6852314d213ec058838109721bbc05085810aae0d740c983570aa20d3c0d0881310e61cf43dd86c120ba1a6c2fc829101ba0a342538fea83db0d5c2a8866f0d8241da0dfc19d0346286c0c985650ae607b20abc07b033a067c53484fb11f2068c50d80b10d9e0e0415484b90dde02842c0819302ae06fc2b281eb03db210c57941eb869e177c81241bf833a068c50d85570326156c1b081eb15e617ac0af85a70d4a16fc57587bd0a922b4c3f186d1010606fc20241eb86ba064c1b084250a921b440acc01503d9055e0ce88f90d9e01ec1c080b1014216041a785370a42147c5758aef02ae057c57981eb0dce1b9431d815883d706740d18a1b055212e42ab855b0b4e1044338883f157e1b420afc55b06c216f42f54157833a147c577853711f216041a7856502ae177457985df0ca5055e0ce84d7033e29a427d88f90b020d5c2a888351f8a041639e87bb16f61b02058c07b0d9e155c0ce8105024604a457a80b105760414367807b0252048c0ce8af50162067447c855706ba15d40f540b180f61b3c0828123033a04a457a81a1147a23e40d18a1b0142067c56080190162415c4258a910e2241dc62f8bb881631b3c03d8105025206840ce8123147a068c50d801904722bd447c80a10b02155c1ae819f0cd219b40af8157017201340278ac915d2166c2b187bb0c5e18cc31885f501623fac07f8bfe82af06740d18a1b06ba) (q (ReplayFast.packedGroup 6 0x38e4466c1f71a4d1fde13187f690e316ec437cf0f105921ae398808e90cf121c13f8c4690c70fdc6234861890e03ba42fc10301cd215e3c08ee690ab17440ec8fcf0ad5214e2bc8a22909713bc1e448439ede06e241fc035144520f66f4857b1bc120ee3ec87cd070620747ff461f8af6187a41bc7d7070520d61b58fb0905b073c4164833976a1e6a417c36b20cd20b613d81c2903f30fc7ec48198fb21fc4305480d84fa2c72400c48310021d4a405c1cf1795152622c82630a911b2e3659050901338640ec8dfa900f1fa458d8f7f100704ac07748019e6e11123fbc77703751fce22c8e068b5315e42d447ed8f46219a3efc4590ebd1efe3658ffe8f7b13642be8f248f7715e4746470189061c0480147a987ee17723cbc32b03191e3e1e483c5099e0f2c639478b8fda400a3afc3771ee21d4a3aac7711df6203c7c78fff0b2215aa3a9c48307091d4608d855709490fce1f982d88e9b058406a474b80760f7416c840707891cfe2208d5e8e7b0f241e2850b09e11cde6ab84591aa91cd617d81fe8e3309b4389c2fd01a91c4615a84c11ec51bf60cf81a300e504de0aa81368df30bcc13645898d3e1a0a2c1c16701a9152600985830a92162237bcf1d08811bd61b4881e8daf059c03c46d18fb20e12299c31d02350f761ee85328a7714ec6ac46cfa0b20b62366c7cd06ed1ace19585cc8d5f06840cf80d28d5306e459c87748d4b0cb4372465187961942350cd650afa35aa338c5090a220f1a32dc411071519561318c9e8ca7118c2264651899e1d7a320c41107923cf41e2463b82060362319c03b08120f741e246318e3a1f3c1c2460b870e0fdc5d583c88bbb1b2c1bb45c189d22d6482683c88b77098c80445b390ca0dda2d4c27b08d1162e08188568b130dcc3e687c90ef220842c481ba8b07004c0d383691e0e208c1c088210ef2181c2c981ba8a93004c2c58587037632a441087748a8b11f4132454188fa09bc32686468a7b3b9429dc2631acd14de1e58fd88a6b0b2c26c8b1a8a670f9c16c450789e2005a281c26309f70b2c26c8f7289ef3bac1e444db9ad615ec6b144d7898611ea269c7f12055134626784a387960f1a23fc1990ca111a60d58ff888b715e42dd440586da2182200c36917bd0ba60cc82e882eb06640ba43fd83563ef2082c19b02090f4e0d590668703004c4174345871a3ba21a0c1a714b90cf61b48bd28677069c5dd4039802e00e219cc2f108fd0cce2f9846880f708c403d433186d6418a02dc00900b50b26376881885870dac55e404b8972012a0f4c5072079079e0f4835b03cd0aee0028b04852312e48164283807e4112132c5f50dad08962fa8b6c842f0c9440341ed864e41aa0f5c03f208d06fe19786e2836b0cbc0c8417989920aea0bbc2bd0de9057e21c89ec82b3145c53d41578a3620da093c5df0aed047e1fd821114b502e61a6835b051102c61a681fc8143121c1c2407b8b62176a032c4290789012e1548658802f06740cf834f01421604367807b002e04a409780650e2202e402585330a6e148453680b114f20b9435988710f4a0a0c0cf81a3033a28342d385bd0ce229d2058c19d033e1b3c032871100f6005c097812911962dec1ab8551016102e60ce819f025204bc46583570aa219bc19c80b190961b02025c19d033e1b3c0328711016201ec00b8129034204bc51584b90346283437780a10b02064c1a780b906620c2c5318127009629e435988731026109420f8a7514da16fc38c86e48097028405886ef0d9e01ec00b8129025e06740d0819f145612e405c833100ca1c441858a63024e055c3c88335034628342c0819306c20d3c025880d0f4a047c53581591592165c53a83410ca9056602881f8823f012c2c0819d033e165408f8a74824f06740cf88cb06ae154427c84f514f229bc5bd86090d81047e1b0834f0682176205cc19d033e1b3c0328711016201ec00b8129034204bc51584b91196068c50686ef014216041a780b9107e049c56482e1046a055c29e84f909ee29e4535859514ea047c2ec415790ea16040ce8193033e1524359804b14f1049e0cf81a3033a28340c981270a92108c2128a6b0b3229d2093c19d033e049a05cc0b10d9e01ec00b8129033a06840cf812f14560aa40d18a0d0dde02840c98105159202e4093c4f909ee29e42cd8a6a81731b3c0cf819d00f6005c097819301621bbc09481a3141a068451582a9020a2b2403287110972232c0508581069e02e453c859714ea195408fc5a716f61b92082c2e1046a2cb205cc0b10d9e01ec00b8129033a06840cf812f14560aa425c81a3141a1bbc050858103260b943598b2d10e608f411a881314ea2b24211859914d5019605886cf00f6005c094819d0342067c0978a2b055212e40d18a0d0dde02842c081930cf6148c187806514f213e417286b310e621d44098b2d0846109411a8a6b14ea16645644065802e0c3c03d85230cf602c43678129033a06840cf812f14560aa40d18a0d0dde02842c085570326156c03284f709ea29ac53785950b3629d4564823d05c21c4c596856511061b54369837b0b5a188c1d68a6d071229c2032c0a10d9e01ec00b8129025e012c18785230cf602c40ce81a1033e28ac15484b902621bbc0c987bd0a9221dc40187550daa1b4c310862314e2019421d84da80cb06740d0819f1456) (ReplayFast.packedGroup 6 0x3be256cc1ab06d209ec77287a10e16239401a8d0d179e2a4a558c1ab06d21b348338bcf152627dc6864a27944e2b64002843b06de2ac256cc11d01ba13dc0c58a7f844238446fc8a7f1a99289e08e80dd09ee062c002843b06de289c22c8abb15632ac43204abb84423acc71e8d6714ff05bc10888f0944f004c0d583690d9a1e8c8338a270b76353a27bc00509ed289e0d58c69152627dc69c46518bea047406e843b0ca2197451386d9044a191405c8a7f0bea197436c864504de089423e8acd16c6096c17f82ab1dca3d9c01c8ae90f41289e70486510bea0da45138453159a2d8c12d86b70b533a3471985a91d15289e009865101ba10ec1b487eb1d1a38cc745827b0af2289a3f5c65d0bea1adc5b18bb904b61fac137864714ff12ec25247eb80263b9455d87a103de1f2c29b85a48d071fc43e68a7e8ca33a3c22c8e33035638242dd87a10f961fbc4728fd9088619446974503899e0f2219ec503067a047421d86830f72001456c8e928d073a4c1ce868308b23aea341c43b023a1bd40d583690f7a1fc46b5868319f51ef62088c2f08811a0e00690668a070cf416584d9023a10ec28187b9000a2b643dc806113521ef43418b6315ea2d823dec50909e1140e281843b023a1bd43de84590fd609ec71e47eb882230bc29a47bd859640ac3de87f10f46096413d8d4e8a070b2c281827b04b21e843f78b952055140e6ff85031ca50cf619e8eb7067a0b2c26c811d08761fac229845900c23acc5b186830af61ee475589a915eb1af427847eb859640ac3f887a304b209ec71d47bd8596136401a87ea867b1ef42298459067a047421d83691d263aec2f78acd04b61bd46b580350fda004c70b47ed81ba06ac306879f15e91bd601f84130e790cf619e87bc8d0717bc5668b6304b61a7412b87ed0d050cf61b482cb0afa3e7c26c845301ba1bd423e833d0bde2b0632e8acd0c8e190c39bc2ab15810cf622c843b1ca60e7458c8ce50e6e003401a833c8deb15f426c81ab0de92c66209838a944f06ac7928b19144d1ef63de8e170f7a0da45de8e411d261df41ce8cfa977b004c3de8b5d162e0e7413d8cfb039a16ce2d981c28f7b06ac3de4bbb807e13da5dcc5ef20852ed635b85a497670f2434785c497630d341684bab802640a25cfc48304fe2d9c40087530f421f546688b9d8e8a04bc0774833890609fc5928807026204b44198cd0900f120c40384449093187430b825b0c9a3b94424862a972b116474747ab8f560b3a5c9c7d718f52e2625d8646970706540cc80e696f712042204b6d882a19225b3c7d70ea52d963b3818093ef0da400889f696c717bc32e861696c315ec7454b5f9a423d147074b5d9d2615f47464b578d6e167253bca770e152d3612680c6968b0d343734b41886e0eda472c36911c929de2428a76967b0ab41454b39865e1b9a53bc7470fde29da0b8c1710b6a18b2599c24d03c92c96242827f035618341fe87450f3e03bc0978cd0964309fc0d58a23144e04c47f947098e123c6a55fc6b7157e415a58ec6b70c392c6e13e8f1a963304c45114b179c8215f471d4b118afa33ea587ce9f0afa3a62586c50d0b392c261658e9e960f0f1c00b83e505b12a363d186cc87e706ac1f9433d83560da419e860d07fa1d5c3cf8a8c8efb06ac13d81cd0ef9140e22c85028a0f0f4c36642d5869e15441ab82d50a0d2c162be8da896073dbc0db4b0184921cd257fcfad0cad2bee6c6827f1c7d2bd612b8ee5059636a413d8e4095e71c3c0e14ab984fe2ae2577c27b04fe395a576ccdb073a38da3dac7b5091929de53b8bc495d3133c5f84ae1806a05bc570860c8fff13743ff82ce95c7096c5664a8b89b20b2c3cac03502de2a2c3064173890a09fc0d58f07144e1d147918bc5025e11120b8c485178a2edc14082050c5a05c40b7817303861b54116887f0f2a0852472c01111c92b863a280ee9567128455946f7890a1bdc6684add8bde2b3256dc575167d2b66208873c95af3d640c087178e2e220a569c4cf07960f0a566c65d0c352b2632e8642958b09ec30f4ac186520a2253ac64714ea190a55fc693157b0c8c373483f835220fa55ccd7f04f6375255bc2cb1c2d071613d81c49543069c0e78aa0956b0cb42e186e495673fd43254ab1834215441ab819f06ba155c23d904a955f09ec5c14aad80223492553c0bf02350fce13d8c0c87d70fac1f94aa587963ffa551c64108222c1a550c7091f85103620682d8953f13bc2a14a9d869a07fa54dc4ef078d2a5e3c081c2952b0da41e8803106f11fd635887f5015d2a4e54384e50e952a4601a8400951f0da41bc4a8d8272039412c4a8b8eb204e2543c3dd078d2a1610e85c895030c9410e47eb82de1fac22144d189a20dca27bc1eb09ed29fe7ec84d189a2110a53ec27b1e3529ee2bc8e3a94f30b2c7494a77825a111253ac3290dc929ce1dc8f3c94e307dc5a644f7a04e104c27b838a94df0c840c64a6d9b52368c1328da694cf1bc4377856894cb20cc12c4a5f81de04bc12c4a5d80963c340844a5581ca04e2512cf8700951f461b587d10ea5287e396877690c305bc430484d909a0282508c3f7183d283e36c869a93ef00cc001478b83560dac3c549ed9a4200447034705890611645c487528b1306ac26c82cb0af61c142c449ab8f0600b2484c03100052396019870a91b3)))) (q (q (ReplayFast.packedGroup 6 0x128c06e827b151a162c23e84850b521a0c22986b99d123a3c3158e908b53041406e87a31dca096c6ed8e891a5e3a3c2d48e908b1704145d5845304f6376c69781611fee035412d858a8947158471981ab06d23a246ae803100061c2c34187a108a6128c242827b0356357401886510a7e2e1a315c561158116a62b0865d0c86191c1948289055e12ae0b080d2840f081c0034293977638247198a8d05263a3a103cbbb0ac203746258e891c1238cc6768a8d1d1e0a4c23e84851d221974321864706520a2415582ad159a081c338843507560b62149cbbb1c6609ec2b080dd087616a425582928b5338cc13d81051bb60da431586b908a62d8c566825b0b5211a435b8b5c8d7306ac40f840507962a6c5ae462b882a0f241e284cf0796111440f87f108a61e8c56c44a386d238247198e910b761a0c3288e8f08a62b8a160c36900060dd401784a2820b041424181ab0ea620043ea87d9099e1d143cf89f705820f241e383f707961efc6fc827b14bd0b060d5802f00761f440098d20820b041400982c10022348408e80dd00761e9c003453d80761902160cbbd02090a867548ea51d4217d458e42798d6e1a4a0e2c1ab038909ce12d825304e505c601a8d5c820b04140b882790582084c15042c183d600fc320841306d20a840198e3f1c76349c59085791e8a38e2150c369164a38fa13cce3302e304140b883690dee3a447538e1506d2073c59b8035177635a2139c85f01b104c60e78b02820b04c40828df882e7353453e8e108263041409882a11eda0da40828173006a00cc1b48e17158a09e20b9cab707e504c6704810582e617d40988f6d000a13dc16085350a7a0414109c0351a9d041608e80dd09ee062c2fd8221000a19bc0d58369184e353c71d816f07a6214c3858703144623c43418e390f421ccc10985b708a6115c35b808f12221874356825b10ea3be4772825704e6041229ec173026217d47b6800509ee14d408e80dd03160da451384950992191c137853d0d06116455d453588221b6432085cd069e0d8410e42c19eda047406e84f7031600142fa817106d22a341608535006a00cc5e78d0d1526125432f84c30c86191c39b861a8a6b06ac59b870b039e1e046b08c5714fa190475142c1800a31a43208aba826338cc0b8836904f60b04744882d039e1e043bd8b370e8e1fbc3b8812b0262039c22181b902060cf6229825b01b105ce0b88369067a14d4720836902e214d408e843b02e61bd46a74535823a10ec29a8ea9039e2cdc01a86f51ad514d613d82cb02e614d412c847d0f362c64776882d1ac10cf60b88e93059638cc160c27b04b221bc74442a1823a03743d3427996be38242098d4c83c3133c09a41df87ee0f020b8c56502e207840ef827900262e7c701427983be15940b881e106d220cc71f41e186d2078409641df8aca05c40ef81e1002637e20f0c00d002609ec5b387810f423b9c0e182591dca08b4160829f03c21e147be870504cd077e1b48171025a0a842f7848306fe0dbc35c802f03be1d7c2298acd04b637e413c87d90fe21f341c3844506ea0fdc56942798cba17bc3a487790f4606e419e81c704de081c3238435097a0eba0efc36902e20a8435c812d1846309c01785ef0906159400a8df90c56114c566825b10321d243bc87a3037206ec19e8257046609cc13c82c103bd1ae632e85ef090606ac385878b07fa1e8422984cf16c62b3412d87ed1dca095c7b686b904de0afc0028647002e18ee1ac83c88c57120c5d5412d890609ec3158807026204b4532462b84f6120c0d5860d07fa2e741f942a182e21f7c150453f84b618ea19ec80304b10a861b48e3d090609ec19e803f0542201c267812d10c60f22150c3310fb21fc424182a11c7a0cf60d5827b15c2359a150c03f0c1505ce0d58a8a82e30cf4150853f002618ac3c38df906d205cc009811d01ba05c47d187a789ee062c53f417180262adc0b8478780263852315c0dd051e10ec2558e91090a09fc4c485351f4638820b8c27f090a3344788879b0f423dfc77687a70fde05c229fc2a1067a0da429f862b0dee06ac242827f15c21e1c7d184f71a9d1e1e37b848504fe14d472046f7890a06ac53b8b250f42334457a81311efe1fa4222462b81ba0a3c71f836904f6047406e862b1d7a3e8c27b818b1ad205bc47b462b84f606ac26c82cb0a6a1e5423e8b191ad114fe150833d01ba0a3c21d84ab1d22121413f853513123e8c74942a1867a15945748459172a004c0068e15090a09fc37b8441058a0b043f487f11efe3bb43d387a301da2e0c77282a11bf218b43158bb703861bac11687870a7d2e565ca8ae9067a11640d58369178a121413f86f70882216457087e907963dfc8138af51a9d2f1670a8e3f151b116454685ba972b2e545dec0131c112e565748459067a0da474884850dee11043f48e331efe2bd65e2812b16492ba619e8e8f1c260da40098eb90356121413f8ae11776359a56ccbd915992abe15582888ca306ac557433d8ca20cf22a0c45904c6181422085411dc914f60d587a320ce14f2268c7f10f9a1342558c0111a41233612d80da8ca3194408e80dd1eda0e6427b818b144e233453fc005182e190453f42bb85762efa466cf6d09ee0e6400285f500262ac42298acd16c6096c35b801303560da456c8d4f184a38e401a8a93119a) (ReplayFast.packedGroup 6 0x4c0fb81bb1286252c3ba82c1179112ae1e4841107ee0e1c719427388620b62133c005184a18ea10acc25000a09cc10a8e3104ce0df477583df0c750b0615f85610d3a19dc34c8e4084cf0b0471a82151c6209cc23e8df908a60dec22087e90fce3bcc133800b19b60e4c1c28e32858308547188273184a158423582bb86fa3bac227421584e612f423e81d51c7a30947178df90ac20aec71a82c108a6113c775836305b23904287850d09c6035406d8dd100c20ad4165826d136a0bec34f8214858337e47178e3d04e611f415d8e350026098c1bb87cd0f921de43d188210376181c2558b4304e6111c34e8e2f1bf238f41318561057e1a647208677058225ea255c69d03de09cc6128561089e3bac4de85a50b2638e2160c2bf1c5e158400280d1088e054434c84aa857711645d542739bf238f4717826304e638c400982c11c6a11645d583770f9a1f243d18f2310420aec30242c183aa30942b0844d08ce118c16c42bb9bf238bc13185610a823b943138e3e84e709cc15d81d5184a0b042e980d8858309cc15d8561089a38d4328826d05560adc15a82c101fa191c6c684851c7d19460ea8c2505fa03542e9c4cb05b112ae6e8845585963902160ce2f0ac20aac15b82b5131203f43238afa857715842268e3506fa37e47ca83ef07da0a4e69382011c7207dc4a1893f087a2502139c4750986075461282d884cf114c6fc8e3d1c5e098c0028771102206ec30381ef0d3a169471c859303ee25d469380d100f108562d28e3883af0bfc13641d5800a10a421783c483a7001403241c5968e0dd20d5ce7f042238c20b9c1a900621c2208fc2111cdd03b608f8013002209ec08281ab02e6120c40c87490f4603b4772810304b634842558dcc82e7047c0098011020a05cc70481ab0822190415d800682e7047c0098e09020a047c008801306d22eec0d48d211b9a38440b98292835700ec0208d16823f06a408f875310021f3c3ec84cf1df60b02098c45909a1047e1b4811f04f604140d481310ca2000c30683f3166e071416f8745039e074c0eb830b1706128c60c8f9309a23df422c82668263047c13d8105005e06ac0ea8e091bb6073c41681310d521e04387825b0f961a0c2298ff71a5e01241ba41d5805e2a8a0d5c02f023e06ac43884590f1e13440b984131c1106ae1b4811f04f604140d481ab1c12376c747882d0efe3bb43cf881b04b22d743dd82bf09de415c74541ab86d2047c08281a903562eec37a8823042a37346a681d50a7d08561b481a9023e208c2bc857d10561fc4017827b020a073c41681310d061aa43c0877f05ce114c22a825d0e8e1e7c12c8273042a14ac186848520920b3c01887af0f623e1c3c6865703f2174c2b446f58e1e20b40b941ab805e047c13d81051c22378c0e7882d0d521c3c12d868308a63fdc0d545b788260a822c5c02f0f1d115e20a878e842b085422b84408a7f00c4690421581de111418685250ffd06ae69b8bbb0062359208fc1050356120c13d83690352047c29f84a30b4e20643a4870f0f46000c07680ef17063b9c0e18ee504b20a9418b8085045a0b7c10a879318321eda08fc48306d2047c2d3858b0da209ec0d487490e1e1e8c00180ed01de2e0c77381c31dca0a9418b8085045a097c10a879317a21eda2c5c11f090600fc20a83c9078a133c1e5858a8a7f120c13d8105094620643a487a302e603bc12c816d057e37347df84cf1001128e0208dcc82e71c3c0b9411f890609ec0828369023e00fc40c87490e1e03bc773816d0412028c1fb84a30e01047e08f853f0082378a29fc48304f606a440c87490e1e000c0778ee7010a359208fc48304f6047c29f80411a9514fe24181a9103216dc29f8453080916de241827b0e1e14fc77384530b6e1c0235cc1a714e116261b685888c570dac38543fd86da0ff22aac36b20e90ce6376833880f7107403d44f780822a6a150c0411095089e0208dd0835706ac704810506d2089a149c82303ab15e42be8e0f153e385a0e8c1d503a23dea113cdcd182e383402086411c222eec6a68211038a00c41cc82a11a4106ae0d58227039a0da4382827b039a1aa412d82930d5e1902149c00709ee073400a82210526358475181e704222462149c1cd04f60a4c22985b2852709ec0e686a904b61bd423e906107322bcc3e6837507960f1c16d80da844f04140d5827b039a1aa414986b9044e096c00a8ddb1aba18ac0188d2f0c663fdc0b08b2f0aa91ae60208dda8527089c13d81ab039a1aa41318015007e105400383c5007e0374744829308fa121459786b8844f06ac0e680150dee08846ae827b01ba1cdc746822712aa246405c82ad03c51cde1b480070e0b00bc59b46f7835600fc0038a8d007e037421d83691d123a3c149877d08fa12143dd8b5d0d723a4474584530fd518ae1b48b368b530e641af458b888a21643f884a388a614fa103c47305b106ae0d58041020a376c6ef839d199906ae0d58e0919a60e7470641ab840e001c2518aed000e037413d8a8d0dee11f432d81aa85432a1c273874a835708840d583690b1616a41088f1b12aa1dfc776870f051e1e7c40d86cd1dca15e42be845304b60a84315839d19ed1bde5d584530deb14fc3f887cd088a133c55283c68b533a8c1ce8cf48b1732f41ce8d608a7f09ec3a487a301da14fc77244a39c66)) (q (ReplayFast.packedGroup 6 0x20b424d870918a9050e09981411872043406c846d18ce04ee1318c14826709bc61c81410332065477287a10eb6050c63a875f0332065c0ca810d116e034c51d8007005e04ec60082cb0265050e1378c39028206640ca870517d2043451d80f71e25050612d8c390332065c0ca826f0e8e1dd40a080d1115a28ac3828be9000e03dc0a381491dfe28b45178c750ede19dc519414184de30e43a387750556096c27680d518ea0bf40a0870517d1050606a84ed033206543e18141058222ba0a0c16102c606640ca8007028204ec0a18a3d14820d9433b86c114891c160cc81950e091dd612d8199032a04343afc70517d11d1e12d8c39032e066c0ca826f18021d7c06780cb0eea133c3bd8135006600d43a38bc1179a02ec446477b8eae1e747724775980230e40cb8195089e112c2fc81ed00c231d41658a688ebf30e4600825b0332065c0ca826f0ebe22b4515874703da3b943d0875b026604d416584cf17c631d23afcc3901a20bf47b3877520de1d7c0f6844d0ac22e6a3afc19903360654457875e8eeb30040cc8195089e112c2fc81ed1eee31d23afca070e97017c003474981ee28aa3a3c033006a2f0477b8bcc8def0abc37b46fd839e004c3df8c4d0e8e0e0c2ee87cf09fa1dc40dc82e70aaa0124210823707aa1f843c881f88daf00ec37e82d907ba1b5a3a3c7bf0b223132299c2ab0a651d0e1b6870a8e6f3bcc63d470988da17cc2268add0c0a12a2382cee50e86039a28ac0d301b214540b547018902203237bc4c11de9019633880648deb0fdc54446839f2a13c2340c4bd094d19fe16f85868ccb10e42f546518c4e362a303c51902d5161e14f87b68b0b02540c544e3821a03ea255c251018911be2f9844e86830c94122811a852717c430e861709920adc33542678bbe08562d0859d0606081e28986c080cb12ec367404580ca01142a984aa80cb10a4022c267008a142410a8c25040d011e2848c04808b099c2678c250682011423e82931c6a11143f3877100ca0b64286804680cb099c0228c25000a0192149c267008a0d04612800509be0b64032ceeb00c906961cb84a4808f138c1338df91f2a143c2858e3105262a62022c34109c6099c10a8c251bf215840d28005089a38d41b6846f0c0e38cc83082d905b60d7c7ca850d052638c430b801303761ddc3b887cb06ea16141db802700ea349c77c8045008e22322c2c1a50ade167471c87db0b0e16144f946078c0e0fdc2b0844d1c6a0d0413384cf042a309432886651e7638fa332c65d16c6190c286868705b2102453a465186fe181c1a08267184a0d7c214863b86fa0eb2303c3410957099c612800506be0f12237cc250682099c06a850f05b200141af8064868315841a08381897a11321a0c4bd1c6a08542b0860504d211bc30b854b04ce0d0432186470d0e0ca427882890222035409f80fa86830e04088834088df08542b084bf0cbe12ac226846e8c0b2df430d44e3842a096c271863b08e62df2271c25b04ce3094002835f078a10a416c82db0ce2036a237c3811c69099e0028267078d0a4e6fc800503de01e42d288d884e7059c28e4267800a4164133856108a238d4139838105260f2c10a8c2509c60b643fc863b042a38bc2b0826f1dca1e843e5846f0c360aac1458111064e03ea237c2151bf2114c237865089c70b64255c665099a0d0607e80fb05830c9c1454273852615841338215184a001413986050c8509ce1498c25000a0ac41608e2f0ac2099c2288e3506da0854002865f0c8e09bc194863b1dca1e6c3cf8ef306821b9425582670ac2085432f86470652114471a836d1c5e0b04137863b1dca1e7c1a086e51c8209cc271860702ad18ee10a856104b611cc30d46078ac2099c2288e3506da37e40d280050f420f2420a906507d2353c7188d2700261c1a139c2670ac2085432f864704de0b0436382731c5e114471a836d079637e400282590f421e743cf87cb1e9e0d04720867f0d0215ec21e8e391fb241947184341842a37e435b86d91c720d0471d42c184e60a4c2b0826708a238d410a8c2513c227ac21e89d7085e081a158d0591f6509ce1498215184a38bc2b080050d3a09cc15f82c10d32390427182cb0cea37444f78153037e2f7432f86f484e71a74149856104ce114471a8c25000a09cc4d28699135210f47208673134226e482c84c31f6509ce34e856104e6390434983230c0e1a741398e410ac21a4c191829304ce0854341863b05160aac15886188c7708542b080fd0c76309426686f5885e0b62341c69d04e639042b086930526099c1e58215184a001434186050c8d1a0e10a8e2f1bf21584137863704b2185c3d084530f9611e4328cfd91c6118ee30c80cf0c2d181e2b0826708a238d410a83810c0e186455786468c0f0a4c10a8c25000a181632f86ce870336347178e3f051e2bec1c042738ac2099c2288e351c5e0014337806104e6053417b82d306460c7432581011c7e2bec6c68381890a2622139c66f0526158410a8c2506420b4c17982f50c3a186426283811c7209cc2cf438188a608541c084791c610e062bd83cb070237e22e9c06105a60c840a644e39c5e001415f82cb02a23742149c5110a96158413384511c6a30946fc83e507ba0a4a133c215184a38bc6fc856104ce152c28885170c3a096c1ef83e507ba38c471c8d270402) (q (ReplayFast.packedGroup 6 0x120c3df401785ae005a42fc03f20451e9e01f87a690b3068c0ce819f159629840278a148f4f06740d1809a802f005c0ce819f0aa21e9c27840638f5e018a429c84b1785018e0d1819f10a6018c5e1485783d62f3a429c357069e0b4c61d8017169e133c41981a3033a310c63b8c0306d2004416584ab179e00fc0f58c4b013a18ac1fb860d0f421d5c12c8a5509d9212e0d1819f00c520d63bc85da8f5f06740cf80410f5e0532419c6af17d520be52880e116a1208e283885690431c7436a481b839a3eec0e1481589b21efa408c36b0382203677686fa88eb203423a8c2c901b07340ec8c1c90170024383478b8f16318a3dfc36d0f7d201e77985389007004c0dc46af8d5e30ea3d7c4eb09de1eba3dfc7bf08891b461b586d08f0b141c5c046af90061abc0ce819f03421e12401c357069e005c168819d033e01040a647ff833e068423580d48fdb002c0e687eb8f0606e23f0c45920391ec65a1800b0f611f6e25c87d58552195c3e8c81510b91abe628819f03420354357845304b606740d080f901f609bc23e8b6a8f7f000c3f847b18a0e1e823d7c2d5033a067c1ab834f05a61e9e020814a8da3000c368479d8906121c64b479594a229343118a528f27193c4db479181c6039451c478d8706000c3ec478b86ba0d5c1b0834f042230a23c3c16f033a28fc56f478581f6111c06a47838a0e1dda075cfc701d51c1e7e387068e873f1c3a1477d9f8e23923bdcfc715c11dd67e388528ebf3f1c54a475b9f8e2a423a5cfc720cd1d1e7e38ef88e633f1c41a472d9f8e20ba385cfc70fa10de67e383788c573f1c31547059f8e288a381cfc71e491bfe7e38fc088b73f1c22d44059f8e101237dcfc70dfd1b567e386fa8c1b3f1c38146079f8e18322edcfc71045157e7e387da8a8f3f1c2af45399f8e206a283cfc70e15000e7e3800289db3f1c51043d79f8e0f5a255cfc70f2911d60ed81d918250fc61f8836106ae07f2200cfc7080111c67e38a8e87e30d5c1b083e903fd0d0e1688016866f11c423a82d8860313145be40ff898e03fa134c4c9180d06a626084c70899069e25d851305b1064e19380fd0315059607e818c8293191c37141478a8e0d0c19b85390b5a176c7ab86d4828722ec0034141860207f205ec8f9000d0236036860680af10e4255403980722fa408680bd08a606640cb819b032a09bc06c825b182a30e477287a10e5a02344578a07000e06a40178bc1001e016402b83cb03de07dc62d8437007e12ac2d0408d84de023405e845301b230e412d8ee50f421f2c60a826b055603540c983270282046c0a38c4100261aa40e3802d028609441ba8bc107960f442d08c5a828f03541be83a1074a064c28c82d881d71c1c54b40bd84de03ac62780bd18723054046803917d2043413480d908f231041f887a11dca1e040a48bc1001e069c1b68c2302ca051c276828b06a614543c18bab03062bf2276cc15033206541378349064e07f451b81ad03850fc660a81491782003c803426984de30e40758c4f017a31b460a81491782003c12d8ee50f421f2c3f78441090231241c983771881052661c803917d2043401c8be9017a059404680eb189e0db40a48bcd03520c9c145826901b2034c23c8161182a310460080130a0d06a60cc8197032a22bc3a58a2a82cb06640cd8195140e00b40a7c327167902f6046803917d203ac627836d032609bc14282871f8e30e408680bd029e050e05f814304d6046a0a7c1990336222c5cd4149821a06640cd80bb006f00dc4458006817b064c0868c150332065c0cd8bc1001e052412d826b1dca046c3d08707179a02f450480d1140905260c9810d182a2f0400780d901a611dc23984791882051c08d83051772079481b802c828f04340698bc10332066c0ca83550a2a051c126888b1f22281a0a3c02d017a0ddc5e689090f990506180811b048e0502046c03917d20234229810d01b2035415582fd04d904ee0868be8811b319c61c813b0119050e0b28aa6811b00e45f4826f18ce30e40758c4f021a308c77287a10f321fbc4088441088611f40468c6d09022e3c6248091873a3152046c0fb04de30e4772879b1dda1cc40cc8197033606540a18a05115a001c048802f179a3c6c046808f18c208241fb80411fea17320a1c4cf04de30e4772879910221e7c0d4836d0286051c5948161179a2f04018860d001e30520a3c4cf18ce300426c8c750bea1a6434d869d0a360c147fa8ca902d61b1459a83f11881050e09e82f71ecd0506124802c807303ac627826f007200bc0a08c410286004408a414386da050c0d48c2282872e145c1414187263124615813389061d143ea8384822b00ec5e0403984de308c01c8c6718722e0c7bf879b0b76305201cc26f17063dfc3cd803904b63b9461c403984de03ac6278b831efe1fa43cd80dd187200e412c80db01a60afc2298479022a110c6208289099e0414193814f180100e613780eb189e2e0c7bf87e9032604cc01c845308ee11cc220900308fa312483082d8807309bc6118b831efe1e6c12c82bf01ba02e41478741101e20e4144832702a630041658c7520ae00e456e8c5b18c231544058c148267133c221844508a611f424180d91892045c83082da81d706640ca826f18720504099814317d230541318c670be611b4226847d01d61d143bf8c23051e) (ReplayFast.packedGroup 6 0xc241a38659046e15947cb89f28e6b19dc6f44715936a26c42fe89a08d7b001439d80d5056a09b417984cf02a2158428686990a3a0b741aa8349015e152c1ac87150e6a24dc4da89b113421bb425a8751137219cc35e4751800a133c1e4854d0dca10542de80c5031e26b444c88f9084a013441847358252379238ac561099e1a6446888e911ae19dc35ecee11c5607dc6a0450d8a1a001428b83c68b47233c46a81bd11a5160e68d81f71bc109ce01581e2849301340278938815f092405785170a361af43c3424985f61cec7b5835b056a160c0fe40af85f61cec05784cf0b4609cc12445a387ca0f9c10040af815e168c28c850b11c5168e17d85610e76185c002837d0492059c3a880750b460352057c2fb0ac21cec30b85fb000a055406a80af13d6142c7ca82490ea201d42d1c59d0a9a152c013856f076d09263c58200815f05543c882fb000a0ce405785810ec61d9410087350e2a21cc3a8834d049208fc12581e90a1622844b189e70cde168c169807d00fe05440c789068f230bec021820103fa0d6c125826d0d7a0f942ce478b8b3a092c0fe478784021d460028075160201e239dc0050ce11b3e02a8d348d5f23a42c988da864315640ad8937023a0c8477141d7897a130c2b0894109920e6c265894903ce22cc48b80d903ae1fe432389350d5e189c0718567199641546c541d7899622cc264894905520e6c1c584c3127e12b42a982ab0d9e037407d83270516188439d889300320424785885d20e20a444a585fb03ad1cee04a818f0e9a030a367c561051e0a2419486428d5f132c45984c9129225042b087f90c8e24d431380e31b891a9e6708d0704fa33f2320c56500722e9460881d9174518ce15385670cb102de11e80b6802f11ac00b45c1a0c206822d4c0050ac5156e01f803b1a21155e0c180fa8a7b3b9c7a480ee88ef17d450742db86a60acc28a406d82da02542168585031e0d241a5834d064e031c0628c8d007610b406380c508ee10b406280c708fa04341fb80a500da133c02383b901aa03641be816705b6096c1a284930932071c2ab4477821a14f40b380d301aa11dc136406d80ca0f1c03680d48aaf155c2ad8d5d1bb639dc743803500261efa2adc3870f9e1f4c3b887330ab6357c79d8d688ab7023c00081b88aaf382470a8f3b1c1514f624b8397034114d606980d504b6114c5b54017802e1132299c1c11e7e0e1a254c63309ca068215dc00d0bb9005e00b82ba866f005c19b41a7802e069a1a0c0170681019600b80648563005c15844a5802e1b3a023c017008d11d600b8532881b005c83943eb802e16a21eec01707d50d8e00b8a7286c3005c206435f802e2a4a1aec0170b810d6600b83dc86af005c29e4351802e19021a7c0171e8d0d1600b90388687005c77542d9802e0d1216ac01706c50a3600b835e8407005c1ac41eb802e0d420d1c0171f65068600b82d88237005c08d419f801a1f7a096c01708220b64289812c833b0f841be412d8b3a16941258f1680d300fc353405b943e016a00bc7af002d018e410801a802f018c1018c03025a155c357801709520684789803f1066018c0cf81a300d207ac39d819d051a1e7427683f701390a3600b8c4a834304b4637812d0aae1abc00b84a91e2620cc146873b0342321c1b684850e961fc45bf8c64834304b42ab86af002e12a47898063033e068c03481eb03410a364198063033e068c03481eb025a005c39d8bd517ca121c36841eb85aa300a0d0c73b10661e74368401786ae0d3c1a180170d5e155c09684e9094e196c0f5834f06ba0a3403183930ab60d841c885eb0a6a078c111875106c20d740f18833094a11d40d080e501c628d223ac1bd08ea2e9a0d0c833033a068452480df15851d462ab835d0cd60d3c37388330ea229645988b51162a16bc2b38c9c8ea3155c1ae866b069e1b9c0ce875115a22b9c57285af0c4632b23a8c55706ba19ac41981a101c220bc3ca8a470ace328229ac833033a068429a8a4f14ad1296419819d034212944294535906606740d08a5701ca038c52144a5906606740d0879085ab00cc5e1401786ae0d3c431801684071ffc16a412d80c61ffc357835d069e0a2439d88330aae156c1b082d50a6a087c101836b06fe12943d38bcf0832300c3c383fb192a30cc0968c7c8a6b1abc1ae835706c20d3c7b68265000a1d440f585348407080c0f58c4a84070d841ab883300c6067c0d1806917862f3c10181fd10b205bc6014203979e018c0cf81a300d22f0c1ab836107c2080c6018361069e087c41981a3033a067c0b7878b142e298c0268ac690c71ffc031473b80c6067c0d18069182e003c5e140638f5e018a2a8c3cb0eb50fc6008840080c7018c1f885570ab6154439d86d707e91cee431806307d2310c39d801300222efa39dcc4306d2018c1e5873a90c7300c019806307e2155c2ad86d717850de61b483cb06f1215e2bc854690a72b5406f8a4a909715ec2a340639886018c008801310962efa031c83306ae0d84429804310ae018c0b781fd10b1018e03184f71805215e03184f71806215c01f8bce90af018c0d1819d06c20d3c5ac885717ae217c793485790ae20cc43184831895218e1e384cf10a600cc3df473b833e068439d837890b321640d1819d033e218c535804d1439218e0d1819d033e01540288a0c85af)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cca0aec30f0ac2148c09486d311be09f421e884881930014141804f0a1601e40a8850d11d226d44f581290192280433d8de88193143439d89d7009e142c4f58005050601e40a885610aba26d447481291bba10f44f08053024a01344548043046a185c2a6854b0c6a2aac37181bf094e0d3407c810d019104960028283009e142c03c815100a615842ae850d0e7608d430b854b09e6049447489d7136a27ac176812902ba37740f9875d09aa10f433d876713c2280431a84a70dc606fc06e830702fa2442092c1250506013c285807911ae238c33b83e71a7907ce0028283009e142c03c81511bd104960928321000a0a0c027850b00f2054402985610a1a1cec11a8617056e17ec057854d0a9609ac19c85810b1e0ebc4d488f902461b5c0f943af800a19dc33a89e7120e27bc09081f300e6094408d85e9065a16f44b180a31396022c6a54321824a0014141804f0a1601e40a880530ac2143439d82350c2e0adc2fd854d04d60ce42c0858f075e19dc33a89e7064227ba1d7c0050506013c285807902a21584286873b046a185c15b854d135226b433989b906433fd40df832f16c6046c3728f5f04a20b1e2de809e824b014c17782350bf613cc3fa4053809e142c14182350bf61434057894b024a014a03cc00500f10496057850d12960a0c46882f1009e142c4a18561046a17ec27980050cde2d6c34981e905e60c8c43982d10eca0c840a64053800a014c49b807985e6174a029c94311a219dc0f4812510e5013e141850d015e1cec2a680050a3a01e42d283dd00a624e44a588d1126e0b1c0278893075e16344a282510ab217a21d7c4e51cda3ac416584e71bc10b1e057850d00a6252c14188d105e20f7449b873b000a01e428e82350bf613cc38a866f0fe9014e1ee80af0a1a001414180790e76147402988e9138a26d402a84e50e2907ce2c18d1680a70f74057850d0b4a00141418079046a17ec12d84f305de0f5446d899b075e07cc35a8d351d6221d4029819705de1bb40228e0f1cda07c416383ed965a072c13886a883e70ebc1ee83d513360a0c46d84f30e76143411a8005015e01e42d283ed05de1bb42b086170a9a163c4e081f3049207dc44d8e051c2e094402b82cb1f2e373432e814b030e1b8a0f9c99b1a7a1af446d8197000a01146908d2b03e60b2c2c1815d02961d940df83470c6e09c44c143d58a1a0a0c39d851d09ca164c39d850d0506001405780790b4a14741ee8eb10d5e139c1ea82cb1cd90fb62b0869507da164c75887350d9e23aa39ac5930cea1abe36788d687db266c4e486751d6234f40fb8e1687bb1434141873b0a3a0ebc2738060875f143439d828309ca1472141c5190a1e00141e34235800a08d4139c5190a1e0f1a11bc1cf161508d6286873b0ac2035415a826d05e608d42728698846b0a0c11b873b01aa0ad413682f305ba0d541a4850d015e001411a8f9507de0df41f689eb02a2250c4d486ed084622840268d350d5e34f211ac283046e1cec06a82b504da0bcc16e835506921434057854b0ac20014139855d0a1627ac0a8894313a626a411a83dd00e60ebc48381211bba37a46f284590d3e37d21d7c54d0a9606340c78095021a03cc1c583ae846b1bb421188a1009a08d469c87350242241c0c6810d01e2078c4c5892506120a6441347359a3a116468f4423832e153427980c9021a0094144818d124a262c483823306120a6409080ac84e70a0c39d80d5056a09b4179850d015e001428e8079084609cc39a871500aa07dc4e28e130d3e385a38ac7151a791cd64da859313351c5669582cb09ce346a35ec2c71a551abe34f8d3884e7108c057850d0b4a001403c82830e76035415a826d05ba0d542a684f31272252c49f858d128a3e5c2f485650ab202ac3b08f8704e615bc48b8949096a17f480045599272013c449885f0189108e057850d0b4a001403c82830e76035415a826d06aa15342ac89391a6a013c21188928ab302bc28685a5000a01e439d828301aa0ad413683550a9a34d402680551136108e01380c8850708dc39d80d5056a09b417982dd06aa0d2428680af000a234447188e911ae142c7ca86ed00f21694357828309ce0f52141c11d05050f562c18dce8507035446d84f304e6233c1198559119606541868283021a009c144888d11aa108c028829907aa1f743864283919615342a580c9075e22341418051043a344403f88d28ab315342a5818d031e043481383ae846f1cec06a82b504da0bcc2a6854b000a133c58380050e76035415a826d05e6133c0a885610a1a1a641aa8349046e156435e89d70cb2268235ec54b056a19a413682f30ac2143426786990e76113c35e89b5025237746f4843d0cf6278431a8a008d7b152c15a866904da0bcc2b0850d099e1a6439d844f0692001432c86bd024602f40c6818f01e603c432580690dc91af66f486731372379431a869f134a10f46fb465982521cd22acc005099e05442b08699089e035447488df11ae19dc6f4812f1196063408680f303c62384467843d1cb238940e68d02846f001439d80d5056a09b417984cf02a2143435e823711ce23a42fe88de846f1cec28682f30e2a15842678699089e0b741aa8349015e15340cb81290ab21d843b28f870e6a252c4fd89d70dde12d46f4867b14021b8c3108ddd087a27845558991053a) (ReplayFast.packedGroup 6 0x2a02393c1990336003400e872707052426250865a91f305bc57b484d8c9e121c13f884c87670ecc06384330b4123a601880a710d721ac37d48e582da11f408048e3807e406246fc49b08a2236622690610a121032467c23305ce0d1a45bc29b01c6041a1afc03b06bd11d617984749167109c0d048ad899219a2454c03b06b922862628b8885870b0c5898cd0892317dc227844d09be12440d0487585560a2c1a4826c906320c40e045e38db22d4c7bc85e3192121be28c80d490d304341d6c02d086e0eb238cc71901b1218e2e488070b891e4e13e879290bb0d541ad826c838b07340e24859839e200a429c7d70f960e0c40e837490933ccc06a483380ca113a418c083003d20be83081a2904f0cbc0c647a78a521e9a3b2c5290ec9208612782ad02351bb6376830d1e310efe0b583bf00ed202e37582df0cf630d2404c531011616e456b452f862614bc0c0422386920d54111423f9f4208fc1a48222900f0cb437147ff88ca0df23fac59d20be16823f2c34d0dc51f7e1c6846508c206822d4c5a906a118fe25e81a0816f40d431f80b68fbb17cc7f2408d860a02323e9c60f0cd9198633081a08f5f198c0d0417f861a05fa2cac5950bd11e9e31186d2896b183c3344339896a0ce23cec43d0a3e1a8a3ccc2bd099a3d8a3cac0f103191e46288878b885e06823c3c4cd057a19a23b2c6290da502de21280b68ec7382474581f71a5d1d4607081088e77177c2e241eb951207ac832473586d6201c63d4717801a004465947158992168a36bc4c903411af635e8bfb19951b3e4ae89cd0b5e273a35ec635050233fa1eec3dd11711ad616f82eb13691abe2df821e8d53396c0ed8e008ab313242ac46a78992165a329c1d50ca6156233bc27d0cb336b42408dae88071f942014653856e0c02328cdb31b16098c6e4463584fe09ec67345e78bce33222c1c5830d4e179e66081cf1985160e2ae85831b02174e0ed8d928b0707342c145a3885206822cbc4290ab1160e0ec827d1c51157640481cd03b6391a2acc04f0341147600283c48a1b04846bd44e7923206b449744d5923a038c49144238846262406f89048847038407188f687df0b8c090904087db10dc0d043e79b1e36542408d9087bb22c40de88b487ab05f438b86d2875f1bc411d87b6870314ac29889e486731804151865686430c7478f42ef900e0e0a141c56105050bb61ca81a08593158432942c782220682162c0fb046a04042e682af06520a2a141c4c3070109ce15580d8846b03ec794810083e70734005881083e315cc0f341cb81fa27544e888bf130e038c32841938326063a0aec2f905a504964dc85b912ad03260df832f093e0632052c11f1ad9013e02780050e76029205fc4e5078d02be73682631d59029613980da804b00940f140738606165c12581fe80a700142e9404f82ba0494027823501922d6c286873b057e0f2c057825b00a601cc2cf8d351cda0fbc12b81cb1cf901ce0298125009e08d40648b5b05e61584286873b0c2e0adc28586930646046c1688283015e09447c583e51a69014e022815d024a0a0c002804f0a1608d40648b5b05e614342b0869306460b440a6873b0c2e0adc06a811b057e014c12d854d0b0201cc69582570f321dc40528803037234b40058cb70056009c08683a703e606d412282c70bcd02960e681cf196e34cc086865d036a01a459c4073808a057439d82830ac2143411a8617056e013c0648b5b05e60354081850b0d260c8c08d82bf00a60f2c057825b000a0fbc03980a504a2093405f81f3039a33a40f8825683e724ac2c7892683e301143cd871f039633ac0e6800b0035072e3d087cb1ffd0576092804f07ce3482092c73b0506158428682350c2e0adc02780c916b60bcc28586930646046c16882bf00a61574057825b01aa040c002814d0ac2185c02281251c0a382c1b682570f361e847bf815d04f6360c0c1810d1a9a202c669415d82da040c0738d8301e603c44c4898b087a261a092c045000a05340b6811d001e07dc0928e6d1d2e0db412b879b0f423dfc3838d6303062ebc6d041258ac21a4c2fd859f0bc20944122824f157e18dc2d1804d059222a2064c053009e142c14185610a1a1cec11a8617056e001403c8151024a010c06486ed05de05740f981cb03e219dc471804d11420b1416581211c0a241c0fb80d51fea0cbc04a80931cda1b9421185e10b910b16027850b0192072c0f886770506238c092800500f2054402982350bf60b142c082c8858b010c16241f18506013c285805300f20494064815d03e6010c00281510ac2143439d82350c2e235c026889903e20f94162c5831b9907c64d48043000a048c05e8ff5037e0cbc04980950c6a18dc0c686e50b920594086815e83970a0c027850b00a601e4092800502a237a40e584f300a6032417782350bf61ac443a80050506013c285807902a204946f486ed04b6011463a8e751c2e0b1400781f107d907ce002815111d627bc32c89b882bb0324141804f0a1601e40ae86750ce626a20aec05301920bbc3768125000a0a0c027850b00f205442b0855d0a1a1cec11a8617056e17ec05784f30d6221a443a88771bd205740e5c9a911ae01340918899017a001403683c882bb158430b830f008a31d473a8e171d3e07c40fb815d165a3ac447181cb0b3e013449288a10ae2)) (q (ReplayFast.packedGroup 6 0x8e0008c490036313c24e8be908fa06640cd819501d21d0438e801c80030004600802317520124620801b189e1c9c1fb88248003066402c8023175200040cd801d0e3a1f3c0198bc120360582011c02307ee016400d8c4f006e20946004037805e006c6278199033600cc01a8bc1179a02ec77b888b078a15840d483588047016400d8c4f0332066c611802309d63004019803517822f3405d808f006d008e02c8c39184600bc00d8c4f00462fa47788007009e1292011c01b189e065413d8c4708fa121c0118450811f02ec01c819b1dee225c61c827b0275018e229844a80b301645e08049188206640cd8195127e04d4630806317d2030c5d4801d0e421ccc0b083f7082a023c5e6416183320124620893f0336007438f87c700760f141e59050826b04d45f480638092310449f836b033206540318606826b0124620893f00b22f041b581990336030c5d4801d0e4e1c941fb8f4510ae316a061c01b189e01645e088a918ea00ec0248c41127e0dac01c8115000e30e402780c3180213ac25241158926044c07e405980923104008836b032e066c0ca8115179a059c23e81611802181c36a84ed0eb21ca41fb813500b2133c1e5803f078505860b3847d022a2f340248c4100220dac0cc819b02c2114c0f086f71751078601c8199032a181c3a280e917d2060c0c7c10d01f1058608a8bcd007a006c6278161108e113a0b3c01b189e063c2298166831f30e40248c4100220dac00d8c4f032e06540c78c010186181c63a875903c22f8a0b0c01b09d6313a08ac3d700923104008840507ee0454229801b189e065c0cd844702c20f021ebc36b0092310400883d71802006c6278f1318ea030c61c440586d6066c0ca886a87af0454229818f80923104008801b189e065c0cd8fef02c30f2c02c872f06e504560248c4100220dac00d8c4f02c213ac225847d104a0fdc08a41619802058461c41679872059c60084eb0895059e0248c4100220dac0b0c01b189e030c35d8c7482670f2c1e040c3832e065416583d68093006c6278199009200e41d38c55074a005c2fb85f318da199c61c8c671846193c426827d17d2043452840499752006c627846b02c2006c627804908fa11342fc8c7506d606640cd8009003a1c7c392871d0df6212c3e7802f18b61bd41c140499e562f04004818e804717dc636401b833201245f48023032a006c624813301d101260248c41003631240118c2301862e34027842f070a1f64387892b02c5030e0038023003631240178fd1007e2f3408a83fb07ee31842028ba90186114c0b344058072043407c8ff51e5a17320b3c023009231045e68167005e00c401a8bc1180207ac1f18c5b09ee31d42bd840482cf006c6248c2300460124620811507ee3f9c5e08009066231e2061cba91fba012462080c3001205867958bc0822b066c0ca808f1ec20e1a061c36d0332066c37d871f0039008e611802304de00e40618ba88047006c624848317d211f464680228187066c60a806d8016206a011cc230046249c5d440239752006c624836d0332066c011871f0e3a1f3c1c183f7182a002c036802f0df501b63b9804918822a2462d8fe31fce2f0200dc049188206640ca801b17d20e4c5d4805f0e46018e3a2897480bf06640cd83910186008a00dc0491882018c00d839101fa315413780391752308c0cc819b03b22ff47dc8022803701246208393094231b403181990336065403680f7088a22bc5038007005e017c00d8bc080db018c0cc8115008a059c45c406380c60124620819b032a043408a8c1507222e940f388ed112203cc036838a822b001c017811500372ea40248c4106da06640cd80090df61c7c1c8801b0187146c62a4063809231041b68195021a2ea4061839118aa018c078850302c22f043a48fb5179a2dbc4744749832a19040f388ec82c3065c0ca8f9d02c2232a281c00b1829018e0248c41072231541b681990336308c0ec85031f3a001c5e0802f00c5030e0868049188230e40cd8195094203d40798c6d184609f447b8a191f3a3ed41c680c280c70024031451b83b2308a281c04f20c2058e3fc81a08093308c0b18ba906da1d246338c15033200340cd81cd00361c7c3b98b7103de200c12d86fb005e1f1c28d845306de140c63685ef1ffe0f2c0248bc100ee2b743028b408a07058c281474982c62ea422c851b18291bde797801c8c631f347fd451b801a06640cd81cd1e5e006a281cba9001a06640cd8c15039a006c392878102ce070a222c199032e065437b8748831f06640cd86310039058e4a28be906de10ec01c816318923234086847d031e114c22c80d901aa319c12d8c15002640cc24c84451006071c1a288690a362d8a222c36d0ee61ddc77987ef0a0e0e1c222802f07ee140a3f3c1c71085063e4a28be90072323423e84410fce3bec60a8013128a2fa401c8c8d08fa058c6248fd918460f2c2208fc90fe20fdc198802f0789058e01c894517d232344a28be9094231b460a8039033204341ce8c5502c6308c0e78a4702cf09f461c4163821a058c0cc819b0052222c65241638072043407c84970332065c0cd839700520684502816702c6063c16d834d03c925d60738c2304f630e24a5c7230e8a2e0a4a2cc2301da30e249fc013182924ae01c8ba904de070c493c1cd182924965a985cd048a) (ReplayFast.packedGroup 6 0x236a059c4450601009e01386a71f1101c62cd80710401009e00283c907163e240a284450ac2192c31080050cde1a340a3830706920d3414383250b9a028c01380bd120a245447f88f311e214a436985b910fe1e9403d88ed045a116c0008c8e80f7194c0f285650ae201ec48540278ca6009c2ba81e4804f0e040ca85cd088a05544f289b9139e25fc496896d05be0a7c116808b17a219fc1a387670baa05fc0c0811d0242038447588c920de1e6402180150166009c4554155832a1bac202887702aa05e44a98919068208ec119896500e624ba0bcc08b0b7235920aac99f12ee24844ae822d0cfd051e0a2868d1f12111432985610c961884337828901ba05540a38195070205e418e86eb0636101444088770eda060403e892504421ebc37b8305023608a41a086a9133e19fc490434192ae19fc48c431d8c4200144dc89cf12fe23ac496830d05be0c1414f831d00e60d044b680a30dea022c6a6431d939e06545a989f9075e1d9c0c0807d011608844b64179828e05147c486530ac2192c002866f02f2273c4758305023620841208b53063e25b4051808b1ac905e61c085610c96194c14480dd0c42013c18d840510fe22043d2876d030201f47d287af060a046c41084e30452093418f81e70aca197436285810bae228c04089cc828f3e240a284450ca615843258621000a19bc05e8905122a232c47f88f3061e14a418286d3023621dc0a388ed104209041268b5301460c7c478888f010635920a3c2290dd60c3c33f819b0c82051c4478251121505562b0864b1f12194c14480fb01ba051434684450c4200143378155032e0f54375831d0a5211ec2b780bd061e1b4c43b817901b515be310866f063610140908881133e1db4354818112ae01f4492822082f31334329860f0fa6033c0bc856f11e623b4485823b0cfd11ee337862101ba0c74294838b000a0ccc05e82e3061e1b4c43d8f5509c6056c282850111fa2cbc48043d5828a15843258f890ca60a2407d84cd122a1a344dc8121061a0b8c2b0864b1f12194c14480dd13ca14ac14689c90a0a410218ec905134a048419941458ac21a4c7c4864b0ca61a5418e828901f61334146814486670e0418d83d4863f1b3c179cfab0b7216c44fc41458ac21a4c2748f890ca6158434a864b063a0a2407d84cd028a0df45a4866d073e0cda15bc6f51c2105167c485610d2a192c18e8653051203ec266804f028a2b240d0906109c60ec20a2cf890ac21a54325831d0ca60a2434980fb099a013c23d814505e60bdc06d41458ca609b4168814501b50a4e20781a084971bc437789f082cf17c435b861702ce1a9c2b141678666059c17d85f10d6e185c15b82930496046c2f58323063e15bc2e68f168bd71adc2f886950db61b742f586630bca1f0a2f5c5eb0aa619aa18fc32d063e1a522cfc59f1aa90a4e2f886b70c2e0a4c33185630d6e1674027878a90870c7414542938d6e210c1494847865e028a421c6b70b3a17c430b865f1011206e045818090130f6c3f9c3e503411f460b6847d0846039445c47af91d6234c35488dc8f2f092c2f5459f9a9235446a181051aa509ae1f4884882cf2ed435b859f086217c430b8333056e158c027826b02ce415c19182f3023617840d0865f157d09ae2f88563009e2ed435b859f0862185c199826b0d2a0bcc3e887af0f2d1f460a281a1099a03523cbc43105a20ee43cb831f0b9909ae2f88bb50d6e167c218861706660adc0d086630cbe1f4436e85e104d6046a3e8cb450bd51f0e0d0804f0ac51e5e5d885ea8f27012c25c87d08eff13a41e0475f87c23e623a4c03f06a11d062fb845087af0f5c1be473384820c9410f472f85b20df2394c09d0f2e027a393c5f70ac50dce3948efb00ba0dcc0aa904e8e4b0f041e2804109e11c8e0498f2c8e43066c409444585fe1112180c04f0602068237bc97f12ee23cc35489528deb139c0d688ef129e24f4354c3171011093e12781e48ccf1bac61a42bd899a0af43354611839a073c678451b8a061aa46714503839a073c68244a59c161fcc709445b8dd60c3c591867e888b0adc308826c880b0c6c36943d987b206821ebc429066d0cce2f88b1c84ff073c421427986da157a0f0c21108b5059e2f8827882c30f04023838a827717dc46f413588d6112a074c999002d039e1b5854681872c4467a40bb807e0d72048c69f11f1023e2f9801680bf01041ae4059885210dc04e402380221d7a00dc0230002312400d8c4f0332065c0cd8fb720c201643e1844d089631b42f98c6700be1c540d083990996315407d864f1462282c09f80950325017e00d8c4f0046016426f844a80b301246208039175200340cc819b08a61bda01cc023007232345f48c2300b22f3461c8023000231240cc819504f6039c3a2877f14fa196c630405980023124011838b0002104c6244049800231241c98c2300460004624804917d20e4462a801b189e0ccc6338ba908d6006c62787c318721e4c63640499752008c0008c490036313c235844d0bee30e4636827f1296017a011c0011892008c6208049175201643a0871d00bd01660008c490036313c24e8be908fa06640ca80e88093008c62080010726312201bc5f9002d008e49f80011892006c627849d17d2126c636847d033206540118ba901d21d143bf8c23182a0a040e181cf0121))) (q (q (ReplayFast.packedGroup 6 0x97c49b8885068204ac0d8891703f3138c0f141b1845a116c0d885b50e0905e612e86eb032a0b9c11581790f6e08445b241d19c1212047054155808a06544a7897f05ce138c0f1892d035a30640aa404381f60a8c06e80450702013c2b083330672032c0e882df0682047483784e3019a010c0f1861b0d8a16041a383af064208ac0fc878910ee1d9c0c0903100fa08441d98b7911550ebe039854f0aee0ec21a3c96d0c4625a21a0c17d175a0b3a19cc333000a052c18e812111d6188c47343339372188c4d8431d9bb612046ee41478fba051a180c7ab0f6d051e0138107051e08d407283010c4625b407d82af108626e43778561089a1a540d484b505160d34183807b032a19bc43a84e303a2078c06682df125a051c4754301804e15842268107051e03ec15788430d2a06a425a828b069a0c1c11a80e500f6065433789b113fe25a437587dd10ea138c0e881e3019a0b7c49488e7028f08b433f81210f55041e072807b004e040417f82bd0ca60c042628669020e0c743ee8146863b12042428d9a860315842268147090212140838d9a828f367424387d1028e3a1a0e8c97f0c4625f2052c02701ca02940e88301020203ec157828b10860d3418e80451c0a138c0f18ce9039a24b431189288643253c3118948863b158434a8481099a12d42268e68860312042438561051e36bc17f844d057a131432987dd0cd1074605280e500f6009c180828f03a20bfc15e81470fa2365a17fc6230c4e265a15ec9ff0c52263a0e8c28f0ac236b40e884850fa2265c75f8623089a263c06782bd0e121e1a052c0e5004e029417f830181f60a8c73342ff93ca0a3c4c4862503a2041c4ef41d19b5a0a0472241078992041a052c07b13ca0c6c0728381004e013c2b0866f1e260bfc0e880dd046a040407d8961055e210c14586950d3626941a4834d099e0684180894100e607fc0fe85c713ba3d142d7840b014a3922180c2e1059a39a43d98f3b0eda206a0e8c9e5009e0a3c4c4862513be194c33581d111823d8c0f4c3a9034106ce2fd860f0c2603344f0897911c20a5c17581b303d10bfe143828f1312189426489de850f044407d41d181be365a072c02701ca39ca0bfc4390b89039603d802701ca0a1c0e8817f0ac211341478da713121f4474e848305463a420e8c02703a10b164f289d9087a27ba15bc36d0e862cea143c027050e0746137810103a10a8e2658106850f158434d80e5089a01ec1c080270cde3a741b684ef1bce0a1c06e8235020203ec157828b06920a8c15b8307134a26e44d08259080a12bc3d0887d11021ff43b6848d0e62060215bc2a309de379c022800502560adc6b480a317760fdc2aa8e90856f0a8c2778e15008a15843c286fb04b6098c7768eb91e36181406d8eb5095241ba151ce15001e004c7418f2b1a750a1e14782871b4d039603d8381004e19bc07282a3056e04044cb898913020c6c202887b0f5a369c3e880cf12e20b7c119816f059d0ade2b082a30d36133c34a80e508a601ec013866f051e037407d82af098e0a2c25a8107060e0adc0228e151d220dac7898e9d08861fa43f88eed0f46070c7728259036204ac00142b787020ccc0be89e5137227fc3b4876b09621eb43fe848b08861fc43d18ee505be0b3a151c027054605fe0bf81008547039403d8027000a0a3c4c48da70fa20a8c6f384ef019a0532151c0e5004e0a3c03d8287931205bc119cd691e262eec74e84831d2105e612e825f0ccd039603d802704de04040bc89e501ca369a0bcc3810cde101443d8f551b4e114c06f80e504f6230470180cf12f2098c12f8e6108da11e40668aef1c9e2384082881f0a0a056a03dc027122a01ec0bc8905051e23dc31481d19b4e065e13d804482f3241414788f70c5239ca083c04f0b8101ee03d8901122a241429480270ac219bc06e8235020203ec478826f055e131c18c88430d2a1a6c25a84cf121a188c25887a710fa3e1c3fe848b1ce6110c3f887a31dca0a8c32b82631c2901ee48a8905004e1584229844d020e01ec34d8907087a05e4147817f9722210a0bcc905020223dc3148ec31cae09ec6e14107922a241401385610cde1a5448881070ca6210c08088f7062a18a43b2887b10fa3f143a781790bf6180c37c88f282f3210c47b8911095e114c2b081790c3a07a446580cb116e22ba083c91108a624142b08617121a17f4311810702f20c8408041799d8e39841478dc904f623da083c0fb115e0a3c2118dc880f7241425789150dd614a401380050cde1a3405e830f00f6243431187a710f621f44408f551c463e1c3a7833911e605e407d88af051e108c154810682f30bfc02782b5019609b446585fb0d6e065c1718501102602ac22f841b00860f341b783f511f901ee48a80050d1a02f418786eb120a009c329844511e60b7c03d862911ee0a3c14580fb06920d343c385fb0d6e07fc477801b021a011432981e311da06b40aac1d119a501ee22288f3000a1a3405e856108a61134482802700f6040447b82531b663b0c2118483115e3b040a3c2bd073a1e6203dc66f122a241429480050d1a02f418786d310fe1e94440844511e6194c25786eb004e0a3c14580dd046a03ec1a4834d11e21e1c26686b7028e07fc16288ff00f616e415b88ec828f013c45981a111fa106c21684fd0e42223a0a2c50109fa) (ReplayFast.packedGroup 6 0x17fc3f08dba82fb05dc1b3845904fa36ea0bccdb104fa37220bac04300ee047c01380cf0242040409583e702a61594027800505620f1c26183a307560f2c0ba817702fa10f4461817913d105f64ea88bf02f3189c14e879282eb0f9c4c5898701b210f412d8d871b6a05d466341779b8609f46d74175802607120aac00502a9054e067804f02a606820aac21f0442090c04e41538ca6131433187188243013c2b086610c8d033e03b804f0ac2033c32981210342197c45087188243194c59f40cf808601dc08f81010ac2191c067812103ce247449486271b4d0486022856100ee191c021811f0202369c00a80cf0ac201dc3238043023e0404013812b029a196413e88f71172263c48e852b09660aa43a880290dd204820a6c04f073620ba095cbe305060b52090c8f7000a225c8188955065a3e9c120809d0439033e2b080770c8e010c08f8101004e01ec0678d830202047c03d85610c8e073c6e2812b07360a0c0908dbe825701ec0e3804f0ac220bc1d68dbf002e04862408dc0819f01dc0808043009e06841cd828307cd01ee2f380cf00f5047e3e88423115d01de027807701bf0aac15780d19f020682067c1cd0ba502e647880e1116901ee2f38d8103b2362203bc0270652013c03d82888087013c021807700f70a1c0d04077804e010c080832901f60abc14586370db201ec06780c1017201dc0f140c1808a079c491861119a6076470640b9886a15da03bc35512c224140028821049a091c4ee889f01362504217807f137e168403b859100a23442052c11f008901ee2718043920a009c02785610cde010c4d280b900f61b6c36c82891312191c05280df118213343cc81a1032e0114482830d032a001413a80d10182033c04d8961023f047c6ac40d19cde30f47b4821f05ba2584166820d1741033e0028059044102966cb856100f602e401386db0512191c4c48043134a2414337825312f211144f080cf0242011447082710149033e2b0807b0172009c36d82890c8e010c4d2898904a625e422289e1120a001433780451af209c40a580a5832a0bf4136811b01a217ec11489d109fe1bb203dc043004e19bc1478989014a277c03d8687019e04ac0a3c04504fa369a095c66f008602944ef802700f61a1c6cb80cf934a2784172828f131224142b080df11821e1c2fd80cf0366274430e84ff01961ac4470887302424052067c28f019b065c4c4407b851e26244d28905000a276c0a9807b019e04aa052c28f131202e402189a5120a009c00280cd014a1a1c4ed815300f6033e0978ab8814b19341478989134a15844f080cf12f2186412985ff0149033e4f08905051e262406f88c10c9a26942b08005019e051c4e88617029623842fe8121157237ba066c64d0172010c4d28905004e00140958687029a03340a3814b0a1a2382066c9e10c9a15840668978829b0a3c4c489a5120a00141298979028e052c4708121020d051e2b082fd16e609b2095c28f13122694482800513b6054c03d812f020f35dc13e8d7e8173241402189a5061a0654013856106960d6c1a982950ca6277c05c88c1020e25e415582b31312108c3238923028e04ac17182e105ca23844a089e103fa01ac039802d0aee160a0a3c22d0476258435789dc825712e4377903e820f02e4460865313be1bbc1ad834b120a010c4d2830d004e0b7c083828f055a188436c8923043e258411681750aca159c78b89dc820f096c05c88c10ca6277c02189a5004e15844c484230c8e094c03d868713c2033630c8fcc8173194c4ef8043134a009c2b082af056a2624323897904a601ec34389e10c3217fc6d880a59c960a04763407b934a241400289db02a604bc6f88d7b0502374a021c043120a009c191869113b601ec34489e109f215843378045014a03344ef80e5131202e414482ad08ea0a54157892312f2186446082eb1c2612e411b40e5808a1584137827b0502191c73940cd808a1584002865305122624211827b1182375c738814d0196033430e40a5808a010c013868913c2013c2b085fb014a2624211827b050223047398647099a1e640f48176814b0a3c05c863708ea277c2ff89788087241401383230d22276c03d85250d12278427c856108a20afc002866f1b3a365c6c18d79029a02942fd8042814b278444485611b4a02944c4828f0c6e2f72052cda51b06365c022856104de0c4c13e817d1b4e29b43b486470cba3f143268d9f0d5a073c2e886ff101e15a203dc11d02460b4417b88e08087098c5a189790f421be43f78653088217f44ef402780f6010c4f2831b01ca02941c08195004e1584337804504fa262414780dd046a03ec4b082af10860a2c34a869b134a0d3426782a3025625e416f81070682382409088e109c603340f1844d1246382c116845b0b723cea095c2af1086269414780dd10ea032c30a88e113a214041f74107804e010c05280e5008a09f44c4828f01f60abc145834d069215844218695046a258403d89e506360e04337817904c601cc0ff89dd0b8e1adc2d78eb280870394052807b0702009c2b0866f008a09f4083828f046a03ec157884305161a5434d830706920d34151814700861e1c22285fb0d6e07fc0aa81d10256254c0fc84e6825703740bc888712e624cc170834102563b943cf84e303c6246c0d7860682f30374022819502f2)) (q (ReplayFast.packedGroup 6 0xdc2084c2a9021103fe25d80fe821709040f2404b89723e1c3a7804b03ba042a054c4b902b602a43b081dd14490d6e42f8069082a142c50984f0868f19c42064341806a342a19cc40707b60f12050c0a10502306c4304323804e3db2077c78316e1022e079818c807b00f405140898c3a1694229853680b70f440fb805b1fc5021e1f4885e810b0dac042853d01de311c3a280890c0d02161b580850fb20e1c0458087104502163878331010a3b9a190d0590fe60f1a189c4d90e050c3655b8dcc86170f8c42f430986da3a1a0d5c1ab1ab50c0626f81a085ff0f44018840085ef1b942fa86e685d7346c69582cb1a79076e0ed82e5801606e214ec4af05390b861b5878c85a311cc30241cb8502072a083c2d1020d0a7e14f88ce85bf003420042d181ba2ae20c1c31b03050b3e2f78ac8857f0c9c3ca429380261c5a13ac01306ed09362618790807300e45d4424780023122024c049188100a621b8029169908ce7dd81c0844b07dc5b841e985360aa44c741d783ee358a0dac059034105fe207817f0299069621a8a84830714c40c0417d897a0fb20b2c04f04050536149809c810312540d0407f810223fc44e807f12b904867a885d88233154c08681a481cb0f7402240d191621f6c494404d84c61f82021c27b04fa2972013c027009e12f40d08005085e080c1e24027809e009c0ea80d10342013426684c500860c9c166828a809b01340688027044a0b0408c4043809a010c013819301fa039208cc04d0086075402781a1004e132c3fc819301cb105403ac8270d66063202ac2c9034101360ea804f034201d407284c3004e0cbc021856101a2075402781a1009a015404686470f2a188406e84ad0e3217ec30b86870faa03064f489d509ea277c28f843d01810396013832f0086158406881d5009e06840268055011a191c3ca862101ba12b446084c30e3222fc2fd86170d0e230c28f843d09ea0306245845d1c461fea046c32f099a18dc0b24075804e03440ea804f0342013402a85610c963e240788073898a0b3202ac2c10f89013602181d5009e06840138561104e06345378695064e192c0608e73004e075402781a1008629bc2b088270d2a06341a4834d064e1a6c789808d0b0a0ee4060864b009a0efc1eb805500e62d5c02280d1004e010c0c6834904da15844138a6f0d36133c193864b0d2a1a740c5807d00ea19446e48dc312e205f412a407584f608cc4c4404d800a01d40fe804c8183209c08c80e5048502364138561031a0c9c325832b069a062c02781a1000a1ca41e2808d0b2a0c7c75a811904ea090a038c98512aa16e44cb4043804e010c06081e900e213da072c4c505bd030606081d5019d010e0ea804f0342132c02180c183aa013c0d080d1000a034c06a84730df213bc0a8404383aa013c0d084cb004e093419780d1057e046c114813d027e0a8408e81d5009e0684256866f0992130c02181b505a2037407e837f073205340eb828b03ce188436c824701ca0b940c182e10616048416780c113d21ecc28f87b4830726944d0818313510486170830b02410b964b0896312be060e28f84f5091a137440287fa82430aa43778199045212b481f40e5918e22d445d88b10dde0c2c17082a700360c02021c1d5009e068426184c9004e093419780d1057e046c114813d027e0a8477f811d0ac219bc0c1809501320a2432386e7165616f4090824b05aa010c07288c080870aa4172804312822694170830906010b964c48935130225544c6898b112e261c170830b0a3e13d4212847e81cb158432380e511710b560cd82d485bf111406c42d58332222a168c0d103aa009c20c81b508ee0b0407e42cd8cbe1c6215fc30503d10af613d81c48243158432389df131e0396095812101ca369a151c21100890a7627a879c84eb131406a41198c421334122824281a303440ea804f02320682068c275004e0d2c0b282ab01a109d60ea804f081a09d2026c04d1a7509d606882ab01fa158432986470696009c06a824d0dce09cc0da40d183aa013c0684273882a0a82129c9df0ace277211bc51b046e38040ec8e2680ab0d2454e404d809a015449c424d8ac204fc09e869a84930c14069424781320882122c3271e3d090e12182bd13bd090e17f89e50c4a26220d9c32b036508de66b850319c5087621b80050439087e2b39012841b006439c4055809a0154468404d843e0134106421f911a014446d421d8816027a0f4c561027e07a2106c89b00ab092402a8892804b093401241ff848a087a0fcc4310a39043e087827301f907a609e86988087038c02141d3802a02da0e8c40f000a027c21c85c8839709ec70d81cf1d89071676084831d8506ce120821e810302044788083111d02060458081112906c66c78d85039e36fa0d7c6530ae2093a015c2b900563d8a0bcce0303b6397a0bac005013610b40514027804e05d4002905882eb009c0e985530519054e121821c82570f9c0958e550906395a095c485090e3942090c27d05021962013c027019f013c03bc4cb0341010e1f386771b4d009e013804f019e010c1cc882e8087054c0138077019e04842b28043023e0404027866f025605d43438691034212b426183a3075605e445c898f130e26444c082a905ca13fc2fe8b0a82f3158430b83e702ee1af40bc817d13aa072c4eb8627039a) (q (ReplayFast.packedGroup 6 0x139409b869306da1a641c083d907be05a21ecc3d509ca0d9a09bc3d509ca145c1b340db826e036a1ebc3a103410f56191903306d20dac35d84bb1cee046423285a30efd0e0602b838082b7009c7d1411987be0f62023c04707aa046402d84bd1012056c24d877f0bf213a435d8abd080e069c34c4047897a202402383d50232056c3bf85f909d2101c0d38692808f0f54023836906da1aec73c41df899e077a0adc36d008e056a1eac4bd02320f5c4048fef204e016c02383d487af0f5c08c805b0c421b84023836906da0f721ebc119008e0da41b683d707cf126c73c43d7823212f4404902700b6011c1b4836d07ae3b6a1eeced71dba1b241b68369177635bc02d8ed71c9a0844110896e87af3fbc1eac36904420ec40d583b780c225621d9c02710810ebe42785ca808f011c08c438189362af2023c19d07c20e34023836787120f021abc3e107ae3d1208cc11906130dac184411982320bc61b583691ced046625e83e1023207763ff81a082330f842a6837d088e080c08c416986da056e1b48e788233150c1e483c10082202425d84c11091005e2fb801681df41840ee40ab801603ba02dc7490822046402b836d02d20d44484838b06ae00bc02080ab08fa10d40ad82f1073a0e441b3829300b6205467d8e171a7a35ac75883d10d71016e208816906ae056c48480ab023210d4178835100820e743a4805707220d9c0208d1b199a37341138d4b1bc2073402d43679bb20e741c5847d1d0a13641d9415b882205a41c58497121202ac21a81a102b60f941e081610a1e06741d7416986ae0edc208811900ae05a432d843b0e7a0d9c01783d507820f2c1c0840087ab11f426787bf0703004468d81051a550d9e208811900ae10ec0b4865b0e7a001423e8d791a2a36a426c83811b4a1ee4340416980ae10ec08c83b707aa0e341b3865b008e13c4287839302d10f561db8d991bb21d246ad803500ae0464742816f0cb611f41d8905a876f01041a843b39ab633ac696800900621efa1b3c41105b20f02175c63d1f0905a606d816901a9015e048841105d60f2401d80571a6200440208ddd0e92357c2a883c085e33de43f285ec85d70bac048805706a200ec17881190082133c1b4874906ce024402b83510082196c08c84f10a1e14242a6836f097a056c1d7c86d076d0d9e74f8d9d1abe377473482cb09550bc60098aac85d71d2408c809100ae0d4401d82f108220104278854d1ef23a5c7fa82010a1e0ef4705806105d634c41e88a831bb90bc61a8809100ae00ec3a4815b073a0bc474b83d11a610bc61b4836685d707dc69842579d2e15ec74f4123801a21941ba40ab82321044431405780ae10441c5848f07ba0c0202bc411104a0f241e0802f00760f2c02b83f11a35015e3a481190822209412b83d508de3edc225818b07820f2c247880907ba068428b851909e61aac1b4837f00ae00441ba875b0f96136c2a34057879200ec03082eb1a7a048c1e4803b00ae156c34f8d1280af169c0b78a6915ee2bac57882f1015619cc290875d15f21f8c40383ff0b92107c02b8a1a84af0f542088fb7104a04641d7803b0716123c1ee830103420f0428c83cb1af20ecc1ba87cd0f46365c6d482cb119a095a1d9c0111a290ebe1ea8411104a04641e483c509be0ebc2a984cb09220fac1f383b31ef10f9e40386e30b920d347cb83b39e8a21221d7c41107920a341e2409181220ebc1ea83bf07660f7608c8411086a17242e2838b0936201a1d9c3b308223edc4128d7d023236f43a4844b078211bc247818b00c20ec44048db9034236dc34f85190a2e048e57b8aa902462da21d9c41109be0684247838a812302441d983dd07c239e21eec0910766046420883c10e4a14240ce8e7887670464208865b097a126c40483c109be0eca1eac4110cb6111c12683c081230ebc04883bf8fbe1cba048c119082202441e084df0cb612f424d83b3834210d443140918cb6123c1ac80dd0e921044412818b023210bc1a1824d07ea11bc28b809107633a147ba8dd881233a1473e8d5b00c23a040488dd8875f0ebc16c8e78875f39e420883c102320f1402086828233009c20881190782139432d84bd034210d42e2868f0ac50e06008843e85ff004417f437b86f6003c0048cd486f7348c0058cb88233009c5cd811886e3369473880ed1c790ad60ec856a82d30ad47b2411986e205a408c84110542196c126871110de21221b8c169079610443a483510716125c3c58357005e0b641f28fb706e239e41b68e7d1c0e34b46ad86b919d50dc6149840086cf33bc74b8d5f1a621ae470542a9839a200a120c29306e9069668681d71a9905a6208839d0cb612f4217824d0d7606841f285190bc6035408684a6823304641a483550482036406d81690822132c3a481a5034109061aa834908221d2412681a502c10466120841102320e341bd81608233090420884c306be0aa432d847d06a200bc150851508a61d24126877f07820584267843502321724104836706d20a4c1bb87c70f9a1f247768f230e7e0dc43de83d31bb90dc67358ce9201a38ba1b3ce791a5a3994675800907f90aa6208839102b60e540b0851107e9090620882a101b2036c265835f02d641bc28c83c082b71044324873b0bbe056c40385a90d0a16741ed83e503bb0e640d0415b88221cec1a8865b000a) (ReplayFast.packedGroup 6 0x1f402780050e52027444c8189036603cc0ff8345123e050c05bc9ad003216b405b8565046d041e02784bd06be01ca05cc20900e6013c25e821d034101ce052804f040602942b0807302b21132039c047017208fc0c980a507ee009c030804f09e201cc03d816901c2120c4ed8905025e0e1c6f48ef30cfa14e2070c081004e2c246ee407b800a03840a1407382ca029411f80b9009e09340d0810702ee009c20c80610446158403986430b7a1b7c14482ab055a247c2bb807b02b220e2039c65300e505de2b088a10c8e194c1664107809e009c27880b9047e064c0b2808100c20a3c0c58223135226044d28107025605dc13e84d91b95062e211811f118102e611f819302ca02940138061009e1584002865b080e10340d08715071e113453a86e1051e090c0c580b90286108c6d340b98442059411f822304020a8c05c4165847e04dc0b280a481c3269407080bc851b10a4067423f847e033c126c027009e00142789058847f029402785610352168a066c0810ac2192c0808223019a120c2438e9c844702040138d79059636a2100c081004e378c1658eb6817302e44b040a5804e001405283c9009e13c20c5c0810b3e35d46b880ed1a8d029600283c9078a0a0c146405588660152040c081000a02940b2834307890296040804f004e13c42b08005089a02941e28159800a10a41a340a5804e020402784f10ac2093422640818316009c0308005078e088c04080a5047e08044d489db1c0a39a471784811ce60ac402380270ac227bc321864b0cf219d413789eb02b211144a1897b035a403a158c18b004e01841008081014a08fc4ed82231cd2120c6cb80050792013c1588309050d0806111820086130cbc7fa84150dc908060c583091bad029600283c9004e013c2b08bbb0cb60294110871512c6255c53a867b0dc225b2040c00520b2062c0138061009e0d8c11f8bbb06a202041004363800a0f2423e822307ee062c6eb83091e7239a2184c4d91cd108fe111818b004e01846f581691d7e13644d442238ac20014419845084031b84052822112da258c33d89568317009c73a4137832603ea08cc25b06e501962fb844f00ca1d0202bce0b1b063bbc7044047808e0dac1b68e8700ae04641c68135866e0df2048c4a10201015e1b683691cf2011e08c8395008e04d404880571e2504d658c8413007e111c1e1409182320e547f7818b012204d41b483b1076d02461ca836d06d20244110404782320e2426f83951fde04dc35d818b06da0da4048813504020f1401d838b008e0d8c1cc823f1fda088c181895b126216444b3423f826a0464184823f06cd0e661ca838909be08041c5848f086a06821b1c3691cf9080608c83951fde1aec0c583690762046435d838906da0da41ca809109be101c180848f06c61b847f781370316123c256813502320db403089a312b226744d389bb09fa3cb429486eb11f60e64264819518a626cc26582010c4622f421080e10d450e2608c839507820e242254397878210240d0439586d20dac1ca8e768613046418483970b1e164c4e143978232271c2c889f486cf256c4b5858d12cd04d61cb813486bf102c0d04309823225341b3893a826b04d418442eb807e07aa09ac11905d6062c09a836d204e0d7a1cbc2eb072b046477e435f9c6a08446af42eb86d20dac1758e7685e310e404f42eb826a169c08c8369204e06aa100c369040104de2098b191f6e0d7a09ac135026e0da473f42d9897a0c0209ac119026a0e541be41dd878a0f1c2048300826b04d408c818b871e0e340ee413586da0da40488e98823304640c5838b026a0bc2100c3b100c226ba09ac18b02320e2c09a416987aa399a09ac18b06120f841f18135077a080208cc1690772062c1b4836d06d6046476582eb05b22022175c16906d204641b58ecd06da3b2c1dc842703163c4c3a0845108963b4c76885f30a223b3c35f81a10d3e13144f189fd0c4e188c4c982eb140508061b580070ec60804442411982d20db41b5818b07720464743846108950d8e2fb83598e2a29d216cc463089505a61dc816903160934225416985b205a20c5c36d06d20f6404883971cfe062c1cb805706d20d643648e8486b30f641cb836906da39e424d8e8283170e5c1b4836b031639dc02b839706d20db404883e70dc1062e02b835912a2056450183dd072e0da41b6836b03163b4c765869f1d9e0d0c1b2418b86c60d644a88397008e0e24471836d06d202441e4803b047e062a1eec369072e011c73e435986d20e5c0238e7d06d20e5c1ac81f71c0d0d661cb83d906d20db473c8d2d091e0d621ecc39705e10f5653c8dda872f12f408c439586da0dac7ae43678b1a251a1afc03f02fa1ca20c5c1ab12dd04de02d82f080af0f540ad804706da015c09b818b0bf2126c27482ed98162af45fa418b87aa04dc0c5838d0c7d062e1b6802706d2062c7b68eda83170f545dd82ed0c420db41b48367054237cc6b7835f1b6a062c0b7890f097e129a1afc2ed0c420db41ea8369026e125c1af81a11a7e0f540ad836906da05f41cb83951a02408405388a685db0db41b48367054237cc0ad8ed9026e0f543278ed51776135c6b783d91b6a125c17643d9808e03740b7818b120618042fe88f51812244a1b3c38907a904de1ea836d06d204dc2fc8e7909ca0f7c1b3413787aa))))) (q (q (q (ReplayFast.packedGroup 6 0x334143828e80ab013c01384f104a2068401286650bd203bc0b480cd0a860a3c0af811301f5012e0398559005b001421582f0804b01cc0138061009e1584002802d00aa009402586df00b207440d0806b135a16f40518827093202340a4406b805a01cc02c85cf082a172202cc081004e01840128981005a01cc10c805500961b7c2b080590292194c08d82dd011616fc4d686f100d602dc0498899033601f42d38097123e0a6438682770089025e0f281e30aca074a045c02700c201cc016804b00b2170c4cf89a50a4e16fc4d6841d0b4e01f4201406b804e00b4025805900aa158401286df029201cc0278005099206d202cc02d0096170c039804f000a01640be809c80b3009c025802d0b860014064873c8097009c030802513020154310802d0b4e01cc2b080051372192c32286eb00d60c5432989570432086c08d82dd0096024c04580991132050c4cf85c50a5a06bc48f82d50536220c11c8b2c8097009c03089b900d6255c012856100aa191432584bf13020c54310802d0b4e01cc03e8081009e001405e814d0a62025c7ac899f11021db4022827b0a5d009602a8621005a169c039807d004e01840028025066a0cfc04f89b100b22aac0f689b9017a01ac29889571eb2086c43e88810eda060c06e8289042e0abc48f804b0285027e02a802700c218dc04f89b880b3009402a802d004e01842b0864d0c86016455a85bd12ae08c44d6405980aa00b42b0864d0c861b7c0128073004e01840028059020e0a2405182ad0b7e247c11d89ac80b3009c0308055005a15843268643004a01cc0278005050a02e405b80fb00b201da05cc22912ae1724116891f0ae6079205bc02d00e6009c03085bf012626b411e8898804b0154310802d0b4e009c0308005016e26e431b89b1004a0afc4138143050a02e42e185bf133e26b420e90130aca159c085891e8173209c0168073004e013c0e881a105060d6a03dc41500e50096013806100aa02dc4dc863713622aac4d284b100e600b436f804f00f60a2407d802503a20b1a012c0550c4200b42d38073004e018400285c30b7e267c04e89ad004a107448f86330ace404203dc005004e018405e8055016e26e431b89b115562694310802d0b4e01cc03e8295055e0ab40a1807b123e02e418b89570b8616fc4cf89ad083a087a05cc52b03021dac3a78488816f0154310802d0b4e01cc03e8081004e01842b080050d8e1bac03589570436027c4d8864303da02f40ca853106363d6443e888110ee3e1c3b6818301ba0a2414a82af05561edc0a1897304c20a4204fc0550c721b1c0168073009e1584002809f08a21134262835f078a0c0421885c4813f01cc0168027009e13c4034406b8d8e00b40398209013d01560168073004e01540df806b013f10542e6406b80aa0cac03580dd031901ae013806100aa01cc04c899f0126226420f807d000a01ac12282c1029e050c329891f136208e4106406b80aa01cc04c8093009e00143948163004e01540df8073013200b40fc85c480ab009c03080551372201c002802d00d601ca02ac005005a01cc02a806b882a028a02ac005004e018405e807300fa015404f8981051e03740c1876b0e9e1db418d86eb032a00b4192823504320a2c59e80f506a6194c155891f028626c44b984b902120a7c7ed8019126e235c44c806b03f9027e002802700c21b1c0168073009e18a431289a5136212fc0bf81a080ab00140138061017a0c6c298802d0b4e01cc03e80811eb222043b6818301ba0a3c0cb8980805b01cc040802700c202e402a812f005a02dc079809f130102de0138061005a1b844dc80b9134a02dc19986290ca60b044c040b7805a009c370812f00c2267c03980b703123ad44dc81250b5a07fc4d640b7805a009c3708061025e267c02a8dc7031a0cac092409f8202051a016c02700c204bc4cf80b900e601f42b0800502b226e4325864301e60c9c08380f10286027c391873303fe226448f802d016d027e039812f009e001404f84370dad056601380050dca1a94423412f817201cc013804f0ac204bc0ac8a750c962ad4372832f02ea0684266817682b3009c030812f02b222ec039804f02ca04441af41b38dde098c12f8afe82cb009c030812f130201540a3808082b3009c03080b913020154040810301fa051a097c055004e018405c89a500e60204002812f01320254193810712ae226437280f1045e26e40a186eb063205641458b3d0ca60aac48f802d13620ccc4b9801905d2097c66c4159804e02e4027856106b104be01380b900e6013c2b0812f02aa29d4329828901f613341af4155972e0a3a097c02700c202e44d28005017a14ac02a807300fa0c1c1a4834b069a0ca4192818112ae1d9c3b68881025e0a3c07d811100e6013c1af412f93721bac4d2852b032a009c02785610c4229d47ac85af135a414c0d782cf123e09b4360822d12e61ad42c34107851e158441383270c86194c14440f3800a041c0514055804e013c002805501e613c41e44107864a0552079c0dd004e0184040804504f6260414780b900e6013c2b0835f14ea194c2668289064e01ea02ac0dd004e0184040804504f6260414780b900e6013c2b0844d00aa0d7c2628a7480ab01cc0278005078a015439440b9809e12f40d08437004e0184083899f0172255c35289b900e6) (ReplayFast.packedGroup 6 0x10c2b0844d00520e2c322802d003200ac0128027009e068426580d5027e369c02980711302265c4c380731315014e02c89e4809700f402787c50341010e013876f009e068402184c704921b02021c04f0ac20b440d0403d805a0064059804f0086103401e40438ac20a2c14480f70c8500f6013804f0ac20d4c155861b0d8100b600c80b3009e068425e85610c86055408082430996012a015c02702b9006602781a1009e009c1a486c108e60064067804f004e0d2436085fb016600943a68029004a158425e802d01f600ac01e8325065a192c0c5824300ea0342015c0fb00520d3406289ab00560cb4194807f03163512015c0fb0ac2190c147818b048601540684019819e013c1a68025030e068400c84c3005a1d344d54019809e0cbc195802503420c9c0598185030e033c1a6834b018e12f40f185610c8a00a41c58243050603946d384d519f2006470a889f039a04aa014c6a7009e10a40d0804f040600ac06e8025004e158425684cb09861fe42ab80fb030a010c1568b3d0052188432180b5008b092c16a802501aa1c6409f85fb00a61f5446088c5118622fc022888a80a7092c4ef89d513e227a44528045884a0a72021c02b004a013c10184cb01f606143fc84c3095a0374013856100860aac14586210c8629d405a85a70e26046c136822901aa17ec5ee813f01a2055c2c080c1054e195c3ea885b118a1e942b385d68087132c7c0402b809e00ac147856104061c543218329051210a406f402b809e080c2b0802b0e2a191a015c02b009e080c0138053038e010c2cb84cb0506132412180450dc206fc2bb818b0cb606c42408d9c8087013c38a80530056013c10180610b2e0a0c03a807101de0e6c0e58179008501d66ca8d8b00aa073c1d58dc480c310a4027806103420a0c1d5839b1b4e00ac09580531c3e073c753406180a6263c15386ef005610a40278203004a0474013828d117206640d084c30506261c02a811f037e265c0308981061e01cc4c583b9027e051446a82e3015202b2039c67b087a3b7a030c025027a035202acd951b16073466540538852013c0d0804f0406014c48e806100aa090c6d389970056263c25884cb050600b445c811f033207a40c8807d012a026444b8955045e0c64039801507560e6c0958e1f038a06cc4b88ee505661e6c1278eed131a2c9c8054073845e079c0f88565131a16bc212901280ab10a4013804f034600b43714053805610a40278203004e014c0df81a100aa369c14184cb009e038c458807101de0e6c0f34071857a04aa035c04713290156121862900c224b2029c02b0852013c10180270e2a0684265811f1b4e090c31386e3125200b61a5834d00a500ae214804f0406009c2b089890056279455a81a30e2a258426586470292230402281bf06960d34211802d1246014e0f183ab03c900b60e381bd04a615dc6c9402b809e080c363802b0e2a090a015c04f040600ac49180550ac21b1c3258429005a01dc02c402d93b60094013800502a201e4029897905ea0be44a089e1035a19cc716402b80aa158402782030d8e192c016806104860164265802a80c3194c56d405993b61584363864b1312009c02c89a50cf63b24731827b1b9501662b086c70c96009409e804a805b10a40128027009e00140a88053005a0d540f181e50756068202ac04f04061b1c21487150342090c26584c301aa1584363864b004a04fc025c18b1b4d010e35e804319b901162de86e080871af431a8cc2805b009c1a5835305a500960228081004a010c111827b005a01cc052809907ee0824013804f0ac2080c514816906c2105c38a84cb14ea0162021c02d00e6029404c83f7041201140128027009e080c08080fb04de132c514836102d100b60128073005a010c2e4820102b20c7a021c02500e6009c03a804f00e60154025802709e2258c1af84ad00d6009407083f7008a0204030896114b614cc26084bf04e2073c0e688b5008625a2030c43d0986257a025c073082a009402a80e10096009c0278561040216bc2d5806109e210a438a81a114ea130c37082c480d700940408027061901861fb847d008e009403980270a723bcc5dd838702d10156039804f00c1012e039804f00aa012c030c28306bd012e0128073004e01d40258055805a009403985c9139a08040ac82f2809700b401280e10102009c027856104062774240807b00960b2c1ac8ebc8097013c10180270ac20d646f3402d804a01cc013804f005a0684035822300e2012c164835a8097009402a8071000a01cc051806b0446013c01681a1009615840ac864301161fe202ac02500d6088c0278073005a06840258005011a026c030849300a90236039841500e600940358223005a012c038804f0342044402780270ac229d40d080fd01170b04261810e80e301cc027802d0c7d01ae0398025004e01c41fb806b00eb2eec0b44071808a020413d80dd004a01cc00280a300ea209c0c68201064e01c2035c04f00e600b40d0802500d6120c14180e080d70114040827b009e01cc01681a1188e05b4141806180e600b402580050146026c02a8027009e068427884bb0982094420a83c704d617a202ac0270ac201542de8a750dc1015602781a1004a15843218055035203ec1118059851e062a02ac5610c86013c0d0802500e6009c02a841702d2)) (q (ReplayFast.packedGroup 6 0x53e1e583f708e21124276414d829a052407c414d817e004c0a4814b9a6239a474e8d5f1d2a09f40e780d481f3357c74a81cf017e028c0a180f91d3101ee191807a82933c4c35d847d08a6052a03dc07b017e004c0a48d5f1ad213a46ac827d01c2098c1b28d66829713b40448470829301ec00c8145817e004c31587a102b604fc7348e9d0caa3a6a09fcf130d7611f422984ed027e02261fb83cb0efd01ee00c807b028a05242fa80bf00261d0c3bb8d61039e022442c4149817e004c19887d918f635a20a2c14500f6006405f801306621f34051815b1ff63a940a481cf01f1052675281431d65051603d8019017e004c198809f01461f3400c827508a611640a28167028e3a9c75781cf0ea9051e3ec8c7a828b1cdc75c407b803202fc00983310fe21d0c42287a100f604660ad81190bea35642a08d66823302fc0ad80130e861e846b48d590caa359a03dc019017e056c03d832300bb004c19887f100ba11645bd813f1d5e0f4469d405d8026027439587430f423ab475c8d391ce207dc1e8810904fa017412c407b82b6014c2fa80130032047408c80b507960f94238845308b201ec1b8411980260cc43e687430f023fec7598eb9163639c2083c119016d03c6229845902ce359a027c03501e10066014804f0032003c005812b072632da00cc04f177602fc02d810700321d0c3c0815b0252014c2fa8079197a03046ac4079827a04bc03c82631cdd04f667a8cf9163633a2094ccf71ace04bc7594019820e013c0948bbb00b60e4c05f87430f023f540e780030f9a03bc00c81ab0bea3fec044814302b63aca044c0890a7504a65dd80bf073a04a41c98e7a8253000c3e68ffb02b63a9200cc7430f02070c09480191ab1022600980bf0e86000c07787770f9a096c0db81ef034a1adc0444129839e050c3a18eb51cde043e3c08f02817f00cc01a8d0c809f013c0058ced009e004c087803b1cee0f8c05f8026821f051402740c184c601e2027c0cf009e041c1918128809f0c8c060815b020e043c747813d1cce3a44745826304fa15240278e7706161eea09ec171027a0d3c73b413d8076000c098410f8076056c029854307d21a2c1ab85a503de3a3c7338263169606ec13e877902623b42060c3230182043c3b1814b02b63a3c7338263016d043e029810f1d1a00fc2ef84151765043e0ad81071d1a02d41e583e11cee399c7478459027a043a05ac5df0fea02d209ec7a3016619546b940c18296030409e803f0296041c0a3814c827b0c8c09e8148828b003c6974129828a399a02ec12900b9053601f81eb1ced03ce0798442829700cc69741478006030409884d108a6051a0a4c1491cee357409783a719d904f61b7813c829300cc01a8d0e828f059c74740c181823a2a0a2c1710e861e0474481cf1e063a420a1c0350191011601a8044823f3c4c08f848f101104fe01a8470827b399c6ae8d2f025604fc7484107820e0ecc09e8e86827f09f4066413d97760c8c0148e691abe00d409e878116363a7208fc6bb1e2617e427486ab023d04f604980a50026003c65d83931a7d04be00581cd01e303c47e1409195660242095c013001e34b2092ce8700b63a6208fc2ed0a261a641c08692820f047c02d8e991776016c27481071e2622a4355847d1aca3ad469b8da3001e031e14080c6823f0ecc743411b84fa0352089c465072d043e3e68fd8821707dc567410989021efa083c5f90079040613180ee81f7024c3d040f99dda3bcc36c81c3038209bc10482651422173207bc1cf0016076c01082b50ada12e411881b281eb073417240f39e46026a078c0930f01011e02382ee8157011c0554005800a2d52077c0470fd503ae02381e081cb001439340e1808e1e1206fc0471095036602387b081ab011c07540d3808e1c1a068c0051fa1033e0028ca4819b011c0b940cb808e0fca064c0471541031e023877a818b011c41f40c1808e1dd205ec0470e9502e6023861e816f011c3a340b5800a1bca059c04707a502b60238b368153001479840a5808e0cea051c0470df5027e02386d4813b011c306409b808e181a04cc0470bb5025e023855e812b011c29c4093808e141a001c047000502360028608811700147ce4081808e3c5203fc0470e0901ee086884880f3011c3f640779f0a1b0a021c49d008501d6017802c80e711e40b3407184d2049a003c005021a001c23c837d10da036417e802480cf011c41a822480c301640868ff080b312045c54055808e403a029c0050ac5013e02384688097331440b8802808b011c4068f1a808717cc46c871a807b127446c8eee805b0014003402b800a1ee2014c0051735009e1d283d6804b1464033816a800b0754002401984fa35a2002c0cf009e1b5c00c8025004e013c2b0802b000a04fc014861701b21c64155834b01f218fc0c586471b4e1b8c1214029809e1032002c00500520f22015c04f0342130c06a4019804a009c027800501660064015802d03421b8c01e814b0086034c3b780d4808715842608647055e03c4144403d809e068405980270ac20c14360803d098e032c30d403d809e068401383050d8211cc059804f003200b40d080270dc60c143608157095a1b942b0861b097a188401480250ac2191c1558289023603742ab80fb0bc217240a98044805b00b4027863e805b012c01e80b30486) (q (ReplayFast.packedGroup 6 0x373401982b702da05fe0008df882fb0fec2764179854213dc0bbc3f707961b2a0bac3e11df905ce229902a81f30f845a4408987460e7c0a281a0802f37e4708800102da022400b83a719a607ac01f803b09463534690800901f1005e7028df91c22000470b80170056385413e808f1c1612045c983ae802f383c7028df90002385c70980171c1602e62c480a0802f000470b80e9002e373470a827d017102260008e1701120f840f5837d0946114c23583131c1502267068e0f0112033c6a64171901207720b7c57b1c1d05b670b857d1c2105ae006885282d31364084416588c6124207cc3fb01f1058e01f835f02ab20241e2411b88b2046a06dc0db01d605344d5412382462ff209dc2631cb9047e32488070e7500f6067803c823300c468d40fb8062349a046c2cb01190316018807e807b0efc02d803c811b03ec7844043842215f4035403d807a39bc01e8d59007a381401e808d1cea010c7328013042215f4062806b039a073c0688ccf073a37b2062c57d0189010e73a8e430026047c0688dd2807b02341bf803d01e2353470b8df9042202841658f1104fa04ec70a403d811a00f46b28eb71cfe004c71d80d10232378c01a82cb01361e7c5a18da300863aca08cc37f00c2032e01a82cb019500f6046803d1ad615f4068813b1a9e352c0aa8d68807b00f408c80458052052a01ec08d1d0a004c0b180d1008a17dc01e8da8808b37a475e8e4104fa01120b1c0d1002639046f4827b0089057e2758364825322b42bb41198afa046208fc57d017a0262046c5f909d210ec35d8f130d5604a404681a7023e101c1e0415982b2337c0048d2882bb33ac0058e0682a72e640a94159801a004465a4157801a00246964155859602020a9cc0f1bf9047e02d811e827f0c3c09f40cd806203320a8c3e10429053615c82da829704ac4f6414987c216920a2c3df0ffd050e149837a825b10a4096413f8a46202a09ec167176a114c1bc41298d262af434c411b80061b32012c1f707a2009208cc07500fd043e13d810e80e33e94038410f89060212083c00b00061b443e6847d1e0209d2075c1e51355036e1aa885d0a29027e0b7886680af09bc4724025820e027a000c0db1152036c05d802501b60004251835c804b036c0008025006e27b2012c0db006e009400080eb01b6353409f8e06804b036c01b800113da000470480db0bf213a4000802508a21aac6a6805708fa031c70a40f780221b4206dc001004a382a066c009014e0764064d01f013d00060688001004a0ecc6ee40b59e261dfc2498808804b00a401240619bb6016c6f1402581a200940308dcc814303446e64061819e034401280611a3502461128cf880c303440078091004a352c01880030fb231ec030409181a202440128ddb004a352c68d800f0062352c02d83911bc603246ef409181a200946ec80251a3600946a580130062000c318815b1bc901861918de6804b10ec067802480b31ea43c740258052036c19180f7019a024405a8001023a00b46908e150012334c01280a11b05009613e8481021a0164030853508a60bf4012837c81ef0334048800101ee3f9c1fb8d4d01f300d417040f7812200040758323000238541988146819b00a400089ed0199035640e82e0819b024400080eb06621fc4029815b0bea12945bd8e14812302d4066834f012200046908e0900120e4c6694091800203c4000809104f601146a640cd805203540008ab100020334078ce0900b63842075c033006a3422066c0b5020a0246000811d1a9a38246908d83019a09bc13e8e150bea0242073c0e70fde1f5c240860a81c334840048cd281b700046a640d58002381a05ac0011c0901ce229843d01b50006014800080bb09f4070404f84e203da00cc1f7016d0006067804f00ba00046ad80bf1ab234346b0800f039e024c077877704c63f8c6b380731ac5000602e804f003202d400080d5006e34c206ac00f01aa005c07c40d58766052a000c0bf0cde0004732812b1a5a311473d80930286073c3bb80d510f2204403f8fe3062209c411581f501d502d600c805d016a34ac69981cf0e020c8c69d40b5801e034c3c080b5164e1ddc0e781b9052e06dc0fa8fd5041e082c7f18143017e0cc4000866f0646051c638807f01d715fc38640b5817e003c1988323028e3a9a044c3fb01d501ee0e78fe280f3077c221405d809e017405f8d5b1ab234340078323012635a43c08f03039a0e9c65e405d809e01741d38323017e01e46958cb71a760734052810e80f3013c02e83a7064602fc00780d30eee1e043d080530be201e403d80891cda08946744089811207341128f031d5d022667c865519ed01ee1f080b480f301e4094405d9cca04ac69680d30f42014c2fa85f11d061954740404f8032017402780bf00260532027c05d017e01ec00980190e860cc405187810fb21f3438f804f0156054413a80f10349013e65e80bf00260cc43ec8089002632dc30880d5009e0e14137854519e902260098cb719f233a4308811a80bb02fc03d80130032017408c8089029232fa044c01900ba046405f801305be0b840448d5e82330c8c0a2405d817e01ec00980190e860cc43d088450fe2046400c832300260cc43ec87430f02028c38f815102b6017409e80b5079611c422c8cf6827b1d0c3c0813c82a3004c0e688310705) (ReplayFast.packedGroup 6 0x17e1d380b88023336c71d8b170af238e40088e3103520e4c01b82eb1c6638d41ab80e9037a349c0078188802338ec2bc8e39162e04e471a803d00be13a47198dd10a86349c0088033026605146a741339c6a00f471985f909d204ca0a2c01102fa11f47894139962e033c6a78029005a349c113801102b6069c71e413588a611640b38e3c826700fc59a814f079104b637186c2824f001c742411984e6374208bc0011d25044e0148d26821738d4082cdd11b1a041471840f58922059423381a081df10641e240e981d235240188d1881d300cc1a040df88b200fc22b40638fae1f2c1c2827508fa018a06dc02b02b606ca066c053082a2db439d8209100e18bc09340bf899e04ca057c415023d025e08b854b03a902560bb8824812300342aa408b8efa0b2c3d08f0880e70b2c06980730f422dda044cea10af63aa203dc459017901ae05f8e6680cf33ec2bd8cf280ab3aec2bd8eac809f34b40188d5a809311647fd85dd0f9a0fdc2c583308087033c6b040279cf6356c69680cd19d5001e00080071dfa0f8c0038efd085e009c235814501d221240448042804f001c0138efc808700f40d64007800e0f841be8b49042a006621a8336800f039c02180191d2e3a2c0248ea1039e39b40148d35001e013c67980071b42120c41680ad0e1e00bc40c404f819a013a003c00700cd012602180191d163a5c0738049074e33ca024ceb100aa34d400781cd00923abc01580af01de00c402740559cda0f8c0458f2b1692378422980af09f50126024804f819e358a024c1cd001e029c80f87cf18f5006600c80e70086046401480490af606fc754800f03ee073c43c877701a604d2024c36f0092025c04c87710e1e1e8c027805500d6001c03d8095105a3a5203dcd9f00f63452003c0d1000d01ae02a806700d620b42dd8ea480d7367c6d28d15039e042a033c0cf01a2043406d40559cd601ec695404f81321c3c04b880f0ee21c74308811300d601547f183111a5632dc781804e8033039c06f834f0032095c6988067074e33ba00cc3a7003200ac048857b036a33ec0968ebc8123025c39a8771012234ea00cc0f50af606d40df8ebb001e098c00c813481eb025c3b880f5001e07dc03381bb027233a207acd2b1a7203d465b41199d263a1c744857b04f2073c3b88fe30335037e07380431d263a1c2bd827901be1dc43f78173074e04620b9c08b1e5605cc6ed4135819e136a07ac26301e904b60e6870082331d8c5b88cec8087039c1c8805b019e00a41c98611030e025c035877102323f8c43c81d71d62010c75541199a6e0844686411399e23a840338d3281c32d240704095812a3bcc3a940e7819e0112062c135004f0f7c01340bf80b639ba05cc03d0225023601a808c8103020405f40a1801206aa032c04100c9020601a8118808f130c09640459a9a06e46fc80471c120004040805b0142011402d816d00520312050cb4907260e447088cd31c1a0f8410888551c1d020600080b9010200a402d816d0141038602d819d02a20e4478b819306aa081a050c53f0132000c1c980e081033824023c0a11c1637e400080a103b6011c702808101ce150c7a284cf07ee072a073c53f0296385400187d9038d02060b78e1501ce010404040478056011a0edc0470056076c07c804683b705bc39a8e14808f37e400080a11c16011c05cc0a1005202e206ac00d01a902e670b853f1c0e384c252814b017a000c2518130808f028470580470172384a023c3571fce05bc1fb8046817338140ed80b907c204d61d081348173385c05c8e0e83b714fc07081bd02de0ada0ecc62b0f020b841fb873b0c9218bc10481279926049a0dcc0a11c1505d62ef812709921c544048b0d06410286050803701ca38140ba80a11bf23854074816f01030c34040417582ea02820bfc3e1037102860bf80a083ab118c42440a181ca38546fc80a11c09021613e8487010902860508e17006a0114046415d802605720e9ce7f0afa3a120e8cda90af6368203bc0311a7501c6038807683273c8421a819283973cec70a41c798f6382a0b7c16f1c2d0716241820482270e8408941c19cfa15ec74241bf9a6a15ec69e4113822606fa03cc00305c21fc403c41138ebe0f8431d8301022506fe01b808f0ebe0f840c9863b0a261b040a883551e2d02fe05f8d4a837b000c3f887d907c206f41be41478006051a0dec4530886133c80d83c08373099c1be41b59cea15ec736417d806205f20d9cebd0af63aba0d8cd3d0afa34da0bbc1771fdd006601880188273098c67b409d8eb21e7c09c4073806a02743ab84d9017a01cc3df41af800a3a3a0d6c4cb076904e6791805785961364102825900ae04e20d5c031035505861c6839107c2067426181608357029c06441a987c213da0d3c03502350696018811a82c304b40b0419b805234ba012c00f004906665828da28323064473741979d7a15f475a41959d7615f47594187963e061a0c9c1490f2e3c8206ac0d505bd06160c28de2832315f473a418d802e38720c5c3f707963d0a0c4c0171c11061e755857b1d6d06162be8de8817b02f426940c5818a3482032c4eb00c906060198002802f38440c08185002e02ec4548f1306ba35340a5847d005e05f20c2c16d019e35341fd80468307043424f819309c5060670580171c0a00a4690814b01a2)))) (q (q (ReplayFast.packedGroup 6 0x846fc40178002001400b803d006e1aec05a845307ee011e0088e31057638ca01cc1570021005e00b803b005e0004002801100720f841be84531c6a349c004804301e60e4426780470781010e03c8e328073004400a8001002e00ec0ac803f005e07bc02280b702b6008671782631c79005e068800506ba005c0fd80210069005e0148016806b00040028011002a056471a8e2f1ba238c409a84d100b21e3c0598e330826353a00bc1fd05ea0c0c17d8353069205040028011002a078c01c84e5002e058c191828b0ff1005e272800101a200140088015002e03a401a80430342044424b813680870ce40024035808a07bc0008005002202dc0498777036e2dd401a8e3706461b9c34a85f1025216642f280ee806b0004008803502b604ec2ae403981a200141e483c720b21a5c34c83e5034617d417b828b082a3fd407f811101ad00d600285df0aee05d426481548027004c2be818c801b001400081a90b6e0032010c1eb000900360088e3102f238ca002c04300b6001404e8e32800b001400680b900710036002801100860004718834f1a4e0ecc19180091c6a38fc0a380fb006604646a740058022010c006800510be00fc1e5816b06ea1e043e38ef30e3e0e14010800102b602ec71e80df1c69008623e8011007205bc0e681c3004209bc08180e301fa0742002c005036a000471740058092001401a404989b600046a74035802200d412b803902de073438080db009a015201ac011001a00040ad81791c7a374471a8213023500160088005012a00d400088a91c720bfc6934035802200e402a883d006a03040b74043830e000453d8e38807339042bd8e38804b01dc6b44023812203240418810802f07ac0a14013802e3882008c0110002012402f801100460094061801301a20612009c0e5032e00e40098191005206c4019803900ba098c0ca83650fba0ea416c402580be004402480230072004c01e85a7000a033c01280e5023e01c41fb80430096015c67d8cf919d2023465e405781ca177c0148115101213843fa859d025a0c0c058404b8096015c6b48ebd0196369a02bc057022e02346ae405780ae35ac6a282cb0585015e046809f1b51012e0358e73018a365a021c023004a0044024800501ca047c20480cf00e2169c02f80390026012c021805700c2379c6a58d79010a375a02bc041075605c2025c023004a0044024800501ca047c02f8039002633e46668ce919ee010413e82630fce05d2021c5a7002604540b88809060201042708de500c2375c03181ef0fed009606780230092017c0088067017a00e4009811d0052010c0e88183036606fc26d803500260094758808d0369010e26d800500aa00f404e80390e621e842dd81b4807305b402280af02dd008e01180e50091008e024805f0022008c0b68057032e073c00281950096098c0c84023809200f402f8011007205bc04e80890366073c62c81d100ce00a40df802300c900e62d38049007a017c1b78039002216040218cd302ba33b4308807319e1010e024803d00be00e4008808b01ce004c0548e6b1b3e3a247538085008502a62c085a7007a02a46cd806b10e206ba054c1cf0026169c039c097005e01ca04bc1cf002620ec42987790e1e20a442c8f8f1faa070c533856b052e1bf4173822b06221074090408b81ce0344032c08b00ca377a045c02900ca39ac7538ea9011634ca039c8110aaa0cc410483f71056320c2e44065805200f41b7810d019e025c1d68065029a09bc075818f069a02a2024c05f0022012474f8e0b002600b4020803f1bba357c0398e9d011a39a2039c02d005e3a7c2be81251c16004c587825700e60764029407380563a6c7058e95039e0404734404981ce017c01c8011009201ca04ecb61022d01ce009802d008200fc01d8073013706540c281910d4206c401580d3032e1e040468b1b1d6d01ce016803b007e010401780130b4e016c063802b024e026c07680728137016c2d380611a36379c18e80f680e700ec01f809b022e35740398d2e813700bc04d81091b4e027475e410981261e843c0833110a209f464f84811e063c24084862d04ba072409f41278b4e375c739806b02d239d2063cebb1bca359c69c80731ce1031624380c71ab102f6068883c8093017c00880bd0026012205ec013017a2d740148bbb0362069435040bd8026016c08b85a708b2037c6ae80bd00c2010409880030062066a032c013039e09fc19e85b280bf017c00880071d0a074c7038e7900b639dc0688dd909b200b4017803b02560b5c04d8d99013a399202fc065030e030c02f81d280cb00440628065000e33aa032c0070382381c093806509d6057c7328e8300d2150c74082630256013c02e41279bb2381c0678d5b005204ac0938d9903063a0c0468e64824f032c73240c5824e0042057c0e5015d02e600381c080af3a8c2be8ea8804720940c58fee8023004466d8057017238d40678d4f018a38c40898e390af63904011845902b638f202bc0b91c6a016c71980cf1a9e03147188133005a00bc113872d0e86026c3f887cd0f421d6409c8d8d06ee04d472080571c5d04e60e29003026a390205cc05b1c66033c6a780c51c6202e41e58fef1ba204cc39887a100a617cc2fc8e3d1c8238bc1658b43008904ce00980448173033c6a780c51c6200a469380fb07e1) (ReplayFast.packedGroup 5 0x1442f83db0b4e00ac07a8e8f01be049200bc007003a006c0088013039a005c6ad806f1ad200ac6b3819f1abe02542fb80290102041a00bc007003a004c0008005003e074c00b806910be133c1ed80f5100239e200fc03f003a004400981cd000205ac3c081c304f6064400e80110026073400c803f02d61e040e1827b048e000400285810b4e033404b8e6a803b0064123801b002600040088009000a16040cc8d9b1a8a169c01f80071b3205ac04b8781019a367a00dc0190012006c6cd8247005200440048013000e36645f681cd0016005468a80a700da08cc00f831104161c7c38e87730f8e1f3c5b882a904ea09041c1838503ea0a5c25784fd079a0fe43e0401b8052001c00d8011002607340058021004600c4056806b0022004c00581cd004600c40568e6500620072011c07d0032004400981cd001634bc6968d3100de014c385819f021e00942f78e708043001c03e80190022008402780810062025469740218036004400981cd001602b403580110026002c0e680ad000e399400ec0110026073400580228037004400c8013039a00042d38fc316ba1e041fd88368033000402d8009033200f4587800703a603b40c840138002004c02d816c8027000400985a701e2004400a8045000a00040098087007e1054544814310be0f2c00c8e0504f6381c42981230f02033470640198012360a00bc011039a00246cc8c591d0500260028011002a002400b83e106fa1d7c00c801b076a00740bf8007162d007600b80f90009006e00283e10a9a10d42148151011e1c9200cc005002e0f8400480e0802f00b401d803f005e00240688011002e00f402d8b0f030a1a8401c81d3008a2c5c0978eb700f6026a00bc02d007600fc0178009000a004400a80450286006400d81d31cee02ac00b81f303de177c27082090776172200dc02d007e011400881cd005a00fc01d802f014602ac38f801b05be008c00f80511a19006e6ae80a11a5d00660088015005a00ec0a1803f005e0374718801b1c66309c6938d4f0022029c051800305be0284170871f0f9a0f341e783f9003a0ddc25b82a502f5005e0088015004d002600b8001000a0084017803b1a4e00641fb83bb176a38f402180091c6a00f435d8453008d002671880110012046a021c00500220024000803706fa38d42298161008500660088001004200ec6938009005e005c00280b51c6a012471883e106fa00642d040498002012471e845901e602fc2384049827a001201ac1eb1c6100861ae801701a200140108149005200d2010c0050042150c83280348043001426781eb0002001435b8e3d0d3a38d4718845904aa)) (q (ReplayFast.packedGroup 3 0x46e8400b800238bc00080091b1a000400584551bf2004405287a101b233440008e3d005638fa005c11d002200040028df90016004c01b81bd1c69004e0008009020a0ecc71a400d805e00040048005002638bc0068a9f07d22d641ab810a801b004c000800c8027000458b805b0012363471980171ba2006407d8d4f082a01a441284cf002638d200cc001000a3d141f4854307ee3fbc2678c6b1c69005e00080050066084c0438d26802700040048d8d100238ca006c0fb1a4e353c019800d1ba1000600e801b0032004c000801100160014003801716ba39dc6ae841510be0f2c00f8e910502048c08f8e88803f) (q (ReplayFast.packedGroup 2 0x401480070005000600080050012044a003c007029500260078180800b03446e8400180020262001c07f00030034000800500220054005803d00b638d458b8009008206a40a98e31000604d426840098002002c01e8e350012001471781610209002e0008e330016004c02080110002001406a80348027) (ReplayFast.packedGroup 0 0xe700ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34821 : (runProg 6 (evenMask 217) (s34821,get4 s34821 0) p34821).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6487 := (m.poolC false [20, 58] [63] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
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
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h57 h66 h67 h73 h74 h82 h83 h85 h89 h100 h101 h111 h114 h115 h117
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u36 := (R u100 Z1818 100)
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s34821 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3724,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1144 u82 82) u85 85),Z4730,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R Z1999 u37 37),(R (R Z6301 u21 21) u85 85),(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2962,(R (R Z7497 u82 82) u83 83),Z2962,Z2962⟩⟩,⟨⟨Z309,Z3885,Z309,Z309⟩,⟨Z1380,Z5091,Z1380,Z1380⟩,⟨Z2203,Z6542,Z2203,Z2203⟩,⟨(R Z3128 u57 57),(R (R Z7649 u21 21) u85 85),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4226,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1559 96),Z5293,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2361 48),Z6841,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3320⟩,⟨⟨Z749,Z4470,Z749,Z749⟩,⟨(R (R Z1786 u36 36) u51 51),Z5859,(R (R Z1786 u36 36) u51 51),(R (R Z1786 u36 36) u51 51)⟩,⟨Z2734,(R (R Z7307 u82 82) u83 83),Z2734,Z2734⟩,Z3505⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u36 36),Z3773,(R (R Z165 u3 3) u36 36),(R (R Z165 u3 3) u36 36)⟩,⟨(R (R Z1197 u83 83) u85 85),Z4812,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u48 Z2044 48),(R Z6390 u82 82),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2999,(R Z7538 u82 82),Z2999,Z2999⟩⟩,⟨⟨(R Z351 u67 67),Z4030,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1425 32),Z5142,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2235,Z6666,Z2235,Z2235⟩,⟨Z3164,(R (R Z7673 u21 21) u85 85),Z3164,Z3164⟩⟩,⟨⟨Z621,Z4282,Z621,Z621⟩,⟨(R u96 Z1601 96),Z5453,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2403 48),(R (R (R Z6947 u21 21) u82 82) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3353⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4526,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u100 Z1857 100),Z5956,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R Z7338 u21 21) u85 85),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z3560⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3842,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u96 Z1232 96),Z4932,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z6453 u21 21) u85 85),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3044,(R (R (R Z7577 u21 21) u83 83) u85 85),Z3044,Z3044⟩⟩,⟨⟨Z398,Z4098,Z398,Z398⟩,⟨Z1472,Z5197,Z1472,Z1472⟩,⟨(R u112 Z2275 112),(R Z6765 u82 82),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3207,(R Z7703 u89 89),Z3207,Z3207⟩⟩,⟨⟨Z652,Z4346,Z652,Z652⟩,⟨(R u32 Z1638 32),Z5603,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2466 48),Z7035,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3422⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4606,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R Z6053 u21 21) u85 85),(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,⟨Z2823,Z7377,Z2823,Z2823⟩,Z3619⟩⟩,⟨⟨⟨Z276,Z3866,Z276,Z276⟩,⟨Z1314,Z5058,Z1314,Z1314⟩,⟨Z2164,(R (R Z6477 u21 21) u85 85),Z2164,Z2164⟩,⟨Z3086,(R Z7630 u83 83),Z3086,Z3086⟩⟩,⟨⟨Z519,Z4166,Z519,Z519⟩,⟨(R u32 Z1521 32),Z5253,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2327,(R Z6812 u83 83),Z2327,Z2327⟩,⟨(R Z3258 u111 111),Z7847,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u74 Z702 74),Z4398,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1655 96),Z5733,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2519 113),(R (R Z7112 u21 21) u85 85),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3454⟩,⟨⟨Z1015,Z4686,Z1015,Z1015⟩,⟨(R u101 Z1956 101),Z6158,(R u101 Z1956 101),(R u101 Z1956 101)⟩,⟨Z2870,(R (R Z7429 u21 21) u85 85),Z2870,Z2870⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1148,Z4744,Z1148,Z1148⟩,⟨(R u101 Z2006 101),Z6328,(R u101 Z2006 101),(R u101 Z2006 101)⟩,⟨Z2978,(R (R (R Z7503 u21 21) u82 82) u85 85),Z2978,Z2978⟩⟩,⟨⟨Z316,Z3951,Z316,Z316⟩,⟨(R (R Z1407 u83 83) u89 89),Z5101,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2211,Z6580,Z2211,Z2211⟩,⟨Z3135,(R (R Z7654 u21 21) u85 85),Z3135,Z3135⟩⟩,⟨⟨Z590,Z4235,Z590,Z590⟩,⟨(R u32 Z1573 32),Z5303,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2375 112),(R Z6887 u82 82),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3325⟩,⟨⟨Z767,Z4490,Z767,Z767⟩,⟨(R u100 Z1796 100),Z5865,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2743,(R Z7314 u82 82),Z2743,Z2743⟩,Z3527⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3799,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1201,Z4903,Z1201,Z1201⟩,⟨(R u112 (R u100 Z2061 100) 112),(R (R (R Z6404 u21 21) u83 83) u85 85),(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,⟨Z3018,(R Z7555 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z356,Z4042,Z356,Z356⟩,⟨(R u32 Z1432 32),Z5146,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2240 u111 111),Z6684,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3175,(R (R Z7677 u21 21) u85 85),Z3175,Z3175⟩⟩,⟨⟨Z628,Z4302,Z628,Z628⟩,⟨(R u96 Z1605 96),Z5487,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2407 48),(R Z6961 u83 83),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3372⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4534,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u100 Z1863 100),(R (R Z5981 u21 21) u85 85),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2789,(R (R Z7342 u21 21) u85 85),Z2789,Z2789⟩,Z3572⟩⟩,⟨⟨⟨Z257,Z3852,Z257,Z257⟩,⟨(R u96 Z1241 96),Z4946,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2130 u97 97),(R (R Z6457 u21 21) u85 85),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R Z3050 u115 115),(R (R Z7584 u83 83) u89 89),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z405,Z4118,Z405,Z405⟩,⟨Z1482,Z5211,Z1482,Z1482⟩,⟨(R u112 (R u100 Z2285 100) 112),Z6773,(R u112 (R u100 Z2285 100) 112),(R u112 (R u100 Z2285 100) 112)⟩,⟨Z3222,(R Z7732 u89 89),Z3222,Z3222⟩⟩,⟨⟨Z659,Z4358,Z659,Z659⟩,⟨(R u96 Z1643 96),Z5679,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2471 48),(R Z7069 u83 83),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3430⟩,⟨⟨Z990,Z4618,Z990,Z990⟩,⟨(R (R u101 (R Z1923 u97 97) 101) u117 117),Z6096,(R (R u101 (R Z1923 u97 97) 101) u117 117),(R (R u101 (R Z1923 u97 97) 101) u117 117)⟩,⟨(R (R Z2836 u115 115) u117 117),Z7395,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z3637⟩⟩,⟨⟨⟨Z283,Z3873,Z283,Z283⟩,⟨(R u74 Z1349 74),Z5062,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2170,(R (R Z6482 u21 21) u85 85),Z2170,Z2170⟩,⟨Z3101,(R (R (R Z7636 u21 21) u85 85) u89 89),Z3101,Z3101⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4182,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1531 32),Z5259,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u101 Z2338 101),(R (R (R Z6818 u21 21) u85 85) u89 89),(R u101 Z2338 101),(R u101 Z2338 101)⟩,Z3264⟩,⟨⟨(R u74 Z716 74),Z4410,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5745,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7116 u21 21) u85 85),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3462⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4698,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨(R u101 Z1960 101),(R (R Z6245 u21 21) u85 85),(R u101 Z1960 101),(R u101 Z1960 101)⟩,⟨Z2890,(R (R Z7433 u21 21) u85 85),Z2890,Z2890⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3761,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1167,Z4763,Z1167,Z1167⟩,⟨(R u101 Z2015 101),(R (R Z6349 u82 82) u83 83),(R u101 Z2015 101),(R u101 Z2015 101)⟩,⟨Z2985,(R (R (R Z7508 u21 21) u82 82) u85 85),Z2985,Z2985⟩⟩,⟨⟨Z328,Z3986,Z328,Z328⟩,⟨(R Z1411 u83 83),Z5116,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2218,Z6632,Z2218,Z2218⟩,⟨Z3147,(R (R Z7658 u21 21) u85 85),Z3147,Z3147⟩⟩,⟨⟨(R u74 Z595 74),Z4246,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u32 Z1577 32),Z5309,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2385 112),Z6896,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3331⟩,⟨⟨(R Z775 u111 111),Z4506,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u100 Z1847 100),Z5872,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2750,(R Z7325 u83 83),Z2750,Z2750⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3823,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1210 32),Z4918,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2070 112),(R Z6432 u83 83),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3028,(R (R (R Z7568 u21 21) u83 83) u85 85),Z3028,Z3028⟩⟩,⟨⟨Z372,Z4058,Z372,Z372⟩,⟨(R u96 Z1446 96),Z5173,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2248 48),Z6710,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3181,(R (R Z7681 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨Z638,Z4315,Z638,Z638⟩,⟨(R u32 Z1627 32),Z5526,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2411 48),(R (R Z6975 u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3384⟩,⟨⟨Z897,Z4542,Z897,Z897⟩,⟨(R u100 Z1867 100),Z6008,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2797,(R Z7350 u89 89),Z2797,Z2797⟩,Z3594⟩⟩,⟨⟨⟨Z263,Z3857,Z263,Z263⟩,⟨(R u96 Z1247 96),Z4999,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z6466 u21 21) u85 85),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3055,(R Z7598 u83 83),Z3055,Z3055⟩⟩,⟨⟨(R u74 Z504 74),Z4130,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5223,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2302,(R (R Z6793 u82 82) u83 83),Z2302,Z2302⟩,⟨Z3233,Z7739,Z3233,Z3233⟩⟩,⟨⟨(R Z669 u73 73),Z4367,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1647 96),Z5695,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2480 112),(R (R Z7096 u83 83) u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3436⟩,⟨⟨Z995,Z4650,Z995,Z995⟩,⟨Z1943,(R (R Z6123 u21 21) u85 85),Z1943,Z1943⟩,⟨Z2841,(R (R (R Z7411 u21 21) u83 83) u85 85),Z2841,Z2841⟩,Z3644⟩⟩,⟨⟨⟨Z293,Z3877,Z293,Z293⟩,⟨Z1362,Z5067,Z1362,Z1362⟩,⟨(R u74 Z2177 74),(R (R Z6487 u21 21) u85 85),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3107,(R (R (R Z7640 u21 21) u85 85) u89 89),Z3107,Z3107⟩⟩,⟨⟨Z544,Z4198,Z544,Z544⟩,⟨(R u32 Z1535 32),Z5263,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2344 u111 111),(R (R Z6823 u21 21) u85 85),(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z736,Z4422,Z736,Z736⟩,⟨(R (R Z1733 u36 36) u50 50),Z5752,(R (R Z1733 u36 36) u50 50),(R (R Z1733 u36 36) u50 50)⟩,⟨Z2672,Z7135,Z2672,Z2672⟩,Z3488⟩,⟨⟨Z1107,Z4710,Z1107,Z1107⟩,⟨Z1969,Z6272,Z1969,Z1969⟩,⟨(R u113 Z2924 113),(R Z7442 u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨Z158,Z3765,Z158,Z158⟩,⟨Z1184,Z4772,Z1184,Z1184⟩,⟨(R Z2028 u111 111),(R (R (R Z6355 u21 21) u82 82) u85 85),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R Z2994 u114 114),(R (R Z7516 u82 82) u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z346,Z4006,Z346,Z346⟩,⟨(R u32 Z1418 32),Z5137,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2225,Z6650,Z2225,Z2225⟩,⟨(R Z3156 u117 117),(R (R Z7669 u21 21) u85 85),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R u74 Z607 74),Z4258,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u32 Z1581 32),Z5368,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2389 112),(R Z6933 u83 83),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3339⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4511,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u100 Z1852 100),Z5930,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2776,(R (R Z7333 u21 21) u85 85),Z2776,Z2776⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3829,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1218 32),Z4923,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2076 112),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3035,(R (R (R Z7573 u21 21) u83 83) u85 85),Z3035,Z3035⟩⟩,⟨⟨Z379,Z4074,Z379,Z379⟩,⟨(R u96 Z1456 96),Z5185,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2261 48),Z6721,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3190,(R (R Z7685 u21 21) u85 85),Z3190,Z3190⟩⟩,⟨⟨(R Z644 u9 9),Z4334,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1631 32),Z5564,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2460 48),(R (R Z6979 u21 21) u85 85),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3394⟩,⟨⟨(R Z907 u50 50),Z4550,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u101 Z1899 101),Z6026,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2807,Z7359,Z2807,Z2807⟩,Z3615⟩⟩,⟨⟨⟨Z269,Z3861,Z269,Z269⟩,⟨(R (R Z1280 u9 9) u57 57),Z5046,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2144,(R (R Z6472 u21 21) u85 85),Z2144,Z2144⟩,⟨Z3077,(R Z7617 u83 83),Z3077,Z3077⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4147,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5236,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2314,(R Z6804 u82 82),Z2314,Z2314⟩,⟨Z3248,Z7751,Z3248,Z3248⟩⟩,⟨⟨Z680,Z4379,Z680,Z680⟩,⟨(R u96 Z1651 96),Z5706,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2484 112),(R (R (R Z7107 u21 21) u85 85) u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3446⟩,⟨⟨Z999,Z4670,Z999,Z999⟩,⟨(R u101 Z1951 101),Z6148,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨Z2864,(R (R Z7424 u21 21) u85 85),Z2864,Z2864⟩,Z3651⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3881,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1372,Z5071,Z1372,Z1372⟩,⟨(R u74 Z2182 74),(R (R Z6492 u21 21) u85 85),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3120,(R (R Z7645 u21 21) u85 85),Z3120,Z3120⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4210,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1549 96),Z5267,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2351 48),(R (R Z6827 u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z740,Z4446,Z740,Z740⟩,⟨(R Z1737 u50 50),Z5834,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u49 Z2682 49),(R (R Z7295 u21 21) u85 85),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3496⟩,⟨⟨(R Z1119 u21 21),Z4718,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1995,Z6282,Z1995,Z1995⟩,⟨(R u113 Z2936 113),(R (R (R (R Z7489 u21 21) u82 82) u83 83) u85 85),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z3733,(R (R (R u1 Z18 1) u3 3) u9 9),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨(R Z1145 u85 85),Z4731,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z2001 u37 37),(R (R Z6302 u21 21) u85 85),(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨Z2965,(R (R Z7499 u82 82) u83 83),Z2965,Z2965⟩⟩,⟨⟨Z310,Z3886,Z310,Z310⟩,⟨Z1383,Z5093,Z1383,Z1383⟩,⟨Z2204,Z6552,Z2204,Z2204⟩,⟨(R Z3130 u57 57),(R (R Z7650 u21 21) u85 85),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z565,Z4227,Z565,Z565⟩,⟨(R u96 Z1560 96),Z5298,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2362 48),Z6868,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3321⟩,⟨⟨Z761,Z4478,Z761,Z761⟩,⟨(R (R (R Z1788 u3 3) u36 36) u51 51),Z5860,(R (R (R Z1788 u3 3) u36 36) u51 51),(R (R (R Z1788 u3 3) u36 36) u51 51)⟩,⟨Z2736,(R (R (R Z7308 u21 21) u82 82) u85 85),Z2736,Z2736⟩,Z3506⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u36 36),Z3774,(R (R Z166 u3 3) u36 36),(R (R Z166 u3 3) u36 36)⟩,⟨(R Z1198 u85 85),Z4848,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2045 48),(R (R (R Z6401 u21 21) u83 83) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3005,(R Z7550 u82 82),Z3005,Z3005⟩⟩,⟨⟨(R Z352 u67 67),Z4034,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1426 32),Z5143,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2236 u111 111),Z6670,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3165,(R (R Z7674 u21 21) u85 85),Z3165,Z3165⟩⟩,⟨⟨Z622,Z4290,Z622,Z622⟩,⟨(R u96 Z1602 96),Z5455,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2404 48),(R Z6949 u82 82),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3355⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4527,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u100 Z1858 100),(R Z5973 u82 82),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R Z2784 u117 117),(R (R Z7339 u21 21) u85 85),(R Z2784 u117 117),(R Z2784 u117 117)⟩,Z3561⟩⟩,⟨⟨⟨Z247,Z3847,Z247,Z247⟩,⟨(R u96 Z1235 96),Z4933,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z6454 u21 21) u85 85),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R Z3046 u115 115),(R (R Z7578 u83 83) u89 89),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z401,Z4102,Z401,Z401⟩,⟨Z1476,Z5202,Z1476,Z1476⟩,⟨(R u112 (R u100 Z2279 100) 112),(R Z6766 u83 83),(R u112 (R u100 Z2279 100) 112),(R u112 (R u100 Z2279 100) 112)⟩,⟨Z3208,(R Z7716 u89 89),Z3208,Z3208⟩⟩,⟨⟨Z653,Z4350,Z653,Z653⟩,⟨(R u32 Z1639 32),Z5649,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2467 48),(R Z7055 u83 83),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3424⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4607,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u101 (R Z1919 u97 97) 101),(R (R Z6054 u21 21) u85 85),(R u101 (R Z1919 u97 97) 101),(R u101 (R Z1919 u97 97) 101)⟩,⟨Z2833,Z7381,Z2833,Z2833⟩,Z3620⟩⟩,⟨⟨⟨Z277,Z3868,Z277,Z277⟩,⟨Z1316,Z5059,Z1316,Z1316⟩,⟨(R u74 Z2166 74),(R (R Z6478 u21 21) u85 85),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3092,(R Z7632 u83 83),Z3092,Z3092⟩⟩,⟨⟨Z522,Z4170,Z522,Z522⟩,⟨(R u32 Z1522 32),Z5254,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2328,(R Z6814 u83 83),Z2328,Z2328⟩,(R Z3260 u111 111)⟩,⟨⟨(R u74 Z704 74),Z4402,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1656 96),Z5738,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),(R (R Z7113 u21 21) u85 85),(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117)⟩,Z3455⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4687,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R u101 Z1957 101),Z6160,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨Z2876,(R (R Z7430 u21 21) u85 85),Z2876,Z2876⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3758,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1154,Z4748,Z1154,Z1154⟩,⟨(R u101 Z2007 101),Z6332,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z2979,(R (R (R Z7505 u21 21) u82 82) u85 85),Z2979,Z2979⟩⟩,⟨⟨Z320,Z3974,Z320,Z320⟩,⟨(R (R Z1408 u83 83) u89 89),Z5103,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2212,Z6582,Z2212,Z2212⟩,⟨Z3137,(R (R Z7655 u21 21) u85 85),Z3137,Z3137⟩⟩,⟨⟨(R Z591 u10 10),Z4238,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1574 32),Z5304,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2376 112),(R Z6888 u83 83),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3326⟩,⟨⟨(R Z772 u111 111),Z4494,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5868,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2744,(R Z7318 u82 82),Z2744,Z2744⟩,Z3528⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3800,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u32 Z1203 32),Z4904,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2064 112),(R Z6425 u83 83),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7565 u82 82),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z357,Z4046,Z357,Z357⟩,⟨(R u96 Z1440 96),Z5147,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2241 u111 111),Z6686,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3176,(R (R Z7678 u21 21) u85 85),Z3176,Z3176⟩⟩,⟨⟨Z632,Z4306,Z632,Z632⟩,⟨(R u96 Z1606 96),Z5502,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2408 48),(R (R (R Z6971 u21 21) u85 85) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3375⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4535,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u100 Z1864 100),Z5992,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2791,(R Z7343 u89 89),Z2791,Z2791⟩,Z3589⟩⟩,⟨⟨⟨Z259,Z3854,Z259,Z259⟩,⟨(R u96 Z1242 96),Z4973,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z6458 u21 21) u85 85),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R Z3051 u115 115),(R (R Z7585 u83 83) u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u74 Z497 74),Z4122,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1485,Z5213,Z1485,Z1485⟩,⟨(R u112 (R u100 Z2286 100) 112),Z6777,(R u112 (R u100 Z2286 100) 112),(R u112 (R u100 Z2286 100) 112)⟩,⟨Z3226,Z7734,Z3226,Z3226⟩⟩,⟨⟨(R Z665 u73 73),Z4362,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1644 96),Z5686,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2477 112),(R (R Z7070 u21 21) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3432⟩,⟨⟨Z991,Z4630,Z991,Z991⟩,⟨Z1924,Z6112,Z1924,Z1924⟩,⟨(R Z2838 u115 115),Z7397,(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3639⟩⟩,⟨⟨⟨Z287,Z3874,Z287,Z287⟩,⟨(R u74 Z1352 74),Z5064,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u74 Z2171 74),(R (R Z6484 u21 21) u85 85),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3103,(R (R (R Z7637 u21 21) u85 85) u89 89),Z3103,Z3103⟩⟩,⟨⟨(R Z535 u9 9),Z4186,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u32 Z1532 32),Z5260,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u101 Z2339 101),(R (R Z6819 u21 21) u85 85),(R u101 Z2339 101),(R u101 Z2339 101)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z721,Z4415,Z721,Z721⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5746,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2651 u36 36) u50 50) u51 51),(R (R Z7117 u21 21) u85 85),(R (R (R Z2651 u36 36) u50 50) u51 51),(R (R (R Z2651 u36 36) u50 50) u51 51)⟩,Z3463⟩,⟨⟨(R Z1040 u83 83),Z4702,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨Z1966,(R (R Z6246 u21 21) u85 85),Z1966,Z1966⟩,⟨Z2891,(R Z7435 u89 89),Z2891,Z2891⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3762,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1168,Z4767,Z1168,Z1168⟩,⟨(R u101 Z2016 101),(R (R Z6350 u82 82) u83 83),(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨Z2988,(R (R (R Z7509 u21 21) u82 82) u85 85),Z2988,Z2988⟩⟩,⟨⟨Z334,Z3990,Z334,Z334⟩,⟨(R (R Z1412 u83 83) u89 89),Z5122,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2219,Z6636,Z2219,Z2219⟩,⟨(R Z3152 u117 117),(R (R Z7659 u21 21) u85 85),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z600,Z4247,Z600,Z600⟩,⟨(R u32 Z1578 32),Z5312,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2386 112),Z6898,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3333⟩,⟨⟨Z777,Z4507,Z777,Z777⟩,⟨(R u100 Z1848 100),Z5879,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2754,(R Z7326 u83 83),Z2754,Z2754⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3826,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1212 32),Z4919,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2071 112),(R Z6434 u83 83),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3029,(R (R (R Z7569 u21 21) u83 83) u85 85),Z3029,Z3029⟩⟩,⟨⟨Z374,Z4062,Z374,Z374⟩,⟨(R u96 Z1450 96),Z5178,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2249 48),(R Z6717 u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3182,(R (R Z7682 u21 21) u85 85),Z3182,Z3182⟩⟩,⟨⟨(R Z639 u9 9),Z4318,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1628 32),Z5537,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2456 48),(R (R Z6976 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3385⟩,⟨⟨Z904,Z4543,Z904,Z904⟩,⟨(R u100 Z1868 100),Z6012,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2801,(R Z7351 u89 89),Z2801,Z2801⟩,Z3595⟩⟩,⟨⟨⟨Z264,Z3858,Z264,Z264⟩,⟨Z1255,Z5001,Z1255,Z1255⟩,⟨Z2136,(R (R Z6468 u21 21) u85 85),Z2136,Z2136⟩,⟨Z3056,(R Z7602 u83 83),Z3056,Z3056⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4134,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5224,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2305,(R (R (R Z6794 u21 21) u82 82) u85 85),Z2305,Z2305⟩,⟨Z3234,Z7740,Z3234,Z3234⟩⟩,⟨⟨(R Z670 u73 73),Z4370,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1648 96),Z5697,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2481 112),(R Z7097 u83 83),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3437⟩,⟨⟨Z996,Z4654,Z996,Z996⟩,⟨(R Z1945 u37 37),(R (R Z6124 u21 21) u85 85),(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨Z2847,(R (R Z7412 u83 83) u89 89),Z2847,Z2847⟩,Z3645⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3878,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1363,Z5068,Z1363,Z1363⟩,⟨(R u74 Z2178 74),(R (R Z6488 u21 21) u85 85),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3108,(R (R (R Z7641 u21 21) u85 85) u89 89),Z3108,Z3108⟩⟩,⟨⟨Z545,Z4202,Z545,Z545⟩,⟨(R u96 Z1546 96),Z5264,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2348,(R (R Z6824 u21 21) u85 85),Z2348,Z2348⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z737,Z4426,Z737,Z737⟩,⟨(R Z1734 u36 36),Z5813,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u100 Z2673 100),Z7143,(R u100 Z2673 100),(R u100 Z2673 100)⟩,Z3489⟩,⟨⟨Z1108,Z4714,Z1108,Z1108⟩,⟨Z1970,Z6274,Z1970,Z1970⟩,⟨(R u113 Z2927 113),Z7446,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R Z162 u3 3),Z3767,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1194,Z4773,Z1194,Z1194⟩,⟨Z2030,(R (R (R Z6356 u21 21) u82 82) u85 85),Z2030,Z2030⟩,⟨(R Z2996 u114 114),(R (R Z7520 u82 82) u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z347 u67 67),Z4014,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1419 32),Z5139,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2229,Z6656,Z2229,Z2229⟩,⟨(R Z3157 u117 117),(R (R Z7670 u21 21) u85 85),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z616,Z4262,Z616,Z616⟩,⟨(R u32 Z1582 32),Z5414,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2390 112),(R (R Z6934 u21 21) u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3341⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4518,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u100 Z1853 100),Z5934,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2780,(R (R Z7334 u21 21) u85 85),Z2780,Z2780⟩,Z3555⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3830,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u32 Z1219 32),Z4924,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2083,(R (R (R Z6450 u21 21) u85 85) u89 89),Z2083,Z2083⟩,⟨Z3037,(R (R (R Z7574 u21 21) u83 83) u85 85),Z3037,Z3037⟩⟩,⟨⟨Z380,Z4078,Z380,Z380⟩,⟨(R u96 Z1457 96),Z5186,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2269 112),Z6724,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3191,(R (R Z7686 u21 21) u85 85),Z3191,Z3191⟩⟩,⟨⟨Z646,Z4335,Z646,Z646⟩,⟨(R u32 Z1632 32),Z5582,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2461 48),(R (R Z6980 u21 21) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3395⟩,⟨⟨(R Z908 u50 50),Z4551,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u101 Z1901 101),Z6032,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2810 u51 51),Z7360,(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3616⟩⟩,⟨⟨⟨Z270,Z3862,Z270,Z270⟩,⟨Z1307,Z5053,Z1307,Z1307⟩,⟨(R Z2158 u10 10),(R (R Z6473 u21 21) u85 85),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3078,(R Z7619 u83 83),Z3078,Z3078⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4154,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5242,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R Z2316 u37 37),(R (R (R Z6806 u21 21) u83 83) u85 85),(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3250,Z7752,Z3250,Z3250⟩⟩,⟨⟨(R Z694 u10 10),Z4387,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1652 96),Z5707,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2485 112),(R (R Z7108 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3447⟩,⟨⟨Z1005,Z4674,Z1005,Z1005⟩,⟨(R u101 Z1953 101),Z6150,(R u101 Z1953 101),(R u101 Z1953 101)⟩,⟨Z2865,(R (R Z7425 u21 21) u85 85),Z2865,Z2865⟩,Z3672⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3882,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1374,Z5072,Z1374,Z1374⟩,⟨Z2183,(R Z6516 u89 89),Z2183,Z2183⟩,⟨Z3121,(R (R Z7646 u21 21) u85 85),Z3121,Z3121⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4211,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1556 96),Z5280,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2352 48),(R (R Z6828 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3317⟩,⟨⟨Z746,Z4450,Z746,Z746⟩,⟨(R u100 Z1749 100),Z5837,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2686 49),(R Z7296 u89 89),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3498⟩,⟨⟨Z1137,Z4722,Z1137,Z1137⟩,⟨Z1996,Z6284,Z1996,Z1996⟩,⟨Z2946,(R (R (R Z7490 u82 82) u83 83) u89 89),Z2946,Z2946⟩,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3735,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1146 u82 82) u85 85),Z4733,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z2002,(R (R Z6304 u21 21) u85 85),Z2002,Z2002⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z314,Z3915,Z314,Z314⟩,⟨Z1396,Z5097,Z1396,Z1396⟩,⟨Z2205,Z6566,Z2205,Z2205⟩,⟨Z3132,(R (R Z7651 u21 21) u85 85),Z3132,Z3132⟩⟩,⟨⟨(R Z586 u10 10),Z4230,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u96 Z1561 96),Z5299,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2363 48),Z6870,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3322⟩,⟨⟨Z762,Z4482,Z762,Z762⟩,⟨(R (R (R Z1789 u3 3) u36 36) u51 51),Z5862,(R (R (R Z1789 u3 3) u36 36) u51 51),(R (R (R Z1789 u3 3) u36 36) u51 51)⟩,⟨Z2737,(R Z7311 u82 82),Z2737,Z2737⟩,Z3509⟩⟩,⟨⟨⟨Z184,Z3793,Z184,Z184⟩,⟨(R Z1199 u83 83),Z4854,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨(R u48 Z2050 48),(R (R (R Z6402 u21 21) u83 83) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3006,(R Z7551 u82 82),Z3006,Z3006⟩⟩,⟨⟨Z353,Z4038,Z353,Z353⟩,⟨(R u32 Z1430 32),Z5144,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2237 u111 111),Z6680,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3166,(R (R Z7675 u21 21) u85 85),Z3166,Z3166⟩⟩,⟨⟨Z626,Z4294,Z626,Z626⟩,⟨(R u96 Z1603 96),Z5459,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2405 48),(R Z6952 u82 82),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3357⟩,⟨⟨Z830,Z4530,Z830,Z830⟩,⟨(R u100 Z1859 100),(R Z5977 u83 83),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R Z7340 u21 21) u85 85),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z3564⟩⟩,⟨⟨⟨Z251,Z3848,Z251,Z251⟩,⟨(R u96 Z1236 96),Z4935,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z6455 u21 21) u85 85),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R Z3047 u115 115),(R (R Z7579 u83 83) u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z403,Z4106,Z403,Z403⟩,⟨Z1478,Z5203,Z1478,Z1478⟩,⟨(R u112 Z2280 112),(R Z6768 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3210,(R Z7721 u89 89),Z3210,Z3210⟩⟩,⟨⟨Z654,Z4354,Z654,Z654⟩,⟨(R u32 Z1640 32),Z5658,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2468 48),(R (R Z7056 u21 21) u85 85),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3427⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4614,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R u101 (R Z1920 u97 97) 101) u117 117),Z6084,(R (R u101 (R Z1920 u97 97) 101) u117 117),(R (R u101 (R Z1920 u97 97) 101) u117 117)⟩,⟨(R (R Z2834 u115 115) u117 117),Z7386,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z3632⟩⟩,⟨⟨⟨Z281,Z3869,Z281,Z281⟩,⟨(R Z1330 u10 10),Z5060,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2167,(R (R Z6480 u21 21) u85 85),Z2167,Z2167⟩,⟨Z3094,(R (R (R Z7633 u21 21) u85 85) u89 89),Z3094,Z3094⟩⟩,⟨⟨Z531,Z4171,Z531,Z531⟩,⟨(R u32 Z1523 32),Z5255,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u101 Z2329 101),(R Z6815 u83 83),(R u101 Z2329 101),(R u101 Z2329 101)⟩,(R Z3261 u111 111)⟩,⟨⟨(R u74 Z714 74),Z4406,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1657 96),Z5743,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2628,(R (R Z7114 u21 21) u85 85),Z2628,Z2628⟩,Z3456⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4690,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R u101 Z1958 101),Z6162,(R u101 Z1958 101),(R u101 Z1958 101)⟩,⟨Z2878,(R (R Z7431 u21 21) u85 85),Z2878,Z2878⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3759,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1155,Z4751,Z1155,Z1155⟩,⟨Z2010,Z6336,Z2010,Z2010⟩,⟨Z2982,(R (R (R Z7506 u21 21) u82 82) u85 85),Z2982,Z2982⟩⟩,⟨⟨(R Z321 u3 3),Z3978,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R Z1409 u89 89),Z5104,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2214,Z6584,Z2214,Z2214⟩,⟨Z3141,(R (R Z7656 u21 21) u85 85),Z3141,Z3141⟩⟩,⟨⟨(R u74 Z593 74),Z4242,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1575 32),Z5305,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2377 112),(R (R Z6889 u21 21) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3327⟩,⟨⟨(R Z773 u111 111),Z4498,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u100 Z1845 100),Z5870,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2748,(R (R (R Z7320 u21 21) u83 83) u85 85),Z2748,Z2748⟩,Z3531⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3806,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1206 32),Z4910,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2065 112),(R Z6426 u83 83),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7566 u82 82),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z359,Z4050,Z359,Z359⟩,⟨(R u96 Z1444 96),Z5160,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2242,Z6694,Z2242,Z2242⟩,⟨Z3179,(R (R Z7679 u21 21) u85 85),Z3179,Z3179⟩⟩,⟨⟨Z633,Z4310,Z633,Z633⟩,⟨(R u96 Z1607 96),Z5505,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2409 48),(R (R Z6972 u21 21) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3378⟩,⟨⟨Z894,Z4538,Z894,Z894⟩,⟨(R u100 Z1865 100),Z6004,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2795,(R Z7344 u89 89),Z2795,Z2795⟩,Z3591⟩⟩,⟨⟨⟨Z261,Z3855,Z261,Z261⟩,⟨(R u96 Z1244 96),Z4996,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R Z6460 u21 21) u85 85),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3052,(R Z7590 u83 83),Z3052,Z3052⟩⟩,⟨⟨(R u74 Z498 74),Z4123,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R Z1488 u21 21),Z5217,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u112 Z2287 112),(R (R Z6781 u21 21) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3228,Z7736,Z3228,Z3228⟩⟩,⟨⟨(R Z666 u73 73),Z4363,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1645 96),Z5692,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2478 112),(R (R (R Z7083 u21 21) u82 82) u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3433⟩,⟨⟨Z992,Z4634,Z992,Z992⟩,⟨Z1937,(R (R Z6121 u21 21) u85 85),Z1937,Z1937⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R (R Z7399 u21 21) u82 82) u85 85),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z3641⟩⟩,⟨⟨⟨Z288,Z3875,Z288,Z288⟩,⟨(R (R Z1355 u82 82) u89 89),Z5065,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u74 Z2172 74),(R (R Z6485 u21 21) u85 85),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3104,(R (R (R Z7638 u21 21) u85 85) u89 89),Z3104,Z3104⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4190,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1533 32),Z5261,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2340,(R (R Z6820 u21 21) u85 85),Z2340,Z2340⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z724,Z4418,Z724,Z724⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5748,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R (R Z2652 u36 36) u50 50) u51 51),(R Z7124 u89 89),(R (R (R Z2652 u36 36) u50 50) u51 51),(R (R (R Z2652 u36 36) u50 50) u51 51)⟩,Z3465⟩,⟨⟨(R Z1041 u82 82),Z4703,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1967,(R (R Z6247 u21 21) u85 85),Z1967,Z1967⟩,⟨Z2892,(R Z7438 u89 89),Z2892,Z2892⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨Z141,Z3763,Z141,Z141⟩,⟨(R Z1172 u21 21),Z4769,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u101 Z2019 101),(R (R (R Z6353 u21 21) u82 82) u85 85),(R u101 Z2019 101),(R u101 Z2019 101)⟩,⟨Z2991,(R (R (R Z7510 u21 21) u82 82) u85 85),Z2991,Z2991⟩⟩,⟨⟨Z335,Z3994,Z335,Z335⟩,⟨Z1413,Z5127,Z1413,Z1413⟩,⟨Z2223,Z6638,Z2223,Z2223⟩,⟨(R Z3153 u117 117),(R (R Z7667 u21 21) u85 85),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R u74 Z605 74),Z4250,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1579 32),Z5357,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2387 112),(R (R Z6920 u21 21) u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3335⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4509,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u100 Z1850 100),Z5883,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2774,(R Z7330 u83 83),Z2774,Z2774⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3827,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1215 32),Z4921,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 (R u100 Z2073 100) 112),(R Z6444 u83 83),(R u112 (R u100 Z2073 100) 112),(R u112 (R u100 Z2073 100) 112)⟩,⟨Z3031,(R (R (R Z7571 u21 21) u83 83) u85 85),Z3031,Z3031⟩⟩,⟨⟨Z377,Z4066,Z377,Z377⟩,⟨(R u96 Z1451 96),Z5183,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2254 48),(R Z6718 u83 83),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3184,(R (R Z7683 u21 21) u85 85),Z3184,Z3184⟩⟩,⟨⟨(R Z640 u9 9),Z4322,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1629 32),Z5540,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2457 48),(R (R Z6977 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3392⟩,⟨⟨(R Z905 u50 50),Z4546,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u100 Z1869 100),Z6020,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2802,Z7355,Z2802,Z2802⟩,Z3613⟩⟩,⟨⟨⟨Z267,Z3859,Z267,Z267⟩,⟨(R (R Z1278 u9 9) u57 57),Z5007,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2138,(R (R Z6469 u21 21) u85 85),Z2138,Z2138⟩,⟨Z3067,(R Z7603 u83 83),Z3067,Z3067⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4142,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R Z1515 u89 89),Z5229,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2307,(R Z6796 u82 82),Z2307,Z2307⟩,⟨Z3235,Z7748,Z3235,Z3235⟩⟩,⟨⟨Z671,Z4374,Z671,Z671⟩,⟨(R u96 Z1649 96),Z5701,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2482 112),(R Z7100 u83 83),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3439⟩,⟨⟨Z997,Z4662,Z997,Z997⟩,⟨(R Z1948 u37 37),Z6134,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2852,(R Z7421 u83 83),Z2852,Z2852⟩,Z3647⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3879,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1368,Z5069,Z1368,Z1368⟩,⟨(R u74 Z2180 74),(R (R Z6489 u21 21) u85 85),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3109,(R (R (R Z7642 u21 21) u85 85) u89 89),Z3109,Z3109⟩⟩,⟨⟨Z548,Z4203,Z548,Z548⟩,⟨(R u96 Z1547 96),Z5265,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2349 48),(R (R Z6825 u21 21) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z738,Z4434,Z738,Z738⟩,⟨(R (R Z1735 u36 36) u50 50),Z5816,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨(R u100 Z2674 100),Z7156,(R u100 Z2674 100),(R u100 Z2674 100)⟩,Z3493⟩,⟨⟨Z1112,Z4715,Z1112,Z1112⟩,⟨Z1976,Z6276,Z1976,Z1976⟩,⟨(R u113 Z2930 113),Z7448,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u3 3) u36 36),Z3769,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨(R (R Z1195 u83 83) u85 85),Z4775,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u48 Z2038 48),(R Z6378 u82 82),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2997 u114 114),(R Z7535 u82 82),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z348 u67 67),Z4018,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1420 32),Z5140,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2230,Z6658,Z2230,Z2230⟩,⟨Z3158,(R (R Z7671 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z618,Z4266,Z618,Z618⟩,⟨(R u96 Z1599 96),Z5417,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2399,Z6936,Z2399,Z2399⟩,Z3351⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4519,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u100 Z1854 100),Z5943,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R Z7336 u21 21) u85 85),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3831,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1221 32),Z4926,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2084,(R (R (R Z6451 u21 21) u85 85) u89 89),Z2084,Z2084⟩,⟨Z3038,(R (R (R Z7575 u21 21) u83 83) u85 85),Z3038,Z3038⟩⟩,⟨⟨Z385,Z4079,Z385,Z385⟩,⟨(R u96 Z1458 96),Z5189,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 (R u100 Z2273 100) 112),(R (R Z6736 u21 21) u85 85),(R u112 (R u100 Z2273 100) 112),(R u112 (R u100 Z2273 100) 112)⟩,⟨Z3201,(R (R Z7687 u21 21) u85 85),Z3201,Z3201⟩⟩,⟨⟨Z647,Z4338,Z647,Z647⟩,⟨(R u32 Z1633 32),Z5586,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2462 48),(R (R Z6981 u21 21) u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3397⟩,⟨⟨Z941,Z4594,Z941,Z941⟩,⟨(R u101 Z1906 101),Z6040,(R u101 Z1906 101),(R u101 Z1906 101)⟩,⟨Z2821,Z7361,Z2821,Z2821⟩,Z3617⟩⟩,⟨⟨⟨Z272,Z3863,Z272,Z272⟩,⟨Z1309,Z5056,Z1309,Z1309⟩,⟨(R Z2159 u10 10),(R (R Z6474 u21 21) u85 85),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3080,(R Z7620 u83 83),Z3080,Z3080⟩⟩,⟨⟨Z512,Z4158,Z512,Z512⟩,⟨Z1519,Z5247,Z1519,Z1519⟩,⟨(R Z2319 u37 37),(R (R Z6807 u83 83) u89 89),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3252,Z7753,Z3252,Z3252⟩⟩,⟨⟨Z695,Z4390,Z695,Z695⟩,⟨(R u96 Z1653 96),Z5720,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 (R Z2487 u111 111) 112),(R (R Z7109 u21 21) u85 85),(R u112 (R Z2487 u111 111) 112),(R u112 (R Z2487 u111 111) 112)⟩,Z3451⟩,⟨⟨Z1008,Z4678,Z1008,Z1008⟩,⟨(R u101 Z1954 101),Z6152,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨Z2866,(R (R Z7427 u21 21) u85 85),Z2866,Z2866⟩,Z3675⟩⟩,⟨⟨⟨Z300,Z3883,Z300,Z300⟩,⟨Z1375,Z5077,Z1375,Z1375⟩,⟨Z2189,(R Z6518 u89 89),Z2189,Z2189⟩,⟨Z3125,(R (R Z7647 u21 21) u85 85),Z3125,Z3125⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4218,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1557 96),Z5286,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2359 48),(R Z6833 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3318⟩,⟨⟨Z747,Z4458,Z747,Z747⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5849,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u49 Z2692 49),Z7297,(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3500⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4723,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1997,Z6288,Z1997,Z1997⟩,⟨Z2958,(R (R Z7491 u82 82) u83 83),Z2958,Z2958⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),Z3739,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97)⟩,⟨(R Z1147 u82 82),Z4734,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u101 Z2004 101),(R Z6308 u89 89),(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z7502 u21 21) u82 82) u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z315,Z3923,Z315,Z315⟩,⟨Z1405,Z5100,Z1405,Z1405⟩,⟨Z2209,Z6574,Z2209,Z2209⟩,⟨Z3134,(R (R Z7653 u21 21) u85 85),Z3134,Z3134⟩⟩,⟨⟨(R Z588 u10 10),Z4234,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1572,Z5302,Z1572,Z1572⟩,⟨(R u48 Z2364 48),Z6872,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3323⟩,⟨⟨Z764,Z4486,Z764,Z764⟩,⟨(R (R Z1791 u3 3) u51 51),Z5864,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2742,(R Z7313 u82 82),Z2742,Z2742⟩,Z3510⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3794,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R Z1200 u83 83) u85 85),Z4900,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u112 Z2058 112),(R (R (R Z6403 u21 21) u83 83) u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3009,(R Z7553 u82 82),Z3009,Z3009⟩⟩,⟨⟨Z354,Z4039,Z354,Z354⟩,⟨(R u32 Z1431 32),Z5145,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2238 u111 111),Z6682,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3167,(R (R Z7676 u21 21) u85 85),Z3167,Z3167⟩⟩,⟨⟨Z627,Z4298,Z627,Z627⟩,⟨(R u96 Z1604 96),Z5480,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2406 48),(R (R (R Z6959 u21 21) u83 83) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3359⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4531,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u100 Z1860 100),(R Z5978 u83 83),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2787,(R (R Z7341 u21 21) u85 85),Z2787,Z2787⟩,Z3566⟩⟩,⟨⟨⟨Z256,Z3850,Z256,Z256⟩,⟨(R u96 Z1238 96),Z4940,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2110,(R (R Z6456 u21 21) u85 85),Z2110,Z2110⟩,⟨(R Z3049 u115 115),(R (R Z7582 u83 83) u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z404,Z4110,Z404,Z404⟩,⟨Z1479,Z5208,Z1479,Z1479⟩,⟨(R u112 Z2281 112),Z6772,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3211,(R Z7730 u89 89),Z3211,Z3211⟩⟩,⟨⟨Z658,Z4355,Z658,Z658⟩,⟨(R u32 Z1642 32),Z5662,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2469 48),Z7066,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3428⟩,⟨⟨Z989,Z4615,Z989,Z989⟩,⟨(R (R u101 (R Z1922 u97 97) 101) u117 117),Z6090,(R (R u101 (R Z1922 u97 97) 101) u117 117),(R (R u101 (R Z1922 u97 97) 101) u117 117)⟩,⟨(R (R Z2835 u115 115) u117 117),Z7393,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z3633⟩⟩,⟨⟨⟨Z282,Z3872,Z282,Z282⟩,⟨(R Z1333 u10 10),Z5061,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u74 Z2169 74),(R (R Z6481 u21 21) u85 85),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3099,(R (R (R Z7634 u21 21) u85 85) u89 89),Z3099,Z3099⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4178,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1530 32),Z5257,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u101 Z2330 101),(R Z6816 u83 83),(R u101 Z2330 101),(R u101 Z2330 101)⟩,(R Z3262 u111 111)⟩,⟨⟨(R u74 Z715 74),Z4407,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1658 96),Z5744,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2646,(R (R Z7115 u21 21) u85 85),Z2646,Z2646⟩,Z3460⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z4694,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨(R u101 Z1959 101),Z6166,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨Z2887,(R (R Z7432 u21 21) u85 85),Z2887,Z2887⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3760,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1165,Z4757,Z1165,Z1165⟩,⟨Z2013,Z6340,Z2013,Z2013⟩,⟨Z2984,(R (R (R Z7507 u21 21) u82 82) u85 85),Z2984,Z2984⟩⟩,⟨⟨(R Z322 u3 3),Z3982,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R (R Z1410 u83 83) u89 89),Z5110,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2217,Z6585,Z2217,Z2217⟩,⟨Z3143,(R (R Z7657 u21 21) u85 85),Z3143,Z3143⟩⟩,⟨⟨(R u74 Z594 74),Z4243,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u32 Z1576 32),Z5306,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2378 112),Z6892,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3328⟩,⟨⟨(R Z774 u111 111),Z4502,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u100 Z1846 100),Z5871,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2749,(R Z7323 u83 83),Z2749,Z2749⟩,Z3533⟩⟩,⟨⟨⟨Z194,Z3821,Z194,Z194⟩,⟨(R u32 Z1209 32),Z4916,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 (R u100 Z2067 100) 112),(R Z6428 u83 83),(R u112 (R u100 Z2067 100) 112),(R u112 (R u100 Z2067 100) 112)⟩,⟨Z3026,(R (R (R (R Z7567 u21 21) u83 83) u85 85) u89 89),Z3026,Z3026⟩⟩,⟨⟨Z360,Z4054,Z360,Z360⟩,⟨(R u96 Z1445 96),Z5167,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2243 48),Z6698,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3180,(R (R Z7680 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨Z634,Z4314,Z634,Z634⟩,⟨(R u96 Z1608 96),Z5508,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2410 48),(R (R Z6973 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3380⟩,⟨⟨Z895,Z4539,Z895,Z895⟩,⟨(R u100 Z1866 100),Z6005,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2796,(R Z7346 u89 89),Z2796,Z2796⟩,Z3593⟩⟩,⟨⟨⟨Z262,Z3856,Z262,Z262⟩,⟨(R u96 Z1245 96),Z4998,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R Z6465 u21 21) u85 85),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3054,(R Z7595 u83 83),Z3054,Z3054⟩⟩,⟨⟨(R u74 Z501 74),Z4126,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1490 u21 21),Z5221,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2295,(R Z6782 u89 89),Z2295,Z2295⟩,⟨Z3232,Z7738,Z3232,Z3232⟩⟩,⟨⟨(R Z667 u73 73),Z4366,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1646 96),Z5694,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2479 112),(R (R (R Z7095 u21 21) u83 83) u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3434⟩,⟨⟨Z993,Z4646,Z993,Z993⟩,⟨Z1942,(R (R Z6122 u21 21) u85 85),Z1942,Z1942⟩,⟨Z2840,(R Z7406 u82 82),Z2840,Z2840⟩,Z3642⟩⟩,⟨⟨⟨Z289,Z3876,Z289,Z289⟩,⟨Z1360,Z5066,Z1360,Z1360⟩,⟨Z2176,(R (R Z6486 u21 21) u85 85),Z2176,Z2176⟩,⟨Z3105,(R (R (R Z7639 u21 21) u85 85) u89 89),Z3105,Z3105⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4194,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1534 32),Z5262,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u101 Z2341 101),(R (R Z6822 u21 21) u85 85),(R u101 Z2341 101),(R u101 Z2341 101)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z735,Z4419,Z735,Z735⟩,⟨Z1712,Z5749,Z1712,Z1712⟩,⟨(R u100 Z2671 100),Z7130,(R u100 Z2671 100),(R u100 Z2671 100)⟩,Z3467⟩,⟨⟨Z1095,Z4706,Z1095,Z1095⟩,⟨Z1968,Z6270,Z1968,Z1968⟩,⟨(R u113 Z2921 113),(R Z7441 u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨Z152,Z3764,Z152,Z152⟩,⟨Z1173,Z4770,Z1173,Z1173⟩,⟨Z2022,(R (R (R Z6354 u21 21) u82 82) u85 85),Z2022,Z2022⟩,⟨(R Z2993 u114 114),(R (R (R Z7511 u21 21) u82 82) u85 85),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z336,Z4002,Z336,Z336⟩,⟨(R u32 Z1414 32),Z5133,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2224,Z6646,Z2224,Z2224⟩,⟨(R Z3155 u117 117),(R (R Z7668 u21 21) u85 85),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u74 Z606 74),Z4254,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1580 32),Z5362,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2388 112),(R Z6932 u82 82),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3337⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4510,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u100 Z1851 100),Z5926,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2775,(R (R (R Z7332 u21 21) u85 85) u89 89),Z2775,Z2775⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3828,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1216 32),Z4922,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 (R u100 Z2074 100) 112),(R Z6446 u83 83),(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,⟨Z3032,(R (R (R Z7572 u21 21) u83 83) u85 85),Z3032,Z3032⟩⟩,⟨⟨Z378,Z4070,Z378,Z378⟩,⟨(R u96 Z1452 96),Z5184,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2255 48),(R (R Z6719 u21 21) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3189,(R (R Z7684 u21 21) u85 85),Z3189,Z3189⟩⟩,⟨⟨(R Z643 u9 9),Z4326,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1630 32),Z5541,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2458 48),(R (R Z6978 u21 21) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3393⟩,⟨⟨(R Z906 u50 50),Z4547,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u100 Z1870 100),Z6024,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2803,Z7357,Z2803,Z2803⟩,Z3614⟩⟩,⟨⟨⟨Z268,Z3860,Z268,Z268⟩,⟨(R (R Z1279 u9 9) u57 57),Z5043,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2141,(R (R Z6470 u21 21) u85 85),Z2141,Z2141⟩,⟨Z3075,(R Z7616 u83 83),Z3075,Z3075⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4146,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R Z1516 u85 85),Z5230,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2311,(R Z6802 u82 82),Z2311,Z2311⟩,⟨Z3236,Z7750,Z3236,Z3236⟩⟩,⟨⟨Z679,Z4378,Z679,Z679⟩,⟨(R u96 Z1650 96),Z5704,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2483 112),(R Z7104 u83 83),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3445⟩,⟨⟨Z998,Z4666,Z998,Z998⟩,⟨Z1950,Z6142,Z1950,Z1950⟩,⟨Z2862,(R (R (R Z7423 u21 21) u85 85) u89 89),Z2862,Z2862⟩,Z3649⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3880,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1371,Z5070,Z1371,Z1371⟩,⟨(R u74 Z2181 74),(R (R Z6490 u21 21) u85 85),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3115,(R (R Z7643 u21 21) u85 85),Z3115,Z3115⟩⟩,⟨⟨Z557,Z4206,Z557,Z557⟩,⟨(R u96 Z1548 96),Z5266,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2350 48),(R (R Z6826 u21 21) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z739,Z4438,Z739,Z739⟩,⟨(R (R Z1736 u36 36) u50 50),Z5833,(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7294 u83 83),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3495⟩,⟨⟨Z1114,Z4717,Z1114,Z1114⟩,⟨Z1977,Z6278,Z1977,Z1977⟩,⟨(R u113 Z2933 113),Z7469,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u3 3) u36 36),Z3771,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨(R (R Z1196 u83 83) u85 85),Z4779,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u48 Z2039 48),(R Z6380 u82 82),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2998 u114 114),(R Z7537 u82 82),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z349 u67 67),Z4026,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1424 32),Z5141,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2231,Z6660,Z2231,Z2231⟩,⟨Z3163,(R (R Z7672 u21 21) u85 85),Z3163,Z3163⟩⟩,⟨⟨Z620,Z4270,Z620,Z620⟩,⟨(R u96 Z1600 96),Z5430,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2402 48),Z6939,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3352⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4522,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u100 Z1856 100),Z5951,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R Z7337 u21 21) u85 85),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z3559⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3832,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u96 Z1229 96),Z4929,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2105 u9 9),(R (R (R Z6452 u21 21) u85 85) u89 89),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3041,(R (R (R Z7576 u21 21) u83 83) u85 85),Z3041,Z3041⟩⟩,⟨⟨Z391,Z4094,Z391,Z391⟩,⟨Z1466,Z5192,Z1466,Z1466⟩,⟨(R u112 Z2274 112),Z6741,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3205,(R Z7698 u89 89),Z3205,Z3205⟩⟩,⟨⟨Z648,Z4342,Z648,Z648⟩,⟨(R u32 Z1636 32),Z5597,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2465 48),Z6994,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3399⟩,⟨⟨(R Z958 u51 51),Z4598,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u101 Z1912 101),(R Z6046 u82 82),(R u101 Z1912 101),(R u101 Z1912 101)⟩,⟨Z2822,Z7364,Z2822,Z2822⟩,Z3618⟩⟩,⟨⟨⟨Z275,Z3864,Z275,Z275⟩,⟨Z1312,Z5057,Z1312,Z1312⟩,⟨(R Z2162 u10 10),(R (R Z6476 u21 21) u85 85),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3081,(R Z7621 u83 83),Z3081,Z3081⟩⟩,⟨⟨Z518,Z4162,Z518,Z518⟩,⟨(R u32 Z1520 32),Z5250,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u101 Z2326 101),(R Z6808 u83 83),(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨Z3255,Z7832,Z3255,Z3255⟩⟩,⟨⟨(R Z697 u10 10),Z4394,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1654 96),Z5727,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R Z7111 u21 21) u85 85),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3452⟩,⟨⟨Z1014,Z4682,Z1014,Z1014⟩,⟨(R u101 Z1955 101),Z6156,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨Z2867,(R (R Z7428 u21 21) u85 85),Z2867,Z2867⟩,Z3677⟩⟩,⟨⟨⟨Z308,Z3884,Z308,Z308⟩,⟨Z1376,Z5083,Z1376,Z1376⟩,⟨Z2201,(R Z6528 u89 89),Z2201,Z2201⟩,⟨(R Z3127 u57 57),(R (R Z7648 u21 21) u85 85),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R Z563 u67 67),Z4222,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1558 96),Z5287,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2360 48),(R Z6837 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3319⟩,⟨⟨Z748,Z4466,Z748,Z748⟩,⟨Z1765,Z5852,Z1765,Z1765⟩,⟨(R (R Z2705 u21 21) u37 37),Z7305,(R (R Z2705 u21 21) u37 37),(R (R Z2705 u21 21) u37 37)⟩,Z3503⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4726,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R Z1998 u37 37),Z6290,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2959,(R (R Z7492 u82 82) u83 83),Z2959,Z2959⟩,Z3722⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34821 ok34821)
