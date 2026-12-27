import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s33741 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 3260747) (lf 1204363) (lf 1204363)) (node (lf 11068316686594672508940) (lf 8043681221830785957916) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 121509793849485) (lf 1157518572118163468) (lf 121509793849485) (lf 121509793849485)) (node (lf 68727060930605) (lf 7305658327697637818380) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113810124955787) (lf 3441021) (lf 113810124955787) (lf 113810124955787)) (node (lf 93696104730989123407855638) (lf 8043744273325080887326) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8043744303020015894674) (lf 1157560354231730198) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905641074869) (lf 1125984577425457172) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 84628054252200188107210772) (lf 8043483056850111528976) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8389107741) (lf 9150566944242804670516) (lf 8389107741) (lf 8389107741)) (node (lf 16711885015) (lf 1157562556342026308) (lf 16711885015) (lf 16711885015)) (node (lf 9372076526007534436538) (lf 9076689879462610255894) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 122606218076311) (lf 7527091320773662916632) (lf 122606218076311) (lf 122606218076311)) (node (lf 117111747322053) (lf 9372026966613175435342) (lf 117111747322053) (lf 117111747322053)) (node (lf 6375989279) (lf 6125012661583527231496) (lf 6375989279) (lf 6375989279)) (node (lf 3424537) (lf 9076861025044543668262) (lf 3424537) (lf 3424537)))) (node (node (node (lf 110512261177481) (lf 3424597) (lf 110512261177481) (lf 110512261177481)) (node (lf 11142112670088899674126) (lf 9298275991627431346204) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 52232104534031) (lf 725164211931660302) (lf 52232104534031) (lf 52232104534031)) (node (lf 1080994218401956012) (lf 8707754992490189996044) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 82209907429036952849072140) (lf 981891931351760920) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639541) (lf 8855220876281263800364) (lf 8120639541) (lf 8120639541)) (node (lf 134704470319301) (lf 1157554856941944858) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826975031351) (lf 1107978974740693012) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 87421711769747) (lf 9371720687753653223440) (lf 87421711769747) (lf 87421711769747)) (node (lf 8523341879) (lf 9298077847537477845046) (lf 8523341879) (lf 8523341879)) (node (lf 50033349713947) (lf 1099008062255956076) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445872513900345131228) (lf 891797393312727066) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1319071) (lf 9298275989428408090648) (lf 1319071) (lf 1319071)) (node (lf 110514274869385) (lf 9372026973210245202010) (lf 110514274869385) (lf 110514274869385)) (node (lf 761937) (lf 7305676339897124077576) (lf 761937) (lf 761937)) (node (lf 3522847) (lf 9002902914162754109482) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13624500363) (lf 3539297) (lf 13624500363) (lf 13624500363)) (node (lf 3288702993) (lf 7600869293167915466782) (lf 3288702993) (lf 3288702993)) (node (lf 5436465225) (lf 141297579147284) (lf 5436465225) (lf 5436465225)) (node (lf 139654084542638) (lf 7748380186566983991310) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 46731190542357) (lf 963877534318641198) (lf 46731190542357) (lf 46731190542357)) (node (lf 67624059232283) (lf 9371909854331165917228) (lf 67624059232283) (lf 67624059232283)) (node (lf 65426780905495) (lf 1157554857747251238) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144050661371592886) (lf 1062958370958917652) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 8043618172539944263818) (lf 7600977371862391160848) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 516145) (lf 9371864826031473524794) (lf 516145) (lf 516145)) (node (lf 138003407790235) (lf 8707493781512778776584) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445881521099733975230) (lf 9224137740059081523238) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1384489) (lf 9150296715071022415900) (lf 1384489) (lf 1384489)) (node (lf 181425459003467) (lf 1157502079175065608) (lf 181425459003467) (lf 181425459003467)) (node (lf 2105553) (lf 9224254817156718952456) (lf 2105553) (lf 2105553)) (node (lf 3522861) (lf 945866977925742642) (lf 3522861) (lf 3522861)))) (node (node (node (lf 112711552966797) (lf 3375481) (lf 112711552966797) (lf 112711552966797)) (node (lf 168229171806259) (lf 8043618172535514284062) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027399313) (lf 137449758998548) (lf 14027399313) (lf 14027399313)) (node (lf 1126035163149394130) (lf 882787994900283412) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 87421443301523) (lf 1117009268907638868) (lf 87421443301523) (lf 87421443301523)) (node (lf 138001260044443) (lf 7896125293534955274286) (lf 138001260044443) (lf 138001260044443)) (node (lf 8191327264458147414166) (lf 1157562554597195818) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69827243499579) (lf 7231871356900223533078) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 8117414157133615939724) (lf 5829873772398985314328) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1515681) (lf 9372062984415078187066) (lf 1515681) (lf 1515681)) (node (lf 14832853205) (lf 74770146295816) (lf 14832853205) (lf 14832853205)) (node (lf 3449251) (lf 7453376409769309945894) (lf 3449251) (lf 3449251))) (node (node (lf 32438747504683) (lf 8043591149838238384156) (lf 32438747504683) (lf 32438747504683)) (node (lf 59928820162635) (lf 945844441561317384) (lf 59928820162635) (lf 59928820162635)) (node (lf 16644964520) (lf 675616911396077580) (lf 16644964520) (lf 16644964520)) (node (lf 3375425) (lf 9076707920249398837318) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 106505) (lf 3457357) (lf 106505) (lf 106505)) (node (lf 11879686315) (lf 9371864809538799108124) (lf 11879686315) (lf 11879686315)) (node (lf 121509793800333) (lf 1157536164304470028) (lf 121509793800333) (lf 121509793800333)) (node (lf 1639371844329504812) (lf 9002758782482003574796) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 927837190414786698) (lf 3359103) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 135802505322647) (lf 9298140884738121613342) (lf 135802505322647) (lf 135802505322647)) (node (lf 1744981) (lf 765700457674129434) (lf 1744981) (lf 1744981)) (node (lf 1117027414004367540) (lf 891803990382395412) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 828750302635278472) (lf 6862900443329807499280) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16980091067) (lf 9372080995515052818484) (lf 16980091067) (lf 16980091067)) (node (lf 14564368537) (lf 1157554859894734918) (lf 14564368537) (lf 14564368537)) (node (lf 68727732019293) (lf 747682203894595610) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 122606218043535) (lf 8043618169236979400728) (lf 122606218043535) (lf 122606218043535)) (node (lf 116561924366530) (lf 9150566961834990714964) (lf 116561924366530) (lf 116561924366530)) (node (lf 17114587355) (lf 9076491713382424199176) (lf 17114587355) (lf 17114587355)) (node (lf 3244315) (lf 882798990016790570) (lf 3244315) (lf 3244315)))) (node (node (node (lf 109962438246537) (lf 3539287) (lf 109962438246537) (lf 109962438246537)) (node (lf 11879702695) (lf 8043537107742221467678) (lf 11879702695) (lf 11879702695)) (node (lf 14027448523) (lf 765700456868823054) (lf 14027448523) (lf 14027448523)) (node (lf 16175161551) (lf 9076707888363561631756) (lf 16175161551) (lf 16175161551))) (node (node (lf 97316510998665) (lf 981891931620196380) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416639157) (lf 7527091331768779194412) (lf 12416639157) (lf 12416639157)) (node (lf 990910679573217476) (lf 1157560354500165658) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 136905775538391) (lf 111055640870932) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 120407060603027) (lf 8043591143241168617488) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325111) (lf 9371900852629469298742) (lf 12819325111) (lf 12819325111)) (node (lf 104576584825608357357895706) (lf 1157562559026380908) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2089087) (lf 7453376403172240179226) (lf 2089087) (lf 2089087))) (node (node (lf 12148121769) (lf 6346391615862070296604) (lf 12148121769) (lf 12148121769)) (node (lf 13490512009) (lf 9372081028500401651824) (lf 13490512009) (lf 13490512009)) (node (lf 1827037) (lf 9076563770976462258184) (lf 1827037) (lf 1827037)) (node (lf 3506473) (lf 9002956957358282653738) (lf 3506473) (lf 3506473)))) (node (node (node (lf 24740957921293) (lf 3285391) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583703057) (lf 6863008537417445982238) (lf 7583703057) (lf 7583703057)) (node (lf 5436448785) (lf 17247387668) (lf 5436448785) (lf 5436448785)) (node (lf 13577380161132188794928) (lf 7453250295785603809294) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 3557007381) (lf 954870335869190202) (lf 3557007381) (lf 3557007381)) (node (lf 67624193450011) (lf 9372026947921477763116) (lf 67624193450011) (lf 67624193450011)) (node (lf 135804250415303) (lf 1157562554328760358) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440393785) (lf 1098989367538040852) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 15944730714125) (lf 9298077826646756917264) (lf 15944730714125) (lf 15944730714125)) (node (lf 1056825) (lf 7896161328929044070458) (lf 1056825) (lf 1056825)) (node (lf 9224371956933029609626) (lf 639585915219591176) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056889) (lf 945847186716246054) (lf 1056889) (lf 1056889))) (node (node (lf 11879653543) (lf 8043537106642709839900) (lf 11879653543) (lf 11879653543)) (node (lf 113813212455051) (lf 141296371138568) (lf 113813212455051) (lf 113813212455051)) (node (lf 1925315) (lf 9002902895471056437256) (lf 1925315) (lf 1925315)) (node (lf 3195187) (lf 8707755023276515573828) (lf 3195187) (lf 3195187)))) (node (node (node (lf 918828892453707914) (lf 3473785) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11363716799950966136882) (lf 9371783745845017919518) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1522266157846528083) (lf 1157516373765963798) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 66528305913909) (lf 1062931982679457812) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 118208171548823) (lf 5756068777307456864272) (lf 118208171548823) (lf 118208171548823)) (node (lf 9224227824150619963546) (lf 9372026949020989390894) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9076798001593970114710) (lf 141300800766002) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1702429936633724986) (lf 8707610882799672016918) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 34636696870935) (lf 8043483061248158040088) (lf 34636696870935) (lf 34636696870935)) (node (lf 2105505) (lf 7896161338824648720460) (lf 2105505) (lf 2105505)) (node (lf 14832804045) (lf 945830694041583624) (lf 14832804045) (lf 14832804045)) (node (lf 3383707) (lf 9076689888258703278118) (lf 3383707) (lf 3383707))) (node (node (lf 102816082665643) (lf 8043600157037493141532) (lf 102816082665643) (lf 102816082665643)) (node (lf 59929625469003) (lf 1157559253780561928) (lf 59929625469003) (lf 59929625469003)) (node (lf 1941739) (lf 882782497342128140) (lf 1941739) (lf 1941739)) (node (lf 3506497) (lf 9076861042636729712710) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 565261) (lf 3539279) (lf 565261) (lf 565261)) (node (lf 130303739125901) (lf 9371900838335818137628) (lf 130303739125901) (lf 130303739125901)) (node (lf 8117504253868195217548) (lf 1098966829160628236) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127639725) (lf 7305676342096147333132) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9346855575561) (lf 3473791) (lf 9346855575561) (lf 9346855575561)) (node (lf 1107989974287310998) (lf 9372026940224896368670) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 46734814781461) (lf 882794047985975322) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523817079) (lf 1098969576328445972) (lf 8523817079) (lf 8523817079))) (node (node (lf 972878685320454280) (lf 9297870661063897497616) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12684992669) (lf 9297996782744185028662) (lf 12684992669) (lf 12684992669)) (node (lf 1794139) (lf 1157562556476244038) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419804) (lf 7748380193164053757978) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8191210140627843104918) (lf 9150503878454858579992) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 963883583378350274) (lf 9372062998708729348180) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 14967038111) (lf 7305658325498614562824) (lf 14967038111) (lf 14967038111)) (node (lf 3391773) (lf 7748515309948968140842) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10403029131) (lf 3539291) (lf 10403029131) (lf 10403029131)) (node (lf 11745452175) (lf 9371720695450234617886) (lf 11745452175) (lf 11745452175)) (node (lf 113813078204559) (lf 1098966829294845966) (lf 113813078204559) (lf 113813078204559)) (node (lf 16174932143) (lf 909805195020632078) (lf 16174932143) (lf 16174932143))) (node (node (lf 7674638256168252850312) (lf 927848736225869854) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416622761) (lf 9371783753541599313964) (lf 12416622761) (lf 12416622761)) (node (lf 1098999269854716100) (lf 141298384650278) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 136905775308983) (lf 909834881834975252) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 120407194820755) (lf 9371765723749927010320) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819292335) (lf 9298140897932261146678) (lf 12819292335) (lf 12819292335)) (node (lf 122610245066955) (lf 5239505895649074839560) (lf 122610245066955) (lf 122610245066955)) (node (lf 14093889002893577273406) (lf 765703199473877030) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1474732) (lf 6862900449926877265948) (lf 1474732) (lf 1474732)) (node (lf 13490495625) (lf 88521021857818) (lf 13490495625) (lf 13490495625)) (node (lf 1826977) (lf 1062924286098292744) (lf 1826977) (lf 1826977)) (node (lf 3244331) (lf 909834881834975282) (lf 3244331) (lf 3244331)))) (node (node (node (lf 95117487743115) (lf 3457393) (lf 95117487743115) (lf 95117487743115)) (node (lf 16174686383) (lf 9150404802561591132190) (lf 16174686383) (lf 16174686383)) (node (lf 14027448525) (lf 111061479538708) (lf 14027448525) (lf 14027448525)) (node (lf 1974481) (lf 9224254820455253835790) (lf 1974481) (lf 1974481))) (node (node (lf 1237015) (lf 954875284275494988) (lf 1237015) (lf 1237015)) (node (lf 67623924883483) (lf 9150404811357684154414) (lf 67623924883483) (lf 67623924883483)) (node (lf 122609976631447) (lf 1157533967294447658) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712130805) (lf 1108000964973576212) (lf 16712130805) (lf 16712130805))) (node (node (lf 51129237069837) (lf 7896161305839299887120) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564857) (lf 9150548933142830039098) (lf 1564857) (lf 1564857)) (node (lf 6241869901) (lf 7231763262812585050120) (lf 6241869901) (lf 6241869901)) (node (lf 2105593) (lf 1125991174495420454) (lf 2105593) (lf 2105593))) (node (node (lf 12416524455) (lf 9297933718055750565916) (lf 12416524455) (lf 12416524455)) (node (lf 129207314800843) (lf 747686057956655112) (lf 129207314800843) (lf 129207314800843)) (node (lf 974887) (lf 9076707886164538376200) (lf 974887) (lf 974887)) (node (lf 3326259) (lf 9076707919149887209540) (lf 3326259) (lf 3326259)))) (node (node (node (lf 43432789811215) (lf 3219847) (lf 43432789811215) (lf 43432789811215)) (node (lf 16443220149) (lf 9150503881753393463326) (lf 16443220149) (lf 16443220149)) (node (lf 120410953392339) (lf 1157532866440626198) (lf 120410953392339) (lf 120410953392339)) (node (lf 1675407238955171892) (lf 84665750994964) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 118209782145171) (lf 8043465042451602014224) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094124077) (lf 7822257255745224917044) (lf 4094124077) (lf 4094124077)) (node (lf 8120901717) (lf 141303753916466) (lf 8120901717) (lf 8120901717)) (node (lf 140204578857147) (lf 7305676347593705472022) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 52231030431771) (lf 8855148807692109463576) (lf 52231030431771) (lf 52231030431771)) (node (lf 1663171) (lf 9150566957436944203852) (lf 1663171) (lf 1663171)) (node (lf 14832738461) (lf 1125974681820758024) (lf 14832738461) (lf 14832738461)) (node (lf 3408145) (lf 9002920926362240368678) (lf 3408145) (lf 3408145))) (node (node (lf 102816082649227) (lf 7600896313666168111132) (lf 102816082649227) (lf 102816082649227)) (node (lf 100344237589254090412032012) (lf 1157562552315494408) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2056427) (lf 1107962482066096140) (lf 2056427) (lf 2056427)) (node (lf 3227973) (lf 9224480031222948347974) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 22541666230281) (lf 3277139) (lf 22541666230281) (lf 22541666230281)) (node (lf 8707709976289488486540) (lf 9150566931048665137180) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898083468) (lf 1157562552583929868) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057627309) (lf 9076680866765797359628) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 44531361882121) (lf 963877532305375248) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825655861) (lf 8043618178033072422952) (lf 3825655861) (lf 3825655861)) (node (lf 102762974726248130400518164) (lf 1157536165243994138) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8121147447) (lf 891806189405683732) (lf 8121147447) (lf 8121147447))) (node (node (lf 50031738724379) (lf 7822194185559232315408) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341791) (lf 9371846809433940754486) (lf 4228341791) (lf 4228341791)) (node (lf 52232909905947) (lf 1157562556744679498) (lf 52232909905947) (lf 52232909905947)) (node (lf 114852675792886373586534460) (lf 9224119719063502241818) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270367) (lf 9298122867041077215256) (lf 270367) (lf 270367)) (node (lf 1646665) (lf 9298276023513268551766) (lf 1646665) (lf 1646665)) (node (lf 778333) (lf 9002758780282980319240) (lf 778333) (lf 778333)) (node (lf 3522845) (lf 9224254835848416624682) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11476787339) (lf 3440993) (lf 11476787339) (lf 11476787339)) (node (lf 7010555477762724118670) (lf 8855220868584682405918) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14966972615) (lf 1157562552718147598) (lf 14966972615) (lf 14966972615)) (node (lf 17114456239) (lf 747675606824828942) (lf 17114456239) (lf 17114456239))) (node (node (lf 14161240211) (lf 1135014319085289502) (lf 14161240211) (lf 14161240211)) (node (lf 16711622825) (lf 9150503889449974857772) (lf 16711622825) (lf 16711622825)) (node (lf 65426915254295) (lf 1157536166049300518) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204310192311) (lf 1107993268392067092) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 120409073868947) (lf 8043618164838932889616) (lf 120409073868947) (lf 120409073868947)) (node (lf 17114325167) (lf 9372080996614564446262) (lf 17114325167) (lf 17114325167)) (node (lf 138003676356763) (lf 630578717978099720) (lf 138003676356763) (lf 138003676356763)) (node (lf 17114816703) (lf 7748398214159633039398) (lf 17114816703) (lf 17114816703))) (node (node (lf 100617059377319) (lf 7822131141761518780444) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 141303753916449) (lf 1663051) (lf 1663051)) (node (lf 1810593) (lf 7748515291257270468616) (lf 1810593) (lf 1810593)) (node (lf 3375405) (lf 945864778902454322) (lf 3375405) (lf 3375405)))) (node (node (node (lf 112711552835723) (lf 3178869) (lf 112711552835723) (lf 112711552835723)) (node (lf 16174686353) (lf 7527109338470707314718) (lf 16174686353) (lf 16174686353)) (node (lf 14027432137) (lf 141303082745876) (lf 14027432137) (lf 14027432137)) (node (lf 16443662547) (lf 693636807732150292) (lf 16443662547) (lf 16443662547))) (node (node (lf 47832447049751) (lf 963883583041880142) (lf 47832447049751) (lf 47832447049751)) (node (lf 138001394393243) (lf 8855274920576303972398) (lf 138001394393243) (lf 138001394393243)) (node (lf 135804653068487) (lf 1098971778372239402) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056315) (lf 1126034055449444372) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736230924) (lf 9371927853336512643088) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1548465) (lf 9150566947541339553850) (lf 1548465) (lf 1548465)) (node (lf 6241820701) (lf 675614712372822024) (lf 6241820701) (lf 6241820701)) (node (lf 3285391) (lf 8707745999584586399782) (lf 3285391) (lf 3285391))) (node (node (lf 12416524425) (lf 8043564128240474112028) (lf 12416524425) (lf 12416524425)) (node (lf 8634058123378647646346) (lf 882794046778015752) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16712081577) (lf 9224479997138087886856) (lf 16712081577) (lf 16712081577)) (node (lf 3506487) (lf 9076897070334237114436) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1216014783430770703) (lf 3342715) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 30239992635415) (lf 9150512888952648220702) (lf 30239992635415) (lf 30239992635415)) (node (lf 133604958691475) (lf 1062938032812687382) (lf 133604958691475) (lf 133604958691475)) (node (lf 139104664576181) (lf 945840589646282772) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 963870386419859607) (lf 6715317483540607893520) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4094074909) (lf 9371864822732938641460) (lf 4094074909) (lf 4094074909)) (node (lf 8120901657) (lf 1157540566109143108) (lf 8120901657) (lf 8120901657)) (node (lf 9372081034555501134010) (lf 7453367393773962166294) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 86441664369572614550798350) (lf 9371720692151699734552) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 5167980613) (lf 9372026965513663807564) (lf 5167980613) (lf 5167980613)) (node (lf 6376087583) (lf 7748308125674411048968) (lf 6376087583) (lf 6376087583)) (node (lf 3522833) (lf 9002956955159259398182) (lf 3522833) (lf 3522833))) (node (node (lf 1053944579064422538) (lf 8855274910680699322396) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 114912724082829) (lf 725164211797442572) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846250155) (lf 7305604284502109274124) (lf 16846250155) (lf 16846250155)) (lf 3539273))))) (node (node (node (node (node (lf 1597579) (lf 3293515) (lf 1597579) (lf 1597579)) (node (lf 90673421238059478307651596) (lf 8043699236229295472668) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886871693) (lf 882794047046451212) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722466349) (lf 7453232280287582666764) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 113811198697611) (lf 3473789) (lf 113811198697611) (lf 113811198697611)) (node (lf 93696104730989123407757334) (lf 9298122870339612098590) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8929188018558074372242) (lf 1125988427595989014) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664330421) (lf 765703198936973332) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 84628054252200188107210760) (lf 9297861653864642740240) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685107381) (lf 9298140896832749518900) (lf 12685107381) (lf 12685107381)) (node (lf 14564384921) (lf 1157536168196784198) (lf 14564384921) (lf 14564384921)) (node (lf 2072701) (lf 9224263832052555104278) (lf 2072701) (lf 2072701))) (node (node (lf 105014032031887) (lf 7896026202248525037592) (lf 105014032031887) (lf 105014032031887)) (node (lf 954875284611965122) (lf 9372081009808703979598) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 8523603999) (lf 7231817306008113594376) (lf 8523603999) (lf 8523603999)) (node (lf 3473689) (lf 9224434977634488516646) (lf 3473689) (lf 3473689)))) (node (node (node (lf 110512261243017) (lf 3539285) (lf 110512261243017) (lf 110512261243017)) (node (lf 11142112670088899641358) (lf 9372062967922403770396) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 100948774286038799349235726) (lf 1157509776159227918) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135037413930401964) (lf 9002902897670079692812) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 82209907429036952849072136) (lf 878288799225069596) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825541145) (lf 9297942734051098345516) (lf 3825541145) (lf 3825541145)) (node (lf 134704738771141) (lf 1098966830100152346) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986667575) (lf 1125993373518610452) (lf 7986667575) (lf 7986667575))) (node (node (lf 102815008792731) (lf 7527055287578597376016) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228243487) (lf 9371864823832450269238) (lf 4228243487) (lf 4228243487)) (node (lf 67626072694811) (lf 1157559260491448428) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445872513900345000124) (lf 7453367395972985421850) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319069) (lf 9372062965723380514840) (lf 1319069) (lf 1319069)) (node (lf 14027399367) (lf 9298276025712291807322) (lf 14027399367) (lf 14027399367)) (node (lf 1056857) (lf 7453250292487068925960) (lf 1056857) (lf 1056857)) (node (lf 3211559) (lf 9076689890457726533674) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7453250302387237781643) (lf 3424615) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583703085) (lf 7822230222052832739358) (lf 7583703085) (lf 7583703085)) (node (lf 7583965263) (lf 91270269943828) (lf 7583965263) (lf 7583965263)) (node (lf 139653681889454) (lf 9076545759876487626766) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 3556974613) (lf 981891932828155950) (lf 3556974613) (lf 3556974613)) (node (lf 34638576115739) (lf 8855419034664868462636) (lf 34638576115739) (lf 34638576115739)) (node (lf 103367511432038939215151174) (lf 1157559255793827878) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1144050111280234678) (lf 1098987168514752532) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 8043618171440365453450) (lf 7822338300747308433424) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 499769) (lf 7896134307331279798330) (lf 499769) (lf 499769)) (node (lf 9224371956933029675210) (lf 9002641686692668473352) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105473) (lf 882796790993535014) (lf 2105473) (lf 2105473))) (node (node (lf 10920724719606218145800) (lf 9297870667660967264284) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 181425459019851) (lf 725157614459142152) (lf 181425459019851) (lf 181425459019851)) (node (lf 1712289) (lf 7453376393276635529224) (lf 1712289) (lf 1712289)) (node (lf 3359023) (lf 1107996566926999602) (lf 3359023) (lf 3359023)))) (node (node (node (lf 774704907479523466) (lf 3408249) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1482805) (lf 8855274911780210950174) (lf 1482805) (lf 1482805)) (node (lf 16174948497) (lf 141304022384660) (lf 16174948497) (lf 16174948497)) (node (lf 2007157) (lf 891795194289242132) (lf 2007157) (lf 2007157))) (node (node (lf 100615582834835) (lf 981902379597906006) (lf 100615582834835) (lf 100615582834835)) (node (lf 855787295844155546) (lf 9150503890549486485550) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 9076798002144061571222) (lf 141300398063666) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1702429936701104218) (lf 7305658333195195957270) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 990895282853224588) (lf 6715317487938654404632) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 2105529) (lf 9372080998813587701818) (lf 2105529) (lf 2105529)) (node (lf 14832853197) (lf 882780298318872584) (lf 14832853197) (lf 14832853197)) (node (lf 3482023) (lf 7748524314949199642662) (lf 3482023) (lf 3482023))) (node (node (lf 163830319906859) (lf 9371756723147742019612) (lf 163830319906859) (lf 163830319906859)) (node (lf 51132458688581) (lf 1157540562082611208) (lf 51132458688581) (lf 51132458688581)) (node (lf 16107765928) (lf 693631310173995020) (lf 16107765928) (lf 16107765928)) (node (lf 3408193) (lf 9224281872839343685702) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 172041) (lf 3490125) (lf 172041) (lf 172041)) (node (lf 12684992683) (lf 8043708243428550230044) (lf 12684992683) (lf 12684992683)) (node (lf 130305886822541) (lf 945844441829752844) (lf 130305886822541) (lf 130305886822541)) (node (lf 1639378441399271468) (lf 9076545758776975998988) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 927837191354318991) (lf 3383707) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 135801968320663) (lf 9371927861033094037534) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327403610195) (lf 1157518573057687578) (lf 64327403610195) (lf 64327403610195)) (node (lf 1135041812513849524) (lf 909818389160312852) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 972865490711134344) (lf 7526983229984559317008) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12685058221) (lf 8043618185729653817398) (lf 12685058221) (lf 12685058221)) (node (lf 16711885001) (lf 1157559257941311558) (lf 16711885001) (lf 16711885001)) (node (lf 68727732019261) (lf 7231871359099246788634) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 122608365592727) (lf 9297996766251510611992) (lf 122608365592727) (lf 122608365592727)) (node (lf 1630279) (lf 9298140914424935563348) (lf 1630279) (lf 1630279)) (node (lf 14967070879) (lf 6272640657369000624136) (lf 14967070879) (lf 14967070879)) (node (lf 3277083) (lf 891806189405749290) (lf 3277083) (lf 3277083)))) (node (node (node (lf 109962438312073) (lf 3178841) (lf 109962438312073) (lf 109962438312073)) (node (lf 96218744414351) (lf 6862963501421172195358) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858300559) (lf 88520215904270) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175161519) (lf 747675606019375118) (lf 16175161519) (lf 16175161519))) (node (node (lf 114908697043081) (lf 878297595452440606) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416639145) (lf 9371765739143089799212) (lf 12416639145) (lf 12416639145)) (node (lf 1098999269854716114) (lf 1125988427864424474) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905775538359) (lf 134148203626516) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 102814874558603) (lf 6863008529720864587792) (lf 102814874558603) (lf 102814874558603)) (node (lf 12819325103) (lf 8043744286519220420662) (lf 12819325103) (lf 12819325103)) (node (lf 121510733439179) (lf 1157560360539963508) (lf 121510733439179) (lf 121510733439179)) (node (lf 14093889002893577470046) (lf 9076689881661633511450) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 12081004712) (lf 6420178592157042720796) (lf 12081004712) (lf 12081004712)) (node (lf 14027399365) (lf 9372081032898448162936) (lf 14027399365) (lf 14027399365)) (node (lf 1827033) (lf 9224137723566407106568) (lf 1827033) (lf 1827033)) (node (lf 3522857) (lf 9003074050948594499626) (lf 3522857) (lf 3522857)))) (node (node (node (lf 42333143965709) (lf 3375473) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702701) (lf 7527091324072197799966) (lf 11879702701) (lf 11879702701)) (node (lf 7583965257) (lf 107762944606228) (lf 7583965257) (lf 7583965257)) (node (lf 1657395039200477232) (lf 882783596854001678) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 5704491029) (lf 981891933633462330) (lf 5704491029) (lf 5704491029)) (node (lf 32439015923739) (lf 9372062976718496792620) (lf 32439015923739) (lf 32439015923739)) (node (lf 119311441649815) (lf 93469293297706) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643749955258445950812216) (lf 1107996566926999572) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 33537051025429) (lf 9371864802941729341456) (lf 33537051025429) (lf 33537051025429)) (node (lf 1056817) (lf 8043735281518988918842) (lf 1056817) (lf 1056817)) (node (lf 9224362949183415074970) (lf 6124958618387998687240) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1056881) (lf 1062940778772709414) (lf 1056881) (lf 1056881))) (node (node (lf 12416524455) (lf 6862963500321660567580) (lf 12416524455) (lf 12416524455)) (node (lf 129207314784459) (lf 725162012505718792) (lf 129207314784459) (lf 129207314784459)) (node (lf 1990851) (lf 9076689871766028861448) (lf 1990851) (lf 1990851)) (node (lf 3227955) (lf 9002902928456405270596) (lf 3227955) (lf 3227955)))) (node (node (node (lf 918828892453732493) (lf 3506553) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 93091568025198314593337364) (lf 8043681222930297585694) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 185823237144659) (lf 765700457405693974) (lf 185823237144659) (lf 185823237144659)) (node (lf 68727329169461) (lf 1098960780235292692) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118209782161559) (lf 6346364587667236257808) (lf 118209782161559) (lf 118209782161559)) (node (lf 1126003273486385306) (lf 9372080992216517935150) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 5973401685) (lf 141301337702450) (lf 5973401685) (lf 5973401685)) (node (lf 140204713140467) (lf 9002758787979561713686) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 52228882915351) (lf 9371648634557661675544) (lf 52228882915351) (lf 52228882915351)) (node (lf 9445588753034933305504) (lf 9298113888429124780108) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980353237) (lf 1062924286098046984) (lf 16980353237) (lf 16980353237)) (node (lf 3211535) (lf 9224263840848648126502) (lf 3211535) (lf 3211535))) (node (node (lf 96218878664843) (lf 9371765730346996776988) (lf 96218878664843) (lf 96218878664843)) (node (lf 59928551710733) (lf 1107974028146950152) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846266603) (lf 891789696731086860) (lf 16846266603) (lf 16846266603)) (node (lf 3522881) (lf 9224434995226674561094) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 565269) (lf 3162451) (lf 565269) (lf 565269)) (node (lf 11879686285) (lf 8043744272225569259548) (lf 11879686285) (lf 11879686285)) (node (lf 8707800064226900869260) (lf 1157559254048997388) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307900154029) (lf 891789696731332620) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 26939175854093) (lf 3506559) (lf 26939175854093) (lf 26939175854093)) (node (lf 1107986675685179542) (lf 9298275992726942973982) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 64327135158293) (lf 891801247240732698) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827109511255) (lf 1107976775717404692) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1269787) (lf 6641602564839673528336) (lf 1269787) (lf 1269787)) (node (lf 16980091053) (lf 9371783759039157452854) (lf 16980091053) (lf 16980091053)) (node (lf 51133398278219) (lf 1157554860163170378) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419772) (lf 8707610884998695272474) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8191210140627843104910) (lf 9298077831044803428376) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 113263121064130) (lf 9372081013107238862932) (lf 113263121064130) (lf 113263121064130)) (node (lf 17114587343) (lf 7453232278088559411208) (lf 17114587343) (lf 17114587343)) (node (lf 3440925) (lf 8707746001783609655338) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11476770955) (lf 3318163) (lf 11476770955) (lf 11476770955)) (node (lf 12819226791) (lf 6641611579735509680158) (lf 12819226791) (lf 12819226791)) (node (lf 14966972619) (lf 1157559254183215118) (lf 14966972619) (lf 14966972619)) (node (lf 17114685647) (lf 6125012664882062114830) (lf 17114685647) (lf 17114685647))) (node (node (lf 7674638256168252833928) (lf 963877533244899358) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416622745) (lf 7896125292435443646508) (lf 12416622745) (lf 12416622745)) (node (lf 1761367) (lf 1157532867514368038) (lf 1761367) (lf 1761367)) (node (lf 140204310421719) (lf 945863679390810132) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 102815008776331) (lf 7527109330774125920272) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819292319) (lf 9372026953419035902006) (lf 12819292319) (lf 12819292319)) (node (lf 138003676356819) (lf 630578715964833800) (lf 138003676356819) (lf 138003676356819)) (node (lf 14093889002893308837950) (lf 7231889380094826070054) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1368103) (lf 7379409283991684235292) (lf 1368103) (lf 1368103)) (node (lf 14027399305) (lf 141301337702433) (lf 14027399305) (lf 14027399305)) (node (lf 1810649) (lf 1107960283043086344) (lf 1810649) (lf 1810649)) (node (lf 3260715) (lf 1107993268392067122) (lf 3260715) (lf 3260715)))) (node (node (node (lf 112709673787531) (lf 3482023) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879686313) (lf 9297978755151535980574) (lf 11879686313) (lf 11879686313)) (node (lf 14027448521) (lf 115459526115348) (lf 14027448521) (lf 14027448521)) (node (lf 1974449) (lf 7453376396575170412558) (lf 1974449) (lf 1974449))) (node (node (lf 30238650343447) (lf 963882483530252364) (lf 30238650343447) (lf 30238650343447)) (node (lf 94905178124558541550665754) (lf 7527109347266800336942) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 135804116164807) (lf 1157540564364312618) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130777) (lf 1099008059235991572) (lf 16712130777) (lf 16712130777))) (node (node (lf 85835946946058649289785356) (lf 8043735258429244735504) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564849) (lf 9298122885732774887482) (lf 1564849) (lf 1564849)) (node (lf 8389369947) (lf 7305550239107557474312) (lf 8389369947) (lf 8389369947)) (node (lf 2105585) (lf 7305793449980110340134) (lf 2105585) (lf 2105585))) (node (node (lf 11342766217) (lf 9371720694350722990108) (lf 11342766217) (lf 11342766217)) (node (lf 8634058124478226456770) (lf 1157516372826439688) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 581671) (lf 9224281838754483224584) (lf 581671) (lf 581671)) (node (lf 3391797) (lf 9224281871739832057924) (lf 3391797) (lf 3391797)))) (node (node (node (lf 43433863553039) (lf 3244411) (lf 43433863553039) (lf 43433863553039)) (node (lf 134153036562613) (lf 9298077834343338311710) (lf 134153036562613) (lf 134153036562613)) (node (lf 118211795902611) (lf 1157533965952270358) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905641320661) (lf 882790193923571732) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 819742003801809042) (lf 9371630615761105649680) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4094124061) (lf 8043618184630142189620) (lf 4094124061) (lf 4094124061)) (node (lf 5973385241) (lf 137449758998578) (lf 5973385241) (lf 5973385241)) (node (lf 138005018534075) (lf 891795194289471510) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 34636696838159) (lf 9297870665461944008728) (lf 34636696838159) (lf 34636696838159)) (node (lf 1728707) (lf 9298140910026889052236) (lf 1728707) (lf 1728707)) (node (lf 6376087639) (lf 6124994647185017716744) (lf 6376087639) (lf 6376087639)) (node (lf 3440913) (lf 9076707902657212792870) (lf 3440913) (lf 3440913))) (node (node (lf 1053944579064430763) (lf 7822257242551085383708) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 100344827939109294114947084) (lf 88520081440780) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1925323) (lf 1125976880844013580) (lf 1925323) (lf 1925323)) (node (lf 3293509) (lf 9076897073632771997770) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 40133852274697) (lf 3293523) (lf 40133852274697) (lf 40133852274697)) (node (lf 1433647) (lf 9298140883638609985564) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 141296773791758) (lf 1695823) (lf 1695823)) (node (lf 139104127393965) (lf 9224254819355742208012) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 44533509398537) (lf 981891930814890000) (lf 44533509398537) (lf 44533509398537)) (node (lf 3825655833) (lf 9372026945722454507560) (lf 3825655833) (lf 3825655833)) (node (lf 119311307530437) (lf 945844442769276954) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528440148023) (lf 909820588183601172) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 50031738740763) (lf 7895981161854204739600) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341883) (lf 7896125297933001785398) (lf 8523341883) (lf 8523341883)) (node (lf 52232909840411) (lf 1157554860700041298) (lf 52232909840411) (lf 52232909840411)) (node (lf 139105067245805) (lf 7231889373497756303386) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 270365) (lf 9371909843336049639448) (lf 270365) (lf 270365)) (node (lf 12101460473106039078920) (lf 9372062999808240975958) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 778329) (lf 9076545756577952743432) (lf 778329) (lf 778329)) (node (lf 3359007) (lf 7453376411968333201450) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13624270987) (lf 3473761) (lf 13624270987) (lf 13624270987)) (node (lf 3288719405) (lf 9150368773764572102686) (lf 3288719405) (lf 3288719405)) (node (lf 13893165199) (lf 88520752545812) (lf 13893165199) (lf 13893165199)) (node (lf 139654084772046) (lf 7231871352502177021966) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 115459056910483) (lf 954870334661230632) (lf 115459056910483) (lf 115459056910483)) (node (lf 16711622809) (lf 9298077842039919706156) (lf 16711622809) (lf 16711622809)) (node (lf 65426781003847) (lf 945847192018108454) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144050661371822294) (lf 1126007667169984532) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 6862900449933387776138) (lf 9297996761853464100880) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 17114325151) (lf 8043681238323460374586) (lf 17114325151) (lf 17114325151)) (node (lf 138003407855819) (lf 7231754255613330292744) (lf 138003407855819) (lf 138003407855819)) (node (lf 17114783967) (lf 8707628905994274553894) (lf 17114783967) (lf 17114783967))) (node (node (lf 11678318759) (lf 7895918118056491204636) (lf 11678318759) (lf 11678318759)) (node (lf 50033081294923) (lf 141304022384673) (lf 50033081294923) (lf 50033081294923)) (node (lf 1777873) (lf 8707745983091911983112) (lf 1777873) (lf 1777873)) (node (lf 3391789) (lf 1062958370958917682) (lf 3391789) (lf 3391789)))) (node (node (node (lf 95118293082253) (lf 3309941) (lf 95118293082253) (lf 95118293082253)) (node (lf 32439284441139) (lf 7600896314765679738910) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948557) (lf 141303619682324) (lf 16174948557) (lf 16174948557)) (node (lf 16846348531) (lf 747680004065902612) (lf 16846348531) (lf 16846348531))) (node (node (lf 1252030385236410391) (lf 981897981551394894) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 105015911211163) (lf 9150422825756193669166) (lf 105015911211163) (lf 105015911211163)) (node (lf 135804653068439) (lf 1157559256062263338) (lf 135804653068439) (lf 135804653068439)) (node (lf 69827377979483) (lf 6125012669280108625942) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 103914386186381) (lf 9372026932528314974224) (lf 103914386186381) (lf 103914386186381)) (node (lf 1548449) (lf 9298140900131284402234) (lf 1548449) (lf 1548449)) (node (lf 8389369933) (lf 693629111150739464) (lf 8389369933) (lf 8389369933)) (node (lf 3318163) (lf 9002893904764476096550) (lf 3318163) (lf 3318163))) (node (node (lf 1515689) (lf 9371729701549977747484) (lf 1515689) (lf 1515689)) (node (lf 8634058124478159274122) (lf 891801246032773128) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16174882985) (lf 6124958620587021942796) (lf 16174882985) (lf 16174882985)) (node (lf 3522871) (lf 7748542346939895201862) (lf 3522871) (lf 3522871)))) (node (node (node (lf 113809185431691) (lf 3375485) (lf 113809185431691) (lf 113809185431691)) (node (lf 65424633258023) (lf 9298086841542593069086) (lf 65424633258023) (lf 65424633258023)) (node (lf 120410953375891) (lf 1157554856673509398) (lf 120410953375891) (lf 120410953375891)) (node (lf 134706483601589) (lf 1062934181702746132) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 963870386419851410) (lf 6862891436130552741904) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8389107765) (lf 8855392017465150701620) (lf 8389107765) (lf 8389107765)) (node (lf 103972048106303450790821912) (lf 1157554859760517188) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 9372081034555501002938) (lf 9076680872263355498518) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 86441664369572614550765582) (lf 6862972505321892069400) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 5704851525) (lf 9298276018015710412876) (lf 5704851525) (lf 5704851525)) (node (lf 8523604055) (lf 8707538817509052563464) (lf 8523604055) (lf 8523604055)) (node (lf 3211543) (lf 9076743931454231822374) (lf 3211543) (lf 3211543))) (node (node (lf 1417261) (lf 9150422815860589019164) (lf 1417261) (lf 1417261)) (node (lf 121509793849541) (lf 1157509776025010188) (lf 121509793849541) (lf 121509793849541)) (node (lf 15772246187) (lf 6272640659568023879692) (lf 15772246187) (lf 15772246187)) (lf 3162443))))) (node (node (node (node (node (lf 1597587) (lf 3342667) (lf 1597587) (lf 1597587)) (node (lf 11068532865973856059404) (lf 9150503880653881835548) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 114912724033677) (lf 1157532865769537548) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792233005) (lf 7748380185467472363532) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 783713206245908618) (lf 3506557) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 135802102669479) (lf 8855419026968287068190) (lf 135802102669479) (lf 135802102669479)) (node (lf 8929206032956583854226) (lf 747686059164614682) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135043461982863572) (lf 91262820859924) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 84628054252200188107194376) (lf 9371648630159615164432) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685107373) (lf 9372026952319524274228) (lf 12685107373) (lf 12685107373)) (node (lf 14564368585) (lf 945864784204152902) (lf 14564368585) (lf 14564368585)) (node (lf 68727732084845) (lf 9076707893861119770646) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 122608365592731) (lf 9297978751853001097240) (lf 122608365592731) (lf 122608365592731)) (node (lf 112163609419970) (lf 8043744303011894837332) (lf 112163609419970) (lf 112163609419970)) (node (lf 14967070935) (lf 7305604282303086018568) (lf 14967070935) (lf 14967070935)) (node (lf 3490073) (lf 9076897053841562697766) (lf 3490073) (lf 3490073)))) (node (node (node (lf 92369178460297) (lf 3359063) (lf 92369178460297) (lf 92369178460297)) (node (lf 97318524510375) (lf 9372080982320913285148) (lf 97318524510375) (lf 97318524510375)) (node (lf 12322848423588720590862) (lf 747686058359308302) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1135039063399170220) (lf 9076689873965052117004) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 82209907429036952849055752) (lf 878304192388087836) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639529) (lf 9371729710346070769708) (lf 8120639529) (lf 8120639529)) (node (lf 134705007206597) (lf 1157559254988521498) (lf 134705007206597) (lf 134705007206597)) (node (lf 13798732086666477617206) (lf 107756703334420) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 120407194837147) (lf 6862999522521609830416) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341871) (lf 8043708257722201391158) (lf 8523341871) (lf 8523341871)) (node (lf 67626072629275) (lf 1157560360003092588) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445872513899808129212) (lf 9076680874462378754074) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1319065) (lf 9372080980121890029592) (lf 1319065) (lf 1319065)) (node (lf 14564270279) (lf 9372081016405773746266) (lf 14564270279) (lf 14564270279)) (node (lf 1056849) (lf 8707628889501600137224) (lf 1056849) (lf 1056849)) (node (lf 3424553) (lf 9224263843047671382058) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1155085) (lf 3178861) (lf 1155085) (lf 1155085)) (node (lf 3288670225) (lf 8043591150937750011934) (lf 3288670225) (lf 3288670225)) (node (lf 5436465169) (lf 141298384551956) (lf 5436465169) (lf 5436465169)) (node (lf 1974385) (lf 9224119712466432475150) (lf 1974385) (lf 1974385))) (node (node (lf 5704458261) (lf 963877534855512118) (lf 5704458261) (lf 5704458261)) (node (lf 67624193450035) (lf 9298140892434703007788) (lf 67624193450035) (lf 67624193450035)) (node (lf 103367511432038939215151126) (lf 1107976778603741222) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2039929) (lf 1107994367903711252) (lf 2039929) (lf 2039929))) (node (node (lf 8043618172539877081226) (lf 7896125277042280857616) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 499761) (lf 8043708259921224646714) (lf 499761) (lf 499761)) (node (lf 8191345281055680184474) (lf 9076428662987640897544) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056895) (lf 891803990382493734) (lf 1056895) (lf 1056895))) (node (node (lf 10920724719606218145800) (lf 9371657643955939688476) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 120410416455883) (lf 74769005445128) (lf 120410416455883) (lf 120410416455883)) (node (lf 9445732885817342951584) (lf 7748524298456525225992) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3457327) (lf 7453376426261984362564) (lf 3457327) (lf 3457327)))) (node (node (node (lf 918820095555379338) (lf 3424633) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 64325255864371) (lf 9150422816960100646942) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728595) (lf 725164212468531222) (lf 1728595) (lf 1728595)) (node (lf 68727597867093) (lf 909809593067159572) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 118207768879251) (lf 1144046259834699888) (lf 118207768879251) (lf 118207768879251)) (node (lf 1126004373065261226) (lf 9371927869829187059758) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 9076770979996205891734) (lf 108862456250418) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13946306041455445753914) (lf 7453232285785140805654) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 1302559) (lf 6862891440528599253016) (lf 1302559) (lf 1302559)) (node (lf 1450145) (lf 9372026963314640552008) (lf 1450145) (lf 1450145)) (node (lf 16980353243) (lf 891787497707831304) (lf 16980353243) (lf 16980353243)) (node (lf 3514795) (lf 8707755006783841157158) (lf 3514795) (lf 3514795))) (node (node (lf 163831125213227) (lf 6863008536317934354460) (lf 163831125213227) (lf 163831125213227)) (node (lf 59928551710789) (lf 1157554855733985288) (lf 59928551710789) (lf 59928551710789)) (node (lf 16644636840) (lf 747674506507747340) (lf 16644636840) (lf 16644636840)) (node (lf 3440961) (lf 9076743949046417866822) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 565257) (lf 3359055) (lf 565257) (lf 565257)) (node (lf 11611234445) (lf 7896161312436369653788) (lf 11611234445) (lf 11611234445)) (node (lf 130306960629901) (lf 1157540562351046668) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057873101) (lf 9224119711366920847372) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 927837191354310794) (lf 3408255) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 855785096552431766) (lf 9150666011339979096094) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 51132995625029) (lf 88521021210650) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135043461982617780) (lf 945847186716147732) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 972878685320454294) (lf 8043492064049366286352) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12685058205) (lf 8855274924974350483510) (lf 12685058205) (lf 12685058205)) (node (lf 14564270233) (lf 1157560357452955718) (lf 14564270233) (lf 14564270233)) (node (lf 68727329366109) (lf 7305658335394219212826) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 7010483411371519295630) (lf 9371783742546483036184) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 5839118407) (lf 9372026969911710318676) (lf 5839118407) (lf 5839118407)) (node (lf 14967038159) (lf 747672308289945608) (lf 14967038159) (lf 14967038159)) (node (lf 3293467) (lf 7305793452179133595690) (lf 3293467) (lf 3293467)))) (node (node (node (lf 900812294652559497) (lf 3359067) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11745452199) (lf 7527046288075924013086) (lf 11745452199) (lf 11745452199)) (node (lf 14027448519) (lf 1062938032275816462) (lf 14027448519) (lf 14027448519)) (node (lf 17114734799) (lf 882783596853755918) (lf 17114734799) (lf 17114734799))) (node (node (lf 6493974569610265067656) (lf 878304192522305566) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12416639129) (lf 7527109346167288709164) (lf 12416639129) (lf 12416639129)) (node (lf 1098997070630109380) (lf 1157562553523453978) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 140204444672215) (lf 135247849472020) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 120407060603019) (lf 7896026197850478526480) (lf 120407060603019) (lf 120407060603019)) (node (lf 12819325087) (lf 9298122883533751631926) (lf 12819325087) (lf 12819325087)) (node (lf 138003542139091) (lf 1157562559563251828) (lf 138003542139091) (lf 138003542139091)) (node (lf 14093889002893577470014) (lf 9224263834251578359834) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 1409192) (lf 6641539521041959993372) (lf 1409192) (lf 1409192)) (node (lf 14564270277) (lf 88520082333708) (lf 14564270277) (lf 14564270277)) (node (lf 1827025) (lf 882780298319118344) (lf 1827025) (lf 1827025)) (node (lf 3162411) (lf 9224480015829785559082) (lf 3162411) (lf 3162411)))) (node (node (node (lf 42334217707533) (lf 3408241) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702697) (lf 8043600158137004769310) (lf 11879702697) (lf 11879702697)) (node (lf 5436416017) (lf 108862456250388) (lf 5436416017) (lf 5436416017)) (node (lf 13577380161132188794928) (lf 891790796242960398) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 46732801187861) (lf 963880284506996808) (lf 46732801187861) (lf 46732801187861)) (node (lf 67623924949035) (lf 9372080991117006307372) (lf 67623924949035) (lf 67623924949035)) (node (lf 122609976631495) (lf 141298653085738) (lf 122609976631495) (lf 122609976631495)) (node (lf 13872528070710259286072) (lf 1126010965704917012) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 51129237069845) (lf 8043708236831480463376) (lf 51129237069845) (lf 51129237069845)) (node (lf 96718788214909369626001440) (lf 8043744288718243676218) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 9224371956382669815962) (lf 6272532570977943535624) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105599) (lf 1098969576328544294) (lf 2105599) (lf 2105599))) (node (node (lf 11342766217) (lf 7527046286976412385308) (lf 11342766217) (lf 11342766217)) (node (lf 120410282221707) (lf 725164211529007112) (lf 120410282221707) (lf 120410282221707)) (node (lf 16242262210) (lf 9224263824355973709832) (lf 16242262210) (lf 16242262210)) (node (lf 3277107) (lf 9076689904751377694788) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1171471) (lf 3539321) (lf 1171471) (lf 1171471)) (node (lf 11363716799950966136852) (lf 8043699237328807100446) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 185823505580115) (lf 1157518572789252118) (lf 185823505580115) (lf 185823505580115)) (node (lf 1675407239156768852) (lf 747682203089190932) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 100615985488019) (lf 6862873421732043227152) (lf 100615985488019) (lf 100615985488019)) (node (lf 1126004372998013082) (lf 7822239241346715402292) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8120901719) (lf 141303082745906) (lf 8120901719) (lf 8120901719)) (node (lf 140204713140459) (lf 9076545764274534137878) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 34636696870927) (lf 6862900447727854010392) (lf 34636696870927) (lf 34636696870927)) (node (lf 1614019) (lf 9150548943038434689100) (lf 1614019) (lf 1614019)) (node (lf 14832803997) (lf 1098953083653881864) (lf 14832803997) (lf 14832803997)) (node (lf 3293455) (lf 7748542329347709157414) (lf 3293455) (lf 3293455))) (node (node (lf 102815948431499) (lf 7379535384781250838556) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535388872717) (lf 1157560353292206088) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 945832893064839180) (lf 15906726091) (lf 15906726091)) (node (lf 3547567) (lf 9076897071433748742214) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1122313) (lf 3195219) (lf 1122313) (lf 1122313)) (node (lf 12684992653) (lf 9371909845535072895004) (lf 12684992653) (lf 12684992653)) (node (lf 8707854109071898132620) (lf 1157560353560641548) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091597) (lf 7305793435686459179020) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 44531361898509) (lf 3539327) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653869361651826838) (lf 9372080983420424912926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327135043605) (lf 1157533966220705818) (lf 64327135043605) (lf 64327135043605)) (node (lf 69827109511223) (lf 1125991174495322132) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 32437673631771) (lf 6862963493724590800912) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341815) (lf 7527172402059630149686) (lf 4228341815) (lf 4228341815)) (node (lf 67626206978075) (lf 1107996569813041226) (lf 67626206978075) (lf 67626206978075)) (node (lf 114852675792889672658288700) (lf 9002758790178584969242) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8191210140627843072142) (lf 9371864807339775852568) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117661167575234) (lf 9150666042126304673878) (lf 117661167575234) (lf 117661167575234)) (node (lf 14966972575) (lf 7748380183268449107976) (lf 14966972575) (lf 14966972575)) (node (lf 3473693) (lf 9002893906963499352106) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13624254603) (lf 3375457) (lf 13624254603) (lf 13624254603)) (node (lf 11745419407) (lf 6862972508620426952734) (lf 11745419407) (lf 11745419407)) (node (lf 122609439694991) (lf 1107974028549603342) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114685615) (lf 7231817309306648477710) (lf 17114685615) (lf 17114685615))) (node (node (lf 10403111059) (lf 981891931754414110) (lf 10403111059) (lf 10403111059)) (node (lf 16711622837) (lf 8043699245025388494892) (lf 16711622837) (lf 16711622837)) (node (lf 65426915254355) (lf 1157533967026012198) (lf 65426915254355) (lf 65426915254355)) (node (lf 140204310421687) (lf 1062957271447273492) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 120407194820747) (lf 7822257235954015617040) (lf 120407194820747) (lf 120407194820747)) (node (lf 17114325175) (lf 9298276005921082507318) (lf 17114325175) (lf 17114325175)) (node (lf 122610245066907) (lf 5534653800828964536328) (lf 122610245066907) (lf 122610245066907)) (node (lf 17114816759) (lf 7305676356389798494246) (lf 17114816759) (lf 17114816759))) (node (node (lf 3691372583) (lf 7526983236581629083676) (lf 3691372583) (lf 3691372583)) (node (lf 14564270217) (lf 141303082745889) (lf 14564270217) (lf 14564270217)) (node (lf 1810641) (lf 7305793433487435923464) (lf 1810641) (lf 1810641)) (node (lf 3309867) (lf 1126007667169984562) (lf 3309867) (lf 3309867)))) (node (node (node (lf 95118293049483) (lf 3506545) (lf 95118293049483) (lf 95118293049483)) (node (lf 11879686289) (lf 9371765731446508404766) (lf 11879686289) (lf 11879686289)) (node (lf 16174948559) (lf 141301337702420) (lf 16174948559) (lf 16174948559)) (node (lf 16577896691) (lf 9002902898769591320590) (lf 16577896691) (lf 16577896691))) (node (node (lf 47830836387863) (lf 981896882039767116) (lf 47830836387863) (lf 47830836387863)) (node (lf 103916399583387) (lf 7600896323561772761134) (lf 103916399583387) (lf 103916399583387)) (node (lf 118211661586583) (lf 1062942981353209898) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130745) (lf 1126029657402867732) (lf 16712130745) (lf 16712130745))) (node (node (lf 85837127663781805736280084) (lf 8043744265628499492880) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564833) (lf 9371909862027747311674) (lf 1564833) (lf 1564833)) (node (lf 6241869853) (lf 9002650693891923230728) (lf 6241869853) (lf 6241869853)) (node (lf 3187075) (lf 7453367402570055188518) (lf 3187075) (lf 3187075))) (node (node (lf 11879653513) (lf 6715398554930970476572) (lf 11879653513) (lf 11879653513)) (node (lf 8043708269824413548682) (lf 765700456466169864) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 196820500791334) (lf 9224434961141814099976) (lf 196820500791334) (lf 196820500791334)) (node (lf 3424565) (lf 9076743947946906239044) (lf 3424565) (lf 3424565)))) (node (node (node (lf 43433863667727) (lf 3277179) (lf 43433863667727) (lf 43433863667727)) (node (lf 1499191) (lf 9371864810638310735902) (lf 1499191) (lf 1499191)) (node (lf 133605361361107) (lf 1157536164975558678) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905641320629) (lf 891797393312530452) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 963857191877664914) (lf 5829873768000938803216) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8389107771) (lf 7822338320538517733428) (lf 8389107771) (lf 8389107771)) (node (lf 8120901705) (lf 141304022384690) (lf 8120901705) (lf 8120901705)) (node (lf 138004481663163) (lf 945838390623223830) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 86441664234464075638292494) (lf 7527046284777389129752) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1613893) (lf 9371927886321861476428) (lf 1613893) (lf 1613893)) (node (lf 6376087631) (lf 7231799291609604079624) (lf 6376087631) (lf 6376087631)) (node (lf 3457297) (lf 9224281855247157641254) (lf 3457297) (lf 3457297))) (node (node (lf 1053937981860438154) (lf 7896044218846057807900) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 100344827939109294114897932) (lf 141296639574028) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1925291) (lf 6124994649384040972300) (lf 1925291) (lf 1925291)) (node (lf 3424585) (lf 9224471026222716846154) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 92919001391241) (lf 3342675) (lf 92919001391241) (lf 92919001391241)) (node (lf 26941189349415) (lf 9371927859933582409756) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535523139655) (lf 725162012908371982) (lf 44535523139655) (lf 44535523139655)) (node (lf 1135039063399416012) (lf 7453376395475658784780) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 82208726765350394861289480) (lf 954870333587488792) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 8120639543) (lf 9372080988917983051816) (lf 8120639543) (lf 8120639543)) (node (lf 134704738771155) (lf 1157540563290570778) (lf 134704738771155) (lf 134704738771155)) (node (lf 8523800663) (lf 945849385739436052) (lf 8523800663) (lf 8523800663))) (node (node (lf 1270064576834273307) (lf 8043555114444149587984) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4228309039) (lf 8855355989767643299894) (lf 4228309039) (lf 4228309039)) (node (lf 67626341195803) (lf 1157560358258262098) (lf 67626341195803) (lf 67626341195803)) (node (lf 139105067245789) (lf 7305676349792728727578) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 270361) (lf 9150666008041444212760) (lf 270361) (lf 270361)) (node (lf 119310502125765) (lf 9372081014206750490710) (lf 119310502125765) (lf 119310502125765)) (node (lf 778321) (lf 9224119709167897591816) (lf 778321) (lf 778321)) (node (lf 3408159) (lf 7748524317148222898218) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11476885643) (lf 3490145) (lf 11476885643) (lf 11476885643)) (node (lf 3288719377) (lf 9297942726354516951070) (lf 3288719377) (lf 3288719377)) (node (lf 8191291231262545068174) (lf 141297310679060) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139654084772014) (lf 7305658328797149446158) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 1946361877) (lf 954870334929666092) (lf 1946361877) (lf 1946361877)) (node (lf 1531963) (lf 9371864818334892130348) (lf 1531963) (lf 1531963)) (node (lf 47834326425623) (lf 1157540564095877158) (lf 47834326425623) (lf 47834326425623)) (node (lf 1144050661371822262) (lf 909835981346619412) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 8043492070650799079562) (lf 9371783738148436525072) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 516157) (lf 8043699252721969889338) (lf 516157) (lf 516157)) (node (lf 120410684874907) (lf 7305541231908302716936) (lf 120410684874907) (lf 120410684874907)) (node (lf 17114783935) (lf 9002776811174164250662) (lf 17114783935) (lf 17114783935))) (node (node (lf 12215189671) (lf 8043492070646436053020) (lf 12215189671) (lf 12215189671)) (node (lf 1486237360290627659) (lf 137449759055994) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 2105561) (lf 9002893888271801679880) (lf 2105561) (lf 2105561)) (node (lf 3457325) (lf 1107994367903711282) (lf 3457325) (lf 3457325)))) (node (node (node (lf 112710479126669) (lf 3211639) (lf 112710479126669) (lf 112710479126669)) (node (lf 168228903354419) (lf 7822257243650597011486) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027432081) (lf 135250735710228) (lf 14027432081) (lf 14027432081)) (node (lf 16577880275) (lf 765694402843820052) (lf 16577880275) (lf 16577880275))) (node (node (lf 1252047979033067543) (lf 963886881576763476) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 138001528610987) (lf 9297996778346138517550) (lf 138001528610987) (lf 138001528610987)) (node (lf 135804116066455) (lf 1157560355573907498) (lf 135804116066455) (lf 135804116066455)) (node (lf 69827377979451) (lf 6272640665065582018582) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 121506572230797) (lf 9372062961325334003728) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105533) (lf 9371927876426256826426) (lf 2105533) (lf 2105533)) (node (lf 6241755165) (lf 747672307484491784) (lf 6241755165) (lf 6241755165)) (node (lf 3350935) (lf 9076680881059448520742) (lf 3350935) (lf 3350935))) (node (node (lf 1384585) (lf 6862999529118679597084) (lf 1384585) (lf 1384585)) (node (lf 1679437) (lf 1157533965012746248) (lf 1679437) (lf 1679437)) (node (lf 16711753897) (lf 639588116256112652) (lf 16711753897) (lf 16711753897)) (node (lf 3359035) (lf 8707773038774536716358) (lf 3359035) (lf 3359035)))) (node (node (node (lf 113810124972175) (lf 3391869) (lf 113810124972175) (lf 113810124972175)) (node (lf 65424633258007) (lf 7896161313535881281566) (lf 65424633258007) (lf 65424633258007)) (node (lf 133605092909203) (lf 1098966829831716886) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028053) (lf 1098962979258581012) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1253401) (lf 7526974222785304559632) (lf 1253401) (lf 1253401)) (node (lf 4094009373) (lf 9150539922645040398388) (lf 4094009373) (lf 4094009373)) (node (lf 14564384981) (lf 1157559257807093828) (lf 14564384981) (lf 14564384981)) (node (lf 9372081034554964132026) (lf 7453376400973216923670) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 87421577519247) (lf 7527082313574408159256) (lf 87421577519247) (lf 87421577519247)) (node (lf 5704884293) (lf 9372062994310682837068) (lf 5704884293) (lf 5704884293)) (node (lf 6376054815) (lf 9002686722688942260232) (lf 6376054815) (lf 6376054815)) (node (lf 3375385) (lf 9224317884044176670758) (lf 3375385) (lf 3375385))) (node (node (lf 59926672416811) (lf 9297996768450533867548) (lf 59926672416811) (lf 59926672416811)) (node (lf 130305886871749) (lf 747686058225090572) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 747674507313201164) (lf 1941613) (lf 1941613)) (lf 3195211))))) (node (node (node (node (node (lf 13020315786) (lf 3391821) (lf 13020315786) (lf 13020315786)) (node (lf 11068532865974057410572) (lf 9298077833243826683932) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 130306155323533) (lf 1157533965281181708) (lf 130306155323533) (lf 130306155323533)) (node (lf 1639378441600868396) (lf 8707610877302113878028) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 927828394321764490) (lf 3539325) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 135802505322663) (lf 9150566932148176764958) (lf 135802505322663) (lf 135802505322663)) (node (lf 8929206034056095482002) (lf 1157516374034399258) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863540) (lf 882796790993436692) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 119307280507017) (lf 6641539514444890226704) (lf 119307280507017) (lf 119307280507017)) (node (lf 12685107357) (lf 9298276004821570879540) (lf 12685107357) (lf 12685107357)) (node (lf 16711885013) (lf 1157540566243360838) (lf 16711885013) (lf 16711885013)) (node (lf 68727732084829) (lf 6272640667264605274138) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 105014031999119) (lf 9371765728147973521432) (lf 105014031999119) (lf 105014031999119)) (node (lf 116561655931074) (lf 9150548947436481200212) (lf 116561655931074) (lf 116561655931074)) (node (lf 14967070927) (lf 7453178234893030866952) (lf 14967070927) (lf 14967070927)) (node (lf 3522841) (lf 9224471006431507546150) (lf 3522841) (lf 3522841)))) (node (node (node (lf 109961364504713) (lf 3424599) (lf 109961364504713) (lf 109961364504713)) (node (lf 11879702699) (lf 6862945487022662680606) (lf 11879702699) (lf 11879702699)) (node (lf 114912858300615) (lf 1157516373229092878) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114734827) (lf 9224263826554996965388) (lf 17114734827) (lf 17114734827))) (node (node (lf 79724190736521) (lf 954870333855924252) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639513) (lf 7822230229749414133804) (lf 8120639513) (lf 8120639513)) (node (lf 9003002018649834406084) (lf 1107974029354909722) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204444672243) (lf 108856349179924) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 102814874558611) (lf 7822230214356251344912) (lf 102814874558611) (lf 102814874558611)) (node (lf 8523341855) (lf 7896161326730020814902) (lf 8523341855) (lf 8523341855)) (node (lf 104576584825608357357961242) (lf 1126029660020228204) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872510601273245884) (lf 9224254827052323602458) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1319057) (lf 6198817663272125448220) (lf 1319057) (lf 1319057)) (node (lf 119310502125705) (lf 9372063014101892137072) (lf 119310502125705) (lf 119310502125705)) (node (lf 106390194915959185433296928) (lf 9002776794681489833992) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3457321) (lf 9076707904856236048426) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1946296333) (lf 3244397) (lf 1946296333) (lf 1946296333)) (node (lf 7583703081) (lf 8855247890182446678046) (lf 7583703081) (lf 7583703081)) (node (lf 7583965261) (lf 141298653020180) (lf 7583965261) (lf 7583965261)) (node (lf 1657395039200706608) (lf 7231889366900686536718) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 46732801155093) (lf 1144021519950659638) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638576050203) (lf 9371927868729675431980) (lf 34638576050203) (lf 34638576050203)) (node (lf 119311441748167) (lf 1157560355305472038) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440393817) (lf 1126008766681628692) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1286173) (lf 8043699229632225706000) (lf 1286173) (lf 1286173)) (node (lf 466993) (lf 9371873833230728282170) (lf 466993) (lf 466993)) (node (lf 9224371956933029675162) (lf 9224002615577585745928) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056893) (lf 909818389160411174) (lf 1056893) (lf 1056893))) (node (node (lf 1333096279248805896) (lf 6862945485923151052828) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 129206509478091) (lf 88519813005320) (lf 129206509478091) (lf 129206509478091)) (node (lf 1990891) (lf 8707754990291166740488) (lf 1990891) (lf 1990891)) (node (lf 3162419) (lf 7748524331441874059332) (lf 3162419) (lf 3162419)))) (node (node (node (lf 918828891648401546) (lf 3449251) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 64324987412501) (lf 9297996769550045495326) (lf 64324987412501) (lf 64324987412501)) (node (lf 50033618231379) (lf 1157509776696098838) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867061) (lf 945838390622994452) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 100615985504407) (lf 1144052856904466556) (lf 100615985504407) (lf 100615985504407)) (node (lf 1126004373065261210) (lf 9298239972726016966702) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9076798002144061472918) (lf 141300532297778) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1702428837122097210) (lf 7748380190965030502422) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 17044242358287) (lf 7895909108658213191704) (lf 17044242358287) (lf 17044242358287)) (node (lf 2105521) (lf 9372081006510169096264) (lf 2105521) (lf 2105521)) (node (lf 14832853149) (lf 909801896485748744) (lf 14832853149) (lf 14832853149)) (node (lf 3547567) (lf 9002902911963730853926) (lf 3547567) (lf 3547567))) (node (node (lf 163831125229611) (lf 7896026204447548293148) (lf 163831125229611) (lf 163831125229611)) (node (lf 42336231399437) (lf 1098966828892192776) (lf 42336231399437) (lf 42336231399437)) (node (lf 136355549610152) (lf 76969169551372) (lf 136355549610152) (lf 136355549610152)) (node (lf 3473729) (lf 9003074066341757288518) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 172045) (lf 3457359) (lf 172045) (lf 172045)) (node (lf 15906218155) (lf 8043735265026314502172) (lf 15906218155) (lf 15906218155)) (node (lf 8707854109071898132676) (lf 1157554856002420748) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639757) (lf 7231889365801174908940) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1187857) (lf 3441023) (lf 1187857) (lf 1187857)) (node (lf 1107989974287311014) (lf 9298239963929923944478) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 64327135158341) (lf 141297579343898) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 1062940778772611092) (lf 2023543) (lf 2023543))) (node (node (lf 7969822190145161576584) (lf 9150296708473952649232) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16980091061) (lf 9150422830154240180278) (lf 16980091061) (lf 16980091061)) (node (lf 16711884953) (lf 1126008769299300422) (lf 16711884953) (lf 16711884953)) (node (lf 68727329366077) (lf 7453232287984164061210) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8191075032088930599054) (lf 8855355973274968883224) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 118211393167559) (lf 9298276022413756923988) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114587351) (lf 7231871349203642138632) (lf 17114587351) (lf 17114587351)) (node (lf 3375389) (lf 7453367404769078444074) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9597722763) (lf 3391835) (lf 9597722763) (lf 9597722763)) (node (lf 12819226795) (lf 8043555122140730982430) (lf 12819226795) (lf 12819226795)) (node (lf 13893198023) (lf 1157554856136638478) (lf 13893198023) (lf 13893198023)) (node (lf 17114734767) (lf 891790796242714638) (lf 17114734767) (lf 17114734767))) (node (node (lf 7674638256168252850316) (lf 918841536971112478) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622839) (lf 8043618180232095678508) (lf 16711622839) (lf 16711622839)) (node (lf 1098999269653364932) (lf 765703206922960934) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204444672183) (lf 891820483057057812) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 102815008776339) (lf 8043600150440423374864) (lf 102815008776339) (lf 102815008776339)) (node (lf 17114325179) (lf 9371909859828724056118) (lf 17114325179) (lf 17114325179)) (node (lf 121510733439131) (lf 1157562559697469558) (lf 121510733439131) (lf 121510733439131)) (node (lf 115457138711704186634616894) (lf 9076707896060143026202) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1474728) (lf 6715326497336932417564) (lf 1474728) (lf 1474728)) (node (lf 119310502109321) (lf 88520216551438) (lf 119310502109321) (lf 119310502109321)) (node (lf 2105567) (lf 891787497708077064) (lf 2105567) (lf 2105567)) (node (lf 3195179) (lf 891820483057057842) (lf 3195179) (lf 3195179)))) (node (node (node (lf 42334217805837) (lf 3441009) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702673) (lf 8855256897381701435422) (lf 11879702673) (lf 11879702673)) (node (lf 7583965201) (lf 141300532297748) (lf 7583965201) (lf 7583965201)) (node (lf 1974509) (lf 9076680867865308987406) (lf 1974509) (lf 1974509))) (node (node (lf 5704687637) (lf 981894683016511560) (lf 5704687637) (lf 5704687637)) (node (lf 67623924949019) (lf 7527082325669036064814) (lf 67623924949019) (lf 67623924949019)) (node (lf 135804653068499) (lf 1157532867782803498) (lf 135804653068499) (lf 135804653068499)) (node (lf 13872528070710125068344) (lf 1062964968028782612) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 33537051025421) (lf 9298086833846011674640) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564861) (lf 8855401027962940342330) (lf 1564861) (lf 1564861)) (node (lf 6241869909) (lf 639585917232857096) (lf 6241869909) (lf 6241869909)) (node (lf 2105597) (lf 1107976775717503014) (lf 2105597) (lf 2105597))) (node (node (lf 1384615) (lf 8043555121041219354652) (lf 1384615) (lf 1384615)) (node (lf 129206375243915) (lf 1157509775756574728) (lf 129206375243915) (lf 129206375243915)) (node (lf 974919) (lf 9002920909869565952008) (lf 974919) (lf 974919)) (node (lf 3309875) (lf 9224263857341322543172) (lf 3309875) (lf 3309875)))) (node (node (node (lf 25840603766799) (lf 3187075) (lf 25840603766799) (lf 25840603766799)) (node (lf 16443187381) (lf 8855355976573503766558) (lf 16443187381) (lf 16443187381)) (node (lf 185823505596499) (lf 141297310908438) (lf 185823505596499) (lf 185823505596499)) (node (lf 1675405039931916340) (lf 765696601867108372) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 118208171532435) (lf 7526956208386795044880) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094124085) (lf 9371765743541136310324) (lf 4094124085) (lf 4094124085)) (node (lf 5973401625) (lf 141303619682354) (lf 5973401625) (lf 5973401625)) (node (lf 140204578857179) (lf 9224119716864478986262) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 52228882915343) (lf 8043492068447412797464) (lf 52228882915343) (lf 52228882915343)) (node (lf 1630403) (lf 8855419052257054507084) (lf 1630403) (lf 1630403)) (node (lf 16980353229) (lf 1107960283042840584) (lf 16980353229) (lf 16980353229)) (node (lf 3375377) (lf 8707773021182350671910) (lf 3375377) (lf 3375377))) (node (node (lf 129205167038635) (lf 7527109337371195686940) (lf 129205167038635) (lf 129205167038635)) (node (lf 59928551661581) (lf 1125988426656464904) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726059) (lf 1062926485121302540) (lf 15906726059) (lf 15906726059)) (node (lf 3178821) (lf 9224471024023693590598) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1677860873) (lf 3227987) (lf 1677860873) (lf 1677860873)) (node (lf 15906218125) (lf 8855419025868775440412) (lf 15906218125) (lf 15906218125)) (node (lf 8707854107422429315212) (lf 1125988426924900364) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091565) (lf 8707745985290935238668) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 26939175854089) (lf 878288798419763216) (lf 26939175854089) (lf 26939175854089)) (node (lf 1107989974220062870) (lf 9371765736944066543656) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 102762974726248130400632852) (lf 909815645750247450) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147479) (lf 882798990016725012) (lf 8121147479) (lf 8121147479))) (node (node (lf 50029859676187) (lf 7527046280379342618640) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341807) (lf 7896107283534492270646) (lf 4228341807) (lf 4228341807)) (node (lf 52232909905995) (lf 1157560357721391178) (lf 52232909905995) (lf 52232909905995)) (node (lf 114852675792889672121417788) (lf 9076545766473557393434) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1318945) (lf 7896161310237346398232) (lf 1318945) (lf 1318945)) (node (lf 117661570228418) (lf 9372026971011221946454) (lf 117661570228418) (lf 117661570228418)) (node (lf 17114587295) (lf 8707610875103090622472) (lf 17114587295) (lf 17114587295)) (node (lf 3490077) (lf 9076680883258471776298) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10403045515) (lf 3408225) (lf 10403045515) (lf 10403045515)) (node (lf 12819226767) (lf 8043564129339985739806) (lf 12819226767) (lf 12819226767)) (node (lf 13893197967) (lf 1125988427059118094) (lf 13893197967) (lf 13893197967)) (node (lf 15772278959) (lf 6272640660667535507470) (lf 15772278959) (lf 15772278959))) (node (node (lf 14161207443) (lf 1080971123556745246) (lf 14161207443) (lf 14161207443)) (node (lf 12416524441) (lf 8855355984270085161004) (lf 12416524441) (lf 12416524441)) (node (lf 48934106587159) (lf 909818394999078950) (lf 48934106587159) (lf 48934106587159)) (node (lf 135805995245751) (lf 1098986069003108372) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 120409073901723) (lf 7896044212248988041232) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819226783) (lf 9372062982216054931510) (lf 12819226783) (lf 12819226783)) (node (lf 122610245001371) (lf 6124949611188743929864) (lf 122610245001371) (lf 122610245001371)) (node (lf 17114816735) (lf 7453250308979743342630) (lf 17114816735) (lf 17114816735))) (node (node (lf 1324087980348211239) (lf 7600770212876601507868) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 7969930299079227113608) (lf 134151224172660) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2105565) (lf 7453367386077380771848) (lf 2105565) (lf 2105565)) (node (lf 3326251) (lf 909835981346619442) (lf 3326251) (lf 3326251)))) (node (node (node (lf 112710479093899) (lf 3539313) (lf 112710479093899) (lf 112710479093899)) (node (lf 11879653521) (lf 7379535385880762466334) (lf 11879653521) (lf 11879653521)) (node (lf 14027448465) (lf 129753177489428) (lf 14027448465) (lf 14027448465)) (node (lf 16846332147) (lf 9076707889463073259534) (lf 16846332147) (lf 16846332147))) (node (node (lf 47832447000599) (lf 1144026468625399884) (lf 47832447000599) (lf 47832447000599)) (node (lf 138001394393259) (lf 8043618181331607306286) (lf 138001394393259) (lf 138001394393259)) (node (lf 135804116164759) (lf 1157554858015686698) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445854497302812229816) (lf 1108019656671526932) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 85837127663781805736280076) (lf 9298140877041540218896) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105535) (lf 8855419042361449857082) (lf 2105535) (lf 2105535)) (node (lf 8389369941) (lf 9076437670186895654920) (lf 8389369941) (lf 8389369941)) (node (lf 3252619) (lf 7748515307749944885286) (lf 3252619) (lf 3252619))) (node (node (lf 1450153) (lf 6862972507520915324956) (lf 1450153) (lf 1450153)) (node (lf 8634004080183119200394) (lf 141296371384328) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16712081609) (lf 9224470989938833129480) (lf 16712081609) (lf 16712081609)) (node (lf 3359031) (lf 9076861041537218084932) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1216014783430656015) (lf 3309947) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 34638307680295) (lf 8043708244528061857822) (lf 34638307680295) (lf 34638307680295)) (node (lf 120410819158163) (lf 1157540563022135318) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104664576213) (lf 909811792090447892) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 963870386017198226) (lf 6346382602065745772560) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4094074925) (lf 9150503893848021368884) (lf 4094074925) (lf 4094074925)) (node (lf 5973286937) (lf 1157536168062566468) (lf 5973286937) (lf 5973286937)) (node (lf 9372081034555501134042) (lf 7305793441184017317910) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 86441664369572614550798358) (lf 8855211858086892765208) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 46734412161093) (lf 9150666036628746534988) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604059) (lf 7453160220494521352200) (lf 8523604059) (lf 8523604059)) (node (lf 3490065) (lf 8707809049979369701414) (lf 3490065) (lf 3490065))) (node (node (lf 1053944578930204810) (lf 8043618171436002656284) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 114912724082885) (lf 1157507577001721868) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846250187) (lf 6125012663782550487052) (lf 16846250187) (lf 16846250187)) (node (lf 3490121) (lf 9224480033421971603530) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 110511187435657) (lf 3391829) (lf 110511187435657) (lf 110511187435657)) (node (lf 25841409253391) (lf 9372026939125384740892) (lf 25841409253391) (lf 25841409253391)) (node (lf 43435743043599) (lf 1157507577135939598) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135039063399415980) (lf 7748524300655548481548) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 82209907356971112272592904) (lf 963877532842246168) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 3825639449) (lf 7527055302971760164908) (lf 3825639449) (lf 3825639449)) (node (lf 121510330785989) (lf 1062938033081122842) (lf 121510330785989) (lf 121510330785989)) (node (lf 8523800631) (lf 1098971775351734292) (lf 8523800631) (lf 8523800631))) (node (node (lf 1270064576834289691) (lf 9297933711458680799248) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4228309023) (lf 9150503894947532996662) (lf 4228309023) (lf 4228309023)) (node (lf 67626072694859) (lf 1157562557281550418) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245757) (lf 882790193923768346) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270353) (lf 9372026936926361485336) (lf 270353) (lf 270353)) (node (lf 13490512069) (lf 9298239996915272777818) (lf 13490512069) (lf 13490512069)) (node (lf 761945) (lf 7231889363602151653384) (lf 761945) (lf 761945)) (node (lf 3490079) (lf 8707755008982864412714) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13624369291) (lf 3514795) (lf 13624369291) (lf 13624369291)) (node (lf 7583703087) (lf 6862999530218191224862) (lf 7583703087) (lf 7583703087)) (node (lf 5436465229) (lf 88521021014036) (lf 5436465229) (lf 5436465229)) (node (lf 131957100495022) (lf 7453232281387094294542) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 29139004497941) (lf 954870335063883822) (lf 29139004497941) (lf 29139004497941)) (node (lf 33539064487963) (lf 9371900847131911159852) (lf 33539064487963) (lf 33539064487963)) (node (lf 65426781003799) (lf 1062940782329954342) (lf 65426781003799) (lf 65426781003799)) (node (lf 1117028513516011702) (lf 945864778902454292) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 8043618172539944263826) (lf 9371846788543219826704) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 516153) (lf 9298077849736501100602) (lf 516153) (lf 516153)) (node (lf 138003407855771) (lf 7453115184498247565320) (lf 138003407855771) (lf 138003407855771)) (node (lf 140204310257855) (lf 9076563787469136674854) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12215238823) (lf 8855148809891132719132) (lf 12215238823) (lf 12215238823)) (node (lf 181424653697099) (lf 725156514947497992) (lf 181424653697099) (lf 181424653697099)) (node (lf 1777825) (lf 9076680864566774104072) (lf 1777825) (lf 1777825)) (node (lf 3506477) (lf 1126008766681628722) (lf 3506477) (lf 3506477)))) (node (node (node (lf 112711552868493) (lf 3252619) (lf 112711552868493) (lf 112711552868493)) (node (lf 168229171789875) (lf 7896044219945569435678) (lf 168229171789875) (lf 168229171789875)) (node (lf 16174948553) (lf 141303753916436) (lf 16174948553) (lf 16174948553)) (node (lf 16846315731) (lf 82466727706644) (lf 16846315731) (lf 16846315731))) (node (node (lf 1252047979033116695) (lf 981901280086278228) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 138001528610971) (lf 9371783754641110941742) (lf 138001528610971) (lf 138001528610971)) (node (lf 9076798002144061571270) (lf 1125993376136511530) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727731871803) (lf 747680004871340054) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 990895282853224602) (lf 9372080975723843518480) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1515697) (lf 9372026955618059157562) (lf 1515697) (lf 1515697)) (node (lf 8389369885) (lf 765686706262409224) (lf 8389369885) (lf 8389369885)) (node (lf 3416479) (lf 9224254833649393369126) (lf 3416479) (lf 3416479))) (node (node (lf 1400875) (lf 7822230220953321111580) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 1157536164036034568) (lf 44535388921925) (lf 44535388921925)) (node (lf 16644964552) (lf 7231763265011608305676) (lf 16644964552) (lf 16644964552)) (node (lf 3350935) (lf 9002920943954426413126) (lf 3350935) (lf 3350935)))) (node (node (node (lf 96217938911371) (lf 3416479) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424633159703) (lf 8043735266125826129950) (lf 65424633159703) (lf 65424633159703)) (node (lf 8929206034056162730178) (lf 1157559254720086038) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028021) (lf 1107970178647539732) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13745439023113) (lf 7895909104260166680592) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107757) (lf 9298113875234985246772) (lf 8389107757) (lf 8389107757)) (node (lf 14564384969) (lf 1157560357318737988) (lf 14564384969) (lf 14564384969)) (node (lf 9298289549712696230074) (lf 8707754997987748134934) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 105014032031895) (lf 7822230218754297856024) (lf 105014032031895) (lf 105014032031895)) (node (lf 1459212463857270853) (lf 9372081008709192351820) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523604047) (lf 9076473698983914684424) (lf 8523604047) (lf 8523604047)) (node (lf 3408153) (lf 9003074048749571244070) (lf 3408153) (lf 3408153))) (node (node (lf 59926403964941) (lf 9371783744745506291740) (lf 59926403964941) (lf 59926403964941)) (node (lf 112713566560397) (lf 1157516373094875148) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930637) (lf 7231871351402665394188) (lf 68727060930637) (lf 68727060930637)) (lf 3244363))))))
set_option maxRecDepth 524288 in
private def p33741 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x261c0118a970ba6071288bc2a5054e2a5c0118986a22b112c5f283b10e9a1d4c599910f0c8e213c3b088650ea22cdc3a185bd0b6e444e36791118cc612c2323c74d0ea62ccc3a18646a21f091c1248a97004224c2886c44b0e9a1d4c599874f16720e0459185ff07622f92885c11308961d343a88b370ea62ccc3a78b390e8617042de85b706d20d74258815f0cc627ac36791030292219430085ff0ec22aac59187730832017c4988b1984922c4e22780a4889717a43a68751166e1d4c3a785bd0b6e1874589844b09e213d45948b19070212a2884c249089e1932882c2fb0e31112e58987530e9e17a430e861f0e9a16dc1b4835d220a112c883c9eb00c2058a225c5fd0e9a1d4459b875316661d3c59c87430b7a0da41b1855f06021c64881887d068e0a94153875f152e261c42681110c9a008c2258b18a20b1d343a88b370e9e2ce42de85b70cc619942558b28a2070c042af86cf0e32440643190ff90fe21f287ac5c106d20d9c02f80b296272c4c879c7510ea617823f9c8330fe52c4e3a9874f0bd2187c3a68751166e2ce4463835d06ae43f42e6865f03522bbc33390f321ea2c4a879c5e90ea61d3c30f821121e543f632c85cc8f0f1d9c3c34b1385ca2c4a87dc11921f31b7c65650f59a5a336c1668ceea1e71d3446390f321ea00f400350f398261d3487b90f313d543de2db836906ba058a879d0f30e9a16f41b4836306ba02d4139810d18b62bbc05f8986a1e743cc65250f5994a304c3a685b706ba0da40b089eb21e7052462d50f18be21bf2877c35d06ae1d5c17350ed859a4042875c7530e9e17a430e50458ea61d3482250e9859a2d2a873c4d51035439605c8037000d438e28f846ca1c31d342c985c482670cb4099819293a3438417a82f113a143864e582ff13f9437e3a484ed0ae6169a863c459218d437683a8158a15716bc3a690aa9c1f383c10f8dfea1b70d5c2d78192a1b304ac0938006a1af00c403350d58346057a869c5a70e5e423441a50d1861a433e0d1812902bd430e0d190c2a19b0dcc27050c38ace430a444c76911121cca183c1a3060e0ca41b550cb8cae1732864c24b0431431e1c083b6a18b00c400350c38b0e17120a0c505095504fe0a08001027d30161b684530b0e42ec85685c5078a14141c44c03980630141b550c18b5e16c41b550bf8cb60a4285ec3810ad2104285dc5610ac60e2285cc65b209542de2fa863ca16b1f8c1a650ad88a642b42e250b386da0e1a847d08f069942c625f827d130542be32a86bca15b0e7421e50ab887a17cc31e50a98ba23ae2853c03100c5429632d86baa1470b3413050a18ece2102848c1b90519402e19090908ef7402c3bd509f8ec2219283ac5a70f2221fc41b4153a0ea054a84ec87f0f75426e0d1857100c2058284cc87f103d20f63b2883d0b4d1d662928758a12f0bfc84950958b5610f2849c55b0c0a081c1fa87bf101720fc405509185321a841a68733211f1f84846c88b1111422e438877aa11321fc3e9508788da421608f9083902e1e2642f8788a10300cc003507f859e3e2283ec1a520c616f41b547d582b209b43c988670fa941ee32d85cca0f3016400350778bd61732084c1a5021106360d0818ca0eb1e5c1a690738eca1fa2838cc43188a0daa665cccd19960daa837cf4305963cca836c36f000d409e813877aa0d71e2c834c8490f65419e1ee83bea0cb0efc802d00503c9043e0d2850d021d418e0d2810e8ed70efc3b588710ff94186236905f878241768128816a0b70db482550598bf6173282bc5f50b9941562fc85cca0a70dc4003505186da1732827c3710bf60f6a826c5f30b991f7644587dca09717c42e650498e6a1b0a1c8c36f0721411e39a90458be218ea399c7450e65410e43f8790a0831d2c325903f869a214442987e6a07b1d1c3a586068eb3047c3c5875910020f0a81dc81710e7217c439503980660834031439780060e5a412c88b1049206e1b783968eb711b440d86710eb6216a81bc7ad108b21bc422503583c61d563d68755108a182a819c5b70b5e0da41ab81310a8e02dc0c850098cba4022818c21f03cd40be0b2811e8ebb1d743db502d878640140f347578be206cc3a987510e9e1d342db85af0eae196c37b86f9201218ec35d86bd0a220af42a284b304ea10bc81690110ba6341a816c5d319cd40a6438876a8fff135407d47578be21d4c3a6863b20520d5c2f887530e9e1d341ae841b205a1bf437b82bd05c6197c31e81e90ba6174468e8ca91a1a10bc68b852107861ffc3ab87cb04be098c0d8502da05a10bc2e985d11a1940b62f885b70b5e15141b9902b8cbe1732814c5d119e1409e4388814a04b217c3ff4ce999d2148464750138ea61d3c809502386e20ffc1c450178ea61d3c80b50218292047280fc6670cca407612f901ba01e11b280cc833103520664248818a02f083c30f5015873e177a809c3fd0c3940462378261201f206c41987ce9a5734ac2478cfea01b09ec803500b90e21f22804c7510e9a0d8c1ab86bb0d7a135c146500784f23202573c8490f992a863a9874f15ce2a82802c7b5100720cc401500387ca0f023f7c86f0fdd40063a8874d09a61aea573c7530e9e180c3028ae695432a8c2ff8aa09fff00bc00347b190be1ec27fec4d5090d3fee3018605173d1e8e43887a29ff31d4c3a6822d0c79) (ReplayFast.packedGroup 6 0x28223dcc7530e9e1d343dc899517512d0602082189647147c8764af999da34941b1835716452bbe059895a957b33fc1f28d1694eb268c34d899a9413278c2ff8ba70d362e5a4f1c7510e9e1d345d5869b173926563018acc8f731d4c3a687b891af0a9c88147d58ea61d442f347d399e2401c66347b98bfe181456442fb87620e1213bc279038908ae11581ba84db1d9c3bc4123a1e61d443a981230bbd04963a8874f0b7a16dc343868d0cb212a2091c277008a1d343a78b7f0ea62de409280150042252c0cf8249089e02943b8875f0f76048c57c81a9157a180417f820682471d340928023132a00844a5875116fa1d3c5bf8667024504963a6875116fa1d3c5bf836306ba0494331866704e62be20bac5c106d20d9c0358069005e02c2092c277008a1d443a68b7d0e9e2dfc2e085bd06d20d9c1b18125129602c40178175141201a42af830103522be41508269017e278a134c19b0fa905d62e0836706d202c40368277008a43ac3a6874f16fe1d4c5bc87430b7a16dc1b1835d00b62af4121860105fe2ed45f282070f721ef43b487630f36220c0888c5902be1c644ca80ff0226166463d817502fa29d2092c2770b6e0da41ae808f024a06a4035806702e700c40af41258e9a16f41b4836315f2278c091c7510e9a2df4150874f16fe0bec3a98b790492067c13b88d70e8616dc1b4836306ba0d5c27c8173017e28240af803104da1d7c3e9887d04d2048c1a687e50ec22194365868f21b2001c5a080b504b60a440e241238e9a1d3c5bf874315de29d4091812516822dd416285530e292bbe3a688d706322bba136c7510e9a2df4150874f16fe0bec3a98b790492067c46b87430fc60d3486c80071682048418c8a7482e71d443a68b7d09f20a843a78b7f05f61d4c5bc844f0492067c13b80450e8616bc1b4835704da1f4c3af87710efe1f8c0508101069a01b40688173032a29d2609c5f51ff12cce2e0836906ce008405942778e9a1d443a985b706d20d740b18a0904ee17824f1c111132909de3a6827715f243ac3a78b7f0ea62de42e0836906ce06a40ee8abd0166278c4a54b298ea61d440e785e084ef43ac3a8874d16fa1d3c5bf875306c60d5c131866704ee348c3438ced0caa178469281cf16472ca466042778ea21d345be82a10e9e2dfc17d82630ea62de42e0836906ce0d8c1ab8b230d0e19542f081dd039e02cc147894b038a067c124844f0d3233c4663827720812c8e1ae90eb06ce1d343a98b790e9e2dfc3008abd04321d445be866716452ca6147827b03892c8e60987530ea21d342e0836906ce17840ee80b317d2252c0488c330bea08c431e4aefa1b22d02555c7530ea21d3c34385c70c392a5e3c8887f0efd21463b1885093d713e488149e3828e07ec300804900d6303a4c3c7530ea2178401185de92631d443a686bc918f02e40034809818e03044f147ab80a2001a323c39b06ea12c2225c7670f5507160e282478ea61d442ef41c588961d343a88b370ea62ccc3a78b39118e27ac59185ff038a2ca43328d23071233ec34286591a36124462c41c5930e0dd43a68753166627ac59184470e9e2ce42ff855b0ea22cdc3a181c5008a0fd440388090ebe1d8c42688830c9a0d1412182470e322aac54b866703522bba0e2c74d13d62c8c0e280150b820da41b380b30c8e24c24c3c1c5002a16f42e083b70e9a1d4c599874f167227ac59185ff089616dc1b4836318b20444254898701fe31ec05b84d501ed2cbe05a800693d727ac22590f51a46441c0e2844b0e9a1d443a785bd0b5e1a1432a86591a4a346c0068cfb073e342426f84bb165d441e22589eb21ea348c0e280150e9a231c2e085bd0b6e0da41b18381218e103c62c81110952261c32c80ff0b9a31ec1e390e6a1eb1d343a88b370e9e2ce42de85b70cc619945948b13870212c252ac035000d27ae0e2801508961d343a98b330e9e2ce42e085bd0b6e180488b8aab21ea24c45898419008a01844f591071652442c8888a54a217071400a874d0ea22cdc2de836906c613e488a4a558e9e1d3459c83010abe1d4c599844f0492067c3a88b370e860da452a51078e9e1d3459c83010abe1d4c599844f0492067c3a88b370e860da433284f114ab1b3c43188650ebe1d843c887731072055c05085a7022605bc03690db14a92c4e3a6875316661d3c59c86011556445c0e280150ea22cdc3a185bd0b6e0da41b1835d06ea0e04594866509e2155c36788630ebe207c24c8111130e030488346478e9a1d4c599874f167217fc2258c0f009643dc4f541c588961d343a88b370ea62ccc3a78b39118e17042de85b7038a18042ff8aab1646445c589910d081e106401a804500be018449889eb033e09242af83010c8e1dc43af879102ae056488584a909da2cbc2398006a22f1d343a88b370b7a0da41b182a7222e4456088898696271d343a88b3716521d3c59c86650ea62ccc0e2860115562c4c5f4868d221f06a42f04b138e9a1d4459b8b2909e21d3c59c86650e861b3c43287610ee61d4c59981c50bfe2c8c3008aab089617042db910f0c8e0ec420c4647808a017c498819f16250716225874d0ea22cdc3a98b330e9e2ce43a18be5221e191c427876110ca445c0e28b290cca13c436741c58e9a1d4459b844b17ca445c1d487531666443c323884f0ec21e94684911509f2)) (q (ReplayFast.packedGroup 6 0x1fe3a687510ea62e9c04b8b9701262c14150807f054a038454d407f8e9a1d4c0498b05012e2e5c3f1819b0e9e1d343a98ba906021d0c43182a1069a20dc070836906c616f4088808f0e9a1d443a98ba709da23943a1835d005201fc00380e304e6198c365407f8e9a1d443a98ba709da1d3c5d4855f0336014c3a185c10b5e01fc548857d0646169c5748449088a048c5c083cd01060f241d0843c80ff1d4c3a685af06d2039c0e28315063a2d7c574807f026503861b483630b7a044400a874d0ea21d4c5d384ed106e1dc43a78ba90abe066c472874300462d9422685a721be028c2be8ba100da2a44070813521b5025e3a687530fc61d3c5d4830103361d445d3874301d203ac54881c5053a0c7c1a6874d0ea6024c58287510b7a0da41b18111012e0a844ad801d0bcd0a863a9874d048a090454d81a91591025e3a9874d003e008c4ad82451535024e3f1879d0efe1d3c3a6875317520c040cd80530ea22e9c3a185c106d20d9c1508c75133e33042cd84ed09ea2e5c5b2910701d203ac54881c5063e0d340bd806d015e256c04b87530e9a16f41b18341048a024c54d817b00462a440749062812f1d343a98751174e330427a8b6509da2e5c2cd877f18ea267c15087e30f3a1d3c5d483010336014c3a18bf701d203ac54881c5063e0d340bd8245012e2a6c0118bc099831d343a98751174e0a843a78ba90cce218c654c7430d9d038e3a687510ea62e9c07280e3172e1a6c0e24c758542066c27c80bf0201309e0ce855f017e401a5bcc5b706d20d740af4931822e43e20e1c1c30f061e9e42987a690e303c440d4809833a21c23f2c4d30521014e59480528f771d443a690ae8f031d443a784a10cb21a123b5c0b5218909de1a681030fca0816433878082e71f941a6413986d200bc5bc40ed8b6e0da41ae812102bd01de1738b5e80a71d4c3a688e50ea22e9c03b8053000e02d409c8a9101da03bc0e28b970d821a6c6548cc719e21d5c8778d2f059e2d7a09cc74d0ea601dc4728053000e05cc4cf81390cc61d445d382a709f21d0c102875f10c61b3a102c74f0e9a1d4c5d4835d00ee23940298007016a16dc1b4815f143e0c042af8173133e04e433180b7033a01143a185af0f2221f40ab8715022e1b642a38ba080a71d4c3a7874d06d20d9c1ab8033005e00c4102823921b62ba4548806f12b6014c02881230c4a1ee466b911d198104e63a7874d0ea62ea43a88ba70b7a16dc1b4836306ba02dc05a82730956057c5828b8d1012199c62d40778e9a1d4c0b9899f11ca0d8c1ae807702720814003827704e60a563a987510e9e1d342de85af06c60d5c14a828d0d0a071406b8b9708e624c427142778ea61d443a7874d160a1dac3a7874d0ea62ea43a88ba70cce09da3b5c687052b1d4c3a685bd0b5e0d8c1ab86550cb20a542719110840b1d3c3a68753175216dc2d7835d06ae00cc0178031006a309c3ab82e90a9230e45af86df174104e603b874d0ea605cc4cf85af06d20d8c1ab806d032a2a44069828d038901de3a6875302e6267c3a88ba722324484891821b0272307c2fa863b083610bc63a820d00ee1eec43f912684030ea42ef407783be01143a9874d0e9e2ea41068ac905fe080410282410f721dac03b4139a23244840198c690ea61d344728751041a001c89281f70bbe405c1cf911f21de10c409c904ea24f218c15384f90e860d8c1ae86cf0362198c13951258ea61d442fd85ef202a447a891d119224242de3a9874d216d44866348c6d223a307c3a6875311ca10ec1c9863b0bd217cc1cf911f98ea31ec2e085b718e2103c1f28122a23b1d4c3a6836706ae01b410f823915d1446663485d318e542ae3a9874d0b8242ac3205117833a041405291158f02219c3b95111972e035c0e2510b8a4a2e820b9d10702e61f6e06887530e9a1d3c5d48751174e1d0c070910b01ca038c05b80b51522287c5cb81c50d8213b434d829d063e32a468e8cf1022e045480f8b5f0d9643bc43682830ece1f6a0b9d10701a201143a9874d11ca0da41ae8357000e00cc0178031006a05cc86d8a1f1522444488b81c501d62e5c2be91152231446e11c863ca2331d3c3a6875317520c042af819b0e860d741ab81570f1e1e5c3b487650f3622140bb871506321b641748b5ea22f1d3c3a6875317520c042af819b0e8616dc2d7831f222e055c3c787970ed21d943cd888502ee1c542bc86d90a922e8288bc74d0ea60d741ab9115822a0b8c5af47d791161f5a888c74d0ea61d3c5d48751174e0d8c1ae910d8cc6199c1398b04a21716dc1b4835d220e02d40af41738b6e0da41ae8172a20f0da41b185bd021941d60cd81170af241d40ab43cd8ea61d342e085b706d20d9c1ae8411079a00ec01f83c9174202bc0b090db1702256c50f8a9100e2045c6115105907e1e1287ac03b000d43b62f4863aa00f0c040ac4cef8cce441213bccef19860d8c1ab8c7f051a09da7fcc5a70eeb1e0443388388ec71d8c3ba4d2591161e6a09ac135000d348e2f4863c90e3041454b815890bb21c442e4d17839a06ba676c7510e9e1d3432a86bb0d7a1a1c259827504c630ce2358bb5a01e09725becc7b19da0d8c1ab82911a4a09f40e249958b7a16bc27189950fa52de601890da96eb1d443a6836306ae0a34147865509ba1aea504c5d31a1126563a987510e9a) (ReplayFast.packedGroup 6 0x1f8c29e854101a21d4c3a688e50b7a16dc2d7836906c60d5c819810d09522a444cf80d301aa07145cb829109c21adc2e683a107960e121e8c0770ea61d3404b8ba10a8200fc03f80d100a623942e0836906ce0d8c1ae8357016641f44ad899f15d240cc54880d301aa07145cb82910d6e17342f685fb07a20f2c10c8b81010e048c3dc813380e230ba071c5bd0b5e0e4c270409780ee00fc03f80d10e9a1d4c47285bd0b5e0da41ab80970aea15e42b98b8115222e5c0ca8431118e138204bc74f0e9a1d4c5d4809716be1b7c0994097812e038a574c077007e1f8e3a9874d11ca001a071c07702260d741ab82e50bf61f8c0714a9b853a0c741a640e380fe034402987530e9a16f41b48363021a2fd4071899e8fc701fc06887530e9a23942de836906c60d74086899f017e03045828b8d04e60fd633d85cc826701dc08983b90e9e1d343a98ba90602157c3a88ba70e860d8c1ae8529105a1da443d910d0e29025e288807f01a21d3c3a687530b7a16bc1b4836306ae17dc37b865b0cbe0a4427181c5172e035c220407780fe03443a9874f0e9a16bc1b4836306ae064454880971742045c40f899f01a6071403b8cad0bee42fc37b40778e9e1d343a98ba906ba0d5c36c86df00ed038e3a687510ea62e9c15384f90e9e2ea4180855f0336014c3a185c106d20d9c0aa87910ebe1dfc41b81050b4e005404c8aee812f01fc068874d0ea616f41b483630882038c3a6875306ae16bc03f80d106d20644548874f0b7a16dc06a80d3172e071404b8133171a11c42a384e30bee1adc37c40978e9a1d4c071809707ea2e34099c0c11881038e3a6875306ae16bc03f80d106d2064454888e506ba05ac08a8b5f02661f8c5c6881f133e030407186d90fb60ba240fc07f01a2441a3f1c74d0ea60d5c2d7807f01a20da40c88a91022a2d7c04b85bd06c612661fa8441821a267a1fac74d0ea60d5c2d7807f01a20da40c88a9111ca16f406a80d3172e0714238809309c50fb6180855f0e2a0f3688086ca82671d343a983570b5e01fc068836903222a4408a8b5f06ba0b9c29d80ba81c71d3c3a6875317520c042af819b00a61d445d387430b820da41b3866509e21c5443e8881110a1d7c3b087650efe20dc41087970b4e126480383ed02460f145c084450882256c5b280b31666007c00a8a9b133e0a94082409786ba0d5c2fd85f705d1024e35b85cc80ff024c87587530e9a1d3c5d48751174e0c0403f875f10fa157c3a180930bfa1c643328b8d0cc6025c2de85b71625024e04b809300fe1d7c40f874f0e9a1d4c5d4855f00a623943a88ba70b8216dc1b3835d0266106420a837507022e3433284f1093203044cf80e30046001c5a081ac8267025c049807f0ebe16f42db812302660fd43f183cd095202dc05c8c3d0292319a3f1c3f500fe1d7c04980970266048c3a6875300a623942de85b706ce0d8c1ae835717ee300c60783e50f7212a46048219016e1f6e0208006879b014c3a9874d11ca17041b4836706ba012c02783cc87eb024c1d88096879b256c56480af04320a8601c8006826b1e143b2886b0d9d04ce091887d0e9e1d343a98ba90602157c02988e50ea22e9c3a1836706ba2e3433284f10e321ee410c8135071204ca09ac81f0f22157c0cd900707de1262099c0530ea61d34472836706c60d741ab80c1133e038c00f800712b601040258c0907ca300a074c5fd0b8216dc1b3835d007a00fc10c84150f72048a071c36906c616f43ed810c81c300dc5974097812607743ea409380fe1d7c3c8874f0e9a1d4c5d4855f0336014c3a88ba70b820da41b380b312b6038c3318667160a03848038049159206a43ea874d0ea601fc3af809701262e32070c7530e9a025c5c685c106ce0da402980b312b6201c3a78ba90abe16f42db836301c20444258899f06ea0e04091804b089203a41fa40e38ea61d3403f875f012e2e3443e87910e9e2ea4180855f0e861c642fe80e301260382074c7b9178206a400c8a9a81c31d343a9836906c616f4088899f017e2c142e0836700a602cc4ad8b650faa0384073c1a900922b22071c74d0ea617041b3836900a602cc4ad874f1752157c0cd85b7200e012c091841907022d943a687530b820d9c1b480530166256c2de836302222f2400d899e812f1d343a985c106ce0da402980b312b621f440f87910e9e2ea4180855f03361d445d387430b6e199427887190bfa025c803849900960dd420c8122812f1d4c3a685bd06d20d8c060809681c31d343a985c106ce0da402980b312b616f41b18bc10036025e088899e81272ca43a687530b820d9c1b480530166256c03f875f100e1e443a78ba90602157c0cd85b70b5e024c1ba83810246012c224815717fe0fc40898757077230642a4910a81272ca43a687530b820d9c1b480530166256c03f875f10fa1d3c5d4855f0ea22e9c3a185bd0b6e0edc2f080930092012c56481230352106458285fd19dd024e2de85b706d20d8c5fb8111095212c405b84d516ea03da03fc74f0e9a1d4c5d483010336014c3a88ba70e8617042de85b706d20d9c3bf886301262c1403f899f09f20a9c0818101002a03040598b8d12b6006400d8a9b16ca06a45648049222609041ba838102461124849407f8b7a0da41b1810d00a61d343a887530b820da41b3807f12b602cc00e801f0bcd))) (q (q (ReplayFast.packedGroup 6 0x1d3432b85f90df10a5604185b70b5e15242fd85470cb203ae1b785cc810716dc03f836f0ea21d3c2d78083052a151c32c80eb0d090a5604185b700fe0dbc3a8874f0e9a16bc32b86f90bee1a142a280eb88ee001a041c0830e9e1d3432b86fa810716dc1ae836902c20dbc3a685c106ce0d5c041808116ba03ac05790db127a29a408b8bfb18460124025809100e201bc4988123179e2d1c1e882190c2608e468b842f07ea0a52075c74d01022d742db835d06d20584041807f0b7a16bc1b1835701d632b427a8c990a3e3274074810d0322319c4c68a6901a603540e287e516a913d61b787510e9e17042db843107aa0f6c2e385ed07261a141e7c381083103ae036874d0e9e2d8c180855f16ba198c1c580530e8616bc1b48357022e29a40c880e901d6347c38a85210a3221ec68c8769086220345a38443084503ae2918c0d02923152074c36f016e19647fe408189ea020416782d11999020e3a7874d144a28744ff86df09ea020667082cb19e901fe33185b706d20d9c1ae80e902c20f3c01c80eb0432207c1ae803906ae0b8c01d88d700fe01b43a7874d0102020c1e887a1144a271450e89ff0dbe046c656407f8e9e1d3403f48d78e9e1d342db85af0a9215142f5865f0df11e861ae835705c617f43a7874d0f4201fc46b47a183361d3c3a6874316c62d74534855f06021c642bc8323022e221c0bc87678ece1e8246bc74d11ca13d66458cad059a323a075c3cf007600e403685b706ba0da407481610cc60dbc3a987510e9e1d342e085af06ae24142e3868513b617f431285eb082242f42a482e90f020e4c1ca807b0102020c1e88921126203ac6048c0117f630340f0852116b903ae3a8874f0e9a1d0c2de836906c603ac088804912ba257c49f88f309ea235a498c74f0e9a2b345188ac712622ac2075c19b00a608fc3a8874f0e9a1d0c2de836906c60054013810d01d6071450f844f0092028c5668acb0eee0c048398a9a943f1d443a7874d0e8625744af893f053a13d488149db807200ec1b785c10b6e0da41b3841502461d843dc80b300f6344c607839307ce0e8467d4905807600e42db835d06d205842e087e3082a1d8403d87908fc71d4c3a7861e879f16dc1ae836901d205842e08367015e1f8c48280410ec20f241e787908ec31d4c3a781230c4a1ee43b049058b820d9c1b480af0b6e0d740b0874d0086256c20a81230f72267c60784f11209267e6508c0f029231624adc7530e9e17bc30f492180a61d3c3a68743144a24144e989d1089e092430089210c9b21f43af884d0c9924863a7874d144a1d0c2db85af0e321c4c2a986d90a9228723f1c7e303d642da472c119022a2a2a40fc36f0ea61d442f08393073e207a410c2cf2021207e0d481248fc703a43a9874f06ce0d7402182190bda18741e4879087a31d341e889da8fab0b440f247918ea61d3431d43d18e9e1d345758ae521f62b7a074c5c10b6e0da41b3835d01d200dc01e80af02c60f4409190eb0ec31d341b3835d181e086437ac4f1120a013c49044f1809601344e943d1807e17043a98751052a42f42ef42958b6e1704208807786de0e7c1c340538ea61d342db836906ba014c03b8163143d025e1d0802680ff17ac37e407780a61d343a985c106d20d9c1b1835d06ae01fc0688097016641f44ad899f00ee048c0258bc101fe2fd2073c6250f72303a03bc74d0ea21d4c5d3836706ae0d741b1807f01a2025c83e899f0b820da402980b312b601dc3a78ba9052a19943338b8d160a42f45b287d50036039c5e042958b82014c03b85b7082a17f43a687510ea62e9c1b3835706ba0d8c03f80d1012e41f44cf82a709f21d3c5d487432205025e03b807f01a21d3c3a6875317520c042af805311ca1d445d387430b8216f42db85af002a025c5c6881f133e13e415386f50cc60a5409190bd082a10442fe84a10e3221f43af88630d961a3c2718b97097e13041ca8d06852b1bd40cd874f0e9a1d4c5d4855f0602005404b8b8d07a213c40ab881f133e1d445d384f9054e110405f8b0500fe034402988e50b820da41b3835d0096013c4ad8ac9015e1d8410c80390352001c11582948ec31d343a9819b0e9e2ea42af8301002a025c5c683d109e2055c0278ac9103e267c3a88ba709f20a9c22080bf160a1bd4331807f01a21d0c1b183570bfa1c640d4887d0ebe218c365868f052207140de827d04fe32c237ac74f0e9a1d4c5d4855f0602005404b8b8d07a2207c4cf8751174e13e415386f5088113c63a7874d0ea62ea42af8301002a025c5c683d1103e267c3a88ba709f20a9c22084f10cc61bd605f8b0506c60d7413944f18f221d7c431874d0ea6207c4cf8751174e13e41538ca8893332641f58bfa8883066c3f143d180ee01fc06887530e9a16f42db85af06d20d8c1ab811303222a4408a811716be2e842a486f50931025e03b807f01a21d3c3a6875317520c042af8751174e1d0c2de85b70b5e0da41b183570cca13c404b811303222a4408b8ba10a92151436c84650e2a22043b08821092e030422040978e9a1d443a98ba70e9e2ea403f80d10602157c2de836906c62a5a03bc07f01a21d3c3a6875317520c042af8751174e16f41b4836300ee044c1e88015012e2e3454bc44109e2066c15380c10fc7041454b8154812f0f4403b87530e9a025c5d0803f00fe) (ReplayFast.packedGroup 6 0x111e1f885bd0b8205043a6874f06ce0da4058895f11ce16dc2d7836306ba0d5c0888bc902be269400c876b153a065461e90ab152a034c8488b38828301fc3a7874d11ce0da42de85b706c60d74088815f134a00c400380b9028209cc5c980c71611110e3a7874d144a030405f8b9316120e040d4806a87e31d343a783f103ba2a721f8c1c121e50f36060855910110a5603f874f0e9a16f42db8375092a0a521e3cb090cd22e4a14ec43d0472190214ac4b1172504e641f8776826b092422780a080ff1d443a9807f048e04d409c824316661782121c1dd004904e64c3807e826b01fc3a7874d026a261c4d24135808a01fc00a86630e9e1d343a88bab00a61d0c0ce82a709f21b3c43288670ee604d458c895e826b1d4403f82470ea600842f0407f8cc61d3c3a6875117561d0c1b485c10b7a0d8c08889a5048e090c0688135052a0edc03f874d0e9e269447383690b7a16dc1ae876b02be28940608b93095202dc26a8007027203d214ac74f0e9a1d445d5836906c616f408889a509f20a9c33187430d9e21ac41f8785033a090c0688103048e2194433883910c621fc40385c10b6e0d9c1ae83750f020a541c08b7f053a058c0598a2512be31d400c804b16122a74073c1a901cd0a7602984470e9e1d34473874306d216dc2d7835d008a1dac0af8a250aba169c1f883b90a8a2e9428b851b19390a563a7874d11ce1d0c331836906c616f408889a50ea22eac12180d1026a16dc1ae8b9307120304512815f02c6015c5974243848e1d3c3a687511756198c1b483630b7a04444d282a70e8613e4367886510ce213c14e839f21e60a541c78b8300a6110c092874f0e9a1d0c0d48acd0486192a14ac74d0e9e0da41b185bd022226943a88294853b091c3a7874d06d20d8c2de8111134a17041db878105390bfe3a8874d0d750a762de85af09c21d443a6829581c6195435d40e38e9e1d341b183570522038a0f7c031118d038e17f8b388107157c80387690e3101fe041807f06de2cbc07140fd89aa03d2073c7530e9e039c09140e38b6e170407e835d06d2058c14a83cd06de07bc0e2836306ae0a7414886550b9a1d443a686bb0e9e1a141c080e3078e17a420a43cd86d20d8c2de810d06ba16dc0b187530e9e1d342e08367024618943dc8c5918f6303c27883cd07ea02cc5f280ff11e50fd61b783a107090f363dc8d1b18b21d342de85b7095233ec2488a11009e2afa14ac0fd010601fc3a9874f0b5e0da41ab80b90f020a7409186250f72303c67d83e71a2614f409e84f5032907be07e82750f7607bc3c0829d02461ee414a829d8b8216dc20884190bda1f8a14ac7530e9e18945be41ef84ea1eec1b483630b7a04341ae85b702c603f433180530ea21d342d784e3052a0bfc1e68601053a288c0f78a14879b1d443a68acb158207be34d81ee853b09d43dd85bd0b5e138c33180fd06ba16dc1b4816306c6043414a82ff033a020c089836f0ea61d443a7874d0e860a743d08b9b0182035c5c88c7b09520fd431242ff8e9e1d344f181ef17390a763a1868c852b014c3a8874f0e9a1d0c4bc896b134626944cd849905fe157c14e860109da0f3438c40fd810601fc331836f0ea21d3c3a687430b7a16dc2d7836906ce0d8c1ae8295043217f40b18007016a02e423b810d01fa25ac4d189a50abe0c0438c887d0ebe218c28c81c50f760a74271899b093213b436545198e9a0da41b1836f00fe020c1ae8367052a16f400380b5021a16dc0b1847701fa25ac0cd874f134a157c1808113043217f433187430e3222143b2879702ae02e42e083570522146432a80150b9a02cc30988f30096048a23bc08300fe0dbc14a8007017202d43a8874f06c60d5c6378c77103e0d741b38c6f043216f42d782750f76138c8068c69037a06a45558477024903f607e835d06ce0a541b7807f0106001c05a80b90fca16dc1b48163043217f433187510e9e1d343a185bd0b5e03fc28c81c50f76035c2718b9d17361a3450a45198ea21d3c2de85b706c60d5c14886550d0e1a140d48489095214645f18ced17ad1f963a8874f06c60d5c6248c3d18aa1f9440fc1c50522203632a8ced09121a123f2c27504fa1eec62f4135833a0a9c27c813502011e862af83010e3205543b4c8850df720fc3cb468d854e27aa326c6550b990a56041807f06de1d4c3a885c10b7a16dc2d7820f16522dd40e287bb15f2001c05a80b9052a138c0918419221e11da28cc3a1005512663a8874d14e911de1b787510e9e1a341fac38107290a5605a80b9132907be06b8c8081070d741ab808305ce020c1b7835d06ae195c0f7829505c507be32b86d90cc60dbc1ae835707ea07bc17143f580a6048c22385b706ba0da40b087530e9e1d343a186250f72267c51289d30ab61c44121864c852b17042db81ef12b6416420a41ef83de1732041c07f010611dc2e381f7041e0a521e8c499143a27fc08d89c4852b0dbc03f808307a20a5423b85c707ea17042db8415085e413a24cc8e514d2045c5ae43f58b6e0d741b4816100a61d4c3a7874d02460f6430e8519133e17fc1fa84988a33014c3a7874d144a28744ff86df0bfe34a223bc08307a20a542db835d06d205843a685c101d617bc2fd8415024611dc3dc8ca1133e34a46898525143911de3a8874f0d0e1d4c88743f5974a04645b143d18e9e)) (q (ReplayFast.packedGroup 6 0x42e0d2810a821b069408643d586e20f521ecc37107b123962f690128e4f1d3c39346d78ea21b5a0c7c1a1031d064e0d081928e831d343a047258e9e1c92391c74f0e451c863a787208fcb00cc3f24447834e111a17dc36d05f5159e2b390d091af0c4484d48c78082413a43ec0f119a11e9643387a490eb09843e681e490cb191420d863e8fd70d342d390a10fd51f863f0834c909f0d343f687ea903f0984403c1e70f9b41a43e647f98876206a37ec02f014e019a303c5f10dfa1c0c30386450c791a6e01b869a8f87222c3e147e58bde08440fb47e394be2d0c03889368fa7174c68847b9807202323dbcbd300122ffa3cbcbdd0012301a078cc130e9a1d4c2fa863d0462170431d85af087a03c43cb90090f3602d43d0c04120a51e6e3a8874d0b7a16bc1b18357051a138436040f18b821d343a985f50c7616bc31e8231087a01041b88c130ea21d3c2db835d06ae1e5c804864d0f4232c46438cbd198603c432d82e71992151c3cd40f18ea21d341b183570d7a1aec14680f1000d1e863a8874f0b6e16bc3ab90ef0a8e174c6888ce7192a342c683879b859e148c5ac901f16b51db6419876c8f2f304c3cb8cc70ba634323cbc5d10b9e32d23c2c4b304ea1b023c0c84910e9192e1ae83570eae0ba2312c5b70b5e152405c8542838b192c312874f038a192c36e8b308ef31d4c3a78053173e1b745ab47778a4a0f0a3bac7750ef234323bac7770ee91de668384bf18e51dde25d84c118ed09fe13f8c690fa609f465847759a3a12f464047658dd240ec23747618f6e1ba43ef887884ff1f4c13d827f18dd1d7e36e86db20591a6e0be808c8d1b32f413d8cea8c971d3c0e28b0b0db62c42312c6e10dbe015a28dc74f02462cfc36d8b3c8a3330641f58d2889eb248c4a08075121513c60388073146d13b65b98b6f0c022ad224cc19b01820a8c082447980360904024911688ef19dc2e6425584aa02ba239c58f09bd111e231825901610fc60bc879b11161dbc3c780a1068a055a1e3c4590ac617121b4c74b0c950bfe341856b0e450a963a782b50cfe1b5a0b1c1a302c5080612a821882c30c0438b415f8b5216b420a412989fe163422985c481db066c17e804902b1038e15384f90b4e1dd4080407f8a06043202bc20100ae00bc036874f0e9a239c02983690b6e0d7403f8015014e001c4af8161033e092422780a3144a1dbc0af90d901da04a4445811316c62a545d2879b063215e40bc407f80fe0d8c1ae874d0e9e16f407185b709622e4c3a88bab088e1d343a7836906c616f408889a500fe038c2db84b11726239c1ae8be918b6030407f8a2518fe1dac0af42018e9e1d3487b8a2502c3038c03f874f0e9a16f42db836306ba12c45c98161019a11da0b0c74f0e9a01fc2de80e30b6e12c45c9875117560d8c1ae844718b5038e02b806d0e9e1d3402987530ea21d0c1b485c10b7a16dc1b3836306ba039c071802f006e00e401d8161144a066c15280b312be092422782ff0bfa442442a883f0eee028c09a804b16fe080408889a5003603045b390c717250bfe2e085b706ce0d7410c84150ec10a961d885de8403015c071802f17ea01fc62d874f0e9a16dc01b835d06d2058451280e70ea22eac2e085bd06ce0d8c05981111792257c4d280190036012c0248a9d16ce2dfc56690c703520f1a071c74f0e9a239c0718006828331cc07f8bdc81c7050403f874f0e9a1d445d583690b7a0d8c1ae824718b60ec408889a501c612620a0c74f0e9a0da42de85b706c60d7412383b1022226940718b93018228940a0816281c701fc2de85b7095611e423980b705fe038a073c7530ea24052047c2a5038d015e02b874f0e9a1d443a983690b820d9c047895f040202c2047c05701ce0ea4073808f052b077401440e780ae01fc3a7874d0ea22eac2de85b706c60d740738045052a2d9c1f88c5b073e12c424ccb93088f19a423b44438cba40021f8c74f0e9a011414a8b6706d20d8c2de8111134a015c03f85b7028228940608b93073e12c214ac74d0e9e0da41b185bd0222269403f87511756014c00d844717d20a545e440e78e9a1d3c1b483630b7a04444d2807f0b6e0d740b18443144a030405f8b93161212c40738049159a06a487940e786ea1d3c3a687511756014c5e0844700322d9c54e838101cd015e03f874f0e9a0da42e085bd0b6e0d9c1b1835d07e202c44af80570222058c4d28a25088602fc23bc2731611110e5fa8bc90122306a099c3ff006a019202bc74f0e9a015c51280450b820d9c1b483f10162257c3a88bab00a616f41b18111134a04cc1ba844716ce11dc00c8a9d0886313c2e98b29188911de1f8874d0e9e17041b383690162257c02b8a25026616f40298751175601141b18111134a0dd42238b670ea62f2422185e0888f13e42278249033e006c052839b0ef21fb43fc41338e9a1d3c1b483630b7a04444d2807f0b8216dc1db84b116ce2e4c00d80c11791015e3a7874d11ce04cc2238a9500ae001a223c74f0e9a239c1b485af06ae06543b5819282671d3c3a6844716ce17041b3836907e202c44af807f0e9e1d3447383690b7a16dc2d7836306ba04440af89a50ed602e4094801b095613845d28be31726119c5ce40578e9a1d3c2e0836706d20fc4058895f00a61d4c2d7803500aa015c21e8acd0c4a2dfc5c186030265) (ReplayFast.packedGroup 6 0x3bc2c883a509c51bbe1b786ef0e6e0efc1e0841b0a420dbc37783930be221fc31f85db0ca60dbc2fe81df000e06bc0d681fb061620ec10c87f1102e00c45c1473786de1bbc3fd87ef143e20143ae87fb108a38ec2f8843b0726206c321895b074a12cc39b81ff09c61dec6ff88531e151bbe1f583e51bfe3ffc71d444784362d9410d8b6f0ba2111c3778ba59eae004c74646ef8ba2077c50886ef17430f941df841b0726206c1d484b312ba0034247887f1b311bbe036836f0ba2086c2f8887f0b9a3d6c7a186ef16fb02d47438ee1142b12fc50a4a118ba21fec3f78a1107ca287e5cb8491091e21fc7484a1190022b9c2e8887f1eb63d0c5088f0b016a3a1c7708267143d111e2238f5707ca3d245be83bf08362e761c983a9173700346ca4b8183f606b25bec36f002238140038a1100623c42508c8050eba2844400444786de111c2448b7d17020efc20d8393074a21fc2564b8186de111c2448b7d0ff6200440287ef108a2b9c40c8b80972f0dfc1cc8395172712cc4ae4b7d83be0fac1f28e0f000e00c47a18f0b0a4211b4378c817103a1ec427ac7d11261111e1b7821b0bfa077c5be86f1077e106c03983930752077c003806d0be218fc32185db0ca6111c39b8739035e06b4185821900b200c40c984f48de301b41b7821b07ca217c2f880070b9a00c4377cf0b0a42266c83783c30752106c039863f0c86111c37786f112712df61b787fb100220143f7884515ce20645be8b8186de001c3ae887f17263d0c5c08f4c972724c45c18031171a07fc30480090c8a2e440088d8e972307741d485e2971b38245c08dfe97073c2c78a8b81891e0dfc2358b7f873212cc1ca4b7d900a1d744008ae707ca217c00380311e1624c47a14b6f96ca2d9e1b785d101ce2b045558b39073e12cc2c68801070e0e1440c848909fa15a4228846b197617125b2c1cf03752b26564880496c70b2c40f452d89aa439c1ca84530a592d7e10d81e68a5b0e5459883a50a592d5638086f706121c9a5a3c30f0e4d2d0e31885e696830abc36b442d885a0e8e1d18392967f09f4130429783ca1f3412f4293852e0d4414945338b9e17447b1452d8a5a14cc2e24b39873e0e4c20d906707092cce25083889663197c2434b1983a206ea589c48f12bb11ac40b8813204a1fbc1df895d06fd2c2682f846e960b17c48654af984c60972577c3c320ba11b2575c5f1127d2ba609e81a302ba1712572c1d307520e4c1ca802b0872140c27149958a422652566d05d07851db63b687b495970ec48594ac98eba078a563c2a70fd52b061cf8392957f1e7c1a64aab873e0e5254ed0b3070a13f42b485c49537140436b4a979e161ed4548d019108529d60538028946340644018a258a420f042368a2387ba12241c44a1f84fa097250ec2d913d5285613e897894232b9c49842df90a20da216cc2d905bd27ae32b85f10e021bfc39c871f06d5072e13781cb035d278e133825c85bf0b7c1b549db8dd61732431c86321fe1c52114c229039307240dd49d38fde0dfa3e3c8390f8d10262048388938b09d40df49a590860f0c4d1c4b3133f106c40d499b8a420e4c1ca841b096626561e1905d10851dee290877a931b08d40dd486588760e4a41dc7b1204a20ec0f183bf0c12086c432498786261c9a4bcc49304ce30ca4b5c52110860b2c40b90110f6209d40f3821b037d25761cc841b0725256e0f186090436191431f4941859621d249fc36d219524c6165892384be0794131888b83f606c243fc5f106de432a437c3050431219e41e889290bf0f741f583e5071237fa42cc1ff07d6182a3bdd05f1085031606780c504ba1dec06e485386de1daa424c52105960f0c13088478fa22012303c5f10c0e190c288841b0785210e290846e87e3192442888368337066c1f84841833643720a9c19b02a511e6226847887db1d1c1f640e3833a038a041c19b010509a617c8268907f155483a43cd89e60f323cdd0090f351266279849882c31d1c0b048338e9233ba3fbc19b200d1fb615590908d9f1d2436746cd8e921b320abc19b02ad05560cd815482b3066c0ac472f8e8a1cba398c7450e611cae3a2872a8e5b1d14396409d833e027204fc19f013d1b2e3a486ca8e271d1c38940a5833e0292050c19f014104160ce8104820306740804103833a040a38ac7470e291c663a387188e231d1c38847178e8e1c5a324c74b0c911f063f687c08f331fb43cc47df907e1fda3cfc83f0f3d1f463ef87d08f1b20cc3c6480f90a6203a3e2c8530f891ef642987bc8bab219c2ea482790ce209a3fac8670fe920be43f882e905b222c416478b90921e2a41dc85f108d13ee43784fa907321bc42c45d5908617522d3c8410b4d20de41d85a6906b20e42d3482b906e169a3f4c8350b4d13ee41584fa869b1fa41a647e78fce0d32490c36d1ffd05de0cc817682f306640bc40a3833e028a0bdc19902f50bfe3a782fe84ab069c12a407f834a01fa09ac19f0269242e3a59108920b0db485d48f38a0a431a473c459217902ce0d380b2815b069c05640b1834e02c21c2c36d070902be0d380ae87af0dc41eb4195834206520c8c1a103210e261b6838889070dcc241448186e6120223fc37308fd0e0e1b68382872b0dbc1ca439386de0e4a242c3730909121e1b9848687a70dc41e943db86e20f6a088c1a50221)))) (q (q (q (ReplayFast.packedGroup 6 0x146a276c7530e9e13b2607c8450ff5300e1b3836306ba0d5c60783eb18060f94607c21119f60f9c6074ab98ea21d3c5bd86011571340e290846c99df427c41a4ced8bfe2b22675d00507812086291882099cf086c046405380a617fc02b4c49989203c23b6c76d00f1339652f8a4901ae25b266bc6db14d1334602081f6999b01040fc4cc1806a0ffc1eb4cbb8e1e1faa65cc7530e9e1d342f88ca121e218f432d82bd0436079c66e4cb5841a06b2654c65f19430dbc8254c9b8ea61d342f88c9b0c7532761ee83f516dd326e3a9874d06ce0d5c21d85f122353266347872e9707196c2714b6f9a320f9468048e5a086055a3dbc4b308dd1e5e0e681ac84231d4c3a8874f0422039c2ef83b10bd218742058b290f2e174c3db42118ea61d442e085bd0bc2177c5c1821116522dba108c8e50ea61d3c2e085b70bde187c30e82110821323e68185d3197111c62db85af08e2150a645c7510e9e1954342848919a633b46664c7b982a00245f64ac995920efa5b7cb6f0ea61d341b38357047217a421d863a98eb0d741ab82e498e717a42e64b9b9736192262cc7530e9a0d9c1ab8239086e18ea472c8e50bda31263a9874d085e18ea3b0c76103cd2dfe3c087b288d32dfc2344c2f8bde084401981f49847200c1e04c1b86de17041b390c5015d303687f882a9817147c2374c0984fe07121e4c3c9000d2ffe80d825c877b106c1de4bcf8a3e2c225cdc85111212e5e0e681ba972717ac8654b8d8bda00d420183d691cb23943a987510b8216f42ef85e1170707741db4b7d859a21d25b7c7530e9a348a559c5ed07ad251602285c1156601244a281dd0165067e0cf8837106a1d8c10280a3068e04125b3c5610a912ce61888218966f0cdc0c9402380460adc0884b138a0a13f41c84ae3849e02ca4e2c21b13892b860e78b65037a06bc154833105212b4e0d681af15a307ec1318296959f43fc85a4a9f839e06f254bc1cf16ca2a460de821b142b09d440f415b82b6257632f837320951fc620d90e683df0dcc0f7476b8be20dcc865444786e64392114c1910119072e185824b06d5056e2e8815b088e1fc40e581cf03ba2e6c7ab41cb8be217f41dc81df12ba08a45b281bd0466072c3b5495d8a663d5c5c083e503c61eb4422800d0c1236543228b9090bf1c0437c8565168d1fc60ad84470b9e1fc40e78b670a651fc60d681fb03c61ed44018b391a0a341c3f88f6290bb3034605836a9077327464d836a8fe308a40d681af037606f4185823305520daa377c6570d061bfa0adc5cf0ba2056a0e5cb29039e432c00181af035a072c18590c906d6096e2dc85c30346069c207806482b7111c50a825b02b5181e1f583e51bfd096e12d8607175208a40e78b29046606f40d781ad05520c2c672836a8c0f181c5d4425b90fe096c37781cf037a1dae0d781ad05520c2c13946ef9e863d341f2848f0d4b2e5c3f89025077e106c5c9881a84b7096c303c1cf037a09d45e4425b84b6181c1f2895d00261a5e2478e908c0f096c2fe869703ba363c0048f5b1bfe1a945b788530c0e1daa352c9791d0d1a5e0ef81af035a2f2418581fb16de43240f18853152d181e5488f0a84b7077c25986a30d2e1a7440d8395179210ec31c85dd03ae08e41988b3682b72d9450a8ba916ca17c4223887f0dde01b40ad8f431e9a0f942478b970fe2409441d8bcf077d056e216887f16ca1a3c5688bff03ba076c0eb80b10c0e1a6413e825b04c606a4352804502b61dac3f9901910862e0a3b5c36f0f6a1f3c4988b7d1e2a0f9458946a58bfa0ee4209876b0fe64064235848910be1a940ff8a9e8ed71ed442d81e303fe38246ff848f0cdd096e0ef81b103f6078c3da87f32032210c235848915c62e0c1b785fd07721dac570841310be0c14567825b15a5181e43f881f0596181c0fd81ff0362098c12e87cf0fe6406423584890d4a2e0c0add0a702b609ca352c85f1719181e40f82bd10fe078c3d787b50f5a1ecc42e880320322114573846b0c0e097439486a50cd23d6c603c00d1b312ffe0ef868f035e06b45e481fb06161a6413e81e30f6a1fcc80c884308d612245718ae117073c2c1f28b8295c73b842478eea95c30dbc2fe83b90ed6104c10c885f15c20d7c57184cb0dad2b462f88b650d1e12cc3518697072a2f240ed85db0bba18f45688739051d2f260d781ad04c607ec12e87cd03c528562f884470bfa077c347836d142a08a40e78b2916ca06f40d781ad04660aa40fd830b0522078c864836b0ed61ed44018a311672324a50acb67179228525fdc50902192fd60ee81ae97bb427c3674b6f9e8609f47704a159e1a2dbc50a8e3c97af0aac0d74bcf883607ec31f83930bb606b253ac1dd075229d25becf5b1bfe3d0c4988f0b00622df40034bc1a11e1cc25d5c4b31035111e10d8b65088e17442e78f63175638f45e08f0d17522f264ad8f449783173c2e88f630be22ea450ac36d127e03847a28a151ecd2eae2e885cf0be22dbc5d4cb9d1ea52e9e0ed8ba184de06ba5cec0131d112dbe1b6893f1e8a3d9c4ad8f0d16de1dac50acee3142a3a225b7c06d1c0200246c881dd05f60ec401481ad143f117412a4a1180163a224adca310e6f1ed43e78930888f086c2238b650ddf17445b386ef1eae390421d8b9c8ddf2d9c2e8868f0dde28445d080011c7610ec04683931036) (ReplayFast.packedGroup 6 0x43c400385b706ba049c86a41e981e20dbc2db835d219e001a030ccbd03d2331a02ec5b706ba4354090880d00c2180430281fb01d2034463185bd06c6043487b80f10ea6146c02e8993131d146e07882110b8216dc1f690d680c303a463190f70a3601844bac0e901e2002c4bf451b824216f41b180d1021a03a4631851b01e208442e085b707da25d228dc80d01d203c43a985ff193a146c4bb497581d203c44ba899381fe25fe0098bf107ea34024bec80d01d22f7c10885c10b6e0d9c1ae803d006200dc6708219082a02bc28c8c19187225160ff8a2d122e19a6038806f15910486238880d01d22f7c108874f0b8216dc1b3835d02421a3401e803119c2086420a8519183207fc55d41218e9e16f42db836306ba02e46318d1f19ea04843cd8d2d04e612ac133849315fd048668f80d10e9e16f42d7836306ae138c6978291097e1a54596407d81a203c41b785af06ae06540c8803700fa0484003407d81e2039c334807d01a216bc1ab8191032a00dc07482110e9e17042de85b706c6103c34680b90262043463184a916de264c0608b6a90fb17e417081f68cd301f406885af06ae06440ca803701d203c41b782110e9e17042db87bb081e281c3348b6e8f77039c078407d80fa0c0443e407d81a216bc1ab8191032a00dc074807d0f75249e3488d2e90fb03a406885af06ae06440ca80370f771a3406885af06ae06441b1835d024202e40988d1f19ea1eec3cd827309d91eee67a8d1f01a216f42d7836306ae0a442718d2f04fa12fc4f344ed8b7a16dc2558d2d0cca199c4ef407d81a216f41b1810d0abe03442d783570322044c40680e917be08443a987510b8216dc03e841509da199438a88850df605540ab80c1019a0fac4c7897d0c02443c4ba44ed81a216bc1ab8191032a01f427682110b8216dc20a803701d203c41b78bdf000e111c098851910fa16f42db8d2d0956199c57a44ed81a216bc1ab8191032a00dc03e82110b8216dc20a87530ea21eec88784ec8f7703a4078836f183219a6098800689db2f7c40683eb01a216bc1ab8191032a00dc07480f106de16f41b3836306ba001c22381ad0262347c1398cf50f36138c69784bf128904c63a7874d026204bc878407d8abe051c06885af06ae064408980e9008a055c3ca86fb0ec6221438a86630cca199c06885af06ae06440ca8037101a03c410887530b8216dc1b1835d09da01a4207806300fa0e4c1c08273154e2bea276c0d10b5e0d5c0c88195006e03a427686690d1b41b4078466981a216bc1ab8191032a00dc3a7874d0b7a16dc1b1835d026204bc05c806521e209cc25580a718c625fc28dc0ff17e113b6022806d0ea616f42db836306ba017c28d80b909da09cc255813515f5146e2e085b70422248420744ed8b7a16dc1b1835d017209cc255892688e303c42e085b70422203409183ed81ce103a0f4c4bf1329071615384f907d9048e029812282831d4c3a78125156a2b142ff8ac2824b07ec3a9874f1ff613b2074c80d165203a409281c502821c142e88cc2828317042db821101e2039c2078bdf07ca048c3a8874f0281071607880e70ba232ca092c0e9101a17042db821101e2039c20787530ea2178436c8bdf0e9e16f42d7812519fe33f422187050a86129c67c851f16e62e7c5d18b8b0c0619a456281a9160504965ef880d01d20f9400685c10b6e084407880e7081e1d4c3a885df07521b645ef874f0b5e2fb45f484430e0a150c5f1851f16e503a640680f116522dd43dd85c10b6e0844073840f0ea61d442ef83a906c6178436c836f17be1d3c2de85af06ba0d5c0e28659024a17343428111035217d417280e90c4a152423880f703de09fc6018b1d1642180455440e996ea1eec0748c08838b03c45948b750f7617042db821101ce103c36c8bdf0e9e16bc2a181c50a3e1dd468e81230d1a1b6c59041c581e22ca45ba87bb0b8216dc10880e7081e2f7c0f4851b038a0f9455e8cb304f6338a0f4c5c10b6e084407880e7081e1d4c3a885df07521b645ef836706ba0d5c17282e7216e08c40f480b109da435c601487d81ce0492406c21101e2039c67d87530ea2177c1d4800d17c91e6e3a8874f10191de680c846c8eeb084468d83e519f1192e1e1841b0f6e206a14ec8730f62079430286e682831a445bd40f1853a1dd455180f117be16dc2d781410c9615243cd821b0ba61de23e9c2d103cd1de6108874f1a1221f46888c9505a214945ad81e70ef21ed42ff8c228f371d4c3a6879b083619023cdcaa304221f4c3cd8a088fa72a8c3ba87d28f372f7c5518775053a050455085b70b5e1524078864b0e9e174c64a82d10a4a2d6c3bc86010bfe419214ecaa3036603c43a9874d0b8216bc1b3835705391dd63ba85c10b5e10f4822477595461d5c0a0caa303661d4c3a885c10b7a16bc1b183570bc2177c0ee83b706da0384223811109c20a343cd877504fe260c2e98141189d2a8e59487510ea617841ab836306ba0d9c0ee8bd3001641c2550c5d310f91d7e3a68aa50e9e2a8c10887530c7a19042f8841b15921d7c5508d2897bf2ca45ef4c8f8cb632825efc7530ea2323c2ef80e7075233dc0068bde8d831d443a6836306ae0a343604d0d89ba0a3a685cb5b022a286a683c4d5090d341629282d120592dbe1088b6f1a512a9e3008aa68a371d3c0918b730dba)) (q (ReplayFast.packedGroup 6 0x3c43a987510bfe2e540e2c1c5194107b62c1832721a5020602a805d01a2203407480f10b7a0d8c64e906317e2020407f8c6281031d4c3a8874f0101014e02a805d01a2203407480f10ea61d443a785bd06c6014c64e906317e2318c07f8081933a17fc4d04053901a015402983ed0d4212e425f868f0af62f7c1f483eb07c2017406880e90ea21d0c1b3836306ba0d5c0f6885d0eea2ecc41e889301020a445288443864e1cc21f6c4b301d203c41f684b708ce110c0f68d2e88cf347c1908d1c87db03a425983ed101a0154029857b17be0fa41f08743107a224c39543ed97760c845dc405581e208442e085b707da0152190c7510e9a42920f6cca901e107a6078836f0e9e1d342db85af06ba0d5c098812708f607b20e2c5bd0b5e197c5c141318b7a16bc0738b8320a902062d78357032a0644098892080ab04b4822875100ba03442de836301e201541fa906313220e14406875316ee2ae41b3835d042204b404082190b5e0d5c092838f16da035453881758262064202ac12d010201546678bdf101a03c40ad8c8f19fd0156406805d0ea61d445bb8ab906ce0d74108812d0102086406880f10b7a16bc02a83950256323c0f784e280ab203409187530ea22ddc3a78b7b0732004c55c836706ba084410c804517be03a4078838b208a106c1c783bf16da1fec34e857b0fde1cac1bf888d111e155c2759043104e1fdc2618a0508ce01540f48b70825b1eec12380e91a0203c41d4800d17e10496078836f218a04aa040c05d01a203c41b7875106c60d5c82a865b05222c7c609827e80fb1a4c34a8b1a80c3033462d405d80fa11c4068805d025a05d40308081024a0504095412581a211c403e805d025a05d4030808117be20340788125022613b40ad8c8f0b7a0d8c068810d08e201f402e812d02ea0184040804501d21d3c2d7835709c614641488cf118be071419086c10f0a1dec4cc80d315051e164dd80d312cd1dee07483010abe055c3c7908d0e591b06190857b01b2035c397897312c22234180855f11c907160ba804500ba01f423880e90e9e07142bd877b0d82294c06a89848ef726bc06a89628d8303a4180855f02ae1e3c846872a838b2cb44f3898312f20712276cc4709da18963488cdc89db0d5c1ae836306ce332c66987510e9a196c64586bd0d76336c13a84b312f10496068847100fa0174096817500c204ac040c0e90ea21d34670868d18ea189409f8cad0102347c27681250f0a03a468f868d0c4a2f7c07881250966206c20d884919e904965ef8521101a03a407885c106ce11bc4ca877b102e106c1ee8c9d0f62019409280b119ce078a276c0e91a3e2f7c07885bd0b5e138c697881b0d26106c4ca408198ea03a407884431a5e1a54078844301d2338440687530e9e0d8c1ab80b901020a4467a8b11161a180443a406188e203a4078836f00c2110c49380e78cbe4152030c0f106de018407381218cb64152073c061025a03c41b7800702ea011402e807d08e2034440680e90b7a16dc1b1835d0c4a347c0738113024204fc6318cf5057a1e6c6968273095613b424982670e1e407c3868157148615dc3c7832705c3423439840e781d22f7c656852101ce1edc60986c081cf03c45ef80e9102e40941e080e716dd018623880e9124e304c09681750bf20184170851b841a07da0bac07d01a203c41b78bdf042217042de85b70b5e0d8c1ab841502ea146c82a86570cbe196c2718291182609fc08684ab0712300c4c08a4b01aa2c6a030c0f101a216bc2de84e31036106c5ef875700c2321a28dc2110b8216dc20a851a8f23280c53681151679146e074897518c505d602e812d0d1a01f428d862518ea04fc0ba451b86ce0d74108821906c61e4432b851a8f233284078451b84e606c20f6c74f0e9a0d741ab82e321e1050605c853f027904b602e807d025a07b4174851b0282144409f82bd17be03c43a9874d06ce0d8c1ae83570ebe41142f8863d0836086c1df8801100a2b9c3ae8cb903ce2cfc665414181e201f402e812d03da146c1b3835d04220ba410c85c10b6e10545ef880d028214fc3af83c1100220646478ca10a32195c236846f091212fc1c48d2a8ebf20340788bdf07d630040ad8c8f1829146e174812a8a332f7c4068d1d02b6334a174c0f106de1d3c3a685b70b5e00f482a865f03e3151487881f1216d07b610885c10b6e105440680e917be1d4c3a785af12fa32b42a4851902ea00e461c8167136a29b45378a730232180452c81ed145905d60748c1904222f7c28c85b70b5e152465685c1082a20341b3835d06ae086467082e9028207fc302811b155904b602e807d01d21d4c3a6836706ae00c40178033025631d46568c3919c2059c09681750c822ca411c417581d204ac67085b70b5e1524656880d17be1d4c3a7841b0c6e05d40fd851b1992087c51e8ced1471146e07481fb19c206fc13a8cf5010221d20bac80d02ea146c302c9a9145e0464515451b8ea61d3c0f08a630c02299a0bac80d17be1d4c3a7875f147a180451c412d97be203407480f10ea61d3431e87910436106c03c90290f5e1ff40f183bf03f60f7464e8174825703c43a7874d0b6e16bc1ae83571942197c093c2e30a8a43c202ec0f10b6e16bc02e8127025604b4654854482571d3c3a690f102562de2093c05d01e20dbc3a7874d03d2) (ReplayFast.packedGroup 6 0x28b62f082b50cea09ca510c02b004a13fc230812a943b0924227836889d30a9c27c8103222a028a272c4e90b56139250ac37306de0dc42c6843d0b76137a504c36f06e2114c21e43e387be0f8c41a4a07854e1b2a0cac59703292816291846c93d7141427e8394842b084c10a80f093bf0c3c17f4641861a018a31fc03b08620f5a23dc81b0c7e19042f8847a935f17dc83d49a18be610dc1eb499d897a11aa3cbc1cd16ca06bc3cb8999837a0cc415480528a3700cc28d49938676165c0c941eb839e06b40f58b64855f073c15781bc86af08341ab4991841e18821abc1f503ee0d5c406498f8bf60ce41978ccc930b17ec19883291999260687887010cae1c9a42ec0410bf61edc0d881ad03ee0c0c42e497f808217ec4bb8756870f161409584ff09fa0e1a4bec1290b1a0e1c27e812a92ef0e241ec83850a0a161c2b08453025525d676f80b51e11259e1c9881b0e9b16143a6480d841a32d43bd880d0361258e3828670928b147c5774927981a1c5242dc1f703ea06b40d887b70606216a12ac1dd035a00a4216843b04a92036181880c91cb17d40fa485d8bf61b040fa885b8656203612680f08f7715c40b1456d8ada058a3dbc1b1056206b23cdc1d903591e160ec81ae8ef7083465a82b103611dd611a81be8ebf06b418581ae8eaf01041eb4417860606c2209c4170b6a104a3a9c30d03611a8628f86a08ea314ec598430583f20c140fa474f8bea07da3a6c4ff03d11a861e1905d08dd0b5e16b81f6855706ec0fc81f506520aac350474383f21a840fa472b8b2a165c32146c18bf63342350c253060a03c234ac38f0d751a4e5e5868d834e06940e680248c4b0b9409d45c5861e185417f83888b83187c310830f0ade1c8a2dec22d037d16de2c8818e8b5f1cd435d452d8a760f6209bc32d0b1604dc0c84519805e029c37e806509db0c4486a44eb96821aac83b44c38d622d0225cc0b709ae197424144b78abe43fc821909d0e2e055c168820288f7163c19a86b90e8111c61fe8ab288cf0c4c30d8724881b143c15d811087db143c08643e98e4a17c41f0d0cb0e4d0f1e26e881a86d719e418785cd0be21c921b3c3ad0bc90d8e29d865f07b20004242435d88160e121abc03303ea0cac0fb43218c9e177c33f861e860f193c17683390c750bb6327863e85d7158c2b48484850b17a420681d18c9e188203cd029211601e44d180de8397074414281bc80a7014c0e542e980a614b216cc053143909fe02989ea848f014c54e421180a62ba20f8c05305b107a602983c68253014c09441c580a630120bac053218504c60298306825b014c856412b80a61712078c05306d50156175834f05d9014e3a9805301e2171c02a874d0c7a2ca462c412780be00a2092cd0b1511048e08b89fc81e3014c074c371209903361668a1481032b7456f86db15ad01f680c885a80c3403c12f405d8fa2097a02bc3ff05f5015602985fb1891014e09680f100aa203402b812300a62f7c10887530ea21d341b3835d208a17c431e812b191e326c429821900ba01841f58b77156e07fc312406197be2034600815b182901760788247071e017402a836706ba084410c880d00ae048c07887530ea22ae42f083a9037201f463d405d8ebe015602a80f106de1d3c3a685b70b5e039c003803d03e1015e02a80f106de08442e085b7082a420402a85c10b6e0844092841480a7015434682e90256014c636880d01e22f7c10885c10b6e16bc1b3835d06ae00c401b841517ee08640ca8c1b183e0fac4a2405580a62f7c40680f106de08442e085bd0b6e015420a805d010231bc05c8c7700c20e2425586570f36415402b8c8080c3014c61e801318e1017602a82110b8216dc20a80f106de2f7c3a7874d0b7a16bc1b1835d016e02d402e85450eae41548788657057a12ac13983891806304c658875119863114066826715ed0156078836f0e9e1d342db85af00aa018405b80b500ba15143ab905521e2195c15e80e9182632c2074c5b7016e02d42d7854517be304c066c5bd0b6e12ac3a78cbd1986321c62285210926407c5c5406180a603c41b785bd0b6e0d8c1ae835718de02040f7806118ee30f463690550cb6195c609829118fe12ac139827f0926099c576408180a62f7c406875703d231a41908c811826015e0ad8c6c80ab015402b805300ba31b43a8874d06c60d741ab8c6f00c207a463382e306420b2c640829116c22d443508b0e80c3014c5ef880d0ea21d340f78c77187a056c640865b0d7a0c843cd8275096625e463f405780a603c41b790550cb6015c6408c130ba231a202bc0f106de415432b80e70b7a16dc2d7836306ba02d43ab854521aa12ac139805700c2304c65e406186c60d741398bdf0ea214846748c41194a124c1338afc80af1d445c48a19160219ac030405581e20dbc5ef87510e9e16f42db85af06c60d7402a80e720aa195c02b80b50a8a43542558273174628845c78b07019a31042908c5480af03c41b790550cb6015c02987510e9e0d8c1ab813119020a445cc86a1166901563a7875100ae01740408055152502062d7835702e901763a7874d0b6e16bc1ae8357016e02d4093405580a631b409583270b06014c5ef880d01d2044c0bb879f1126056c397405380ba01543a8874f01e203440408053038a2e6202ac08100a6203402a805d01a2))) (q (q (ReplayFast.packedGroup 6 0x1094393470d90a228722bfc09f022a1cb40d381a1121a02040cb81a306b616e4386823d049228dc542862b0bb618c43178a6b14ee0f444c0844d0afe1c943988b3510cd1c3604f81150e5a069c0d0890d05e625bc0cb8173069a081409c882514d61c342ee8a86904f1c54544470d813e04540d0870d148a25bc0d3890d032e1cb41798173040a0d3409c882514d6176c542884f110e0d6c2dc88270e4e1a0c4148a7e8e1b065c04f81150e5a0bcc0b9820512de02fc38681049053030400b8104904f027c1798115010206840d18b351512058438a86670c0229140d48604904b006c2268811820a1f5e0a480a48e5b06843a58749150a1764543470d813e068408a896f034e005c48644c5803209145398104813f068c04f84c514351b36348872e898b068c2dc835b0e4a1c9c4548b04884b16c41aa86ed0c9a2c4204fc1a1034626f418c81a7120225bc38182f5013e286415384f9098a43c4212823d049227643178a16884b1c0c87882a70e8e068c0d38901034226f40cb884f0fc2204442b87c316aa410450b862d0c5e282c4ec858100e210942e98222898b068c0d080810b620d5469384c50e820f440d081a3137a160c3a381a71202065c3668a170492113c42787eb10da1c3436746cd8342068c4de85830e8e069c48081970e62223c4498895213e213c367823d0e1a276441e8631088a282a262c7470346069c48080810342065c34786cd10c221b4846884f047a09244ec8a170c5e1cb41e8409f8e0625bc04f90f109891c2e3408a0e898b02040d181a7120213145f7801b003228042ee89c8898b069c0d284c50bba0092262c1a7034a009a06bc02d00322fba04fc7030b7e16c41b08355013e1d0436b85f10cae1bfa04fc1a1034626f44b78081034a1abc35689e901f2034c39a8c82810316c40d081a306aa069436c80810e82027c35386af0d5a03e4262870b05a225bc06b81151152284c4f480d90fad035e0d081a501f222d45268a8101ae1f5e82b8c6a8e1706840d280f90b720d6c36c872514c22d6c5a68b0b01b231e438286d118f9131636c85b106aa1d0434785b906b61c940d08197034a1454291851d033e1c2409187470e16045c3eb8ce514be13bc41a882709891c2e3a381a1034a03e40d38197034626c447d89e513ea034c14d831f09de131463c8829104a1c2c3c387e10fd2026c081419f8342068c4ea409f810216e41ad86d90e4a06840d1809f033e275608d81190dbe270a0cfc6d90b620d543a0868f034e068c434819f0fae045c47d844f088a27e431689f0833f067c3844965834e0684484824914c521a60d081a314ca045c4fd41238342068c09147d7834e0684484844f088a298c3168a5a8e1306840d181a512ca045c4b6419f8a3a14540cb819e8d9704d40a481008503069c0cb81a3034a27dc50d8a19120225a450b82c105921d1c15384f90492113c427886d10ae1b2c3828648813f1b642d8835501021d0434785b906b61c940d081a3013e0b3c16082c90e120a042beca19022a2a1a140c96f0d1e069c0cb81a30e920a9c27c86cd10c221a443687d710a2213c5b0819f16d604542c0857d02d624045058a13050208f431c86b913a92dae0d381a1121a287411e8a850c5e28da5b0c1a703422d5408a890d143a1114542862d14ed2d560d381a3120228742228a170c5a282a384c2d10b720d6c36c87250342068c59a88a914361c1c3848d2119aa2d462fa864c966b04542af8a8892df06840d181a512de04544b4419f8e920a9c27c8cef0d99027e0d381a1032e068c0d28a6112722d6c4fb898916b21d1c2af82a709f21b34434886b10a228745ab862d168a1604222883c810316e41ad86d90e4a069c0d08197034606941e88745165a2ca4530893916b627dc4c485830abe2cd41248245047a2d5c54c80810bb2176c3188b5916762d1427c801b089a01c441b819f0ec6052404f4b35834627dc2dc835b0db21c945ad855f060206845308583064e06944c481a712721d140cb8b35109e22543998b5116ae1a445ac85d71676113427b87ea96a3065c4278857034e287449c4b35834229842c181a51312069c49c8745032e0a8c1538a9916b217645ab844f0bba0da459d885509ee20f2598c0a30ec61f9a55fc0d305362afc0bd4b2d8342068c37086dd02492ca60d081a30db6048e0918a669643325c5fc83eb193d2c7e1d4899a963b16142704b11960a1d02587c59103211d5e2fd87568947128c252812a961b0ff41ec4b078bea08c40fc4b03872a114c40d40db82ce036a580c65b0bd61c023b6c76d03cd2bfe51c852321092bf61ec845107b52bee2f586570e361bfa57bc1ff07d633aa2e2c2171486102c31085c50c452bd61b990fc95df158c8598459070d2bb62fb8b5495d3126c8594adf892211b256ec5f307b52b16236903b0dcd2b0e238858707b12af61cf85e29577069c0d1806495730d840d08355034a03cc68680f4956f12fc8084ab58e0a1d6a559c27912f12ab62df85b909560e0a554c1a70342021a553c1a7034210c404340fd8342069405b80fc954b3214551c5d319252a863688686953b05540bb8d250f1d2a0e0d081a5006203d46324a73840a05ca538c3010e2929be0d381a5038200640168bbe94a31af431385de94970ac415481bc9487085c0d84a398a4611ba517c3a90725) (ReplayFast.packedGroup 6 0x1b3c091823d00e6199441280a114ba0f3c52b43698342035c431809f0e12052c43484f9034626c42aa81970bfe20f442a8a6312ca0da2365c78704da2042273c7350b7e16c41ad85b909be139c32f80b70dfe1b2c24245ff81ae068404f857514b605c6316816d81ae25940d08a63013e1c240a5886909f20a9c0d189b10aaa069c48488ad0102053450e812310aa2134180813921fe05c40b086650cce17fc3008a5d147e296439686048297218c0d080d7115a027c0d1882902da052c2b9857714be1ab41e848638342035c456808103460d6c2dc87450e8e2ef41e8886114cd05b60d080d7013e1c2427984f714ba295c1e785d712ca06845318829034e24242ee8a270032029409c816c879f06840d38909034626c42e185b9008a012c1e78a58905306840d3890903db113c2268a630bae295a0a5c09f0342068c06b89b10aaa069c4848709032e20f441585a7110a1ea4821826d0f0e052c53185d90bae289c52b8245054620920a5c09f0342068c06b89b10aaa069c484870901020d6c2e185b90c8a09240a586630e4e048c0b085ff0c02296430281ed14ba1cb451f829f184e209402283cf14ad1cb60d081a712121cb402280a5003206a4513472d8b8616e420c81a90702178a0f6c1a1034e24243358a3f0352289c00c82a3038d052e0d081a71212068c4d8835b0b7229c453387270cfa19fc52e8a3f053e20a206bc1a70346027c08b88fb01ae27e42278249034207b41e8814b0af2020416fc73105be2242387c35b0b7217c44c040d78342068c0f683d10e8a052c0d3809f022e23ec45285790e1202040d2814d0e62048c878888f112622542a98d27213e1c3c43485d90bae035c4e3470f834e068c47d8197054e13e4367883d0e1e111442789f1047a18c44eb41ed8296069c0d1809f022e23ec4528579010216fc1b081a1032e07b44fc862f0c5a189c0a689d713e2022c4318123047a01bc2228c2d186e1d1c39a8b05186a1b5c61888690d8e1b2465d41ed8346027c08b88a50e1202042df85b106c206841aa81a503da21a435786ad13ca03e40698c830e6a1cb20f6c1a70346045c47d844f04921d2c2bc8709032e13e40f681a306b616e42a989fd0e4a1bb4431c1a3114a0d6c2dc85530a9e27f44f986cb88ee1c9a0f6c83d02db21541b4414b834e068c04f811711f6229438481a106820c9c0b6816906460c7c1e889d713ca18bc35789f910d2113c00b84e8813f06840d1809f14c2052c5ab81ed07c30c9c19183d10c5e2b5a0f6c1a3013e27dc0d08a611196052c5ab814d1a160c042af81a5131207b45ac84f9054e0f840d389390102065c36583d10b061cc44498895107a213c222823d0f4b2d143188ad68d97069c49c81a114c2065c317862d15ae2d1411e8581088a1faa221c583088505c643186ce829b0d6c2dc83e88297069404f898903da2d6427c82a707c2068c4fb81a712720684530819706b616e4124844f098a342c3928727029a04d417c82fd0296053c5798aaf222e00640d48a98829b232c0d08a6103460c9c21283d0826b05c422782490fd60d340a681510272441409a8167020105c61248170898b092427c82a7060213140b8c17102de05ac1a68139220a1b2a262c3010abe113c12484f9054e1fac2d3816d02d209b409a814901c507b61f0809f119606944c481a313ee069c49c81a114c202042df8361032e0d6c2dc8867098a0a8c14d829f15322c2c57985d90d5e2d5c1e8844f0b061e9439386d70bba342c3478b3b0abe13dc0f647a5834a26240d189f7034229840cb86630d0219fc5a58d0b0ab213cc49343e1813e232c0d08a610102068c1ad85b90e8a1d1c5de83d11a161bb41f044c5813e27d443384c5034a26240d38939032e05cc3d289d5153200640e349d5813e27d443384c513a927d646581a114c2068c193831f07a21abc58548678346027c4fb81a114c20d6c2dc82f906022bcc4338d0a93ab06944c481a313ee069c49c8197069a209c2ee8b3a904f441409c84f7104913160d38939048a092454c85d916ad027e04081a70342065c0d1896f013e045417988b5121a13142cd85a30b3e13cc27784f709f229fc5408a6b150e0c5435683d10f4e1f5c4278245049228a42ed8a848faf068415185dd14511e9e2df836103422254443872f0d1e1b5c331867d104d1ab62df85b106c20d54356872d96221b5a18ac1a1116a068c18a831b149a15fe35783d0898b068404f8115034e243445a82f312de02040cb81a30afe28a400c824505461cb41e889d5150a1d2c22784c5062a29343578a870f4e02943b987a5011d1e9e15182450032052408287830f4e023a262c2a3048a00641a684c502721f5a4eac1a7034224340cb862d0c5e29dc0458a37088a13c418b8baf16611cb64b782a3034e068408a890d048a006417981970e8a0c6c262884f069a052444a8139014a1674398457f8342027c08a81a7121a22d44b78081032e068c1ad85b90e5a15fc19f829b054e0a7c5268a87148a1764542844f0d5e0f44386868f0d622a042bd872f112620f459a88678cfe1c9a386c1a1022a069c48682f30b7e0a945a08b351512198c38a870d11051abe2df85b106aa1abc5888b408aff027c08a81a1034615fc18b8315063628dc52683d1037218d4433886d86c20d541474867834222d435a85cc90c3)) (q (ReplayFast.packedGroup 6 0x69c1ad8365012a0864099848b992205e40068bcc82f3069c0d28242812b06840d1813f010205e45fc848b012a011c4e5448b82f22fe40d18047139d05e60d381a3006a018a04ac0730af20c641dc81a1034604fc0408c9f058a322404a8c2102f21e74417848b206a027e01d81a70342027a245c5530dbe14a204ac0810342068c09f82c519122fe403985790772327c037809503c61ed43d69019108a182c36f848b0bee32aa25ac1dd0359122e0d081a3027e32ac5d88361032e0d6c1b283550e06154c37f85290cae197c32d882d194620ec65387e9091612d423545ff810206840d1813f058a01cc1ad83650bfe2fe410c8047139917fe6448abb005e00d46108669192d15ce0d3835b0b721b6436f87251291109601c808687d3147c41d42c5810206840d1813f034e40e45fc800f010206840d1813f187d05b636885de829b1b442f0408f8bf224fa039c073011e0dc40a6408f8342068c09f8081011e05b41f48c89058a069c0d1903916410b160d081a3027e0204047816d0e6a329c03983e919121bb4212803303f208b416244258b720d6c39381a10b861054457842487d3327c1e7cc9706d71cd40ad8ca685bf00bc554841b013e2b22039c16d011e01cc0d081a3027e02042df83610e6a17c465386ff0cae1b5c32285e1039e0b162e88c8482db1c3c047414b82961b7c36e8a8a8297335c530408f8342068c09f80811956327c0478705194616c41aa814b058a29844568a350db605b453442c58b6206841aa86df0dba22d451b8a8b02db1d0431a864c829706840d1813f010232ac64f808f0e0a328c2d881a706aa05b436f86dd116a243454580d70e82052c53b416d8342068c09f80811956327c0478705194616c40d3835514c222b448486db01ae29a452d8741029718cc326408f8342068c09f8081195616e41ad872500e6023c5448a670dc20bcc54a816d02960b1464641719076147c64b414b8342069c0a5891082db06940d0897311720a6c1538a530d5e2a4a06bc21b034e068420d80d680e702040d081a3027e069c1ad85b900e61c94655816d05be2a2453389110dc22a54317862d02e2035c51e42df834216e41ad80730e4a02040d1813f195605b464f85b106aa1c14651836b14c222b436d82df14d10dae2d881a106aa1b7c36e88b515160b7e3a086270c9905b65318a850dbe2a3a039c70f00e6023c04081a1034604fc1ad85b9034a05b40b88971116e2a3c16f872686d3030461f4171834218b4458814d14f505b62f887350342068c09f85bf06c20d6c38186ff0cae1b5c65181710c5a29e43338273148101ce04780810342068c09f816d0e1e106c0d381a106d218bc0458c2106d624440398a3c86d7069c0d0835b0b721c9c1b58073112e05321b5c8ab1609035e04580d686d316e41ad81a1151e1c9c45b81a512e20b7e1b58a4704f702fc61f416d8e0643c420d80810342068c09f85bf06c2069c39a85f1194e1bfc32b8c8d0dae05b4610808b0c5e08d4642886d04f6293a0b6c1a1034604fc0408ca306c206841ad816d02e218bc51d866704e628ca0b8c36103420d6c546866704e6291a0b6c361034e06841ad8073121e199c1398906811f02040d081a3027e069c4d889bd114623d404789bf029a270c36f8cab21e218bc316816c813f086c042408f83460684040813f011e027c4e1416d9356022c4db80d780e6308204fc5b906b61c942f887270346068445181a512c20dac23b89ad1372031c61f408f8c8a06840d189bd136204fc0408c9f0b7e0d8438186df0c0232ac4d490f10e6a17c437f86570dae328c4e08667221e26b2040c1a70342068c040809f01ae046c08c88f5011e26fc124844f02da05c41e8831b05bd05c60b681a3013e035c08d81a70342046447a808f137e113c3a588a3032e0d6c2dc8171143a215441e85530a9e270c4dc87250e4e1bb423b41718346068445181a512c213bc27c89bb0d5a27020b6c1a3013e035c08c811b0342228c1ad85b902da0bd417789c3135a0dac393416d81ae027c08d81190342068c2bb83d10aea26dc31c89ab062e06944b088a30ae626ec35689c1054e069c47a808f137e052e2278249032e4102047c09f01ae046408d81a10346023c2bb857507a218b44db408f813e035c08d811902da052c0d081a3114605344e182f50aa61d1c0d388f5034a258404085bf06c2065c41e8835110a1ea43fa87150cc6023c4d9801b07360dd40b889c10bb21b5c0168bef0e6a43c20b8c6630342068c2df85b90cca12c44dc408f8342068c0d388f5034a25842eb85db1382269c00c8245011d05b60d081a50346258427b84f91366175c4e0414b81ae068404f811b0232068c451814d13860bd43a381a711ea06944b08081032e1674222844d136e26cc31686310bae0f444d589c1063608f41538bc081af027c04081a70342065c0d1835b0b721c2406b88ad13622424431814b10d20a9c0b6859d089e11145318a5b0c5a18c41f483d1146a048c192823d06022f020b6c09f0e12052c43484f9054e218c0d081a301ae26c42aa81a7121202040cb817107a215dc41e85a7112609b43c3816d0e620d0441286cb14ae00642ed8a2682e3218c04f8709029621a427c81a10346035c4d88555032e17fc2d3878704da20f443582a7034e2424456817114b60da4317814d146a) (q (ReplayFast.packedGroup 6 0x192204bc1a313ee01642fe8097155e185c30c8b5b167a157c180804b02ad025e0d189f700b217f40d0813f012e0bf4024861516b6157c0abc7190ed2055a17cc09505f206840d1813f00e632aa17cc059119631ca0b8c36106b60d941aa837106e605c216fcad915b613e416242d38006021a162c249089e0fc204ac1a1034604fc04a8c8c82ab13e456340958342068c09f8cab010202540aa800f187d055616680590342068c09f8bf9042e055213dc5ed033700d420183d882ab2fe40d381a103462ac44e58a2b00d6160c193855507ba100c64b90650cd211140cd40958342068c09f8cab059a020402c8097012a2fe4205848a812b06840d1813f012e025402c804913fe229436d89fd0c1e173204bc1fb034e068c0358bf9009a01244f7409580b206840d1813f06c20d6c1b283550b8e195432c8c8d10760b3428f8c97012a07ec04b86230cf206c204bc35506b60d841b2883b0b7e068c2dc840307fa2fe46488049095230fc24889f2812b06840d1813f059a329c2df85b1034a02541ed8b7d04ea09f463280f9085e137a04ac1a1034a000443a827504fa03cc63240818342068c09f8cab012a020404b8c8d034e06840d181a5059a242447688fb127a24942bc8555064e02fc17c8a9d01a621d204bc35b0342068c09f8cab034e025427381a505fe323416688ed11f60da449a40958342068c09f8cab034e0d6c0d2890111e224e44ac86dd12ae025417f836912a502560d281a711e2068c48081a1027e09ec494408186b616e40d081a3027e32ac0d384e70e4607ec0408bf9012a025c02786f50dc223ea04bc9330dc2252a04ac1a1034604fc61f81a709ce01641b0835b06ca0d543078095192e0ff464880970cee1964646883b059a124449a409786e2173204ac1a1034604fc1b0835b06ca0d5428f8af51075020602c835b0b721c8c0d081a3027e32ac1b081a706ca0d540358a4308060bfc33c8063192e000428f8485107501660d081a3027e069c1ad85b9010202540aa805903f601ac16981a1034604fc040815500b207ec0d38c9f058a3224031803506d6325a02cc05905be025a02cc05907ba0b141ad8365010206840d1813f193e055455d8035192e0f9464883890006025464485b106c2069c2dc83550776149c36c851f0e4a20ec27384a10e82328c1e787050b9a18cc4a74527810206840d1813f19560b7e16280810342068c09f8059193e05541ee8abb006a17fc64b4059812a02040d081a3027e069c0d28059126623bc4a3857311fa0b7c655405986b6025404081a1034604fc0d385b900b20b4e3928cab012e0b4c273c4e70dbe1b6c49e44e792761b844af42d389ce025c04081a1034604fc65585b906b61c9404a82c51912327c2d883550e820f3c16944e78b8616e41b8836d081d0f3e0d38655079d0b4e04a80810342068c09f82c51912327c0d382d3079f328c382807312750b4e1b0835b0b8616e41b283550b9a17cc64b840f0a3e20ec25086850d5a11fa04bc0810342068c09f8cab012a0b1464481a7127201ce1668c8c80b3025c0aa805900e61c3c16985f707b617dc04a81a7113602040d081a3027e0d841ad85b906ca0d5439a842f194e324c27390cb12aa1c9c25d86ff0cbe20ea169c70f058a06840d1813f0102327c1e78c8880e70b1404a81a1034604fc0408c8900e60b4c0d381a311f6327c0f287ad108a149c180860a8a4f069c0d188fb0aaa06944768579191a07943d98ae704be21d405f831f01a62a72169c0730af21b640aa8045012a02040d081a3027e16fc2d88361034e0d540d283190a5223a42aa82f302ae1e3c69287dd105a05dc169852701a211943878735194e138c14890b08a5301cc2bc86d902aa0d6c0228095010206840d1813f0b72180464b85f713021bb42aa82f302ae14a4416878e8ddb325c1b883190af21b641b081a703460d54376852910621d9c0bb80d101aa034c47f88f90d720a42376c1a703460d6c2dc855310c2240a300c1a1034604fc0408c9f058a17fe644836b86d61c3a16fc073063215e436c8155008a025404085bf0b620d840d383550aaa0bcc0ab878f1a4a20b40bb852701a2035406984650e1e1cd427182911259025e0aa8045012a02040d081a3027e01cc2df85b1034e06944758915123a23dc18c8579012e155417981570db21e3c692882d02ee149c06880d508ca246c387873509c5055604a80810342068c09f82c51912327c0d3835b0b8616e41b28bf9043207fc0aa84151642245a0aac1a1034604fc0408095058a0d941ad8219193e32245fc81ff034e245448e80970db223dc179855500e615e40d288eb06c20ee42fb852910621e640aa80bf0182244c48c86ef04e5025e0d3835b0b721c9465586df123d025604081a1034604fc64f809507ba025c64b85ff006a0b7c5fc8bcd07de0bec64845ff87ba17cc1ec42df806a00ec5fc80911841025e64f83e51922025c5e6800b187d02560d081a3027e020464f82c5191201cc0d385c30b7202540fd81ff17f201ac031802f006a308464b840f00e206b41df88011032073c1b0835b06ca0d5464285d3192617441cf8aab194e42cc25984d3091211ac41d4097834e069434680971549025604081a1034604fc1628c8900e6069c2e185b90bfe025464b84150cd20b7c61040958342068c09f8081058a) (ReplayFast.packedGroup 6 0x309c1398af2827f157c3a3814f034e24e40d2898903422984465804700b217f40cb81a3098a113c04589f51216215442b88510272213c09f829b153201cc2ee86af16760f4427b8583106d0dae0a781a7127206944c480590c2e186c5ab8b3d009615741b5879502b20eec05f8af287770d841ad827286d7069c49c844f049201642fe835d90a219220a7c04700b20d1417e814f06022abc5ad861716ae0d740d38939089e01642fe80a502722154324435d834e24e40d28017131109ae38c84491819066e0d181a7120227dc0238059048209244e7861702a5031e30a8b28813306840d1804700b22bec13580c7022e22b409283d10aee1d140d389090aaa1c2433181970cfa19fc52e8a3f09e6030414f8098818f011c135870900b22bec33185fd034e06840cb81a3114a23ec4d881250af20f443a2835d0cfa19fc4f989dd0a9e13cc14f80c701333184292852318a2125c2f6819b104642645f9878710560264082435d8342068c4d883270af2048c594855306ba1c42135c05915f6198c02385fd0342068c08c811b114604941e886e10aee0c6c13589c305ea1c4c1aec2e110f509ae0d081a50346258433e867f137226b40638c6082e306840d1804700b22bec454812507a226f418c896f0cc6065c1608b2d059e19f433f8a0f13c20a7c06390b5211209aa0a9c1a10346285c08a8a84827f006415180a5029e213a092c5b106aa1d0406bc5e90c99022e023808b16b1026e02381a10346049204ac5bf06c20d6c2dc80c1017e09cc2558af0811706840d1857c80e7011c0d081a31616292408b89e4808f016402380730116011c32f837301ad022e1b085bf00b2011c57d86d70342068c09f8ca701162fe41ad836506aa20ec1ae83bb18ca12fc04d8095192205c41b540958342068c09f8059008e17ac0458bf90336325c57d8ca3176216fc2dc81a506ea02542538b69132e2e1c53e8b49170a28341ef84f905e620fa04dc35506b606840d1813f06c20d9441d835d0776319465384bf0b7e01640238afb0dae17ac0458bf90336325c6518bb1034e16e40d283dd08162c2464884a70a26145c04a8013170e254453e8b49141a265c36486c706320bcc22088410136054a1ddc1a1034604fc0458bf900b2069c06883bb042e018a1ddc00115050da601a83d886bb16fc2d884df0342068c09f805901162fe40b8848a85f3193c2ef4171873e0d72045c1a1034604fc045804702e2170c2dc804508220db406b865f0cb6016457d8ca70b7e0be425590b285f3170c2dc83bb082105c60d081a3027e022c64b8059008e2bec1b482f90cbe196c6538171155a0eee1cf836b8b9e324a0b8c1a1034604fc0b84369994616fc2dc836d06e6324425383e7012a234217cc0d7008d0b7e39a8700811706840d1813f00b2011c57d85eb05be0f641e9800105f21c041b8863901150be62df85b106c2069c0d081a306b60d941aa81a50cbe196c646883b194e0be40798c6509c609f425f8b1b13ce012c49642f986aa0d6c1b083651076323465181a1034a09d414880f5096625e461f42df8342068c09f805907fa05c60088c9081af01642f586ff0e02027e2f589da812b125461f408b8bd6193c2e682ff0dd61872039c7351601011e0d081a3027e011c0458c84808f01640d081a3027e01cc64485b106aa011c3a0822d05fd022e02381a1034604fc2e88ca6808f01640d081a3027e01cc6448cab011608b46428047012a325c463842f154502560b8836106b60d941aa851f013e197441d40478342068c09f80731912022c1168231184201642f7835b0b72011c1b7864d0e46083c30f8631078e025204fc5ef0b9902566328c8506c2069c0d08355191a0a3413c892f164a01c452640478342068c09f80731912025464b808b0462308402c87e517f216c40d385c3192610f420f894d008e282a04ac059041e1b02045c1a1034604fc0398c8900b217bc10781f281031d0417f40738342068c09f80811956025402c85e900e60be40d081a3027e069c3948c8d059a2984374893900de21dc06b8c2110062d1421b83c3192d01ce0d081a3027e01cc56b40818342068c09f8cab02e201642f485b1034e0d540d2808b01021d0464682cd1212173435986b501f224dc49580d918c9022e04a81a1034604fc65580590b620d840d3835b06ca0d541b48741013e0b7c610808b086e0eec64b865d07d10b7e5d885fd06d61a9c64682cd0342065c0d181a5146a25ec4eb857900e2155456a862d05bd027e0d081a3027e027c1ddc1a1034604fc02c836b82e231ca04fc36103420d6c1b28355034a197435986b51076323407c851f059a319464b8ce5013e01bc610436980b20bfe2f482f98c9e18f2169c249089e40fc0ab41778c9e016204bc43715b902560d081a3027e32ac64682cd012e02540d081a3027e3234651821b100e097c1338c3e812f086c0d081a3027e32ac2d88361034e0d6c1b28355034a1ca43a086350c72025c6108c8d059a1d840b885cd0cba1acc35a883b103603e43f18c93097a319204bc1a1034604fc2d883550e8208d464281770c72025c31a85cc82ef1acc3fc8aa2812f069c0d082d2812b02040d081a3027e32ac02c85fd034a198c04a82f90b8e32341668a6113122d7404b83270b062d5c22781570c7a212c10d8d2502ee034c40f41578492)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5544f486af011503b636c85b106aa06840d18047013601ac4fb86dd07a21d0434788a901da18cc14081518d4e17320a7c1a300d627dc17a8747027e06844de8319034a25a4454804700b217f42df8361032e1c5c43d8885110e4234427829b054e0a7c4f4808b13c21abc1e885830e5e20f434784f30e161b5a09fc1a300d627dc0d089bd063206944b481a71202011c02c85fd032e16942d08449089e11143c881531416186430a809b13a203b438b8887109e0a8c15389c9026b176404540ed808e06840d186dd010718b41e8406b808e01642fe81a1010625bc08a813500d603b419f82c9062a022c27c813f01362cd40b08881040a053c05e8104829f011c04181150342069c486896f026a01ac076833f00b217f4164813f166a026c0b08885104e29ac4418851003228a42ed890b02a504fe023808312de045409a806b01da0c5404584f90342068c18d83d1062e28dc16381a7121a0bcc02c85fd032e18bc0a9844f027e181430d8a6d009615740a788550272202c41e80a107e6108431c8a76829f069c0d0890b121904fe227804904064274426864880d7069c0d0804701060454486805903461d2c3a381531512185430b8a6d00d6012c5d64135834e06840238083022a243411e8249146e054c31781a70342011c0418115121a09240a9805903460904302861914da012c30b809b21e2052c60b87e519be0b2c67940ed8342011c0418115116a0bcc4b7819703460d6c2dc80ed0b36167c27784f309f213dc5408a7f011629ac35687d707a2213c3d386d9165a19f439140ed8342011c0418115116a25bc02c85fd034603b414d82a7053e29340458a450d5e0f44080809b166a2cb40b08885026a15ec54086b102ee1c340a94135834e06840238083022a24340cb883d089e05dc0a9410180b216fc1ad85b9054a19fc580872281db069c0d080470106045448682f300b217f40cb81a30fce213c85a87bd10a2221c0768101026a1fac59a855d0f2218541698152826b011c04181150342069c48682f300b217f42cc864902a604d404d8717029618b431784f114ed04d60d381a1008e020c08a890d05e601642fe81a30c2e181402482068203065c04182f3216a03b43f388510ec6069c0d08047022a243402c85fd03460284024804b0c0a1e4430c815702a503b60d381a1008e020c08a890d05e601642fe81a30892113c3c881530c2a186404d8605009212da041c04700b20d840d381a1032e068c1aa81a5119629844c48939029e020c080808b0e9213e409f8afb024a0f441938583026a2d5c2f480ed168a18c456b864d047a01bc3f38abf0f8a01cc11181b3051d03b60cb8047034229840d38939034a2624080808b0e9213e4041814f0346016409f88cb15f604941e88327026a2d5c2c180ed0bfa1114038815104822abc30b809b0abe20f4442871882a31f9c3f5876302a2028209fc1a51312040404584f90e92020c0a781a71272068453088cb008e01640cb81a306b616e409f8b57098a04d45ad83270e460d2604f83d0827f0684530804703460f84080808b0e92020c076814f034e24e402c85fd032e068c09f884f0776221c5578049182201ac30a809b0abe1c6209fc1a51312040404584f90e9203b40a781a712720684530804700b217f40cb81a3048208f45578ad706d61864317809b167a0f442af87190892160c6064101810603b40a781a7127206944c4804700b217f40cb89f502022edc1698b570bb2175c54c802d00322f9a080c04713ea020c076814f034e24e40d289890342298446580590bfa065c0d18afb024a0f443a2817716ae092409a884f0b3e13cc4438b4b0e3219f45ad408381da053c0d38939034a26240d08a611196011c02c85fd032e068c1a4829b054e0a7c039808b15e61abc1e88583020219fc340809b1696157c27980c10e32020c4428049009620f45578791089e18645ab4101834a2624153808b053601cc1518a99068e232c02c85bf06b616e42ec84eb16ae1c8c09f809a81db06944c488cb00b216fc1ad85b90cc60f7c5ad872301da0a6c153807309d6022a076c05906b616e433183df16b61c8c2f581a51312232c2df80ed01822d2c81584aa81db069c49c83cf155e09040a781a51312011c0cb81010b46167c27c80ed01161bec4fa834c820301641ad85b90cc60f7c5ad87230bd6069c49c83cf155e06944c488cb008e16fc0d081a308f22cec080855d0ab21e445a583812056129a080c1a7127206944c483cf155e11e459d80490482053c0d08a61008e065c07688090f261bec00c8205153204042ee816901161d241a643df87d2022c3328b4b034a262415383df034e24e41e78aaf00920904331814f008e01642fe85bf0b7212c41c082071676209c3df43e9834e24e41e78aaf048204fc5ab8747029e06944c48047032e27d42ec85d715322cec151882706990f7e0d38939079e2abc120813f16ae01240d2898903462cf403583df011617642eb8a6f15310f7e0d3893908920f3c55780490482198c2df85b90cca2d2c2588375212d0f3e33181a712720dac04d83bb048a092454c8b570bb2022c33381a915e50eee1b5809b034e24e40d08a6100b204fc5ab8619167a112402583bb0ec6028403780710f490eee0d3893900b20dac04d813f16ae186459e804b034a26241b0835b0f2a) (ReplayFast.packedGroup 6 0x254224844f088a29645318a5b0c3218543188605024628d417e8717064a2b3a04ac04700d606840d183d1014215dc4d8855500961c2427c874900b217f42df85b106c2065c1ad85b906aa069441e888502c2048c39185eb16021c0432f809501c6034414884e319c902861ad85b90db21c8c594408b8342069c48481970bb6022a04dc01b089a026636585a680e701ac0d081a3136215540d389090096011c38484f90e9201642fe819700e6193c045c2c514c501ce023806b00b206842ce85fd00e619243278a6280e7068428e81a31362155445685fd06b616e442690ff02c2048c04f8722809701ac02380590bfa069c0d081970346069404581170aaa0464484896d115a299402585dd0bb2295c0f68a6312ca13dc3a5890b10aa209c41e829b0aee15fc039404b80d6011c04581170342046453288ad034a25b40d389090aaa01642fe81a3144e0064025866315f6049404c83d102462ca418087191102081424c8a5d0d0228fc05f8c608097011c035808b023206940d0811712da069c4848019048a299445680590bfa16fc1b081a30dae07b404d80a50092012c3028a590c36184c2e681230d4e1aac354865b0296339407c8c82813706840d389090b7e07b40d2896d003209142dc8773027208143fa88550932192452e8a630bae295c27b8646811701ac02380590116028438481a7034623ec4e38019048a0a8c2fe864f013627e2076c4dd07290286035804700b206840d1811b134e028432789be814306840d281a3008e01ac08d8961034e23d400c8245054601642fe809b9216215c22581c68117011c035809b00b217f404585dd01da069c0d1870911f627e405089ec81db01ac02380590bfa069c0d081a3034a046c47a8961137e26cc050c249089e242c27b801b10aa04e43ef80a500220e6a04dc1a1034621a408d89c08117068c04585d913f5022e03580470342068c08d85d9138101ae02381a7034601ac4fb89010116091412489c902a604d4035808b008e068c4fb81a7120209240a980a1048a272411e89d9068e06844de81a512d20d5427c809b0206034406987ed13d1026e035808b0336026c0d181a7120209044e78059008e27dc12481530c32280c2ad8449068a0d2c0d089bd0bfa065c3bf820521fe20d438b858101da282a080c16702de3fe408140a18346069c4808245139206944b4801b0bb62802045c1a1034601ac4de81a512d2069c48089f7008e028409f816700de01c44ec8a0b0c72053c1a182f105de273c4f08101011613e40a88103003206a44e44151834601ac09f81a1137a069c480806f13b201c4505863913ee011c1e8815502de0c64170877c829f06840d1804700d6028409f89bd034e240403789d900e2282c31c83d10e8a05540b7816713ee0c640d289690b7e0d840cb815102e2022c0a787e102e64234102872f02061a3c27986d70cfa283a0b8c4f9054e09da0a8c155034601ac0d089bd034e240409f804702de02844fb8319034a25a44548059032e006400d89c9140217740458749054e1f840b9908d213e05442f5873113b60f420aac1a300d606844de8047014227dc18c81a512d222a402c819706b616e40aa413f8142068c03589f7008e06844de8319034a25a44548059032e0d6c2dc813f02ab1b6416087230cc604941e8874502e2022c27c82a717ba05ca09fc1a300d606944b481a71202005c09f4151834a068c0358969139228042ee808b054e13e41ad85b90e46198c367413f814204fc0d1806b13ee06844de8319034e240402c85bf06c2065c051813902a2055404586d7029e0a9457d89e1177a0bbc1a641558346069c0358901027e06844de81a512d20d841aa84e901a2034c14889e882a3068c0d3806b120204fc051876f211a04e44fb81a1137a0c640d28969008e1a3c0a8808b09d2034c06a816b13d2284c39786b907a1054605081a300d627dc0d089bd063222a402c8197029e05541a682f105de273c4f0861102a204020aac1a300d622a4023805903421d141a48bbc829f06940d1806b12d222a414d829f13d227843578100814304fc0d1806b13ee011c0d089bd0632069c480814f0b32055405083d102ee081c051876f02f6423464c4207834a068c4b481a7002e24020bdc14f02aa068c03589f701360bd43a381a1137a0c640d2896900b217f42df8361032e1dc409c90ff069a1c4c15386630dae022a0bbc06b034606844de81a7120201c4505806f13b2011c05083d1029e055409f89f700b217f431884431736054a050c1a3034201ac4de81a712020284505817700de18e44ec417780d6068c0508a0b0136053c2ab8a0f0342011c2ad87910b3227dc17a8747027e26f418c81a512d2069c48088a9032e2afc4f486af01160a9c3f3834d0ec61e7c051817b002a006c06a8a0114260e3c47940a1834601ac04d814f0aae283c0d080470ab61e442cc89f705ea1d1c09f89bd063206944b481a7120222a40cb8071157e27a4357808b054e1f9c3b1880f0146028400a801b008a280447388f307720e2c2114155813606840d1806b137a069c48089f71152011c02c85b106aa1b6416886dd0e0e03b41e88a0b0e8201c42f4864d1862109466c414f834601ac4fb809b05ea1d1c09f81a1137a0c640d28969034e24044548047032e053c36e83d101da282c0388581157e)) (q (ReplayFast.packedGroup 6 0xf5c0dcc96707b5067e0a381fb00d106763a2900a833717a4190419784aa28ba0cac031042105ee1b68aee82ef0db41c34173865620320b8c36d12f905be15581be82c325dc1eb4157802e09fa035c45100d505561fe8ac282a708940e441518bda2c320a7c3ad15d1052e05b8d06827f17a417641398bd20c1a09ac5f70a5904962fb83628247196c82441198cb616ba08bc55f0fed02562fd8094820700e4583410180762a9a071c33b0329031e3468796814b140426140a3807a21f2050c2bb07d9027e2b78466813717ec66640238a1a008a04cc37120b1025602083d881170c4c2b587248107193c2f040738bf20b5a035c4530709016625090b2809b15342d4854a8097092c11c4049856609ca023c19d053e42d200dc217035900661268331037208e200bc1a1034601642fe804700d6005c08c811b00360f4402580190b3216742ba89b70092270c17a8717110621440d181a7034223d43168157137d01260d081a3008e006c1e8806b002e046c08c80591146027c1ad85b90091012e0d081a30232046c451835b0b721b640cf8049824a1c8a00cc1a10346011c00d83d1009601ac00b8119034a046c4b084f9034e23d43a480590bfa065c024833d062e26ac039801913861c5c442883d089e18bc4df401980b2012c3a4804700d6005c08c811b034206940d1896109f2012419e801b07a201cc04587c1058e0d040d388f50bfa065c00c883710a202544da804d01061812026c04d0405025600c85fd0342068c04a40738342068c451835b0b72154c2a8854f138626d44dc860f013e11dc39140498342068c023804b00d6005c08c81a50236258427c81a711ea1d2402c85fd0092215c039860505e2090404585a10aa615444e189b5012b185432489be8117221c2fe81a1032e068c2d387170032270a039c1a3034e068447a819700e6169c224844f136a18644df40738342068c04540498096011c0358017023206840d281a30236258415381a711ea1d2402c819700e61814024808b8aa615444e1861b1369012602381a3034201ac00b811b032e012c3a48119034e23d40d28961054e01cc30284f900b217f402489c30107185c16289be80e70bc4120884e8093012c023806b002e04640d081a50346046c4b082a709f2069c47a874900b217f40cb82f50e2e213c4428249048220f44df8605089218644da401b8096011c0358017023206840d281a30236258415384f9034e23d43a480590bfa065c37085770636006c4e1855305ea1c5c4428887107a213c224844f048226d44df86190c09006e00b831b00d615dc370804b008e04640d081a50346046c4b082a7034e23d43a48059032e006c2a889b50c2a186c4df860504920bc45e0401b80b2011c03580170232046c00c831b0aee1b8402581a1034a068c4b084f90e92065c3f4908d0d9900660d181a7034223d4224844f136a18544df401780961d24035804700b217f40d381a1032e068c38484f9054e01cc3318afb002e045c2aa8909115a04941e885770032006c226809b010620f41a28241110a1c6430286170245006603581a10346011c02c807315f6005c08b88ad024a0f442bb81a712121554331804b0e1213e43a481970032112441e886b012900660358047002e045c0d081a300b201cc57d88ad024a0f442bb81a7121215540258709054e13e43a485fd14b2006404186190c1a181417e8049101202fc51f83cd0b9a19ec52e40838342069c484819714c6259422780988033068452b81a7121213e43a480190116289a00bc04700d61c240d381a311f6005c04140958d22281a041c1a10346011c02c807315f6229409283d100d626c42bc81a711f6198c0258709054e13e43a485fd032e020c05089f9012a0d1412089cb0c32185c4f7826b024502560d181970e12069c47d81a1136215e405089f9064e038c2248095018e27ba050c249089e038a041c1a3008e01640398afb00d61c242a9854f0a2a048c4f9868313ba030c630407380d6011c03981170e12028c02c804700d601cc08b81a3034e23ec04189f9089e09240258709054e13e42fe80a102ce040c1ae87828147068c0d3801711f502860d381a311f6113c12480a3027221544854083834e068c035804700e6045c47d857900961c2415384f90e9201640d08197026a020c4e380a10b4e20f41368885027e272c12080a513de1854080812313a21b6c3f583d1064618bc4eb413f826a068c2fe8617024620cc0d489dc814b069c0d188fb04820134052801b0bb627b2080c1350bfa068c30c861513a21c5c09140a180d6011c03981170346069c47d804b0e120a9c3a480590342112422289ef13e218644e5862d04820f4419380a10129020e02c804700d6045c09a81a7034623ec2bc804b0e120a9c27c87490342065c0808449088a27bc4f88615024604fc36d8082827f045c0d181a711f6065c3848579026a040422489ef0c2a048c30c89d1003209142fe80950e2e05a44408205020504d60d185530aa2048c30a89ee8203006412280e38202169c13680a2812b069c0d188fb0bfa065c2d0844913de186430a89d10246213c443871680e706840d38909008e01640d1807312ca090411e8605146a186452c84490c5e0252039c06b0342068c4d88555034e242402580470e120a9c3a480590bfa065c03983d10142) (ReplayFast.packedGroup 6 0x9a62908269077905be11685f502dd15de32a8598847f01e423281b3047e15dc2bf80130002167c05a8c3f038d15fe2f9811308ca001400085cd00261674217857e8b3f001400081008b3b196c2e8859b800231740e34101885e17cc0e3881b0b9a0d541b285b10b7e040411c84e30d66190a2bbc5fd06ea154e2fd84ca858710bc2f981c71036173418385b10b7e2e0a11fc2c3002608fc05a85d11cfe13741088576847f08fc009847d001a356228bc3e50a4d0b0e11f80790026154c1f28499095e1a9440085d1091a1e2c573881910860044259881b0836166c28b8eab05863ab22cdc2110aa9154e009855308ca044c0268ea9000a166c7668523059e174476583c7087638c42ce848f1d9219542e685f50c6e015474d821f15ad1676562870505863b222cdc0131cc9166636886888b071bc450245538026001485c8574847f0344009823f08fa00346b0423f80f2034411f801307ca09e42e88553001a1a9424785830b3211f46b845998a3e0b341de4583800a42e443f8ed68aa70344009847b88fa1552161c0050c9a18a4319865502da1b4434a42bf88ca02ea023c27904c20b3c023423f80260344006847d1acd088623d855281b718cc35d404784f2098412e82bf0586098c0d781b1038207ec0db903d0c12182c11f871510f643fc3e1804701b608822c0c20d036115fe183881a877b098480887cf0966200c1de881a8a9f1954296c6d10d7510862fc81f880f3108400980790a5a11e4629855e8a5b0344006847d0a9d1086296801300f21084068847d0afb00346b4447d83ba0ea423e83048a5b044c0098079001a17446b482110a5a3b422bcc5250781065e0ee83a9196a065a045c6d103621a2404586868a9f2f842af8d9488fb02842f240798a9e004c05c807908fa15de0068d5a80f3004c05b8079001a11f46ac4079802617f40008375001a155c23e85551aba358416582790ba201e46b7850d1a9111f600282110ae611f22bac5d11d95153e002854e88fb11f42e64573945e18a45c84571887628ba2abc1cf0aad159e1668f188abf2d940e781af133206b22adc26712c515662fc90ca825f073c0974557837608b40974555800200440068d331abe2f1c2a9c5f506ad15461ab847b841a0c0212dc43b046a11ec3ba424b84e206c2097c1af035a1d7c0de81bb1496092c10c833104b60852077c0ef025d071e2f981c68a9f413423e84f28a971c0c2a5454d8bee40aa2a5c2630d1514b626e84d3017514a673180b71d7d149e24886a48a3b0b2c290896b0966206c20d8849138a40b228bc52105962124134c11d04d2097a28acf39016e3b72077c43b04621fe407787b880e7082c0394513860609ca03cc21f02ce40c403c87ae896f40dc304412f825e12da286c4d30ff113de24a8e9c89e710bc40d43cf879e0982278c521103a20144d244ef8256136421cc439103513b62a083d889d709e47b244e986261be2234c46906fd02960528210825f040c118843b025e1ee2273c167210d131623280d1098906e608081b88997000421781c707ae16e42e181a3034e40e420c44c5822602ea261c2cf1f4912de000843b02061fe4118808d065a2c3a1a3c001086e0d1a09bc1370f7112c636287290d750e961d284c907290b1626482c4837318fc21881b8895f148480144ad892611b224cc3e508850b7616e81f8892f0f7437e448b8196047223cce5b016e3a3223bce5d016a39ba1f4c3e91cb5119e25e8842889f3a3405c8e6c889b1c9c37c444b8c8a411a14cc41f132909a614c826884471f0c1114449859a079a222cecf016e39a2210c445084202dc72c4445822602e421044438a42417c220c48f1a051096165842383fe0792210ce67016a39e2203cded016e37821fcc59503210fce247899c87e30fc4008800f1d690fc670b80131bdd0f4624883d087db12442478ed287d302d473643e19bc202d46f143df892626721e8c48f1d3d0f3e08f878d0f9d0b0613382c0879b2e5c0e68a908777004c74243a7859601721cdcf991e4e0b2c7da438f8ba63b821c3c27904c10d1e1a383da87070b3c57f436b814e00921b1c0a700c50d7672f80b51ce10d3616581e4869739ac05a8e7c869339ec05a8e68868f040c118813701190d0e3e8887886830ebc1c1433f9b6a004c6b2433d86460092127c24f01e10c9e24784911d850c9619b819086470424086850d00510c8627e84a8863716a42d984e080cf018c033857121a90c6607890c10b7e1382153c58716cd029651781d3037606f405282a6862f13541ca431589660842183c3db07ae16142b18546860b0ea401543018346069c03142d3861a0c2c1698359061a0c2c058806285eb148483042f38a3e2ad2178c7050dcd0bbe807846a85db159c03442e1880e02ac03342d786721af2169c06908ba018a164c32901e1080e1fc8202858f01942768066858b0e9c1ca42c18596097a15dc7350ded0aae2c5818e854b120c1528486854f0e3c5a142a58ac212c214fc4c7074a0e5214dc22d06090a0639486bc84ff1f1c33842778a420b2c80e426d8a420f02135d02701b909563828ac484930e942658394848b15842b483d8848300d421483f907ad08962e78e4284230ea41ca4207895e16cc256420584c21ba413a87290d85080e200812a83db0b3c291901c839310bc51741c7885e))) (q (q (ReplayFast.packedGroup 6 0x9ec00880130b5e00042e982211bca031c2aa45af80023a642a88dea8b4b173c77645a18bea3cda2cfce0914863dfa2cdc0050c9a3a422a5ce8f1d160f945e7451795c23a4a275cbf51ab9131628f83e519d50d7673a80b51cc509561ae8255002631842e9855f1d290d7613d8255068f004c763426584f2132a12ac25504ca0b161ae80130537174c74242778bf60d1a132c27704ca0b3c54b42658026099413b8255000a173c14d8ea1058a1932132c013098a09dc0d98255002213ac24785cf04c913ae27582768537044c14d44eb82260a6c74f427784aa09dc275851700260b3c29186f108da28e424484bb1d26195417387b312621f2c43986e70e06100a28bc4eb04aa09dc0098e83000a173c5a88e9289d7174c12a427784aa09dc275848f0b0513ae29185d31d221bc456f427784aa09dc275848f03da099c2e98e8289d7004c74f4277859e0954291811309d6123c50281ed102e099c43982f10ba609dc74744eb84aa174c170c0131d21095613d80131d4e09ec0098255189a157a134c6a30d3a09a4130425584f60954170801309d63a24234852304f6001406b86551d8217342f98ebd095e0f94400847d05e913ae13d8e99064e160a265c87503ba2e0223ec48905cd100e32a86d10d090956009811304f6100c14d8ea70a4609ec00282cf1d823a242e88ec516a20c9c12a8ec288ef13ac77f44698ba23b1214dc5f500020a6a173cae70f020b9c12f444581b228e2173c54b0dcd0a6e2de829b045a0b9c0fc44038bfa004c13d8402880f09f455b42e786520b9a170c2cf05a23e2a13bc5ef000209dc10782e08807313413b8ec085fb17cc32641598a460b4451c8aff0eca205c0b4816b0f121ec4399811d03ca004444682fd208605621f8c1dd00350fb62f4862286430c6c19043e18ba2174c76243c79d120bb62e78e9284f711941e3425784f6100c10b82ed148502c612b80b086bb004c1ae43c78132004c00680e51ac10d7600680c71ac10d2632785e284d30d0c374410184fa12fc41040eda106408204cc26901da0dd408080990bf600040e3842f09960d541ad85b10b7e206c56e820f09c61b0405a86f305cd04061a480d104d203b4002800115c204021a4c35d0ba2004c1a4826886bb09a4009851706ba044c23b435d801a17621a4c0ed0b3509a6009826901da1744072834881bb03fc06e4269802609a41ae43bd87ce381a1aec0e50b490d2e78b80b51dd90c1629082cb1092268c80840e588fa08440ee80e506090d260068d6e863f151400b42e186aa0d6c17381f681db004c076426984d20ef2169c20f03590a1610b8284858b2d940e7862b029909a60028c730c9e09a2161c167023d09de2f785a082eb369428e8d9681db03b413b80050b9a1954006817505860b141d482110c9e0d72162c00d00220004699821714861edc1698272858700340ba80050b9a10ec3fc864f0d6618ea141c3e70d4909de076800d0bd205d6068807908fa35aa076c079000a00040088013001a05d42038445042e006c52187b70bae193413b80ed1ad209cc010864084ef11f46bc417585860f1c2eb80050b9a196c32a80110026003414180ed02ea10bc1ba82070226013403c8113059e148c13b800d002600441d48d330c9e085c2e08a4284ef004c1ba800107e2315c1f683570b5d05d600285cd0caa196c03c8c611db235c46f98ed50b42123c1628a431d4605d413182771d990b0e14180050bae173432a8113000a0004161859f001a004423e8d771afa34d4221864f042e0f7431042838022004c00680050bae173432d865500f20dd41a48469058a11f405a83e1040e3a040ba804d069505d60008b8d042e0b8413d840302ea01a2132c2cf0a4607b4502908704ca205c40e87890fa20474130831f05061f6437d81171589176623480c707d1175e006801300f217a42b98d6a8b3f003403c859e8b5f01545a5434b816a39dc61f834b0a3e1684247805521d239ba2d0c001041e216a2cfc47d1af516762908f748aa7099c0f645278b8206c223dc4311035096e2f98f70847f10ec4c6825b0bb60e4a097cd151c520d5c7d34093998a3cfc1ab8e0a80f3004c03c823f025e024c23d85178002310c0e3447b8226119423bc0050002073c0de842f10e20b0a049c01301250d7635485de812717f41ba855301260fa406884650b3d024e009809284d3157c0e7835b145a06ba049c26901a200142af81cf06aa0d840de8291085e17cc049881a84d32d940e781bd04ea08b410d835d179211da097c23f00f211ec2ce852704d217f400083750a2e04bc00085af016a16822d7c001187605ba234cd59016a356a134c5270bfa00041ba812f00f208fc2ce8521095e1fec3f783e510022064234848d00262b9c3c584990a4e031c002800d1ada00442ac8d711ac20b3c13445a78026396a293c079047e16741f2847b0b4e16bc29345b39dba02d478345af895e20044028ae70eba004c74289311d05169e03c823f0b3a0f9423d85a70a4f149c1f445a7800a01e411f859d07ca126425786a510021234248878b15ce3a140088269059e3a442ac8e9488f717f40008375002611ec09780d108fa16960068d5c8b4718cc40d447b802611ea2d0cc3f02dd11ee0ef80d108f50bbe25f82ef167d16762fe800106ea155c2bfc0131d150ef600083750aad) (ReplayFast.packedGroup 6 0x37c08a82ef0596174479a41159ed23e8c6e582790596132a06fc01108ca0344272811306ea17e40cb84bf04fa0bbc2358b27057a205484580df0236045459589e70ac2129c2d585050a8a2c5c360837911ae2c6a0cbce25020300cc2a840eb808e004c76b85d11d2103661b78a2f07520f2458a40a5808e0294008800d01b2123c0758101029a065c17785d105963d020cbcff71f5a05d63788440829b065c6ec85d11b3904061b784650cc24132075c523059e139c5028407103a1f4413082791c86382c53a8d9a81b3004c052804701b203ac76b84bf04fa20840e4839081d73fcc0808ff4814b03ac1cc80a481d7011c232866101d102962cd8fe2808f03440758199008e0294006887f0a420dd419f86d108ca074c0dd81bd029a072c13a828704a206dc08c871f0631029602381b30332196c0758061002200340e0836f20ee001c052825509323504019817484ab2f9c2af41c1818e2f6c2af4047833203ac009804710fe070413c8e888383196c29081b70e363b041f284af05ea20042448ae715f216620dbc403079a12241318bfe808f00340cc80eb036e011c1b7865b02420d1c24c844120321cdc83b8f3a808f09e41b7800d0cb604840238499088220743e8825d04c2098c16581c117ea3692023c279038209541f284af05ea1ff43fd8801091a422c3d1884515ce0984165804684ab0c147d541c186de41da0dbc00d002203ac0db8f671c02364424c81dd00363d920dbc279001a00440cc80eb04aa12642208815103a1e8c3e8825d04c2098c15e82cb036e38445218f9e836f04840018421043606dc0e081ae84ab388c6e481dd035a32d40fd89411f410666075826d001a06641408254833309b4006825501d60d0c00680130d1e06644cd83a91ad909b61a180eb002600341c380d905020f8c1368e9487c70a0442184b3042235c2136c279102e20743d890250fa2098415e8521095e09b2140c52105010e1e0758343001a0044290868f0932110440b881d0f6240943e88199070e38347c183f11b390e1e13c8261057a09b600680110786106c5178d4708d21f946ea4199888220743e882cf070e066206cc0131db2004429082cf01b20df413688010f162b9c40c811f088a098206cc0d903da0bd4410826307ca09e42cf4347963e36621a1c0eb0a421a3c1a181b3001a13ac16781990bae0d1a0ccc521059e123c2208443158a03640f6908710260de43a38667104206640b580d309f617541f143438a42004c1cc8ec705030a042448342873300441a3848f0932110440e87d10732098412e82cf04c63fac5218e268733034413c84770a963daa1a3c00d0022388c7f78dc9059e077465a81ad00363e840fd84c51fcd0d0e167834281d703ac647834686ff10b4277434781d60c1c1a38f61018e00346e1434784f20d1c165800d0996370a1a3cf9b0bf204840018011068d0c1e2fb837120f506fe381875a81d706fc07580131d9903ae1b885f30c9a17cc1bf842f145e03ac183848f07210c1e21781130be60c1c1cb881d07320b2c0068daa872f10bc236846b0a2212cc1cb8adc87331f441308279001a36721c8c00d1bad0c1e2328041118e1d5c183851107ba0e44236839913a6204a1bfcfef091e0dfc7b5800d09d50dfe2f9837f057a0b2c7d28041002207dc1068e2686ff09e468785f30022098471387cf048200d43f9901908da14441ec8add07ba1004219837f02560e6400686d30bca07746e641bf859e148c28b81bf0baf175c140c6d10caa0b3c2918a0503da205c40e826310e61f441e682610e0609d414086e48baf12241a141bf8b36175c0df8491091e3b220dfc2cf140a139c40b881d0f621f4413082750eea06fc2de8b5f1c91175e2eb848f1ee209e441084b3042200346e745d7859e2814273881d0fa2098413c8e3f087628bc2d7c00d1b25166e7ef848f03da099c75e45178a2e15561b882fc8a2f17cc2aa842f0a2e03ae075839310361adc35981bd0bb618ea28bc42f145e119408985f30a2e166c24785af04f2301a2d7c42f175620822cdc2cf140a139c40e87d104c209e40068d4a8aab155406381cf131a166c247800d1b91166e0f684e71caa099c7174555859e148c2aa859b064e28122cdc0d1102e207443987d104c209e423b82f11ecd15562a5848f0022003471183f11b91152e1678a0503da207413187d11486098413c80111c01145e01d8431060e11ea273c2cf0a46139a1a1c6550b32100c131870304be0d0c37344ed86e243d2275c0c71b99036629182cf140a20743e8826101b2421a234c00d126236aa0dcc03b03710f3632a8aa084af000412b43479f36154470e427b8bf21542030c01300c217c413d85cf04f60184002907b0ba63a4c62e855e84f709ec1a38e89018e00346b2434784f60d1c234435d8bee13b21a3c00521720182162c5d11fc1099677780b51e310186009806084ab031c5f7855e80c309542e980611d2a31842af425584f60d1c030c27b002601841628ea680c30954009800d00c209ec1ae85d30bb10186006801304f600041ba80610b8e099425e85d30bd217cc2ab854a84cb001482b8e99059a0992030c0d1001a004c13d8555059a09942e785d30a2e2a5c275859b04c601841f942659aca0f341328e888aab004c008827b0b5e1554009800d0ba63a0c0638d5e8aab)) (q (ReplayFast.packedGroup 6 0x641ad836503420654025424380960064171803706f5068601783a48033012c00c8195832a0e440d080b7000d068602583910732001a0cac04b06c20d54121401980962d940ca80010096068400c81af06c20d6c13980fd0cae196400b40fd800603f20d2c083043106860d081a501e61a4c0058c3a84870a4454f419586c20d540688291153e012a07ec0fd0b99012e0d281a704860d841ad836506aa012c838800b17a1012e02585d3189a002c5ed414187ba33aa07ec0030b620d6c2dc836518e617c410c83430705029618f8141002d012e025831f06de0b8c32f904a8103197c83b404b86aa03f4036804b06de16c41ad8365014a050401882190bd2173432e865f010102961b780172172005c1b085bf10fe1b5c0ca8cc5014a2f441c38caf196e085c0ad8cbe832b17440528beb0016317207ec36f01fa005c2f881950b9a0e9c32d8c250ba230d200bc5b106b616e41aa82e50a86005a0cac0fd06de07ec1ad83650002065401b8ab9043230a46128c2b183a17a42e882790b9a30d45be865b186d03f61b781fb06b60d9407e8141006e00c46148c251856307410c82790bd22df42e6865f186d0e9e0d381a10876021a171c5b106b616e41aa82e2828306840d1835b06aa02e40a08624874b41dc10c4195800216c42dc803103290e662d8835b0b720d5405a82e2872f0c7c2d885b90cbe06562a28194863f16c42dc854907050b8e171831e872316fc2d881a1034a0dbc002837301e603d414584de870f00245fe42618cb609821bfc17906fd0e0e00b835b06aa0b921bfc00d00262f1a1bdc1a7034208d404241958b7e16c40d0835b0b860d5400b819505c50de680c88030c950d762b484aa86af142407c434d8a0e1b5a1a3c5030a12120a1a1c031006a15220c7c33301ee063a19fc4510822104c2b7861e849f0cc412740af88c602ba18cc20903ab07540d6431584a62ce20b1c30d02c50b2615482c88627124c2a941e3896e078a182c36f042215cc05286a90b9903be01c80ef000d08be2b085890255037e11780de85fb0bf47be8f110a4a3db217ec2fd0a46147c78742fd8b3a3c62177c563078a1522173c0410bf607d215dc2b50d790a6614c8f571eb6124c743429985321a5c7464299892a12447bc428789ca138c27f839284b302141fc8088815f096405742818cb2121213dc64f0c421874189856b0e4509b632c84a1090509862f882ba84ab0b3c1734227844e42ca128c2751769090657e90e107b508ae06c8f34844f0e243a6848484430b3c7a041eb856a17920e9c73b0d79072e79980131d0507261ff8384838f123c27b41c1859a40720cec57b033906f61d2837e837700cc13d41b786e215320bdc17b0711039e1b980e682ab17b40aa4199807e0d720cbc5f3048105662e88e24829b0dbc7ff412f843e207a06fc22701e102960ee83a90bc9011e02380a5002200340a680df001a00440528047018e04bc0e781af035a098c0fd8115001a173c6d4412f83d617ec2e7812e81bf003400880a5008e037c0a6c14d02b2073c0de855f16ca09d45ea821b16c5056625e81cf196a08ac69f82991a61053606380a481bf0dc417e814d00c2029406384ed06e226bc0068047097a05640b383831b56037c6eb4159801a011c6aa80df1a99053603080a50022031c2768371001a07ac2fd864d029a123c0ac84e702422fbc1ab8d4682b32f0c1ab8d30829b2f9c1ab8d42814b011c2e980a50022004c0068093001a174c0a681dd0b9e366a0a6c1af035a098c0fd811501b3173c79f40a5808e004c2e980a501b23a2c74186f108cd0456165825f0f961ec41a640d986e20bf405280470ba6003406c8d8b1b32037e37883f281b30dc405280470ba6004c34784bd03ba26bc0d7826301b2123c2468f3d02b23e1a06cc99d03da20741d38f40814b011c2e9800d00260044049c09303ba3572049ccb51bc9011e068806108ca011c0498011001a037c1b7800715ca04540f5814d006a0364052414d977e157a08acbeb0abd037e00680130126031c6b240d9897e09f4410836f01b214745828dd281b312fc13e8821160a36aa052c27d097e0294247897905de0b2c6af40a59b4e14746e74093808e0344149809300260034052811501b212fc13e88210ba2053443f80de829b0dbc74a85f72195036600980d105263a4c1b7801304f2036475082cb160a044c2328055009a2c2c29185211fed036613c800d002601840cb837d06f603646b7411586de003400980110ab2045425f827d1042053208acdf101d700cc11040a581a20a4c23284e5014a045425f827d118a20845828ec6814b029476240df822611947a08055009a3dd416585211615029625f827d1042174413e80d10526119427284bf118a15647b54093808e0294075848f01be0044009800d0126066417782cb0ba23a0a0ccc48f033206dc40e87d1037609e43788f3e837709841658ea0836f123c220846b062a3742028c05100510666749819784f23a8416582610f9e40641cb411b806a071a049c48f00c217e40cb8093097e09f4235881d0fa2097413185d1036206bc10681dd1a6d024e0ef811b088220743e8819904c6097413c80930066382a0ccc1b1035e08340ee8d448237077c08d419786de1f6a097c5511a89046e7148033025d037e075848f014a011c0688293001a) (q (ReplayFast.packedGroup 6 0x86230802101610fb61c489df07d9158613e8f5c8abf1b0c35e831b081a16442acc5010255155e000816e8803173c7ae43c586fe174c00580611d0e12f400585d31d0a173c0048de5102e21cc3d88061000a000474980eb080242e47418e8b1d2a0b34350851f0dce2f3c0f381e5083a08ec84b42ef8ac6161c1e2854301720bba2a9c337066203ca2a8c5d31f1915362e9854b8ba23e8a2a2c4550c8513262e98ec2850f140428186bd01e60a1a260c279025d12fe264812a879b0f3425f8f69097a3dea25fc4bf09823d8a297cea70a5b002c6d7451d9e1a143e2e78f168143143c05080fb0b1604aa13fc27f04bd142629a812a82ef0ebc8598509004d05c61aa83f707f605dc0b888c68a2f17dc29d83d2814b0ff405285050711142e32e848681db148c0768a04874f1f5416883a689f70bec56583b1096a2fd40ee805f09ef00b4279c2b317f5095e277812785f60ec425a81dd024d00d601a8257000d05ce3f28173185d0d0e1f2834289df169c77044eb9cb60db40098ee084b300bc053825889cf07741d8831e864b025c3798102848f0e7c1234089810e0c9404444dd86e6197463944c580020e82238c0f901ee02d40c943a98b0e190a0d5c2a70355071e0e383a91f5110ae27f8459099e100c2b7812a881b16b42dd84e087af0fdc095414b89ba19740a5428189420a020aac15500760dec21584708727133417bc49f025503261678525078620043c58ae7023a032412f42e988560f5a123c395048e0e4a0a5c0b709e6052a154c03507fe0f62152c03508010a1607b840d0d7d07f63af82188383147c0e041a982ce1d620cec2cd052d01e61bf8013001a357403c85d11add01e603c819d01b70dcc85c4079802600346b880791aba06740fe837509c6085c32c83730ba617442e68d651ade134c04586d10a5a06a431385e080f3004c0068d5d033a07f41ba84e3042e35ac1b985d30ba235946b784d300f2197415284830b9a141c06d8b1283fb003400981fd1abe06746ae81b104c6174c2e88d651ade134c3fc8d4905d235820cec00d002606746af81fd86ea03ac271419d898a004c0068d5d00c20dd4271819d1ace06f61b88a54833b0dd4271800d002606746b585d30ba235946b78285037906761f28013001a35840308bc506ea138c2e985d11aca35bc1b7814d217235246b8821f059a147c1748bcf103e0aa43b082f703fa0672271c4e3002600440068d3289c7138c6b180091bd1138e007800b1a75132e2628db900163aca262c0130af912de2dd9094894f162c59b430389a6121c241881b1606161c2b089eb02550b2618182c889470824078832f067207e21fac50b0dad0d86126835f06a617e41b0406b84222b2c1fa8a2f09fa15a42c6806b025512661ff81a086fb17dc49f435988160bea174c2cd04be1f3481841bf8362188c13181be855333ac0f2837d05d1026e1a783590471014e154809b0d822614029448d80562fec8594485807a0b4e2f7820f05a607dc0fa81b10f6e093422244778a7612120c8c33b032111a639a85f10c79043e00f810e88cf0ce43a04463893e0e2222fd015157a0ae454d8aaa88a713fc09543ad875a42ca226cfcf059a3e320c8c59703211116181832b01e1110657388190f02097c236866b0dcd10b632790ec884311c40a881c50149101e24d812a880317cc1fcc3ff02c10fce229812a87c709f413c8d9a87a316342c78642879b3b8c77684bb1dcd0f262058388877f3bec0068d7e831f063c0c941c7838e3e442498e9687530f447ca43a78f6a1e3408e42e98ef21ed2172c3350d750a9e1ac835f04e5092607a80fb0a120b920a5d0e70296135417482490b0e0a9c581852f02550b7e32d85f105bd0e961d58384848f16341c28451048d0a9e24182a7090d0e8632c84a1002d0e661b784b503ba03943d58390872f0e14202824687230ea401443879e1e174479743838ba23c9200bc0170905089e229845f208d005e00b8226849f005c12740df802e037a120c017048108be00b822e8593005c16441bd802e06f21bfc0170abd05be00b816e8407005c101411b802e046a1bdc0170945085600b821486cb005c510417b802e05ea1b0c0170e8505de00b817682e7005c0b94171802e05c21adc01710b90d5600b897e82c3005c0b04053802e014a174c01705d10b6600b82d8848f005c12341f1802e07c20f4c01703d104a600b8128838b005c0e2412d802e04b2095c017025503c600b80f08687123c83040978076025a18fc1ad070a18642f1415580760552180c0f505cb0ab408842e387420c5a121c5eb20f5069e32f905a8347107c1df4179885e2b02099c78b0239012e28f83c08033134c55540178032069c0d19039048604cc00b83010002429c1cb905b063d00660bc801900950a46327861e84870dfc625800b02f22f62040c3730101068601d89a081fb17d4828404b80962f1a052c3fd0709012e0048bf2806f09d42598c328033002c0078bbe802f012c00c801706f6068407e4017802e16c42e1843d009600640d080fd014a42e4823836d0c9e155a00bc01906b60d541b78037002e00640d0836f06b616e41b28c73043207bc18f85f110fe1cd4226401780320dbc85c80168343197432d8016832b134c4cf4037a1720b9200cc019032a0c7c01b837b00950656121865f06e6) (ReplayFast.packedGroup 6 0x362c22dc7371006116a23fc0791b1e00246ff43bf843e0b2c40f8275090205943f8876c8607091c03d830306fe11fc1df45779c9600346a7447f8b72003423f452b8a56377c0048d50877f352c0068e3a860701ec1818577048e17441df45778606091c1bf84ee860701ec181456f8ba215ae7d9800d1b650c0e18182470a8f01e46d6800b1d490e566c6800d1e850c0e03d8303048e151c2e883948a8f002c00690a889b3174426c8dbf0022351226cc009001a3862181c2470605131e2638d45001e35ba263c009001637c2181c30300f610e603c837f1ebd0c0e03d8302879f3d740088e0a86070c0c18bc317072b01e46df43178016003475c430384fa0c5c181807906fe363a181c00d00160c0c0f78e7286070034004837f1bfd02ce0598302867f14942ff431782ce0c561678525079d03be26a843901dd07a632e84d308be07a41ca42e3841e05cc19f856a855b06bc18a81b083270dbc82b418f89a6117c2a740efa1ce0c5c05b84d505c6131c077818f055a064c088445f8cba134c1b785a30b990c0e22f807715561944181446b8e0a151a102c5250eee0b3c4008ae70f020812231c7cf0f6a039222dd0e708361dda072c2cd124501ee072836f00f6001a114c49b04510e7624d839c8727116c2bb408b8caa022a04ac09507090e0603c85ba8607126c1c9409f8ade027a143c3fb08c509ae2d5828681431564050412d8cba02e418140ef89aa0b8c263838109b21654231812c818b0dbc07740c3818a30cc23580c304d51896817808c8c473ee405b8ef28c43001458240e186e6038230ec5d11b51186e85c8f008c3312ac7db46178ba63afa30ac5d31d7915f685c8dca89d30db459743db8be2196c39a84e907b515161b6800688ff17446ab44698be21cd42a2846882470a2409142dd81be0b74078413585f604d456543db8e6a196c2f882df0df215943934241806641b20e4c5d11fa104d6244857c8253197c29d85f7000204d41ed824107f611fc09490b2838b07140e44499893217dc30a4281807e02d4829419386a2064a120c65f07ee15a41fe853b0502000412042818a760a043a882030b1f163c57642e98ba23e5a122c3ff05d2091230ac3ff19820da40e28384864b17dc1b883248c2717447f44325864a173201cc03904622392308c0b71241183e1b78c728c1b194421e460b9b06002c739460583ca175e5bf82f08b8b0db432645139596144c17d430587620c122c4c7030a220982117c4d7016e08ba22ec36d18e510d61f281a288330dcc2eb43998bd21712057c37f015d0e460e9843514a10e1e0c38084815f02bc78785d3048e3ca2182c02b020e0d72057cf0f08ba0e1c182841880f70774517839917220e4403d80ae88bb3c8c0068d86882315bc208415f8da218142a7402d97ea2b2c27981dd05f60ec427384fb02be101c22e802c83d3177435d405985ee0164599854f0b1207a2304c65d01f90ece1d986510bcd181635f8335174e0a3220cc5d31e51090632f8419082a128424d85f704822bb22acc5850ab1114e2c284528c033f0c7d3842f1fed17662e98ee88b37115431e45678596159a28bc5d31d4d063e0c780f48a270f7424483c120ba438a284caab158212cc20d86a0868f0d1c08544fd842e07421f6c20f07d9136626a80b706010ab6088810b055a12021e9c5f307a610a6214859a84930b3c12f4189816e13440c48248890302dc3ff43d584ce15ca04ac757038a02521cec49f098204ac1ec85d90002121a1a0c49b06810c0618080fa870302e41ea845907020e742848480898702dc12444078ad2101a1eac5630ad2120204fc09f0e4a0c3c0d8430b9d8e39d41678ea6854f3b0476387051d85094e1298f8b09863c72129c2a704a60b447df42a79e420b347964219854e0c2c10c42f78942196423f42eb83621edc2894253859e0b2c7d2420389fa0bda044c25310dd00ee01d84c102560f5410182eb0172022225fc12b07e7127c204439f89b212fa114c3d7093e145c1f9838481670e7c02c4089811202cc571835304510f5e1fd83d68bff0b443e9906b058517862178f8e8bb316142c683d285d300ec17445d78cb231ca2eac20f0361170e24982670eb516fe071855e8b7738b40058d508b731744727452b8022003469844c18a6214aa1cdc39b09820b441668f1e898341fc78d442f859a13020bcc00b1b75046e217811b02f228bc27145b19f12392c10f8f4284e309c407844ab873e21920aac03b07fa02940a88389120a0554255454787ca182a134c51f059a09a4166851f16461a7c3b2435789fa0d5a1aed0b306ba0e1224ec1ad035e120e0fd82630339068601d81a1012e10dc2b1869b011a06242a341598906174c0ac44839c16173c700422f8cba120c24383730c9a153c368849d0c4e08bc1d985de8b3f0dbc866459d803a03ca282c05f143d10d627f84e083a317a40e8414180c601940fd8140848b000481181c91982091428284350255131e1ce84c70729166e219812a80bb13c4167805c83330ffc0cc45999df602d47924597959a12b22c8c5210959158613c85608afb0f7417a452b8a5604aa2bdc6530bc103de00080f68aef104c20a8569159515ce166870504fd128e10584a284f717a413d43ed87da06c201ac371006911de32f84768ad717bc4c844618da21954342830f0aed))))) (q (q (q (ReplayFast.packedGroup 6 0x3af22f1c00b1b99175e2e985d7001617860048dea8baf34f40078d648b83002c6e2456d801e1702156c2ad061a15b43dd83888b83002c69f45bb803216e62e9849a80a3077402884b486570cac0ea45b1801636d20eac0f1042a07522d7c00b1b95168e70f800f1d7d126e1d78deb002638521d7c011001e3aba0fec1dd03fa12d2191c38921660ebc1eb422989ce08a2100c1dd096a2fd43af849b04020acc19144f783ba12d45fa83b105f62b2c28284f688ef42e423b453d9d7a003c70e44779c4a003c762422983ba12d41d8875f040200a210cc36d043242e47f0895b1fc9086685c8f2a819f003c025851f019e11b2094c129034b077425a8bf50ebe086413982b5010504a60ee84b50da21d7c2bd81a4811302e4044412582520e840924163801600246f941258cbe0494094822908ed050e83d8fcc81130a1c01f853d011208640b182eb02850ff6131808a82c317b41fe81608b1f004c753457f84a6143625a8ad117e913662f982da85ab0b540fa449b835a1d7c10080248893126c18b42db86e613620fac03d01be07d216ac03d04160b543a741f583f20b6c0fa443f8912160a1a1c48f036a147c1a185d31f7601ec0068db0843b147c2e9821d1f4201ec0068da6843b0d0c7cf807b001a3692025c51f059a097c14b87cf0f96200c3d8887300960f0c22486e7087e087484b4441842e143452141b5859a147c8718441103a1ecc3e881b5089114362f4850c8aef42e47ec45718a220a2a2b7c34907ea020a2b5d0b91fa9159e29083790e6d156e10a81ac83c7078c5644387846e0e1a1edc7350cb617c442f83db036114ee1318bf487f317dc1fc4537860a123227ec40b09f914ae06f86428a2715e442382488a1b193c2e041ab8412075c0d542c58ba60b1226ac5d10ba63fa2044c1b1035e0ab40448142891b07741d8848c89a7200c80c83c11446438a182c1dd060909de13b82a0836b06d485142db84120b6c07844cd8ba2174c7f842458a3e0b3424f419386ea064a0e2c2450389026600c8098897f17d457a44158ca21052255c51f0a25127e2eb9030816716dc059449ba06e2162210c2cd0841125e10f8448884716ac219842288eb107c4a24467812a053c1fb83d70982117621988c687a70ff423342dd8bf20b72052c3fd08ba02941c4849f08ea0f4a23ec43307ad109e1fa85e28453127c29d84270b1e08a223dcecb01ae3b22233c27b0711118620f877688bf1494810444b86da420220dc5f315e9078e20d844b03c50f9e85c8fbc87b30f9c7e441c5800233041ff81c507b10bc629282f08877053c25f44318a4a15e41ee819e885b125c1e0419f80020b443ea819f0239019e0058da080c7018c18680668813029c19e4131828a04c409e428b816e0a2a142c0b705091016204840308c21c921d2c373016e43d21cbc65d0172005c24d81330a1614d425f8203880a0e92099c4cf04060e5a065c801019604ca211c757118e14dc1eb43ab81962812101c3ab04050a2e26b850a850b197414584d70509108622087b2873b12241ea412587fa17b432f8125073a16b4114441188fa28121dec4930ab50556000815508410e8e327841103a1033610d80cc872b035c76841f78bf207da18bc2cd08450a7e0098de4847f004470241e9802237ea0e4c0111bed06e616780ec807715fc7aa4019807613543fc80188327181c1de403b8032143401d418f8a4a0b4457b418d8a4a0b44810414b80163a5201dc019018a006401d814b095615c42b5414b8ba2052c01d8019095615c41ca403b803212ac2b883170ba200642b884ab029600ec7ae800d1b3500ee00c84ab029600ec277413f827e119c216403b803215c4255803b0296063c4ae818d0b5e3d520c6c0190ae212ac21d844704fa159c59f881f0f9e1f2c10d8803027e064c0068d9d1b0206346cb41939e163d7c7ac8525053a15e20c7c0190ae212ac181418d87ca15e20a5c23f003100ee14f8019086206e423d83a3145e171c266803a81df086c20d86248167264c0c683330d85006608d80ef003202cc0c78e5681670064077837f0a5500660a580190165052e0e4819300f603bc0f4845f029600346e8445f81de063c78241c98326168c07785b08327168c4ae807b01de064c0c781c901d615ba208c4110c3d07a62e885a283931744300418f89a619740c7845f03d21aec0d7875f0daa09ca0c9c5a312ba03bc2bb81930cba07222d8cef90ba2052c7e845a381de0dfc7aa807b0b5d15de7d885e11fa515be00680111a7d14ae2e88e3e884f04a43a843a3884e0e8a26cc65d0b99120613a8b7c88b739b40098f0a84230844005800f1a7108466b080091bcd08166f280091ab90656743812d801e37fa077c95d01de134c10880ef0032197426983bf0a8e04b421c8195040910e603c860a877f01e46e0800b1d750e0e03c8d7500163982181c0791b3e002c74b42e980f2363c0058e8681df0c0c26a821106060ee407782e906de0c0c05b80070a5615dc429803300f2394471a845b1c8d0ba618183b901de01ec1bf836f060602dc003843909b2214c019848105d23c7c2d88f891f6a1fc468242e987060efc174448186de0c0c05b80070872136401988530ade003424083bf0c3912062e88d8888730dbc18180b7000e0e5421c847f10a600cc240800d1e16116c79944819b02) (ReplayFast.packedGroup 6 0xbcc70d8dc1018a06ac1f58e51015a02444a141f19f9e0bcc7e441c7848e174c0e38feb0956002c6e341c784ce124c2e982f3001e389a0bbc5d302ed06de0ba85d3036e3f1c03d84e2836f091c2e985a2836b3ebc03d8dac834b138c03d849a82ef0844007807b1c2505d6015814d81d6019a015c5bb0ba60064033802b0bfd0126167845e805712d40ee8bf50762082c024802a825337e47138e210a260f741f640d58b8e0402014c3b103ba12d417d85050051019e06a811b00cd035606a81290ba63a62094c0d500ce174c2eb82a502150356033811b00ce035401a85d3029a0f846f581290c69053603380d5006a06942e9806701aa00d42ff4143801e384a06ac0670236019c06a814d0ba6050c0ba83e11d823b0c75f8307064e3b1c2b9826317ea01e20bac0130287019c08d85d300ce050c75782a5034a18720a1c14d0ba603542e8806702ea0dc42f982a51f923f2c7e3814304ce124c2b98fce82eb05d4114863682eb174c2ff414d81aa019c0a6801902ea13641f04175836e006426c85d30ba2135426686291fd90536033814d00320a9426c861e829b019c00c85d30ba206cc26c81a502b200246e540d58ba6019c06a814d02363a9a0a6c0130ba6046c1528fae81ab019c2e9811b1d4e019c2e9811b034a17fa033c0d500ce3a6c2e98f9b00f6002c6d1412f86e6191a033c06701aa18e42e885d3025e3a5c7508e9906de006485c8e9d1d46110410e412f8c720ac42e985d100ce035409781c700263e4c7c48f951f223e5c7c6826706de0bcc85c8f98825f174c03380d50032042e0098f8c80cf03542e9860b0ba6035403382471d31019e06a80670c7213f42e9810b06da091c2e9854d1f3e3e847ce90b904ce124c1798fa48217091c7c540678ba6035431c80191d3218fc03340d5825e0354319836a81ab04bc06a85d10c72042c0a6817506de01ec0bb807921723ae20bbc07b06de004c2e8800b217236fa0bac5d3054e05dc1f08ec31d7e3abc2f8865b0e6a05d473a807903ba12d45fa801b042607c442f4177854e15fc29d81dd096a006c0fd8297057a0f6c009861e829b042c0a6807b061605dc1df84cb070201e428f849708423ada0bbc44100f60efc16684cb070201e4312800b0a3e127c6de414d8ba61104153814d1d863afc75783431d8d05360a6858e8217042c4ae80190ba605dc1f08ec31c5e3b1c26e82cd085e3b0424f85711cc505de00c85d30c22053629d84b503f60a5c009844c825f035431c814d025e091c1b684fd0ba605dc7db412f8ba600644ae82c51f6e04bc729414d81aa18e40a6824706da174c0da83e11d4e132475f8e2f217213f476382451d8106d61b685d30ba206d41f38219006209e427484f684f30db42be41b58ba609e418285d30b82197c24981b50bc509e67dc86510a5d053606a85d30c7200640a6895d04f20f84717812f840604bc21d427981aa18e431f85d3029a0064101843b04f204bc2e985d10b5d04be00c865d072e133c39d82530d8609d409742798016354a0a6c0191d4e18fc29640d58c72035413c831506d601ec0a684470c8a109a223cfb100c23f021b5c5d31d7a0aee0098fc483e3196c16482bb03e10c562e98019058a3edc7ef8ebd1f8a257426e849504ce3f8c2b98fdc84f303542e88639062a111c1b5836f0c8a09e42bb856b0ace16646478eb88b3319140a685d106de1fe485c84b31566166213cc36b062a19142e985ed1d663aec2b387f90c8212cc13c8b228bdb01ec0058dbd1b72370424981b48563290c00d8217056209cc18784410bd60a421b5c57f03ba2fd43af804906d515fe2e985ed0c31111e2e9831500321844223895d0afd184600c85d30c2218666b2800d1d5d184600c85ed8ba6163e00985b0862b0a9c185c07b0a8d0a9e2e9858e8217174c00c858e81ab18e427e836d0ba618e406a86190216091c0bbc5d3058a3f747ef8ebd1fb642e413384930ae63f8a085c5d3003218442f640d58c72192406a810b014e05dc1d8835c8217091c324837506da174c022810b07c23b0c7608ebf21723b1c166804b0a3e098c4458604821719241ba836d0ba61744022810b0cbe099c025857d0bc5042e2e985c081ab00bc308863f07e600642e98203029e10ec085864b07c218ac7318397099e3b1c153872104f20c2c73a805516a6262c06a83148c9700641b685d30ba21984133865303f606c43db8273061a01a41ee86650c9615f6005857c8ccb0064289800b1b960e5c6c246618ba6197e0058dc88ca7006414b82cd12ba192e2e985e28c930db42e985d10c92192c03d83e71f7219462558fbe8c97174c123852e8c93174c00c86111d4e13ec2964647816e3ffa322c099029919067398e6110a63aba1b1c02f06c50c1618284fa8c7f0dcc27d84b505f602dc83c463b80263eba31cc6310bad18de094861e8b1f163c7d745d7834a175a31ac0091ac9154600985508c6701ec313463180f6091c271462fa1723f5a316d0b91c3118ae00c80db07c10f661f583d88c53099c24a857288931c14224462780f2109e2138db68c4b004c0bc457b83ba1024100442780f2002c758406583ae15ec32984268043019401083848a4f17bc107864f0a4d187e2e885d31f9918762f08d648c17091c7cd4601902e200451245ff8016003c69e45ed8bda13ec6e145ed8016)) (q (ReplayFast.packedGroup 6 0x812092c499024906261198b6482fb03c44c7852a82ef35740078d3682af081c0ab4163918a227c06988b282af139414c83cd11b9051e0cb83ff06d20d04260413f839e020e04182af0add04e626c8e92826f073c0d7836d18e60c7c04182af0cea0fd2097ceeb0926396a095cf511e621f4c7844127930e2d1c0d8410b88c6147c26941038b9e3d3a04bc23102060c9421b8097034204da077c0191dc6173c26e8eec81af13bc771806b1ae6002c72d40cf819e0a946fa40cf801e396a023cf071dba011c799407788023d4a017c0a7005e14941688141028e04741d3878b03f6200421640678a4a0b443bb80ef0fa5012e25c84d705160624261817d16cd00ae025811b005601dc00983e0805701dc30f802b054a012a02cc1b7042a092c0ea402b8096046c015807707c10106167852310321042015c04b023616e4033802b00960d6c105835507f60fdc2fd8041174e128c02c408b8a461e3480c83ab023901de0258555005501662fd852b086610a41bd83ac8097022c1b7807700b2012c01586630ba211ea045c04b0c2a01de02c802b00ee290c10b808b0c1e17a433c8290811701dc0258059042e12d40158119148613f40cd81d1027211641db84b7046e0bfc39e83e080ef01dc1b7802b00b22e4c03d80190716012c2e88395034a14240b18d7080ef0164025802b0ba60f846f585e90b8a0eba02cc059011601ec313802b021604640258059011601dc10184a501ae15d2045c04b00b2185201bc6d10caa0db408c8b050e7a022c202854f0d7a098c244803680b3012c02c80cf1d6a05dc03d8078819f016408580cf009604fc03d812b00f2049a095c079003200ac0228eb30ba204ac75c812f1d7504fe02c810b019e012c2e98eaf027e03ac74c413f87ca00ac5d381df00f212d45fa81fb04c6067476381c71c5e056c10f81e31d89049e0758e9680b3091c08580cf009601641b6802b0ba63afc582802b1d8e06d41f040598056042c0258203029e01641f0410b82160e2c0d282470217042c02585d3075e37aa085c04b0056174c6f5814d0c69033e067830b0096145a067c04b0ba6091c753404b819e012c093863281af1954368873d073e1aea025c0cf06de00ac0858b93009605cc123813e8097033c1b7802b02162e4c03d801901ae011427e8a4304c6055c00983030996012c1df41578216035c27e830b019d042e06b80eb0056033c43f810a825721fc015410b819e01ec2e880d7024e04ac2a380450056004c18183bf021604be1fe804a825700642654127848e033a06bc631019f033c06b82c481bb0cc416b4059824e016206bc02b0caa033c06b85d302321b4439e86bd0d7609d414484b31dfa03747f18aeb0575037606b802b174e033c7db80eb1f36428c21787c91ca6422c0e380dd1b85049e267843a82332e9c10a855b0362075c138410b8016004c6df40cf8056033c32b80d70376416c08581190aa1042e2f8810a823300ac06786570be2035c5d381270ba604bc25a81dd17ea07ec109821504c61ce408a8297057a055c37c871d0cfe17941d983b508a604ac08c85390c26056c795412f8ba6033c009802b0cae416c2d84127819e174c31d8aeb0055042e38d82170521033e06b80eb019e174c0978127096a2fd40fd82630216004c7e7410b833a042a093c5d30b1e033e06b80eb01ae049c2e980d709fa04bc01581d3019e3e947ce81b50a95033e2f1837508c6406400580cf1b89074e32c83a11666128405c809f21661a14129868b0bba098c0d681fb00160a5c6d041b584061954368808b080a098c244837b21c609440e9412f81ae03ac0f580150ba63efc0978fb9095606d2097c5d31f1607ac00a8fbf01ae00ac0978e4d043e07c41d081b5802606d2097c1b703ba04ba0f8c4650172188c19f8f2083d7174c296412f825e10220e3c4b5042a085c017857b014e0e1a06bc0d70b7105b62f7816d0c9901ce32b905700062e9c0e3807305b905b600182d2827f083c2f4864f03a20e8c17185ad08b205b409f41438a7e0b62094c5f5174e0b5206bc12903d60db401585d31fba035c162412983d6019c2e981f10286003c2ea8263090a17bc1b6802b219604a20f8c1eb00ce0db40158b5109a907ae2e985fd005605342ff41c784120d840d641b783b22e820a6c1dd17ea0bec56583b10d020e4c2f340678ba608a42ff402b80ce03ac015838b034a091c015c14d005506ce18c82e70d821e6c22281b081230fdc2038322805716e4048802b08ca06ae0ee8bf5076207ac29b402b8056174c30e41778ba63b02048c02b0c2e019c2fa802b05b60f82015c02b0122019c056c5fb020100ae048811b0ba602b42e9849b00ce024401585d3036606ac007837102b204840bb8e27062637e20d5c5d3028500ae2e9802b0b4505e6062846682ef0d6c10583550bf607d421181db0daa0d9c1eb41758a621172062c371074a09da048c06701d602442e9853d00f615b2048c013029a174c04881a5048e174c056c00f1c4502460488067041e17bc2ea87b704e60c3c1484091836e124c2e8817500ce05dc0bc82070826071c1b7807b035604843168dbf018a02b472780910c5e0fac4a141c78ba6385430f83d911a204820bcc24706da174c2e8847682ef05dc13381b70926174c0ba81c7040e104c0f8807b02f201ec133849300ce) (ReplayFast.packedGroup 6 0x11e74883b90016096c0a38d988077003c74840379c123dfc0fd81ff06b63cf2013c5cf1f0900960ba80c50122025200fc0270076007c01b84fd1ede00947b88f6d008e3cdc02f8f46808f00dc0ef820d05d6016a01bc04700da01bc27e8f6d1e8e01ec7b085cf006e3dca037c02516663dbc205802680db139c0a68f6f004a06aa013c0271d15017e2e78f7300760db427e90b91ede017c1338e8a80bf3dd42b984931d15016e79b85a10a35011e6c9800b1d15009e0078e02804b009c7b9865d1e8e00947ba83731d16011c7b885cd0b420f542448acb0016364a023c5fd004a009c7b984a11666027c201402780320682012c0191ec2173c06d8f72803f091c7b0401d8da21afc19a854e80373ffc001c045002a0db41b980c70056000c0ec819b0f3606dc3c2802500b6017c1038299056a229c44e88d1117623842ae84f9017a0412001c36f0b920dc400d801f00da000c0718337020e1654023400380560dcc063806d034e0dbc00d8027079a139400f8257000a0db400188b302ce01bc46c807500e2230444c821106622314069889f021e007446681af035a13cc02d805f11ba04ec46983771e1501be036836f06e201bc21e8a0901560a52037c36f06e201b425b83730036009c27280c700560f34459801f04ae00142e580030b92161c2c988e303860ca446280d3021a227a036c01f046e029c00f81b900da0dbc00d8373018e00ac01383cd09ca011400a809d1181009e00f801b0006009c053806f010a060c0c8406f804e08dc00f4027803e0dcc063802b0036095c2e48101000a172c1b7800306e2069c013821106720cdc06e833101521b0c206831b0a0215642cf87010386163446588b511b6094c0b3841f015d011e2cd843c804f0dbc1b985c90036007c2e5802706520cbc35e86c30a020f4427040278056031c00d8257003e0d3c2e58047004e01bc2d5873f021a01fc0c280b280ff16a4015837106e600142e580030b9201fc86a80870a22070a043c02b034e0dcc1b88087040a0132043c8b5115222840b380c11cd901fe00280030b920ea40a2406f8056006c1b980c706da007c1b78047004e0a64368806f063601fc0ee8364808f0dcc1b68207008e1b44037c5cb05ca1afa023c37306da0dbc190402786da0dcc063802b0036095c00f8ba506e20dbc1b683730b92011c0138f52808f0dbc5ce837306de17241b88027897a2374206873d0c860f4421e401f80361724080802b06e6031c002836d0b960dbc0018059042a0754091815d0362026c1868157040e0a6414688bf119222f42df81e102763cc40238f388037071c05085c9010e006c0bf818b066e0cec0e88642803702841b9800506de074c00d802700560dcc06380a1010e1724080800506da172c1b7800300de03ec2ce80f304d606b400f84df00be016c2d48585027a12a407a82110c8503d61b9800506da172c00185c906e21c040e188cb11be23544678377073501be1a785c9049e190a00dc0270156028404383530b9204040158373018e00141b685cb06de000c1b884b7142a10f407d80f50b52161c2c98329003a007c25481630e02070c00d88cf1196237c207839b06ee2352013c02b06e6031c0508087034e00142e5836f000617241b8802701f60cc419a8329020e18f422a843d0b0e070c46188b500de226a083c5c90c85009e0508187020e13fc0134187942a00ac1b980c7034e00142e5836f000617241b8847309be16140c381c304220f420e1c701028a0bf20c3c8db116a01c444d4087800a029c0c381b901f6021c28180f28143000c05080a7070e057610a81d5038606c2050c0a102ba071e0ee855a82bb172c1b785c906e20a2439e86c30c8618f41e8860c8247085420b81d4814302840158373018e172408080050b96000c1b8809b0422075419c833701ba0a2436184db0246051417e86d1038d048e1b9800500060dc4026854302ba04ea050c5cb0b921cd4091821101421c02091c73506de17241b8820508d2190c16f8261087a0c241e8812303a908462e48101018e026c19540a1814208161b785c906e21cd423486430b0e10f2050c0c70b92040400285cb01361cd40ea86f901ba0a242a98565014202ac113829483a70cd40e980fb020e11ca0e9c33b066a03ca0e8c36f00060dc421e85b508ae1144163416386e6031c00285cb06de000c09880fb0d8613ac08683cd02c502761b9836f09ca0f3444c88c5047a027418e82230edd055e1b9836d06de055a0e3c37306da0a6410388de810f0dcc002836f0006021c07d858d09bd06461b985cb06de000c0538259010a06e40c8855e8153031c0e382390152093419e41c786e600142e5836f00060cc439e833701ba1b0c0a285011639070e18683628373000c1988333010906d62998f7a820b0a8c4048105068a070a0d3c1d100af074c0d384f71c8a015c71c41a786da42e40da4057834e390456584ab091238fc14080571c6638ac0dc8dda836b390c0da81c7048e38ea0fac0170cba173c26341f180560dfc0d341eb818e0a120d3c0191c7a069c11241e397ea120c25a41a7834e39141b9865d1c7238ac82b8e37001612740ee8d4a83a7352c0058e2a83a3071c71d41a786fe00ac71581a7002638ea0e3c0131c5506d62e78e3c834b0b2c11041a18b9e3d820cdc2b3056e06ba0cbc0150016))) (q (q (ReplayFast.packedGroup 6 0x1e243d883ff033d013e2e9837f00ae02dc0658e8500020fe40078dfc806f036c2e9837f01e63a1401b800b1b1900de1bf8057016a036c2e980f31e1202dc065801f009e00dc04e8aeb1ea102761bf80570ba602dc25580ca809f0dfc02b80b50ba63c242908e85016e032c00284930b22165c51882f5102e107c3da8789204a013c04e40f381b6174c1bf801f06fe174c079806100ae02d4785810b04ca001485c85cf069503ce2e9806106fe0b2c290873712b61bc43c68e87091611b206dc02b01ea036c1bf807100c203cc7b0895b1ea503d606d837f01e600ac744806700c200ac7a9807100020fe4811843f1ed503ce1bf8057016a03ca06dc37f00ae02d406d80f380563c3206dc37f01b600ac79a8e8901e60d6a06dc37f000200ac00f8f451e6a3a241698f6501b61f3c07a81b104c6097c12482bd03ee3daa07ac02b01e70834033c00f1c01013e290800101e61f540338431009e3772036c75d09e9015e02b802b00da0dfc770406d8056046402bc02b00ae01b4067c37f1db901b603680b90056033c1bf8eda819f01b4015846506fe11e409580f480db00ac036837f027901b602b80cf00de0dfc7728ee71dbe3bbc0858edc80af015c15f8145000201b42fa816f1dce0b6c2d2406d8ba6051202bc1450226015c2ab813a80af051402b80cf000205bc2e98ee480af051402b800100da05bc2ec406d82260514002800102de00ac76f83e9025201b4097826705e6173c0a390b90695051e015837f1ddd0516015855701ad04de2e9801e80af0004169805707320dfc01580cf003e3b7c76e8eef1bea118c085878d026e063423c413d8b4a035a067c02b019d043e38281ff0eaa0c5a067c10f06fe033a09dc5d3026f3b6c05c8ee6821f043c09e8061026e026409d413d821e046c77b413b802614a209bcef500323bca095cedf02470b2c286410f8b9e174c087837f1dce1364776411989de031c03c410f80c20dfc1c7410d87921012083c00f1c0904160078dfa81e70b44079811c81f705240ff83a681eb002c6b940f38f121e2c30040e5848e3d5a056c00b1b2901060098f56803b3d0c00e803b06263a1a00ec2cf003a3ccc0568789102e28e42aa84bb1eb9007639b9019147212cc25d8f5d0caa01043d984251bfe007408c40ad8a4602b46ff90211d0d017602e80e38236007a02ecf4300f6148c02e837904c61cdc799858108fd02fe00c807680eb046c03a403581ba02fc01a8f590b9e3d7407583071e6603d47af40bf81c6037400f80e51ebe173c7ae80bf057a40742c4827e817f037400f80e51ebe02fc2e78f5d0cc60f6a072c51f21c603cc40b881d02e61ec43e880e51e6503d61ea8e8681e73d6438285c31d0d03767a9807b01b9038e1338e8681bb00ac17440538592014a06dc803203212bc5128f52813f09ec47982f906920ae41a64033806608340f781b103761dec1318f6b04e6027c18683dd00d1034e1bf802b017d032e7a480611e8502fe02b80bf07e20ba205fc057017e031600780c180223a1a05fc057053e37fa05ecd8f050634da059c00b1d25015e04085eb127e015c01584fd035602be0cb81768157107c0d3409b8bfe178202bc36d048604da013c08d004e026c7a880a900323d141dc836d0b9e3d3c32e84b90516135c63984890a223d2c38280ab00ae107c1e187fb100220e43c0866d09621b8a055c0b706da3ffc114804a81370db404d40a981523a1204dc01901363d12054c00b001e363427d8dfc813b3d4404dc5cf21723d3a046c4a1013a1b6425f808d08362ccc1ee809b00560e840bd80b900aa0dfc00f8e851e623c2416885790a4a032c5a5409b96660f7420d808d013a1964250801900560e8485980b906fe007c215851d0a4a02a2046c4a105ee0e2404d808d00560dfc00f408d84da02e404e84a10cb20e2417b83dd0a2212fc04680a900560dfc0508f06815315e412a880081430f044018462811b09b405c802b011a0dfc784408d813a12fc13680b7017212841c483dd00560bdc36c85630a92162c28882ef098a15e440088050f161d741bf8f311dbe04ac168821b058602340f8409f9e8a144c786409d86fe00ac5758e95013a002c6ce409d89422b2a04dc3cb15e902560078e8c8123173c7bd408780163a32042cf391e223df41688e8d07ba0e147a4805508c62b4c14e878d00461f2c08e8989017e092203fc4b51b2901c60158f4480df001485c406b803208aa02fc0131ea5016e0ff86048077016c013c0271c12017c0374027807600dc78a80191ece0e5c013405f807618fc0368228807706ac6cc805f00763e1c7bc806d1e7a0a94043801e807701ac7bf836d00da3cf485c8f85010a3d9c08d815b003d00de035836d00e2007c08d82a500763d9c70480371ef2024403f8f86812301b479e8523074e0524748407180da3cf40388f7914621cdc7a6407180da3cf44ae8f8705a201c4400880515ce1d740f281fb0362098c1248f4c80e301b479e806b1efe25747c3818f1c120fcc74880191ece044c2308579034e0f7428c800b1b3101ae0358f6700da3cf40428f8707a6007c0388f79010f042c7a6407180d63d9c2f48070810b0db403fd0b9004d01ae0358d9909fa017a03ac4f1003d01c616d802680df00246cc406d9d22003c0758e0880bf0024704405b85c23d6a01dc03b1c12) (ReplayFast.packedGroup 6 0x740688037007600041e6804112f2002c1f14041800201041bf802b05d90006037800080830074015837f006a00141238d911d1203fc011802508ca034414983cd1ed2139413e89830336042201bc621000100d600080050046119400e80d1035613ec273808f04010006002824700560dfc0118465006a00dc00081ab1b21000601a8005004611940d5802308ca0014015837f0002007c0aa8037006a00ec0208025003a35746cb83df00fa0ef2000c01d004612f401b837f005600d401d8041004a302c4098839000201146ae83bd1b2d011602080050956008a000c041000a008c255803700820014015837f00460094000810b05a6362a01bc0410046007401b837f005600141238a10806b0014123802b06fe00d45088023003a00d40208037878a00da01ac041000a00ac1bf8023004a119400e80d1174e123405d8035003e042c0948d8a806b0074015837f000a03445d3848d006a02ba020c00500560dfc0118465003a03440208d9d17ea123413781aa80830dfc015814a806f007401184bd000a00ac1bf8001133a302c2378489003e14441c483ad08fa2b7201ac2a5000b00ac011806106fe001406e402f80f60ba2002c02300c20dfc0158e87004a007425e80c3005e0e2c011846506fe0094030801d01a2001413a85610c9a19543688391006d00be011806106fe00ac012846500760a6401a8194804b00ac027402380560dfc027802300920094227802f0b9e04e2017c95d1d2a007c0178525059e007402280eb1d061cdc036878d100621e4218811f023a1ba437387b302d205ac08b8ae70f1e2cfc444402f803a03446f280af005a0312012c04f0046002c0248041004a007c009800f12ba0174165802f011a00ec13382c10e6e01b414b87cb0f1a200c43c81fb0f6206c43db81e704e608ec18680531c1a03242928513083a425c3734053800210c402980691b3a029c1ee81a3034d00be00982e9032a3d7c064802f01550176009805d1e66018e075819480bb0074068805d005a02ba02ec01d01a203ac0168d8a808f064c3038f58804b0124012800105d202bc0468161024a022c81180471b2e36741ce8d8a804b0104009800f024600947998195041a06ca012c2a5004a37ea02bc2db01b1010605c8d810172116c05c8041003a0344016405381720004031404f86fe3a1400e80d1002602a47a14049803201241bf8f448093006400080491d12013c0b78e98809f006405c8e75059601b45698879039a35940068eaf01360234761895d054a3b1c1cc8ebd05e23b02024c37f009202e400c8f0d05962b4c00581dd1b21012605c8019003a004c02785571e1a3d4c046803b04ce014c7b4827d04ba1f3c075895d02f21e347008f6b0092007a029c019003a034432e90510bf600b40058d90809f00641bf8f3480831364287402386fe008c0158f4880470dfc0118041013200ac7b1404186fe00ac0728f6280470dfc0158e8d1e92008c02040378caa0074068815e80470dfc011801d01a22e9c24680ac80470014011837f00763df413380371e7206ac0758d950012381201bc19d001607ec03f4023a1720dfc048401d8056008c00e837f00ae02dc02084788047008c152837f003a015c05b802b020e11e2011c02b003a0dfc02b80b708f2003c70280eb06fe015c05b801d08f202d47a4801f001636540078e0506b23ddc28a80231efa013417e80850141008e1bf8057016e007423c800b1b2a003c70283591eee0dfc00e8057016e00140ad90b91ef5007600e824700560dfc030801d00ae008c79980b51e1601747af8e87037604b2011c37f00c2015c05b80cb016a3c2c00e806d00e900760278037004601841bf801d003e014c7998e83026a025e0058d8a80a7013c1bf801d003e00dc03080eb015e04d40ca401d813a013c011837f003a3a0c08280db06fe013c00e8023006e3a0c02b80b700c23ccc0aa800107f2408c7a081a50912173c2918313203a3cfc1fe803a803b025c06d837f009e015c01b85cf003a0d541fd835b0412082c2fd800100a6037c0be80f103f210a44c2832d06ae0eb2029c35b041205c42fd80b506a2066c029847101f210cc39584a7118d007600082d300c200147ac801d1eba04847af409780ae02dc04b405380a62f5a04ec04f06fe008c7988e85001e03ac6fe408b8bf60712027c5d301b500de06d85d30046036c1bf8057016a16cc0278f1706fe00dc00f8057016a00041698f1312ea39b4002808b0076124c13382f302420992045c00516a1013e2e780da806f0dfc02b80b500c23c2c2fd81011bee02dc00280090b9e360478b8b510355008e01b80db0ba601841bf8057016a008c78582a506fe015c05a80db0ba639b40078df68047013c2e9806106fe0004011808b013a0fe407681fb096a0ba2076c5f7000a045413390cb00750276045800f06fe37fc04e81fb022a099c1be803a813b0dfc25a80ae8117077c1bf80011d0e0fe46f2800904523572011c04f0e6e1e341658ad30de2174c030837f00ae02dc0458e871d2a0554291858314723a3c08f84890966059485990230046379407c81ff0901022e02785d300c20dfc0458f5f001e0a94706408b8e6e0b2c045404f8ba60dfc02b80b5016e032c7848e8502aa3d2c0278f510a460274244902301f637f204ec2d10a4611b407688171bfa)) (q (ReplayFast.packedGroup 6 0xdfc26c802b024a00d401182a5055a00ec016801900aa00e40198705008227f47448f0d02923802019c4d9006501061bf802b003205642e7800f1d2500e616682d11e1100ce0158032805b0dfc008802b00463a0c0098f330052025a008c02b008e0dfc02880010082257401d8035002200b402280390096016c087851107de0a2c027404b80a2011c008802d008a0dfc4ae8035008200ec6ff86291bc900b61bf80410076011c028801112ba00d40008023003208a4034804b003e01ac224815880230dfc00e80231c0e0044114802c802300741bf80108073011c02280010596038401c404586fe011201cc37f007101460298047004608a41bf80511e85014e023837f015d00460088f5880a30dfc02e404f86fe02fa019c37f003a00640198f64808f0dcc0364045804607a4799402d8012365a00ec01d008a00ac00c802d175101160228047000207ac20c813e808f00b401580470b9e003426e83cf07e2366a023c02b09ba1002022c02b003a137408140418cb203a4023402d86fe139c00c802d00563a2427e85fe805b174c0408399015d009e011802680030dfc000401d839e137420c8082802f43541888752800300ac00e80170002008c2f98056803b007402980170002173c016804f0be62bd416d8023003205647c081ff008200245be81fd07c500b62f985cf014a00b40098138805b173c045401d808a000200bc001002e0064744801900260a947a940178032380400c80508003000400c802b1d12002c0098d91005a3d4a000c0230002005c2e9801f1b16018c00d81a712ba00d401684b507e2007479981fb1e7600ec2358c0f0869018e01180170ba637ec00b80230ba6003c74140178ba6000400b806192ba00d40f18d8f0026357200bc95d006a173c00e803b000200b46cd865d09ba005c6ae839d1b2d000600e80010056008c02cc00b1d05000609b8059001600ac00a895d006a0b34231849d0b9e200c0008e6d015e0e5c74940018b9e00ac01a803b0046044c3bb85250af201541c683dd070a0e240578e930002176c0998e8f169e180c302405980560054174400192ba006427e84dd013e0002029c37f0056169c1bf802b1dc2023401d805900a6173c0778eed1dd2257432e8eef002e0e7472d40598056008c06740538032014c4ae8f0280a7014c2e880d70032008c7788a9f019a2d92029c01900463bc41b9861b1e060b340158ad3039e035a023c37f06e62c14015808d004600d40238f431e66078c17440478056007400c8079002608bc1e340338b9e3e0200ec37f00560234019801d008e00ac046805305d206540db805906a6050c02fc1e30069014e01580470ed600d40f18078809b00ac7a140478056008c023837f1d05011e015808d00460dfc0098f32803b0074023801d009a00ac046819500360ba2026c419003a008c03c8ba70af5011e11a8b64803b011c32c801d009a25740f880c70032017c011825300aa023421c865900fe023400c80530c31017e046838280a7023400c816712da03fc0098db4809b011c01580191d120064015808d00bd011e015808d0046011c0e58023011a031c18140478056023402381f1009a007c0638626809b0234026895d018e10e420f808d05960efc0d48382809b107c015808d009a0b2c27781a9009f257401a404d811a116a023c08d008e031c2a3404780560234019c3bb1e85008e0158007800e054c2fa822d0b7a008c0d882c903e5008e003822d1632054c10580f10312001a00ec5b705560182003c01d0252001a00ec007003a01cc01a401d81d6007402980ae803b001c0758033009e1b64026801f0046147c00e85cf079e05b432a90570826011c46a40538046013c012c4ab003d008e019809501d63812003c0070066008c7ab80eb047d001e003803b004603ac012803983923c2a012c0eb0bea013c00f852100c6123c22183dd010a06fc0c94023806606ac07580ae800f008c1b68006804700940608022804b003c011c03b003a013c00f8023004a004c6ff836d090a381c2e78e0b007200f685c80348073147c38285c31bf9009601d802309260074027801f041a028c01a803908ea069a011c0231d0e00340494023804600d4027801f095603f406a80ae80470db400e85f920f6173c0dd8e0a803b009401e803303be008c00e8e8c807b091c012401d83be091c009801c804b014c0128ba88067013c00f8019007a023c046806500663802032c08f007a00641b980091b220194014408f803200f45d44085809e007c106820f032500f601e85cf0bea0214045c2db1eb9021600885f5003203ac16d8158807b173c01e86091d2500f6304808d0076173c00c8373009e007c7a7826701ce00d4075852702b23e041f585131e2e001e01e8006800300040fa407f80020d1a03ec001026101ee000854480eb0004180406f8002142a00bc001002d01b60008ffe80d30004276401b8002006a032c001054101860008486800f0004003405d802237f2029ce0100a3003c744404f80021e82024c2a51c0900d601a8e9500263d7a022c001037901061af8064806f000449040359d2a0004007800b1c1a36742a283b100a10096000844a80470074011800d01c601ec05e84911ab9008e0008240803b065400082411e65001624983d4800300d4002824700560dfc012802308ca) (q (ReplayFast.packedGroup 5 0x3a12001c003048e0dfc038837f000300ac0028001005d00160008003175100060008003001200ec1238e891ec6099c249800b003e003428880051e1a07b401a85f7001e0aa4700400580020034288800b003e000c1238f63001200ec74480071e6a00fc0a88f65000a00d40cc8066801b0004005801f0006091c7b1800900763a242498267000e3cd425685c3203a204c40e8703057a0b3416588390fa200d4786866f13c617dc2a086990dfe196c7b4400b800200240018007048e3cd401d8e8904ce3d8c24981c1006a034c7b2815b002e3da2004c001000e000c0048e831d1a3a2408d887f003e042c01a4009801a000400182471ec600240058f6904d2007c1528066801700047b185550216007a004c00700063cd4575803501c6000400180071e6a142479c40038006174c003837f00b20dfc2e98003002a0ba400085d306fe000c04385d306fe002400f80190006173c1b6800b00223a4a006caeb006900261bf80030ba6173c059837f0006174c003805906e217cc326907b0012006c1e9800c80370dfc00185d300163a3a004c37f0ba600d401d80190006006c0008e8d0c5200240248f56803700ec01a8015001200146f282a505d10066001800b06fe0a6a006c37f000600542e982e88007174c003837f00063a0c6c5800d002600a4799400d8002174c0038f391d06004c00c8f3280070dfc2e98003015e00041bf85d3000635746ca80131b1e0db400690b9006a0a9400f851f006e069c20f89450b2e1224086803a80070dfc2e9800d00360dd40098003018a3792001c5d3000600f42e9801303ba1274742401b8ba60dfc006801b032a12d45fa8003217207ec1318035033a3d0a00dc0290ba6006c1bf8021018a0072010c00100323a3200dc37f001e007200cc01b00310076000801b0ba6379470280131bfe006617d83b115960074034856905f210542ef400d86fe173c2e98d9b0b9e174c749838b001a004c00c83b1003a07742f2401d80022b2c1d8850706ba2bac339803501d2009200cc61f00ed005e1b68011821600f2006c1b5000300ac000837f001a3d0c016895d00be0ba2006c02b06fe0eec1bf802b000200b4006806080030044015837f003a007c01680270002005c0a7802912ba00d4057849d0062080c21d81db03ae134429a8181022201f407c40178022008c1f9801700560dfc00e801f004e0004016814f0052080c21d895d09a200d423182cd093a200c0ed80b10222006407b80750b16062c037828e803300b41bf80110056069c00c802102820f7429281a31e19008e008801d0046010c03d401d811a007401182a50112023400e8287024e) (ReplayFast.packedGroup 0 0x60dfc00280010099001601580130002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33741 : (runProg 6 (evenMask 217) (s33741,get4 s33741 0) p33741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [15] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h50 h51 h57 h67 h74 h82 h89 h114 h116 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s33741 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z3666,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1116 u18 18),Z5152,(R Z1116 u18 18),(R Z1116 u18 18)⟩,⟨Z1959,Z6056,Z1959,Z1959⟩,⟨Z2749,Z6962,Z2749,Z2749⟩⟩,⟨⟨Z341,Z3876,Z341,Z341⟩,⟨Z1383,Z5298,Z1383,Z1383⟩,⟨Z2131,Z6288,Z2131,Z2131⟩,⟨Z2988,(R Z7201 u74 74),Z2988,Z2988⟩⟩,⟨⟨Z588,Z4763,Z588,Z588⟩,⟨(R u32 Z1535 32),Z5644,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2274 112),Z6568,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3157,Z7368,Z3157,Z3157⟩⟩,⟨⟨Z763,Z4993,Z763,Z763⟩,⟨Z1749,Z5834,Z1749,Z1749⟩,⟨(R u48 Z2410 48),Z6780,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3434,Z7625,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z186,Z3710,Z186,Z186⟩,⟨(R Z1172 u55 55),Z5190,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z1992,Z6110,Z1992,Z1992⟩,⟨(R Z2783 u114 114),Z7004,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z377,Z4104,Z377,Z377⟩,⟨(R u32 Z1426 32),Z5427,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2170,Z6332,Z2170,Z2170⟩,⟨Z3018,(R Z7236 u74 74),Z3018,Z3018⟩⟩,⟨⟨Z645,Z4812,Z645,Z645⟩,⟨(R u32 Z1579 32),Z5678,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2313,Z6678,Z2313,Z2313⟩,⟨Z3205,(R Z7435 u89 89),Z3205,Z3205⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5054,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1848,Z5865,Z1848,Z1848⟩,⟨(R u48 Z2462 48),Z6820,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3467,Z7657,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3764,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u32 Z1215 32),Z5239,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2035 48),(R Z6176 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u119 (R Z2838 u115 115) 119),Z7100,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z472,Z4400,Z472,Z472⟩,⟨Z1476,Z5498,Z1476,Z1476⟩,⟨Z2209,Z6432,Z2209,Z2209⟩,⟨(R Z3050 u115 115),(R Z7260 u74 74),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z668,Z4868,Z668,Z668⟩,⟨(R u32 Z1629 32),Z5724,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2341,Z6726,Z2341,Z2341⟩,⟨Z3260,Z7577,Z3260,Z3260⟩⟩,⟨⟨Z989,Z5070,Z989,Z989⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5956,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2484 112),Z6847,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3534,(R Z7705 u89 89),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z293,Z3858,Z293,Z293⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5263,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2074 112),(R Z6230 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2942 u89 89),(R Z7178 u74 74),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z539,Z4664,Z539,Z539⟩,⟨Z1512,Z5553,Z1512,Z1512⟩,⟨Z2237,Z6492,Z2237,Z2237⟩,⟨Z3121,Z7322,Z3121,Z3121⟩⟩,⟨⟨Z721,Z4904,Z721,Z721⟩,⟨(R u96 Z1653 96),Z5751,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2375 112),(R (R Z6753 u74 74) u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3333,Z7597,Z3333,Z3333⟩⟩,⟨⟨Z1044,Z5122,Z1044,Z1044⟩,⟨Z1927,Z6002,Z1927,Z1927⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R Z6901 u74 74),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,⟨Z3614,Z7774,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3675,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R u82 Z1122 82),Z5164,(R u82 Z1122 82),(R u82 Z1122 82)⟩,⟨Z1968,Z6072,Z1968,Z1968⟩,⟨(R (R Z2757 u50 50) u53 53),Z6968,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R Z349 u67 67),Z3880,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1405,Z5305,Z1405,Z1405⟩,⟨Z2136,Z6302,Z2136,Z2136⟩,⟨(R Z2996 u114 114),(R Z7218 u74 74),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z612 u74 74),Z4773,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1549 96),Z5652,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2281 112),Z6584,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3166,(R Z7412 u89 89),Z3166,Z3166⟩⟩,⟨⟨Z768,Z5007,Z768,Z768⟩,⟨(R (R Z1763 u66 66) u114 114),Z5844,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2430 112),Z6791,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3445,(R Z7633 u89 89),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3724,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u119 Z1181 119),Z5203,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u119 Z2006 119),Z6122,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 Z2816 119),Z7014,(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨Z391,Z4172,Z391,Z391⟩,⟨(R u96 Z1440 96),Z5445,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2184 u74 74),Z6344,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3028,(R (R Z7240 u74 74) u89 89),Z3028,Z3028⟩⟩,⟨⟨Z651,Z4833,Z651,Z651⟩,⟨(R u96 Z1599 96),Z5692,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2319,Z6688,Z2319,Z2319⟩,⟨Z3211,Z7453,Z3211,Z3211⟩⟩,⟨⟨(R u82 Z920 82),Z5058,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u116 Z1854 116),Z5871,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u112 Z2472 112),Z6827,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3514,Z7670,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z261,Z3823,Z261,Z261⟩,⟨(R u32 Z1221 32),Z5247,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2045 48),(R (R Z6192 u74 74) u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2864 u55 55),Z7110,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R u2 Z476 2),Z4528,(R u2 Z476 2),(R u2 Z476 2)⟩,⟨Z1482,Z5505,Z1482,Z1482⟩,⟨Z2223,Z6448,Z2223,Z2223⟩,⟨Z3056,(R Z7269 u74 74),Z3056,Z3056⟩⟩,⟨⟨Z676,Z4874,Z676,Z676⟩,⟨(R u32 Z1638 32),Z5732,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2345,(R Z6731 u74 74),Z2345,Z2345⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7581 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u82 Z1016 82),Z5083,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1901,(R Z5964 u74 74),Z1901,Z1901⟩,⟨(R u113 Z2516 113),Z6853,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3555,Z7736,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3862,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R Z1329 u18 18),Z5267,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6244,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2962,(R Z7183 u74 74),Z2962,Z2962⟩⟩,⟨⟨Z545,Z4733,Z545,Z545⟩,⟨Z1516,Z5583,Z1516,Z1516⟩,⟨Z2241,(R Z6504 u89 89),Z2241,Z2241⟩,⟨(R (R Z3131 u53 53) u57 57),Z7327,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z736,Z4916,Z736,Z736⟩,⟨(R u96 Z1657 96),Z5796,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2385 112),(R Z6757 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3341,Z7603,Z3341,Z3341⟩⟩,⟨⟨Z1070,Z5133,Z1070,Z1070⟩,⟨Z1932,Z6020,Z1932,Z1932⟩,⟨(R u119 (R u113 Z2708 113) 119),(R Z6907 u74 74),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,⟨Z3618,Z7789,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z3688,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨Z1131,Z5177,Z1131,Z1131⟩,⟨Z1972,Z6090,Z1972,Z1972⟩,⟨Z2769,Z6973,Z2769,Z2769⟩⟩,⟨⟨Z354,Z3884,Z354,Z354⟩,⟨(R Z1409 u89 89),Z5309,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2145,Z6310,Z2145,Z2145⟩,⟨(R u51 Z3004 51),(R Z7224 u74 74),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R Z617 u74 74),Z4782,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1559 96),Z5661,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2295,Z6600,Z2295,Z2295⟩,⟨Z3179,Z7416,Z3179,Z3179⟩⟩,⟨⟨Z773,Z5026,Z773,Z773⟩,⟨(R Z1812 u115 115),Z5851,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2434 112),Z6809,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3452,Z7645,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3741,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u119 Z1190 119),Z5221,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z2016,Z6158,Z2016,Z2016⟩,⟨(R u119 Z2823 119),(R Z7045 u74 74),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z404,Z4224,Z404,Z404⟩,⟨(R u96 Z1450 96),Z5463,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2188 u74 74),(R Z6408 u89 89),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3035,(R Z7249 u74 74),Z3035,Z3035⟩⟩,⟨⟨Z657,Z4848,Z657,Z657⟩,⟨(R u96 Z1603 96),Z5700,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2332,Z6713,Z2332,Z2332⟩,⟨(R Z3235 u55 55),(R Z7567 u89 89),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z5062,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨(R u116 Z1860 116),Z5895,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u112 Z2476 112),(R Z6834 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3521,(R Z7689 u89 89),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z276,Z3829,Z276,Z276⟩,⟨(R u96 Z1236 96),Z5255,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2058 112),(R Z6202 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u119 (R u116 Z2872 116) 119),Z7136,(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨Z512,Z4596,Z512,Z512⟩,⟨Z1486,Z5529,Z1486,Z1486⟩,⟨Z2228,Z6460,Z2228,Z2228⟩,⟨(R u116 Z3080 116),(R Z7276 u74 74),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z680,Z4883,Z680,Z680⟩,⟨(R u96 Z1644 96),Z5740,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2350 48),Z6738,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7587 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u116 Z1024 116),Z5100,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1911,Z5978,Z1911,Z1911⟩,⟨(R u51 (R u49 Z2590 49) 51),Z6861,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3561,Z7746,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z309,Z3868,Z309,Z309⟩,⟨(R u82 Z1351 82),Z5282,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2110,Z6256,Z2110,Z2110⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7191 u74 74) u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z554,Z4746,Z554,Z554⟩,⟨(R u32 Z1521 32),Z5601,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2254 48),(R Z6528 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3144,Z7334,Z3144,Z3144⟩⟩,⟨⟨Z740,Z4933,Z740,Z740⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5808,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2389 112),(R Z6763 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3393,Z7609,Z3393,Z3393⟩⟩,⟨⟨Z1082,Z5140,Z1082,Z1082⟩,⟨Z1946,Z6028,Z1946,Z1946⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z6915 u74 74),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,⟨Z3635,Z7796,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3703,Z158,Z158⟩,⟨Z1145,Z5184,Z1145,Z1145⟩,⟨Z1976,Z6100,Z1976,Z1976⟩,⟨Z2776,Z6999,Z2776,Z2776⟩⟩,⟨⟨Z366,Z4028,Z366,Z366⟩,⟨(R u32 Z1414 32),Z5368,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2162,Z6320,Z2162,Z2162⟩,⟨(R u51 Z3008 51),(R Z7229 u74 74),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z628,Z4806,Z628,Z628⟩,⟨(R u32 Z1575 32),Z5671,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2308,Z6628,Z2308,Z2308⟩,⟨Z3184,Z7422,Z3184,Z3184⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5045,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1818,Z5860,Z1818,Z1818⟩,⟨(R u48 Z2456 48),Z6815,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3458,Z7651,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3760,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1195,Z5231,Z1195,Z1195⟩,⟨(R u119 Z2020 119),Z6168,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u119 Z2833 119),(R Z7096 u89 89),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R u65 Z450 65),Z4248,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1457 96),Z5478,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2199,Z6420,Z2199,Z2199⟩,⟨Z3044,(R Z7255 u74 74),Z3044,Z3044⟩⟩,⟨⟨Z663,Z4854,Z663,Z663⟩,⟨(R u96 Z1607 96),Z5707,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2337,(R Z6720 u89 89),Z2337,Z2337⟩,⟨(R u119 Z3252 119),Z7571,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z967,Z5066,Z967,Z967⟩,⟨Z1871,Z5946,Z1871,Z1871⟩,⟨(R u112 Z2480 112),Z6841,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3527,(R Z7698 u89 89),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z283,Z3842,Z283,Z283⟩,⟨(R u96 Z1247 96),Z5259,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2067 112),(R Z6216 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2927 113),(R Z7173 u74 74),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z531,Z4628,Z531,Z531⟩,⟨Z1502,Z5538,Z1502,Z1502⟩,⟨Z2232,Z6482,Z2232,Z2232⟩,⟨Z3105,(R Z7291 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z697,Z4897,Z697,Z697⟩,⟨(R u96 Z1649 96),Z5744,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2361 48),(R Z6748 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3324,Z7592,Z3324,Z3324⟩⟩,⟨⟨(R u82 Z1029 82),Z5110,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1922,Z5990,Z1922,Z1922⟩,⟨(R u116 Z2672 116),Z6883,(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3578,Z7766,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3872,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1374,Z5289,Z1374,Z1374⟩,⟨Z2119,Z6274,Z2119,Z2119⟩,⟨Z2979,(R Z7195 u74 74),Z2979,Z2979⟩⟩,⟨⟨(R Z563 u67 67),Z4756,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1531 32),Z5624,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2261 48),Z6544,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3153,Z7354,Z3153,Z3153⟩⟩,⟨⟨Z748,Z4965,Z748,Z748⟩,⟨(R u2 Z1725 2),Z5813,(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u48 Z2405 48),Z6772,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3399,Z7615,Z3399,Z3399⟩⟩,⟨⟨(R Z1094 u81 81),Z5144,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1954,Z6042,Z1954,Z1954⟩,⟨(R u113 Z2725 113),Z6937,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3668,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1119,Z5160,Z1119,Z1119⟩,⟨Z1960,Z6062,Z1960,Z1960⟩,⟨Z2750,Z6963,Z2750,Z2750⟩⟩,⟨⟨Z342,Z3877,Z342,Z342⟩,⟨Z1385,Z5301,Z1385,Z1385⟩,⟨Z2133,Z6290,Z2133,Z2133⟩,⟨Z2991,(R Z7215 u74 74),Z2991,Z2991⟩⟩,⟨⟨Z590,Z4766,Z590,Z590⟩,⟨(R u96 Z1546 96),Z5645,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2275 112),Z6572,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3158,Z7369,Z3158,Z3158⟩⟩,⟨⟨Z764,Z4996,Z764,Z764⟩,⟨(R Z1759 u114 114),Z5837,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2411 48),Z6783,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3436,Z7626,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z187,Z3715,Z187,Z187⟩,⟨(R Z1173 u55 55),Z5191,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1999,Z6112,Z1999,Z1999⟩,⟨(R Z2785 u114 114),Z7006,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z378,Z4124,Z378,Z378⟩,⟨(R u32 Z1430 32),Z5429,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2176,Z6338,Z2176,Z2176⟩,⟨(R u51 Z3019 51),(R Z7237 u74 74),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z647,Z4817,Z647,Z647⟩,⟨(R u32 Z1580 32),Z5679,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2314,Z6680,Z2314,Z2314⟩,⟨Z3207,Z7445,Z3207,Z3207⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5055,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u116 Z1850 116),Z5866,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u48 Z2466 48),Z6821,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3500,Z7658,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z244,Z3787,Z244,Z244⟩,⟨(R u32 Z1216 32),Z5240,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2038 48),(R Z6182 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u119 (R Z2839 u115 115) 119),Z7105,(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨(R u2 Z473 2),Z4404,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨Z1478,Z5499,Z1478,Z1478⟩,⟨Z2210,Z6440,Z2210,Z2210⟩,⟨(R Z3051 u115 115),(R Z7262 u74 74),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z669,Z4869,Z669,Z669⟩,⟨(R u32 Z1632 32),Z5726,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2342,Z6728,Z2342,Z2342⟩,⟨Z3264,(R Z7578 u89 89),Z3264,Z3264⟩⟩,⟨⟨(R Z1010 u18 18),Z5071,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5958,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2485 112),Z6848,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3536,(R Z7710 u89 89),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3859,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1307,Z5264,Z1307,Z1307⟩,⟨(R u112 Z2076 112),(R Z6232 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2946,(R Z7179 u74 74),Z2946,Z2946⟩⟩,⟨⟨Z541,Z4676,Z541,Z541⟩,⟨(R Z1513 u89 89),Z5556,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨Z2238,(R Z6496 u89 89),Z2238,Z2238⟩,⟨(R (R Z3126 u53 53) u57 57),Z7323,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R Z723 u74 74),Z4909,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1654 96),Z5752,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2376 112),(R Z6754 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3335,Z7598,Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5126,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1929,Z6004,Z1929,Z1929⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z6902 u74 74),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,⟨Z3615,Z7775,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z3677,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨(R u82 Z1126 82),Z5167,(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨Z1969,Z6074,Z1969,Z1969⟩,⟨(R (R Z2759 u50 50) u53 53),Z6969,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R Z351 u67 67),Z3881,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1406,Z5306,Z1406,Z1406⟩,⟨Z2139,Z6304,Z2139,Z2139⟩,⟨(R Z2997 u114 114),(R Z7219 u74 74),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z613 u74 74),Z4775,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1556 96),Z5658,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2285 112),Z6592,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3167,Z7413,Z3167,Z3167⟩⟩,⟨⟨Z769,Z5010,Z769,Z769⟩,⟨Z1765,Z5845,Z1765,Z1765⟩,⟨(R u112 Z2431 112),Z6806,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3446,(R Z7634 u89 89),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3725,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1186,Z5211,Z1186,Z1186⟩,⟨Z2007,(R Z6126 u89 89),Z2007,Z2007⟩,⟨(R u119 Z2817 119),(R Z7040 u74 74),(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨Z392,Z4200,Z392,Z392⟩,⟨(R u96 Z1444 96),Z5453,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2185 u74 74),Z6346,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3029,(R (R Z7245 u74 74) u89 89),Z3029,Z3029⟩⟩,⟨⟨Z652,Z4838,Z652,Z652⟩,⟨(R u96 Z1600 96),Z5693,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2326,Z6704,Z2326,Z2326⟩,⟨(R Z3232 u55 55),Z7459,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z5059,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨(R u116 Z1856 116),Z5872,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u112 Z2473 112),Z6828,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3515,Z7679,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z262,Z3826,Z262,Z262⟩,⟨(R u96 Z1229 96),Z5249,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2047 48),(R Z6194 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2865 u52 52) u55 55),(R Z7118 u89 89),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨(R u2 Z477 2),Z4536,(R u2 Z477 2),(R u2 Z477 2)⟩,⟨Z1483,Z5507,Z1483,Z1483⟩,⟨Z2224,(R Z6450 u89 89),Z2224,Z2224⟩,⟨Z3075,(R Z7270 u74 74),Z3075,Z3075⟩⟩,⟨⟨Z677,Z4875,Z677,Z677⟩,⟨(R u32 Z1640 32),Z5733,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2346,Z6735,Z2346,Z2346⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7583 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u82 Z1017 82),Z5091,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1905,Z5966,Z1905,Z1905⟩,⟨(R u113 Z2518 113),Z6854,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3557,Z7738,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3863,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1330,Z5272,Z1330,Z1330⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6246,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2965,(R Z7185 u74 74),Z2965,Z2965⟩⟩,⟨⟨Z548,Z4736,Z548,Z548⟩,⟨(R Z1517 u89 89),Z5586,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨(R u48 Z2243 48),(R Z6508 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3132,Z7329,Z3132,Z3132⟩⟩,⟨⟨Z737,Z4920,Z737,Z737⟩,⟨(R u96 Z1658 96),Z5800,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2386 112),(R Z6759 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3384,Z7604,Z3384,Z3384⟩⟩,⟨⟨Z1071,Z5137,Z1071,Z1071⟩,⟨Z1934,Z6022,Z1934,Z1934⟩,⟨(R u113 Z2712 113),(R Z6908 u74 74),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3619,Z7790,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z3697,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u82 Z1133 82),Z5178,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1973,Z6092,Z1973,Z1973⟩,⟨Z2770,(R Z6983 u89 89),Z2770,Z2770⟩⟩,⟨⟨Z356,Z3885,Z356,Z356⟩,⟨(R Z1410 u89 89),Z5310,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2146,Z6314,Z2146,Z2146⟩,⟨Z3005,(R Z7225 u74 74),Z3005,Z3005⟩⟩,⟨⟨Z618,Z4800,Z618,Z618⟩,⟨(R u96 Z1560 96),Z5662,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2300,Z6612,Z2300,Z2300⟩,⟨Z3180,Z7418,Z3180,Z3180⟩⟩,⟨⟨Z774,Z5027,Z774,Z774⟩,⟨(R (R Z1814 u67 67) u115 115),Z5852,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2435 112),Z6810,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3454,Z7647,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3756,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u119 Z1192 119),Z5222,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u119 Z2017 119),Z6160,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 Z2827 119),Z7069,(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨Z405,Z4232,Z405,Z405⟩,⟨(R u96 Z1451 96),Z5475,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2189,Z6412,Z2189,Z2189⟩,⟨Z3037,(R Z7250 u74 74),Z3037,Z3037⟩⟩,⟨⟨Z658,Z4850,Z658,Z658⟩,⟨(R u96 Z1604 96),Z5704,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2333,(R Z6714 u74 74),Z2333,Z2333⟩,⟨(R Z3236 u55 55),Z7568,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z936,Z5063,Z936,Z936⟩,⟨(R u116 Z1863 116),Z5926,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u112 Z2477 112),(R Z6837 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3522,(R Z7695 u89 89),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z277,Z3830,Z277,Z277⟩,⟨(R u96 Z1238 96),Z5256,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2061 112),(R Z6206 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u119 (R u116 Z2873 116) 119),Z7137,(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨Z518,Z4600,Z518,Z518⟩,⟨Z1489,Z5533,Z1489,Z1489⟩,⟨Z2229,Z6468,Z2229,Z2229⟩,⟨(R u116 Z3086 116),(R Z7284 u74 74),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z692,Z4884,Z692,Z692⟩,⟨(R u96 Z1645 96),Z5741,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2351 48),Z6739,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7588,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u116 Z1025 116),Z5101,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1918,Z5980,Z1918,Z1918⟩,⟨(R u51 (R u49 Z2591 49) 51),Z6862,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,⟨Z3564,Z7747,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z310,Z3869,Z310,Z310⟩,⟨(R (R Z1356 u74 74) u89 89),Z5283,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2113,Z6260,Z2113,Z2113⟩,⟨Z2975,(R Z7192 u74 74),Z2975,Z2975⟩⟩,⟨⟨(R Z559 u67 67),Z4750,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1522 32),Z5603,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2255 48),(R Z6530 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3150,(R Z7344 u89 89),Z3150,Z3150⟩⟩,⟨⟨Z741,Z4935,Z741,Z741⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5809,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2402 48),Z6766,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3394,Z7610,Z3394,Z3394⟩⟩,⟨⟨(R Z1090 u81 81),Z5141,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1948,(R Z6034 u74 74),Z1948,Z1948⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z6916 u74 74),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,⟨Z3639,Z7815,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3704,Z159,Z159⟩,⟨Z1148,Z5185,Z1148,Z1148⟩,⟨Z1977,(R Z6104 u74 74),Z1977,Z1977⟩,⟨Z2780,Z7000,Z2780,Z2780⟩⟩,⟨⟨Z372,Z4032,Z372,Z372⟩,⟨(R u32 Z1419 32),Z5414,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2164,Z6322,Z2164,Z2164⟩,⟨Z3009,(R Z7230 u74 74),Z3009,Z3009⟩⟩,⟨⟨Z634,Z4807,Z634,Z634⟩,⟨(R u32 Z1576 32),Z5674,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2310,Z6636,Z2310,Z2310⟩,⟨Z3189,Z7424,Z3189,Z3189⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5046,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1844 u52 52),Z5861,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u48 Z2457 48),Z6816,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3460,Z7652,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3761,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1203 32),Z5232,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u119 Z2022 119),(R Z6170 u74 74),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u119 (R Z2834 u115 115) 119),Z7097,(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4288,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1458 96),Z5479,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2203,Z6422,Z2203,Z2203⟩,⟨(R Z3046 u115 115),(R Z7256 u74 74),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z665,Z4857,Z665,Z665⟩,⟨(R u96 Z1608 96),Z5712,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2338,Z6721,Z2338,Z2338⟩,⟨(R u119 Z3254 119),Z7573,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5067,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1873,Z5950,Z1873,Z1873⟩,⟨(R u112 Z2481 112),Z6843,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3528,(R Z7700 u89 89),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z287,Z3848,Z287,Z287⟩,⟨Z1255,Z5260,Z1255,Z1255⟩,⟨(R u112 Z2070 112),(R Z6224 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2930 113),(R Z7175 u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4632,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1506,Z5539,Z1506,Z1506⟩,⟨Z2234,Z6484,Z2234,Z2234⟩,⟨Z3108,Z7294,Z3108,Z3108⟩⟩,⟨⟨Z705,Z4900,Z705,Z705⟩,⟨(R u96 Z1650 96),Z5745,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2362 48),(R Z6749 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3326,Z7594,Z3326,Z3326⟩⟩,⟨⟨(R u116 (R u82 Z1030 82) 116),Z5114,(R u116 (R u82 Z1030 82) 116),(R u116 (R u82 Z1030 82) 116)⟩,⟨Z1923,Z5994,Z1923,Z1923⟩,⟨(R u116 Z2673 116),Z6888,(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3579,Z7769,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z330,Z3873,Z330,Z330⟩,⟨Z1375,Z5290,Z1375,Z1375⟩,⟨Z2122,Z6276,Z2122,Z2122⟩,⟨Z2982,(R Z7197 u74 74),Z2982,Z2982⟩⟩,⟨⟨(R Z564 u67 67),Z4757,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1532 32),Z5634,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2266,Z6552,Z2266,Z2266⟩,⟨Z3154,Z7360,Z3154,Z3154⟩⟩,⟨⟨Z749,Z4968,Z749,Z749⟩,⟨(R u2 Z1727 2),Z5814,(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u48 Z2407 48),Z6774,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3424,Z7616,Z3424,Z3424⟩⟩,⟨⟨Z1095,Z5145,Z1095,Z1095⟩,⟨Z1955,Z6044,Z1955,Z1955⟩,⟨(R u113 Z2726 113),Z6959,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3670,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1120 u18 18),Z5162,(R Z1120 u18 18),(R Z1120 u18 18)⟩,⟨Z1963,Z6064,Z1963,Z1963⟩,⟨Z2754,Z6964,Z2754,Z2754⟩⟩,⟨⟨(R Z347 u67 67),Z3878,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1395,Z5303,Z1395,Z1395⟩,⟨Z2134,Z6298,Z2134,Z2134⟩,⟨(R Z2993 u114 114),(R (R Z7216 u74 74) u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z591,Z4767,Z591,Z591⟩,⟨(R u96 Z1547 96),Z5649,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2279 112),Z6574,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3163,Z7375,Z3163,Z3163⟩⟩,⟨⟨Z766,Z5000,Z766,Z766⟩,⟨(R (R Z1761 u66 66) u114 114),Z5838,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2428 112),Z6784,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3437,Z7630,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3716,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1175,Z5192,Z1175,Z1175⟩,⟨(R Z2002 u55 55),Z6118,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z2786 u114 114),Z7007,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z379,Z4148,Z379,Z379⟩,⟨(R u32 Z1431 32),Z5430,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2179,Z6340,Z2179,Z2179⟩,⟨(R Z3022 u57 57),(R (R Z7238 u74 74) u89 89),(R Z3022 u57 57),(R Z3022 u57 57)⟩⟩,⟨⟨Z648,Z4827,Z648,Z648⟩,⟨(R u32 Z1581 32),Z5682,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2315,Z6684,Z2315,Z2315⟩,⟨Z3208,Z7451,Z3208,Z3208⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5056,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u116 Z1852 116),Z5868,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u48 Z2468 48),Z6824,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3510,Z7659,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z247,Z3810,Z247,Z247⟩,⟨(R u32 Z1218 32),Z5242,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2039 48),(R Z6184 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2840,Z7106,Z2840,Z2840⟩⟩,⟨⟨(R u2 Z474 2),Z4492,(R u2 Z474 2),(R u2 Z474 2)⟩,⟨Z1479,Z5501,Z1479,Z1479⟩,⟨Z2212,Z6442,Z2212,Z2212⟩,⟨Z3052,(R Z7263 u74 74),Z3052,Z3052⟩⟩,⟨⟨Z670,Z4870,Z670,Z670⟩,⟨(R u32 Z1633 32),Z5727,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2343,Z6729,Z2343,Z2343⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7579 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z1014 u52 52),Z5072,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1899,(R Z5961 u74 74),Z1899,Z1899⟩,⟨(R u112 Z2487 112),Z6849,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3540,Z7733,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3860,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1311,Z5265,Z1311,Z1311⟩,⟨Z2083,Z6234,Z2083,Z2083⟩,⟨Z2958,(R Z7180 u74 74),Z2958,Z2958⟩⟩,⟨⟨Z542,Z4720,Z542,Z542⟩,⟨(R Z1514 u89 89),Z5580,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨Z2239,(R Z6498 u89 89),Z2239,Z2239⟩,⟨(R Z3128 u57 57),Z7324,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z724,Z4910,Z724,Z724⟩,⟨(R u96 Z1655 96),Z5785,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2377 112),(R Z6755 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3337,Z7600,Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5127,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1930,Z6012,Z1930,Z1930⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z6904 u74 74),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,⟨Z3616,Z7780,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z3680,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R u82 Z1127 82),Z5172,(R u82 Z1127 82),(R u82 Z1127 82)⟩,⟨Z1970,Z6076,Z1970,Z1970⟩,⟨Z2763,Z6970,Z2763,Z2763⟩⟩,⟨⟨(R Z352 u67 67),Z3882,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R Z1407 u89 89),Z5307,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2141,(R Z6306 u89 89),Z2141,Z2141⟩,⟨(R Z2998 u114 114),(R Z7220 u74 74),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z614 u74 74),Z4779,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1557 96),Z5659,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2286 112),Z6596,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3175,Z7414,Z3175,Z3175⟩⟩,⟨⟨Z771,Z5011,Z771,Z771⟩,⟨(R u51 Z1782 51),Z5849,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2432 112),(R Z6807 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3447,Z7643,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3733,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u119 Z1187 119),Z5213,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R u119 Z2009 119),Z6150,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2821 119),(R Z7043 u74 74),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z400,Z4212,Z400,Z400⟩,⟨(R u96 Z1445 96),Z5455,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2186 u74 74),Z6348,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3031,(R (R Z7246 u74 74) u89 89),Z3031,Z3031⟩⟩,⟨⟨Z653,Z4843,Z653,Z653⟩,⟨(R u96 Z1601 96),Z5696,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2327,Z6708,Z2327,Z2327⟩,⟨(R Z3233 u55 55),Z7460,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z5060,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨(R u116 Z1858 116),Z5879,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u112 Z2474 112),(R Z6829 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3517,Z7687,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z263,Z3827,Z263,Z263⟩,⟨(R u96 Z1232 96),Z5253,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2048 48),(R Z6198 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2866 u52 52),(R Z7119 u89 89),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z478,Z4568,Z478,Z478⟩,⟨Z1484,Z5508,Z1484,Z1484⟩,⟨Z2226,(R Z6452 u89 89),Z2226,Z2226⟩,⟨(R Z3077 u52 52),(R Z7271 u74 74),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z678,Z4878,Z678,Z678⟩,⟨(R u32 Z1642 32),Z5738,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2347,Z6736,Z2347,Z2347⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7585 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u82 Z1018 82),Z5093,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1906,Z5970,Z1906,Z1906⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z6855,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩,⟨Z3559,Z7739,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z300,Z3864,Z300,Z300⟩,⟨(R Z1333 u18 18),Z5280,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6248,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7189 u74 74),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z550,Z4740,Z550,Z550⟩,⟨(R Z1518 u89 89),Z5591,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨(R u48 Z2248 48),(R Z6516 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3133,Z7330,Z3133,Z3133⟩⟩,⟨⟨Z738,Z4926,Z738,Z738⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5804,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2387 112),(R Z6761 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3388,Z7605,Z3388,Z3388⟩⟩,⟨⟨Z1076,Z5138,Z1076,Z1076⟩,⟨Z1937,Z6024,Z1937,Z1937⟩,⟨(R u113 Z2713 113),(R Z6910 u74 74),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3620,Z7794,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3699,Z141,Z141⟩,⟨(R u82 Z1138 82),Z5182,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1974,Z6096,Z1974,Z1974⟩,⟨Z2774,Z6992,Z2774,Z2774⟩⟩,⟨⟨Z357,Z3886,Z357,Z357⟩,⟨Z1411,Z5312,Z1411,Z1411⟩,⟨Z2156,Z6316,Z2156,Z2156⟩,⟨Z3006,(R Z7226 u74 74),Z3006,Z3006⟩⟩,⟨⟨Z621,Z4802,Z621,Z621⟩,⟨(R u32 Z1573 32),Z5663,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2305,Z6622,Z2305,Z2305⟩,⟨Z3181,Z7420,Z3181,Z3181⟩⟩,⟨⟨Z775,Z5028,Z775,Z775⟩,⟨(R (R Z1815 u67 67) u115 115),Z5857,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2436 112),Z6811,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3455,Z7649,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3758,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u119 Z1193 119),Z5224,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2018,Z6162,Z2018,Z2018⟩,⟨(R u119 Z2828 119),Z7072,(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨(R u65 Z443 65),Z4236,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1452 96),Z5476,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2192,Z6416,Z2192,Z2192⟩,⟨Z3038,(R Z7252 u74 74),Z3038,Z3038⟩⟩,⟨⟨Z659,Z4852,Z659,Z659⟩,⟨(R u96 Z1605 96),Z5705,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2334,Z6715,Z2334,Z2334⟩,⟨(R u119 Z3248 119),Z7569,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R u51 Z954 51),Z5064,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u116 Z1864 116),Z5934,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u112 Z2478 112),Z6839,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3524,(R Z7696 u89 89),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z281,Z3831,Z281,Z281⟩,⟨(R u96 Z1241 96),Z5257,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2064 112),(R Z6208 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2921 113),Z7142,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z519,Z4604,Z519,Z519⟩,⟨Z1500,Z5534,Z1500,Z1500⟩,⟨Z2230,Z6474,Z2230,Z2230⟩,⟨(R u116 Z3087 116),(R Z7286 u74 74),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z694,Z4889,Z694,Z694⟩,⟨(R u96 Z1646 96),Z5742,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2352 48),Z6745,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3318,Z7589,Z3318,Z3318⟩⟩,⟨⟨(R u82 Z1027 82),Z5103,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1919,Z5982,Z1919,Z1919⟩,⟨(R (R (R u51 Z2600 51) u52 52) u55 55),Z6877,(R (R (R u51 Z2600 51) u52 52) u55 55),(R (R (R u51 Z2600 51) u52 52) u55 55)⟩,⟨Z3566,Z7752,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z320,Z3870,Z320,Z320⟩,⟨Z1360,Z5284,Z1360,Z1360⟩,⟨Z2115,Z6264,Z2115,Z2115⟩,⟨Z2976,(R Z7193 u74 74),Z2976,Z2976⟩⟩,⟨⟨(R Z560 u67 67),Z4751,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1523 32),Z5618,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2259 48),(R Z6532 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3151,(R Z7346 u89 89),Z3151,Z3151⟩⟩,⟨⟨Z746,Z4957,Z746,Z746⟩,⟨Z1712,Z5810,Z1712,Z1712⟩,⟨(R u48 Z2403 48),Z6769,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3395,Z7611,Z3395,Z3395⟩⟩,⟨⟨(R Z1091 u81 81),Z5142,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1950,(R Z6036 u74 74),Z1950,Z1950⟩,⟨(R u119 (R u113 Z2720 113) 119),Z6919,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩,⟨Z3654,Z7816,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z3706,Z184,Z184⟩,⟨Z1149,Z5186,Z1149,Z1149⟩,⟨Z1978,Z6106,Z1978,Z1978⟩,⟨(R Z2781 u114 114),Z7001,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z374,Z4096,Z374,Z374⟩,⟨(R u32 Z1420 32),Z5417,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2165,Z6324,Z2165,Z2165⟩,⟨(R u51 Z3016 51),(R Z7231 u74 74),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4808,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1577 32),Z5676,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2311,Z6648,Z2311,Z2311⟩,⟨Z3190,Z7425,Z3190,Z3190⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5051,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1846,Z5862,Z1846,Z1846⟩,⟨(R u48 Z2458 48),Z6817,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3462,Z7653,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3762,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u32 Z1209 32),Z5233,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2025,(R Z6172 u74 74),Z2025,Z2025⟩,⟨(R u119 (R Z2835 u115 115) 119),Z7098,(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨(R u2 Z470 2),Z4344,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨Z1466,Z5480,Z1466,Z1466⟩,⟨Z2204,Z6424,Z2204,Z2204⟩,⟨(R Z3047 u115 115),(R Z7257 u74 74),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z666,Z4858,Z666,Z666⟩,⟨(R u32 Z1627 32),Z5720,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2339,Z6722,Z2339,Z2339⟩,⟨(R u119 Z3255 119),Z7575,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5068,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5951,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u112 Z2482 112),Z6845,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3531,(R Z7703 u89 89),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z288,Z3852,Z288,Z288⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5261,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2071 112),(R Z6226 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2933 113),(R Z7176 u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4652,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1507,Z5540,Z1507,Z1507⟩,⟨Z2235,Z6488,Z2235,Z2235⟩,⟨Z3109,Z7320,Z3109,Z3109⟩⟩,⟨⟨Z706,Z4902,Z706,Z706⟩,⟨(R u96 Z1651 96),Z5746,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2363 48),(R Z6751 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3328,Z7595,Z3328,Z3328⟩⟩,⟨⟨(R u116 (R u82 Z1031 82) 116),Z5116,(R u116 (R u82 Z1031 82) 116),(R u116 (R u82 Z1031 82) 116)⟩,⟨Z1924,Z5996,Z1924,Z1924⟩,⟨(R u116 Z2674 116),(R Z6890 u89 89),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3589,Z7771,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z335,Z3874,Z335,Z335⟩,⟨Z1376,Z5292,Z1376,Z1376⟩,⟨Z2125,Z6282,Z2125,Z2125⟩,⟨Z2984,(R Z7199 u74 74),Z2984,Z2984⟩⟩,⟨⟨Z565,Z4759,Z565,Z565⟩,⟨(R u32 Z1533 32),Z5635,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2269 112),Z6560,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3155,Z7362,Z3155,Z3155⟩⟩,⟨⟨Z761,Z4982,Z761,Z761⟩,⟨(R u2 Z1730 2),Z5815,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u48 Z2408 48),Z6776,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3432,Z7617,Z3432,Z3432⟩⟩,⟨⟨Z1099,Z5146,Z1099,Z1099⟩,⟨Z1956,Z6050,Z1956,Z1956⟩,⟨Z2734,(R Z6960 u89 89),Z2734,Z2734⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z3672,(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨(R Z1121 u18 18),Z5163,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z1966,Z6068,Z1966,Z1966⟩,⟨(R (R Z2756 u50 50) u53 53),Z6966,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R Z348 u67 67),Z3879,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1404,Z5304,Z1404,Z1404⟩,⟨Z2135,Z6300,Z2135,Z2135⟩,⟨(R Z2994 u114 114),(R Z7217 u74 74),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z600,Z4771,Z600,Z600⟩,⟨(R u96 Z1548 96),Z5650,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2280 112),Z6576,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3164,Z7411,Z3164,Z3164⟩⟩,⟨⟨Z767,Z5001,Z767,Z767⟩,⟨(R (R Z1762 u66 66) u114 114),Z5840,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2429 112),Z6785,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3439,Z7631,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3719,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u119 Z1178 119),Z5197,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z2004,Z6120,Z2004,Z2004⟩,⟨(R u119 Z2815 119),Z7008,(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨Z380,Z4164,Z380,Z380⟩,⟨(R u32 Z1432 32),Z5436,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2183,Z6342,Z2183,Z2183⟩,⟨Z3026,(R (R Z7239 u74 74) u89 89),Z3026,Z3026⟩⟩,⟨⟨Z650,Z4831,Z650,Z650⟩,⟨(R u32 Z1582 32),Z5687,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2318,Z6686,Z2318,Z2318⟩,⟨Z3210,Z7452,Z3210,Z3210⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5057,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1853,Z5870,Z1853,Z1853⟩,⟨(R u48 Z2471 48),Z6826,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3512,Z7665,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u2 Z258 2),Z3813,(R u2 Z258 2),(R u2 Z258 2)⟩,⟨(R u32 Z1219 32),Z5243,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2044 48),(R Z6188 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2862 u52 52) u55 55),Z7108,(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨Z475,Z4512,Z475,Z475⟩,⟨Z1480,Z5502,Z1480,Z1480⟩,⟨Z2217,Z6444,Z2217,Z2217⟩,⟨Z3055,(R Z7264 u74 74),Z3055,Z3055⟩⟩,⟨⟨Z671,Z4871,Z671,Z671⟩,⟨(R u32 Z1636 32),Z5731,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2344,Z6730,Z2344,Z2344⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7580 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z1015 u18 18) u52 52),Z5077,(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨Z1900,(R Z5962 u74 74),Z1900,Z1900⟩,⟨(R u113 Z2515 113),Z6851,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3553,Z7734,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3861,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1317,Z5266,Z1317,Z1317⟩,⟨Z2084,Z6236,Z2084,Z2084⟩,⟨Z2959,(R Z7181 u74 74),Z2959,Z2959⟩⟩,⟨⟨Z544,Z4732,Z544,Z544⟩,⟨(R Z1515 u89 89),Z5582,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2240,(R Z6500 u89 89),Z2240,Z2240⟩,⟨(R (R Z3130 u53 53) u57 57),Z7325,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z735,Z4915,Z735,Z735⟩,⟨(R u96 Z1656 96),Z5788,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2378 112),(R Z6756 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3339,Z7602,Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5132,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1931,Z6018,Z1931,Z1931⟩,⟨(R u116 (R Z2679 u115 115) 116),(R (R Z6906 u74 74) u89 89),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,⟨Z3617,Z7788,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z3684,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R u82 Z1128 82),Z5173,(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨Z1971,Z6084,Z1971,Z1971⟩,⟨Z2768,Z6972,Z2768,Z2768⟩⟩,⟨⟨Z353,Z3883,Z353,Z353⟩,⟨(R Z1408 u89 89),Z5308,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2144,(R Z6308 u89 89),Z2144,Z2144⟩,⟨Z2999,(R Z7222 u74 74),Z2999,Z2999⟩⟩,⟨⟨Z616,Z4781,Z616,Z616⟩,⟨(R u96 Z1558 96),Z5660,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2287 112),Z6598,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3176,Z7415,Z3176,Z3176⟩⟩,⟨⟨Z772,Z5025,Z772,Z772⟩,⟨Z1796,Z5850,Z1796,Z1796⟩,⟨(R u112 Z2433 112),Z6808,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3451,Z7644,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3735,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u119 Z1189 119),Z5217,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u119 Z2015 119),Z6152,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 Z2822 119),(R Z7044 u74 74),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z403,Z4220,Z403,Z403⟩,⟨(R u96 Z1446 96),Z5459,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2187 u74 74),Z6402,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3032,(R Z7248 u74 74),Z3032,Z3032⟩⟩,⟨⟨Z656,Z4844,Z656,Z656⟩,⟨(R u96 Z1602 96),Z5697,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2328,Z6712,Z2328,Z2328⟩,⟨Z3234,Z7466,Z3234,Z3234⟩⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z5061,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨Z1859,Z5883,Z1859,Z1859⟩,⟨(R u112 Z2475 112),(R Z6830 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3519,(R Z7688 u89 89),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z267,Z3828,Z267,Z267⟩,⟨(R u96 Z1235 96),Z5254,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2050 48),(R Z6200 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u119 (R u116 Z2867 116) 119),Z7135,(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨(R u2 Z479 2),Z4572,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨Z1485,Z5512,Z1485,Z1485⟩,⟨Z2227,Z6456,Z2227,Z2227⟩,⟨(R Z3078 u52 52),(R Z7273 u74 74),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z679,Z4881,Z679,Z679⟩,⟨(R u96 Z1643 96),Z5739,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2349 48),(R Z6737 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7586 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u116 (R u82 Z1019 82) 116),Z5097,(R u116 (R u82 Z1019 82) 116),(R u116 (R u82 Z1019 82) 116)⟩,⟨Z1907,Z5972,Z1907,Z1907⟩,⟨(R u51 (R u49 Z2589 49) 51),Z6860,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3560,Z7740,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z308,Z3866,Z308,Z308⟩,⟨(R u82 Z1348 82),Z5281,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6252 u89 89),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7190 u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z551,Z4742,Z551,Z551⟩,⟨(R u32 Z1520 32),Z5597,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2249 48),(R Z6524 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3143,Z7331,Z3143,Z3143⟩⟩,⟨⟨Z739,Z4932,Z739,Z739⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5807,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2388 112),(R Z6762 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3392,Z7607,Z3392,Z3392⟩⟩,⟨⟨Z1077,Z5139,Z1077,Z1077⟩,⟨Z1943,Z6026,Z1943,Z1943⟩,⟨(R u113 Z2714 113),(R Z6912 u74 74),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3632,Z7795,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z3701,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨(R u82 Z1140 82),Z5183,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z1975,Z6098,Z1975,Z1975⟩,⟨Z2775,Z6996,Z2775,Z2775⟩⟩,⟨⟨Z359,Z3984,Z359,Z359⟩,⟨(R Z1412 u89 89),Z5362,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2159,Z6318,Z2159,Z2159⟩,⟨(R u51 Z3007 51),(R Z7228 u74 74),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z622,Z4804,Z622,Z622⟩,⟨(R u32 Z1574 32),Z5666,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2306,Z6624,Z2306,Z2306⟩,⟨Z3182,Z7421,Z3182,Z3182⟩⟩,⟨⟨Z777,Z5036,Z777,Z777⟩,⟨(R (R Z1817 u67 67) u115 115),Z5859,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2437 112),Z6813,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3456,Z7650,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3759,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u119 Z1194 119),Z5230,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u119 Z2019 119),Z6166,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 Z2829 119),Z7095,(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨(R u65 Z447 65),Z4240,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1456 96),Z5477,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2193,Z6418,Z2193,Z2193⟩,⟨Z3041,(R Z7254 u74 74),Z3041,Z3041⟩⟩,⟨⟨Z660,Z4853,Z660,Z660⟩,⟨(R u96 Z1606 96),Z5706,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2336,Z6718,Z2336,Z2336⟩,⟨(R u119 Z3251 119),Z7570,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5065,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1866,Z5943,Z1866,Z1866⟩,⟨(R u112 Z2479 112),Z6840,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3525,(R Z7697 u89 89),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z282,Z3832,Z282,Z282⟩,⟨(R u96 Z1244 96),Z5258,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2065 112),(R Z6214 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2924 113),Z7150,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z522,Z4620,Z522,Z522⟩,⟨Z1501,Z5537,Z1501,Z1501⟩,⟨Z2231,Z6476,Z2231,Z2231⟩,⟨Z3101,(R Z7290 u74 74),Z3101,Z3101⟩⟩,⟨⟨Z695,Z4896,Z695,Z695⟩,⟨(R u96 Z1647 96),Z5743,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2360 48),Z6746,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3322,Z7590,Z3322,Z3322⟩⟩,⟨⟨(R u116 (R u82 Z1028 82) 116),Z5104,(R u116 (R u82 Z1028 82) 116),(R u116 (R u82 Z1028 82) 116)⟩,⟨Z1920,(R Z5988 u89 89),Z1920,Z1920⟩,⟨(R u116 Z2671 116),Z6882,(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3572,Z7761,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3871,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1371,Z5287,Z1371,Z1371⟩,⟨Z2116,Z6268,Z2116,Z2116⟩,⟨Z2978,(R Z7194 u74 74),Z2978,Z2978⟩⟩,⟨⟨(R Z562 u67 67),Z4753,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1530 32),Z5622,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2260 48),Z6540,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3152,Z7353,Z3152,Z3152⟩⟩,⟨⟨Z747,Z4962,Z747,Z747⟩,⟨Z1723,Z5811,Z1723,Z1723⟩,⟨(R u48 Z2404 48),Z6771,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3397,Z7613,Z3397,Z3397⟩⟩,⟨⟨(R Z1093 u81 81),Z5143,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1951,Z6040,Z1951,Z1951⟩,⟨(R u113 Z2724 113),Z6933,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3658,Z7817,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z3708,Z185,Z185⟩,⟨Z1160,Z5189,Z1160,Z1160⟩,⟨Z1990,Z6108,Z1990,Z1990⟩,⟨(R Z2782 u114 114),Z7002,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z375,Z4100,Z375,Z375⟩,⟨(R u32 Z1425 32),Z5422,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2167,Z6330,Z2167,Z2167⟩,⟨(R u51 Z3017 51),(R Z7235 u74 74),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4811,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1578 32),Z5677,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2312,Z6652,Z2312,Z2312⟩,⟨Z3191,(R Z7434 u89 89),Z3191,Z3191⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5053,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u116 Z1847 116),Z5864,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u48 Z2461 48),Z6819,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3465,Z7655,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3763,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1210 32),Z5236,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2032 48),(R Z6174 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u119 (R Z2836 u115 115) 119),Z7099,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z471,Z4396,Z471,Z471⟩,⟨Z1472,Z5493,Z1472,Z1472⟩,⟨Z2205,Z6430,Z2205,Z2205⟩,⟨(R Z3049 u115 115),(R Z7258 u74 74),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z667,Z4867,Z667,Z667⟩,⟨(R u32 Z1628 32),Z5723,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2340,Z6723,Z2340,Z2340⟩,⟨Z3256,Z7576,Z3256,Z3256⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5069,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5954,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2483 112),Z6846,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3533,(R Z7704 u89 89),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z289,Z3854,Z289,Z289⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5262,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2073 112),(R Z6228 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2936 113),(R (R Z7177 u74 74) u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4656,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1508,Z5541,Z1508,Z1508⟩,⟨Z2236,Z6490,Z2236,Z2236⟩,⟨Z3115,(R Z7321 u89 89),Z3115,Z3115⟩⟩,⟨⟨(R Z720 u74 74),Z4903,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1652 96),Z5749,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2364 48),(R Z6752 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3331,Z7596,Z3331,Z3331⟩⟩,⟨⟨Z1042,Z5120,Z1042,Z1042⟩,⟨Z1925,Z6000,Z1925,Z1925⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),Z6891,(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,⟨Z3613,Z7773,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z340,Z3875,Z340,Z340⟩,⟨Z1380,Z5293,Z1380,Z1380⟩,⟨Z2130,Z6284,Z2130,Z2130⟩,⟨Z2985,(R Z7200 u74 74),Z2985,Z2985⟩⟩,⟨⟨Z567,Z4762,Z567,Z567⟩,⟨(R u32 Z1534 32),Z5636,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2273 112),Z6564,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3156,Z7365,Z3156,Z3156⟩⟩,⟨⟨Z762,Z4984,Z762,Z762⟩,⟨(R (R Z1733 u33 33) u50 50),Z5816,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2409 48),Z6777,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3433,Z7624,Z3433,Z3433⟩⟩,⟨⟨Z1105,Z5147,Z1105,Z1105⟩,⟨Z1957,Z6052,Z1957,Z1957⟩,⟨Z2748,Z6961,Z2748,Z2748⟩,Z3665⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33741 ok33741)
