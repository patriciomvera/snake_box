import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s20358 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 8855401012569777553438) (lf 1106053) (lf 1106053)) (node (lf 3288670225) (lf 8560036922513145774088) (lf 3288670225) (lf 3288670225)) (node (lf 14832804037) (lf 8781596043866528170054) (lf 14832804037) (lf 14832804037)) (lf 3408241)) (node (node (lf 7600842263877932630150) (lf 8855401025763917086774) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4094009373) (lf 6124985643284297842702) (lf 4094009373) (lf 4094009373)) (lf 8389369947) (lf 7895918111459421437968)) (node (node (lf 49481915809819) (lf 738668406630522894) (lf 49481915809819) (lf 49481915809819)) (node (lf 127007486189767) (lf 8781388850795878055956) (lf 127007486189767) (lf 127007486189767)) (lf 132506789404873) (lf 756688308603781144)) (node (node (lf 127005875364007) (lf 891820489163980868) (lf 127005875364007) (lf 127005875364007)) (node (lf 990906280989769924) (lf 8781559990880253329434) (lf 990906280989769924) (lf 990906280989769924)) (lf 115457138711701987074490430) (lf 783712105391308828))) (node (node (node (lf 11208302727) (lf 7822257249148155150376) (lf 11208302727) (lf 11208302727)) (node (lf 1523892) (lf 1044913185854963724) (lf 1523892) (lf 1523892)) (lf 119311441748119) (lf 3473791)) (node (node (lf 46732801187861) (lf 1080977168588996686) (lf 46732801187861) (lf 46732801187861)) (node (lf 4648863265240792809502) (lf 8559982882616152113166) (lf 4648863265240792809502) (lf 4648863265240792809502)) (lf 6376054863) (lf 783705508321542160)) (node (node (lf 990879889489084564) (lf 747686058761961492) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 99135164195684672269221896) (lf 693636813906198550) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 62129856700463) (lf 7379535382582227583000)) (node (node (lf 97318121824393) (lf 1071984265468428392) (lf 97318121824393) (lf 97318121824393)) (node (lf 131405532717255) (lf 7748515306650433257508) (lf 131405532717255) (lf 131405532717255)) (lf 3457297) (lf 7822347314543632957468))) (node (node (node (lf 84122371432581) (lf 963862687556223016) (lf 84122371432581) (lf 84122371432581)) (node (lf 93696104730989123407757334) (lf 891802890870751244) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 5973385289) (lf 981894683016511560)) (node (node (lf 47832447049751) (lf 725157614459142152) (lf 47832447049751) (lf 47832447049751)) (node (lf 96718788214909369626001440) (lf 7748515294555805351950) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 778333) (lf 927820696397660176)) (node (node (lf 8191210140627843104918) (lf 1157552657650221078) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8560262142083443769540) (lf 8560181045397803286550) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 111225898279995991730552880) (lf 9371909843336049639448)) (node (node (lf 1417261) (lf 8781289765007005958152) (lf 1417261) (lf 1417261)) (node (lf 5436416017) (lf 8781695104366632828964) (lf 5436416017) (lf 5436416017)) (lf 3522857) (lf 7600815249972386922526))) (node (node (node (lf 41783321034765) (lf 7822347324439237607470) (lf 41783321034765) (lf 41783321034765)) (node (lf 16711622837) (lf 107760058925068) (lf 16711622837) (lf 16711622837)) (lf 50033349713947) (lf 5829873768000938803216)) (node (node (lf 31337759301653) (lf 88521021014028) (lf 31337759301653) (lf 31337759301653)) (node (lf 46734412161093) (lf 8781695092272004923406) (lf 46734412161093) (lf 46734412161093)) (lf 1777825) (lf 8855139800492854706200)) (node (node (lf 3490021413) (lf 891802896977936420) (lf 3490021413) (lf 3490021413)) (node (lf 981897982089117834) (lf 738675009203240986) (lf 981897982089117834) (lf 981897982089117834)) (lf 69827109511255) (lf 7379454319987958022172)) (node (node (lf 7449468943) (lf 6051225685288554807304) (lf 7449468943) (lf 7449468943)) (node (lf 981902380739748034) (lf 1044926380934758438) (lf 981902380739748034) (lf 981902380739748034)) (lf 3457359) (lf 7822239229252087496734)))) (node (node (node (node (lf 1597575) (lf 9372062969021915398174) (lf 1597575) (lf 1597575)) (node (lf 11879702697) (lf 7748524298456525225992) (lf 11879702697) (lf 11879702697)) (node (lf 48934106587207) (lf 8560235117180634153034) (lf 48934106587207) (lf 48934106587207)) (lf 3539313)) (node (node (lf 1187857) (lf 9372026953419035902006) (lf 1187857) (lf 1187857)) (node (lf 12685107373) (lf 6124994650483552600078) (lf 12685107373) (lf 12685107373)) (lf 6241820701) (lf 7895963147455695224848)) (node (node (lf 981871590655615114) (lf 882794047180668942) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8486430125394151096454) (lf 8781397857995132813332) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 128108608430249) (lf 7600842268271616311320)) (node (node (lf 1035927981531652230) (lf 107762945015876) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535523106831) (lf 945840592062660634) (lf 44535523106831) (lf 44535523106831)) (lf 1153061708313116862) (lf 7896026204447548293148))) (node (node (node (lf 13355835527) (lf 8855337967672552390696) (lf 13355835527) (lf 13355835527)) (node (lf 12416622757) (lf 1071938082556772364) (lf 12416622757) (lf 12416622757)) (lf 118211661586583) (lf 107212048400400)) (node (node (lf 117110136316053) (lf 8855419056655101018196) (lf 117110136316053) (lf 117110136316053)) (node (lf 17114325179) (lf 7231862345302922264590) (lf 17114325179) (lf 17114325179)) (lf 6375989279) (lf 7896026197850478526480)) (node (node (lf 1302559) (lf 909815645347594260) (lf 1302559) (lf 1302559)) (node (lf 119310502125765) (lf 7748371183765775745046) (lf 119310502125765) (lf 119310502125765)) (lf 132507192058063) (lf 8043681219631762702360)) (node (node (lf 128104984289445) (lf 675614712372756488) (lf 128104984289445) (lf 128104984289445)) (node (lf 131405532684431) (lf 7453376408669798318116) (lf 131405532684431) (lf 131405532684431)) (lf 3408153) (lf 8043735265026314502172))) (node (node (node (lf 7379454317793297612932) (lf 1144006672785571880) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12282290327) (lf 90167872618508) (lf 12282290327) (lf 12282290327)) (lf 14564384981) (lf 5756068777307456864272)) (node (node (lf 47282624118807) (lf 738678858701897736) (lf 47282624118807) (lf 47282624118807)) (node (lf 1564833) (lf 7453376396575170412558) (lf 1564833) (lf 1564833)) (lf 1056849) (lf 9371900831738748370960)) (node (node (lf 270367) (lf 747686059164614682) (lf 270367) (lf 270367)) (node (lf 8560262142083443769480) (lf 909809596020375574) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16175194289) (lf 6198817663272125448220)) (node (node (lf 3020201997) (lf 7453151213295266594824) (lf 3020201997) (lf 3020201997)) (node (lf 16174948559) (lf 7453367402570055188518) (lf 16174948559) (lf 16174948559)) (lf 3408193) (lf 756691607138664478))) (node (node (node (lf 25840603766799) (lf 8855392014166615818286) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094124059) (lf 1071965570347876364) (lf 4094124059) (lf 4094124059)) (lf 14832853147) (lf 7379400270195359711248)) (node (node (lf 84628054252200188107194376) (lf 107762944606220) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 117111747322053) (lf 6124994653782087483412) (lf 117111747322053) (lf 117111747322053)) (lf 1884354) (lf 6420178589958019465240)) (node (node (lf 94569275629700) (lf 1044925284308811812) (lf 94569275629700) (lf 94569275629700)) (node (lf 51132458688581) (lf 747682208457998362) (lf 51132458688581) (lf 51132458688581)) (lf 1153058409375531192) (lf 756690507627036700)) (node (node (lf 131403519221927) (lf 7748326140072920563720) (lf 131403519221927) (lf 131403519221927)) (node (lf 1744981) (lf 8781541999571487998020) (lf 1744981) (lf 1744981)) (lf 3473749) (lf 819742001921966110)))) (node (node (node (node (lf 11074084997) (lf 783718702461075496) (lf 11074084997) (lf 11074084997)) (node (lf 11879686289) (lf 8781695088973470040072) (lf 11879686289) (lf 11879686289)) (node (lf 52232641470487) (lf 1044946172144058442) (lf 52232641470487) (lf 52232641470487)) (lf 3416479)) (node (node (lf 82209907429036952849055752) (lf 927851482723237960) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12684992669) (lf 7748308128972945932302) (lf 12684992669) (lf 12684992669)) (lf 14832853197) (lf 7379472327789397770256)) (node (node (lf 15944730714125) (lf 945844441963970574) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535120453701) (lf 7748542319452104507412) (lf 44535120453701) (lf 44535120453701)) (lf 1117024664621220008) (lf 7379517368183718068248)) (node (node (lf 22542605918217) (lf 1071965573770756166) (lf 22542605918217) (lf 22542605918217)) (node (lf 61028197556239) (lf 7305658340891777351716) (lf 61028197556239) (lf 61028197556239)) (lf 1056881) (lf 7527172387765978988572))) (node (node (node (lf 1122313) (lf 8855364989270316662824) (lf 1122313) (lf 1122313)) (node (lf 12148056213) (lf 738675003700232204) (lf 12148056213) (lf 12148056213)) (lf 999917878962176150) (lf 963877533915988008)) (node (node (lf 954848893111279748) (lf 1144046255204171888) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12819226783) (lf 8560027918612425900046) (lf 12819226783) (lf 12819226783)) (lf 17114587355) (lf 7600959357463881646096)) (node (node (lf 52228882882575) (lf 725164212468531222) (lf 52228882882575) (lf 52228882882575)) (node (lf 128107668906183) (lf 7748380190965030502422) (lf 128107668906183) (lf 128107668906183)) (lf 131407143362735) (lf 7896125281440327368728)) (node (node (lf 8560118009301034123428) (lf 74774709633032) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1712209) (lf 891802894092255268) (lf 1712209) (lf 1712209)) (lf 3391773) (lf 963856090486456348))) (node (node (node (lf 13624270987) (lf 7600977387255553949740) (lf 13624270987) (lf 13624270987)) (node (lf 3825655833) (lf 945847186716147724) (lf 3825655833) (lf 3825655833)) (lf 14564368585) (lf 6420151563962208682000)) (node (node (lf 118209782210711) (lf 909815644542287880) (lf 118209782210711) (lf 118209782210711)) (node (lf 1515681) (lf 891790799464349710) (lf 1515681) (lf 1515681)) (lf 1827033) (lf 6198808653873847435288)) (node (node (lf 1319071) (lf 1157540563290570778) (lf 1319071) (lf 1319071)) (node (lf 5235114059) (lf 1071939182606008342) (lf 5235114059) (lf 5235114059)) (lf 9445818464106941382832) (lf 7379409283991684235292)) (node (node (lf 12684992677) (lf 666607519560531976) (lf 12684992677) (lf 12684992677)) (node (lf 16174948553) (lf 7748524314949199642662) (lf 16174948553) (lf 16174948553)) (lf 3522881) (lf 6715398556030482104350))) (node (node (node (lf 25290780835855) (lf 9372026949020989390894) (lf 25290780835855) (lf 25290780835855)) (node (lf 12685107355) (lf 1044950569250865164) (lf 12685107355) (lf 12685107355)) (lf 14698569931) (lf 8855139796094808195088)) (node (node (lf 7969822190145161560200) (lf 115459526115340) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 954875284410613892) (lf 8559964871516177481748) (lf 954875284410613892) (lf 954875284410613892)) (lf 16040911047) (lf 8043492068447412797464)) (node (node (lf 30239724216359) (lf 891803996489564198) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132458639373) (lf 8781532969282489057306) (lf 51132458639373) (lf 51132458639373)) (lf 1786042) (lf 7600833263271384809500)) (node (node (lf 1071961176731410598) (lf 7453223270889304653832) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 12544200348022960848916) (lf 909834884787814468) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3375457) (lf 8855337962174994251806)))) (node (node (node (node (lf 13221798021) (lf 7896026211044618059816) (lf 13221798021) (lf 13221798021)) (node (lf 16174686353) (lf 882783596853706764) (lf 16174686353) (lf 16174686353)) (node (lf 65427317907527) (lf 1071984262582747240) (lf 65427317907527) (lf 65427317907527)) (lf 3539325)) (node (node (lf 1220629) (lf 963880279742267464) (lf 1220629) (lf 1220629)) (node (lf 8523341879) (lf 6051225688587089690638) (lf 8523341879) (lf 8523341879)) (lf 14832738461) (lf 7379481334988652527632)) (node (node (lf 85835946946058649289785356) (lf 1071934785297694734) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 57729796874311) (lf 1044916485330108436) (lf 57729796874311) (lf 57729796874311)) (lf 1671340) (lf 8855256894083166552088)) (node (node (lf 57727112224777) (lf 1071967772794011722) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912858300615) (lf 8781397866791225835556) (lf 114912858300615) (lf 114912858300615)) (lf 3482023) (lf 8855337961075482624028))) (node (node (node (lf 40134926082057) (lf 8855392010868080934952) (lf 40134926082057) (lf 40134926082057)) (node (lf 1499191) (lf 945840589646282764) (lf 1499191) (lf 1499191)) (lf 1777753) (lf 963877534855512118)) (node (node (lf 1237015) (lf 88521021857818) (lf 1237015) (lf 1237015)) (node (lf 466993) (lf 8781397854696597929998) (lf 466993) (lf 466993)) (lf 14967038111) (lf 7600977371862391160848)) (node (node (lf 122606218043535) (lf 891801246972297238) (lf 122606218043535) (lf 122606218043535)) (node (lf 119310502109321) (lf 7748515298953851863062) (lf 119310502109321) (lf 119310502109321)) (lf 1080995317645164718) (lf 8855392002071987912728)) (node (node (lf 3892690988) (lf 7231763262812585050120) (lf 3892690988) (lf 3892690988)) (node (lf 5436465169) (lf 909817292601770020) (lf 5436465169) (lf 5436465169)) (lf 3490079) (lf 1144000075715805212))) (node (node (node (lf 42333143965709) (lf 8855256906177794457646) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416639129) (lf 909834881834975244) (lf 12416639129) (lf 12416639129)) (lf 16711884953) (lf 7822104113566684741648)) (node (node (lf 963870386017198214) (lf 88519813808136) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1630403) (lf 909805197973864462) (lf 1630403) (lf 1630403)) (lf 1810649) (lf 7379400274593406222360)) (node (node (lf 1351717) (lf 747687708901818404) (lf 1351717) (lf 1351717)) (node (lf 120410282221707) (lf 7453223280784909303834) (lf 120410282221707) (lf 120410282221707)) (lf 2031796) (lf 7895918118056491204636)) (node (node (lf 4228243495) (lf 7305586267904576503816) (lf 4228243495) (lf 4228243495)) (node (lf 5839167571) (lf 909818392113397798) (lf 5839167571) (lf 5839167571)) (lf 3490121) (lf 783713204902936606))) (node (node (node (lf 96216999387275) (lf 927841587118587958) (lf 96216999387275) (lf 96216999387275)) (node (lf 4094124061) (lf 127551268519948) (lf 4094124061) (lf 4094124061)) (lf 8191345281055680184474) (lf 7379409277394614468624)) (node (node (lf 50031738724379) (lf 10805493772) (lf 50031738724379) (lf 50031738724379)) (node (lf 5235081287) (lf 7305649324896429572116) (lf 5235081287) (lf 5235081287)) (lf 1908841) (lf 6715371531134182948888)) (node (node (lf 3624255527) (lf 945847189870624806) (lf 3624255527) (lf 3624255527)) (node (lf 121509793849541) (lf 8560181047596826542106) (lf 121509793849541) (lf 121509793849541)) (lf 1711438235534327868) (lf 7600842270470639566876)) (node (node (lf 3288719405) (lf 738665113598590984) (lf 3288719405) (lf 3288719405)) (node (lf 14295916741) (lf 7748542346939895201862) (lf 14295916741) (lf 14295916741)) (lf 3490145) (lf 7896134291938117009438))))) (node (node (node (node (node (lf 1138821) (lf 963857189998084126) (lf 1138821) (lf 1138821)) (node (lf 7583703081) (lf 8781397851398063046664) (lf 7583703081) (lf 7583703081)) (node (lf 14295802005) (lf 8781695123058330501190) (lf 14295802005) (lf 14295802005)) (lf 3457393)) (node (node (lf 7600842271574581174410) (lf 9150548930943806783542) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 8389107757) (lf 8781316789903305113614) (lf 8389107757) (lf 8389107757)) (lf 6241869853) (lf 7379454313390888255504)) (node (node (lf 120409073885339) (lf 738678859104550926) (lf 120409073885339) (lf 120409073885339)) (node (lf 127008023060679) (lf 738671710668357652) (lf 127008023060679) (lf 127008023060679)) (lf 132506789404841) (lf 7527046284777389129752)) (node (node (lf 819750800968704134) (lf 909834887673495620) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1695823) (lf 909811795043631130) (lf 1695823) (lf 1695823)) (lf 17114718431) (lf 9371729701549977747484))) (node (node (node (lf 13355786375) (lf 7600959370658021179432) (lf 13355786375) (lf 13355786375)) (node (lf 1523894) (lf 1071934784021839884) (lf 1523894) (lf 1523894)) (lf 119311441649815) (lf 3506559)) (node (node (lf 28589181566997) (lf 8855401042256591503444) (lf 28589181566997) (lf 28589181566997)) (node (lf 12819325111) (lf 8781343811501069385742) (lf 12819325111) (lf 12819325111)) (lf 8523604055) (lf 7379508356586416799760)) (node (node (lf 8117414157133615939732) (lf 1157516373631746068) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 99135754527527676485877768) (lf 7231862349700968775702) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 69826438094895) (lf 7600959361861928157208)) (node (node (lf 128104984289447) (lf 127554154315880) (lf 128104984289447) (lf 128104984289447)) (node (lf 113813078204559) (lf 8560172045895129923620) (lf 113813078204559) (lf 113813078204559)) (lf 3490065) (lf 7896134290838605381660))) (node (node (node (lf 6198790635083801870468) (lf 9371909852132142661672) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12416639143) (lf 945846087204503564) (lf 12416639143) (lf 12416639143)) (lf 5973385241) (lf 954876383787122766)) (node (node (lf 29688827412503) (lf 725160912994074632) (lf 29688827412503) (lf 29688827412503)) (node (lf 1564861) (lf 8560172033800502018062) (lf 1564861) (lf 1564861)) (lf 778329) (lf 7896161305839299887120)) (node (node (lf 8191210140627843104910) (lf 1071945232067444758) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 7969930299079227113608) (lf 7748542320551616135190) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 13577380161131920359472) (lf 981868289972715544)) (node (node (lf 3288703013) (lf 5534689829625983565832) (lf 3288703013) (lf 3288703013)) (node (lf 7583965201) (lf 1044925281423130660) (lf 7583965201) (lf 7583965201)) (lf 3359031) (lf 7822176178857304195102))) (node (node (node (lf 41784394776589) (lf 7896134300734210031662) (lf 41784394776589) (lf 41784394776589)) (node (lf 16711622825) (lf 909835981346619404) (lf 16711622825) (lf 16711622825)) (lf 12765570287955625000986) (lf 6198808649475800924176)) (node (node (lf 48929945346069) (lf 90170758299660) (lf 48929945346069) (lf 48929945346069)) (node (lf 5100863557) (lf 1044913186795225102) (lf 5100863557) (lf 5100863557)) (lf 1712289) (lf 702645113075236888)) (node (node (lf 99517413531813) (lf 909817295487451172) (lf 99517413531813) (lf 99517413531813)) (node (lf 1679437) (lf 7231871359099246788634) (lf 1679437) (lf 1679437)) (lf 69826975031351) (lf 7600815248872875294748)) (node (node (lf 61027123585063) (lf 6125012661583527231496) (lf 61027123585063) (lf 61027123585063)) (node (lf 117661972979906) (lf 1071947978699030566) (lf 117661972979906) (lf 117661972979906)) (lf 3375445) (lf 7896026205547059920926)))) (node (node (node (node (lf 1597579) (lf 6715398561528040243240) (lf 1597579) (lf 1597579)) (node (lf 11879702673) (lf 8781559980984648679432) (lf 11879702673) (lf 11879702673)) (node (lf 48934106587159) (lf 8781596046065551425610) (lf 48934106587159) (lf 48934106587159)) (lf 3449251)) (node (node (lf 9346855575561) (lf 1144014369366966326) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685107357) (lf 7231799294908138962958) (lf 12685107357) (lf 12685107357)) (lf 6241755165) (lf 8855193839290336739344)) (node (node (lf 981886983952629915) (lf 1157532865903755278) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8486466154191170060422) (lf 747678909923115028) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1117024664621465768) (lf 7895990173451506008088)) (node (node (lf 1384489) (lf 909835987185123398) (lf 1384489) (lf 1384489)) (node (lf 52232104534087) (lf 1044919783864991770) (lf 52232104534087) (lf 52232104534087)) (lf 1056895) (lf 8855256896282189807644))) (node (node (node (lf 11208417415) (lf 900812292772921384) (lf 11208417415) (lf 11208417415)) (node (lf 1515701) (lf 81371779465228) (lf 1515701) (lf 1515701)) (lf 122609976533143) (lf 878288798956634136)) (node (node (lf 99516339626117) (lf 1080980467123880020) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819292335) (lf 7305649321597894688782) (lf 12819292335) (lf 12819292335)) (lf 8523603999) (lf 819734305340571664)) (node (node (lf 17044242358287) (lf 1044923634168954900) (lf 17044242358287) (lf 17044242358287)) (node (lf 128106595147973) (lf 8781388851895389683734) (lf 128106595147973) (lf 128106595147973)) (lf 132507192058031) (lf 8855337958876459368472)) (node (node (lf 128104447385737) (lf 945830694041518088) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092566125297862) (lf 7748524313849688014884) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3424537) (lf 8855392004271011168284))) (node (node (node (lf 7379454317793767399558) (lf 7527055302971760164908) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 105015642742935) (lf 882796790993436684) (lf 105015642742935) (lf 105015642742935)) (lf 14564384969) (lf 5829855753602429288464)) (node (node (lf 100615985504407) (lf 747686057956655112) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548465) (lf 7748524301755060109326) (lf 1548465) (lf 1548465)) (lf 663585) (lf 963849493416689680)) (node (node (lf 270365) (lf 882794047985975322) (lf 270365) (lf 270365)) (node (lf 8560262142083443753096) (lf 8560235088593331830806) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16175145169) (lf 6346391615862070296604)) (node (node (lf 4094009357) (lf 7748299118475156291592) (lf 4094009357) (lf 4094009357)) (node (lf 14027432137) (lf 7748515307749944885286) (lf 14027432137) (lf 14027432137)) (lf 3440961) (lf 6420241643651337650206))) (node (node (node (lf 43432789811215) (lf 954858786836348974) (lf 43432789811215) (lf 43432789811215)) (node (lf 4228341787) (lf 108859570569228) (lf 4228341787) (lf 4228341787)) (lf 14967070931) (lf 7600761199080276983824)) (node (node (lf 119307280507017) (lf 141300398063628) (lf 119307280507017) (lf 119307280507017)) (node (lf 954875284611965122) (lf 7231799298206673846292) (lf 954875284611965122) (lf 954875284611965122)) (lf 16040927463) (lf 7379409281792660979736)) (node (node (lf 98967322140804) (lf 1071946882073083940) (lf 98967322140804) (lf 98967322140804)) (node (lf 42336231399437) (lf 7305793443383040573466) (lf 42336231399437) (lf 42336231399437)) (lf 17114554555) (lf 9371702679952213475356)) (node (node (lf 131404458746023) (lf 8559982879317617229832) (lf 131404458746023) (lf 131404458746023)) (node (lf 46734814781461) (lf 891820486278299716) (lf 46734814781461) (lf 46734814781461)) (lf 3490133) (lf 9371765731446508404766)))) (node (node (node (node (lf 13221568645) (lf 9371729708147047514152) (lf 13221568645) (lf 13221568645)) (node (lf 16174686381) (lf 1071931486024613896) (lf 16174686381) (lf 16174686381)) (node (lf 65426781003847) (lf 1071967769908330570) (lf 65426781003847) (lf 65426781003847)) (lf 3441021)) (node (node (lf 936836693155233928) (lf 7896161336625625464904) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 4228341807) (lf 8559964868217642598414) (lf 4228341807) (lf 4228341807)) (lf 14832853149) (lf 7527046280379342618640)) (node (node (lf 33537051025429) (lf 1044923633766301710) (lf 33537051025429) (lf 33537051025429)) (node (lf 48933166964805) (lf 8560199058696801173524) (lf 48933166964805) (lf 48933166964805)) (lf 1966284) (lf 7600878297068635340824)) (node (node (lf 57727112241189) (lf 108862456643654) (lf 57727112241189) (lf 57727112241189)) (node (lf 61028197523471) (lf 7453232293481722200100) (lf 61028197523471) (lf 61028197523471)) (lf 2105599) (lf 7600959364060951412764))) (node (node (node (lf 22541666230281) (lf 927833890537193512) (lf 22541666230281) (lf 22541666230281)) (node (lf 1482917) (lf 882790193923571724) (lf 1482917) (lf 1482917)) (lf 972895731106496662) (lf 1080971124227833896)) (node (node (lf 954862087519273109) (lf 88519813898248) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 17114325167) (lf 8781388847497343172622) (lf 17114325167) (lf 17114325167)) (lf 14967070879) (lf 7822320286348798918672)) (node (node (lf 86441664369572614550765582) (lf 738678859641421846) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 119310502125705) (lf 747680009434742806) (lf 119310502125705) (lf 119310502125705)) (lf 140203773255855) (lf 7896134288639582126104)) (node (node (lf 8560118009301034123400) (lf 5460875831733246869512) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5436465229) (lf 7748542328248197529636) (lf 5436465229) (lf 5436465229)) (lf 3440925) (lf 9371909845535072895004))) (node (node (node (lf 13624369291) (lf 7896161321232462676012) (lf 13624369291) (lf 13624369291)) (node (lf 3825541145) (lf 1044926379994693644) (lf 3825541145) (lf 3825541145)) (lf 16711885013) (lf 7379382255796850196496)) (node (node (lf 819742003801809030) (lf 945844441561317384) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1450145) (lf 7748542316153569624078) (lf 1450145) (lf 1450145)) (lf 1827025) (lf 6346382606463792283672)) (node (node (lf 1319069) (lf 1044923634571608090) (lf 1319069) (lf 1319069)) (node (lf 6040420427) (lf 6125057707475405668378) (lf 6040420427) (lf 6040420427)) (lf 974931) (lf 7526983236581629083676)) (node (node (lf 103365905588388) (lf 5682272789415183171592) (lf 103365905588388) (lf 103365905588388)) (node (lf 16174948497) (lf 8781541983078813581350) (lf 16174948497) (lf 16174948497)) (lf 3547567) (lf 7379481342685233922078))) (node (node (node (lf 42882966880271) (lf 7896107283534492270646) (lf 42882966880271) (lf 42882966880271)) (node (lf 1564859) (lf 1071972167417741324) (lf 1564859) (lf 1564859)) (lf 120410684874907) (lf 702640715028725776)) (node (node (lf 1269787) (lf 141301337702412) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 675621315885056020) (lf 1630279) (lf 1630279)) (lf 16040911015) (lf 8855148807692109463576)) (node (node (lf 29689901285415) (lf 909818394999078950) (lf 29689901285415) (lf 29689901285415)) (node (lf 12249052440094493458444) (lf 882790197279359002) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 17047437498) (lf 7895981168451274506268)) (node (node (lf 1071961176731410574) (lf 7748371176069194350600) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 12544200349672429617172) (lf 8781596042767016542276) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3408225) (lf 7600977379558972555294)))) (node (node (node (node (lf 882795696851320965) (lf 8855256902879259574312) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 12550856885) (lf 891790796242665484) (lf 12550856885) (lf 12550856885)) (lf 65427317907479) (lf 3359103)) (node (node (lf 29139004497941) (lf 1080973870054113352) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243487) (lf 7305604285601620901902) (lf 4228243487) (lf 4228243487)) (lf 1826911) (lf 7527055287578597376016)) (node (node (lf 85837127663781805736280084) (lf 88520216461326) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57730333745223) (lf 7453178242589612261398) (lf 57730333745223) (lf 57730333745223)) (lf 1957999) (lf 9150404799263056248856)) (node (node (lf 89464347826477860678582280) (lf 111061479899210) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 131405666967755) (lf 747687706016137252) (lf 131405666967755) (lf 131405666967755)) (lf 3514795) (lf 900805695703154716))) (node (node (node (lf 21991843299337) (lf 954855488301465640) (lf 21991843299337) (lf 21991843299337)) (node (lf 34638307581975) (lf 1071941381091704844) (lf 34638307581975) (lf 34638307581975)) (lf 5973401685) (lf 1080971125167358006)) (node (node (lf 30238650343447) (lf 91270270689318) (lf 30238650343447) (lf 30238650343447)) (node (lf 1056825) (lf 747675611388231694) (lf 1056825) (lf 1056825)) (lf 17114587343) (lf 7896125277042280857616)) (node (node (lf 122608365592719) (lf 909815645481811990) (lf 122608365592719) (lf 122608365592719)) (node (lf 128106595131529) (lf 882787998256103446) (lf 128106595131529) (lf 128106595131529)) (lf 1974385) (lf 9371900836136794882072)) (node (node (lf 376876) (lf 7305550239107557474312) (lf 376876) (lf 376876)) (node (lf 5436448841) (lf 8560235096289913225252) (lf 5436448841) (lf 5436448841)) (lf 3522847) (lf 6420223629252828135454))) (node (node (node (lf 42334217707533) (lf 7600959373956556062766) (lf 42334217707533) (lf 42334217707533)) (node (lf 16711622839) (lf 945863679390810124) (lf 16711622839) (lf 16711622839)) (lf 1794139) (lf 7895891089861657165840)) (node (node (lf 963870386419851398) (lf 88520215609356) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1663171) (lf 8560235084195285319694) (lf 1663171) (lf 1663171)) (lf 1810641) (lf 7526974227183351070744)) (node (node (lf 29140078370853) (lf 882795691481792545) (lf 29140078370853) (lf 29140078370853)) (node (lf 981897982156300482) (lf 7748371185964799000602) (lf 981897982156300482) (lf 981897982156300482)) (lf 16644735156) (lf 8043492070646436053020)) (node (node (lf 3154436111) (lf 7748308125674411048968) (lf 3154436111) (lf 3154436111)) (node (lf 6107619411) (lf 8560235097389424853030) (lf 6107619411) (lf 6107619411)) (lf 3539273) (lf 9371729702649489375262))) (node (node (node (lf 113810124955783) (lf 7896161326730020814902) (lf 113810124955783) (lf 113810124955783)) (node (lf 8389107771) (lf 130849803452428) (lf 8389107771) (lf 8389107771)) (lf 1810525) (lf 7526983229984559317008)) (node (node (lf 31887850700827) (lf 725160913396727822) (lf 31887850700827) (lf 31887850700827)) (node (lf 5771952199) (lf 7453223277486374420500) (lf 5771952199) (lf 5771952199)) (lf 66528037642281) (lf 7379454317788934766616)) (node (node (lf 100617059377319) (lf 1044926383820439590) (lf 100617059377319) (lf 100617059377319)) (node (lf 13758980293) (lf 891797396534116378) (lf 13758980293) (lf 13758980293)) (lf 2089087) (lf 7822203199355556839452)) (node (node (lf 3288719401) (lf 7231871349203642138632) (lf 3288719401) (lf 3288719401)) (node (lf 117112149942421) (lf 8781560015069509140550) (lf 117112149942421) (lf 117112149942421)) (lf 3514795) (lf 7896161313535881281566))))) (node (node (node (node (node (lf 1597573) (lf 9371909846634584522782) (lf 1597573) (lf 1597573)) (node (lf 7583703057) (lf 8560172030501967134728) (lf 7583703057) (lf 7583703057)) (node (lf 8117540287063797563540) (lf 1044943973120802886) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3482023)) (node (node (lf 7600842271574581174406) (lf 9371909859828724056118) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8389107741) (lf 666610818095415310) (lf 8389107741) (lf 8389107741)) (lf 6241820749) (lf 7600815242275805528080)) (node (node (lf 120409073901723) (lf 738668412871671822) (lf 120409073901723) (lf 120409073901723)) (node (lf 127008023109831) (lf 7453232284685629177876) (lf 127008023109831) (lf 127008023109831)) (lf 136904835915977) (lf 7895981166252251250712)) (node (node (lf 1035923583082487942) (lf 945863684692525124) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 44535523139655) (lf 8560235090792355086362) (lf 44535523139655) (lf 44535523139655)) (lf 17114718399) (lf 7379517370382741323804))) (node (node (node (lf 10134610055) (lf 7896107275837910876200) (lf 10134610055) (lf 10134610055)) (node (lf 1482805) (lf 78073244532748) (lf 1482805) (lf 1482805)) (lf 122609976631495) (lf 3539327)) (node (node (lf 46182978224149) (lf 963886876812034132) (lf 46182978224149) (lf 46182978224149)) (node (lf 12819325103) (lf 693632415859687438) (lf 12819325103) (lf 12819325103)) (lf 6376054815) (lf 7379517363785671557136)) (node (node (lf 990895282853224602) (lf 882794047583322132) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 99135754527527676485861384) (lf 7305649325995941199894) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 61580100878382) (lf 7822320290746845429784)) (node (node (lf 101716168335497) (lf 130852689199214) (lf 101716168335497) (lf 101716168335497)) (node (lf 131406606491851) (lf 8781532974780047196196) (lf 131406606491851) (lf 131406606491851)) (lf 3522833) (lf 8855364982673246896156))) (node (node (node (lf 7379382255801213173892) (lf 1080956277868068904) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12416639127) (lf 1044925280483049484) (lf 12416639127) (lf 12416639127)) (lf 5973286937) (lf 981897981551394894)) (node (node (lf 47281013456919) (lf 725162012505718792) (lf 47281013456919) (lf 47281013456919)) (node (lf 1564857) (lf 8781532962685419290638) (lf 1564857) (lf 1564857)) (lf 778273) (lf 8855391997673941401616)) (node (node (lf 8191210140627843072142) (lf 88520753332246) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8560226109437932765320) (lf 8560199059796312801302) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16175194345) (lf 1080947481775046680)) (node (node (lf 3288702989) (lf 6051198663690790535176) (lf 3288702989) (lf 3288702989)) (node (lf 14027448525) (lf 1071946879187402788) (lf 14027448525) (lf 14027448525)) (lf 3522871) (lf 7895963155152276619294))) (node (node (node (lf 41784394874893) (lf 927837189072076846) (lf 41784394874893) (lf 41784394874893)) (node (lf 16711622809) (lf 945864778902454284) (lf 16711622809) (lf 16711622809)) (lf 14832853203) (lf 6346382602065745772560)) (node (node (lf 84628054252200188107210772) (lf 141298250317836) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 5637734469) (lf 1071934784559497230) (lf 5637734469) (lf 5637734469)) (lf 9445732885817342951584) (lf 9371648634557661675544)) (node (node (lf 99517413499013) (lf 945846087204503585) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535388921925) (lf 7453232287984164061210) (lf 44535388921925) (lf 44535388921925)) (lf 16712016089) (lf 7822176177757792567324)) (node (node (lf 61026049777679) (lf 7305604282303086018568) (lf 61026049777679) (lf 61026049777679)) (node (lf 119860996235458) (lf 7453376426261984362564) (lf 119860996235458) (lf 119860996235458)) (lf 3391829) (lf 8855256897381701435422)))) (node (node (node (node (lf 106661890015364) (lf 7379481348182792060968) (lf 106661890015364) (lf 106661890015364)) (node (lf 16174686383) (lf 909801899438981128) (lf 16174686383) (lf 16174686383)) (node (lf 65426915254343) (lf 945866980341727306) (lf 65426915254343) (lf 65426915254343)) (lf 3375485)) (node (node (lf 82209907429036952849072140) (lf 8855337977568157040698) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685058221) (lf 7305586271203111387150) (lf 12685058221) (lf 12685058221)) (lf 8389369885) (lf 756683910557270032)) (node (node (lf 981886983818403978) (lf 891801246435426318) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 8486466157489704943750) (lf 882786898744475668) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1080992019110232232) (lf 8855220865286147522584)) (node (node (lf 26940786663461) (lf 945864784204152902) (lf 26940786663461) (lf 26940786663461)) (node (lf 61028197556295) (lf 1071941381629263898) (lf 61028197556295) (lf 61028197556295)) (lf 1056893) (lf 819740902410338332))) (node (node (node (lf 13355901063) (lf 7822347321140702724136) (lf 13355901063) (lf 13355901063)) (node (lf 12685058213) (lf 693636807732150284) (lf 12685058213) (lf 12685058213)) (lf 999917878962176198) (lf 900827138058944536)) (node (node (lf 117110136348821) (lf 1080981566635507798) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819292319) (lf 7453223274187839537166) (lf 12819292319) (lf 12819292319)) (lf 14967070935) (lf 7379535378184181071888)) (node (node (lf 34636696870927) (lf 1071945231933227028) (lf 34636696870927) (lf 34636696870927)) (node (lf 110514274869385) (lf 738672810179985430) (lf 110514274869385) (lf 110514274869385)) (lf 140203907735759) (lf 900803496679899160)) (node (node (lf 128104984289417) (lf 1044909887320064008) (lf 128104984289417) (lf 128104984289417)) (node (lf 8191291231262545068174) (lf 8560181053094384680996) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 3473689) (lf 9371900838335818137628))) (node (node (node (lf 7379454317793767399556) (lf 7379508371979579588652) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 855785096552431766) (lf 891803990382395404) (lf 855785096552431766) (lf 855785096552431766)) (lf 16711885015) (lf 6198790635077291409424)) (node (node (lf 118208171548823) (lf 882794046778015752) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548449) (lf 8560181040999756775438) (lf 1548449) (lf 1548449)) (lf 106390194915959185433296928) (lf 1080943083728535568)) (node (node (lf 270361) (lf 891801247240732698) (lf 270361) (lf 270361)) (node (lf 1663051) (lf 8781596017478249103382) (lf 1663051) (lf 1663051)) (lf 16175145137) (lf 6420178592157042720796)) (node (node (lf 26941055082509) (lf 8559955857719852957704) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174948557) (lf 882796794349125670) (lf 16174948557) (lf 16174948557)) (lf 3473729) (lf 7527046288075924013086))) (node (node (node (lf 43433863553039) (lf 963865986091106350) (lf 43433863553039) (lf 43433863553039)) (node (lf 1414164371881811994) (lf 945866977925742604) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 14967070923) (lf 7822122127965194256400)) (node (node (lf 7969822190145161576596) (lf 108862456250380) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 918844288368394372) (lf 7305586274501646270484) (lf 918844288368394372) (lf 918844288368394372)) (lf 15638257863) (lf 7600770210677578252312)) (node (node (lf 98967590576260) (lf 90170758971428) (lf 98967590576260) (lf 98967590576260)) (node (lf 51132458688525) (lf 7453367395972985421850) (lf 51132458688525) (lf 51132458688525)) (lf 2080986) (lf 6420241642551826022428)) (node (node (lf 131403384938639) (lf 7231862342004387381256) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132995510293) (lf 7748542345840383574084) (lf 51132995510293) (lf 51132995510293)) (lf 3539285) (lf 7600959365160463040542)))) (node (node (node (node (lf 11074183301) (lf 7379517376979811090472) (lf 11074183301) (lf 11074183301)) (node (lf 11879653521) (lf 693632409685573644) (lf 11879653521) (lf 11879653521)) (node (lf 47834326425623) (lf 8781695129655400267858) (lf 47834326425623) (lf 47834326425623)) (lf 3473789)) (node (node (lf 936845490254913678) (lf 8855392028460266979400) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 4228309039) (lf 8781325797102559870990) (lf 4228309039) (lf 4228309039)) (lf 14832804045) (lf 7600833256674315042832)) (node (node (lf 51129237069845) (lf 1071934784021995534) (lf 51129237069845) (lf 51129237069845)) (node (lf 57729259987013) (lf 8560235087493820203028) (lf 57729259987013) (lf 57729259987013)) (lf 1966252) (lf 7822239225953552613400)) (node (node (lf 57727112241161) (lf 945866983227408458) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929465358) (lf 7748380198661611896868) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2105593) (lf 7822320292945868685340))) (node (node (node (lf 40133852274697) (lf 9371873823335123632168) (lf 40133852274697) (lf 40133852274697)) (node (lf 1482901) (lf 891797393312530444) (lf 1482901) (lf 1482901)) (lf 999917878962077846) (lf 963877534318641198)) (node (node (lf 954862087250813060) (lf 10805583884) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 17114325151) (lf 738668412133474318) (lf 17114325151) (lf 17114325151)) (lf 14967038159) (lf 8855337954478412857360)) (node (node (lf 87421577519247) (lf 747686058896179222) (lf 87421577519247) (lf 87421577519247)) (node (lf 128106595147913) (lf 7305793441184017317910) (lf 128106595147913) (lf 128106595147913)) (lf 1144046262788341966) (lf 8855364980474223640600)) (node (node (lf 8560118009301034107016) (lf 6051171642093026263048) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5436465225) (lf 8560199067492894195748) (lf 5436465225) (lf 5436465225)) (lf 3490077) (lf 1080949680798302236))) (node (node (node (lf 111061010333835) (lf 963864886579478572) (lf 111061010333835) (lf 111061010333835)) (node (lf 12416639157) (lf 91267384262668) (lf 12416639157) (lf 12416639157)) (lf 14564368537) (lf 7526956208386795044880)) (node (node (lf 963857191877664902) (lf 1044923633363648520) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 9445588753034933305504) (lf 8560199055398266290190) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 2105567) (lf 6420169582758764707864)) (node (node (lf 1319065) (lf 1071945232335880218) (lf 1319065) (lf 1319065)) (node (lf 6040436811) (lf 7231862351899992031258) (lf 6040436811) (lf 6040436811)) (lf 16711852213) (lf 7600770212876601507868)) (node (node (lf 1433647) (lf 6051207670890045292552) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 891803993603883046) (lf 1728595) (lf 1728595)) (lf 3424585) (lf 7822203200455068467230))) (node (node (node (lf 42884040622095) (lf 900819989354315830) (lf 42884040622095) (lf 42884040622095)) (node (lf 12819325083) (lf 115456640434188) (lf 12819325083) (lf 12819325083)) (lf 14698569883) (lf 6198817656675055681552)) (node (node (lf 32437673631771) (lf 127554154201100) (lf 32437673631771) (lf 32437673631771)) (node (lf 47834058006599) (lf 6125057704176870785044) (lf 47834058006599) (lf 47834058006599)) (lf 15503777959) (lf 711652312329994264)) (node (node (lf 3087335463) (lf 945847186716147745) (lf 3087335463) (lf 3087335463)) (node (lf 114912724082885) (lf 7453376403172240179226) (lf 114912724082885) (lf 114912724082885)) (lf 208915800236124) (lf 7379481341585722294300)) (node (node (lf 8781505959783715618958) (lf 8560027915313891016712) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14564368595) (lf 945863681806843972) (lf 14564368595) (lf 14564368595)) (lf 3440993) (lf 7896125284738862252062)))) (node (node (node (node (lf 9597689991) (lf 819747499480105000) (lf 9597689991) (lf 9597689991)) (node (lf 12483739828) (lf 909805195020582924) (lf 12483739828) (lf 12483739828)) (lf 65426780905495) (lf 3383707)) (node (node (lf 46731190542357) (lf 7896161339924160348238) (lf 46731190542357) (lf 46731190542357)) (node (lf 8523341871) (lf 7453178238191565750286) (lf 8523341871) (lf 8523341871)) (lf 6376087631) (lf 7600842263873569800208)) (node (node (lf 85837127663781805736280076) (lf 725162013311025172) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729259986953) (lf 7748326147769501958166) (lf 57729259986953) (lf 57729259986953)) (lf 69826572574799) (lf 819738703387082776)) (node (node (lf 92919941079177) (lf 1044950573076250706) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912858300559) (lf 7305793448880598712356) (lf 114912858300559) (lf 114912858300559)) (lf 3547567) (lf 9371846795140289593372))) (node (node (node (lf 39584029343753) (lf 9371900844932887904296) (lf 39584029343753) (lf 39584029343753)) (node (lf 65424633159703) (lf 84670314397708) (lf 65424633159703) (lf 65424633159703)) (lf 5973401673) (lf 954873085252239432)) (node (node (lf 47830836387863) (lf 108862456733766) (lf 47830836387863) (lf 47830836387863)) (node (lf 401441) (lf 7305793436785970806798) (lf 401441) (lf 401441)) (lf 14966972575) (lf 7822347307946563190800)) (node (node (lf 7010483411371519295630) (lf 945844442500841494) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 128107132035209) (lf 7453376400973216923670) (lf 128107132035209) (lf 128107132035209)) (lf 13577380161132323209264) (lf 8855401009271242670104)) (node (node (lf 475180) (lf 7748272096877392019464) (lf 475180) (lf 475180)) (node (lf 5436448785) (lf 8781596025174830497828) (lf 5436448785) (lf 5436448785)) (lf 3424553) (lf 6715371534432717832222))) (node (node (node (lf 42334217805837) (lf 8855337970971087274030) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416622761) (lf 1044942872669356044) (lf 12416622761) (lf 12416622761)) (lf 51133398212635) (lf 8855121781696298680336)) (node (node (lf 1253401) (lf 88520618311692) (lf 1253401) (lf 1253401)) (node (lf 1728707) (lf 8781596013080202592270) (lf 1728707) (lf 1728707)) (lf 1810593) (lf 7822122132363240767512)) (node (node (lf 2953117733) (lf 882795697723179044) (lf 2953117733) (lf 2953117733)) (node (lf 927853687049044106) (lf 8560027925209495666714) (lf 927853687049044106) (lf 927853687049044106)) (lf 16644735156) (lf 8855148809891132719132)) (node (node (lf 7449468967) (lf 8559964864919107715080) (lf 7449468967) (lf 7449468967)) (node (lf 49483795300435) (lf 945847189132427302) (lf 49483795300435) (lf 49483795300435)) (lf 3391821) (lf 7379517371482252951582))) (node (node (node (lf 6420178585566483398790) (lf 8855392018564662329398) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4094074925) (lf 5534689832924518449166) (lf 4094074925) (lf 4094074925)) (lf 6241869909) (lf 7600770206279531741200)) (node (node (lf 49480036745243) (lf 725162012908371982) (lf 49480036745243) (lf 49480036745243)) (node (lf 5772001351) (lf 7748371182666264117268) (lf 5772001351) (lf 5772001351)) (lf 62129453998121) (lf 7895963151853741735960)) (node (node (lf 127005875314855) (lf 1071947981584711718) (lf 127005875314855) (lf 127005875314855)) (node (lf 14832738507) (lf 7748542322750639390746) (lf 14832738507) (lf 14832738507)) (lf 14093889002893308837950) (lf 7895990175650529263644)) (node (node (lf 7583703087) (lf 7305658325498614562824) (lf 7583703087) (lf 7583703087)) (node (lf 14295916693) (lf 909835984299442246) (lf 14295916693) (lf 14295916693)) (lf 3539297) (lf 8043735266125826129950))))) (node (node (node (node (node (lf 1138823) (lf 1080950780309930014) (lf 1138823) (lf 1138823)) (node (lf 11879702701) (lf 7453376393276635529224) (lf 11879702701) (lf 11879702701)) (node (lf 1761367) (lf 1071965570885075014) (lf 1761367) (lf 1761367)) (lf 3506545)) (node (node (lf 7600842271574514024582) (lf 1080963974449463350) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12685107381) (lf 5682272792713718054926) (lf 12685107381) (lf 12685107381)) (lf 8389369941) (lf 7822176171160722800656)) (node (node (lf 837756402579759242) (lf 747686058359308302) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 7896134315035445444742) (lf 8560036929110215540756) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 136904835915945) (lf 7379481339386699038744)) (node (node (lf 1035927981128999046) (lf 1044942876494856260) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 44535523139599) (lf 8781596019677272358938) (lf 44535523139599) (lf 44535523139599)) (lf 17114587327) (lf 7822239228152575868956))) (node (node (node (lf 11208351879) (lf 8043681228427855724584) (lf 11208351879) (lf 11208351879)) (node (lf 31339638464533) (lf 891794094777597964) (lf 31339638464533) (lf 31339638464533)) (lf 122609976631447) (lf 878285499884830736)) (node (node (lf 46182978256917) (lf 9371909876321398472788) (lf 46182978256917) (lf 46182978256917)) (node (lf 12819325087) (lf 6125057700878335901710) (lf 12819325087) (lf 12819325087)) (lf 8523604047) (lf 7822239221555506102288)) (node (node (lf 990895282853224596) (lf 891801246838079508) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 114912455614661) (lf 7453223278585886048278) (lf 114912455614661) (lf 114912455614661)) (lf 140203907735783) (lf 7896107267041817853976)) (node (node (lf 128104447402121) (lf 639585914816921608) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405532717199) (lf 882795694837497892) (lf 131405532717199) (lf 131405532717199)) (lf 3375385) (lf 7896161312436369653788))) (node (node (node (lf 7379454313395251101828) (lf 9372026945722454507560) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12819292327) (lf 1071946878649925644) (lf 12819292327) (lf 12819292327)) (lf 8120901657) (lf 131954482577520)) (node (node (lf 47282624069655) (lf 725164211529007112) (lf 47282624069655) (lf 47282624069655)) (node (lf 1564849) (lf 882783600209592334) (lf 1564849) (lf 1564849)) (lf 729169) (lf 954842294161932304)) (node (node (lf 1318945) (lf 738678859909857306) (lf 1318945) (lf 1318945)) (node (lf 8560262138234951729288) (lf 8781559988681230073878) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16175194321) (lf 1143997876692549656)) (node (node (lf 4094009381) (lf 6124985639985762959368) (lf 4094009381) (lf 4094009381)) (node (lf 14027448521) (lf 7305793449980110340134) (lf 14027448521) (lf 14027448521)) (lf 3359035) (lf 8855193846986918133790))) (node (node (node (lf 1171471) (lf 7896161322331974303790) (lf 1171471) (lf 1171471)) (node (lf 1531963) (lf 1044943972181000204) (lf 1531963) (lf 1531963)) (lf 14832853195) (lf 6420169578360718196752)) (node (node (lf 84628054252200188107210760) (lf 91270269943820) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 5637767237) (lf 6051207677487115059220) (lf 5637767237) (lf 5637767237)) (lf 1892547) (lf 6198817661073102192664)) (node (node (lf 98967590600869) (lf 945846090358997028) (lf 98967590600869) (lf 98967590600869)) (node (lf 44535388921869) (lf 7748380193164053757978) (lf 44535388921869) (lf 44535388921869)) (lf 16712016057) (lf 7895963154052764991516)) (node (node (lf 97318524477583) (lf 7453178234893030866952) (lf 97318524477583) (lf 97318524477583)) (node (lf 119861130453186) (lf 7748524331441874059332) (lf 119861130453186) (lf 119861130453186)) (lf 3424597) (lf 9150404802561591132190)))) (node (node (node (node (lf 10000343173) (lf 7822203205952626606120) (lf 10000343173) (lf 10000343173)) (node (lf 11879686313) (lf 8781596009781667708936) (lf 11879686313) (lf 11879686313)) (node (lf 65426915254295) (lf 8781695125257353756746) (lf 65426915254295) (lf 65426915254295)) (lf 3391869)) (node (node (lf 82209907429036952849072136) (lf 8855365006862502707272) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685058205) (lf 7453160223793056235534) (lf 12685058205) (lf 12685058205)) (lf 14832853205) (lf 6420241635954756255760)) (node (node (lf 981886983952621706) (lf 909815644944941070) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1646665) (lf 7748524305053594992660) (lf 1646665) (lf 1646665)) (lf 1117020816129196200) (lf 7379508360984463310872)) (node (node (lf 31338833174565) (lf 1044943976006484038) (lf 31338833174565) (lf 31338833174565)) (node (lf 43435743043599) (lf 7231871364596804927524) (lf 43435743043599) (lf 43435743043599)) (lf 1056889) (lf 7379535384781250838556))) (node (node (node (lf 13356032135) (lf 7896134297435675148328) (lf 13356032135) (lf 13356032135)) (node (lf 1548469) (lf 1044917583901540364) (lf 1548469) (lf 1548469)) (lf 8191327264458147414166) (lf 981891931351760920)) (node (node (lf 810733705035423876) (lf 1144031961553010774) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 17114325175) (lf 7748371179367729233934) (lf 17114325175) (lf 17114325175)) (lf 14967070927) (lf 7527172381168909221904)) (node (node (lf 34636696838159) (lf 88520619114516) (lf 34636696838159) (lf 34636696838159)) (node (lf 128107132035271) (lf 7305658333195195957270) (lf 128107132035271) (lf 128107132035271)) (lf 140203773452495) (lf 9371846792941266337816)) (node (node (lf 6789194545579406164104) (lf 1071931485486940168) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8781650092566125265038) (lf 8781541981979301953572) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 3522841) (lf 8855401011470265925660))) (node (node (node (lf 10403045515) (lf 7527172396562072010796) (lf 10403045515) (lf 10403045515)) (node (lf 3825655849) (lf 909818389160312844) (lf 3825655849) (lf 3825655849)) (lf 14564384921) (lf 6346364587667236257808)) (node (node (lf 100615985488007) (lf 891801246032773128) (lf 100615985488007) (lf 100615985488007)) (node (lf 1515697) (lf 8781541969884674048014) (lf 1515697) (lf 1515697)) (lf 1827037) (lf 5829873772398985314328)) (node (node (lf 270353) (lf 945844442769276954) (lf 270353) (lf 270353)) (node (lf 50033081294923) (lf 1044917584841736214) (lf 50033081294923) (lf 50033081294923)) (lf 16174948529) (lf 6715326497336932417564)) (node (node (lf 11879686309) (lf 8781316786604770230280) (lf 11879686309) (lf 11879686309)) (node (lf 14027432081) (lf 7453376409769309945894) (lf 14027432081) (lf 14027432081)) (lf 3506497) (lf 7600833264370896437278))) (node (node (node (lf 43433863667727) (lf 1080959576402952238) (lf 43433863667727) (lf 43433863667727)) (node (lf 1548475) (lf 111058593857548) (lf 1548475) (lf 1548475)) (lf 14967070875) (lf 7895909104260166680592)) (node (node (lf 7969822190145161576584) (lf 111061479538700) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 954873085387358340) (lf 7748308132271480815636) (lf 954873085387358340) (lf 954873085387358340)) (lf 15638257831) (lf 7895918115857467949080)) (node (node (lf 1368103) (lf 882796797234806822) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 7748515301152875118618) (lf 44535388872717) (lf 44535388872717)) (lf 2080954) (lf 7379472334386467536924)) (node (node (lf 855780697969049742) (lf 7305649318299359805448) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 12544200349672429731860) (lf 8781560013969997512772) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3473755) (lf 7896107270340352737310)))) (node (node (node (node (lf 13221666949) (lf 7822239234749645635624) (lf 13221666949) (lf 13221666949)) (node (lf 16174686377) (lf 738668406630367244) (lf 16174686377) (lf 16174686377)) (node (lf 65426781003799) (lf 1071972167954841682) (lf 65426781003799) (lf 65426781003799)) (lf 3506557)) (node (node (lf 936845490254913672) (lf 954873080487510088) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 4228309023) (lf 675618017350172686) (lf 4228309023) (lf 4228309023)) (lf 14832803997) (lf 7895981161854204739600)) (node (node (lf 33537050976269) (lf 1071945231530573838) (lf 33537050976269) (lf 33537050976269)) (node (lf 40136939708425) (lf 8781596016378737475604) (lf 40136939708425) (lf 40136939708425)) (lf 16107798700) (lf 7896026202248525037592)) (node (node (lf 31338833158153) (lf 1044946175029739594) (lf 31338833158153) (lf 31338833158153)) (node (lf 100949364644900102929432590) (lf 8560036937906308562980) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2105585) (lf 7896107269240841109532))) (node (node (node (lf 40134926016521) (lf 7896161319033439420456) (lf 40134926016521) (lf 40134926016521)) (node (lf 12148056213) (lf 909811792090447884) (lf 12148056213) (lf 12148056213)) (lf 999917328870719638) (lf 1080971124630487086)) (node (node (lf 954862087519248516) (lf 88520216551438) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 516129) (lf 7748380186566983991310) (lf 516129) (lf 516129)) (lf 17114587351) (lf 900799098633388048)) (node (node (lf 105014031999119) (lf 882794047717539862) (lf 105014031999119) (lf 105014031999119)) (node (lf 114912455598217) (lf 7453367393773962166294) (lf 114912455598217) (lf 114912455598217)) (lf 1144046262788341934) (lf 7896161310237346398232)) (node (node (lf 3959808045) (lf 6124958618387998687240) (lf 3959808045) (lf 3959808045)) (node (lf 7583965263) (lf 8781559996377811468324) (lf 7583965263) (lf 7583965263)) (lf 3359007) (lf 9372026939125384740892))) (node (node (node (lf 24740957921293) (lf 7896026214343152943150) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416639145) (lf 891820483057057804) (lf 12416639145) (lf 12416639145)) (lf 16711885001) (lf 7600743184681767469072)) (node (node (lf 963870386419859607) (lf 1071945231127920648) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1614019) (lf 8781559984283183562766) (lf 1614019) (lf 1614019)) (lf 1826977) (lf 6715317487938654404632)) (node (node (lf 1319057) (lf 88521021767706) (lf 1319057) (lf 1319057)) (node (lf 120410416455883) (lf 7305649328194964455450) (lf 120410416455883) (lf 120410416455883)) (lf 2031828) (lf 7822131141761518780444)) (node (node (lf 3288719399) (lf 6124994647185017716744) (lf 3288719399) (lf 3288719399)) (node (lf 50033618231379) (lf 7748542329347709157414) (lf 50033618231379) (lf 50033618231379)) (lf 3457353) (lf 7895990176750040891422))) (node (node (node (lf 42884040736783) (lf 8855364996966898057270) (lf 42884040736783) (lf 42884040736783)) (node (lf 1532059) (lf 1071984262045827084) (lf 1532059) (lf 1532059)) (lf 14698504347) (lf 6346391609265000529936)) (node (node (lf 50029859676187) (lf 130852689133580) (lf 50029859676187) (lf 50029859676187)) (node (lf 47284235075655) (lf 7231862348601457147924) (lf 47284235075655) (lf 47284235075655)) (lf 1071984270166769830) (lf 9371657641756916432920)) (node (node (lf 3624206375) (lf 945847192018108454) (lf 3624206375) (lf 3624206375)) (node (lf 14027432139) (lf 7748524308352129875994) (lf 14027432139) (lf 14027432139)) (lf 1711438235534327868) (lf 7527055294175667142684)) (node (node (lf 1450033) (lf 8781388844198808289288) (lf 1450033) (lf 1450033)) (node (lf 14832804051) (lf 1071964471373447236) (lf 14832804051) (lf 14832804051)) (lf 3473761) (lf 7822347315643144585246)))) (node (node (node (node (lf 10134560903) (lf 9371765736944066543656) (lf 10134560903) (lf 10134560903)) (node (lf 1491124) (lf 945833992576417804) (lf 1491124) (lf 1491124)) (lf 119311441748167) (lf 3408255)) (node (node (lf 46732801155093) (lf 8855392031758801862734) (lf 46732801155093) (lf 46732801155093)) (node (lf 8523341855) (lf 7748326143371455447054) (lf 8523341855) (lf 8523341855)) (lf 6376087583) (lf 7822203192758487072784)) (node (node (lf 85837127663781805736230924) (lf 725164212334313492) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 57729259970569) (lf 8559982887014198624278) (lf 57729259970569) (lf 57729259970569)) (lf 69826572574767) (lf 9371765728147973521432)) (node (node (lf 128104447402149) (lf 115459526410322) (lf 128104447402149) (lf 128104447402149)) (node (lf 122609439695047) (lf 7453367401470543560740) (lf 122609439695047) (lf 122609439695047)) (lf 3440913) (lf 7600977378459460927516))) (node (node (node (lf 39585103151113) (lf 8855401018067335692328) (lf 39585103151113) (lf 39585103151113)) (node (lf 11437260579666835849238) (lf 882795691481792524) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5973401625) (lf 963880284506996808)) (node (node (lf 47832447000599) (lf 88519812939784) (lf 47832447000599) (lf 47832447000599)) (node (lf 1056817) (lf 7453367389375915655182) (lf 1056817) (lf 1056817)) (lf 17114587295) (lf 7896134284241535614992)) (node (node (lf 8191075032088930599054) (lf 1044923634303172630) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 128107668906121) (lf 7748524306153106620438) (lf 128107668906121) (lf 128107668906121)) (lf 13577380161132323012656) (lf 963853891463200792)) (node (node (lf 475182) (lf 8559928836122088685576) (lf 475182) (lf 475182)) (node (lf 7583965257) (lf 945846089620799524) (lf 7583965257) (lf 7583965257)) (lf 3506473) (lf 7379454321087469649950))) (node (node (node (lf 24191134990349) (lf 900815591307804718) (lf 24191134990349) (lf 24191134990349)) (node (lf 12416622745) (lf 1071964470836232204) (lf 12416622745) (lf 12416622745)) (lf 52232909840411) (lf 684626316519211024)) (node (node (lf 13745439023113) (lf 88520752545804) (lf 13745439023113) (lf 13745439023113)) (node (lf 1613893) (lf 945833994992893966) (lf 1613893) (lf 1613893)) (lf 1777873) (lf 7895909108658213191704)) (node (node (lf 3489988645) (lf 882795695575695396) (lf 3489988645) (lf 3489988645)) (node (lf 981896882577490058) (lf 8781388854094412939290) (lf 981896882577490058) (lf 981896882577490058)) (lf 1736884) (lf 6715371533333206204444)) (node (node (lf 4228243471) (lf 675614718815289352) (lf 4228243471) (lf 4228243471)) (node (lf 120410953392339) (lf 8781695105466144456742) (lf 120410953392339) (lf 120410953392339)) (lf 3359055) (lf 7600878300367170224158))) (node (node (node (lf 7600770206283894702214) (lf 954863184882860086) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4094074909) (lf 6051198666989325418510) (lf 4094074909) (lf 4094074909)) (lf 6241869901) (lf 7822131135164449013776)) (node (node (lf 49481915793435) (lf 725164211931660302) (lf 49481915793435) (lf 49481915793435)) (node (lf 118211393167559) (lf 8560027921910960783380) (lf 118211393167559) (lf 118211393167559)) (lf 136905372803303) (lf 8855193843688383250456)) (node (node (lf 127004935774343) (lf 91270270599206) (lf 127004935774343) (lf 127004935774343)) (node (lf 14027432133) (lf 8560199061995336056858) (lf 14027432133) (lf 14027432133)) (lf 14093889002892771967038) (lf 8855220867485170778140)) (node (node (lf 3288702993) (lf 7453232278088559411208) (lf 3288702993) (lf 3288702993)) (node (lf 14564368581) (lf 8560235114981610897478) (lf 14564368581) (lf 14564368581)) (lf 3375473) (lf 8855392005370522796062))))))
set_option maxRecDepth 524288 in
private def p20358 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf9421283f709c934761f482e69a37116c20383e69a33119423584e49a2f0fe41f14d1589de07a4689c1a30309344611e8178865b004c1968c889a1f07840dd4d0d80263222684c4ed1a11342e2dc82c08bc317842fa4d0986560c2a10ec22504ce0872683c45b06a534160ed81ba9a070c7417d4d01831605a24f2c31f13c933fe1c7835099fb037c063427584de0882138c27104ea0b5267dc2ad028933e611a8cba99ef104c20b8b2499eb0fac1734cf383320572678c1bd02c231d61338c7499df07b40c24ced83aa06ea675c18b009133a6045806299cf09241114ce58492326a671c2d709d1338616c8c6499bf08cc65d4cbd87060d4265dc277044132e600c816c9967013c6134cad86a20c3c1b182ec99570cb4652c023008931d6112822091d70e3c17e47098a7e184630185f484530a3411441198296046208fc14b023d127e241849e8c17110c65945938b2632aa08dc14b0235181647587088bfb110c65e45778b1a15da2fdc591195917de12e8c74823b052c08e457d8b1615f22bfc58b0afd02460a780908a7b164429e45438b22150a074c14d01d1039e0a680e68aeb16342ba453f8b2214fa2ecc5fb0bb116e62fd85b88bc318142f045e78c16179a2eac60b0ba9177630885dc899b17f426645f58bee13322f9c5f5099917c62f984cc8b9f17c426642c18b9e0b02047c14f011d04ce0a4813299430efc65d4c818b2632e22cac59519010bbe00c82ee992716446504597805a324a174c3cb05d1025e0ab80968127055c049412382a6048a176c2d705d902560ab80948243054c090435d85b60d720a2c151028905060a881408aa3165c2a842f185ae0bc21f1c2dd07c50f8616e83e085d70b5c175430b85b20c2a183c2d9060d0c2616c830887cb0b741f243e785ba0f9a1adc2db06b50d8616d836081e3055407840ed82aa03b21afc2db06bd16262c985888ad316542b4413f82a204fa0a1c1510285321e16b8ca498e70a4464345bd8c1616f22e8c2c1099a31cc2e845d38582174c2e84c99826a3262667c01700191f8e0158cce8d531f8c03586a899bb09dc2b74c498042312266dc19502ed3366010800c99af01b4037868099ab076c0bc4cd38382059a664c0251991334608880fa999f092406d4ccd882a0bf2665c38306a9332609a80da998f107417e4cc583c206fa661c31505c5330613381be997f1a6c35c806f0cf51ac63e986b0809b04ac03b404b809a00040254cbd8296027412980e89977164410184fd0a8532e62588588868f12dc2164345868a137c1a34cb78796124427245418b221502093c153024d08a616a822903a532d606d80d7003e097c0784577850a15da655c4bf056a1622652c0131949176e012807c8b431334655813281cb13342d080e48b4b16942e985da9967027424485b08b47181c2bcc5fb0b45047e2468579023d307e21480d48b9b0b64009832d05d9046e2468285023516d62fd85b48b770b6460f459d8b3a16ea2cdc5cd0a85046e08d85798b6a166c30b857899630f7c2184caf87be10122d8c14d0b6116ae30585aa8ab710142ad45cb8b960b0230ec5ab0c16167a2f5c59b0bd517162ce85c48b8718742e1449f829603dc24f881f903e0472656c1fd0a85047e142811e811b133404685990bed32ae2db85f08b4316ac30585f48b3316642d04ca98bfe16de30e85b6993b32742f345b181d216c408f4ca787d20b92652c33b05d9328e2ce85a48b6316c430885a88c07166430145d78c0a175a2e0c59d0b81328610283c30a85183e308860e993f08942ac4c9d8c16184a2d7c59d0b5d326e13b82229933013c0874c9784ee041a64ac4f1061930b616e8c2c992710a41864c91809e0032647c59309761392186c2d906193236155820902f607ba092c1530249322e1f1847891d701b403586e890b723a447582d489ab135426b82d485d30ba424a83808a13142427447098dda01a438445c98b920b023f6c0c10e251f4e3f6806d00d61f4a3f6c7ed00d2216a644c2d705dd31ce2ce85fc903f13342d886110be5202e40f829d101504666398118990f054c24c81248bcb18442f245f98b3617e42664c8582a6125c092461b8c3a186a641c35708f1320622b856898ff13d42744c7d880602c263dc273048e088a472c8e511c60b5263cc20f051a058c0e94c7789de13a263ac28d041e0b52639c5b50582166c2e749239242248c16a4c7182a205543734c6f85ba0fe41f24c6d84ce08d411040ef88aa03ba635c36306a131a611880ae98cf08cc10f40ef82aa03ba09ec151054e04f2632c4f109d1318e12a824c8b03162c25185808b8f18742e34c5f85ba317a62cc23918b131862c585808b9b0b0430186050b99317e1fd83e498bb17fc2efc61d0bbd316e0ed817498b3099c1114c5783b606fa62ac1c10379314e00e807e98a307540df4c4f8b2615bc1338597189b06f40e0851498970c3c17c4c4980260032610c0131841311e16d84e881ff044407f4c458a46147c43b4c43803e0032620c01f036530fe0ee81ba987b0dec2894c3b862a0be261cc111014d30de1fc8556986b0d8c1a94c3384ce306a618c2dd09d130ae6158222985f0e341aa4c2d87f20bc2615c23902f130a611e8176984f00940064c258322057a611c11100c9308600e800c983f10a41f34c1d871a0bf260dc1dd037d) (ReplayFast.packedGroup 6 0x284387801a8233055c0aa86531be6067438881510dd637c4383817b0df6080402588bf05a2054c16682d30592237400a80b311ca086c0cb872101ea237400a88b5000605440a982cd05a6238408c810704fe0a0410d81d3109906766f9800109c2135c0ab815102aa08e406988df033a062c0258187117e13d447c843511da10746f180330e4d0676000815502a208e406988df1bee37cc657819d002a22fc6db88dc995f00040aa81510472034c46f8de711d20b4416682d3059223946fe88bf001e23746ff86eb0e5203043938caf0e4a02840af4dff813a0b926fecde711d20b2416982d1059a2394018801b1bf7057c6fcc15502a6089465380b29bef05440aa87bf01761bea6f9c00105a2055c0a882cd05a60b240aa88e71be6012c45f8df711ba005447281910d061efc37d8df102e608e405d80d311bd37c6000800302ae05446f84df782ae05546f9804b117e379c16882c90132006c6fa8df7049a37e43948df302ae05540258de70132006c000815101aa32bc39280a10e1f08cc3874caf89c21374657472982aa0544375800302a6042439480f711c137e66f9815702aa012c45f88e71bce026400d8df5013637e401981769bf3055c11986a29bef055c0aa88150e2200cc3524df58472319a6f9c8e7000205440aa8def0472034c46f823d11f137c60ea806900fa236a6f7c18b02ed37b60ab815302aa19a436c80330ec237a40ea8deb047205ec0b988e69bd705540a986d902a21d4400080d30f0a02ec46f4de982a605443a881570cd20004001807d1bda1dd26f3c013117e0b2416982d1059a00644728de9031606446f388e69bd3004c45f801711ba37a406f8dea9bdb01a446d4deb800205540a888df01a608e40bb8da69bd3004c01f88be9bcf0b2416982d1059a0064472801702de00140008de7033231dc47a4de5800237926f3c8dd02aa1bec6f2c0df1b4d35c610d80d299330c7c18a88ce8927097412a8186810b123c2568d708107020c0038084824f013c09a8c99020e124c0934335866a008c1844de38d0202ec32d4de192e608f449d4ddf872630ea30ec20507861502296c2d905b614b41e483aa886f18740474433886e13442194ddd80d20a6c0994ddb85b20b6c1e383ac9bb3007c06d4dd79bb2088c09ec13d054e050c2138dd69bb30ab406881431baf12cc1f34dd58312061c10f8223054a082412e822f05a911462288449061507460e881cf05a9374e15784b70b11374602883a306b9112e27a802f1b2a0c34225834a99df009c2798cee9b9f13bc2864dcd874e0d72125c02b049606226e5c0df014537260c382ab04aa313a65bc4ad196d371e1b582e69b8b12640934dc386c6018224bc497024d370618f82e29b7f112421a4d95805e36526dec3d10aa136ee017830c9b730c5c17142b989760ae26a4c4f51a9136de06f803e9b6b12bc25a83e69b6711c41f34db1834e14ca6d7c3d30432025265bc44b196d0de6248838086530de419484e4828b095c6d540d1855a034425c81449b5b0e441aa4dab841e0a2416a4da9926623146cfc15702aa00846cf4da791ce357446f4da5923a04444984da3929204444904d9f8022367a6d0c111118535760a881551ab9367e0ce804298d300540a9815518d13676187804a9b3708f437c4d99802e02c26cbc15302aa02c2377c15702a20554399865b00d61bba6cac4f50611364e28c8515079a15426c8c449096a13926c7c00105f600fc0bb840701ba08e406c4d8d88e20d7a6c5c2a7096604140a04d8980a20d7a6c3c44d0ad132c62248cb09b0b0dec1ae476f88b2099407846918ede016402e86908edf1dbc02d86689b0711640764d8189ce142a6bfc47107c935f62a285148a6b15142758539056614d229cc4eb0a8a14e26bdc491092a0f92698c5450a2d313e6278d30865f313c1974597989e165a68ccc4f1a3109c66278270996f313c65b4229989e08a22fbcc4f0bed139662784e485ab313c16a4d7986c60e0c1ae4d7787460d826bac29f0afd35ce255829f0ba11d3e3ac80bb0dbd1b5e3a780bd0dad35c61ef84788d271f343498d6f80d60d4213dc27b0ba135b63de8819017a1be26b5c7c5105e01ac3444d69834e07c26b3c38305f935960e081ba9ac700bc1854d6185b213a240fc14b0502017440f4d5f832605d26aec24901a5356e11c8225043d356613b84789aaf062c0ae4d55832605da6a9c00f0019354630785f09a9f1c6405e87e48c43180c31045338042061215cc5330b11085612d8568824b082c04a4093829e17d42f985990b56023c15c80e88093001c00180950126085402441218242049414780b49a9b01440064d4b80320bb26a4c02f0311242e484890b09c9351e23a83e4986730cc1104d458416025a6a1c38d06a125064a0893f05a9113e22780f08b93183c2e44d4187d2116c1f24d3f80da023a69ec231044134ee1f483e29a7313ac2744d3788ea0f9a680c1c11a0134d611982209a6705040434d31851a081c16a4d2f89e20c22479c8f311e20b524a8c951129e0b52116c22d04e934a62778d289a5b0c5c4f54d2b88260bea694c19f0309349e27683089a1b0cec68645978852165c18583c706160f9c1988d189a4b15c42b782af1901348e1c78cad995a0be2189c313081a0bea690c45b1869347e1338572865f0cbc1988d1907ce)) (q (ReplayFast.packedGroup 6 0xd4a60fcc1f191e0d8212dc25504b6156265bc2f1196e0f9273ec553147939ee2a98a249833154c60c4e7989da13a26e2c1c91a0901ee03d810e815702ac6e24d0b852e342a2f2c4890bc90ef60a783bc8e131644384459b8b22166a2cbc02d0b2d03be02880ee823f163408f41fd876e07f2655c0131955122e029848a9c7b014c71e4d5d80563572490c15502a602c44904e7789a211e2031c03700c539d616d8c769c3713bc0d38e1a9b9300140048dc8861301441d18029061139ce1ab85169ce308940b04e6f8a2639b6293856c9cd708f466a4e6989e6304a733c225187137262778dc884ff0c3c0aa8157008a09fa0adc15b014d364e2b8856f1b260b1c6404e658a8a1432730c2b50b11384e2af85591c26398272ece5d0ae1398e0e481bc9cc3114c2024e5f8b1215b2064c12b01910c2618480ef06190406095810098c3154c5dc459d98c204cc2ce86249a03077468040ef85720e8c0778dd09bdb07046f64d01837634040ba433587520cd26e4cd29033e05ac6e481689cbb15b472dc2a90b1139662af85571b0f09846c34e57872239526a4c1d5047235222eac30f1c7516ce2ea85b29cab07840264e5389ca34641fb83e0891711dc1af437389160dca728c55316d1393e2a98b609c9b154c5814e4b863a037c0ca803e9c9306540ba415d83260572723c38f06a939162a98bf09c870c547124e418392058225ec4bd028138fe0c98de494c3154c53045af8b5e18622e0c19b0b82182271bc3151c6d35e618a82f91af2330a71ec47706c138ee1b182e29c730e4c17e49f5862a27d26fecdfd008938de1f582e49c6b0c5c17c4e33899e136c1d54beb8aa62faa718c20b05a938be1c18ccc9c5b154c5d842b185620502715c46107b938a65608e278aa62b1a712c41505f5388e224840489ab0b5426a84e1085d38860c9815e9ae705246b941238206048a70fc2a305a9387618b82fa85170a8c1528d4882470a2c0914e1b8042061a54eca9d15460e3454d40ed84b203b270cc15502a602ba198c41f0662358a6dacdb50759314e1d0836118a60d7270bc249043d38560ee8d5e9c27123c24a835e9c230c5417d490b88e2363448583609c1f11841a94e0d862a0b92705c36305cd382618b82e481df32dc1b040b7815e03bc05b4dfd861e0b8a1b9c14f06e535ce2c58d729a17053468545e5888617921dec5910779166e0a7859a8e13053c384481f8916207a2cbc4ed0b2d0ca61938328823f0a1408f450b89d6142a0fec1fd1bf9177628d85dc910b0dec442411b8b1a046a6fbc3c31bed381e00b8403191132c62568cb08aef12342bb4291852237120cbc02d032d0ae602882b89b7713d46dd452d897614b219ac4ed0669358e27a8d629b0709946c14e05863e0b9263fc2d918fd17361bd85cc8a1715142854e0389e600ac0f481889c03107417d4dff840e07ba281c2170a0614a26fec5210a81184629785888bcb027407483f30bca16a2266c4cd1946023a2eec16f02a2054c16982c900ce07940fa874c8b3708141e1859a890312042ba43bd878618446494373877a01642f885dd06e537ee2758ce29bf30b4c16481ef09e607ca295c4e305a60b24295855109de07c26fbc2050a7d1c2610283c30e1137a61198de90ab137ce0d581689be3154c4ab4ded846605b26f5c39106a135d62558d749bd3138426b82d1059236442b44d0b817609446858132814302841734de7892215c26f2c1c902b902a612f80a91b6f11540784da783c214926c8cd390b1134be1088096995f0ffc20084e4992b0dec1af4c53992a32dc697430b86160f1c1864c1f86be0f141b045298a520f242a84145854605b40a2816a92170f146bd83e71b220f92177c2d705dd22166c284af06bd0cae276832b0a1922060f8807c909b08cc0b5480582ae054416982c9010601fc01381f0900305440aa8881100202ec39e475182a20554442880501761d02397c0d301ae00b421647298aa623e2387c55312351bee012807e8d5b104c20a89448d4b055c0a88c528d4713840ab84e302aa010c025801306810ae60ab815100520e8c03f427f929a0c5c463419d918a0644499419782a2055460f41818466157a0bdc4e109ae138c26e890b07d6244208cc2d1059a0b4c16488f307d623a207ac4e109ae13d421a409b9bce05440a988e90232026c3a88dff02ae054404d8679023206046f388e905a20b3416982c90d46237204dc1191bce23a4168815702a60b3416982c904fe026c07a86691bda060445f8011032d026e13f811902ae054c0bd86690d5a067404d82b90d4905ee08c8df1030205ec4738df31bd608e40b94197832e23920bdc11904fe379c474815702aa1bec45f804b1bfe37a40bd8dea8df705bc13f8de5023109fe08c8de711d2237400788bf1bda03d413f818105920b4c16882cd0d4700546fd88e484ff237400788bf1bda06740ab86a50d5a09fc15cc21b0d4509fe6f38df911d1065e172809f02bd06060ab8155031600cc02588be823305540a981190db103d6001815102a6099c07a810711c104666f9819d02aa1c440ab865302a21bac6f8870703021ca40b7800109c2135c1648d5d1b4e23e40cb84351962365408c82b9053e1cba0cbc1550e4e0c2c20e88ec8233055c0aa8df3033a1c4432981510dd637c4383817b0096379c39281190132) (q (ReplayFast.packedGroup 6 0x17433b806f0d1d3a9e0ab815102a6199c03786609d4305440a9805b00d601643a54d298d2a0164756469582ae054c34a805d0cd5216e16882cd05a60b2445f88ed062e216a4cbc8d1132e262a0b1cea702c634a463f8ea100063ada439c15102aa1fbc38886eb01821c9a3f7c7ef10e602f43ee47ef817e02ec3f74ea79a52135c0a8815309ba3a9c23c8eab809e325a753c16318fe34a40b184d71d42002c7598e5c9beb013c0844d2982c631fc0b18d5d1a5237d447e893b127224f41c786ad05f937d67538c6902c6357469484e109ae10d427183ad1b3e3aac6fa8ebf91b23af62a988d29beb3aec6348df5125223ac47d4df59d7637d467e4ebb882a10744cf4eab919e24344c98927131a037c20b86ee9a53058c26b84e3075a3a9c6948eb690c7234406f89288d7f135c27183ad02ae054416982c903e63aac3fc86bf00d2218a74ece9d12753ade16e81631d4e2134119817d09d134a616e8d5d18d2367c27084e305a60b24000801902ca0d0c10f82391d6607cc69489870ab6243447e891b083a366a4c3c9870fa62602759c4f309d1366e47e88c119fa23ea4cbc99709c2135c27182f3063a0eb41a4855a8e2f1c6c38b85610e3d235e1338c548a630e3c48341639b363a9c46b84eb0a62001c00181c102ae0554759804302c63a6c1104eb385a20b4c75949878fa6261c18e88cc88eb09dc23a857091af235c0e08eb70376076c0f0897c9d5726644c58eab132126661c7839313313ae605e82fc9d6f055c0a884d709c60eac16982c903e2020c75b89069b37366c2984eb7987e245a6cdc00b09d1341648b8c33120d14c62988d05003a00240008d9b1d4e0b4416984e909d63ace0d9884c8a6334146cd81c102ae054403e807f03aa14c4759857104ce06e2759c4d709ba3acc61884789d6705440a9810718623562758c1d502f135960ed815702a2055466a81750472062c06b8eb1080e3acc4684d059a0a243c4b981db1ac93ace17d8039006e1942758c15702a20554008804b00860c3c00f82fb12761ba605f80c10dd1341646b84d709c60eb41648dff1d4e07040a881531a0a3acc1b188db06d6242400c82f11d6206f413381069d63070475884d709ba021468b84789d67341c0e08eb18ae23a6e13381bc9a0b070474d838f1a0a25c274dce9b06a23ab40e080591a0a239a756c15102a61de403487549d37055c34e81db12e20d441b188e706d625bc00c8c4b05d9366e26b84e311ae0eac40282d3059207c40e0815702a6366c74d8eb1132225f448b88f7071e076c7564eb19d360b4c16481f102ae054c7558d0f120e236c0ee8ead8ef2016434e4e9b9d3624346f589909b3725cc682890e91af3a9c75682d903820b440ab815105a60b240aa8c6909d213b427889a103e225f449689a51a0a245c014808300fa0c041828003008a035446b81b3049a250c06f81951b353ab675381c11d5e3acc758815702a20b4c164851b03e2020c75682d902a2055406a8eb5860a13a2758c1c11d5e3ac2759c0291d6330fc4834d5989ae13746ac4eaf83c23592756c2d1049a319a280c5010a253aae1c68391121914260aa80450a12010a6afc1db1abd3aa602181a706813a9e16682d303a5355e0ab815505c60c3c6ab804a8df7055c0a886fa9d4b138c26e83809bd306640ca89588d33235466188ce8c23135c27184ed09d60eba2cac70f122105fe16f84d709c61374164838102fe0d5c62386110ad905fe0bf82cd05a6137427182df0702074c2ca800306c2059463482df08e2384a2cac2db001a0d646f4856c835700e432c417f835605fa2adc15702a21a620bfc2d3059a074c16f817f0ab6000427084dd02c638642ca84050301165661885070ab1156e000884c82ff000416982cd03a60b7c426800109c20b4426e82d30366058c0bf8e19186215a42ad41ab89ba138c16f838105b60b3416981d306c606ac68e815702aa1654156804a8b2b008c27084e3068213a4282855683570b3416981d300220b440ab8155008a010c0b181ab0b2a1562751c43507c5353616d8d4c99330e9c0f847d39932235418b898e8d630e4c18b86b08d331f4c358869900de19e2358c15702a21ac2750c4d702ae0544271802700fa01fc0f683aa9d3f116c13385709d3b250c6f588fc9d3733fc6a189169a9b00746a6417d82fa087a2aec2330ab93a6665a845501ad3a5e00c8e911b5605b274ac3e707ca112425a8434841301440434187830e08240c44e938342079c2994e318b12320425b83e6855b058c2af413f855a036409f46218282050c2a0c02501b1131600f80d2857b0bd419142b789960af415b84c50a3a1504310857e89330b6c16b85150a3212641e6838085570aac7184e1f879e0e020a2c21103a503461198144815b086c1f383e5015a042c086804f01a1125e147849687ef0fdc1f24dd5832a30a212ac2551c3d321627380091ba9092e0ee817483d715c42b784b1091e11e205ac1eb049502be0578c8501693a2667e8239043e08947444e91803205aa747c23302cd318e5958bc5083a2eba312c22318c6088225ec07d097a02021e9c3d30aa117162e286249d1b00ac1248182828b05141104e8b8abe155c22b82610ad13a2606f80a49d0f00b421180f101a53a1618e82f89d07123c22484ad09c93a0663c850c996f32dc6444e7f86d6) (ReplayFast.packedGroup 6 0x7bc65e8ced010507be281834d02c6026c0ab815109c6137447e8e9d03de13cc67183810d2507be04d88fd069a058c0ab815105a60b2449a81ef03b61a3c6b787ca8a07026c46f834d02c6055c0a884e309ba072449985150a320e04671896b0a56140c04188fd127a026c1c78391127213c44a1496b8032058c0b4494f81360dac1ae893a927b026c1bd83511275239e04d88e712391e460a881530f21041e0a88153020d0d26239834882e7044404d80fb00be022c0348da902e624d2473cc391261041e02781068f2311cc394c05302111c6e1c18c4a8df71c6c05e88828d77026c4a58909020224da356c15702aa012c04d82d1059a0b4c16488c5126a250446f88fd0d5a065404586828d5b026c16882cd05a60b244628941063e24da0d8c2d102ae0b4c0aa81b30362008c00880448a13055c284469982ae0554009833b00891a4616c8e788bb7154c49e455b81361ab475d893c8753026c498841d12ad0d9e11a8e18822b31a44134113822a044c2e841f59be2253a0cbc3fd07c5026e0fa81971aba239c16482cd05a60b440fa809b11ca05440aa800701a608e40018def117e06440bb41979aba07d41b3857104ce138426b815102aa065c1d488e718ae236c01280d5001a0b7421643a982a20d9c6ae81f50ae2099c0aa800101a608e41d4419783ea065c39443a991ce315c37d88da83eb35740fa434982a2054c6fa41f583ea07541b38cc10ae107d60a8815503ea009406980d5080e026c1b385710436055c0a8808307060d244ac8c3305fa25ac1d48960869315c41338e6283eb026c1b3857104ce07d404d8d5d06ce15c41338e6318ae25620face631205026e6ae834902c60d9c2b8815102aa026c26280110d31026e1a481f502c6138426b84e309ba0b4c16485db05e60d0c04d8001001200940f783ad0702156c4c3885b1a721ddc35d455b8d22156c46d409b83ea138c270815106920d9c3c885db05e60d0c2b882c902c6135c168815709ba0b4c0aa80d501a6086c21682dd001a3a3c1c081b3013634e442d81f1075601f43bb8d048f230d240b183670ae205440aa8003000e034c34cc21b02d9176e1a4816305a20b4c11985db03663a3a2edc3670ae20b241a4816304ce055c0a882d302da000c00080051a7207c403e8e790f2224320fac34902c60d9c2b882d102a2054c0aa82d7003205a40b685db033e37cc634821b01ae034c7438007004a042469c869903ea25a64a68827924e0444476469980320d240b181690bb6067c6f982d702a205540b683670ae2086c06980251a721aec133869918ae232a35dc9071a02245a34cc2d305920d240b1801902d2176c0cf815102aa05b41b385711be6086c069802503de001c0a9810909ae138c63480d705a23a1c1d682670d3235944b9469982ae054c1c78c5711ce368c045866a8bb70d240b1801902da05a41b3857102a205546b882d105a600ac620434986ce0b4416982db0bb6357435d80070002007c1b089490366213427086bb005a138c00f82db0bb6001c1b382c902a2054c084835f06c225241a482d11aba0b4c0d9836303de32544c38699104e24864908de912f5209e0a881530f7e1d84413896901ee23fa34cc699119925a60ab8151101a1efc034868292931844274472f902220cc03787c88d770d9c2b8815102aa034c10d82db0e5e1aea490c191032a25a2397c4e105a234e42b485588d770d9c16484d71cbd176e0ab815105a60b2401280510bb601fc1d38d5d03e10d9e0ab815105a60b246ae83670d76009402885db193201fa35dc36708e2138426b815102aa1aec11c872e8d7716546ae8cd512911a5e337869700ba1aea425c55312211dde0ab815102a634a465f89211096015c3bb492180d201b43f943679aba135c0a8815309ba0d9c23c8c971936013c11c89209177116c45d4921924225264bb855312fd248666a85948e531ca447848bb86a60d541c18d2886db26542a9899a86cf35740a88155032e0d9c4c5897306da009406a80d3080e0f7c11c86fb000637bc46882fb061e0c5c644898286db05446ae836712e60554487836d01a61a7611c8cd486db0b740cb836709c636d416982c91aba07bc4b9890f03b60db41ef898b08b6055c0a981550002007c6cb88d111de3ab404586510cce027434f436d921e262c0ab815102aa035400f88d1132e23bc045869d1a7226621b3c36702a205541b6802501a608e422d81571d621db666580828df7055c0a88eb10bb50d9e6ae88e702a235740cb8971117605541b6802501aa0f7c033845b0172051c66586fb0006013c490836712910db60cb81631aba138c16982c91b6a07bc1b6819708b6173c3b648b799aa316462b45cf88b6391a1b6c47508b60db44848e7f11b50db60cb890d11fe22dc05c81471b3223ec46d836788b604441a9835501fe03f41b683670716099c1358133044216dc11285cf1872110c051484f9a2e0e023c8cc5712e11db61a98d2911d91abe6fc80690ed914c629889728137026c348c15702a61a443c886af00ae213a754c4e102ae138c0aa8ea906853ab672389289b33054c0aa83fb1b3126461bd82ec8bbb13bc67141f592e2264426b815702a6138c16982c9121a0ebc0fa81e50bba199c03587789bdf055c0aa8def00853a9e20382fa9d43005c63e4d2982ae05446948ea11d4e)))) (q (q (ReplayFast.packedGroup 6 0x884738895c860301c40f6830102e503d603881ed0916252c0b980f502562424180c05105721a6c3498d8d13020e0c666898484ff195407e805900bb017432740fd82ae054c0aa86550da6016c32440f580e2199447440b78d7205ca038c1ed016e0b4c166807102e603d4095866503a609fc33d82d1059231a4623830106b6116c08080fd04ce044411182391a1e335449684f312450c0662381730256019c16d809b09c2135c168815709c60b240aa838312920134039808b060a0c041d7834109e6093443987d3009631e410f430182ae05541d08c7f060206c40ed81e10096280a182c09b05a20b3416982c9060a135213fc09b08e20f9c623835b060a3a5207ac1ed09160b6c07a8d8d08e235fc1f38003000e0d6c1f482e51d6a09fa07ac1ed09160b4416682d30592254407a80c308b605ee2b8826718aa146207ac173082e255a061c2c9059a0b44169895102a605541ee83e907d61b6c48f40b783da122c0b982d1059a0b4c16480b711fe014415c869b0d2636344a68383199a254205bc07103da122c0618003000e014405b80f502f60bfe27082cd09ba05542028235015d05ee0b9809b09c2135c0a8815302aa02c447d81110dba1d5c05e84310f4d03d60a9815507d205ec05888fa816f026c26b82d102ae054c27182d3059205542388db30ae20d6c20382670a0603d430581f3075e062417f82390436011405b8d9a8c1711c41d08e948a070e0c4838c1b122e0e8417e890c818707b40ab815105a60b240aa8d8d06ba0e0c061891105721a6c4c682f9061e0c5c18a88d3133a00740258d6900f9030e0f680c305721c3a1b9cc1b03ba099c61540c382e6030c20b84151325030e0f6835d07060bf42a9899280e307b40b982d1059a0b4c164807111b6014415c869b0d2636344768383199a23ca038c48b11c205cc061845b00e2040447182671a69030e2b882670a0501c64708173025622d41a682d1059a0b4c164845b08e21c0c07e810111e6099c13482210446089411c815f02c203240618253036e102c208860b00e20dcc173470391c205cc095845b0202099c1108223044a08e40af8161018606dc01980708db708d405946658cf6199232ac15302aa1b6c0ab81550e06015c32a46b9825603ec74f80fc8d5f070428c467b82ae05440a986af0ea6015c33d46af82ae05440a9805d00b61982356c4ff0ad11a6e0288dcc8d270144402468f87520bf233bc15702a206fc0ea876c8ccb055c0a881530f9a1d2c02c86768c23331c4c445db82ae054c35c885100ae1e7a295c15302aa1b4c02c87028a07140c2958cc511ed14ae1c182db1a7223d41d08c3b11d9140e0b9835b06ba116c029810111c1112e00780b0874f055c0a8815500de01b432542f1839233c207ec12b01f9067675d82fc82e706741b1817303db058c28c4173874e07b400c809b046605b40e0821f04720884133884d031605641788403123a237c0ce83630916140c498817311f90e9e1d3809b11be0b341698933188e140c0e981c90895140e04d819d06c6122c49881ed05e2100c48e83e911be362422d80ff18ea239a225c15702a619940a8874b01361abc47e43a783da026c1788403123a237c0ce83630222122c49842f1833a0d8c17882eb00060c3c0ce83630136311c1ae838306020be449c41ef87f235fa0f6c09b03de014447e80070006237c0ce893705b60d8c16682d309d237e40f6877703a605641d38eb31b5213d475489430d6224e21d3c09b11fa1384271893503b634044a184f11a7205d41a0818b0d5907b60f7805105b6135c271838303da0e9a0f7c09b126e0b6c0f788fd09d2026c15c893911be06741b1894f0706026c0ab815102aa0be41878315062e24fc46284ef003a012c49a807d031607540ba41ef8136237c0ce8363126e253c1c184d709c6019c0f783a7875e026c49c893705b60b4416682d3059234e461d894083df019c0ce83630136237c49b894f05b607b663f84e90c220c04281419d8136237c0ce88fd074e24dc0f68ce9118a355c04d88df03da07bc49d893318d224744a28065022224c43c885da83db026c0f68943033a23f42258933013607bc49d82db03823acc49a81db02ea062c747444b8136072446f43a78136237c22581c9074d112e04d8933003237b41d3c09b128a237c03285db0136237c0f7893b1b320fe41f284731b4907b604d819d11fa078428d809b033a23f446f81ef1276055c16982c902aa07b449c83a706f632ac462808b03e61a6a1d3c09b11be067447e81ed127224dc1d388c5011601d41c1844b09da026c0f78c471275112e27084e308960d2c281c1b10d590e9e0ab8155004637f404d88df002224cc0ddc1c9037507b604d82d102ae0b3416982c902aa0e4c17c8075061e022c462804b031605d449a8021034e01144a080131bbe24da0cec09b02ae05440ce81ef12760144013807d03da250c03f838303aa14940df81bb0a76099c0e08e730ae1067604d81ef127601440ab8151126a140c4a183a701061a9403f81d500020672281c09b03de24ec15c893900a2146c281809b03de24ec028815702a20b4c16480011101140e0ab81550a060074352871b0089140e04d893502ae054446285030706020c0ea819d82ea062c426819c8a07026c17c82fd062e101c49b8d170ab507be0ab81510a06) (ReplayFast.packedGroup 6 0x55c05982d102aa32ac27a82d309da06cc27880f506f60c0c6a54119823205ca098c92111aa23240c988ca8167135c04d84e1016610c40aa800f02ae32ac16882d3022a06bc67080f4825f05cc0a881551ad9046608c80c1017e31c208cc17302a2055437e80bb0f8903d616882c90136093400784d705a616240f88119065604bc0ba81670262147c07a417589c20b442b482c909ae16240b981750ea2215c44188190a3e13ec4d0417589c20b442b482c909ae16240a881750fa21fac3f3851f0ac226920bac4e105a215a40b98155017a1bec38b86f909f6268a097c17302a205540978d4f1001046600782d709c60b4c73c855081eb05cc0a88155023203d2098c173026225f20b3c17302a205543a880c1017e1bda098c23d134904be0b9815102aa200406080bf0de504660b9815102aa1ba208ac00f018713d467140b389c20b4400780b30ad230da059c4ed19c502be6e58172813f0d4c4c540739852246a038c929072224b2007c00f03da018e0a88153009b014c64b400f83da0b6c0318e79013e07b403182b9009a23d448980b7022224ac03882ff001e0c3c061407182e6027c0f680630572013448988f5025613840ab815109c605541a588d5011619e4325807300720e0c33a8d950361013604f81ed00e2018c15c80af06c6370417f830f009a030c45f88c1016e368402680b28187055c0aa8ca4816702bc038836305ce0fa46cb404d813e02bc03883631b8207b403182b902a6055402688bf11820b9c05b83e90222230c00a80b3119202861128e40809b0bfc1878173013e018c0ab8155009600440c581b11b2a358c1c18407014201346a480c8814307b403182b911b63794481409f815e07b403888e102e6018c15c88ff11720d8c0ab8151028e054c0aa80c3118e008c08a804b008a062c008800f128e247c17182e702be355c22083ed04fa089c04f80a1039a1b3c3248131025e0f042e84115815e175403840c380c602bc03883631b82254c2768c4703d9018e0b980c300e202bc0bf811900c604540b481670022005411288cf124e209c6e5411580c601c408c80c3015e0d8c0c58115119e37044c7819f02ea264a08ac0af00e205fc270815709c6055418080110682011400e890d022a02da031c11912c202bc038836302ae05540f9818b00c625c4171819106b1018e0f6807103e6062c05788ed06c607241b388cf00c60b8a1b3c0211cea1a8a1accd9d119d07ce6f288ec82eb05cc6148970823301c40b980c3015e05fc1b1809b09c2135c0ab815102aa05d408c81f3086a0c0417f830f0096062c0d38367008a00741ac841d185225644838d57025602dc02b868086cf055c0aa817305fe0c3c025818b0006003c1ac8cc707061a9461489071b4602da1accde512d90c060088df283e71384057807106c6026c26b843505fe0c5c46c82e707d20f8c75e4119815e01c41b1811910b60b8a08cc0af00e205d41b1809b09c2135c0f9800f11ba0b9c1f48ea3023107ce03880af02fe0d8c168815702a60b3416982c902aa37cc47282e305ce0c3c1f4804b008a062c058801d02be237446d80a1016d05d603880af06c6330c17180af00e20d8c0a981550fa60b9c1f48175133a0fac225892a82eb35fc0f640c3815e01c41b1894d0186330c4a940c382ea25340f682db015e138427182d30592030c001800700a223fc69c850912aa07cc46383430d61030e05781ed02ea25341b0845b075211c406142ff815e38ec038417587061a3c4a640af82ea116c0a88153015e1ca40f6cea500e102be03884e309ba0e044a580af070605d422d8361000601444748909016e04444928c6912ba072418040af89ba138c038838111d205d422d815102a602bc17f89850e5205cc0f68909057233344c041ed83da252a17fc0af09ba138c038838111d21e444a582ff121207b605b811103d90bfe26e84e300e20bfc1c040af89ba138c038838102ea116c0b98359015e0ae44c082fd199a101c1f3898486b305d422d830582a2054c39440af921225744748173059a05544a580b702560444039892500ae022c466800f015d0c061668155015f39c405742ff82e60ae4308898082eb05d44c284dd09c601c41c0879105fe260415c86bb04ce11c42b842ff82ea261426e84e300e20e043c884711b6615c420382670d7601446b3836082eb1374271807107020f540b9830502ea014c0288359129624240958367060105d626e84e300e20e040b983d50136138426b815702a2055417f82b9130210bc20a83a1119a140c03f8083004e07544b7817505f605e401b8de28a0738bc0b943a182e61374271807107020ae44c084151ace1a9217fc8e912120c141ea83a1129602dc088892505fe365a1d0c4dd09c601c41c084d506ae0e8226ac15102a604221d0c4dd09c601c471e8380860b13742718071070205440a98003060a11dc084430580e223a41b1894b060a242405b8111124a003c00a88cd12ba072467443058002000c26e84e300e20e040b9815702a20ae403f8e2f13010c060a981510eb6055437884e109ba2494202809d0ff907b6634892481eb1f5c05d870a80e301c4474817300e207b4245894b0602242409580f5059a0b4c182845b0ae2099c0e98c6919a22492182c071060224240f6848b129603d40e080b70d760444133892518d2)) (q (ReplayFast.packedGroup 6 0x54e007825482a3003c74b4147801e3a62098c00f1b9104660078e52822b003c485410b801e314a084c00f195d041e00781d081fb003c6d540f5801e0ca2071c00f189d0386007832e816f003c2cb40b3801e3462057c00f04e1027e0078cb48137003c114408b801e323a03bc00f0bed01ce00784e480e3003c16a406386ea018c001835c80c70c9c1ba82ec80bb003c0148051060e3a0c1b0405b842636f202cc58b0532172a026c051110900ee12c80f0801f003c0a98155035e000c63e80b7035e013c029816300b2003c0b9815702aa016c026890f00ba262c65588d110c6022c32781c912c600ec0c5896a80bb02dc0d7804f00a6135c27182f3075a016c0268163000e000c0b9809b09c2055c0aa899b086a1074700819f061e0114431404d816e06bc027800f009a014c0b1805906c605cc0ab815102a605541a9835108b6042c13381bd037e072c0e481c500ba240c65c896b044a062c03188c11956367c48680730a61018e02c817301be02bc02b803a80bb1274007817302ae05440a3815302aa0e1c1c781df00de01b41d3866101c2037c07184830ba222f465588b280b7003c02680b7035e014c027836305ae24a447d8351071e01c4632892680b302dc02c806311dd01660268363016e016402788db016633fc4764059809a0d8c05b815102a6341c084404d801e027c059804d11b6016407a88c1002630b202cc90d016e05cc04d84e109ae244421784150916054c0b1890f020e01741a9805b00b21dca026c0b3013e05cc02688ed00ee0454478841501fa23ac477411591da22d405b800f02e6135c0ab815102a6138c0aa87911b320eb447788dd071e06c422d810b06a2099c0df81bd00d2195c335811901c60a041dd849e80ef02cc02688ed116a027c05b80f3001e05cc26b815702a2051c0a984e302aa04543c88d9902c60eb447788dd071e1fcc3e781b10cfa1d540ff828108fe047403b86ed0b6a077c07082c0822b02cc02688ed013e05cc04d84e109ae054427188f1085e105407e83ad11de0e3c3fc40fd891602da026c0b3013e02dc007809b09c2135c0ab815102a60b3416980fd00a61e44098842f08b6013408a81d31b0a0e0c0b4855b0fea1d6402c868082d3003c6a5830f02ae055408c855b0cb6054c0aa86df00b21cc208cc173017a0bda08ac04d02e6199402e806b1d72046207ec09b09c2135c2718163075a199408a806b086a01760b9866500ba02f40ab81530d2d01760ab81550caa017407e4131860a02da083c15102a602dc22d8277021503d605b800f02e6055c0aa87911b32058c47d80df04fd027e0a88153016e013c084809f01ea356404f845b01ea003c6cc8107003a099c098867711dd04c607a826702c6055c0aa827f02e619dc43141198caa016c295411582a6176c34a805b00b21dc2083c0b701ea099c027815702a2314403e40f5820e02da04fc0b7009e027c22d869b02e6013405b804f100a0e0c1a4819c813f135405b404d816e05440a9804d01ea04544c58173026210442058119117a02dc079815702aa027c0b1835506c60ecc47680fd103e0164327413181ea0454203800f1a2e263208cc0f5022a02dc00788ed02320dec245411982e603d405e811502c6262c61a8664822b045405b81af00a6058c0078407000e3424001815502ae32ac04d82d105a60b240d981690262093408c41b186aa23ba07ac0b700c603d20d7c0b702a2054c64b40f5816e05440a98eab001e054c0aa81af036203d4493898d002e02c41f483dc81eb073467080f4839b003c0aa81531d4106c623a80b6835f05cc05b800f02ae05440a98155192e09dc23a8c9b000e15c411c8cfd035e32ac75f41af82c6003c4c5890d11da233c34c86a3191a22ea0cfc15702a6055436f865b0e0a1bbc02b88da82ff1d3c3c4416786f6361400182ec816f138404d84d7016610d40b38db303ea059c270809b09ae02cc21a8173016e36cc0bf899f132610546b3800f00a236120bfc4e10136135c059843502ce02dc6d9805102e6003c0cf8ebb02fd067e270809b09ae02cc21a81671b66067a0bac0131a9902de0598167001e06c405b81af02ea36640cf41af82e6003c20e817f85fa0e0c6c240b782e606bc095800f02ae059c270809b09ae02cc21a8151132623e405b817f1b323aec340805906f61fd20d8c00f02a6055400181b118fa05fa0d8c4e10136135c059843502ce36cc0cf84e10136135c059843502e606bc095800f02ae0b5c0a8841d05fa335c3eb8df909d106be0b384e10136135c0598435123636cc425417f91f2246c4978111016d059e0b3800f07f2059c1f480b302e605fc4c9898d129a262c20b8e2a82ff05cc75d84d709ba11e42b8826706da05fc0ab815105fa0e0c475891118a2020a0bfce2b1be1059e270809b09ae02cc21a816707c215c4133817f1326067e2a9898c82ff05cc75d817f033e255c4cf899b08c219da0cfc173001e055c0a882fb198e0c3c1c18c890006000403f417f82e63aec2ca80b309c2026c26b8435001e0b5c168815702a20b2435f84e909e60bf4475824d0d5237844cd4175816625344b480b71219059e270809b09ae02cc21a84dd025f0f8c23c4119823204ba07ac92d11f636b449440b3801e0b5c274800f01660064168815502ae32ac27a82d309da06cc0b48163001e) (q (ReplayFast.packedGroup 6 0x2f624383f3193a15d202bc557089a115c22c843909a21464169856d092215bc02b83d50a2a0d8c2af821b046a09dc139862102460a2c23c851f01ae0dec0fb8217041a086402580bd0aa60bfa22acaf115d637044e140bd809602f40bf84550ac207442a9847f93a22c346e08b18888f15840e842d38a3214541e685570abe0b4c24884b100e615942ad84e885ff277c5a78dc116750b4e28c8515079a09842b882a9050e01c42a685491cba1344223405780ae13a2140cb3f167236e44ed40578a2a155c27f80570ae2156c2b740578b02157c14382670aae145427f8057080e14641e682610b2a12442b5812307c6086c13b827300e2152410682190502142406b828b01060b4c5a68cc515210b4e14e856885930274251429d8872115c05e428b892212bc64142818ede11646c18dd9096601ca099c1330b4e0bfc37286d50ac60a2a099c4a50c3616dc169813300de1e0a05ec0bd018202fc37686eb0d9e07e437a40bd8dae0a0425280bd08fe1c44389871d0b160a0e1da832485031f7c3ee87e903f312841da858d0649015e28a85570abe098402b86ad09d1054e58b8b0f185e2c4202bc5190a2a0f342ab855f0aca015c16582870aa215bc29384e880af157c2ab85150b0216542748557089a115c22c8565087214642488515079a157c130855b0ade048c02b80710a52054c1648551054e146c14188a5114e214c43388930e6e1e9c44e887b0ff60a140fc848d05010a0e2b0855d03a21ec43d987970dbe1dcc3be87a30f121d6414181f905030ed41288d7283a3052c04e87270e821cfc399858b0aea0c9c30b405783ee085c106821908aa15840e8889910aa1cfc42086cb0f62094c01c8057050202742d841d18b1a15d430986150c32179c2cc83ef03a21b7c3b987670efa053414182530ba60a743d941d1813a1c9c382865b0dfa015c1e081d088ab229422a88a710a620dc43387370f4e16341418253053a17242bb459584c215b42b882a9050e01c42a685490ad2134472e4581846a157a2b0c489090e1ec22aec3ef0bc617ac30d86170aea200c6ba88ae8ab714542b585271b2514ae29584b10a63086c2b7452b843615c228fc22b045e01c2285c2770ae1142625986208a0711c41ad410b80a200a408544fb8022003a272c317071a0be2271c2dd1662154c59944e19ab6057a26ece810ad1135e155850b0796115c1a1405b85da146402d8512856301fc158808089ab000c0cf44b983220664583447f8e3e030437b43e195da11fc57942418ac60a6412880bf07c2171412043e18ac60f82255c3c10be1128e05e80bf0fc107fe17a81fe893f1cec39b85630e2912763c387a70ac61eb223fc41315dd11560a7814b0cd9112e16b82d9044e112c12a8a04889700dc01c8626888f160c2b482cf0aa109fe16b82d904fe089a18fc29b0515089e2188227063e0c5c5d6443783f600cc69f443193da2e8c0ca8b8e8453273411489c4885f1284251883484cb116413285688857202c14c82951025105e5c78b97062a2e420d5c41103561aca208c03700661c92205c6c90cfe1964353829d01760a2a1fdcaa9032226e213fc3ed04fe280a1f6c191032628421f0c2990b0102ae14780aa873b12dc2b640fd81fa34f21ccc4530aaa085410f41898312087a031c39900c50136026805102120e746c243bb98ce08542ae423180a2045207ec23101fa087a1d9c4611c8d0ea618a81211c210e9e05983e6874308d410f439f84ce315a1cbc9f3070f154c4fc436d8aa626c21b3c2dd1a710cee1c98e54861b2b2c185c55315a100860d3802082db01446bb416b87c60c3418584af091e11440394153850e054a098c4af078a01ca092c13118ed03f6151816d02d6095c07e407988560e7c183402189de14cc01082d70676004c6438047079e336403c81248307079c0c14359843634921a5c34b062a34b21a5c9e516f104862038d3b05c902c609080b085a7128c16940e5829a122404e80e48693328401b84fd0b810a2e255806f0a4616720fec1fd00de0a6c1454341876e14840fe8c5d072d0cbe1398573055e088a15fc297095204ca15dc03504a211140734163854603f2074c61d0b46058a007c00f18cd024e04982bb057e10dc074432b8b3e16642d585f50576039a194c26300e10c9e25383b50bf10c960a5848d1aa215da182c4fd06490c0e2b28072860312cc0a142ff8176094407342f789521682065c0cb097e050216ac3cf1a5d0b4e2b1857c85a30b4416986fd01821be2169c0bb017a2062168c7c50dce02fc3de42cd829a111c2fc41638786058a0c4c189030e124c11182c9850e0a9403842c189de0ae6124816909d10aae2758e64851732a4099427f97be06645cc427d93ba27540c989d684e30f7c2af425995ea065457f4255832627ec18a89fc8453064c4e3422793de27d44f641ff966a2d0418f89d883eb06444e141f3965e2ccc2098b30827f04fc0a141f188ce0d7a0f6c20f0a29077e16381d283a300dc04841cd89b215a20d9c5130426074a0b1c205011d005e00b83fb02c506c627a8dbb061612bc039403b81aa036c22a803a828f086c0a341af896612e41f341a583420694038419f87f2058e0b183e2833b001427441738446087c14580d1850e01c2007c00f01a105a60078c8482c7003c65b4157801e0aaa0aac00f183d) (ReplayFast.packedGroup 6 0x15dc30686150b8e180c1368df7013a1bfa136c821101e0a4c136427f90762104419884509120742073c6630c9a1a1c346809d0179002e114800b029a039c099859104f219ac33486730cda19bc250829c84f3027436186bd0d8e1acc2508282826719c404e86c481cf094c01980e70b4e16a42d685c70c1e175c3018df702660f0419082070f4a0bd43d742078aee02744554133911a21740998798801707340058411006e1cb4393872b0e46121c0e8c4a10e11073632d86490cae194c0fc865e8017073439e87450dc21ce439a872b0b1a121c2bb84a10c1e002a0e6c3c30a7e17fc30385c70bb20c1439087070db204ce149827904d902ee01a855f0aae361c1308513000a02ec2b8835707c613a40e6852f1a4a326a05dc0350aae157c130856909a2001415485890a5e13a201ac5570abe09842b484df09b2361c289856d19ba00d41ab884f051500d62af855704c2015c2898d870ad21364268856f0ada3a2c66e810308b6099c21c826506c60a041e382c703ee073c103820f0422012c1f1821b046a142423c80d7010630f405d845503a209fc01a813305fe02740bf855315210bfe0d5855313b504ce09988170ac620f2099c42f013a0eb42b186f8806b12741a582ff08561d8c331875f0e921b4401a813286971e142b1879c85ff13f43ae87a50f6a0524254829d876a0d2213fcb1f01fe28ba0e8c1d1088e1b7c3b3877d0cde1e243d7879704a609fa0e8c04b106e06ac44988a309fa277205dc439053a02fc16880bb0ac2074417f40bb8176127a17fc55315fa2c540cc89ca8503157c2ab826100ae144c6c3856909b213442b7856d1d163374081826506c60a34140834b058e083c108804b07c6086c284847901ae30f417f4103820631ca140c56f0ada02e46c585570abe09842b484d109b23a2c6c382650a260d8c02b83c7040e083c108821b009602fc13b808307c608d423c8c3d050211fa1e3c56f0abe015c146855704c20d2e139807085030d2c512811115490816102828085a70f1c41b88170f86030416943c7875a15f430f86230c1e16e41818841103a1f24397883301820afa1d6c843109220d4423876b087616341db832485a720f43e1880f063e20b2164c2530bca128c05dc7fb017621ea037c0830592048c0bf82d3078e027403783ac8593020c05f82c90696102e54e8111144628746178a1a879702fc164c2c90e661fb437642c98592027444e43c782fe0b4c04e80698eaa19ac0348778875b1d340358666869705fc04e82d280df05fc169806f00da02743304259936e280c1c989fc845308a425c8258869310ec0b4434388820c92181c4870ae905a62c68487060500162af8057051a155c13082db05ae0b740b48005039a0d0c10985130ad20d1626c84df07010d0e1308071055215b42b484d91ced07362b8856f0962073423c433d84261542156c49108f2134c1c040058abe155c1308057051a0014109807104e60ab2181c5f10c1e15d2156c0050a8a01f669282228017053c21e84aa800b157c2ab826100ae0b5c16d84e70a26001415681070a1a0f2c1c084911bce0aa42b640058a26155c2b2816905ae0b6c27380570abe0014005807d0a1a0cf416cc3810197133c2488e5c80fb015c63c855e808703040fe400b8a26139c74082d705b20f2c1a140058a260b5c16c828d028a31e426b80310a3613e400480050016139c14681d318f20b1c0fb82070a1a010c29b8539078e160c6ed808b00ce01f425e847b0606032c05c85750c1a18542e186030a7a18ec3198637056b093c0b88295047d05a616b82db0abe015c146855704c205a428982b5070209dc6f343038c8e03a431442b38566038a15ac5570abe098402b828d02d2144c27384df07961372140c24f04ff05c41a44169842602bc03885710ade16142c3846902d2137c2a5856882d30c0c2a840578a3214541e6805705b60b5c0b48de7070109562c684870aea12841da8d5082d305a428c805705b60b7410582b5097e14542ab855f04c20a1c03885491cc1082e2b7856d092212cc082847882d3155c28c8515079a015c16c82dd041600242af825502d2086c2b8856f09620abc2c485490a3d095606d80d508b214c415782150a5615142c4420b889a07fc1a3856c83ff1244256807282d3157c2ab82610a32145402b820b03fe05a2105c20b079a0b6c16b837884170024005856d0ae214b414382a9010e01fc105807083ff0b7416c843282d3015c16c82db0a3214541e6840b075a015c16e800905ae0b6400282db0a3214541e683630abe155c11a81811936088c13981691b06099c28f854d0a92085c1068219008612641c083450922095413f82810696115c0ff844b0c89115e31a863902e218c2225c2d705b207fc1eb8642869718fc31e83d70c8109fe16c82d7000a0024021834505a209fc3f7862c84ff306c13f425585b20b5c002800900860d1427182d1017e0954316862b0c5e112c07b834a84ab0b6416b83450fde00e411382551401102e28a85570abe0984205854d01a212c42b782730a3d102e268856881a315b42b8858701a1015e28a855700ae0fce27f84e880af157c2ab826100ae15a2169c2d307e61fdc034886087e701ac03687d485a71af4205869e82ff181432b864b00de1942091ca8f152a30bc54640bf82fe1b5c06080bf0d9d))))) (q (q (q (ReplayFast.packedGroup 6 0x5564e489cf1bd626ca096c56d0af6144c2ab800b0aca0014058808b0abe098402b828d01c6025404180c10b1a099c27484ef1a720d6428280cb0086070471e815518e6000c0038235008e036c3b7813b0c32052405f814b050a046c0c081f3031e06442e989cf136608ec09681e3054107ce5848cc51501060653f8d0f1601052657481f515cd04ee24083030aee1ea2098c14b0b1a0c941a4843d112903a669c8593096615b204ac3cf042234bc04a807300e234341c0813b003a0822060c55f0aae098402b80e3001600142748d3906b2141428985650162022c065804303a20304039849b0261030628985570016159400280b10116157c02b80cb008613a4282826109de34e41ac80e303a21a4427c83b109a60ddc72e81450ad6020c07488ad10de221c40388b10182158c18f40e9840605a42a186070bb20524036c52100da06040748ab9046e064455941d1912221e443286c1040a2282098c00b0aae001427485050a261594058808b0196010c27c813111361b3445688ab10de11041da8037040201b415e85a5011d04c62af85570016001427484ef1a720d6428286910a261594058808b0196010c27c8203076e039430385d902d204c461e8c891c0e0514001800100fe05240c0c52100da2a0a0b4c6b70d961aac35082f502e214845e941318406039430385d90bfe177c1db8131029321ac436885f087600dc15e4131876e14840368395069a0e02073c571096215ba072c3b70a85032e28384e8816334e4065408b878a04c4045856c8087155c005856509f2144c002855f00ae0a34130804309d21a4469c850506b2032c073856f0ada038c08181ff095a0ec41e78435017202c406682a700e207dc0a4816910762124415881d0ed21c042c5844104a220cc25380e482d30c0c2bb87648293184c30a85ab0c06150c41486ff0d160aec40d40e789f2164c15984b7068e01cc21a8d4707620f3c05c8c73016302c426080e70c02183c2ba883309521f22073c0e709521a14649883081cf1f1c2fd87ba816302c43b188230d0a20c44168833091a11041de40b181ce02c4422881103fa1f22073c7c3101e07f441c40b182920c0c0b4860d088216dc3df880d1bba1a0a021c00b000a155c021850509d1010e2ab800b0aca144c2af82ab06b2032c0218377016201cc236856d06c2164c003823501b6360a021c55f0aae098400582ab06b213e42898057028a039c1d883cf03020acc0a48043105e1f144128837108212a40f940438086128425287c08087010c1a48833108a20ac408872f05ea0d02021c8170f86203c4168043107105260a4814f0ce9060607383b10302002c15581450abe155c130835909f2144c02b856f01c6040c215820b085e0b4c0e8858d044e158c3af88150686205a113c3ad1079082e4178843104a20dc420883f056e129c0f9c44102d1039e00582ab028a039c16c851283a321242b1881c81cf157c2ab800b05560d6428980571a1a381c16a80e68303002c15581450a26032c2af855704c20d6402b8e5d09a6034410883811a1a381c073c76f05a2039a0a2c5130b260f8c10540e78162002c28684ed0556373c28980570aae157c13080d703a215bc2b6845b0922040c1f180e301ce020c09140e780ce35ac0a2842f02fe1cbc0c0843f0b1a0ec419280e681c70a9407141818302381c1c041d187c6157c2ab826100ae0acc04180d70162002c28684ed0556373c2898363051a05140e881d3046e0a440c08a8f152a350c54641d18016373c28684ed0abe155c13080570566020c06b814501620aac2898005058e364426784d30702322470380ab193606045478123150e118454840b18016143427682ab1b9e155c2b2851306c6157c02b8261187a0ddc1be8db31c7a01cc639846d0ada03441b0859305660844001800700a202c406a835905a205140c08a7d152233d4545418182fe35ac21f83e101ce074404e81e5101d051654481f31ad502ee4e989a90222270a01ac7a5114217f42d78576806719a43cc87930f2e1e6c1298794801702ec2af855704c2015c01a82b30ad210e42688e8b1b0e09942898005051a0f8c11a818109d20a4400582a90ad6086c13b80770b1218840a2851b09e613c402581d10452089c01986d90cd21e643c987970f361e540a68253878612841a4422781ae089c01c8253017e09f2129c039013a095427e8253114627e467b89f284ab26b408889ea84a713f40c988a90ffe03dc4f14227810607340bf8037136e26fc0c989b48017144c02b855f046a0a4400284e90302155c6c380bb04c200d415985690872134426f84d91d16099414681c1044a15c40058c3d03a631e40a282c703ee012c640851b09e613c40e8822904a60584113425380661b6433487990f261e5c3cd87950eea1e3c0a682530b220f0c2508487052609ea019c1f90b1a15dc01982790ca507e6396809d112d00ce30986150b56180c6fb872b112a00cc2fe41d181ce07e4341882b104a20a4411848d03a107e60fc827f078216342bb83250c2a180c6fb883f094220c20fcc6890d0a07e434640e78ec61d8433187650ece1da425083b5029e05a2005c29107c60acc146847901e6326c157835900ee01c428d84f3070205140fb824d05be012c05c800b01ce053c13687630ec21d943b382550ed109b613f811b050a) (ReplayFast.packedGroup 6 0x2d62a98b72816333ac61440af8aa62e9a04fc5590abe114c10a409d800e036204aca1f03922aba048c073080a0dfc047c5470a2501ae247845100d5022e0cc815e80f307ac000405d87460172037c4030abd01ae01781b080d3009c0c14057805a01e2024c25702c501162778db0808713cc05a403d8056092406c403981be00f201bc2d7199d00d66a682db001a0124022403389de3062005c21907a500160c8824a8003157c2ab826100ae0a340028001042601c4139856f0b0a0fcc2a884df0ad10006002855f001634e41ac82230abe155c130800b000a13a42778d3906b2141434885130aca02c404580570196010c27c828d01c602540008099052203040348593055215ac6c88071093607dc04f8d83009600cc01a817f0072180c01b80bd0cb900e630a85ef02761d0c08f86e30dea1cfc23e83d701ee118a01bc5990c06023c05e80370e5500d60198083029a00e4037806b03a204ec30a8603017a00d444f406b84b201ac05e80cd02e20342035c6070c0215e4307808f086e04ec03587d880df04cc05e86010c1e04ec0b481d08067132c26484c700de073413c8039006619b2037c3c107860ee444740698182157c2ab826100ae000404c851305220a340058565000a02c404580e3012a13a469c83590a0a1a44065804309f215b422d80e5009601a41d884c700e603a4237846d0106035c1c082df00de02440bf81cd02460ee41e5409181ae132c04c80390066127416480ba8067132c04e8033077e0ed401a4039835600e404e803280d3326c13080e301320a4405782030122019c06d817f08b6040c269846d070201a416f80bf01be0b22081c07306ee322a057c0af040207ec099865081cb360c3b7801f008e000c040809f01b712cc1538105028502be06680af01a3036c3bf40af849e05c405787af0f4a1edc3708523048102be05786130b7a066c0d5809d0e7a1d1439a84a10261033638c887d013a1e2a060c55f0aae098402b80010132144c148828d0016159400280b10116038c04a84e91a720d6428286910196010c27c806d0ada116c0ff84ad07620ddc21684351a8e02e4139807103ee01a4066813d00ce024406080af0c1a170c06d80d10e32027443e40d1849e03440b8823e81b721a404e870c81a30a5414c887081831e943da87b70f3219c43d5877f0dc2121c2538441029e00dc1958436815f081c2bb87448123164406d80bd0296181c300860f0aee074408f81f9025a027424483270e8d01a604c8083015e052c034809d091203440e8840b023605fc2c880e50ede17fc30386090062170c2bc81030182093c0a5823f02e2174c35081170121040e43a888b08820c9a068c14b0b1a0a142bb860d0c2a186430d8603017a03442e9824f111221dc42c84a7188a15fa068c0c111120a7c3f240c1852a0a5c14c87da80d3047c2bb860d0c2a16dc30180bd00d102be05780c10f3619cc3da8781040a1e32036c4b71cb50006002800b1a72000403680938ada12dc72e406d8002155c2af826100ae0a34289800b0aca0014058808b01c6025427484ef1a720d6428286910196010c27c81ff095a15ac08183b1085a10d41ea8d470172024c06881d1023e122403680cd025a0fbc2f685e91946180c05e86cd10de10dc3a2412d88861104396406d810601b208fc897115621fc363820510d501b60a584890236080c07286070bd60fbc220885f00da1ada08dc80711361b3443788b1053601ac220858b05ed034605c848d0aee183430986150b6e170c2f3860301a202f403483ef0986110435a885d1bba1fc2034c89f0ffe21f403486c481a302e406682a700e207dc2a180d110d20ad443e40d187de110c220872a812702e406880cd054e04f4038806703ee036c3d287b50f6e1e6433887ab0dc2129c2208037090e024a06dc5430bfe181c300861b0af2183c08d830301b6074208dc66d0356023a06dc7b90f1a0a64253851d0afd034604180af0182074433987b500da1e02060c575060613043d587a10ef607f43ab40af8c1a18542db8603015e02f61018542815f1e943c5875d0ce201a603582be8003155c2af826100ae0a34289800b0aca0014058808b01c6025469c835909f2030400083b109a60ddc72e856b020601a405e849d060618543018c8b015e07dc2a187b70f16158c3d740bd8a26155c0058565000a02c4045855f04c2015c14680e3012a34e4000837709a6397406880c080d3144c2ab800b0aca0014058808b0abe098402b828d012a34e40a280831cba13a4277869106c602f403480d1823603cc09740bd97c62f646f58aba80d3020c0348ad117fa301c0f283910ef101a604180bd18262b941c78068817b02f46a18ad8817b07941c987788003155c289800b0aca00140588073000211b405e8d0d070102f62af823500ae144c0008103000a002c05885570aca01cc236846f0166116c045855f04c20a34071809501d2020c06084e909de34e41ac85050d22032c021836303821dbc15680d705de052405f815502a6047c2a98ce91509000628985570016159400280b10116157c1308057051a038c04a807301d2020c060826709d213bc69c83590a0a1a44065804306c603440fb81cf025a0e0416f8c891a1a381c00080ab0ede036c09d81490c2602fc2f3848d03e605540d58191017a0fc457c84411c49)) (q (ReplayFast.packedGroup 6 0x38fc60240f989d6301a032c0f900c90136026800083d7018c2a980ef14d504361bd8c8680c7311c031810d09e207ac0c983731bca29ca0f5c4ed09e229c40778c1483cb0dcc600410d80c629940868e3f17fd057600e8d52821b018c5328c4709d603bc60040c186c213ac060406388e2311c1f3806309e20572031cc4703ca11c41f383e508920cbc118816703d60434031814b0b0615b20f5c4eb016d04360868c0283cb11c4197851b016d078e238851b07ce05762128e5c821b357c5674049820a043402481e502ba154c5b081e3171a13cc5b441e38aa604ec5c5415d96b6078c5c2815d039228e20f2c105021a00440f281a7071a2d6c0f58b67171201146638b1d049202140e08515041a085c74641eb9c2a2e120f2c04903ca154c0f58b7b09ea2da20f5cb61187e072451e41e5820a2d6c03c82671cc628e20f1cb6709e62e1a0eec4071a2d07461fe8000839f345c0e6c4071a050416082810d0363059c000839907ea156411281610382146428a83cd030702cc039839d074d04c600083e9073215641ac82e704460d8c13985190a26084c28f4105821a2d740248011020a2d4c27a84f316ae2d7c09889e1030605ac5aa4183871a30ea082c10d16ba04c44f0816b021a2d74024810516ae2d54092c315024904162788b5f03ba00041cc855906b20412086c1830219069e1c6835507b60bf20c1c155030503c61fc80f08307060c086c04909d604345c68553170d0436277810d03ba330403c4183809213b427584ef002206c40c181cd09d6069c1788a3a834f13b40d3838d039e371c1f480f0839f28b46638a3c839b2d8c5b880ef146506c60088049035b059c275800107ea054c269854b1cba06ae6908512834f2dac51a836b03433474000418396aa2d5c5af8a3106d6350a0bfc41d11d502d620e8cfc8093338c0c1817f034202d40d380488353009c0f38d12834f00442a982b91642105467881c11c8630745c58d7d171905fe0c1817f0aa62dea0d1c1c119d90686727818283330e340cbc2fd1a360d520c3c38d198d060e6188b6f002200041f48dc7147105fe63f804880d70fac17383db00d5055e1ec82fa824b329c000410d9ca22d9a024cce3009103c61f2845b185d012e0e082ab0baa34c2024c04901e2012a07ec15d170903c6274809f05ba086c03c406b869e0bf2024c04b1862000403c82a304b609bc038854d0a2a144c02482e90a19012e0358b6116d2012c10f822304e6025c274406b9ac2154c03540ed86c61aba04bc0010a3e15542a6851518f23602035c09700d613a400082dd07d22ddc7068b8480d701ac04bcc3116dd021674d822280d730c42748b77043e088c13980010a3e0fa42aa854d1c1236040d689e8809703c45c5404598f60432017c51f0441004600885531705004602284fb008a05e40228125170600445b24015802a03f2008c9e7005e00445ba8b7d1a2e2db418b806b09d62e040258e011635012e0228c67046608841518245045a01c40d48c3f03823a3a022c08517062df401783e300222dd40cb8d1707ea2db404b81570492090c0768b1b083a0bec187831516fe13bc0d3804b0089055e5be802f1a2e2db41f183e900222dd470d8156812f00bc0088b7513ce0c5c17d841d163600f404b8e16810b2d645b28b7d005e0f8c1f4801116ea345c5b6808502af38345bf408580d613ac5c080ef146d00be0ab8b6d010a00ba0abc407010a2dfc0088e1116e9012e025850f02ae155413a416b8026067a078c193043e08940af408580d613ac000808516fa038619780b79c6215b2035cc3116f900be0358b7c80232df40088b6d005e345c035c3f91cb10046035802f16fa00441f1823307321562008c02f00d62df420f8b7f001e0eec00883e91c0a279a035cb59005e01ac27a8b6516fe3884112809f043d01ae63f8b7d005e2dfc5b2819300d62c6c6148b8280d710a4016816b0b7500be5be817f16ca13b401781890486091c0358425066202dc0708d2702ce01cc1e48dcf01e20606117827482ff2df45c182dd02fe34e45c0417f816e2c6c0ee8d1082f308cc04f8c6682cf11941fb413f867205e2098cb610aa62d6c0aa8b5502620002078c07103460932077c1c9187d035609f80d4818315b425d8e5c812f097c078406386b60e6c060405d87920f440b3405780c600a4028816d07463744077805d095a11dc02b832d012d05e619b8072812f0ac404b8d45058e34ca0b9c4ed186105c625684b506b505a61bf833700260bb20b1cdd1092205b202bc02d0746015c1ba8307084601ca0aac3f90001054e03980b3084e0f9a035c4f507c601ac1f3414f84460a1c10f414b86fa0ddc0394149847a03220a2c20f0651050e5f9855317ed04f62a98a6e80ff12d403f406b805e01aa09dc19309c23552099c3c5070104c61f48e04825f0c5417283d91c21043628f80d880df08d403740ab800609dc65d848b08ee02ac086412d834201a2056c3e50446088408680ad092d048e0298114823f154c53c411b8322040e081815e822f05e411c81059982088a081cd5b02ed021e012808681ef1464074c3e91c1503960d2853281c700bc0c381730926087a06dc393198d036613a821f048601c206bc39305f103462a98ab4819b154c5cd40cb832a092a060c3a500e502fe0578ba0817b2f2c05dc5531799) (q (ReplayFast.packedGroup 6 0xb601685bb085211ac1f180d5007636dc1628300821f05cc085c10b02762b32085c19105ba34e41258ace820722dc0608103137604ec0b989be8207040c009819f0181040e45b80c102062af40b9813b1585040e08188b7021604346708130821b00041f48dc71435042e45b80c102e60b7469c8373159d040e45b80071592001c45b80c102e603f609d8ad481df34e45f740e9871e065a060c0c1116e04ec56d837315ba033e67880cb838235f2025c18b0095030600388b70182154c09d8ae2818301cc230855302de0dcc1aa835315ca0e0c1b185390a6a37fc698407b8aa6304a03ac691074208d404f40738aa62b62014c02900f1013600080e90099015e6128e21064501362b880298a3209bc0d9402384ce01e2003c023046200a40118007022a014c45b8a988053008c026802908e2043c1f3404d8052001c0268aa900ae2c8c0608ba680af00a4011847107ce101c17e83830205013603980228053013401184710b76338400381e300522cac7358bc4809b001c026402380ae001c03a802300f62d6a02bc00700ea015c0068b5a800f032c03d80cb0462001c03a80cf16de28e40e480ef170e37ec07e40cf800e01d40658a3905b6033c5bb80ef170e1a6c1b18d3919862e12067c1c9021604fa065c00d019e11c4003810d01960572067c075000e033a0aecc6f1465043e203837b1ace140a086c00d021a001c03a810f02ba058c54d8a1519c2072461f8aa282c711c40b7832f073e18920aecb77147233840e4813f987e2e1a086c00d021a001c03a810f80e6033a086c00d000e01d406784710b7628d46e28a9a819f033c54f41039b66140c21084270295033e6e28a38815701ec00640758156003403a40ab80f601d605580751c9d02ae067810300f711dc71e805105b602ac13b807b1921040e03a82f11cf9033e00680751cfa033c006c05308ee003471e40cf80ea032e16d81c91c7e30fc6e28aa31a722a82006c00d04ee032c25d85728197326c13b8cfb021d0036029847705b602ac64d8277001a033c087407587aa008a014caab19c22aca011c0070046015c0148ba106e6032c5de402380ae008c0148553021a001c1b98bc3174e05d403a80cb86f61a6a03ac9f7032a0c746818cdb007e3894203823901ba150459540298052008c02b8051000e01d46bc8bba80eb040c014c10d0046015c02880070aa635e45e1402380ae001c0658023175600a45d0402380ae032c03a80cb000e05bc09f8ce100522e9401184310495008e0148022827f001c7164075800e04fc03a8373175d032e003815d02c62eec5d58ce1177a05b406589f282db0b7c011416382ba0b7c003837302c638b46708dd106c6370401189f682c72eb46708bc08047008c184415d800e04fc5d580071c5a04fe276830880af001c02b815d02c605b455780071776001c5d081db03262644187837b18b60be40ca838313e60d6c233846d027d064e0098e4913e505b645b800701a1058e0ae805702c6001c0928bba82c7057402b8007069a22dc5588901120a285c661831506e20dbc17c82fb06e612841ca84090bc10576081810d85b60dcc69c80070291040e00382db1a7203e61b98bbc80af03e402b810d020505262a98bc4821b001c45b8ab115523384559824b032a17344da4103800e013207cc00701f222dc55740f9800e0134670800701f208d41d0823919aa30cc55940f9800e338445b8a1714fe2acc1f58e67186503d62a4851480eb33842758ce31739015e0038063009b22dc555403586e6284a003c035009a001a01ac00700ae0bc401a823114b601d45388e15198607ac5394075846201d41b98a7280eb0b6c69c403585e2001c530805105b6046c2a9803502ba26c201accf1038228ac1f58e0b0a31001e01a88b7000e01d409d8a2080eb01d407a8e3f03de2b6a07ace3f158501d671f81f6806b001c01a88b701ea01d46fd81ef137a001456e407585b60fec125807481eb001c45b810d1432072416d8c3f00eb34e45624035800e01d408d8035134e26e40e48dfb187e270201ac1db19aa08e401a836c80eb001c02b80751cf6072461f8553158e37ec572407589f20b6c0ed8c5b19aa063c11c80351a7203d41c98cc51b4e01d413582690b3503d60868a5e806b0724720821d0371001e00380350206064c0c889ad1b8a26fa060c41d029100d601a8c4680e711c41f283e907ce101c17e82e707060d8c281403580020fa417383630a32144c0e084ff193e0582003c0070206064c45b82f11441001e02b810303160b6c274803500e6000c00381a106c607d4280804680e703041af81f108da01cc2a585128183052c23680c0806b0b6c69c810303160bcc26f84d1075e03d419f84df0006001c01a804708b236bc28840f586ba0d8c0d0406389da311a02bcc4701f213b403181f31ba20d8c0148ce100ae38fc70a8a5f1b8226ba02bc1f90496379453b402982da11b40b183a31ba200a402b80f5060d07ce03180f909da33840f981f918b6092c57041f983220fb407789ac80c703e42e6806283ef154c57141f59b5e144a031c06301f20f5401141f39c7e38546af8a22804713b467080010732156411a8023099e119c72e40238002008c2768ce1080a388c26f84d10666397418383570a320cf428941eb86c61a6a07ccc4700c607ac2a980f914d6) (ReplayFast.packedGroup 6 0x3c404c80e5176e27dc093805f165604c422d82f306a60d8c5e28c631c02005c1878b0101aa0baa02fcbb713ee041409a8b99022e22dc5598a47002e2c0408881970706135401281d5010e0204094808901f606dc02f4135857213bc0e78bc082630f941f38c5f07d2101c7448b00824f11d4078c099177a052404cc0f102d6026208fc267198903c604c80e501e227c40928017023e2c9c57d8bb9083a036c67e8d03155a08e45da8027022504961b98b92823f0ae427781cf1769044e27781888133044c04c8013071a32b204cc1130132047c090c3731729047e1c6811f1652331c5df411f93e60e3474282c11775026604c811d8aa6046e1b98b9a8133044c04c8115871a154c6668b2c8133092404c83a11c990266072809904920b041118267071a33144da8e851561026604c8249022a088c024826708c2154c079411381ca2ecc63080e581ca39d408940e583de001c072411982922ef208ac025026a087c66480d30456113a089c2f3069a044c07c40f3960603cc5b0411386f6146402280fd8426144a07cc0f91752001c5c840f981fa013408980f91769044e5da816b1a2e07344f840fd800e033407e4109974e2c0c71b8bc281fb001c5ca81ef082e03bc5c740f987522e7a079c0ff149103be09082fa81cb03345ca40e397b2154c5eb40d98aa6295200ec01d000a2eea067c0cf000103561f48e88819f32c404940cb9a1e331401dc1c10075031e23880931b6502ce00c819e813f0d6404f406b86b201aa058c07103d20392053cce102e600041cc83f50ab20d64111826704e638c428f856d0166153c62640a59ba615ca051c3e9080e3a2204ec4f501c501ae63d80d880cb163c166405786f61462027c2dd1d6500160ac8004808f34ac596401d803a001407c40298a3e087a00ecce1000a00745d58125174100760028bab177e0074594800505ae259c27c8007116e2abc01280370092290c02789f3002601bc57e811100ae05dc0b4818b008e101c0144047806e01e40008109073204e40a385588053290c17d830f005201ac0234057822208e410f8223044a099c05181bf01fe06f407d81d708be072c685404f832a0c7466d8d03007e363c11c840701ba0274613401d800a37544f980050026107411e88eb155e007406382fb01ba0c3c058404d98c22eca002c04d0276001402782f102aa2972026c00700ae013c00283a9009a0dcc67881c105be29dc0b381030a32151c1c0404d809e07440038057009e11d402483a9000a01947208b13044a0284138804c809f013c00282f1027629c2032ce7f06d60192050c3e707c6116c1f480ff18ea30e2035c0891b85015e1b9813b000a0bc45338ce114ed013e09d82f100ad00de0278025006e033a02bc005023d00d602780fc800b001423a8035000a0b5c64d82771a723492025c495080900d60028cbb046a0014050803514b6001465d822506e6012c5394035800a00d402b80a100d602840d38cf10196297a035c005197608941b980a507d601ac06a40a5809628a202bc005197608d401a80050142015c3488a6480af015c3488a5680af001465d822501e603bc1f5816105ce071c1b4836505ca02940538445023a16cc02b40ef8d22289a01ac007006a0012050c0a11975033e13b8cbb009e04d4093828f192d00d665d80a1027a29b2002c00502aa00d203ec1bb14c500d60038049006a001403e80cf05ae34e41b9811b141d033e16b8c8706c634e40678d4314e60d4c032c1c900ca06f2067c373181501f601a800505ae34e41b986911801001608980cf000a001c077819905ba34e452f81c9037a099c03e40ef85ba29640e48c3f01dd044e067804d0002040c23583f507be152c08c410f80f2000413383e9037a03b417340cf800e00d40878373019e2fca087c00700f2040c139826f0a9a042e28f807104b6087a025c1610096057a081c00107d2382c28940cf8a8a01e446b8514800b1a44002803517ce0b741b98d3917d100163488005006a033c0f2802d06e629a2016c36b1cfe35041734005800e00d40168691140e2fe416e80051a722fea016c035000e00b4081833506ce2fe2081c691000e040a07ec2d7184101ee2098415167500d6003804901fa01ec707836308c20d541c183730aa6042c5fb8c87023600d2085c539034634c2081c37317f501ee07e8373000e01ec2758ce31c8903f6003804901fa118408180d51c1e0b840ab410388c239fc2a9869114d503f600382f1027903561aa83dd05ea0b92060c41511d5023e28a853b0a4900ee1338d92805b023c003802d009232ec23a8225007603047108ada8183023c003802d009232ec1128e21007607da047c007005a012413b8c9b197603040478d38818300b40038049012f326c13b8d24811f025c157856e8077001c01680490d3a326a016c11b0182074406081b1000e030445b802d011e00ec0cc810b018200b40cc88b705ba34e454a8a831232245457280011852331c688831307d2063c0c6838b070a0764678811302b5023e00380c1116e00b406a80fd027606644df8ae1011e05ac561408f82ce00041f483f505ce054c1b1808e81ab030408180d482170b7469c8ac502d62702081c1ad1861035600388b7018200ee16e83731a722b5a016c8b70182040c0e8810b021e03cc018802d032204ec5498c2915c5)))) (q (q (ReplayFast.packedGroup 6 0x84009803b0066010c01e8e17044a39045394043969a311c2778ddf169500ee0108013006600ec0558c1706762e2201dc00d083a036c5c380c905f608e418a8317141e386c60a4033804239d462384f501963002014c2490086380c0144021814600840098033007602ac2a98aa5152e092470b822507422a141f58c39144900ee2a98e751c862b8a019c03b0066154c5a88e17044a390453d40339c8600cc623403b872600f466682f90aa60c5473a8b4e8043008463f830a80430b6c2a98c7f180e343c6628c770075004e044801300b60084560808f09e601ec15c8b3880f701ec5fa408f8112004c0108ac100b62fd45f9807b007a2ce203dc17f17d900860098e270112004c02d802109e60ae403d855311d62fc2010c02100d323ac71c8bee80b7004c044805b15820b6c0348eb317e501a60558b6f007a0cec59c405b8026389c05180890026050c1c982fd0043104c03d803d17ed004e044805b011e01dc04b8adf004201a404b8ad315ba004c16b818701862a4204bc07701a6025c00980dd007a348c60540dd9686035e0358b4c8187310c6728054812f034c0098096815b036c20e88eb1815025e6918c0b01b63032047c07700b6022405682d718ee023c4de8adb012a33ca047c2d718ee023c6058a0f182a0e3c67980ed06a1023e047803d00d62d0a047c2d718ee0cec0248cbb044a025a02dc077011e022406180d30042004c2a98ae515b2016c1c68c6a8187034c2a980c31826078406ac1bb14dd034e0108068811f01dc04480ad0aa6023c57281a715b1023e2ee80c3182630440478a0c81870e3c1d98ccd0092069c6728b50815b39d402e40a59c7223ac17d80a514150226044830d0112030c7144089811202b2057cbe903c206ec52b40ad815a02bc63f8be500d62fa2057c0c3015e30040358bf8815f154c5fe806b180d02b6056808999c201dc04440ad9cea31fc02e808997d62f9a02ecc3d00ba0222054c38f06aa0f6c475409983820262052c31d181d028e16d8eb2811f0e4c742406b87220784757808e80d305a4044404780722eba01fc317008d009e013809d19dd009e0138c7b008a00041cc855906b204b40208068804f009c277803f00d6062204ec0450a9207b204cc0f70001025e0b081c914e2022c4d5408980ae0cf461e407789e6338a038c2f114e900fe27781a8807300e4053851b003e00fc1b98b90807f146c00f8039014e11d45ab803f1556375c0638ba900e2395c59240718a36339c3f1806d00a301446d6403f8a3600e400f80a704622ea401f8a4101c2116c0b58e7f1739014622d856c807f00e4053851b003e11d45ab8af913de0144592807108b600fc520407187ce028c1f240518072029c28d801f18f638c423a8b5715f2339c133856d08b603fc520404184ba06d403b82170a2900fe08880ff18ea372a01cc0990242014404c8bb301122e8457e851b00e213d415c8b2900722abc72b809716b500e604e8bbf047213d415c8b29176625944b38067007202944f9403999fa037c203841b081e36ec6b18383061e0d4401c803f06d20dac1b28040814b13d4749804481330dcc04c80cc81130224090808902390146003809900a22e5204cc51b18fe01c2046ce751785022628d80c300e3007c02fce2d17550106100808c8057001c00e8bb2803f017c00f802b174a0104559807101d22eda038c0071b662e642038e111cea2f02020cba5148e08c40168bb6805700ac0cc801e8057007c020802b00e22c9c1b98b93177210747088bb5010313bc61840718082007c16e8071000e11c46d9840701022a9c7088c77156102066628267014a088a03fc3e51b7e0f9a015c07f00562ab401e8124805701fc0158125049204b4022407f818e007a038c231003d00ae020802b13e20c5c077801e808f3a9c69b402b803e08c4015800708e20cbc5538e311a3e3312015c02b0492385c0918dd701a602a46bf4041803e017c5cf8041173e2c8c02382311551011e1c98e5516aa014c2398cc504ce02b2020c05f003e01040038b8e80830924111826704623314554401f8232017c00f8041174201c45948bb302420b6c5df841d1c2231dc5dd4041803e017c08a80af008201446304041808e0c542a98bc31cea2ee200fc0410242010402f8ba1003e2ecc038c38d06a200961b58a42803f0104012805f1742092470d8bbb062a0bcc00f80d7155d007e124801e80830104012805f023a0e341248e1b0aa62e9c61d8bc280833184012804100a3154c0038b9a8083092402085530446047c55a404184920bcc00fc0511a9a04b400f81370051007e00f84c51bb203ac020807f08590096012805f174a27dc18b8bbd05f6104c5e24025804a01c4272839680e3017c05f402580be009405f807113e62ca418b82fb083a2efa038c387062e011a012c05f004a2e7c5d989f1062e0bec2098bb8804b0094038808113e62abc18b80d6810301c41c3831701020be41c98373154d01c65548007171e00f608f8ce6804b00945d089f3062e0bec203803d000e2e5201ec2490fc600f409b80dd007e062c70b806904be053c0384025870e009418b808105f6104c08d40818492387420982c107420422012c9ed000e2e3c0128081011100960128249022502266818ba2808f3894023408781a22aba040cba108262e9a02fc0f102d6) (ReplayFast.packedGroup 6 0xa400e84f300de000420083ff0122011c2b6846d0041006600c8029003a13cc1a6855314aa01bc000840107fe00c4585809101ce0124133846101fd00c6037800108020ffc048804708de15b2014c0290062009c00cc019003900c6279802900570bc45284029809613ac002802a803b004c00e84f30176007401484eb09e6154c0978be08053007427884f30047154c5ea40218aa62f6200ec01d09e62f2c2798021044208941198a511c82009a010c4f309e22f442758bdb062a099c17184f309e22f442758bdb062a25e44ba8bdd06c61a6c55b82fb05f2103420c838307120b941ae835b090a014c22d85f314a22d9c2f380ff07dd00762798bcb09e613c45e884eb17b60c545eb82e306d6294200bc03f1791004e00280070026007400b80750aa6012c01c8bc4803b004c053804b1766012c05386910039005e67080138026005c00dc0050096017a00bc005001e004c02582dd1482074402c802d1751004e00980078096001a009c005001e012c0b7801f002e00a400940178096007c00d8103021e152413b80168037007c1b3802d07522912009c04b0099003e007804b000a0032007c0050026003c02580be80270014025806f00660b5c007816f00c2006c01080350026012c024806f0045008600d82d7009605bc0378033002637ec01080370092008e2308553004603ca010c5530096016c4fc401b809601bc01980211765003e0aa800505ba012c0b78b9d0086003c1a68012801f012c5d382dd03a234e45d1804b15ee11d40828b9f12b6257c0338a3f003601440cb803106360c641c580a10002003c1ef836302f5006e0258a3f15ee0b744f6801b00aa0c74591805119660412030c06f00b1016e0258bb116062cb47258bc280b30d34025816f01f234e40194043803e2e72007c11106a6308c030845d038a1332001c233008600647098003001d010e11985590002337c03c827304de016401e8519020e05142b3804310990166748826302a1006600c800e80ab08f405a405185f6101c050404b98ce08cc11c822102ee099c0c58cd30379011e2c1809080870674000803d0a32144c0b2855908a6101426d848f1cda0cf201ec345009500ee0538e948067007c0234027972a00960138008801b00340128aaf05ba029c555801f1a722ac40aa800115520fa47064029814e0b74009402581a200360068025001222dc5ca4025801222dc06640219bf6007200bc56f0b0a00ba009cd3901f10036006801f014e0082006c009014e003445b8b90801b0b7469c80a701d203e2004c00d0066003400480a70026007c00b8046802701dc006c00d001200a455780a7004a2aaa006c009005200ec009800d19c22eaa01dc00d0012029c027802183a2011a006c029001200340128ba0801b002400f84f3005200340128020801b00240068025809e007a006c00900522efc20e800d16b60bec0648317062a08e44f98e1b177500360048029001a2ecc0128cfe8053002406883d5002600242a98ba7007600f45b08029165a0ecc5dc8e43011900f60048553007a00345dc403d807633940608b2c807731fc5d8403380ee004e0048013010d008615c8b288027002408c800903c200e463681be801300240278009002600cc01d8021010200f41d48ad503322b8201ecabf03322b1201dc009014e004c0108abd014e04345644033801231ec0278471016d00860aa800880270024027800908ea004c01980091bae008401d803d05821f8c02183df1cb1010e04987e2807b03a45a3403b98f638c41c9803d0076014417c831501022d1201dc0511c72077459b4033818e0022010c00908ea00cc0108013001205bc6eb8049067600ec203841d07ce173c609403b875204ac05c80a70192031411c814d04a2087c111822504ce05840af810101f6070c0e3845b09060f9c1f2807f00da0fa424d82e51c120c440cd85bf0b7a019402c8555101100ce00484750042004c0048033080e10741f3845b0076391c609403b83c236b406a40338026008400482dd00d2020405280551891008600480b9019e36ca009c009009e00840048013014e01ac0168a68804300240098c7b014e38c4028815517d1004e00980090042029c0638b3d19ce099c7318a628043029c0108bfb198a343c13381c10102364a010c0b9014e11c46bf8db300fe0fa4705817080270024053801317f6078403e4013814e07bc0574009802600cc01d80091522092404c8084801300842798045013a13a40f480090309008601d803318fe2b2c0108ad315ba061c56f403b807600cc038403b80b6010c279803b0066008400982b916860e3c27982b918f6011416582cf016238d44ed405b8076107447580210066010c01d841d0026384460480451a72002468a4043808600ec01980210026016c1c780d7057200f42778c3b1829016e5a1803d1815010e019803b004202b201dc03b09e6010c00484e8808700cc01d8c7f18f613cc0c48243008632ec1128045045e34540588bff01162822021c0130042043a01dc021006600ec63f806b180100ee63f8bf8806700cc0218553007633c40d381c115ca03d4022404380760084039403b806602a401985530042004c01d8b49057200f4734403b882a38e46098e431d6630440048d15008900ce2a982f118fe29aa010c0a30066008404a8cf08067)) (q (ReplayFast.packedGroup 4 0x17461e80570a9a0012005c001003600040048025002900260008028800b00140e98289005d001616181de800305540008233000a005c633822101c2096c1398107004100162388db3073a007a000c001014e00140e88032800b0034118801680030024002800102ce0fd40c184d3003e002c008401f80020fd416e84e908e2052c73780e080170d3400b82dd09d2029c27b80e10a9606aa004cc7b0012020461884f3008a0b2c005801f02fa0694020400b8462002c10885171af6387a00fc01918f6002402281e71d1a007c61884f30462029c041803b1c6612bc1d583c90266144a00bc01705ba34e40bc401785ba34e400b401f835e050200bc04f02aa00b400b80130046007c5c7402d802e004c0538bc7005a2932011c02d0752294a00fc2f11495007600c8078802b008c5e8400385be0f54001801d09d1000e06c82f300060bc400f4003802a0f54001400f82aa003a00cc01919f211d465d8c9b015609dc285856f055e008404d82130a2600f400040218a3214541e68378803311d465d8c9b05ae00641ac40178026004600b8b9301c602cc0538bcf179213ec008401785e2293a008ca4f13fe0b7c00b801103a20084582401f803e2e42014c0150005003e0078ce280430c5c028401989d2003e00c801d05be13c400740198032) (q (ReplayFast.packedGroup 2 0x160048024800300240098001004e0094066400380060044003800c80070b6c007800b001a05640018004801f003c06c800c801f003400780070021003e0e48ce1010a018c04f400d800200aa003c15900020d3400c804908c2060400e827302160d4c1b180fd0a3100160008005004a001c05e4005801e) (ReplayFast.packedGroup 0 0x4c00280030001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20358 : (runProg 6 (evenMask 217) (s20358,get4 s20358 0) p20358).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h21 h50 h57 h70 h73 h89 h118 h122 h123 h125
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u85 := (R u21 Z1042 21)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u114 := (R u122 (R u118 (R u113 Z2553 113) 118) 122)
  have u117 := (R u125 (R u118 (R u113 Z2712 113) 118) 125)
  have u54 := (R u118 Z2734 118)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u61 := (R u125 Z3105 125)
  have u126 := (R u125 (R u122 (R u118 Z3189 118) 122) 125)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u199 := (R u129 Z3323 129)
  have u200 := (R u199 Z3324 199)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u159 := (R Z3608 u196 196)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s20358 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z5299,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u32 Z1218 32),Z6812,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u122 Z2179 122),Z7778,(R u122 Z2179 122),(R u122 Z2179 122)⟩,Z3827⟩,⟨⟨Z349,Z5694,Z349,Z349⟩,⟨(R u32 Z1533 32),Z7040,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2351 48),Z4778⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z6113,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1797,Z7211,Z1797,Z1797⟩,Z2660,(R Z4950 u126 126)⟩,⟨⟨Z980,Z6534,Z980,Z980⟩,⟨(R Z1972 u70 70),Z7464,(R Z1972 u70 70),(R Z1972 u70 70)⟩,Z3236,(R Z5113 u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5366,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R Z6895 u70 70),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,Z2219,Z3884⟩,⟨⟨Z478,(R Z5833 u126 126),Z478,Z478⟩,⟨(R Z1598 u159 159),Z7076,(R Z1598 u159 159),(R Z1598 u159 159)⟩,(R u48 Z2406 48),(R Z4824 u126 126)⟩,⟨⟨(R Z719 u70 70),Z6182,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1840,(R Z7305 u123 123),Z1840,Z1840⟩,Z2797,Z5002⟩,⟨⟨Z1021,Z6658,Z1021,Z1021⟩,⟨Z2015,Z7524,Z2015,Z2015⟩,Z3395,Z5165⟩⟩,⟨⟨⟨Z178,(R Z5406 u126 126),Z178,Z178⟩,⟨Z1385,(R Z6950 u70 70),Z1385,Z1385⟩,(R u48 Z2253 48),Z4572⟩,⟨⟨Z531,Z5958,Z531,Z531⟩,⟨(R u32 Z1642 32),Z7130,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u48 Z2456 48),(R Z4881 u126 126)⟩,⟨⟨Z773,Z6272,Z773,Z773⟩,⟨Z1865,Z7364,Z1865,Z1865⟩,Z2865,Z5046⟩,⟨⟨Z1095,Z6744,Z1095,Z1095⟩,⟨(R u48 Z2048 48),Z7553,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3515,Z5200⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z5559,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1452 96),(R (R Z6999 u70 70) u123 123),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2313,Z4751⟩,⟨⟨Z568,(R Z6042 u70 70),Z568,Z568⟩,⟨Z1723,Z7159,Z1723,Z1723⟩,(R u112 Z2483 112),Z4917⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z6366,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R Z1923 u117 117),(R Z7409 u123 123),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3005,Z5078⟩,⟨⟨(R u21 Z1164 21),Z6779,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2130 u121 121),(R Z7621 u123 123),(R Z2130 u121 121),(R Z2130 u121 121)⟩,Z3684,Z5251⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5311,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 Z1232 96),Z6849,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2191,Z7797,Z2191,Z2191⟩,Z3832⟩,⟨⟨Z353,Z5704,Z353,Z353⟩,⟨(R u96 Z1547 96),Z7055,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u48 Z2361 48),Z4793⟩,⟨⟨(R Z666 u73 73),Z6130,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1814,Z7223,Z1814,Z1814⟩,Z2664,Z4971⟩,⟨⟨(R Z988 u81 81),(R Z6562 u123 123),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1984,(R Z7472 u123 123),Z1984,Z1984⟩,(R Z3262 u123 123),Z5132⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5378,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u89 Z1335 89),(R Z6913 u70 70),(R u89 Z1335 89),(R u89 Z1335 89)⟩,Z2230,(R Z4044 u126 126)⟩,⟨⟨Z501,Z5843,Z501,Z501⟩,⟨(R u96 Z1602 96),Z7085,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u48 Z2410 48),Z4843⟩,⟨⟨Z724,Z6202,Z724,Z724⟩,⟨Z1846,Z7313,Z1846,Z1846⟩,Z2819,Z5016⟩,⟨⟨Z1028,(R Z6715 u70 70),Z1028,Z1028⟩,⟨Z2022,Z7531,Z2022,Z2022⟩,Z3433,Z5173⟩⟩,⟨⟨⟨Z191,(R Z5417 u126 126),Z191,Z191⟩,⟨(R u89 Z1400 89),(R (R Z6957 u70 70) u123 123),(R u89 Z1400 89),(R u89 Z1400 89)⟩,(R u112 Z2269 112),Z4733⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5974,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1646 96),Z7137,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u48 Z2468 48),Z4888⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6298,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1869,(R Z7375 u123 123),Z1869,Z1869⟩,(R u118 Z2870 118),Z5057⟩,⟨⟨(R u21 Z1101 21),Z6756,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u112 Z2064 112),Z7589,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3615,(R Z5206 u126 126)⟩⟩,⟨⟨⟨Z308,Z5568,Z308,Z308⟩,⟨(R u21 Z1474 21),(R Z7005 u70 70),(R u21 Z1474 21),(R u21 Z1474 21)⟩,(R u125 Z2331 125),Z4758⟩,⟨⟨Z591,(R Z6062 u70 70),Z591,Z591⟩,⟨Z1749,Z7175,Z1749,Z1749⟩,(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117) u121 121),Z4923⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z6378,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1929,(R Z7421 u123 123),Z1929,Z1929⟩,(R Z3103 u123 123),(R Z5086 u126 126)⟩,⟨⟨Z1181,Z6786,Z1181,Z1181⟩,⟨Z2136,Z7737,Z2136,Z2136⟩,Z3712,(R Z5256 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z5338 u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 Z1241 96),Z6870,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2202,(R Z7806 u123 123),Z2202,Z2202⟩,Z3875⟩,⟨⟨Z379,(R Z5766 u126 126),Z379,Z379⟩,⟨(R u96 Z1559 96),Z7061,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2376 112),Z4803⟩,⟨⟨Z676,Z6142,Z676,Z676⟩,⟨Z1819,Z7265,Z1819,Z1819⟩,(R Z2680 u114 114),Z4992⟩,⟨⟨Z992,Z6586,Z992,Z992⟩,⟨Z1993,Z7492,Z1993,Z1993⟩,(R u48 (R u32 Z3284 32) 48),Z5148⟩⟩,⟨⟨⟨Z141,Z5393,Z141,Z141⟩,⟨(R u89 Z1341 89),(R Z6932 u70 70),(R u89 Z1341 89),(R u89 Z1341 89)⟩,(R Z2238 u123 123),Z4292⟩,⟨⟨(R Z507 u73 73),(R Z5871 u126 126),(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u96 Z1606 96),Z7089,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2430 112),Z4860⟩,⟨⟨Z742,Z6234,Z742,Z742⟩,⟨Z1852,Z7325,Z1852,Z1852⟩,Z2832,Z5023⟩,⟨⟨Z1037,(R (R Z6729 u70 70) u123 123),Z1037,Z1037⟩,⟨Z2030,(R Z7537 u123 123),Z2030,Z2030⟩,Z3452,(R Z5181 u126 126)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5473,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1419 32),(R Z6964 u70 70),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2279 112),Z4737⟩,⟨⟨Z557,Z5998,Z557,Z557⟩,⟨(R u96 Z1653 96),(R Z7143 u123 123),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u112 Z2473 112),Z4905⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6324,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z7393 u123 123),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,Z2891,Z5063⟩,⟨⟨(R u118 Z1139 118),(R Z6762 u123 123),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u112 Z2073 112),Z7598,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3619,Z5223⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z5583,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨(R u125 Z1502 125),(R Z7016 u70 70),(R u125 Z1502 125),(R u125 Z1502 125)⟩,(R u125 Z2338 125),Z4764⟩,⟨⟨Z617,(R Z6074 u70 70),Z617,Z617⟩,⟨(R Z1763 u114 114),Z7182,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u113 Z2613 113),Z4932⟩,⟨⟨Z941,Z6414,Z941,Z941⟩,⟨Z1942,Z7449,Z1942,Z1942⟩,(R (R u125 (R (R Z3156 u117 117) u121 121) 125) u126 126),Z5094⟩,⟨⟨(R Z1196 u85 85),Z6798,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2161 u58 58),(R Z7746 u123 123),(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3758,Z5273⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5357,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z1247 96),(R Z6891 u70 70),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2206,(R Z7838 u123 123),Z2206,Z2206⟩,Z3879⟩,⟨⟨Z459,(R Z5777 u126 126),Z459,Z459⟩,⟨(R u32 Z1579 32),Z7068,(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u112 Z2389 112),Z4816⟩,⟨⟨Z692,Z6155,Z692,Z692⟩,⟨Z1824,(R Z7281 u123 123),Z1824,Z1824⟩,(R (R u118 (R (R Z2785 u114 114) u117 117) 118) u126 126),Z4998⟩,⟨⟨Z1005,Z6614,Z1005,Z1005⟩,⟨Z2004,Z7497,Z2004,Z2004⟩,Z3335,Z5153⟩⟩,⟨⟨⟨Z161,Z5399,Z161,Z161⟩,⟨Z1360,(R Z6939 u70 70),Z1360,Z1360⟩,Z2242,Z4492⟩,⟨⟨Z512,Z5895,Z512,Z512⟩,⟨(R u32 Z1636 32),Z7103,(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u112 Z2434 112),Z4868⟩,⟨⟨Z768,Z6258,Z768,Z768⟩,⟨Z1859,Z7355,Z1859,Z1859⟩,(R Z2836 u117 117),Z5038⟩,⟨⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149),Z6738,(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149)⟩,⟨(R u48 Z2039 48),(R Z7544 u123 123),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3465,(R Z5192 u126 126)⟩⟩,⟨⟨⟨Z262,Z5528,Z262,Z262⟩,⟨(R u96 Z1445 96),(R Z6993 u70 70),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2287 112),Z4744⟩,⟨⟨(R Z562 u73 73),(R Z6022 u123 123),(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7150 u123 123),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u112 Z2477 112),Z4911⟩,⟨⟨Z883,Z6350,Z883,Z883⟩,⟨Z1906,Z7403,Z1906,Z1906⟩,(R (R u122 (R (R Z2994 u114 114) u121 121) 122) u126 126),Z5067⟩,⟨⟨(R u21 Z1159 21),Z6770,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u57 Z2086 57),(R Z7610 u123 123),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3658,(R Z5233 u126 126)⟩⟩,⟨⟨⟨Z329,(R Z5685 u126 126),Z329,Z329⟩,⟨(R u32 Z1522 32),(R (R Z7025 u70 70) u123 123),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2343,Z4774⟩,⟨⟨Z628,(R (R Z6094 u70 70) u123 123),Z628,Z628⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z7206,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,Z2628,Z4940⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z6423,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1955,Z7455,Z1955,Z1955⟩,(R (R Z3184 u54 54) u58 58),Z5107⟩,⟨⟨(R u32 Z1203 32),(R Z6804 u123 123),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u122 Z2170 122),Z7769,(R u122 Z2170 122),(R u122 Z2170 122)⟩,Z3762,Z5286⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5301 u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 Z1219 32),Z6814,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u122 Z2182 122),Z7783,(R u122 Z2182 122),(R u122 Z2182 122)⟩,Z3829⟩,⟨⟨Z350,Z5695,Z350,Z350⟩,⟨(R u32 Z1534 32),Z7049,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u48 Z2352 48),Z4789⟩,⟨⟨Z654,Z6114,Z654,Z654⟩,⟨Z1799,(R Z7213 u123 123),Z1799,Z1799⟩,Z2661,Z4957⟩,⟨⟨(R Z983 u81 81),Z6538,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1977,(R Z7466 u123 123),Z1977,Z1977⟩,(R u125 Z3251 125),Z5114⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5374,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R Z6897 u70 70),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,Z2224,Z3885⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5839,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1599 96),Z7078,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u48 Z2407 48),Z4828⟩,⟨⟨Z720,Z6184,Z720,Z720⟩,⟨Z1843,Z7310,Z1843,Z1843⟩,Z2807,Z5013⟩,⟨⟨Z1022,(R Z6666 u123 123),Z1022,Z1022⟩,⟨Z2016,Z7525,Z2016,Z2016⟩,Z3397,Z5166⟩⟩,⟨⟨⟨Z188,Z5407,Z188,Z188⟩,⟨(R u89 Z1388 89),(R Z6952 u70 70),(R u89 Z1388 89),(R u89 Z1388 89)⟩,(R u48 Z2255 48),Z4624⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5962,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1643 96),Z7131,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u48 Z2457 48),Z4883⟩,⟨⟨Z774,Z6278,Z774,Z774⟩,⟨Z1866,Z7370,Z1866,Z1866⟩,(R Z2866 u54 54),(R Z5049 u126 126)⟩,⟨⟨(R u21 Z1096 21),Z6748,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u48 Z2050 48),(R Z7555 u123 123),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3572,Z5201⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5560,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1457 96),(R Z7001 u70 70),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R Z2318 u61 61),Z4752⟩,⟨⟨Z569,(R Z6046 u70 70),Z569,Z569⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R Z7161 u123 123),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,(R u112 Z2485 112),(R Z4919 u126 126)⟩,⟨⟨Z920,Z6370,Z920,Z920⟩,⟨Z1924,Z7413,Z1924,Z1924⟩,Z3018,Z5080⟩,⟨⟨Z1166,Z6780,Z1166,Z1166⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z7628 u123 123),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,Z3707,Z5252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5328,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1235 96),Z6859,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2193,Z7799,Z2193,Z2193⟩,Z3861⟩,⟨⟨Z354,(R Z5707 u126 126),Z354,Z354⟩,⟨(R u96 Z1548 96),Z7058,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u48 Z2363 48),Z4795⟩,⟨⟨(R Z667 u73 73),Z6132,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1815,(R Z7225 u123 123),Z1815,Z1815⟩,(R Z2676 u114 114),Z4973⟩,⟨⟨Z989,Z6570,Z989,Z989⟩,⟨Z1988,(R Z7477 u123 123),Z1988,Z1988⟩,(R u48 (R u32 Z3274 32) 48),Z5134⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5380 u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u122 (R u89 Z1337 89) 122),(R (R Z6915 u70 70) u123 123),(R u122 (R u89 Z1337 89) 122),(R u122 (R u89 Z1337 89) 122)⟩,Z2233,Z4056⟩,⟨⟨Z502,(R Z5848 u126 126),Z502,Z502⟩,⟨(R u96 Z1603 96),Z7086,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u48 Z2411 48),(R Z4847 u126 126)⟩,⟨⟨Z735,Z6210,Z735,Z735⟩,⟨Z1847,Z7316,Z1847,Z1847⟩,Z2820,Z5017⟩,⟨⟨Z1031,(R Z6724 u70 70),Z1031,Z1031⟩,⟨Z2024,Z7532,Z2024,Z2024⟩,Z3434,Z5174⟩⟩,⟨⟨⟨Z192,Z5422,Z192,Z192⟩,⟨Z1403,(R Z6961 u70 70),Z1403,Z1403⟩,(R u112 Z2273 112),Z4734⟩,⟨⟨Z544,Z5978,Z544,Z544⟩,⟨(R u96 Z1649 96),Z7138,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u48 Z2469 48),(R Z4892 u126 126)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6310,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1870,Z7377,Z1870,Z1870⟩,(R u118 Z2878 118),Z5058⟩,⟨⟨(R u21 Z1103 21),Z6757,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u112 Z2067 112),Z7590,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3616,Z5208⟩⟩,⟨⟨⟨Z309,(R Z5570 u126 126),Z309,Z309⟩,⟨(R u21 Z1480 21),(R (R Z7007 u70 70) u123 123),(R u21 Z1480 21),(R u21 Z1480 21)⟩,(R u125 Z2333 125),Z4760⟩,⟨⟨Z600,(R Z6064 u70 70),Z600,Z600⟩,⟨(R Z1759 u114 114),Z7178,(R Z1759 u114 114),(R Z1759 u114 114)⟩,(R u113 Z2602 113),Z4927⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z6386,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1931,Z7444,Z1931,Z1931⟩,(R u125 Z3147 125),Z5087⟩,⟨⟨Z1192,Z6787,Z1192,Z1192⟩,⟨Z2145,(R Z7739 u123 123),Z2145,Z2145⟩,Z3713,Z5257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5339,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z1242 96),(R Z6879 u123 123),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2203,(R Z7813 u123 123),Z2203,Z2203⟩,Z3876⟩,⟨⟨(R Z401 u70 70),Z5768,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u32 Z1574 32),Z7062,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2378 112),Z4804⟩,⟨⟨Z677,Z6146,Z677,Z677⟩,⟨Z1820,Z7266,Z1820,Z1820⟩,(R (R u118 (R (R Z2781 u114 114) u117 117) 118) u126 126),Z4994⟩,⟨⟨Z993,(R Z6594 u123 123),Z993,Z993⟩,⟨Z1996,Z7493,Z1996,Z1996⟩,(R u112 (R u96 Z3300 96) 112),Z5149⟩⟩,⟨⟨⟨Z158,(R Z5395 u126 126),Z158,Z158⟩,⟨(R u122 (R u89 Z1342 89) 122),(R Z6936 u70 70),(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,(R Z2239 u123 123),Z4300⟩,⟨⟨(R Z508 u73 73),Z5875,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1607 96),Z7091,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2431 112),Z4861⟩,⟨⟨Z749,Z6238,Z749,Z749⟩,⟨Z1853,(R Z7330 u123 123),Z1853,Z1853⟩,Z2833,Z5030⟩,⟨⟨Z1040,Z6731,Z1040,Z1040⟩,⟨(R u48 Z2032 48),Z7539,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3454,Z5182⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5488,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1430 32),(R Z6965 u70 70),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2280 112),Z4741⟩,⟨⟨(R Z559 u73 73),Z6002,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u96 Z1655 96),Z7145,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u112 Z2474 112),Z4906⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6326,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z7398,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,(R u57 (R u49 Z2907 49) 57),Z5064⟩,⟨⟨(R (R Z1142 u70 70) u85 85),Z6764,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u112 Z2076 112),Z7601,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3620,Z5225⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z5666,(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨(R u125 (R u89 Z1505 89) 125),(R Z7018 u70 70),(R u125 (R u89 Z1505 89) 125),(R u125 (R u89 Z1505 89) 125)⟩,Z2339,(R Z4766 u126 126)⟩,⟨⟨Z618,(R Z6076 u70 70),Z618,Z618⟩,⟨Z1765,(R Z7186 u123 123),Z1765,Z1765⟩,(R u113 Z2614 113),Z4933⟩,⟨⟨(R (R (R Z957 u3 3) u17 17) u147 147),Z6418,(R (R (R Z957 u3 3) u17 17) u147 147),(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨(R Z1948 u54 54),(R Z7451 u123 123),(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R u125 (R (R Z3157 u117 117) u121 121) 125),Z5096⟩,⟨⟨(R Z1198 u85 85),Z6799,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2162 u58 58),Z7750,(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3759,Z5277⟩⟩⟩,⟨⟨⟨⟨(R Z87 u70 70),Z5359,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u89 Z1281 89),(R Z6892 u70 70),(R u89 Z1281 89),(R u89 Z1281 89)⟩,Z2208,Z3880⟩,⟨⟨Z471,(R Z5784 u126 126),Z471,Z471⟩,⟨(R u32 Z1580 32),Z7073,(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2401,Z4817⟩,⟨⟨Z694,(R Z6162 u123 123),Z694,Z694⟩,⟨Z1826,Z7299,Z1826,Z1826⟩,Z2787,Z4999⟩,⟨⟨Z1014,(R Z6622 u123 123),Z1014,Z1014⟩,⟨Z2006,(R Z7499 u123 123),Z2006,Z2006⟩,Z3337,(R Z5155 u126 126)⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),(R Z5401 u126 126),(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨Z1377,(R Z6942 u70 70),Z1377,Z1377⟩,(R u48 Z2243 48),Z4500⟩,⟨⟨Z518,Z5903,Z518,Z518⟩,⟨(R u32 Z1638 32),(R Z7105 u123 123),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u112 Z2435 112),Z4870⟩,⟨⟨Z770,Z6262,Z770,Z770⟩,⟨Z1860,(R Z7360 u123 123),Z1860,Z1860⟩,Z2840,Z5041⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z6739,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R u48 Z2041 48),Z7546,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3467,Z5194⟩⟩,⟨⟨⟨Z263,Z5543,Z263,Z263⟩,⟨(R u96 Z1446 96),(R Z6994 u70 70),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2295,Z4745⟩,⟨⟨(R Z564 u73 73),(R Z6030 u70 70),(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7152,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u112 Z2478 112),Z4912⟩,⟨⟨Z894,Z6361,Z894,Z894⟩,⟨(R Z1918 u117 117),Z7404,(R Z1918 u117 117),(R Z1918 u117 117)⟩,(R (R u122 (R Z2995 u121 121) 122) u126 126),Z5068⟩,⟨⟨(R u21 Z1160 21),Z6772,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u57 Z2095 57),Z7612,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3660,Z5234⟩⟩,⟨⟨⟨Z344,Z5687,Z344,Z344⟩,⟨(R u32 Z1523 32),(R (R Z7032 u70 70) u123 123),(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2348,Z4775⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z6102,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z7207,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,Z2646,Z4942⟩,⟨⟨Z967,Z6426,Z967,Z967⟩,⟨(R u118 Z1956 118),(R Z7459 u123 123),(R u118 Z1956 118),(R u118 Z1956 118)⟩,Z3211,Z5108⟩,⟨⟨(R u32 Z1206 32),Z6808,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2171,Z7772,Z2171,Z2171⟩,Z3763,Z5292⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5302,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 Z1221 32),Z6842,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2184,(R Z7785 u123 123),Z2184,Z2184⟩,Z3830⟩,⟨⟨Z351,Z5697,Z351,Z351⟩,⟨(R u32 Z1535 32),(R Z7051 u123 123),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2359 48),Z4791⟩,⟨⟨Z660,Z6115,Z660,Z660⟩,⟨Z1808,Z7219,Z1808,Z1808⟩,Z2662,Z4960⟩,⟨⟨(R Z985 u81 81),Z6542,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1978,Z7468,Z1978,Z1978⟩,(R u125 Z3252 125),Z5128⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5376,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1307,(R (R Z6899 u70 70) u123 123),Z1307,Z1307⟩,Z2226,Z3886⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),(R Z5841 u126 126),(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1600 96),(R Z7080 u123 123),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u48 Z2408 48),Z4839⟩,⟨⟨(R Z721 u70 70),Z6194,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1844,Z7311,Z1844,Z1844⟩,(R (R (R Z2810 u51 51) u53 53) u183 183),Z5014⟩,⟨⟨Z1023,(R Z6694 u123 123),Z1023,Z1023⟩,⟨Z2017,Z7527,Z2017,Z2017⟩,Z3399,Z5168⟩⟩,⟨⟨⟨Z189,(R Z5413 u126 126),Z189,Z189⟩,⟨(R u89 Z1389 89),(R Z6953 u70 70),(R u89 Z1389 89),(R u89 Z1389 89)⟩,(R u48 Z2260 48),Z4632⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5966,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1644 96),Z7133,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u48 Z2460 48),Z4885⟩,⟨⟨Z775,(R Z6286 u123 123),Z775,Z775⟩,⟨Z1867,Z7371,Z1867,Z1867⟩,(R u118 Z2867 118),(R Z5052 u126 126)⟩,⟨⟨(R u21 Z1098 21),Z6750,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u112 Z2058 112),(R Z7562 u123 123),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3579,Z5202⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),(R Z5564 u126 126),(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1458 96),(R Z7002 u70 70),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u125 Z2327 125),Z4753⟩,⟨⟨Z588,(R Z6048 u70 70),Z588,Z588⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R Z7168 u123 123),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,(R u112 Z2487 112),Z4920⟩,⟨⟨Z926,Z6373,Z926,Z926⟩,⟨Z1925,Z7415,Z1925,Z1925⟩,(R u122 Z3092 122),Z5081⟩,⟨⟨Z1167,Z6784,Z1167,Z1167⟩,⟨(R (R Z2134 u73 73) u121 121),Z7733,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,Z3708,Z5254⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z5330,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R u96 Z1236 96),(R Z6861 u123 123),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2197,(R Z7801 u123 123),Z2197,Z2197⟩,Z3873⟩,⟨⟨Z377,Z5713,Z377,Z377⟩,⟨(R u96 Z1556 96),Z7059,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u48 Z2364 48),(R Z4797 u126 126)⟩,⟨⟨(R Z669 u73 73),Z6134,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1817,(R Z7255 u123 123),Z1817,Z1817⟩,(R Z2677 u114 114),Z4975⟩,⟨⟨Z990,Z6574,Z990,Z990⟩,⟨Z1989,(R Z7484 u123 123),Z1989,Z1989⟩,(R u48 (R u32 Z3280 32) 48),(R Z5136 u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5390,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u89 Z1338 89),(R Z6917 u70 70),(R u89 Z1338 89),(R u89 Z1338 89)⟩,(R Z2236 u123 123),Z4084⟩,⟨⟨Z504,(R Z5858 u126 126),Z504,Z504⟩,⟨(R u96 Z1604 96),Z7087,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2428 112),Z4849⟩,⟨⟨Z738,Z6218,Z738,Z738⟩,⟨Z1848,(R Z7318 u123 123),Z1848,Z1848⟩,Z2821,(R Z5019 u126 126)⟩,⟨⟨Z1034,(R Z6725 u70 70),Z1034,Z1034⟩,⟨Z2025,Z7533,Z2025,Z2025⟩,Z3436,Z5177⟩⟩,⟨⟨⟨Z193,Z5433,Z193,Z193⟩,⟨(R Z1411 u123 123),(R Z6962 u70 70),(R Z1411 u123 123),(R Z1411 u123 123)⟩,(R u112 Z2274 112),Z4735⟩,⟨⟨Z545,Z5990,Z545,Z545⟩,⟨(R u96 Z1650 96),Z7139,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u48 Z2471 48),(R Z4899 u126 126)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6314,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1871,Z7379,Z1871,Z1871⟩,(R u118 Z2879 118),Z5059⟩,⟨⟨Z1107,Z6758,Z1107,Z1107⟩,⟨(R u112 Z2070 112),(R Z7595 u123 123),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3617,Z5213⟩⟩,⟨⟨⟨Z310,(R Z5575 u126 126),Z310,Z310⟩,⟨(R (R Z1489 u25 25) u61 61),(R Z7009 u70 70),(R (R Z1489 u25 25) u61 61),(R (R Z1489 u25 25) u61 61)⟩,(R u125 Z2335 125),Z4761⟩,⟨⟨Z614,(R Z6066 u70 70),Z614,Z614⟩,⟨(R Z1761 u114 114),Z7179,(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R u113 Z2604 113),Z4929⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R Z6394 u123 123),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1933,Z7445,Z1933,Z1933⟩,(R (R u125 (R (R Z3152 u117 117) u121 121) 125) u126 126),Z5088⟩,⟨⟨Z1193,Z6796,Z1193,Z1193⟩,⟨Z2154,Z7741,Z2154,Z2154⟩,Z3715,Z5269⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z5353,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u96 Z1244 96),(R Z6886 u70 70),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2204,Z7819,Z2204,Z2204⟩,Z3877⟩,⟨⟨(R Z403 u70 70),Z5770,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u32 Z1577 32),Z7064,(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u112 Z2385 112),Z4805⟩,⟨⟨Z678,Z6153,Z678,Z678⟩,⟨Z1821,Z7272,Z1821,Z1821⟩,(R (R u118 (R (R Z2782 u114 114) u117 117) 118) u126 126),Z4995⟩,⟨⟨Z999,Z6602,Z999,Z999⟩,⟨Z2001,Z7494,Z2001,Z2001⟩,(R u112 (R u96 Z3309 96) 112),Z5150⟩⟩,⟨⟨⟨Z159,Z5396,Z159,Z159⟩,⟨(R u122 (R u89 Z1343 89) 122),(R Z6937 u70 70),(R u122 (R u89 Z1343 89) 122),(R u122 (R u89 Z1343 89) 122)⟩,(R Z2240 u123 123),Z4400⟩,⟨⟨(R Z509 u73 73),(R Z5879 u70 70),(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u96 Z1608 96),(R Z7093 u123 123),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2432 112),Z4864⟩,⟨⟨Z761,Z6242,Z761,Z761⟩,⟨Z1854,Z7353,Z1854,Z1854⟩,(R Z2834 u117 117),Z5032⟩,⟨⟨Z1041,Z6734,Z1041,Z1041⟩,⟨(R u48 Z2035 48),Z7540,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3456,(R Z5188 u126 126)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R Z5497 u126 126),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u96 Z1440 96),(R (R Z6969 u70 70) u123 123),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2281 112),Z4742⟩,⟨⟨(R Z560 u73 73),Z6006,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u96 Z1658 96),Z7146,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u112 Z2475 112),Z4907⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6334,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z7401,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,(R u122 Z2988 122),Z5065⟩,⟨⟨Z1148,Z6765,Z1148,Z1148⟩,⟨Z2083,(R Z7603 u123 123),Z2083,Z2083⟩,Z3654,Z5228⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),(R Z5670 u126 126),(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R u125 Z1508 125),(R (R Z7020 u70 70) u123 123),(R u125 Z1508 125),(R u125 Z1508 125)⟩,(R u125 Z2340 125),Z4768⟩,⟨⟨Z621,(R Z6078 u70 70),Z621,Z621⟩,⟨Z1770,Z7202,Z1770,Z1770⟩,(R u113 Z2617 113),(R Z4935 u126 126)⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z6421,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1951,Z7453,Z1951,Z1951⟩,(R (R (R Z3179 u54 54) u58 58) u61 61),Z5105⟩,⟨⟨Z1199,Z6800,Z1199,Z1199⟩,⟨(R u122 Z2165 122),(R Z7752 u123 123),(R u122 Z2165 122),(R u122 Z2165 122)⟩,Z3760,Z5279⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z5361 u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),(R Z6893 u70 70),(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,Z2209,Z3881⟩,⟨⟨Z472,Z5817,Z472,Z472⟩,⟨(R u32 Z1581 32),Z7074,(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u48 Z2403 48),Z4818⟩,⟨⟨Z695,Z6170,Z695,Z695⟩,⟨Z1828,Z7300,Z1828,Z1828⟩,Z2795,(R Z5000 u126 126)⟩,⟨⟨Z1018,Z6630,Z1018,Z1018⟩,⟨Z2007,Z7522,Z2007,Z2007⟩,Z3339,Z5156⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z5402,(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨Z1380,(R (R Z6944 u70 70) u123 123),Z1380,Z1380⟩,(R u48 Z2247 48),Z4564⟩,⟨⟨Z519,Z5919,Z519,Z519⟩,⟨(R u32 Z1639 32),Z7128,(R u32 Z1639 32),(R u32 Z1639 32)⟩,(R u112 Z2436 112),Z4876⟩,⟨⟨Z771,Z6266,Z771,Z771⟩,⟨Z1863,Z7362,Z1863,Z1863⟩,(R Z2862 u54 54),Z5043⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z6741,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R u48 Z2045 48),Z7548,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3510,Z5196⟩⟩,⟨⟨⟨Z267,Z5547,Z267,Z267⟩,⟨(R u96 Z1450 96),(R Z6995 u70 70),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2304,Z4747⟩,⟨⟨Z565,(R Z6034 u70 70),Z565,Z565⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7154,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u112 Z2480 112),Z4914⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z6362,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R Z1920 u117 117),Z7405,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u122 (R (R Z2996 u114 114) u121 121) 122),Z5069⟩,⟨⟨(R u21 Z1161 21),Z6773,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z7616 u123 123),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,Z3672,Z5248⟩⟩,⟨⟨⟨Z347,Z5689,Z347,Z347⟩,⟨(R u32 Z1530 32),Z7037,(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u48 Z2349 48),Z4776⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z6106,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z7208,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,Z2647,Z4946⟩,⟨⟨Z971,Z6434,Z971,Z971⟩,⟨(R u118 Z1958 118),Z7461,(R u118 Z1958 118),(R u118 Z1958 118)⟩,(R Z3234 u61 61),Z5109⟩,⟨⟨(R u32 Z1210 32),Z6809,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u122 Z2172 122),(R Z7774 u123 123),(R u122 Z2172 122),(R u122 Z2172 122)⟩,Z3764,Z5293⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z5308 u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 Z1229 96),Z6848,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2189,(R Z7792 u123 123),Z2189,Z2189⟩,Z3831⟩,⟨⟨Z352,(R Z5703 u126 126),Z352,Z352⟩,⟨(R u96 Z1546 96),Z7053,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u48 Z2360 48),Z4792⟩,⟨⟨(R Z665 u73 73),Z6118,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1813,Z7221,Z1813,Z1813⟩,Z2663,Z4969⟩,⟨⟨(R Z986 u81 81),Z6546,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1981,Z7470,Z1981,Z1981⟩,(R u125 Z3253 125),Z5131⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5377,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1321,(R Z6908 u70 70),Z1321,Z1321⟩,Z2228,Z3976⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5842,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1601 96),Z7082,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u48 Z2409 48),Z4842⟩,⟨⟨(R Z723 u70 70),Z6198,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1845,Z7312,Z1845,Z1845⟩,Z2818,Z5015⟩,⟨⟨Z1025,(R Z6713 u70 70),Z1025,Z1025⟩,⟨Z2019,(R Z7529 u123 123),Z2019,Z2019⟩,Z3432,Z5172⟩⟩,⟨⟨⟨Z190,Z5414,Z190,Z190⟩,⟨(R u89 Z1397 89),(R Z6955 u70 70),(R u89 Z1397 89),(R u89 Z1397 89)⟩,(R u48 Z2261 48),(R Z4716 u126 126)⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5970,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1645 96),(R Z7135 u123 123),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u48 Z2465 48),(R Z4887 u126 126)⟩,⟨⟨Z777,Z6294,Z777,Z777⟩,⟨Z1868,Z7373,Z1868,Z1868⟩,(R u118 Z2869 118),(R Z5056 u126 126)⟩,⟨⟨(R u21 Z1100 21),Z6751,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u112 Z2061 112),Z7588,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3589,Z5204⟩⟩,⟨⟨⟨Z300,Z5566,Z300,Z300⟩,⟨Z1466,(R Z7003 u70 70),Z1466,Z1466⟩,(R u125 Z2329 125),Z4754⟩,⟨⟨Z590,(R Z6050 u70 70),Z590,Z590⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z7174,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,(R u113 Z2513 113),Z4921⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z6375,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1928,Z7416,Z1928,Z1928⟩,(R u122 Z3093 122),Z5082⟩,⟨⟨Z1180,Z6785,Z1180,Z1180⟩,⟨(R (R Z2135 u73 73) u121 121),Z7734,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,Z3710,Z5255⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z5333,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u96 Z1238 96),Z6865,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2199,Z7804,Z2199,Z2199⟩,Z3874⟩,⟨⟨Z378,Z5764,Z378,Z378⟩,⟨(R u96 Z1557 96),Z7060,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2375 112),Z4799⟩,⟨⟨(R Z670 u73 73),Z6138,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1818,Z7258,Z1818,Z1818⟩,(R Z2678 u114 114),Z4981⟩,⟨⟨Z991,Z6578,Z991,Z991⟩,⟨Z1990,Z7491,Z1990,Z1990⟩,(R u48 (R u32 Z3283 32) 48),Z5138⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5391,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u122 (R u89 Z1340 89) 122),(R Z6926 u70 70),(R u122 (R u89 Z1340 89) 122),(R u122 (R u89 Z1340 89) 122)⟩,Z2237,Z4104⟩,⟨⟨(R Z506 u73 73),(R Z5862 u126 126),(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u96 Z1605 96),Z7088,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2429 112),Z4859⟩,⟨⟨Z741,(R Z6226 u123 123),Z741,Z741⟩,⟨Z1850,Z7323,Z1850,Z1850⟩,Z2830,Z5020⟩,⟨⟨Z1036,(R Z6727 u70 70),Z1036,Z1036⟩,⟨Z2028,Z7535,Z2028,Z2028⟩,Z3439,Z5179⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5464,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1418 32),(R Z6963 u70 70),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u112 Z2275 112),Z4736⟩,⟨⟨Z555,Z5994,Z555,Z555⟩,⟨(R u96 Z1652 96),Z7141,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 Z2472 112),Z4904⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6322,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1873,(R Z7386 u123 123),Z1873,Z1873⟩,(R u118 Z2882 118),Z5061⟩,⟨⟨(R u118 Z1134 118),Z6760,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u112 Z2071 112),Z7597,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3618,Z5214⟩⟩,⟨⟨⟨Z320,(R Z5582 u126 126),Z320,Z320⟩,⟨(R u125 (R u89 Z1499 89) 125),(R (R Z7014 u70 70) u123 123),(R u125 (R u89 Z1499 89) 125),(R u125 (R u89 Z1499 89) 125)⟩,(R u125 Z2337 125),Z4762⟩,⟨⟨Z616,(R Z6070 u70 70),Z616,Z616⟩,⟨(R Z1762 u114 114),Z7181,(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R u113 Z2605 113),Z4931⟩,⟨⟨Z936,Z6410,Z936,Z936⟩,⟨Z1937,Z7446,Z1937,Z1937⟩,(R (R u125 (R (R Z3153 u117 117) u121 121) 125) u126 126),Z5092⟩,⟨⟨(R Z1195 u85 85),Z6797,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2159 u58 58),Z7744,(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3738,Z5271⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z5356,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u96 Z1245 96),(R Z6887 u70 70),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2205,(R Z7828 u123 123),Z2205,Z2205⟩,Z3878⟩,⟨⟨(R Z405 u70 70),(R Z5772 u126 126),(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u32 Z1578 32),(R Z7066 u123 123),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2387 112),Z4807⟩,⟨⟨Z688,Z6154,Z688,Z688⟩,⟨Z1822,Z7274,Z1822,Z1822⟩,(R u118 (R (R Z2783 u114 114) u117 117) 118),Z4996⟩,⟨⟨Z1003,Z6606,Z1003,Z1003⟩,⟨Z2002,Z7495,Z2002,Z2002⟩,(R u112 (R u96 Z3310 96) 112),Z5151⟩⟩,⟨⟨⟨Z160,Z5397,Z160,Z160⟩,⟨(R u122 Z1353 122),(R Z6938 u70 70),(R u122 Z1353 122),(R u122 Z1353 122)⟩,(R Z2241 u123 123),Z4408⟩,⟨⟨(R Z510 u73 73),Z5883,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u32 Z1630 32),Z7100,(R u32 Z1630 32),(R u32 Z1630 32)⟩,(R u112 Z2433 112),(R Z4866 u126 126)⟩,⟨⟨Z767,Z6254,Z767,Z767⟩,⟨Z1857,Z7354,Z1857,Z1857⟩,(R Z2835 u117 117),Z5036⟩,⟨⟨(R u21 Z1044 21),Z6735,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u48 Z2038 48),Z7542,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3460,Z5189⟩⟩,⟨⟨⟨Z261,Z5526,Z261,Z261⟩,⟨(R u96 Z1444 96),(R Z6992 u70 70),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2285 112),Z4743⟩,⟨⟨(R Z561 u73 73),Z6014,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7148,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u112 Z2476 112),Z4909⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6342 u123 123),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1899,Z7402,Z1899,Z1899⟩,(R (R u122 (R (R Z2993 u114 114) u121 121) 122) u126 126),Z5066⟩,⟨⟨(R u21 Z1149 21),Z6766,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2084,Z7605,Z2084,Z2084⟩,Z3656,Z5229⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5683,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R u125 (R u89 Z1511 89) 125),(R Z7023 u70 70),(R u125 (R u89 Z1511 89) 125),(R u125 (R u89 Z1511 89) 125)⟩,(R u125 Z2341 125),Z4769⟩,⟨⟨Z622,(R Z6086 u70 70),Z622,Z622⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z7205,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,(R Z2626 u123 123),Z4936⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z6422,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u118 Z1953 118),Z7454,(R u118 Z1953 118),(R u118 Z1953 118)⟩,(R (R Z3182 u54 54) u61 61),Z5106⟩,⟨⟨Z1201,Z6802,Z1201,Z1201⟩,⟨(R u122 Z2168 122),(R Z7764 u123 123),(R u122 Z2168 122),(R u122 Z2168 122)⟩,Z3761,Z5285⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z5362,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R Z6894 u70 70),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,Z2217,Z3882⟩,⟨⟨Z475,Z5819,Z475,Z475⟩,⟨(R u32 Z1582 32),Z7075,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u48 Z2405 48),Z4819⟩,⟨⟨Z697,Z6174,Z697,Z697⟩,⟨Z1834,Z7301,Z1834,Z1834⟩,Z2796,Z5001⟩,⟨⟨Z1019,(R Z6646 u123 123),Z1019,Z1019⟩,⟨Z2014,Z7523,Z2014,Z2014⟩,Z3394,Z5157⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z5404,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨(R Z1381 u25 25),(R Z6949 u70 70),(R Z1381 u25 25),(R Z1381 u25 25)⟩,(R u48 Z2249 48),Z4568⟩,⟨⟨Z522,(R Z5954 u70 70),Z522,Z522⟩,⟨(R u32 Z1640 32),Z7129,(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u112 Z2437 112),Z4877⟩,⟨⟨Z772,Z6270,Z772,Z772⟩,⟨Z1864,Z7363,Z1864,Z1864⟩,(R Z2864 u54 54),(R Z5045 u126 126)⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z6742,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R u48 Z2047 48),(R Z7550 u123 123),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3514,Z5198⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),(R Z5549 u126 126),(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1451 96),(R Z6997 u70 70),(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2310,(R Z4749 u126 126)⟩,⟨⟨Z567,(R Z6038 u70 70),Z567,Z567⟩,⟨Z1712,(R Z7156 u123 123),Z1712,Z1712⟩,(R u112 Z2481 112),Z4915⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z6363,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R Z1922 u117 117),Z7407,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R (R u122 (R (R Z2997 u114 114) u121 121) 122) u126 126),Z5076⟩,⟨⟨(R u21 Z1162 21),(R Z6777 u123 123),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2110,Z7619,Z2110,Z2110⟩,Z3680,Z5250⟩⟩,⟨⟨⟨Z348,(R Z5691 u126 126),Z348,Z348⟩,⟨(R u32 Z1531 32),Z7039,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u48 Z2350 48),Z4777⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z6110,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨Z1796,Z7209,Z1796,Z1796⟩,Z2659,Z4948⟩,⟨⟨Z972,(R Z6442 u123 123),Z972,Z972⟩,⟨(R u118 Z1962 118),Z7462,(R u118 Z1962 118),(R u118 Z1962 118)⟩,(R Z3235 u61 61),Z5111⟩,⟨⟨(R u32 Z1215 32),Z6810,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u122 Z2176 122),Z7776,(R u122 Z2176 122),(R u122 Z2176 122)⟩,Z3826,Z5294⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20358 ok20358)
