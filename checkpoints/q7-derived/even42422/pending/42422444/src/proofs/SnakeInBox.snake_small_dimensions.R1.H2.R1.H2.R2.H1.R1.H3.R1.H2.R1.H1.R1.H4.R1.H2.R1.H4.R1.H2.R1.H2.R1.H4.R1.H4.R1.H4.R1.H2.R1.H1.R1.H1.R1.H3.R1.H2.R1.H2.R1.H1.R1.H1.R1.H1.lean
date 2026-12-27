import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s32131 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 8043618164838932889616) (lf 7748542346939895201862) (lf 1138821)) (node (lf 11611234445) (lf 8855365006862502707272) (lf 11611234445) (lf 11611234445)) (node (lf 13758931085) (lf 738667307118723080) (lf 13758931085) (lf 13758931085)) (node (lf 138554573144268) (lf 7305676346494193844244) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 43433863553039) (lf 8043591149838238384156) (lf 43433863553039) (lf 43433863553039)) (node (lf 103366241058964) (lf 141296639508488) (lf 103366241058964) (lf 103366241058964)) (node (lf 8043744303020015894674) (lf 882798990016725000) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140204310192311) (lf 111062083518506) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118757994471572) (lf 9371927861033094037534) (lf 118757994471572) (lf 118757994471572)) (node (lf 16980091037) (lf 17248190484) (lf 16980091037) (lf 16980091037)) (node (lf 52232909840411) (lf 137448349712396) (lf 52232909840411) (lf 52232909840411)) (node (lf 9445881521099733975230) (lf 7305793443383040573466) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8191210140627843104910) (lf 9371927869829187059758) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5839069255) (lf 1157552658992398378) (lf 5839069255) (lf 5839069255)) (node (lf 17114587295) (lf 8560027918612425900046) (lf 17114587295) (lf 17114587295)) (node (lf 3408225) (lf 7748524317148222898218) (lf 3408225) (lf 3408225)))) (node (node (node (lf 581647) (lf 8043483061248158040088) (lf 1126008766682005574) (lf 581647)) (node (lf 16040468655) (lf 9371900864724097204300) (lf 16040468655) (lf 16040468655)) (node (lf 114912858267791) (lf 1044913185854963720) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203773485263) (lf 7305793440084505690132) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 9346855575561) (lf 8043699236229295472668) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639129) (lf 141301337702408) (lf 12416639129) (lf 12416639129)) (node (lf 117112149942421) (lf 137447141163016) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153058410315186392) (lf 108864805060676) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 120407060603019) (lf 7600959370658021179432) (lf 120407060603019) (lf 120407060603019)) (node (lf 17114325175) (lf 1318962) (lf 17114325175) (lf 17114325175)) (node (lf 122610245001371) (lf 1044912086343630860) (lf 122610245001371) (lf 122610245001371)) (node (lf 3547567) (lf 7453250307880231714852) (lf 3547567) (lf 3547567))) (node (node (lf 95119098552453) (lf 9371873829932193398836) (lf 95119098552453) (lf 95119098552453)) (node (lf 114912455614661) (lf 137449758998578) (lf 114912455614661) (lf 114912455614661)) (node (lf 2105565) (lf 945833992576712718) (lf 2105565) (lf 2105565)) (node (lf 3473785) (lf 1071950177588068394) (lf 3473785) (lf 3473785)))) (node (node (node (lf 11476885643) (lf 9371864807339775852568) (lf 11476885643) (lf 11476885643)) (node (lf 3288670225) (lf 9372062995410194464846) (lf 3288670225) (lf 3288670225)) (node (lf 7583965263) (lf 10334978056) (lf 7583965263) (lf 7583965263)) (node (lf 16175194289) (lf 9224281845351552991252) (lf 16175194289) (lf 16175194289))) (node (node (lf 46731190542357) (lf 8043555122140730982430) (lf 46731190542357) (lf 46731190542357)) (node (lf 67623924883483) (lf 738678858970333196) (lf 67623924883483) (lf 67623924883483)) (node (lf 135804116164807) (lf 1107996566926999560) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067229371) (lf 127556905664586) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 33537051025429) (lf 8855220876281263800364) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564849) (lf 16778535034) (lf 1564849) (lf 1564849)) (node (lf 8389369941) (lf 9224281840953506480140) (lf 8389369941) (lf 8389369941)) (node (lf 3359007) (lf 7453376408669798318116) (lf 3359007) (lf 3359007))) (node (node (lf 12416524453) (lf 9371864823832450269238) (lf 12416524453) (lf 12416524453)) (node (lf 5235114059) (lf 1157540566243360838) (lf 5235114059) (lf 5235114059)) (node (lf 66527500509225) (lf 945833994858676238) (lf 66527500509225) (lf 66527500509225)) (node (lf 900827138327379996) (lf 1126008766681628722) (lf 900827138327379996) (lf 900827138327379996)))) (node (node (node (lf 95118293082253) (lf 7895918118056491204636) (lf 95118293082253) (lf 95118293082253)) (node (lf 3892740147) (lf 9372063002007264231514) (lf 3892740147) (lf 3892740147)) (node (lf 16174948497) (lf 891797393312530440) (lf 16174948497) (lf 16174948497)) (node (lf 69827109511223) (lf 135250265948186) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 117110136316053) (lf 8043618172535514284062) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094124061) (lf 1157532865903755278) (lf 4094124061) (lf 4094124061)) (node (lf 8120901657) (lf 7748299120674179547148) (lf 8120901657) (lf 8120901657)) (node (lf 16980599005) (lf 137454926381166) (lf 16980599005) (lf 16980599005))) (node (node (lf 8117288054694580748428) (lf 7600959373956556062766) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1663171) (lf 1157536165915082788) (lf 1663171) (lf 1663171)) (node (lf 6376087631) (lf 107761669537806) (lf 6376087631) (lf 6376087631)) (node (lf 3506497) (lf 9224443983734231646244) (lf 3506497) (lf 3506497))) (node (node (lf 1053944579064430763) (lf 8043708259921224646714) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 12249052440094493458444) (lf 1157552661676752978) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1925323) (lf 135249863294996) (lf 1925323) (lf 1925323)) (node (lf 1144050657881211000) (lf 7748524331441874059332) (lf 1144050657881211000) (lf 1144050657881211000))))) (node (node (node (node (lf 1597579) (lf 7822338300747308433424) (lf 9076707920249398837318) (lf 1597579)) (node (lf 103915460010125) (lf 9150539933640156676168) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232104534087) (lf 891789696731021320) (lf 52232104534087) (lf 52232104534087)) (node (lf 138554572898476) (lf 765693308298412052) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 96217938927759) (lf 7379535384781250838556) (lf 96217938927759) (lf 96217938927759)) (node (lf 16577405111) (lf 2105352) (lf 16577405111) (lf 16577405111)) (node (lf 1744981) (lf 1071950177184858120) (lf 1744981) (lf 1744981)) (node (lf 1144050661371592886) (lf 11409457194) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1269787) (lf 7379481348182792060968) (lf 1269787) (lf 1269787)) (node (lf 4228341791) (lf 1157536164841340948) (lf 4228341791) (lf 4228341791)) (node (lf 67626072694811) (lf 9224065668171392303116) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056895) (lf 882790197145141274) (lf 1056895) (lf 1056895))) (node (node (lf 270365) (lf 9298276001523035996206) (lf 270365) (lf 270365)) (node (lf 963883583378350274) (lf 1157560355573907498) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 761945) (lf 765690005334343694) (lf 761945) (lf 761945)) (node (lf 3514795) (lf 9076689890457726533674) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4899151881) (lf 8043492068447412797464) (lf 9076743951245441122378) (lf 4899151881)) (node (lf 105015105904783) (lf 9372081008709192351820) (lf 105015105904783) (lf 105015105904783)) (node (lf 122609439694991) (lf 693635708220506120) (lf 122609439694991) (lf 122609439694991)) (node (lf 1144046262788374702) (lf 7453376399873705295892) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 82209907429036952849072136) (lf 9371900838335818137628) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622837) (lf 141303216979976) (lf 16711622837) (lf 16711622837)) (node (lf 8117540287063797563540) (lf 107759924707336) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1153058409375531192) (lf 130855037943876) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 120407194820747) (lf 8855364989270316662824) (lf 120407194820747) (lf 120407194820747)) (node (lf 9371806279240076607646) (lf 17248600134) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 138003407855771) (lf 882782500563746828) (lf 138003407855771) (lf 138003407855771)) (node (lf 3457297) (lf 9224137738959569895460) (lf 3457297) (lf 3457297))) (node (node (lf 94569275629700) (lf 9371909858729212428340) (lf 94569275629700) (lf 94569275629700)) (node (lf 128107668906183) (lf 1157533969039278148) (lf 128107668906183) (lf 128107668906183)) (node (lf 1777825) (lf 7748515294555805351950) (lf 1777825) (lf 1777825)) (node (lf 3391869) (lf 909834881834975282) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1155085) (lf 9372062965723380514840) (lf 1155085) (lf 1155085)) (node (lf 11879702697) (lf 9372026969911710318676) (lf 11879702697) (lf 11879702697)) (node (lf 7583965257) (lf 13153894408) (lf 7583965257) (lf 7583965257)) (node (lf 16577880275) (lf 1071938082960162836) (lf 16577880275) (lf 16577880275))) (node (node (lf 46182978256917) (lf 8043564129339985739806) (lf 46182978256917) (lf 46182978256917)) (node (lf 105015911211163) (lf 1157552656979132428) (lf 105015911211163) (lf 105015911211163)) (node (lf 1108007568621101266) (lf 127551134302216) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 138005018534075) (lf 137452510462026) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 85835946946058649289785356) (lf 9371846803936382615596) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1548465) (lf 1157532866709061658) (lf 1548465) (lf 1548465)) (node (lf 8389369885) (lf 1044912087149379596) (lf 8389369885) (lf 8389369885)) (node (lf 3522847) (lf 891802893958037540) (lf 3522847) (lf 3522847))) (node (node (lf 1044936280432255140) (lf 9298140897932261146678) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 129206509478091) (lf 108860309143622) (lf 129206509478091) (lf 129206509478091)) (node (lf 65977744687144) (lf 9224480000436622770190) (lf 65977744687144) (lf 65977744687144)) (node (lf 981891931754414110) (lf 111058459639858) (lf 981891931754414110) (lf 981891931754414110)))) (node (node (node (lf 112711552835717) (lf 9297870667660967264284) (lf 112711552835717) (lf 112711552835717)) (node (lf 29140480991253) (lf 9372081028500401651824) (lf 29140480991253) (lf 29140480991253)) (node (lf 5772050515) (lf 1107970178647539720) (lf 5772050515) (lf 5772050515)) (node (lf 69277286588470) (lf 107763145932836) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 117110136283269) (lf 9371783745845017919518) (lf 117110136283269) (lf 117110136283269)) (node (lf 4094009373) (lf 1157536164438687758) (lf 4094009373) (lf 4094009373)) (node (lf 14564384921) (lf 84671790792716) (lf 14564384921) (lf 14564384921)) (node (lf 69827243729007) (lf 7231862351899992031258) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1302559) (lf 9371864819434403758126) (lf 1302559) (lf 1302559)) (node (lf 46184589230149) (lf 141298250973220) (lf 46184589230149) (lf 46184589230149)) (node (lf 8523604055) (lf 127552879132686) (lf 8523604055) (lf 8523604055)) (node (lf 3490121) (lf 945849385739501610) (lf 3490121) (lf 3490121))) (node (node (lf 1417261) (lf 9371873833230728282170) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 1157562557281550418) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943787) (lf 693635709831168020) (lf 16040943787) (lf 16040943787)) (node (lf 5829873768000938803216) (lf 9224263857341322543172) (lf 5829873768000938803216) (lf 5829873768000938803216))))) (node (node (node (node (lf 11074117765) (lf 9298140877041540218896) (lf 945864781184254022) (lf 11074117765)) (node (lf 6936768500368374268044) (lf 9298140907827865796680) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 61028197556239) (lf 76973598670856) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856700463) (lf 891794094777843732) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 113811198697611) (lf 8043618171436002656284) (lf 113811198697611) (lf 113811198697611)) (node (lf 8120639543) (lf 141298653020168) (lf 8120639543) (lf 8120639543)) (node (lf 64327135043605) (lf 107756703334408) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306077785) (lf 13288128562) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 50031738740763) (lf 9371765736944066543656) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341871) (lf 141297177231380) (lf 8523341871) (lf 8523341871)) (node (lf 121510733439131) (lf 8781415867995595816972) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105599) (lf 7748524308352129875994) (lf 2105599) (lf 2105599))) (node (node (lf 1319069) (lf 7822257255745224917044) (lf 1319069) (lf 1319069)) (node (lf 1646665) (lf 141300532297778) (lf 1646665) (lf 1646665)) (node (lf 106390194915959185433296928) (lf 8560054940210190172174) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3441009) (lf 8781559999676346351658) (lf 3441009) (lf 3441009)))) (node (node (node (lf 40134926082057) (lf 7379508360984463310872) (lf 9224444004624952574026) (lf 40134926082057)) (node (lf 16040452239) (lf 9298122896727891165262) (lf 16040452239) (lf 16040452239)) (node (lf 131405532684431) (lf 882786895388639240) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 891794097865015316) (lf 1974385) (lf 1974385))) (node (node (lf 936845490254913678) (lf 9298140883638609985564) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 1531963) (lf 141303753916424) (lf 1531963) (lf 1531963)) (node (lf 990910679573102740) (lf 945864778902454280) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 68727731871803) (lf 111063962566726) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 6862900449933387776138) (lf 9298140890235679752232) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 499769) (lf 17248698450) (lf 499769) (lf 499769)) (node (lf 9224371956933029675162) (lf 8781541968785162420236) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3408153) (lf 945846087204618276) (lf 3408153) (lf 3408153))) (node (node (lf 12215238824) (lf 9150666023434607001652) (lf 12215238824) (lf 12215238824)) (node (lf 972891882211819716) (lf 1157552660737228868) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1990891) (lf 9076680867865308987406) (lf 1990891) (lf 1990891)) (node (lf 3506557) (lf 107759924707378) (lf 3506557) (lf 3506557)))) (node (node (node (lf 42334217805837) (lf 6420178592157042720796) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686289) (lf 9371927891819419615318) (lf 11879686289) (lf 11879686289)) (node (lf 14027448521) (lf 15570108424) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867061) (lf 10335174682) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 99516339626131) (lf 9371756724247253647390) (lf 99516339626131) (lf 99516339626131)) (node (lf 855787295844155546) (lf 1157560353560641548) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 5973401685) (lf 6272532573176966791180) (lf 5973401685) (lf 5973401685)) (node (lf 9372081034555501002938) (lf 135254024044626) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 86322065875085) (lf 9372062976718496792620) (lf 86322065875085) (lf 86322065875085)) (node (lf 1515681) (lf 1157555956453589018) (lf 1515681) (lf 1515681)) (node (lf 14832853149) (lf 6051198666989325418510) (lf 14832853149) (lf 14832853149)) (node (lf 3457325) (lf 8781559996377811468324) (lf 3457325) (lf 3457325))) (node (node (lf 3087368235) (lf 9372080996614564446262) (lf 3087368235) (lf 3087368235)) (node (lf 8634058124478226456770) (lf 945866983227408458) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 136904835670185) (lf 9932521492) (lf 136904835670185) (lf 136904835670185)) (node (lf 927851487487967304) (lf 1071972167417741362) (lf 927851487487967304) (lf 927851487487967304)))) (node (node (node (lf 7527046280383705464964) (lf 6862963500321660567580) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93091568025198314593337364) (lf 141300532297761) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 133605092925651) (lf 891802890870751240) (lf 133605092925651) (lf 133605092925651)) (node (lf 136905775538391) (lf 127554355527716) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 7822230218758660702340) (lf 8043708244528061857822) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12685107373) (lf 1071945231530573838) (lf 12685107373) (lf 12685107373)) (node (lf 16711885001) (lf 107761535320076) (lf 16711885001) (lf 16711885001)) (node (lf 140204578889967) (lf 9224110711864247484442) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 10551960966121102983182) (lf 9150512897748741242926) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 117111747322053) (lf 93469293297706) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070935) (lf 137448483930126) (lf 14967070935) (lf 14967070935)) (node (lf 3490125) (lf 7305793452179133595690) (lf 3490125) (lf 3490125))) (node (node (lf 11068316686594672459788) (lf 9298140900131284402234) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14832738507) (lf 141303217029230) (lf 14832738507) (lf 14832738507)) (node (lf 16175161549) (lf 7231862348601457147924) (lf 16175161549) (lf 16175161549)) (node (lf 8043483056850111528976) (lf 909834884653596740) (lf 8043483056850111528976) (lf 8043483056850111528976))))) (node (node (node (node (lf 13221798021) (lf 9372080975723843518480) (lf 1044943972986585158) (lf 13221798021)) (node (lf 61026049810447) (lf 9298276015816687157320) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929432590) (lf 738668406630367240) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69276682272814) (lf 1071938082557018132) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 927837190414786698) (lf 9371783744745506291740) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8120639529) (lf 141300532297736) (lf 8120639529) (lf 8120639529)) (node (lf 119311307530437) (lf 127550328553480) (lf 119311307530437) (lf 119311307530437)) (node (lf 113643749955258445145505848) (lf 15972810802) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 120407194837147) (lf 8855274917277769089064) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325087) (lf 17248239642) (lf 12819325087) (lf 12819325087)) (node (lf 122610245066955) (lf 882782497342373900) (lf 122610245066955) (lf 122610245066955)) (node (lf 3416479) (lf 9224281848650087874586) (lf 3416479) (lf 3416479))) (node (node (lf 2953117733) (lf 7822338320538517733428) (lf 2953117733) (lf 2953117733)) (node (lf 57729259986953) (lf 141302814277682) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105567) (lf 9224137726864941989902) (lf 2105567) (lf 2105567)) (node (lf 3539313) (lf 8781596028473365381162) (lf 3539313) (lf 3539313)))) (node (node (node (lf 13624254603) (lf 8043618169236979400728) (lf 13624254603) (lf 13624254603)) (node (lf 3288719377) (lf 9371927887421373104206) (lf 3288719377) (lf 3288719377)) (node (lf 8781650092566125297806) (lf 1044916484389896200) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 111225898279995991730552880) (lf 8560199058696801173524) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14161240211) (lf 9372080982320913285148) (lf 14161240211) (lf 14161240211)) (node (lf 67624193450011) (lf 1157503178955145228) (lf 67624193450011) (lf 67624193450011)) (node (lf 119311441748167) (lf 1126008766681628680) (lf 119311441748167) (lf 119311441748167)) (node (lf 69277487677498) (lf 13288505414) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 8043618171440365453450) (lf 9298275998224501112872) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1056817) (lf 1056884) (lf 1056817) (lf 1056817)) (node (lf 6241869909) (lf 7748542315054057996300) (lf 6241869909) (lf 6241869909)) (node (lf 3391773) (lf 7748515306650433257508) (lf 3391773) (lf 3391773))) (node (node (lf 1384489) (lf 8043618185729653817398) (lf 1384489) (lf 1384489)) (node (lf 1044953874766045380) (lf 1157562556342026308) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1908841) (lf 7748542316153569624078) (lf 1908841) (lf 1908841)) (node (lf 3473791) (lf 945864778902454322) (lf 3473791) (lf 3473791)))) (node (node (node (lf 95118293049483) (lf 7379409283991684235292) (lf 95118293049483) (lf 95118293049483)) (node (lf 16174686353) (lf 9150666044325327929434) (lf 16174686353) (lf 16174686353)) (node (lf 16174948557) (lf 16778215432) (lf 16174948557) (lf 16174948557)) (node (lf 65978550091828) (lf 115459056353306) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 99516339658901) (lf 7527109338470707314718) (lf 99516339658901) (lf 99516339658901)) (node (lf 1126003273486385306) (lf 17248141326) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 8120901717) (lf 81373255860236) (lf 8120901717) (lf 8120901717)) (node (lf 2072701) (lf 135255500439656) (lf 2072701) (lf 2072701))) (node (node (lf 121506572230797) (lf 9297969756748374245422) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105505) (lf 1157518573728776228) (lf 2105505) (lf 2105505)) (node (lf 16980353229) (lf 84671925010446) (lf 16980353229) (lf 16980353229)) (node (lf 3359031) (lf 9224317882944665042980) (lf 3359031) (lf 3359031))) (node (node (lf 96218878664843) (lf 9298059835337991585850) (lf 96218878664843) (lf 96218878664843)) (node (lf 8634058124478159274122) (lf 1157555959674814538) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136355079848104) (lf 115458653700116) (lf 136355079848104) (lf 136355079848104)) (node (lf 1144024269602144328) (lf 1071984262045827122) (lf 1144024269602144328) (lf 1144024269602144328)))) (node (node (node (lf 1171471) (lf 6862972507520915324956) (lf 1171471) (lf 1171471)) (node (lf 846777897163456660) (lf 17247928353) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 133604958691475) (lf 1071946878649925640) (lf 133604958691475) (lf 133604958691475)) (node (lf 136905775308983) (lf 137449960325156) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10330573028833030774804) (lf 8043744273325080887326) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12685058205) (lf 1107963581577830414) (lf 12685058205) (lf 12685058205)) (node (lf 1794139) (lf 127552744914956) (lf 1794139) (lf 1794139)) (node (lf 140204578693311) (lf 9224137733462011756570) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 122606218076303) (lf 9298113871936450363438) (lf 122606218076303) (lf 122606218076303)) (node (lf 918844288368394372) (lf 1157533967294447658) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 17114587351) (lf 7231862345302922264590) (lf 17114587351) (lf 17114587351)) (node (lf 3424597) (lf 882798993238163498) (lf 3424597) (lf 3424597))) (node (node (lf 95119232770189) (lf 9298276008120105762874) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 141304022384756) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980517069) (lf 8781388850795878055956) (lf 16980517069) (lf 16980517069)) (node (lf 7822194185559232315408) (lf 945863681672626244) (lf 7822194185559232315408) (lf 7822194185559232315408)))))) (node (node (node (node (node (lf 1204357) (lf 7600959357463881646096) (lf 8560199086184591867974) (lf 1204357)) (node (lf 97318390243469) (lf 9150512912042392404040) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832738445) (lf 765688905285599240) (lf 14832738445) (lf 14832738445)) (node (lf 138554573144236) (lf 7453250299084138692628) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 5301854223) (lf 6863008536317934354460) (lf 5301854223) (lf 5301854223)) (node (lf 846777897163456660) (lf 141296773742600) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 8929188018558074372242) (lf 891806189405683720) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1144050661371822294) (lf 115460130095146) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 972878685320454292) (lf 9372026940224896368670) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1564735) (lf 765700457271476244) (lf 1564735) (lf 1564735)) (node (lf 67626341195803) (lf 6272586616372495335436) (lf 67626341195803) (lf 67626341195803)) (node (lf 9445881521099197104318) (lf 7453367395972985421850) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 999903581619609742) (lf 9150666020136072118318) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 5839118407) (lf 1157555957527330858) (lf 5839118407) (lf 5839118407)) (node (lf 778333) (lf 738668411999256590) (lf 778333) (lf 778333)) (node (lf 3440993) (lf 8560181056392919564330) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1677860873) (lf 6641539518842936737816) (lf 8560235117180634153034) (lf 1677860873)) (node (lf 12819226795) (lf 9371927886321861476428) (lf 12819226795) (lf 12819226795)) (node (lf 122609439695047) (lf 1071934784021839880) (lf 122609439695047) (lf 122609439695047)) (node (lf 131407411798191) (lf 7453367392674450538516) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 26939175854089) (lf 9371864809538799108124) (lf 26939175854089) (lf 26939175854089)) (node (lf 16711622839) (lf 127554154201096) (lf 16711622839) (lf 16711622839)) (node (lf 119311307415701) (lf 891820483057057800) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153058410315186360) (lf 111063828348996) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 120409073885339) (lf 9371846801737359360040) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819226783) (lf 2105394) (lf 12819226783) (lf 12819226783)) (node (lf 138003676356763) (lf 76973598982156) (lf 138003676356763) (lf 138003676356763)) (node (lf 3375377) (lf 7748398213060121411620) (lf 3375377) (lf 3375377))) (node (node (lf 99517145063557) (lf 8043735278220454035508) (lf 99517145063557) (lf 99517145063557)) (node (lf 119310502125765) (lf 141304022384690) (lf 119310502125765) (lf 119310502125765)) (node (lf 1810593) (lf 1107963581577969678) (lf 1810593) (lf 1810593)) (node (lf 3506553) (lf 9224443987032766529578) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13624369291) (lf 9371873814539030609944) (lf 13624369291) (lf 13624369291)) (node (lf 7583703081) (lf 9372081009808703979598) (lf 7583703081) (lf 7583703081)) (node (lf 5436465169) (lf 11006148616) (lf 5436465169) (lf 5436465169)) (node (lf 16175145137) (lf 8560235087493820203028) (lf 16175145137) (lf 16175145137))) (node (node (lf 46732801155093) (lf 6862972508620426952734) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916399583387) (lf 1157515273583230988) (lf 103916399583387) (lf 103916399583387)) (node (lf 135804653068487) (lf 1126010965704917000) (lf 135804653068487) (lf 135804653068487)) (node (lf 139105067032763) (lf 130855440597066) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 51129237069845) (lf 9371729710346070769708) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564833) (lf 17249026170) (lf 1564833) (lf 1564833)) (node (lf 6241820701) (lf 8781596011980690964492) (lf 6241820701) (lf 6241820701)) (node (lf 3408159) (lf 7748524313849688014884) (lf 3408159) (lf 3408159))) (node (node (lf 15637749925) (lf 7896134305132256542774) (lf 15637749925) (lf 15637749925)) (node (lf 6040420427) (lf 1044943976006484038) (lf 6040420427) (lf 6040420427)) (node (lf 65978214719560) (lf 9076743918260092289038) (lf 65978214719560) (lf 65978214719560)) (node (lf 981891931620196380) (lf 945866977925742642) (lf 981891931620196380) (lf 981891931620196380)))) (node (node (node (lf 112711552868493) (lf 8043492070646436053020) (lf 112711552868493) (lf 112711552868493)) (node (lf 3892756531) (lf 9372081016405773746266) (lf 3892756531) (lf 3892756531)) (node (lf 1728595) (lf 945840589646282760) (lf 1728595) (lf 1728595)) (node (lf 66528440148023) (lf 137449289236506) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 99516339626117) (lf 8855274911780210950174) (lf 99516339626117) (lf 99516339626117)) (node (lf 8389107771) (lf 891801246435426318) (lf 8389107771) (lf 8389107771)) (node (lf 14564384981) (lf 8559955859918876213260) (lf 14564384981) (lf 14564384981)) (node (lf 16980598973) (lf 16509747316) (lf 16980598973) (lf 16980598973))) (node (node (lf 8117414157133615939732) (lf 8855337970971087274030) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1728707) (lf 1157540563961659428) (lf 1728707) (lf 1728707)) (node (lf 8523604059) (lf 108861181181966) (lf 8523604059) (lf 8523604059)) (node (lf 3522881) (lf 882798990016790570) (lf 3522881) (lf 3522881))) (node (node (lf 1053937981860438154) (lf 8855364999165921312826) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12249052440094493409292) (lf 1157555960211685458) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1925291) (lf 137448886583316) (lf 1925291) (lf 1925291)) (node (lf 1144052856904466556) (lf 8560181070686570725444) (lf 1144052856904466556) (lf 1144052856904466556))))) (node (node (node (node (lf 1597587) (lf 9371864802941729341456) (lf 9224281872839343685702) (lf 1597587)) (node (lf 12684992677) (lf 9371900862525073948744) (lf 12684992677) (lf 12684992677)) (node (lf 61028197556295) (lf 909804095508938760) (lf 61028197556295) (lf 61028197556295)) (node (lf 1957999) (lf 9076563777573532024852) (lf 1957999) (lf 1957999))) (node (node (lf 113810124972175) (lf 7527109337371195686940) (lf 113810124972175) (lf 113810124972175)) (node (lf 16577454263) (lf 141297579147272) (lf 16577454263) (lf 16577454263)) (node (lf 64327135158341) (lf 93466273333256) (lf 64327135158341) (lf 64327135158341)) (node (lf 1144050111280234678) (lf 135251339690026) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 32437673631771) (lf 8855220874082240544808) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341883) (lf 1157540562887917588) (lf 8523341883) (lf 8523341883)) (node (lf 67626072629275) (lf 7453223273088327909388) (lf 67626072629275) (lf 67626072629275)) (node (lf 1056893) (lf 9076680874462378754074) (lf 1056893) (lf 1056893))) (node (node (lf 270361) (lf 9372062977818008420398) (lf 270361) (lf 270361)) (node (lf 113263121064130) (lf 1125993376136511530) (lf 113263121064130) (lf 113263121064130)) (node (lf 761937) (lf 7305676343195658960910) (lf 761937) (lf 761937)) (node (lf 3539297) (lf 9224263843047671382058) (lf 3539297) (lf 3539297)))) (node (node (node (lf 22541666230281) (lf 7379454317788934766616) (lf 9224317903835385970762) (lf 22541666230281)) (node (lf 131403384971407) (lf 8043744299713359953998) (lf 131403384971407) (lf 131403384971407)) (node (lf 131405532717199) (lf 738671705165299720) (lf 131405532717199) (lf 131405532717199)) (node (lf 1080995317913600174) (lf 7748524305053594992660) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 82209907429036952849055752) (lf 9371909845535072895004) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416524441) (lf 10805477384) (lf 12416524441) (lf 12416524441)) (node (lf 990910679573217428) (lf 1107993268392067080) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2056315) (lf 13154287684) (lf 2056315) (lf 2056315))) (node (node (lf 120409073901723) (lf 9150512894450206359592) (lf 120409073901723) (lf 120409073901723)) (node (lf 516157) (lf 13557309514) (lf 516157) (lf 516157)) (node (lf 138003407790235) (lf 7453376395475658784780) (lf 138003407790235) (lf 138003407790235)) (node (lf 3490065) (lf 882795691481907236) (lf 3490065) (lf 3490065))) (node (node (lf 98967322140804) (lf 9150566944242804670516) (lf 98967322140804) (lf 98967322140804)) (node (lf 128107132035269) (lf 1157536168062566468) (lf 128107132035269) (lf 128107132035269)) (node (lf 2105553) (lf 8560172033800502018062) (lf 2105553) (lf 2105553)) (node (lf 3416479) (lf 945863679390810162) (lf 3416479) (lf 3416479)))) (node (node (node (lf 24740957921293) (lf 9372080980121890029592) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702673) (lf 9372062998708729348180) (lf 11879702673) (lf 11879702673)) (node (lf 5436416017) (lf 13288128520) (lf 5436416017) (lf 5436416017)) (node (lf 16846315731) (lf 1125981278891311124) (lf 16846315731) (lf 16846315731))) (node (node (lf 86321931657363) (lf 6862999530218191224862) (lf 86321931657363) (lf 86321931657363)) (node (lf 138001528610987) (lf 1157555955514064908) (lf 138001528610987) (lf 138001528610987)) (node (lf 1108004270019068102) (lf 1126030756914511880) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 138004481663163) (lf 127557442535506) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 85837127663781805736280084) (lf 8855364991469339918380) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548449) (lf 1157533966220705818) (lf 1548449) (lf 1548449)) (node (lf 14832853205) (lf 9224443970540092112908) (lf 14832853205) (lf 14832853205)) (node (lf 3506473) (lf 9076689887159191650340) (lf 3506473) (lf 3506473))) (node (node (lf 1400875) (lf 9371927874227233570870) (lf 1400875) (lf 1400875)) (node (lf 113813212455051) (lf 141300532674630) (lf 113813212455051) (lf 113813212455051)) (node (lf 136905372803273) (lf 84672327663636) (lf 136905372803273) (lf 136905372803273)) (node (lf 900827139535339566) (lf 1107996566926999602) (lf 900827139535339566) (lf 900827139535339566)))) (node (node (node (lf 112711552966797) (lf 9371657643955939688476) (lf 112711552966797) (lf 112711552966797)) (node (lf 64324987412517) (lf 9372081032898448162936) (lf 64324987412517) (lf 64324987412517)) (node (lf 6040485971) (lf 765702099425329160) (lf 6040485971) (lf 6040485971)) (node (lf 65978684325942) (lf 108862657576996) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 6641530511650192507012) (lf 7600959365160463040542) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8389107757) (lf 1157540562485264398) (lf 8389107757) (lf 8389107757)) (node (lf 14564368585) (lf 90169349013516) (lf 14564368585) (lf 14564368585)) (node (lf 115457138711704186634616894) (lf 7305649328194964455450) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 34636696870927) (lf 7896134300734210031662) (lf 34636696870927) (lf 34636696870927)) (node (lf 5100863557) (lf 1157560355171254308) (lf 5100863557) (lf 5100863557)) (node (lf 6376054815) (lf 130851414065166) (lf 6376054815) (lf 6376054815)) (node (lf 3539273) (lf 93466273398826) (lf 3539273) (lf 3539273))) (node (node (lf 33538124898341) (lf 8043735281518988918842) (lf 33538124898341) (lf 33538124898341)) (node (lf 121509793849541) (lf 1157555961688080488) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846250187) (lf 7231817312605183361044) (lf 16846250187) (lf 16846250187)) (node (lf 6862891436130552741904) (lf 7748542345840383574084) (lf 6862891436130552741904) (lf 6862891436130552741904))))) (node (node (node (node (lf 13221601413) (lf 9371927853336512643088) (lf 9076743949046417866822) (lf 13221601413)) (node (lf 1433647) (lf 9371927884122838220872) (lf 1433647) (lf 1433647)) (node (lf 61028197523471) (lf 1107962482066030600) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826438094895) (lf 909808493555761172) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 113811198828687) (lf 8855274910680699322396) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825639449) (lf 107762944606216) (lf 3825639449) (lf 3825639449)) (node (lf 102762089264516544363790356) (lf 108856349179912) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528306077753) (lf 13556596786) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 49480036745243) (lf 7379535391378320605224) (lf 49480036745243) (lf 49480036745243)) (node (lf 8523341855) (lf 1157560354097512468) (lf 8523341855) (lf 8523341855)) (node (lf 138003542139083) (lf 765688910251900940) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105597) (lf 8560181047596826542106) (lf 2105597) (lf 2105597))) (node (node (lf 1319065) (lf 8043618184630142189620) (lf 1319065) (lf 1319065)) (node (lf 57729259987013) (lf 141300800766002) (lf 57729259987013) (lf 57729259987013)) (node (lf 1827037) (lf 8781415869095107444750) (lf 1827037) (lf 1827037)) (node (lf 3457393) (lf 909820591002435626) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9597722763) (lf 7822230218754297856024) (lf 1044950570056351826) (lf 9597722763)) (node (lf 8781505959783715651726) (lf 9371909873022863589454) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781650092566125297862) (lf 891794094777597960) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856913489) (lf 9076689878363098628116) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 936845490254913676) (lf 9371927859933582409756) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 33539064487979) (lf 137449758998536) (lf 33539064487979) (lf 33539064487979)) (node (lf 1761367) (lf 1071965570347876360) (lf 1761367) (lf 1761367)) (node (lf 69827243499579) (lf 115462009143366) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 8043492070650799079562) (lf 9371927866530652176424) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 499761) (lf 15570575464) (lf 499761) (lf 499761)) (node (lf 9224371956933029609626) (lf 891789699818504204) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3424537) (lf 1071946878650040356) (lf 3424537) (lf 3424537))) (node (node (lf 1425576) (lf 9372026952319524274228) (lf 1425576) (lf 1425576)) (node (lf 1044949476249747652) (lf 1157555959272161348) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1925315) (lf 9224254820455253835790) (lf 1925315) (lf 1925315)) (node (lf 3539325) (lf 1107993268392067122) (lf 3539325) (lf 3539325)))) (node (node (node (lf 41784394874893) (lf 6641539521041959993372) (lf 41784394874893) (lf 41784394874893)) (node (lf 16174686381) (lf 9372026971011221946454) (lf 16174686381) (lf 16174686381)) (node (lf 16174948559) (lf 15972810760) (lf 16174948559) (lf 16174948559)) (node (lf 66528305913909) (lf 107762474844186) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 117108525670547) (lf 6863008537417445982238) (lf 117108525670547) (lf 117108525670547)) (node (lf 1126004373065261226) (lf 1125988426924900364) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 8120901719) (lf 7748272099076415275020) (lf 8120901719) (lf 8120901719)) (node (lf 9372081034554964132026) (lf 137453047332946) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 103914386186389) (lf 9372080991117006307372) (lf 103914386186389) (lf 103914386186389)) (node (lf 2105529) (lf 141297579884570) (lf 2105529) (lf 2105529)) (node (lf 14832804045) (lf 7231790287708884205582) (lf 14832804045) (lf 14832804045)) (node (lf 3506477) (lf 909817292467552292) (lf 3506477) (lf 3506477))) (node (node (lf 3892674603) (lf 8043681238323460374586) (lf 3892674603) (lf 3892674603)) (node (lf 8043708269824413548682) (lf 1157540566511796298) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136355549880520) (lf 107762072190996) (lf 136355549880520) (lf 136355549880520)) (node (lf 954873085252239432) (lf 115456506216498) (lf 954873085252239432) (lf 954873085252239432)))) (node (node (node (lf 7527046286980976582794) (lf 7822194192156302082076) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 93091568025198314593222676) (lf 141300800765985) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 118211795902611) (lf 909817289648668680) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905775538359) (lf 130852890460196) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 7822230220957683957892) (lf 8855364983772758523934) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12685107357) (lf 1157555955648282638) (lf 12685107357) (lf 12685107357)) (node (lf 14564270233) (lf 108861046964236) (lf 14564270233) (lf 14564270233)) (node (lf 140204578889919) (lf 765696602404110362) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 86441664369572614550798350) (lf 9298086850338686091310) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 112713432342661) (lf 141298653085738) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967070927) (lf 6051225688587089690638) (lf 14967070927) (lf 14967070927)) (node (lf 3359055) (lf 7453367404769078444074) (lf 3359055) (lf 3359055))) (node (node (lf 97318390292645) (lf 9371927876426256826426) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793849485) (lf 1157560360137310318) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175161517) (lf 7305649324896429572116) (lf 16175161517) (lf 16175161517)) (node (lf 6862900443329807499280) (lf 9076707919149887209540) (lf 6862900443329807499280) (lf 6862900443329807499280))))) (node (node (node (node (lf 882795696851353733) (lf 5829873772398985314328) (lf 9224416980828165046342) (lf 882795696851353733)) (node (lf 11879702699) (lf 9372062992111659581512) (lf 11879702699) (lf 11879702699)) (node (lf 114912858300615) (lf 882783596853706760) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203907735759) (lf 81371645493268) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 927837191354318991) (lf 8043681221830785957916) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8120639513) (lf 111061479538696) (lf 8120639513) (lf 8120639513)) (node (lf 119311307530389) (lf 130849266089992) (lf 119311307530389) (lf 119311307530389)) (node (lf 113643749955257345633878072) (lf 950322) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 102814874558611) (lf 9150422822457658785832) (lf 102814874558611) (lf 102814874558611)) (node (lf 17114325179) (lf 11007172644) (lf 17114325179) (lf 17114325179)) (node (lf 138003676356819) (lf 891789696731332620) (lf 138003676356819) (lf 138003676356819)) (node (lf 3449251) (lf 1044919783730774042) (lf 3449251) (lf 3449251))) (node (node (lf 3489988645) (lf 9371864822732938641460) (lf 3489988645) (lf 3489988645)) (node (lf 57729259970569) (lf 141303216980018) (lf 57729259970569) (lf 57729259970569)) (node (lf 1826977) (lf 882783596854001678) (lf 1826977) (lf 1826977)) (node (lf 3408249) (lf 945849388021465130) (lf 3408249) (lf 3408249)))) (node (node (node (lf 10403045515) (lf 7822320290746845429784) (lf 10403045515) (lf 10403045515)) (node (lf 7583703087) (lf 9150666037728258162766) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092566125265038) (lf 81371645247496) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577380161131920359472) (lf 8781559987581718446100) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 115459056894099) (lf 6862945487022662680606) (lf 115459056894099) (lf 115459056894099)) (node (lf 32439015923739) (lf 1157506477490077708) (lf 32439015923739) (lf 32439015923739)) (node (lf 135804250415315) (lf 945866977925742600) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204713140467) (lf 135253218738246) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 8043618172539877081226) (lf 9372062974519473537064) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 96718788214909369626001440) (lf 2105460) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869901) (lf 8560199054298754662412) (lf 6241869901) (lf 6241869901)) (node (lf 3473693) (lf 8781532974780047196196) (lf 3473693) (lf 3473693))) (node (node (lf 57727112224777) (lf 9297996782744185028662) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 909835987185123398) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 8560199055398266290190) (lf 66528037642313) (lf 66528037642313)) (node (lf 3539327) (lf 1044943972181000242) (lf 3539327) (lf 3539327)))) (node (node (node (lf 112710479093899) (lf 7526983236581629083676) (lf 112710479093899) (lf 112710479093899)) (node (lf 32439284441139) (lf 9298239996915272777818) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027432081) (lf 738675003700232200) (lf 14027432081) (lf 14027432081)) (node (lf 68177573347380) (lf 127553684439066) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 117108525703317) (lf 7600896314765679738910) (lf 117108525703317) (lf 117108525703317)) (node (lf 1126004372998013082) (lf 1157509776159227918) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 5973385241) (lf 666609714020384780) (lf 5973385241) (lf 5973385241)) (node (lf 68727732084829) (lf 137454523727976) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 121508719730843) (lf 9371756733043346669614) (lf 121508719730843) (lf 121508719730843)) (node (lf 9445588753034933305504) (lf 1157532867380150308) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832738461) (lf 90169483231246) (lf 14832738461) (lf 14832738461)) (node (lf 3408193) (lf 8781695104366632828964) (lf 3408193) (lf 3408193))) (node (node (lf 129205167055019) (lf 9371846811632964010042) (lf 129205167055019) (lf 129205167055019)) (node (lf 1679437) (lf 141300801110090) (lf 1679437) (lf 1679437)) (node (lf 1117024664621220008) (lf 127553281785876) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 954875284275494988) (lf 127551134302258) (lf 954875284275494988) (lf 954875284275494988)))) (node (node (node (lf 2080514063) (lf 8043564128240474112028) (lf 2080514063) (lf 2080514063)) (node (lf 103366442524836) (lf 10805583988) (lf 103366442524836) (lf 103366442524836)) (node (lf 133605361377491) (lf 90167738400776) (lf 133605361377491) (lf 133605361377491)) (node (lf 140204310421719) (lf 11408916522) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10330573028833030774792) (lf 8855419026968287068190) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16980091061) (lf 1157560353694859278) (lf 16980091061) (lf 16980091061)) (node (lf 51133398278219) (lf 130851279847436) (lf 51133398278219) (lf 51133398278219)) (node (lf 140204310388927) (lf 882790193923768346) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 122608365592731) (lf 9298122879135705120814) (lf 122608365592731) (lf 122608365592731)) (node (lf 954873085387358340) (lf 909820594022334506) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 14967038111) (lf 7305649321597894688782) (lf 14967038111) (lf 14967038111)) (node (lf 3539285) (lf 9076680883258471776298) (lf 3539285) (lf 3539285))) (node (node (lf 11611234469) (lf 9372062984415078187066) (lf 11611234469) (lf 11611234469)) (node (lf 14027432077) (lf 1157562559697469558) (lf 14027432077) (lf 14027432077)) (node (lf 16980517037) (lf 738671710534139924) (lf 16980517037) (lf 16980517037)) (node (lf 7379481334988652527632) (lf 9076743947946906239044) (lf 7379481334988652527632) (lf 7379481334988652527632)))))) (node (node (node (node (node (lf 1597573) (lf 8043681215233716191248) (lf 8781560015069509140550) (lf 1597573)) (node (lf 11879686309) (lf 9298086864632337252424) (lf 11879686309) (lf 11879686309)) (node (lf 8117504253868195217548) (lf 76969169485832) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131957100478636) (lf 7748398204264028389396) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 43433863667727) (lf 8043600157037493141532) (lf 43433863667727) (lf 43433863667727)) (node (lf 1499191) (lf 141297176444936) (lf 1499191) (lf 1499191)) (node (lf 8929206032956583854226) (lf 909820588183601160) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1144050661371822262) (lf 127554758180906) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 118759605141657) (lf 9372062969021915398174) (lf 118759605141657) (lf 118759605141657)) (node (lf 4228341815) (lf 1157518572655034388) (lf 4228341815) (lf 4228341815)) (node (lf 67626072694859) (lf 693631311784656908) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445881518900173848766) (lf 7748515301152875118618) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1318945) (lf 9298239972726016966702) (lf 1318945) (lf 1318945)) (node (lf 47284235075655) (lf 93469293838378) (lf 47284235075655) (lf 47284235075655)) (node (lf 778329) (lf 9076536752677232869390) (lf 778329) (lf 778329)) (node (lf 3473761) (lf 8781541985277836836906) (lf 3473761) (lf 3473761)))) (node (node (node (lf 2751602697) (lf 6862900447727854010392) (lf 8781596046065551425610) (lf 2751602697)) (node (lf 11745452175) (lf 9372026965513663807564) (lf 11745452175) (lf 11745452175)) (node (lf 131405532717255) (lf 1107963581577674760) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203773255855) (lf 7748515297854340235284) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 26939175837705) (lf 8043708243428550230044) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416622761) (lf 141302814277640) (lf 12416622761) (lf 12416622761)) (node (lf 121510330671253) (lf 945863679390810120) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153058410315055288) (lf 115461874925636) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 102815008776339) (lf 9371864816135868874792) (lf 102815008776339) (lf 102815008776339)) (node (lf 17114325167) (lf 13154656324) (lf 17114325167) (lf 17114325167)) (node (lf 138003407855819) (lf 7305793435686459179020) (lf 138003407855819) (lf 138003407855819)) (node (lf 3408145) (lf 8781415881189735350308) (lf 3408145) (lf 3408145))) (node (node (lf 99517413499013) (lf 9150539922645040398388) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595147973) (lf 891820489163980868) (lf 128106595147973) (lf 128106595147973)) (node (lf 1777873) (lf 1125977980355887118) (lf 1777873) (lf 1777873)) (node (lf 3539321) (lf 1125993373519216682) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13624500363) (lf 9371900836136794882072) (lf 13624500363) (lf 13624500363)) (node (lf 7583703057) (lf 9371909876321398472788) (lf 7583703057) (lf 7583703057)) (node (lf 7583965261) (lf 11408850952) (lf 7583965261) (lf 7583965261)) (node (lf 9445818464106941382832) (lf 945837293393559572) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 46732801187861) (lf 7379481342685233922078) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001394393259) (lf 765700456734605324) (lf 138001394393259) (lf 138001394393259)) (node (lf 9076798002144061571270) (lf 1044950569250865160) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204578857179) (lf 13556940874) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 33537051025421) (lf 9371765739143089799212) (lf 33537051025421) (lf 33537051025421)) (node (lf 2105535) (lf 1157518573057687578) (lf 2105535) (lf 2105535)) (node (lf 8389369933) (lf 945832895347048460) (lf 8389369933) (lf 8389369933)) (node (lf 3440927) (lf 8560181053094384680996) (lf 3440927) (lf 3440927))) (node (node (lf 15637815465) (lf 9150512902146787754038) (lf 15637815465) (lf 15637815465)) (node (lf 6040436811) (lf 1157552660871446598) (lf 6040436811) (lf 6040436811)) (node (lf 65978214719528) (lf 8781695092272004923406) (lf 65978214719528) (lf 65978214719528)) (node (lf 878304192522305566) (lf 1044946171204288562) (lf 878304192522305566) (lf 878304192522305566)))) (node (node (node (lf 95118293049477) (lf 8855148809891132719132) (lf 95118293049477) (lf 95118293049477)) (node (lf 1482805) (lf 9298276037806919712880) (lf 1482805) (lf 1482805)) (node (lf 50033618231379) (lf 1044919782924828680) (lf 50033618231379) (lf 50033618231379)) (node (lf 69826975031351) (lf 93469494558756) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117108525670533) (lf 9150422816960100646942) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094074909) (lf 1157533965415399438) (lf 4094074909) (lf 4094074909)) (node (lf 14564384969) (lf 666609718449569804) (lf 14564384969) (lf 14564384969)) (node (lf 16980353213) (lf 16778215540) (lf 16980353213) (lf 16980353213))) (node (node (lf 8117414157133615939724) (lf 9150485876150976970798) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1613893) (lf 1157552658589745188) (lf 1613893) (lf 1613893)) (node (lf 6376087583) (lf 111060204470286) (lf 6376087583) (lf 6376087583)) (node (lf 3547567) (lf 891806189405749290) (lf 3547567) (lf 3547567))) (node (node (lf 1053944578930204810) (lf 9150512904345811009594) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 114912724082885) (lf 141301337981010) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846282987) (lf 6051225691885624573972) (lf 16846282987) (lf 16846282987)) (node (lf 7379382255796850196496) (lf 891820486144081988) (lf 7379382255796850196496) (lf 7379382255796850196496))))) (node (node (node (node (lf 106662426919044) (lf 9371873810140984098832) (lf 8560235114981610897478) (lf 106662426919044)) (node (lf 11611185293) (lf 9371909869724328706120) (lf 11611185293) (lf 11611185293)) (node (lf 43435743043599) (lf 945832893064773640) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826572574799) (lf 9224137730163476873236) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113811198713999) (lf 7600896313666168111132) (lf 113811198713999) (lf 113811198713999)) (node (lf 135252682408119) (lf 141298250317832) (lf 135252682408119) (lf 135252682408119)) (node (lf 46734814781461) (lf 1107978974740693000) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 137450362978346) (lf 2039929) (lf 2039929))) (node (node (lf 50029859676187) (lf 9150368779262130241576) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228309023) (lf 1157552657516003348) (lf 4228309023) (lf 4228309023)) (node (lf 121510733439179) (lf 7305676342096147333132) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056889) (lf 9224254827052323602458) (lf 1056889) (lf 1056889))) (node (node (lf 270353) (lf 9372080992216517935150) (lf 270353) (lf 270353)) (node (lf 117661167575234) (lf 1157562554597195818) (lf 117661167575234) (lf 117661167575234)) (node (lf 1056857) (lf 7453250295785603809294) (lf 1056857) (lf 1056857)) (node (lf 3375473) (lf 7748542331546732412970) (lf 3375473) (lf 3375473)))) (node (node (node (lf 40133852274697) (lf 7379481339386699038744) (lf 8781695125257353756746) (lf 40133852274697)) (node (lf 12819226767) (lf 8855401038958056620110) (lf 12819226767) (lf 12819226767)) (node (lf 131406606491847) (lf 765693303332175880) (lf 131406606491847) (lf 131406606491847)) (node (lf 1144046262788145326) (lf 8560181044298291658772) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 97316511015053) (lf 8855419025868775440412) (lf 97316511015053) (lf 97316511015053)) (node (lf 16711622825) (lf 17247928328) (lf 16711622825) (lf 16711622825)) (node (lf 972894631594852500) (lf 1126007667169984520) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 69827377979483) (lf 135253084520516) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 120409073868947) (lf 9298086847040151207976) (lf 120409073868947) (lf 120409073868947)) (node (lf 516153) (lf 17248632906) (lf 516153) (lf 516153)) (node (lf 9224371956933029675210) (lf 7748524300655548481548) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522833) (lf 891802890870865956) (lf 3522833) (lf 3522833))) (node (node (lf 98967590576260) (lf 9298140896832749518900) (lf 98967590576260) (lf 98967590576260)) (node (lf 128107668906181) (lf 1157540566109143108) (lf 128107668906181) (lf 128107668906181)) (node (lf 1712289) (lf 8781532962685419290638) (lf 1712289) (lf 1712289)) (node (lf 3441021) (lf 1044942872669356082) (lf 3441021) (lf 3441021)))) (node (node (node (lf 42333143965709) (lf 6198817663272125448220) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686383) (lf 9372081013107238862932) (lf 16174686383) (lf 16174686383)) (node (lf 7583965201) (lf 13556596744) (lf 7583965201) (lf 7583965201)) (node (lf 137455464243410) (lf 90170288537626) (lf 137455464243410) (lf 137455464243410))) (node (node (lf 99516071190675) (lf 7822230222052832739358) (lf 99516071190675) (lf 99516071190675)) (node (lf 138001528610971) (lf 88520082227212) (lf 138001528610971) (lf 138001528610971)) (node (lf 1108007568621101254) (lf 135247850012680) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 9372081034555501134042) (lf 130855977467986) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 85837127663781805736280076) (lf 9371873825534146887724) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105533) (lf 1157536165243994138) (lf 2105533) (lf 2105533)) (node (lf 14832853197) (lf 1125976880844800012) (lf 14832853197) (lf 14832853197)) (node (lf 3522857) (lf 9224263839749136498724) (lf 3522857) (lf 3522857))) (node (node (lf 32438747504683) (lf 9372026953419035902006) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410282221707) (lf 1157560357452955718) (lf 120410282221707) (lf 120410282221707)) (node (lf 136905372803241) (lf 90169885884436) (lf 136905372803241) (lf 136905372803241)) (node (lf 1144021519950659638) (lf 1126010965704917042) (lf 1144021519950659638) (lf 1144021519950659638)))) (node (node (node (lf 6346382602072256233604) (lf 6862945485923151052828) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 64324987412501) (lf 88520082333708) (lf 64324987412501) (lf 64324987412501)) (node (lf 6040502355) (lf 90163309215752) (lf 6040502355) (lf 6040502355)) (node (lf 69277219209270) (lf 111061680865316) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 7822122132367603810436) (lf 8043681222930297585694) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8389107741) (lf 1044923633766301710) (lf 8389107741) (lf 8389107741)) (node (lf 16711885013) (lf 93467883945996) (lf 16711885013) (lf 16711885013)) (node (lf 115457138711704186097745982) (lf 7453223280784909303834) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 52228882915343) (lf 8043708253324154880046) (lf 52228882915343) (lf 52228882915343)) (node (lf 5637734469) (lf 1125990077601628196) (lf 5637734469) (lf 5637734469)) (node (lf 6375989279) (lf 9530408974) (lf 6375989279) (lf 6375989279)) (node (lf 3391821) (lf 1107978974740758570) (lf 3391821) (lf 3391821))) (node (node (lf 24741897609229) (lf 8855419042361449857082) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980293) (lf 141302814376040) (lf 13758980293) (lf 13758980293)) (node (lf 16846250155) (lf 693635714260353044) (lf 16846250155) (lf 16846250155)) (node (lf 7379400270195359711248) (lf 8560199085085080240196) (lf 7379400270195359711248) (lf 7379400270195359711248))))) (node (node (node (node (lf 11074183301) (lf 9372026932528314974224) (lf 9224317901636362715206) (lf 11074183301)) (node (lf 61026184060971) (lf 9298239987019668127816) (lf 61026184060971) (lf 61026184060971)) (node (lf 61029271330831) (lf 1125976880843948040) (lf 61029271330831) (lf 61029271330831)) (node (lf 69276749652014) (lf 945837291111596052) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 783713206245908618) (lf 9150422815860589019164) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8120639541) (lf 141300398063624) (lf 8120639541) (lf 8120639541)) (node (lf 102762974726248130400632852) (lf 111055640870920) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 113643749955258445950943288) (lf 14093533234) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 49481915793435) (lf 7600896320263237877800) (lf 49481915793435) (lf 49481915793435)) (node (lf 12819325111) (lf 1157562553120800788) (lf 12819325111) (lf 12819325111)) (node (lf 121510733373595) (lf 9076563773175485513740) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105593) (lf 891797396399898650) (lf 2105593) (lf 2105593))) (node (node (lf 1319057) (lf 9150485879449511854132) (lf 1319057) (lf 1319057)) (node (lf 40136939708425) (lf 115459526115378) (lf 40136939708425) (lf 40136939708425)) (node (lf 1827033) (lf 765690009763528718) (lf 1827033) (lf 1827033)) (node (lf 3482023) (lf 9076707904856236048426) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10403029131) (lf 9371765728147973521432) (lf 9224444009022999085138) (lf 10403029131)) (node (lf 1450033) (lf 9150566958536455831630) (lf 1450033) (lf 1450033)) (node (lf 8191291231262545068174) (lf 909808493555515400) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856913457) (lf 9224263830953043476500) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10403094675) (lf 9372026939125384740892) (lf 10403094675) (lf 10403094675)) (node (lf 67624059232283) (lf 141304022384648) (lf 67624059232283) (lf 67624059232283)) (node (lf 65426781003847) (lf 108859436351496) (lf 65426781003847) (lf 65426781003847)) (node (lf 69277555056698) (lf 127556637229126) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 8043618172539944263826) (lf 9298239969427482083368) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 466993) (lf 17248878696) (lf 466993) (lf 466993)) (node (lf 9224362949183415074970) (lf 9076689873965052117004) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3490073) (lf 7305793448880598712356) (lf 3490073) (lf 3490073))) (node (node (lf 1491112) (lf 9372062981116543303732) (lf 1491112) (lf 1491112)) (node (lf 1044953874296258756) (lf 141300398456900) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1990851) (lf 7453376396575170412558) (lf 1990851) (lf 1990851)) (node (lf 3359103) (lf 1126007667169984562) (lf 3359103) (lf 3359103)))) (node (node (node (lf 95117487743115) (lf 6715326497336932417564) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879653521) (lf 9372062999808240975958) (lf 11879653521) (lf 11879653521)) (node (lf 14027448465) (lf 950280) (lf 14027448465) (lf 14027448465)) (node (lf 68727329169461) (lf 108861986488346) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117110136283283) (lf 8043600158137004769310) (lf 117110136283283) (lf 117110136283283)) (node (lf 1126004373065261210) (lf 1157506477624295438) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973401625) (lf 639588120685297676) (lf 5973401625) (lf 5973401625)) (node (lf 9298289549712696230074) (lf 130857453863016) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506572230805) (lf 7822230230848925761582) (lf 121506572230805) (lf 121506572230805)) (node (lf 1450145) (lf 1157560354500165658) (lf 1450145) (lf 1450145)) (node (lf 16980353237) (lf 7748299121773691174926) (lf 16980353237) (lf 16980353237)) (node (lf 3522861) (lf 9224281854147646013476) (lf 3522861) (lf 3522861))) (node (node (lf 3892690987) (lf 8855337977568157040698) (lf 3892690987) (lf 3892690987)) (node (lf 8634004080183119200394) (lf 1044946175029739594) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136355549880488) (lf 108861583835156) (lf 136355549880488) (lf 136355549880488)) (node (lf 963880284506996808) (lf 1108000964973576242) (lf 963880284506996808) (lf 963880284506996808)))) (node (node (node (lf 7527046286980775231620) (lf 8043555121041219354652) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101716973625493) (lf 141302814277665) (lf 101716973625493) (lf 101716973625493)) (node (lf 133605361361107) (lf 945846087204503560) (lf 133605361361107) (lf 133605361361107)) (node (lf 140204444672215) (lf 11006804004) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 7822230220957885309060) (lf 9371873817837565493278) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16980091067) (lf 88520216444942) (lf 16980091067) (lf 16980091067)) (node (lf 16711884953) (lf 111060070252556) (lf 16711884953) (lf 16711884953)) (node (lf 140204578824415) (lf 7231889373497756303386) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10551960982613844549646) (lf 9371873826633658515502) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 117111478853765) (lf 1157532867782803498) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967070879) (lf 7305604285601620901902) (lf 14967070879) (lf 14967070879)) (node (lf 3457359) (lf 7748515309948968140842) (lf 3457359) (lf 3457359))) (node (node (lf 11879686315) (lf 9150666026733141884986) (lf 11879686315) (lf 11879686315)) (node (lf 13758980237) (lf 1157562559160598638) (lf 13758980237) (lf 13758980237)) (node (lf 16980467885) (lf 7453223277486374420500) (lf 16980467885) (lf 16980467885)) (node (lf 7379409277394614468624) (lf 9224281871739832057924) (lf 7379409277394614468624) (lf 7379409277394614468624))))) (node (node (node (node (lf 122889) (lf 6862891440528599253016) (lf 1071965570750857286) (lf 122889)) (node (lf 97318524510351) (lf 9372081006510169096264) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858300559) (lf 909805195020582920) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203907735727) (lf 1107966880112853012) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 927837191354310794) (lf 9371846795140289593372) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12416639157) (lf 141300800765960) (lf 12416639157) (lf 12416639157)) (node (lf 121510330785989) (lf 7785037832) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775456473) (lf 16509747250) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 120407060603027) (lf 9297996775047603634216) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819292335) (lf 11409825834) (lf 12819292335) (lf 12819292335)) (node (lf 122610245066907) (lf 909804095509250060) (lf 122610245066907) (lf 122610245066907)) (node (lf 3482023) (lf 9224480007033692536858) (lf 3482023) (lf 3482023))) (node (node (lf 3490021413) (lf 8855364995867386429492) (lf 3490021413) (lf 3490021413)) (node (lf 99135754527527676485877768) (lf 17247928370) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1810649) (lf 891790796242960398) (lf 1810649) (lf 1810649)) (node (lf 3424633) (lf 9224317886243199926314) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11476787339) (lf 8043681219631762702360) (lf 11476787339) (lf 11476787339)) (node (lf 3288702993) (lf 9298239990318203011150) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092016033906830) (lf 1107966880112607240) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194345) (lf 909808496374530068) (lf 16175194345) (lf 16175194345))) (node (node (lf 1220629) (lf 8043537107742221467678) (lf 1220629) (lf 1220629)) (node (lf 67623924949035) (lf 10805673996) (lf 67623924949035) (lf 67623924949035)) (node (lf 135804250415303) (lf 1044946171204288520) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204713140443) (lf 137452242026566) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1286173) (lf 9372080988917983051816) (lf 1286173) (lf 1286173)) (node (lf 1564861) (lf 16510099574) (lf 1564861) (lf 1564861)) (node (lf 8389369947) (lf 8781559983183671934988) (lf 8389369947) (lf 8389369947)) (node (lf 3490077) (lf 882795694703280164) (lf 3490077) (lf 3490077))) (node (node (lf 10920940896786848227336) (lf 9371783759039157452854) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 50033081294923) (lf 1157536168196784198) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642281) (lf 9076707889463073259534) (lf 66528037642281) (lf 66528037642281)) (node (lf 900827137522073616) (lf 1071965570347876402) (lf 900827137522073616) (lf 900827137522073616)))) (node (node (node (lf 112711552835723) (lf 7600770212876601507868) (lf 112711552835723) (lf 112711552835723)) (node (lf 31889461510195) (lf 9372026973210245202010) (lf 31889461510195) (lf 31889461510195)) (node (lf 16174948553) (lf 84665750994952) (lf 16174948553) (lf 16174948553)) (node (lf 2023543) (lf 130852219371546) (lf 2023543) (lf 2023543))) (node (node (lf 99516071190661) (lf 7822257243650597011486) (lf 99516071190661) (lf 99516071190661)) (node (lf 4094124085) (lf 738678859104550926) (lf 4094124085) (lf 4094124085)) (node (lf 8120901705) (lf 7305577262904345001996) (lf 8120901705) (lf 8120901705)) (node (lf 14020102025499227422780) (lf 15972860014) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 103914386137229) (lf 7600896323561772761134) (lf 103914386137229) (lf 103914386137229)) (node (lf 1614019) (lf 891802896977936420) (lf 1614019) (lf 1614019)) (node (lf 16980353181) (lf 93468018163726) (lf 16980353181) (lf 16980353181)) (node (lf 3440961) (lf 1071946879053185060) (lf 3440961) (lf 3440961))) (node (node (lf 129204361715851) (lf 8043699252721969889338) (lf 129204361715851) (lf 129204361715851)) (node (lf 42336231399437) (lf 1157560357721391178) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958123) (lf 130851816718356) (lf 1958123) (lf 1958123)) (node (lf 1144026468625399884) (lf 130849669234738) (lf 1144026468625399884) (lf 1144026468625399884)))) (node (node (node (lf 25840603766799) (lf 6862999529118679597084) (lf 25840603766799) (lf 25840603766799)) (node (lf 103366442524820) (lf 137449759055994) (lf 103366442524820) (lf 103366442524820)) (node (lf 133605361344659) (lf 1107975676205760520) (lf 133605361344659) (lf 133605361344659)) (node (lf 140204310421687) (lf 107763548586026) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 84628054252200188107194376) (lf 9150566932148176764958) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12684992669) (lf 1157562552718147598) (lf 12684992669) (lf 12684992669)) (node (lf 52232909905995) (lf 9396191244) (lf 52232909905995) (lf 52232909905995)) (node (lf 140204310257855) (lf 891797393312727066) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 999887088878043278) (lf 9150566940944269787182) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 954875284410613892) (lf 1157536166317735978) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 17114587343) (lf 7453223274187839537166) (lf 17114587343) (lf 17114587343)) (node (lf 3359063) (lf 9224254835848416624682) (lf 3359063) (lf 3359063))) (node (node (lf 103915460059277) (lf 9372080998813587701818) (lf 103915460059277) (lf 103915460059277)) (node (lf 14832738501) (lf 666609712007053320) (lf 14832738501) (lf 14832738501)) (node (lf 16174915757) (lf 765693303869227028) (lf 16174915757) (lf 16174915757)) (node (lf 7822230214356251344912) (lf 9224317900536851087428) (lf 7822230214356251344912) (lf 7822230214356251344912)))))) (node (node (node (node (node (lf 1204363) (lf 9371846788543219826704) (lf 909835984165224518) (lf 1204363)) (node (lf 11879686285) (lf 9371873840927309676616) (lf 11879686285) (lf 11879686285)) (node (lf 1695823) (lf 882782497342062600) (lf 1695823) (lf 1695823)) (node (lf 138554170245292) (lf 8781415872393642328084) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 113809185431691) (lf 9371765730346996776988) (lf 113809185431691) (lf 113809185431691)) (node (lf 1396180759832100919) (lf 1318920) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 8929206034056095482002) (lf 945849385739436040) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1117028513516011702) (lf 130853293113386) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 972878685320454292) (lf 9372080983420424912926) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 4228341807) (lf 1157533965818052628) (lf 4228341807) (lf 4228341807)) (node (lf 50033349713947) (lf 693631316213841932) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105473) (lf 8560172040397571784730) (lf 2105473) (lf 2105473))) (node (node (lf 270367) (lf 9372026949020989390894) (lf 270367) (lf 270367)) (node (lf 118211393167559) (lf 141298653626410) (lf 118211393167559) (lf 118211393167559)) (node (lf 778321) (lf 9224110705267177717774) (lf 778321) (lf 778321)) (node (lf 3490145) (lf 891806192492920874) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2751668233) (lf 7379409281792660979736) (lf 945866980207509578) (lf 2751668233)) (node (lf 16040452267) (lf 9372062994310682837068) (lf 16040452267) (lf 16040452267)) (node (lf 113813078204559) (lf 9932275720) (lf 113813078204559) (lf 113813078204559)) (node (lf 1144046262788374734) (lf 882786898610257940) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 82209907429036952849072140) (lf 8043735265026314502172) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416622745) (lf 130852689133576) (lf 12416622745) (lf 12416622745)) (node (lf 990910679573217476) (lf 1044942872669356040) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 9445854497302006923448) (lf 127556503011396) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 120407194820755) (lf 7896134297435675148328) (lf 120407194820755) (lf 120407194820755)) (node (lf 17114325151) (lf 13288874054) (lf 17114325151) (lf 17114325151)) (node (lf 120410684874907) (lf 8560172032700990390284) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440913) (lf 9076563786369625047076) (lf 3440913) (lf 3440913))) (node (node (lf 98967590600869) (lf 9371900851529957670964) (lf 98967590600869) (lf 98967590600869)) (node (lf 128107132035271) (lf 891820487016497220) (lf 128107132035271) (lf 128107132035271)) (node (lf 2105561) (lf 7453367389375915655182) (lf 2105561) (lf 2105561)) (node (lf 3375485) (lf 891820483057057842) (lf 3375485) (lf 3375485)))) (node (node (node (lf 7453250302387237781643) (lf 9372026936926361485336) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879702701) (lf 9371927890719907987540) (lf 11879702701) (lf 11879702701)) (node (lf 5436448785) (lf 409608) (lf 5436448785) (lf 5436448785)) (node (lf 16846348531) (lf 1044916485195890708) (lf 16846348531) (lf 16846348531))) (node (node (lf 46182978224149) (lf 7600842271570151194654) (lf 46182978224149) (lf 46182978224149)) (node (lf 138001394393243) (lf 1157533965281181708) (lf 138001394393243) (lf 138001394393243)) (node (lf 999917878962176198) (lf 1126015363751493640) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 140204578791643) (lf 135253487173706) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 51129237069837) (lf 8043618180232095678508) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548473) (lf 141297579343898) (lf 1548473) (lf 1548473)) (node (lf 6241755165) (lf 9224317869750525509644) (lf 6241755165) (lf 6241755165)) (node (lf 3490079) (lf 8781541981979301953572) (lf 3490079) (lf 3490079))) (node (node (lf 15637881001) (lf 9371900852629469298742) (lf 15637881001) (lf 15637881001)) (node (lf 120410416455883) (lf 1157555959406379078) (lf 120410416455883) (lf 120410416455883)) (node (lf 61579698176040) (lf 9076870019049658892302) (lf 61579698176040) (lf 61579698176040)) (node (lf 900827138461597726) (lf 1071967769371164722) (lf 900827138461597726) (lf 900827138461597726)))) (node (node (node (lf 112710479093893) (lf 9150296715071022415900) (lf 112710479093893) (lf 112710479093893)) (node (lf 33538661834789) (lf 9372063014101892137072) (lf 33538661834789) (lf 33538661834789)) (node (lf 49483795300435) (lf 84670180179976) (lf 49483795300435) (lf 49483795300435)) (node (lf 69277286588502) (lf 11006263332) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 117110136348821) (lf 9297996769550045495326) (lf 117110136348821) (lf 117110136348821)) (node (lf 8389107765) (lf 909815644944941070) (lf 8389107765) (lf 8389107765)) (node (lf 16711885015) (lf 9224038646573628030988) (lf 16711885015) (lf 16711885015)) (node (lf 1153060609606779068) (lf 137455463252086) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 8117414157133615890572) (lf 9371846805035894243374) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 46734412161093) (lf 1157555957124677668) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054863) (lf 115458251046926) (lf 6376054863) (lf 6376054863)) (node (lf 3424585) (lf 909820588183666730) (lf 3424585) (lf 3424585))) (node (node (lf 1053944579064422538) (lf 9298086856935755857978) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 14027432139) (lf 1157560358258262098) (lf 14027432139) (lf 14027432139)) (node (lf 16040943819) (lf 6272586620770541846548) (lf 16040943819) (lf 16040943819)) (node (lf 7822104113566684741648) (lf 9076689904751377694788) (lf 7822104113566684741648) (lf 7822104113566684741648))))) (node (node (node (node (lf 10000375941) (lf 9371900831738748370960) (lf 8781596043866528170054) (lf 10000375941)) (node (lf 12684992653) (lf 9150566955237920948296) (lf 12684992653) (lf 12684992653)) (node (lf 52232104534031) (lf 1044912086343319560) (lf 52232104534031) (lf 52232104534031)) (node (lf 69826572574767) (lf 882786895388885012) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 113810124955787) (lf 7822257242551085383708) (lf 113810124955787) (lf 113810124955787)) (node (lf 3825655833) (lf 93469293232136) (lf 3825655833) (lf 3825655833)) (node (lf 64327135158293) (lf 1125993373518610440) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440393833) (lf 13153894450) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 50031738724379) (lf 9150395800859894513704) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228243487) (lf 1157555956050935828) (lf 4228243487) (lf 4228243487)) (node (lf 138003542139091) (lf 7748398199865981878284) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056881) (lf 7453376403172240179226) (lf 1056881) (lf 1056881))) (node (node (lf 1319071) (lf 9371765743541136310324) (lf 1319071) (lf 1319071)) (node (lf 117661570228418) (lf 141300398063666) (lf 117661570228418) (lf 117661570228418)) (node (lf 1056849) (lf 7748398200965493506062) (lf 1056849) (lf 1056849)) (node (lf 3408241) (lf 8560199070791429079082) (lf 3408241) (lf 3408241)))) (node (node (node (lf 40134926016521) (lf 6862999526919656341528) (lf 1044946172009840714) (lf 40134926016521)) (node (lf 16040583343) (lf 9150548944137946316878) (lf 16040583343) (lf 16040583343)) (node (lf 122609439662223) (lf 81367216062472) (lf 122609439662223) (lf 122609439662223)) (node (lf 1144045712696787118) (lf 8781541973183208931348) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 114908697059469) (lf 9150566931048665137180) (lf 114908697059469) (lf 114908697059469)) (node (lf 16711622809) (lf 135250735710216) (lf 16711622809) (lf 16711622809)) (node (lf 990909030104334484) (lf 909835981346619400) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 69827377979451) (lf 137452107808836) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 120409073868939) (lf 9371873823335123632168) (lf 120409073868939) (lf 120409073868939)) (node (lf 516145) (lf 14094180434) (lf 516145) (lf 516145)) (node (lf 8191345281055680184474) (lf 8560181039900245147660) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3375385) (lf 909817289648783396) (lf 3375385) (lf 3375385))) (node (node (lf 12282355881) (lf 9371927873127721943092) (lf 12282355881) (lf 12282355881)) (node (lf 8560262142083443769540) (lf 1044942876494856260) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9445732885817342951584) (lf 882783600075374606) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3473789) (lf 1071964470836232242) (lf 3473789) (lf 3473789)))) (node (node (node (lf 42334217707533) (lf 6346391615862070296604) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879686313) (lf 9298140915524447191126) (lf 11879686313) (lf 11879686313)) (node (lf 14027448525) (lf 14093533192) (lf 14027448525) (lf 14027448525)) (node (lf 68727597867093) (lf 93468823470106) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 117108257235091) (lf 8043591150937750011934) (lf 117108257235091) (lf 117108257235091)) (node (lf 138001260044443) (lf 141296640360460) (lf 138001260044443) (lf 138001260044443)) (node (lf 1108007568553951430) (lf 78074720927756) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9372081034555501134010) (lf 14093811794) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 85837127663781805736230924) (lf 9372026947921477763116) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1515697) (lf 1157552657918656538) (lf 1515697) (lf 1515697)) (node (lf 16980353243) (lf 81373390077966) (lf 16980353243) (lf 16980353243)) (node (lf 3391789) (lf 7748542328248197529636) (lf 3391789) (lf 3391789))) (node (node (lf 31888924573739) (lf 9372062982216054931510) (lf 31888924573739) (lf 31888924573739)) (node (lf 129207314800843) (lf 1157562556476244038) (lf 129207314800843) (lf 129207314800843)) (node (lf 132506789159081) (lf 93468420816916) (lf 132506789159081) (lf 132506789159081)) (node (lf 981891933633462330) (lf 1044950569250865202) (lf 981891933633462330) (lf 981891933633462330)))) (node (node (node (lf 7526974222789667537028) (lf 8043537106642709839900) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 64324987297813) (lf 141296773898254) (lf 64324987297813) (lf 64324987297813)) (node (lf 120410953392339) (lf 882795691481792520) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204444672243) (lf 115459727441956) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 7822230220957885309074) (lf 8043699237328807100446) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12685107381) (lf 1157552657113350158) (lf 12685107381) (lf 12685107381)) (node (lf 14564368537) (lf 9395650572) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711701987074490430) (lf 7748371185964799000602) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 52231030431771) (lf 8855364992568851546158) (lf 52231030431771) (lf 52231030431771)) (node (lf 5637767237) (lf 1157562554194542628) (lf 5637767237) (lf 5637767237)) (node (lf 8523603999) (lf 135249460641806) (lf 8523603999) (lf 8523603999)) (node (lf 3457357) (lf 1125993373518676010) (lf 3457357) (lf 3457357))) (node (node (lf 11068316686594672508940) (lf 9150566947541339553850) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 112713566560397) (lf 1157562558757945448) (lf 112713566560397) (lf 112713566560397)) (node (lf 15772246187) (lf 9224065672569438814228) (lf 15772246187) (lf 15772246187)) (node (lf 7822122127965194256400) (lf 8781560013969997512772) (lf 7822122127965194256400) (lf 7822122127965194256400))))) (node (node (node (node (lf 13221666949) (lf 9372062961325334003728) (lf 8781695123058330501190) (lf 13221666949)) (node (lf 61027123585067) (lf 9372026963314640552008) (lf 61027123585067) (lf 61027123585067)) (node (lf 100948774286038799349235726) (lf 9529573384) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 61580100878382) (lf 1044916484390141972) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 927828394321764490) (lf 9297996768450533867548) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3825541145) (lf 108862456250376) (lf 3825541145) (lf 3825541145)) (node (lf 102762974726248130400518164) (lf 115454224252936) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 113643749955258445950812216) (lf 15570108466) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 49481915809819) (lf 8043618178033072422952) (lf 49481915809819) (lf 49481915809819)) (node (lf 12819325103) (lf 10805788698) (lf 12819325103) (lf 12819325103)) (node (lf 138003542139035) (lf 9224137725765430362124) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105585) (lf 9224263834251578359834) (lf 2105585) (lf 2105585))) (node (node (lf 1351717) (lf 9371846808334429126708) (lf 1351717) (lf 1351717)) (node (lf 48933166964745) (lf 141301337702450) (lf 48933166964745) (lf 48933166964745)) (node (lf 1827025) (lf 9076563774274997141518) (lf 1827025) (lf 1827025)) (node (lf 3506545) (lf 9224281857446180896810) (lf 3506545) (lf 3506545)))) (node (node (node (lf 11476770955) (lf 7379535382582227583000) (lf 11476770955) (lf 11476770955)) (node (lf 3288719405) (lf 9298140911126400680014) (lf 3288719405) (lf 3288719405)) (node (lf 8781587041621250719886) (lf 945837291111350280) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577380161132323012656) (lf 7748542319452104507412) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 14161191059) (lf 9372062967922403770396) (lf 14161191059) (lf 14161191059)) (node (lf 34638576050203) (lf 725157614727577612) (lf 34638576050203) (lf 34638576050203)) (node (lf 12618104422856315822150) (lf 1107994367903711240) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 68177976049722) (lf 130855172161606) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 8043618172539944263818) (lf 9372026945722454507560) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 401441) (lf 1319028) (lf 401441) (lf 401441)) (node (lf 9224371956382669815962) (lf 9224263826554996965388) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522841) (lf 7453367401470543560740) (lf 3522841) (lf 3522841))) (node (node (lf 1491118) (lf 9372080995515052818484) (lf 1491118) (lf 1491118)) (node (lf 1044953874766045382) (lf 1157560357318737988) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16242262210) (lf 8560181040999756775438) (lf 16242262210) (lf 16242262210)) (node (lf 3383707) (lf 909835981346619442) (lf 3383707) (lf 3383707)))) (node (node (node (lf 112709673787531) (lf 6862900449926877265948) (lf 112709673787531) (lf 112709673787531)) (node (lf 16174686377) (lf 9372081014206750490710) (lf 16174686377) (lf 16174686377)) (node (lf 14027432137) (lf 16509747208) (lf 14027432137) (lf 14027432137)) (node (lf 68177774944340) (lf 111061009776666) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 86321931657349) (lf 7379535385880762466334) (lf 86321931657349) (lf 86321931657349)) (node (lf 9224227824150619963546) (lf 10805690382) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 5973385289) (lf 9224011624975863758860) (lf 5973385289) (lf 5973385289)) (node (lf 9372076526007534436538) (lf 15570206824) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 103914386186381) (lf 9150395804158429397038) (lf 103914386186381) (lf 103914386186381)) (node (lf 2105521) (lf 1157562553523453978) (lf 2105521) (lf 2105521)) (node (lf 14832803997) (lf 666610817961197582) (lf 14832803997) (lf 14832803997)) (node (lf 3424565) (lf 945846089486581796) (lf 3424565) (lf 3424565))) (node (node (lf 102816082665643) (lf 9150485882748046737466) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634058123378647646346) (lf 1157552661139882058) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131957033337000) (lf 111060607123476) (lf 131957033337000) (lf 131957033337000)) (node (lf 1080973874818842696) (lf 1126015363751493682) (lf 1080973874818842696) (lf 1080973874818842696)))) (node (node (node (lf 7527046286980976582788) (lf 9297933718055750565916) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 103915996881045) (lf 141303216980001) (lf 103915996881045) (lf 103915996881045)) (node (lf 120410819158163) (lf 1044925280483049480) (lf 120410819158163) (lf 120410819158163)) (node (lf 140204444672183) (lf 135250937036836) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1253401) (lf 8043735266125826129950) (lf 1253401) (lf 1253401)) (node (lf 12685058221) (lf 141296774578190) (lf 12685058221) (lf 12685058221)) (node (lf 9150562459341049888920) (lf 115458116829196) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 140204578824383) (lf 7305676349792728727578) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 105014032031887) (lf 9150539919346505515054) (lf 105014032031887) (lf 105014032031887)) (node (lf 954875284611965122) (lf 891806195512819754) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14967038159) (lf 6272631653468280750094) (lf 14967038159) (lf 14967038159)) (node (lf 3391829) (lf 8781532978078582079530) (lf 3391829) (lf 3391829))) (node (node (lf 103915460059301) (lf 9298239979323086733370) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027432133) (lf 141303753916532) (lf 14027432133) (lf 14027432133)) (node (lf 15772262573) (lf 7748371182666264117268) (lf 15772262573) (lf 15772262573)) (node (lf 8043492064049366286352) (lf 8560235113882099269700) (lf 8043492064049366286352) (lf 8043492064049366286352))))) (node (node (node (node (lf 581641) (lf 7379400274593406222360) (lf 9224444002425929318470) (lf 581641)) (node (lf 11879702671) (lf 9371873843126332932172) (lf 11879702671) (lf 11879702671)) (node (lf 131405666967751) (lf 945833992576417800) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507191861423) (lf 1125981278890770452) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1187857) (lf 7822338307344378200092) (lf 1187857) (lf 1187857)) (node (lf 12416639145) (lf 115459526115336) (lf 12416639145) (lf 12416639145)) (node (lf 121510330785941) (lf 135247849472008) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905775456441) (lf 16778215474) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 102814874558603) (lf 9371783751342576058408) (lf 102814874558603) (lf 102814874558603)) (node (lf 12819292319) (lf 17248370730) (lf 12819292319) (lf 12819292319)) (node (lf 138003676356811) (lf 945832893065084940) (lf 138003676356811) (lf 138003676356811)) (node (lf 3514795) (lf 7305676355290286866468) (lf 3514795) (lf 3514795))) (node (node (lf 99517413531813) (lf 9150512901047276126260) (lf 99517413531813) (lf 99517413531813)) (node (lf 99135754527527676485861384) (lf 141303753916466) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1810641) (lf 909805195020877838) (lf 1810641) (lf 1810641)) (node (lf 3449251) (lf 1044928579823796266) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13624270987) (lf 9371846792941266337816) (lf 13624270987) (lf 13624270987)) (node (lf 7583703085) (lf 9372026966613175435342) (lf 7583703085) (lf 7583703085)) (node (lf 5436465229) (lf 1125981278890524680) (lf 5436465229) (lf 5436465229)) (node (lf 16175194321) (lf 9076707892761608142868) (lf 16175194321) (lf 16175194321))) (node (node (lf 29139004497941) (lf 6862963501421172195358) (lf 29139004497941) (lf 29139004497941)) (node (lf 67623924949019) (lf 17248124940) (lf 67623924949019) (lf 67623924949019)) (node (lf 122609976631495) (lf 111058459639816) (lf 122609976631495) (lf 122609976631495)) (node (lf 139105067229403) (lf 115462277578826) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 15944730714125) (lf 7600842279266732589100) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564857) (lf 17248993398) (lf 1564857) (lf 1564857)) (node (lf 6241869853) (lf 909804098328018956) (lf 6241869853) (lf 6241869853)) (node (lf 3522845) (lf 9224254832549881741348) (lf 3522845) (lf 3522845))) (node (node (lf 11879653541) (lf 9371846809433940754486) (lf 11879653541) (lf 11879653541)) (node (lf 49483258363979) (lf 945864784204152902) (lf 49483258363979) (lf 49483258363979)) (node (lf 62129453998121) (lf 8560235084195285319694) (lf 62129453998121) (lf 62129453998121)) (node (lf 878288799225069596) (lf 108859436351538) (lf 878288799225069596) (lf 878288799225069596)))) (node (node (node (lf 112709673787525) (lf 7822131141761518780444) (lf 112709673787525) (lf 112709673787525)) (node (lf 3624304691) (lf 9298276025712291807322) (lf 3624304691) (lf 3624304691)) (node (lf 14027399313) (lf 882790193923571720) (lf 14027399313) (lf 14027399313)) (node (lf 69827109511255) (lf 10335715354) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 117108257235077) (lf 7896044219945569435678) (lf 117108257235077) (lf 117108257235077)) (node (lf 4094124077) (lf 882794047180668942) (lf 4094124077) (lf 4094124077)) (node (lf 5973286937) (lf 7453151215494289850380) (lf 5973286937) (lf 5973286937)) (node (lf 14020102025498824769596) (lf 135255903092846) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 6936696433977169445004) (lf 8043618181331607306286) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1630403) (lf 1157533966891794468) (lf 1630403) (lf 1630403)) (node (lf 6376087639) (lf 9529868302) (lf 6376087639) (lf 6376087639)) (node (lf 3473729) (lf 9076870031144286797860) (lf 3473729) (lf 3473729))) (node (node (lf 837765199746654346) (lf 9371864826031473524794) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12249052440094493458500) (lf 1157562556744679498) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 2056427) (lf 9933062164) (lf 2056427) (lf 2056427)) (node (lf 1144046259834699888) (lf 7453376426261984362564) (lf 1144046259834699888) (lf 1144046259834699888)))) (node (node (node (lf 43432789811215) (lf 7822230220953321111580) (lf 43432789811215) (lf 43432789811215)) (node (lf 101167217803412) (lf 88520081375240) (lf 101167217803412) (lf 101167217803412)) (node (lf 8929206034056162730178) (lf 1125990074983677960) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 135805995245751) (lf 108863060230186) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 101165808427156) (lf 9298140884738121613342) (lf 101165808427156) (lf 101165808427156)) (node (lf 16980091053) (lf 10805739540) (lf 16980091053) (lf 16980091053)) (node (lf 52232909905947) (lf 135249326424076) (lf 52232909905947) (lf 52232909905947)) (node (lf 9445881521099734106334) (lf 1044919782925025306) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 999903581619609754) (lf 9298140893534214635566) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1630279) (lf 1157540564364312618) (lf 1630279) (lf 1630279)) (node (lf 14966972575) (lf 7748371179367729233934) (lf 14966972575) (lf 14966972575)) (node (lf 3375457) (lf 7453376411968333201450) (lf 3375457) (lf 3375457))) (node (node (lf 12684992683) (lf 9371864833728054919240) (lf 12684992683) (lf 12684992683)) (node (lf 121509793800333) (lf 9395339272) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980222125) (lf 7231889370199221420052) (lf 16980222125) (lf 16980222125)) (node (lf 9371765723749927010320) (lf 9224444001326417690692) (lf 9371765723749927010320) (lf 9371765723749927010320)))))))
set_option maxRecDepth 524288 in
private def p32131 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c4c090860107b609c438889c716d22c34250836f17612da638a87170ba92c4e38b87130242180c3888715139e27441a99093131e27063288b3a937b1e7c3d647378e421cda138c7110e2e273438a89cf0b7626fc2de891102421c4c4e887070b420d641a9834d0c061804849898f0ca20b9c138836508020dc44e384d90a821b7c3d6871b0ef2125c05e80c50f9b059c44342718e221c544e78717139a16ec4df85ab0b72169c1dc412184e204845b44757880201ba3a8cb130d1e2c32090c12104e209ce1a6835304f9048613887110e2a273c38989d10b420d641a6898f0ca21d445888acf02ce048444387cd027e2d4a138c7110e2a273c38989d10e0e02f41388197002a26f44c781ad0ca20b9c14a85f704e627043ab85450e361eb436f49bd84e21d442ef85e10bc61c4438a89cf0e2e273438989d10b560d341a282d3137a2e7432789c721de4304304819f122217542de90eaa1df1c441a2834d05a626f438a89cf0e2e27344df85d30b7643ae5cc8b81057a2fba138c0bd0bbe178c3888715139e1c4c4e88707069a0d144a2898f0ca20b9c14a8bf9170e43ac2fb89c10a8a1b7c3d6871b0eae09c415e82d3137943ae3888715139e1c4c4e890ef128a263c32885e30e2e273430490eb07b610045f685bb21ed43be2f190f521dd25161a9834d04f51d46879800f017a177c2f180490e221c544e78717139a1c4c4e8834d068a065c1068945035a08fc17581f10ea20b4c38e89bd0e762e7432789c701c2039c41a8887031615240a74b9d97f22e1c15e8b9ca1e701243888715139e1c5c4e6871313a21c1c2d385a116d2065c10689450c1208fc17581f108021d44258871d138e1ebc32785410dbd2da63888715139e1c4c4e88353069a0a0c4c7865116d243cc58850eba1d61c5438987170c120f6c20085d3072243d487bc36b176943d63888715139e1c4c4e88353069a194413d898ea1d71c4438a89cf0e26274438b85ab0b420d5c1a682110c0618242f085d3080a0dc44e3864f21dd0486388834d0b420d640b38887159e2c4409f812116a541462d08359069a059c05a81648f9b1c442d3835906a60d3405a827d02062c444c780bf1069048638887cd0b420d641a9834d02422c440b3888721d600348288b690506263c879c2691739414638885a706b20d4c82889c7020e030441a50ef970e2b3c3888357069a43bc5b450eb959e00ec875412182121c4438989d114f21c1c05e8121110e1524176814b21e31cf438f87b10dbd04860a890f10e261c444e887cd06ae0d14006811b008200ec09089bd139606dc358823317f2179436950f1959e1c441ab834d002a43ac5b481b7044a2e1c877c21103da2512876c0b9001943ae57b87110b560d641ab8aad016202843ff50e9979e102c5fa50e7807604ea872c7170e26177430050e387ba0f0a870c5ab0b4e004c1dc50df8172437601d800ca1b709bc0ce50d983d2074286bc7170e26178c30050d58e2215f42d750d38b9a1aa243bd0d305c60b7c43b50d390e20bac44b50d18e1a134c2af8590a1930d7c1c750b588ae4322856d0ad029d06062cc87112169047e1a285990301046e08f811b0019433e01a8070a19b164437587b50efd047617c819101a204740b150cb83220bcc18a835aa1930dc41d850c7806a003209bc4eb095504d609b8007026923ae1ae84510ae642fc47585af078e13ac1be50c58b32166c1ad50c38c8e0a32860c3710aa6101285fc54b0a9a0df285cc0b501d51d6e3ad833a91d7114485c85ae918b23ac040807f118923ae475807d12c142f61ae837aa177067c0e450b9874610d285bc35f001942d621a843b0bce18a2859c03500d942c6390878aa15f1c6c3ce50ad8b221ce43d587808e9f1eac3a750ab8322156c0358164a1531eac3bb47878e3e1e1c2c850a785d6428a852c5950869428e2a281f107c61d4c3b8c7890ee11ed63db87b4a1433d642838f54a13f0afc7b1509d8ba21aa283fd07f0ea12b0e2ef86049583093c17b819f15862b041ad509b849e0bdc0cf821096db2db45b7835aa133064c84285a706b5425e32385b6a12b17b42db5093833e0bdc13d40ff832603fa848c4eb08ae423e1b883b8a11b177c2db508b845e1bdc3174b7196e62dc41ad50898dee18a2843c275038206aa582c4ef21092c0e5818b0506b513ce0c984f3020942160c98104a0fb0bb483e508386c217bc1ec50818bca16da1c4c35f071141fe3ca873a8ddf1c24377507d8e16152419d814f0eb641ee3d5873892370cec3c987950ebd1dce3db877292331c5c38987111486183c51e49138e2e1c5448d89130b762462504c7150b4e16842588491141141e620383c4a0ef005400650758e2e1c44313507384d60672838c1d70c0541be1ed836ea0b31c5c3899058a0db0d8400983ef06f941ae38b871307de1802834c48b08d5419e00b800ca0bf1c5c389905ea0cb04fc08a5063896611b2830c65104c1417e0fd8602a0bb0e942e9505b8576098a82cc3ed0c01415e5f9840b17994156009800ca0a7030c58850518b4e168400a80190961413e1358260a09b00cc04c504b87b60f0a824c6631481411e20583c4a08b004c82050438e2a1c442608682a08300cc006503f97962f6c2058bf0a07b131c341503b8e2e1c441138628a0731c5c38a85c10b7e26c281bc387075d) (ReplayFast.packedGroup 6 0xe5450d44978e2a1c443f085ab0b420d641a680cb01ae003402d840500860592249c7150e2206240c588b71092036453c86551369023e87d87150e2216ac1ac83570802125c047818d0166205a047c7150e22125c2d38353011e136c842884882531edc3a0411b8b4e166405b84c6811f1c5438884970e2e299c87d83ed002e0d941ae85410e0e16ac2cc811b0eee023c4a88590811f43ec1ae8365002e0fb424b811b09261c5438885ab0b3202d40478a61025224142b68a4121ba10d2094c0b502520032047c7150e2216ac2cc85610aca29044828435011e0032249c541017a1c5438887070b4216648558a610a5e14cc23186ab09261b744de8778a1571c54388859906b20d142b2817f12092546220844d1482205c2198435011a1e6e2ee86288eef150405e87150e221c1c2d385a10b321e0438c87770f52124c36e84630d5614b45308465098e295208dc7150e220d3417682e305d622dc4fd8951023642aa24bc01706ba12241bd83650a8202f438385ab0b4e193c26c84970eee1de438c871b0f361eb436f83310d3616e41db50fb891243ec880c35d21f943ee38987170c12019438a87110b56166430090e50bc210cc880864f0caa29044da910321f62ea45d9840b1755440e38b871506a6424c2ea51018b56166421987110b4e2f2c5da8bf117b60d9c20583b1140d43fe34c865d099943f600b837ca1f71c5438885ab0b4e0d941b383af143543e607e8841029d43de15f8262a1eb12cc23450f388724322875c035023d0e061c0836c944326fc1cd8a20a1c3141423650a98a1211b2829c5c1126d288e2de8922907f16ac2d383b90e2e1c5438888471092288c41f503b805e2a92513c7130e221c54535871714d216ac2d383b9143a16ec0168aa4944b1c54389871114d6198c52b4a238b7626fc5d88a21872a2f122edc7170e2a176c3888a67108e24dc50b85c100622a9250fc7170e2a16ac2d389ff8762174a4efc353068a0a324e6c65120a5266e390872c924b00ac55248a38b560d641ab807700ea00cc058480b8bd240ea3eec5ab0e3f0d641ab80b2834b1c5c38a81c30ba9019638a8711144e1c5c5128713069a0d14304871f00ca180486b85df2136175449282d30b7a43ac4ef40658e3e019438987170c121c443ee8715144e28a451285ab0b4e16841ac83571336194456788a303f618040d585df0bc22fe40d281c301662ab45f6880b0b7602844ff8af7077200ec1be800d016a25a605c84aa91471c4c38b89cd0c11210639c87ab0e611c7e38a8711144e1c4c514871f0ca221044cd471f8e261c5c304820d0e2a1c445138a2506ae0d4c38f81c9124a16f45f6471f8e261c5c304820100921c4451287070b5616641ab83450b72180487285df0bc22884451806110160634122844d0c761e5c38f872b014e01e4119843912d2020450f4a218e221c4c51487070b4216641a683450312152417686df0f621c7c39e814d02120b5c29989df021e288a4e7c71d0f252106388871314521c54513864f14420d4c38b8609041a0d3414180e711460bb42a48707031202f4024814f0e7a1c7c3d886dd01aa080403287dd0c02178486381a58d561c443898a290b4216641a6834505ae14cc4ef86b11445019638987170c121c441a9834d034a003c42080651336004414148418e2a1c445138717144a16e42dd90e113fd019638a8711144e0a543898a290ca21c1c2d3835906a60694032800f1146041c3e684e11081069638a8711144e1c4c5148717144a1c1c2d385a106b20d4c1a689cd034a068400a899b124a041c0b38651052a16f442088a309c21f324e6c357069a272e86b8210938f1c543888684937f2a6454a83931549263e1068602922300440064887806e003241ac3650fff02f4258474d8e421d3226ec7170e2a174a138c00f0019090e01c800c8243010c006406b82421c4438a89cf0e2e1c4c2d385a10c02090c03584d909ba271c4df8371094d01ae12187170e26048430087110e2a273c4e887070b4e16842cc806b017a09c43278651138e263c25380e101ce0fb441a88870316152417687ff0e321ce43d4814b0dba042429789cb0a12142c5e947ff8e221c544e7829b03161cc407c427180d602f413887110e2a273c38b89cd0e26274438385ab06b20d5c48888870312152417687cd0dbe0cd43d487b10e321c7c3c7873d0c76053c226804901661ffa488c06b0e2e1c4c09086010c0609c43888715139e273438389110d361e7438d879121de1ffc589c245089a18ea586c2e70dbd244614d8295106a03644c7406b84861c5c38981210c02180c38885a106b20d344888b0d110e01ac0b34b0d84e21c4438a89cf0e26274438385a706b20d4c3e6829b21e524463888715139e1c4c4e885a70b42193c25589c68f9b0bb42a4869b0dbe1e6c14cc7ab0f51090e38b87130242180430182710e221c544e789cd13a21c1c2d08359069a2c4c488829904862c3405e90a921ea1a6c3cd879d0e321c6c3d487910c76162c22686df0ffe0bb403187cca1eb2c3405e87110e2a273c2d3835906a61384879c103106942a658680bd0e261c4438a89cf13a20d4c1a6865104fa263a586c7110e2a273c58989110532118c389827113a21c1c8548b0ca1df16ac1ac835700c602ca854c64f09b2150434d849521521e6a586cb130e2e)) (q (ReplayFast.packedGroup 6 0x1c542d585a7005e0ec42e98054819f2ab41ca8bb480ab169c2d5802f0762023c38b87150e2216841ac835712a21f6450b8a1b1416129c05b805517da19444cb80e101d220fc0678923019a201c05990410161033e01789510b4e16ac1d887110e2a286c02a8bed0ca2265c38b871306ae0d4c0e480d1019e180a02ac5a1005e169c388808f0b560ec44a88a0b094e02dc38a8a1b0fb21c5c389835706a61ddc0e4801500aa033c300860321de03441068807132e10143288acf01422bdc06dc03f0019033e388808f0b4e16ac01783b114161c5450d85990bba17842198a07019e265c328903e819f065c3888717142e02f438985ab0b42039c0cf889d0c1225240c4854905da101411f804903e241fc26940558e2a1c4450d87770e2e1c4c1a68345155a194434789971562067c32489490c061a142f185df035e2a441698967039a276a017c7170e2a1c442d585a70b320d641ab835d002e01541db837906f60fb420084a1016600bc50d881701b6033c54c82e71552177420484350c4d0b9e38a87110b561664305856708662902067c7150e2216842cc8399005a2b1c5e08bbd109202840678ae5001a00ec2978b4b0a0e298206dc3570e2a1c4438b8a670b56169c1db8a1b06b202cc40b8245031a112405e87070b4216645e28aa517c22b2431d8397014200b43c7879315de212438c871d019e038406d87390f0a00344da88b700760b9c2a4814b0a5e164427f8a608ef316fc81d402f802e0d742d585a700aa0edc1bc83ed0b3200bc220c43508661774204c7170e2208c4314402f8e2e1c4401783bd8bba189a017c0550b56169c1db801706ba0dec1ab835906f2100405983bd07da1c5c38a87130e220d4c01781c9088a203c50b8807031a0914204861112ce06bc3bc840b17961944347899708822f323bcc7170e2a1c4c3888bdb0ca21a3c4cb8bdd0883067c3bc868488131c4438b8a1708821c1c5f88bc717b218dc328869108121e4c4cb871d01ce1e1444e85490b21203e38b87110b76205440783990ace2aa2407c7170e222f2c54c8651005a26cc07088468acf0e642058a9c888b2f145eb840b17d50ef638b8711140e28fc40685bb154a2fb40168651108603844d0402f8b56169c1db87110eee2f145528bd717d6102c503892f005e203202ac7170e2a174c00b835d011e1c5c38a87130e2216ac2d385a10b32015452590b50942019430090e50bbe1784219852d148229841de8bbd17be2f4c5ec850908262d345748337816a437202ac5b9011e1c5c38887070b56169c1ac835706a6015419b8065080242d40598a49148a203c22682450c761e4438d879d0ace211414d8444908b1c1c2d3859921fd159e38885a706a61384222d08510890f7e32882951446162434d43378b720d941ae87170e2a1c4c2d585a10b320d5c1a683db0c1243f430090e521ae12842ef85e108661754296844507be1c643c783370ace1a560d282108acf151405e87110e0e169c2cc804907c61dbc38e873b0f5e288c26984c71352039c45544d385da053a19bc5ab0b3210cc38b87110e0e0cdc5388a7314ee18ec2058a3e80ab023c34a85b9002e0d941ae87170e2a1c4c38887070b56169c2d0859906b20d5c1a288a9216a128403286090c02439486b85450bbe178421985d50a5a11141ef87190f021e3c26980b300aa01241f1876f001a1c7405a80d50f5e05fc51189af11a2061c4df44d389a61c5c3888707134e159c2c8818d066e18ec40a49a7947220340c689be87bf11142a287110e0e1db43d48a23134e0f8c1ef8049077a426c4d044458e2e1c44222843f147d269e38b871114ba26bc222909b00920f8a454c4b306ba02f438b87130e221c1c2d585a10b320d641ab8a4921fa0fb420080b3101e063422682450c761e3c3c987190e3a1ce43c289bf148e269c296852f0bbe1b3c084812311521524176814a934f02dc24146958b721c5c38a87130e221c1c2d385b10baa180430190b521de2924407844d048a18ec3c787910e321c6c3d4879d0d2a288452246958e221c1c2d3859906a629e4262865d0cfe424c03589a70522194434a4a798e221c1c1a9847b148e424c29e89a7144719445864a218e221c1c1a984d32126269c32882950d3526fe29e90d092a328844df8ba907322ec2047c08f0c9e2cea492c39306d5241611287e193be06da3bcc5b10c051dde38b87110eee16ec82947778e2e1c445118a1681a30d5c1a990ba819b16f4492408f811e033406844978b22029c4de8784825304a43bf44938b220376399879f0f050346388871510921c5c53385ab0b4e0d641ab83b11436112406880b3102e00b450f89be81a31c5438887e121f601241fa800f01ba016c00680d1136a195459d40dd8e221c5442484db0926150424480bd0e0e16842cc88b701da0bb405a80b7023642b42978a550abe2982066c4930e2a1c443f0808f21f6150405e85ab0b420d6424b88b705da1ddc32a89b5019a03740068951120a1de4202805d00ae42cc019811e937b1c7439449518e221c5438b8a670e0e16ac2d385a10b320ec450d84d708921de42028049006642b421a856d14811de638a87110b4e16ac1d88a1b00861de45a48b4b072a2a2a3bbc08f0eed1de608487150e220d641e6803f14c2047c08689048eef1c5438885ab0b4e2ed45e583b1155a) (ReplayFast.packedGroup 6 0x5ca394c03521d91c8e244836e82e720544e84149831a01fc2b680a70e461ca43db87950e821cec0b9832b029122662de81c9127921ae02b87130e2216ac2d3835706a607241db893d0ef31de450e44d383120bb426946638e261c4438a8a6b0b4e16641a9834509920a3452b806b0cc62cfa424c2250139134e2a490f109a5211e01a883e902b289459f480f816a41da0e6c18b0536138407c81cd0d351cf63c4873c8acf159c4598899022221aa2b3c56711d204344f948078e2e1c4c30047df8bc61eae1af85b68ebb1d743d582bf05822dca3d5cb8d05762e8a3d4c11116ad1db6389871100c91d2638987110b421664299852f0bbe192c36747218e421d223aecb4516ae0af45a347598e2e1c4c3014751923618ea38cc0570e2a1c444fd85bd123d159e087810b1201035e16081d280cb177c36940578ace015c56787510e221c5c2d5835706b2015c05988150ace16841a68065116a05940b387df0b4e2ab40508af70076035c423802d142e1c6400b84050762178421383d90232025a38cc7110e2e0d6402b85a1069a019445a81650076414438c40d780ae1c4438b8065116a41441a685a106b2059c3ef80d68ea31c4438b85ab06ae0d6402b80b3102a159c2d0834d00ca22d40b2905102ce1f7c5568acf01422bdc3a8803b126e00ac42380d781ae00322b3c34d00ae16841ac87110e2e019445a81670e2629a438a8a670c9e19442b347518e221c5c2d5835706b2015c0598815052a0d342d08065116a059c0b290510e2629a43ef871514ce1d444d98651155a2b3c0508af70076003400a89ca8ea3435c84d4739851a06d238dc2110c051c663ef800c8d2f0d341ab8211052b1c5c389860880cb1c4c388871714d2152414a871900ca1c1c38a8a670f52288c4a289b28bb701140064397807a0032032c2950e321ce438987110e2e29a42a4818900ae1c5453385ab06b20d5c05988150e3629243ac865113661a5c269804b129e067c0328a170bb603843a8406580ae1c4438b85ab06ae0d6405988150e2629a42a48189052a1c6439c869709a60134032871b1492169c1cb908e8d2f1c5c388871b149216ac1ab835900ae02cc40a876d0e721c4c53485490b4e168405e869709620d941b88065009a111c1f147598e2e1c4414a87190f521c4c53482ed0a921c1c36f46978e221c5c1ac83530b4e02f40838847017e26cc2d5835700ae02cc40a8a170bb61a5c0cf804b129d1d4638887170b560d5c1ac8057016620542d38353020e2a1401688468e371c4438b87a90e2629a417685490e2a299c383864f0dbd1a5e38887170b560d5c1ac8057016620543898a6905da15240c485a706a6053c54080bd005a041c42343978e221c5c2d5835706b2015c0598815052a1c643d4871314d2152438a8a670e0e175455f804b129e067c51189b2852b1c4c388871714d20bb40c480570e2a299c2d585a70b420d641ab8731052a26cc1cb884709c20a6c07d80f9017a03040598a49102a00ac0168937142e1a5c0cb819f129e012c258823d06ca0dc4032844721451a5e1a9834d05050a5638887150e2e299c3988295072e211a14ac2950312138405f80f880af1c4c388871714d21c545338057109113fe0c58549017e134a173c7130e2e0b9a139cb4f0d1e2d5211fc7511621015e02b880706a60d3413d8237841a06a206ac18b21f1015e388871706a6424c1a6827b034a09cc3898a69046e015c524854109fd015e38987110e2e29a44a782eb017a201c1cb8847031601243ef80d501ce003445a88a300ae15240a78371102a1ce450b823d0f5608fa11bc7110e2e253c3898a690fbe1c5453385ab0b4e16841a98345077208dc50b864f12a229241c6838b094e203c260828c846f1c4c388871714d2253c175875912061c545338397108e0a6c270818b0fbe1c1c2d585a706a60d141dc8a1712a20e2c40781af130e0c3c11b833b0eba1c6c3ce869711531974146480f8e261c4438b8a6905d61d64481871514ce0e5c423829b09c2062c383806b036e0c344078815047a00b419d80fb0eba205e3cf8732901f16ac1ac8357011a02c2403c7110e2e0e5c4238011001e004c38987110e2e29a438a8a670b4e16841a9834d100d1d661a98345101e0a3440b87110e2e0e5c42387df0b56169c2cc8359068a060c0bf883f115241143ac864920860ec450b8a1f12a1033e0678bca91531c4438b87df102e0d142cc835902fe20fc1cb884701721d6241fc00f016a0032407c8170e221c5c1cb88470fbe1c5441f86850c921d64007800d016a203a3acc7130e221c5c534871514ce169c2d08353069a09f42558758907f01ac40b87110e2a1c5c533871314d21f7c1a9834d107e0034008800f04f221264e089b2908b1d7419d483f8e221c5438b8a670b4e16641ac8345167e198c52984c9017205fa40bc359006643aa407c59906b20d140bf480789620a0c3acca49139a26ca0c0c7170e2216ac0c0862c8e4b062c07e80ab0e3b1ccc3cf87268acf292407389b289ff02f438887150e2e299c1cb8847053613840c580490e2629a459d80f90c9e19443988a4913661c64073873909a622d2204c7b70eb10e5e1ab8353069a0d1484c42e780b60164304423f8e2e1c4422581890e4a169c1a980ab005a421442341cd8f4603a63c4873480ab08ec31d402f8e2e))) (q (q (ReplayFast.packedGroup 6 0x3c44341cd819618e426c83a5013e169c2d08353069a0a44253827b03990a46389871110961c4438985ab06ae0d640658639016220642cc83450306241c03e807f131a290c1c38291102a2a244e8802b035e24f20e6c7110e2626dc425809f019618e426c83a5018602f42dc871514d61c1c52686530399030e389871106b2169c2d08353069a0a0c0838937096226dc4258b110186293226cc7130e220d642d383530d2e13623b5cbed16ca1c4c3888353069a09ec5cc826b136d1d0602080430e5b084420286088d2f027c38987110e2a29ac02b83590b560d5c1a980b103921d0231cc63900ae1c4c388871514d628742dd84dd154918e63898711143a0d642d585a706ae0d4c0588819005a1366082884a81ef2bdc577868f15f5027e07b87110e2616ac1ab8359016220640c6809f017a032c1bf85a70b320d4c1a281050306212c483802d143a12dc1c38a4300fe2b6225bc7130e221c5453584e10536295c2b58b3b01f21cbc3db877d096e1a3c0d28b3481ef1c4c388871514d60d642d38353020a212c270829b01ed0a4632488a28293129c2458a4c81ef015c38887130b560d5c1ac80b1103209140c6809f017a0d1407b80fd0e6a1e243cb81490b72289c4d4860b052208cc14ac5e320bd0a463058a830e221c4c2d5835706b202c440c8599131a240c10c8439152217bc82c414980ae1c4438985ab06ae0d6405888b2813f1c4c38883590b560d5c04f80cf8162206204fc0cb0e261c4438a8a6b0b4e16841a9834d019e01240088149143a027c5888181074a12c411fca4d03bb194c13e89b683032c4438987110e2a29ac2d385a106a60d3411f827d136e194c52684ab019b1924821409f8e261c440248149143a0d641a985a7020e212c04f80cb0e2a29ac02b85a1138222e40608a4d09620e944d980cc82931c44389835906a6169c083884b0e2a29ac02b802d0e5a2ab448f8a84819f1c44389835906a6169c083884b032e015c2d0834d02ce033c45c80c1017e29344db84b10292012c02689531452067c1b8893d16d21de20a4c3650e261c4438a8a6b00ae0d4c1a28a810e5a00ac50e893d06e22b0414a40cb8e261c441ac85ab0b4e0d5c1a980b11032032c0a481071096033c3b5899682931c4438985ab06ae0d6405888190e2e1c544a4886b029206042e941498e2e1c4438985ab06ae0d640588819129221ac38a85d50b3210ec48181af0292046c344817282930d5c1a287110e2616ac1ac80b11032166421d8903046605243f18717001a07640ee860283031c5c38887130b560d5c1ac80b11032252443587150baa16e40658057089a091453587070b4e16643058181101618e40d7879313a21e5414886970f4242d452684d90d3219742668a24929316ac2d3876b8ed606941db476b81961c4438985ab06ae0d6405888190e2a29ac02b8a1d0b7613745778aa501422b22311c7170e2a169c1d88a1d0ba625420a4c7110e2616ac1ab8359016220640a48017002a287c435414981961c4438985ab06ae0d6405888190b4e16841a9834d020e059c42588b9139600644cb80cf95762a140508ad481971c4c38883590b320d140658183120d032e06585ab06ae0d6405887130e221f8c2d385a106a6033c00781490072188c00683b1016e287408284a712a203d40d289448293033c05e87130e22032c45c804900ae16ac1ab83590162206422682450e2e16842cc8435148601fc0a48ae9021204340858a6313fa14cc572840b0d96189c579462387de00e403740cf8e261c4406588b9009216ac1ab83590162206438a8a6b00ae169c2cc8353020e212c06789cb06ca1cb450e876b005624f44d98ad5160e01f403f8949131a290c58784350c4641aa3b5c7110e2616ac1ab83590162206406588b91396169c02b871514d601241a9810710960d943968a1d076e033c38b8a8513661752396c4e1089a09140c685bb005a02ac1cf872d0eca1daa4e5c7110e260d641a985a7020e212c2d585a1076212c450e8a4d005a030454240cf8e261c442d585a7002600441d88937019e2872173c3590b320d140c140cb8196015c38987110e2a29ac50e85bb0e2e174c59a40cb8e261c443f185ab0b4e0ec400989cb05ce0034065884b0e221c4c2d5835706b202c440c804900ae0914226871514d613842d383b10026270414d8725005624f42cc89cb01a6046c05b906d0cc61a240d784351205272e2d385ab0762004c58089c18e261c443f183590b4e16841a9834d017a041c0b1884b006a003405c813704fa26fe52680c3136d26ce05e87130e220d4c1a688b9018202fc52689b706e20a0c0cf80769353015c22687130e221c54535884b09c20a6c0c5870701fa1cd43c487970c6d269e078905101e9265e389871106b216841a9834d017a059c1418987917202fc4db494f8182150c06a49498e261c442d585990c16104c21d8a42923f1c4c38885a70b420d94248891e926f1c4c388871514d6169c2d08353069a0a0c258892f936e194c52649238e561e243cb8b12923f12c452649038e261c445218057131a1844481491b9532028456349038e261c445218717131a18b40408af291a31e5c45bc7890e5522d6122844d014d22ce3838b13103122ae3c88b1291471c54388868282e71c4c3888353068a05ca3a0c819019b033449e4173851a) (ReplayFast.packedGroup 6 0x242c2e08962902b0a1413147e3896a11b23dbc7130e2225d44b987a98d5a0f123d1c929125616ec49047a18e2a1c443bb893a8f3b1ba430c47938e2e1c544b8896f0b7625823beca330c1e28b23bcca65126a170450a476b8e2601ac4dc86ad13751d2635986b1013d1d063958a390d5e28da39ac2c103a91cce86c86028e571c4c38889e113d21ab44f346399282183449f411f86ae01e41a28233077616842cc834d05ae14cc31c811f12ba278410c8698823f0eec2d085990a660d6403c811f08221a64470808512bd18e61dd85a10b3214cc1ac8079023e1c4c38886970432104431c897512e625b435787a88e370f6c1e046d18c26184402b469996a2142c5fa469796a20b045fa466380fe020446446398e2e1c4447a88f30c1e231a311c4110781136628583c2896f2584503860f140111e6462880288e70624060829701f90ed6016823d00961c921d9c6150b7a19a21bac3b30b4a0ed211fc4570a9a16ba11dc23b0c6d07762aa86e6839b1c4c15486a482cf06440b3418185da1b7207ac647211903be07a800301dd05ce272857708a216ba094c5dd0c5d046e0c3843f010a041e2c8812902e904160c6804d0a8e053a06ec18905d2012c0a740cf84d609bc70840cb853613842c880dd01f1030e01c83d2813f1c4438985ab06ae0d6406180b310320634065871514d61c1c2d38353020a212c14d84e1144e16e4083879f0f3a1ccc34d809f143a00b454a80fd017a247a04fc5ab0186032c2d383b1013e033c2d5835706b202cc01e85a1044a0264213840521ad041e38887130b560d5c1ac80c3016620640658a270b72015c38388aa8187027c067803d01961c4c388871514d61f8c38383590b56169c1a980c3020e02f400680b7020a212c0c5829b09c2198c32e8173143a0ee42dc811a82e71c4c388871514d6138414d818b00ae1c1c2dd811b8d321e8c3c4873501f1033e06781070186027c01987130e221f8c2d08599069a0d1441f800d016e0b444fe875d0cc6191c36786d10bd614ba083c353069a1c4438985a7019616842588a4d0e2a29ac0ee8b3a8187032c008800f018503de32386ce819f032c38987110e2a29ac02b87170b56169c0678a2901ee0ee43008a1d0bc216ec5eb8bb107ba2b2207bc713019e0d5c38b834d0d2a1822067c5ab06ae032c04f87130e221f8c38b85a70b420d3420285e1019e109c1c583b9034a1c6a067c7110e2616ac31180cb813e01e4389871100ae1c1c1ac85ab0b4e16841ab8353069a032c2dc80df023603dc019803b02ca22e40c480b3103209142268b130f2e1e2439580a9116a013451480cf02e6041c425802d0182287485a8a4c819f1c4438985a1013e046c07b803b069a0d640198165117216ac1ab87150e2e032c01e80b31032015c0c480790e0e16e458987970f121cac45a804b12a60134514800701be169c06785d5216a426c0794173813e046c07b803315762c4438987110b4200ec1a6835902ca22e401e80cb01be1c5453585ab0b4e0d5c1a980b3020e2a1440c884b005600b4026804b127a28745148953216a426c497411b8e261c4438a8a6b06b216ac2d385a106ae0d4c1a680130032005c0b380b30506041c45c8819136e212c05f8b11150a194c0168a4d06ea287207bc7130e221f8c00680cb01be1c4c38887170e2a0d341a280f7016e02d408d866311461a242ea85b10c8e06bc16a89fd03ce1d7207bc1730e261c4438a8a6b06a60d3458880f7047d05ce389871106b2169c2d08353069a02f40678107109603dc52680c1117227040b340f78b4e1684255847908e6228c0b940cf89ba032e59a80cb0e261c4438a8a6b00ae16ac2d385bb076e2872065c0570e261c4438a8a6b019628742dd87e30b4e16843b580f700320dec00680cf101e25a2067c0570e261c4438a8a6b143a16ec04f87e306a60d341a280cf03020b542f682250b6e430c0db4181819e2d3c07b8b99013e1c4c38889fd057e2fbc2f68149844a079a067cb4f17321c4c388834d068a0522065c09f0e261c443f1834d068a032c00c80cf001a00ec01e803f05a227f43ae87490ed9033e38987110fc60d642d385a106a60d3400380cf101e02e4081818104fa12ac4df884a819f001c1a9809f06fe1c4c38883590b4e16641a68345039a02f40bf8105120e212c0c384b7070e2c64591809d044a0b440678b1e839b1c4c38883590b4e16841a9834d020e06040b1827d130e212a07bcb99013e1c4c388834d068a00ec01e80f682932e0416880ce81ef0b445a78b81019f0aec4fe40cb8e261c4438a8a6b00ae0d5c1a981c9127a16f43b5409f8e261c4438a8a6b00ae0d5c1a980cb013e073406780df11322bba06fc7170e2a4172067c1cd01961c4c388871514d60d642d583570292033407b80cf039a29bc02b87070b7218e406f84d90092248c45a40df8912027c0e68ae115ee24dc389871101be2a0c425802d06d918e60e68af7013e1c4c388871514d60d4c1a68a4d0ca609ec4db4149839a2b8457b87130e22169c2d0814915d513663898711039a2bdc04f893705ce241c3f183590b4e16841a984d9001a02dc4a28105094e269a26cc1cd1572027c389871106b216ac2d0834d09b2059456d88b9021a01345318a29079a101226cc7170e2616ac2d08357069a1d020e6c3590b4e0d4c08281cc8523)) (q (ReplayFast.packedGroup 6 0x41143ee4909920a1df4405808f008a0d842cc85ab120710ec497477d9212202c3be85a10b3214b42d384c5120524be1ea88b98e2e1c542d585a707da27fa3bec5a10b3214b42d384c517e624d4579408f8e2a1c4c388877d011e22e42f6864b17221b3c158892f126f2054342492f90161df404788b90e2217b4389864b0d9a14945c885ab0b3210cc2d38bcd120a2b9426688869173178c405877d179e023c1b187150e2216ac2cc897308762b9449b864917221a141428953008a24bc45c495392a62ef249bc77d12e62b942cc85ab101610ec5e38bcf011e0d8c5e285a7179a1ba482f8b5f126e20fc02283d507b20fb427c83af0eee06e435c819912eb0ac40f481e4926f2f1438a871114821a3c5e5408f8bc61c5438885a70b32023c4a4808f0efa25d457285990b56202c21d8bc11722169c5e684c5110e0d8402283d909f221ac23648878e261c445de883f00d60a1413182b1110e1b4a047c77d12ea2b942cc85ab101610ec5e08b910e2a1c442d08bcf011e261c1b0804507b213e4298846d08d612cc34482851796097c247826b126d261e5de883f113314141e2408f8efa2f044058bc7179e25d457285990b5610ec5e686e9013e22641b0804507aa0f641f684f91752023c23549758bc625ce3be893d050a2e444638148811f12340478b0691332f3c5e087110b4216645de852d107e141451c477d8bc61df2424c03d10911df63be889912bb19244ae497180422b624aec3630b6d254e41f82630e920f120a4c03d029122663be87150e22169c2cc88991293191c81e48998efa1c5438885a70b32226448ac5b1207922662d38599098e2cd43be89491016245444c8b43008a1df438a87110d0616d42cc85ab101610ec1ea8689050a169c59182630562079c0d7890b07da0eba44cc7110e2a1a242cc85ab08761684296896511320ac43958b429293202c4a48915807a089449e81e705622266142826316451df638987110efa17bc4a988990c96245244cc9530efa17bc0228899069a0d144ae82d503ce0894484495390161df402285ef06c2254c1ec84f9120a25244b8841315d61f8c57d497192a624142cc85a7098a25c44a04953901616642d5895292df098c5cf477d9132202c38987110b56169c2cc8433127e1df44828965121217b432586cd09f225bc266897186a60d14146806a9213008457e477d927e22642d5880b0b3210cc38987110b4e13144828965121217b43be82cf0da613e44ef806b12df0f145ee477d901624fc48289650efa2f9c5ee8b5512db141c1e2477d913216ac4058599086624fc482896512121c442f687130b4214bc36982b10b4e131403582850efa12d44b0c263172d1df638b871320e21df2493c5990b4214bc2d384c506a60d14146886b00d628ac5f38bdd0a0e2d52484c5a70b32131438b871517f62fbc484806b145e1df451685bd035e249a443c4f9078901ae03587150e22221a44cc80b0b5616641a683450d5622641b1893f12c201142f7895d05aa079c112843b07aa0fb42d385ab075e2cd44b6841315b125b64b586e9167d25ae38a871100ae29042dd8a0692c324fc2d5880b0b3210cc482896512c20084577496192c21c5438885ab0b4e015c52085bb076e281a4b4c5e3040207924b2c83f08162ba24aec5ef008a0d8c40585ab0b3224bc4a9c905087524fe40589051291226635585a70b421664262893f113217bc4a9489990d624fc4ae80450b4e1664262880b0b5625940f382250876258438885ab0b4e28cc2098aef113241641d74965808a0d842cc880b0b560ac4482843b07b213e435c89618dd225024aec93f0b4e166426286ab0b42254e296890390d6240a4a0c02115f5240e2d5880b0b3210cc481840b165924fe4058be3121a178c4a0893e92930084579494186a60d14146804506c2202c2d58599127a10ec48f83d8927f2f8c8708bd8927b08940db49138b7e244a49bcb5f101e2c1a3a0c2cf01ef1c4c38880f68e571cac3a487409267015c38b871312651d0638987110e8124ce4f186af147919965bc8b8107262dd2035c7150e221994824806a8ccb197c33289c48f471c543898a190d5a283a335c68f0cd5170638b87a3126617042de8a0092671c5c38a8a3b0b7e280a497c52707b1245629286cc92171e843bb860d1215221e4438a32921b24cc5f948198e2a20623d1c7170e2a1e8a459c7151166244a485c7a10e2a1c4c48586af122a16f44f24909979e24dc5fd483f927624bc5e34819903220fc48685bb121124ee2088413177924de25a8be8926b16642d5807908762fd45e38bd9126610344814933978e12d45f1492f881a2f62496c7150e22015c53085bd1265248e2d085990a6602e4296476b8ed61d24491492b857e24a6374850913e5248e389806b0ed61abc4e449218e2e1c4c02b8a5b0d5e27b248fc4f908d9242e49685bf1409241e38b8711096d240e3898711146228cc3568a2a91eb1ba435c48f38a160f12463c2b104c522e687b8b4a90331c5c38a8818916716f44eb486b965221ac59f477d8e2e1c443be896a915707b40e948998e2a1c4402b8a550b762832443c9c30cc228ba435c4b51661212e10981d48f431ddc38b87150ef21abc48989f50b8227523bcc7170e2a1c4c3bc47778e2a1c4402b87770f4216fc50d483f8b7a16fc4b248199306) (q (ReplayFast.packedGroup 6 0x1ca2583c36321bd2c0617b824706b52bee1c584e509912bbe67084911a892bae2f2822f21112ba634785c895b706ac56cc26504bd2b562778102959f18c42e34ac983d2074a560c40d07812afe1ca8c649577114c1c54ab9838606ca4eac50713a92ac625990c8955b13942bd84c8954b122454cc4f908d52a560089040951711a4544c39109660e32531c01f14c501de03b800100e52a1620f8a4a95070c741194a7985461a9253bc41f074e0e2a539c2850cd11c8e27c8723090927d61c889f48a3729ac242450f8a1e146c2d74a7180260de2537c48314d7000c1be4a698c96121a533c0ad00d929966a8801d1855298e00e8d7a94bb102c1e04a57803e310a52ac1c50365294e00e8d6094a304cc0c881590b5d293614d876294970e841c54a49874a0e2a523c21903a1291620583848e8f1d1c19d4a43874a0e3251fc4e70d4928861e083db14420dda51ec35d0b6d28e60aa801a946f006451ac50714670f0c2358a3187b612241be4a2f8772165c2644a2b850a28a60dc81b4944f0e6c6304a258d1e1962511c68f04da1962510c48908d128760db81b302ee285e14f828c942b141c1e14a0d858e2832507c26d04bd2836166835a941709dc0d64a098d7616da503c55d0602059a502c6f50c4d280e1108a01837e06ca4ffc26504c127f625a8e6a93eb24fc1c549e9837606624f3c285036d27960d989e3837206624eac92713a30f144a0c4b31281273628390790715272e0dc81b2938b00d482a49c3846206ca4e0c26904bd26fe247846893770a144dbc1b71367084c0e849a9850a075410981b6934f1234234499784d6097a4c6c01d18a1261e0cc81d1037225ce10981b292e300d4009835d001925be00e8ca692d30aec4b2c26103a609944b0c1e90359254e245846882370c3c08d494f87220e2a4a4c01906f9250620390c8927f101c1e04935803206b2497c035016a054409c49278a0e11b23e6c6370f3f273c3c143b5831242b20c5c44b0769047e0e5811e8197062c06547958e161f323c5c0bd1411136e26d894e87bf1c341ef4789831241f2332c08f0cc911ce26d847284771c3c11d41818e1606023c2c70d144501563878054805f00bc04f47658e2a434a376c71521391a6e386869a829b06240a6414b8312052a0a7c189029d1bae38486ea831b1c2437640ab831a02aa053c18d014d18ee387863a81fb062c07e40f9831603e207dc18b01f51b7e38586de8dbb1c2c36e46378e1e18da3aac7650ea91cfe3b2873e8ed31e243b447478f121d1a3bac7950ee91dbe3ca876e8ecf1e7c3b345918f1616423c1c7850b211e063c185908eff1e042c847618efe164219dc76106751d7e3af833a92370d748224171830e05c2054c18d015105d60c3817483bb1c4c0ee437b80320dea061c361018522d60c688b492331c3c589491586ba42fa484c4eb2169241622b90c092070a9484948b9802a421a443c6d1123102ce0ca80b28163065405841638322058a1bcc35d06f105860c8816082bf06440af4165832205921eac36107a9060e0c7818282ff063c0bf46458e2e19121bec35d06f9120e1b1848289030d8c240447f86c611fa1bbc35d06ed0e361af838c87170d7c1c5448586c61212243c363090d0f461b083d087b30d841ec410183260402081c19302050f4e1b083d287af0d841eb486b8bc24162354c7150d511c1638887048d4f1c5435346a58e2a1a92351c7150d451a8638a86a082fb063c0be47038e221c0a380c7110e011bfe38886fe8dcf1c4c373480d806e25a208ec55102391f8e02290828efb023c5bc47638676164485887628da70cec3b28762887b02d409d438f86be10c41c74437887a165c21b408f8bc6023c4ae86d2811f1b4c1b1808f0bda0d6632585b6811f023c40587170e261c441ac85ab0b320d5c482843b0efa2b945e38bcf179a1ba450f80b10bc6180482c8401107e246c406477d8fc617bc3be47e3811e1df402286d306c616642d5880b12111df61a98345051a16642d5880b120a10ec2d384cd0efa25940358b3e8efb16642d5843b17e62bcc41f806a8da71c5438885a70b321df44a4877d0bda023c40585ab0b321b4c1b0804512061b4c02283610efa17b4047814910d61b242db46d38efa1b4c4058bcd0bda2e442d38599098a16ac2198905110e2b92369c6d30efa17b41b080450b3216ac40587e3087624bc04747e38da601143be85ed011e24f40a48285056221ac27c896f0fc62582435c36111720f5a369c08f0b4e1664262877d0bda202c38b87150b5616842198905127e2594369852f00820b3c0f385d5035e01ac4a046d390161df42f68905127e25942d5859908661c4c38886d3059e249a3bec08f101616ac2cc886b0efa10ec1b080450bde24ba3bec77d10d62b945e08b91179e202c38a87130b5616842cc8433177a14b4282883f0e5628d451b82b120c22f2a435c86b0e2a1c442d38599122a24d2435c80b011e16ac2cc886b06c201142f78909920a240a435c77d10162f3c5e38bcd0dd2169c2cc84c517821c442d08bbd0a5a14144358a508efb1c5438885a70b3224242d8903d12a624242f7877c92a7166448487150b621c442d3903d120924264848971126b023c40587150e2216ac2d38599069a0d140a482d5098e1a0c2da8a1f126a41642194935844a00f44248099024a) (ReplayFast.packedGroup 6 0x1c4c2d385a1019a191c33f8bad094e2ee45c790c90e0e0f1c06986ad12f611944bc4639976a1a3c5d881a5171e265c5ad409f8366183c38b87130b62180c38a87111316027c481863917691c1e5d685a10b322eac296850501a51a5e34b8be5091a2c4234bc48b09222c2a31cc65112b5183e38987170b6218041ed8055036e11242e0c38d098b0e441b544498cfe277a1efc03f084e1f7404c42eb8ca2255216bcb8d0dd22e2211dc4c921e503463cd80550e261c5c2d8860101a22f644358bb307b606dc0818bf3019a2f8c5f8811f89160dba081c353068a22a2068c9e7077601543cd87170e2a16842cc87e10cba03343238be317ea14b45cd8bf10a0a034c081811f062208ec050846d14b215a422680d10ddd08ee188865d0e2e1c4c4e48a5b0cfe1134527823b0ad21e343da86ee823f1c54388809f14c2194412f41038f3601543f080cd17c6191c5fa85050b420eec2cc852d0e2e1c4c2d886030c021c4408190ef1025040e02a87130e2e16c4300860307761f843cd80cd17c6191c5fa850502062e6c35782628207168406685990c8e14b438990ef1021034e38a87130e2226044be897f01431abc8304061807605fa02ac79b12c602845ec808f17061c5c02a85ab0b3210cc38985a106ae0d341a281a516ce034c41f8af300c22b2c3ee821103da0264301803b0bbe1a6434b853305ae251a030c0a10f36258c069883f15e6015450f81a50b5616642198401002601841be40d38f36028402a81a5143e258c5ec87170b561664219808f0e260d5c1a6810304221004009860106fa16c403080b10bbe034a081c7170e261c6c30440a180aa258c2d5879b0b3210cc0478357069a040c0d282110142047c3be8b5f03da2b1a08fc11f003e2a040f68a8c823f007c548410382061c5c02a85ab0f3616644b184330e260d5c0d28a1f0802004c300837d0b62177c03080b1023e1df45728bcf127608643db411f8b561664219808f0816034e08f801306ba06dc06989c4823f16641a6834516e60b5c3958b8d023e2bf2069c5a70b4216641a9834d068a001c03780d302c602e414684c71145018638b87130802182400985a70b4216641a983450066413404e8061128a42140bf90b9160e12aa081c963177a007c54e40a18e2e1c4431c405592c616ac3cd8599086601545ec8bbd17ae16ac2d38a9d076e0e6448340578b56169c1db40558f3601544a185ab0b32258c21980570002040c579883f0141085e0f689868207015c00389431236040a10ac3db0c11040e3cd803b0b5616644b1843306ae0d14059817f0135034611d89cf0f7102865798beb178e16ac2d38357076e2aa405883790732100440180a11595015e3cd805517d6250c1ae85ab0b32258c21985a706ae0d4c0688af3107e015c0068019076e07242e04057907e023c2d5859908660d341a2805717ea248c169872a81a3250c2d585a701a2004c20083b706f103462d5879b0b32258c219871f0131015e0478b8306ba1c5c38987110bbe180c2db81e90c96191c5f1890d08da074c27c82b100c901564b185ab0f36166421985a700aa0edc483405592c616ac3cd85990866023c1c8894b081601543c98b810f6e25445f740559296102c4a185ab0f3616644b18433011e221c3d481b300aa015c262881880ab023c5c08215042e29d444387150e221c1c2d383530892183c02a8a410f321e3c3c88299215e0f7c4d0802f01a2040c4a6884305d60a6c369481997de0d341a289328f5316ac3cd859912c610cc443894b08160e444a18819073225ac30784c50f522ad2262c7150e2e28ec1ae808f0e26169c2cc85df0c02180c2db84010c96191c84d84c5133a28b4328865f17ed252e1c8894306ba16ac3cd859912c610cc38b8715178a252c3c9896b0c1e28ec4c185df0b6e2f2c323868f1799260e047834d068a2f3c499c2d31265252e3be87170e261b444a585bb00ae26144a88bcf0d5e07524a8c7170e26177c399494b8da21c5c38a8711130618344c549439286169c2d583af0f3616644b1843312a2241a4a1c9630f362ecc5ec8bc717d60e4c4a18b6706d61c5c38983db07ba18241068aca92871e6c5d98bc70726023c4b181970e5a2fc438b87130b4216641b5836d07b61224248848b0c022c3c5f185b10b66177c05b8485108e14ca396c7170e2616ac2d08357069a1cb231cc94b0c72250a4a5c6d10e2e1c444a5860f1299259e2f0803907ea0f524b1cca717d1206640c86d10b81241e38b8711120e1b444b1860d12cd35ee04781d116ea19941b54ca790d6287a64dc1ed03312fa61b0808f0bc221ac2db8be906a60d140db828512a20a34323836b16ea2e3c5dc8c23857a098a5f4c5e10e2e1c4c5f0c3db0c011e6e38b87110f352f4e1ab835303912f060e88b8697531c5c389860906ae0d142f0907507aa07641194b998bc20f525c8c6250e092de615186a682c305840b282f901e12dce2a5853296d300641bc4b65838e06d2570c233049206d256fcadf15c216ba5abc64b0a5202e42424b518d1e17125a7c09d012e2d3612580b29697070c55c81b503560a7418e828c96932b240d44b4787220e325a2c177045a027259fc2990eb52cee14281b49663070c0da4b29803a314a591c01f18452c660e1881503692c4e00f8c9a961b14a405c8a6892c325840e9472986c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1a5c3078bdd0d1e04bc3748bd90bba1cca097c1030e2a1c444fd82bd0c1e2e4a096c36904e5034606885b900aa16ac2d3812d011e178c097875903b242dc1dc837321ad09ce38c8749125904be09685e300aa1c5c389907102061aac491812d0b720154406905105ae04d4097827306d206bc405876b17e62f64330869905cd0da638b87150e260da43a486ad13ee27e42de891c86d31c4c49082e70b7a24c4357891685cf1c543898a5f0d5e27ba139c1030dd22f745aa850b124218341e2412f84e604ba16bc22505cd09ce38881350ace09cc5a9412d971204b45c3412f8e2a1c44530874913f504b638b8711025a1ba45c185dd0c4e101c0818b7d0e2e1c4c5f083c0825b1a3c3348a2b0b91034635587150e221e3406885dd0bc604bc3078b8317120b5c3478a1a81a30efc3c6810300aa1c5c38a87130e2203440968bab17ba2df43478a1914361abc4eb81d708ce1822096c0d1077e1e3438a8711025a2dd45db868f14361ba44058bb2825b03441df878d087a0d7c35581030e2a1c4c38885a10b320d5c1a9834d068a0da45c484710d1e286450d878b0d5e1e8c58189d70a66003c09643698f1a015438b87150e261c441a9834d052a1c7c3478a1914361abc4eb81d70c1209ec1ed89950caa0da238fc7170e260dac1ed83dd0c12080456840d1887a072c1c5840701a204ba23dc7170e26263a238c1030e2e1c4c2d585a1080a1802097c43d077e1e341af86ab02061c5438987110b4216645d58bdd0d1e286450d878b0d5e1e8c58489d70a6604bc423880f0e590efe21e835f0d561c5c389847b071a0efc2ee84710c050efe081878d087a11ec1c6838b080e0efc38a871101a22f745ec868f0dd2286a238c46f08020d5c1a685f7042216dc1bd84710c9911be38b871306ae0d343048b6906f2004c10843bf8d561c5438987110b4216645be8b890d1e286450d87a30d5a0efc296846f07b60dda23dc0550e2e1c4c2f1871f06be1aac08180550e2e1c4c2d085990bc616dc30181d70eda14b423d838c8f1b040c5ed860f170e1e3482590d68f1b178c02a87170e261c7e83887490e261c4438f476d8e261c444e98a130d5e284238fc9db0d5a276221ec08f087a2e1c34bc10317b6183e02a82130c1d10f604781030e2e1c4421e8bdd1712034420383bd20ad10f604786ab0e2a1c4c388834d068a1a3c50c8a1b0d5e0b4c4eb410390d6040c65385e100aa084c38b87130c02180c1ed81e91af5040e43585e100aa084c38b8713087a040c14a860321b22dd2224c68f0ccd040e21e810310d62d6c2f087170e26180c0f49073171d10f602a85e1087a21ac2d585a706ae0d1422482950466109c0d285c187720e2a224c10308921c5c38985e10c0607a430083db06de122c5b19073172d112634b87170e261784301860107ea0f6c02a836104260d5c1a6871f042216dc3b684070b82192c06681e9089206d40dc8b4303321e745b5476da19211ec3f146978e2e1c4c2f0860303d2040c21e86970e3e2d9c8398b9a8e3f01542f0843d06c20d5c1a282950b6e08cc01f8427219211ec1ec46978bc210f438987170c020f6c081811f17c510f638b8711084a189a081c86b02062ed402a8357068a1db43c68425084e08cc0228bf1080e178410987170e2616643ce8bf7019a2f9438f8391071a12cc234846d03061a5c27c85090c062d4c0eb843c8e3f178438b87130e3e18023c6c86b176a023c6538bcb170e2fb41c9871f00aa084c38b871321b218223b6c5e120ea21ac5da805506ae0d143b682331752023c1ed84c48eff07a40cc476d8bc221ac5da803f07aa0f6c3b684c5898a0e2a3b6c86b176a329c5e5892517d91cae4d98b8c8ca717841b085b682072fe42f087170e22194c5c3810317e2189c215842515ee00845e5471f90d6119c5da46538bc2023c3838807078e0e2c1c886528e0f015438b871320e21db2329c055044a21ac5da8ba908cf0f6c1b541038c1621ac5da805506ae0d140e582330206329c5e58bed0726015410987170e2608541b54103807e178421383d9219213e429284b308da2f9202ac0550bc2194a04fc48b06da2a242334055813e01541af81030da3178c2db4653813e1eac02a412d825a431a31cc3dd0781183e30787170e260f0c10ac21503a1183e3a481d4842b07a410a42eb85321dfa081c1b7020601541af809f0b6e177c1758b4287bf0f6c244894885d7279c1758b8918462e7a175c055013e1c5438880cd0d0612cc1758b7d21c22dfa175c09f138e0a141758c2317250bae04f8055138e1c4438a868309660a1406690e118462e5a069ca890b91034638b871307820f141ed87491592182204fc7170e2616c430083db01a2027c36880d307da0f0459640d381a2027c368860f0e2e1c4c2d8860107b6034c1e08baa81a701540d981b9013e183c06887170e2616c430181e90c0216ac2d385a10b320fd41ef8adf04322dd40fd819916b5027e06987130e2e16c404f805501be06cc30181e906ae0d4c0e482951781034e04f8055036606dc38b87130b62180c30087150fc219fc481838d06e2034c4c489590ca625e2069c0d305d625da069c64f0e0d027e02a81b7050a06cc30780d10e2e1c4c2d886030c021c542d385a1013e2ed40698bb70dd218e45dc89890c96129c48189770e0f19544ab40d3976a) (ReplayFast.packedGroup 6 0x12441b647a3838617623d0c195031e1e6e11280948f270b4c098479180320bec2fc81dd06f91e36301860505f61e2e2ac86e68efb114c30f824d0c891de630387778c061db622c86448ed7089c0db475d89c615dc1ad47598a4a0f5a095c3190aea04ac0bf474f8c4e02343144749807e17ac1eb474194f219cc84647338cf229e2376c2ad0dd905362a4829920f61d3c36e814d058207ba396c5790e59018604d80990af60c7c030472d86421a04380472b87da2e6238fc25901651c6e00780ea8e33210407c4717875a176238ac5250c960f5c00384848e2710045384711806e078c18b81e48e0f18f431546998a9a154c242469780ea01bc12880b0893f127c34ac0f301da0a9c84246678c7a1812332c1c70c1f0a240da402f805e2c022e0c02f14a1143e017850e8b7f00bc506423f805e08fa0b9c02f02e516be01788ea8b5700bc865435b805e16ba16dc02f06b50b6615e82c11bd10a0616c833d05b509fe140834704fd07d60fa81e2869b0d3447f45a7821a225a2d0c5ef0b6d166615e826089bb13e4831447b891e11aa238c56f06264332237c6472129119e45088ef02162772222c0b90a5204ca220c84f1182043c45f42cf8bda0b3c0f243698a16264a1abc01903510d4e1e2840720c643221a6c9f1021622c2038c03700e10d16283846a85cf00d40a8807485af003c0a880b501e50a5601f809c84f708640ea425b8086149c1eb42158d5a23a2081c04503c903de02281e681bf00e41f783d481a312d423440a183f200440d4406b850a24f202bc01706f101563748666805f1c5c3898055020600bc1c8805700d62f5c06f85e301422f7c30181d701ee1ddc06887a10d5e244a050c10300d6037c2f1870701422f745c9829516c2015c5eb802f0e2a0d4c1a68bdb04f61a3c13580f72072243a06fc10300d61c5c389821517be177c06f8602842b040c0358b7d00aa084c5c981a5857a075206fc1e9020601ac16b8b7c80d7037c0358b1e811f191c264406b80d6023c203821481bf01ac04790d707b624fa068c3910e2a1c4c3bc85bf0b7624e2047c94f005d01ae02a821300d61df40478951179d023e035860f0ef901ae035869700ae00bc081808f088a102c1cc8aa8811f08540478057005e0e44332871b08dd01ae08185ab0b32110202bc02f07221372017c7170e260d5c1a680d100ae037c047802f0c0618042008694805f015c06887170e2a17540dc810301be015438885b10bba177c0d281af0d0a01ac5ee8bdf17b62d845ec86e9005e2c2411dc26f033501ae068805701be023c2ee823b00d6183c3be840b170501ae38a87110b621c5c06880570baa015406f808f0bba06bc34281030b561664219825b00d608545c4425b8e2a1c4434285a70b32133211dc0d100ae037c04785dd0bbe2e348748214839f14141e1412d83da436a02bc057166903462d585a7025a073c06884070b81034602b812d01a22e04081821517ad073e02b80d1025a2e040818bd7042a040c2038697088904b60e783db0e2a1c5c2ea805501a206bc081871306d62eac5ba89b703d2180c2ef812c839f1c5438b85d501a206940dc87130c1207a416b819916b104b63078bb881a3040c38b87130b5616842f186030c02080420240cd87ba0daa02bc057019a178c08180d101421c1c2dc80f7025a2d0a07bc29517a5033638b871300ae178c83880548143023c06685a10b3214b43a0852e80af0344081805704760b9c0508b7d01ee040c5ef82bd00aa084c38b87130c0607a40e740a181a2015c11d834504b6205417380f70e2e1c5438987110d0a1a2432484b30c0607a4233812d120602848708be4814302843078b7e81431c543898505014227bc32889f084b70d14068805704760b9c07b87170e262e741b4860303d2119c3a4876b04b60284481812c81431c543898711135626b405089ae88cf1cac02a436980aa0a140d7823b01a2015c17380f70eba0d141ab834d025a0da45b789c1162a24bc108875886d311ec238801915b50d16068805704760b9c07b81030b4216644ae852c85cf1c54388834d068a0ac41698647126d08ee1a6834504760b4c1ab8353069a0d141738b708477015c068810306ae0d4c1a6834501ee2e8c5c9860f16e1015e06885b90206015438a87110b5616842cc834d068a16c42ee85df0d0a0a140d782d3047604b429680cd0866015c4858b9b12161e845c182bd116508ee02a821306ae0d4c1a68345171a2e8c5fc81d104be07a4132826b034e2db2068c36901a2119c02a8463044a023c08185ab0b4e166411d44679016034606882e7163d0efe245836c842b015410987170e2608541e040d181a22d0a1b4c0d1077e2fe406883bf17f60da402a82130e2e1c4c3478467171a07442e485c303d206e430483db0782101c34b8bf5036a183453946978e2e1c441de446781a20efc14a8b6f17f61a3c1a9834d174609ec13587150e2e26c438889b5020601542d58599101608945fa84390c1a267a1dfc5b90e2a0d5c1a9834d077e2f9c5f2868f05ce2dfc14a8b6304f62e5c1358aa1039206ec487443d89f20f0a1dfc3690c961c4438985df0d9a13e4825880686e70b3c406436982062cb2173c7130bbe1c5c30181e905af26cc02a412f9676097a068c0d1025e0ac4425805484e717742db412f8206015410987170e26)) (q (ReplayFast.packedGroup 6 0x234e0c7819111f9220e54b818f032226e4469810d11052b2e34781bb0b912b261358ac783da067255ac34306a20a32554c5df0daa1b5c550c5df14112a7636a80650c8e221a548c5dd15212a5e0c78191026a2c5a548c63d0c512a3e32484c1090d2a3621589c495130af44254a51832a063c5284a81848a18da528c009012d1f36122844d0f9929362708a4c8cdb1ba43364901857a074a457c5e100720fd41eb46b1844e06ca10ac2150d621abc4804215842a23820a1c7371336294207cc18f070e109446b85bb17a903a6457844d048a1d8c19d814301d203e2457c245115d29fe12284e105360bb453f88af82de05b419d88b701d222ba53fc2ed0a92113412284e105361d8c2c8816b133622d409f80ca94eb063c470819106260c342b38677137129ce07488b709be2962538c5a9031e0a5c37688bc94d316a41a887bb14c31bac32e86a48ceb16a41a886750d49297e0c78191060a0c2c46a8a4f8cee159a23ac297048200ac19d8475116e293a52dc5a914f119de2d4867714f12966016844b14a303f4527c13f015511d6015824108ea03f2520c18f0322044408786b110d128ee0ca818f0fe609144714a2d831e0644472810d1129169e0c781910b4d22c60ca818f0fe6113422188e30c36236a40ec18f0322064c40e810d104922be45a813f01f10ad60ca81850322064c44888b1115e1fc441088ad056a0ae4385829b048a113436987990c6d23f6457810b11f928ae085854911fd20a60c78191032620a40858820943f0a3c3a3c74702e9286e0c781910d661abc1a648e7831e064435685a78b4e239a06fc3ef0026037c1eb89630b5e0de250cc4b5137d284e85e8391148928464c0835a941b43d486449fb93f637ec2468f3c93f7122c2478df083b322fc0ec40e1854e038456a49f9844a06ca4fbc57b02fd0aa615486a884a3094405949df89de129a4edc3ed07ad22fe1c68451219120b62ee8425008a22fc416862a848f0bfc123821093b3191c2ef86d693af0f5c22783d88f23114c3224229841a262c20086050f22181a10ec229043a0b6a4e4c3ef07a525d60ce897504c11d761d190bc8d33113c32586990c9629a43ae8484938f130486449c58bce0f621bdc35d06f526be395857307ad26861d285d6908b070c2eb483d800601ba41dc2b104c120de109879c90631bc4313482d8bfa078a415c48d08d5209e0ca818f012d207e0ca818f0fdb109c04b4025872a00923f2c26904c11b2e5bb8395151d00964d080250d9606540c987e503221fb44d58b248d972af40078afe88eb205c422427986560cb4062c719029d009655e800f15fe2af44d089b10326063c4138191103e000c0008025026220dc0858b16804b00040018011001e064c0c788270322207c0028025026620f40868b16804b064c0c8881f0b52168c13c80c5107612a423a86cb1056009454346cb8326063c41381950b6e1b2c41881af012a26bc416483186960d0c0db81db05a509e61a8834b032609e441849b580562a1a4d8c023150d26be03e8ad6935b00ac53f49ab81820db24d0c0131579267e1cd8393152d2676152829d0369265e2d882f705f6181a4cac491131d00a6063802906d9263e1cd836c9317004410681ac931304c42a8c55102cd261e2ea82a904f91c7614e81aa899f0a6c27080fb0e3a02a2265c4cf0b2a132a4c2c5810305260e284846a930313ac271838c92ff1a2c34284bd0d5125f62c9859f087125ee105820505b5080e101820905b525e6210842f02e60d6c1d1838c92ef0bec0ee496b80320d7c1f685e116d20df42db86010c0a0e8c1d0855504160d6c37384230d7e0f424b1c03f084e0f520b9c35f070e05cc5b4855306f518b6864862b0c5a1794396495d92162aec322495b8716432427283b892b309343be890b0715255e2f3842b07a924ce0da831d053a00ba0ecc3b90719068e0d181b283af076410d81d7126507ce0f281e703ee07cc11182da83b3070c00081a903b22ae24aac1c3054606d2499c1c303c6079459881a704460a7449940a183f202824a8c77d03f6078a4a7c1fb0c091c460fd81a88143078c0f287110141253627884ed06f5252e17a81e4928b15f44a1c3210e0105ce0b9857706f6138c1ad493b80320df41eb8b6909d615cc2a5845106b524e62f788bf0fc624de1c590c9047f15c411f492388b602ca486c1fb0c0d028600881f90142243449181ac92670bbc16d49318a0a11aa496c1e503c606a40d6891305de24b2491c2ef124524b618b892384920b6a490c55b02cd24762ab8166922706b415281a8921f0e6c1b5490d83f2004405082a50359242e22e8644920f08c40db49039f760e547d648eb8aa60d6a460c1a905ee06aa3bcc5e303ee0d240f28001035a06a417d81c30ef122fe02283d49167113c21c48a985f206b2451c6850d16139c35448978afa1c0a443c57d172121ae1c9836c909f00f411285e9102320440a4484383ce0bc40f14841844e078a11fc4e5047d20fe20883c490171014302467396f219cc2db41238a9a1012039c1b31016079a038c201101a01cc03882f30246003c0b1481987d60e8c1ad4813808a17bc07b88118366202e0f18315053e1ee2403c1e70f72078a401c31f0fc315ec0c143198632060a3eec57f0b0218ba081c5ef02051ee612782f105b51ede28586b88f53) (ReplayFast.packedGroup 6 0x23c43128438829b06540c787f7089a18ec2de814c82d7113402581ef0ea622dc055814f805605360d788bc828f063c3e481950fee166c0c883430bf218742fd88ef00ee1c0c382804d08de2b120a2c195031e2a5c062810b0fee0644387870b0d4e23fc2fc85fb11de01dc0268a6c81bb06540c78a97018a042c3fb859b03220d0c11e8239048a110446486a70be617ec06e861d0e061c140a0c6470da903760ca818f152e031408587f7048a1a9c0c8823d088217f4477804d0bf60d34032821515a620345c582bb174100c60c78a97018a042c1708829030a06441a585a30062161426a84e109be23e446988ed0cea29c42b386d314d21aac3738a1a8063063c54b80c5021620a40c880dd051e0a6c14988d511a6233c33b856701d20d345158065143606043d887a70f6a00c42b488f90cf2296a018c195031e2a5c062810b0fee06143c3844d0dd61a9c32e803081d316a41a585a3039a276437340dd832a063c54b80c502161fdc17088290b5206140c885ad0ebe1b4c3ad833b0ede273c3d9907b14e623b40a0847501d203743b18a2b0a8e150c23388f70bf20dc435383b90b721d4206eca97018a042c0c788bd11da06543fb82e10b5a0d542c181450c6e1a9c2e7864501ba0d3436e82150c36187433188f081bb06540c78a97018a042c3fb8829032217ec2fc844111de012c06e89ab07c5051603c818f152e031408587c90b3606442d683430c1610544788439087617841c388f90ad2159c38187050c8e2a8436a40e9830a0314170875b02821b4c3d9875f139e26f40ca818f152e042c3fb859b03220d0c07480a70b06012c026844108ce17fc2fe834d0d4e1b7454086ab042a182c3814141832a063c54b80c502161fdc1708191088e113423386a70bf217f41a6844100960532074c75f0ec626f40a380a6818b064c41c816f11a61384386814f02820654400818f11c22a5c0c280c513da091422680e902d60c3c18684cf12be220c01581af122d03160c788e10f9e2a5c2cd819106860314189830f0ace257c30e81058e0603d438240c5832620e40b788d309c21c340a780c5028206544008185032216b41aa818b0b7219140a286d3020a1ecc4a3804b159a01dc2fc834d0a921b7a0a2c193107205bc46984e10e1a03140a081951002063c4708a97030a064411e8239128e257c0a285fd0c3a0d344ee85670a921b7c223856f05d5062e38687950d3627c43d285fb0da608f44a3416f829e03140a081951002064c41c8a970b520d440c28a7514f61aa42dc875113da1d9448b802b1555053e0c988390536234c1478883052e245c19a87cf0b520d441a585a30eca1d044f686e7029e0d32062c19310721f3c2d4834b0b4605bc4f886e7018a0a3c14d88830e82234a062c34b0b4605bc4f886e70bbe064c41c87cf0b52031405e80c113d60d6425540c5832a20040628947047a05040c98839152e06140c5858d0b12138406e88d30e7a29d419d418b8696168c0b789f10dce177c0ca8801018a251c0c988390f9e2a5c2d4818f0322062c4e981f10a8e150c23389eb06e20d6425341f1832a20040c98839018a251c38c80dc82df065440080c5128e012c11e81931072152417288d309c20a6c0b780bd04f21e220b7c2e511a6193c4f586511326064c41c829b02de065440080c5128e012c11e8141152e16a41a8834b0b460a0c258819706e207c44e98a730ea50b960ca8801018a251c11e814f13da1c2c0a0819310722a5c2d48351030a1aa453a87650b96245c4e9829714e60cea0b7c195100203144a3823d029e27b40258193107216a41a8819113ba01dc0b788d30eca26b448b416f832a200422380c5128e012c11e8141032620e40c788e1152e16a41a8834b0b46194432784e10536264c4f5816f017a0a0c258819706ca429a0b7c5490e161e240b783b4818b05040ca8801032620e42d48351069605141a68549020a0cd41208245122e27b43b285fd11a6277432884e1009a264c0cf8283017a0312082c145069a15240ca8801031e23842cd85ad029e27b42fe89dd088e013408289bd0ede029c1f0807900fa01fc1dd895f13c2187c21c4105832a20040a2834d029e27b42fe89dd009a05040c9883906a20d2c39d810509fe02f413e8992829f15243858141032a20040c98839031e238454b85a906a206140c88a7f089a234c3548a750b7224643cb8799139e22dc3698aaf051e245c44186ed0cee274c2b384df0ade1e0a0a2c141032a20040c988390bf617fc4f689dd009a151c0a2873b029e02f417280bf13250b961a8834b04f905160ca8801089a09142cd85ad137a1dbc4e788b507c218dc03c84110776182c21c89e082832a5c198833305d20514172814105da251c4c989f10bf627b44568195100211340c988390b5202ac39288b709c21e5c469863b0b720aa2456c1951002064c01188388ea309142268750900b06440ca87f111222a5c11e824510ea17ec353479f889a1e7c48c46a7831e0644456810b11f500c60c78191152e166c1a187010ace16a41a886a71052065431e85cd0b962acc4f7802b00622012559c18f032221bc08588bc955f00ac14b80ab028a1b4a4f7cab3155e1ba455348d3952e234c4f7434d952e063c0c8834c932316a41a8834b0b4602f406080bf04fa12ac4c849b983f6078247ec10b1101))) (q (q (ReplayFast.packedGroup 6 0x230c2fe88d9088e032c07c861d0c890206018818f0322215c29f81950fe601f454b881d0536138438681850102159c2b180e911ae04140a280cb088e113422188d911c6236c2fe85f90efa11042d388c305d21b741888b3e81972a5c018818f0322159c0a2856310ae14fc03e881d09c21c340c2834b0b461e1c3d881810b4e1b9c2ef86d70c96264406541458696168c35586e711cd04160c781950fe606142dc85cf020903a6016844b02861642040c031031e064442b853f0f8a06543f9807d152e207414d84e10e1a061407480810b7203e4082c79f11c503e62cd83430c7a0412040c18f0f8a064442b81950fe616a40c285ad06aa03e44718645028e182c458861d11b61d842c888c30ee6266c39b8081083229641bf814c81f3166c0c283430f9a182c08240e9831e1f1454b8031103a01f42cd83430b0e14042b0855f11b6237c0a2814711c603e438287030cf61a042ef86d501d206da07cc18f0322215c0ca87f3053616a42d6860b01f22a043cb8a73029b0edc46b41478b5a0d5430d8644828b063c2af88df0b0e1f142cd83430b72051431d88e30c7a1c14381867b211905160c785030322215c29f87c50696168c3c7829901bb06042d380a395421b9a03ec031152e16a41a88195031e06140c8819300fa043429f810f0fe6209447280dd0dda1aa43b288d70b72028c4718a3b09be1c3c48c879714e61e1c1478563149e220a06ec031152e01f4086818f021e22ec54b803100fa043c0c9818f021a20940ca87f30056090447287c50b520d440c886a50d52028c06e80ab0096013422088d90bfe17dc2db85a70cde191c10a8b4081bb063c0ca87f306a216a435480a30b72064c412802b04820a5c2d18727116e205c3b3879708e618ec46e88e30b96235c26f839f106a03f2051c44d0896238c2e588d680fb00c454b80a300fa037440e819503221fac4da886c81bb0d442d480310d5216e454b8195031e06440c981110fd2206c4268297048200ac06e88650b9618f442c8aa7028a1d2c0de4145832206540c787e90896064c40d84df0b3616b445b876901520e7403c837f082610ec42e40dd831e064c0c88a970062044440d81950fd200ac120829712321e643a681bc80fb2a5c01880a306a216a435485b900fa1bb406e8195031e064440e87eb10ae224c4448245089a24640168797116e01ec05440dd86a216a401886a90b722a5c0ca818f0322064c08887e91036219442c8245089a246426f802d0f2e22dc3b480a900420e72051c18f032228b4088886680fb16a41a8819100fa1d9444a407d80622a5c2d48351031e0644088876510cd00c654b85a906a206540c8803111221fc403e8241048a21bc35380a30eca234a051c03100fa2a5c0c88891032a1fc412286a701460cd40c9882109c203ec018807d100a0d340c881950fe208f443a8a971122091435385fd1142151422383330672063c43181850e62205c14c87810dba15b406e88a4814b05b424980fa814706440ca87f1048221bc11c887b047a21d40c9882106a216b41aa802d014a028c44d85cf039219141068231156d03a62cd83430c4a026e550870280fb06440ca80310fe2063c431807b00fa0d2c2d1809b0d561b9a04dc1910062064c41081950fe2008c2d4835101d2026c0c8819500621fc40a28193099e2082074c191032a00c43f88145015222dc0c9882101d2133c46940e980fa06440188891031e218c18487c3030a051c0a7833b05be0b7443a88810bea0534074414f832200c43e18a97031e1c2453e8aa10acd051e0c98191006220841478293110a220433b80e881371a94469407d80fa01940a3809b168101f60c8818f0062218c0ca87f10f86166c1a1814f114a05ac03e887b0c4a221c3818647155105ae0188191069a051c0c7858311220b8c38588630612064c4108185143e221433b88d305361d1a0a7c19100620d340a38541114e063c54b854508ce160c44882e30e1605144318309032620840ca87f1030a01fc50f88850cee234c14d875f137a1dd405480a7005a012444d890512120eec1bf841681370d340c781910062218c0ca87f111222a5c2cd83430d560b0435786db01ba159c452870300fe2bd45c2822b0135051e0c8803111220d34171870b028a063c4318309032620840ca87f1152e06140a386af0ace0374452807f0ada287c52688850cee234a06ec6ab0b360d0c0c78191152e0d3401888910d5e159c38087030c161f0c06e8621056a053633785b6828f0644018889105c61c2c0c788630612064c4108a970b520d440c286dd0f4e1ecc3da86d3051e0a6c44288d30cee159c2b78a60828b06440188891031e218c1848193104206543f887c3152e16a40c2858f0b16111c226844308ce1a9c45285fd0be217e41a6887701ba1b743d986d3052e0a3c14d886f110a234c2e6867281bb2a5c2cd818f03220d0c35586af018b159c30d870280632a5c0c780c51052042c06e814500620cb415c8a5f11a613840a3834d145606043d6881701f62a5c062810b031e06543fb882901ba0514018830711920c140a788d4828f2a5c0628829021603740a2803114be234c270818f03220c2c2b3830711920c1446a82b7032a1fdc170859b030a16b40a386a7089a05ac22085ff11de01342a3814d0f2e22dc3b88787014e0f8420780790776) (ReplayFast.packedGroup 6 0x109415cc38b21920f5411f83d8856f35542488dc0856b421427984e907110a5e2ca8530852703ac58280f2850f122c2468d56850711ac13cc36f09f204f61ed83d68193032486d813d03d201d2122c315051909060c3847083b700d42e040df8072037a0ebc1db03ad01c601b8070847b0e8440c407380e606da11cc93b07a902a622780a8814f09140534237853e1c72115c3ed135d08562f2909683e3088c0d941ef902606da0e6c21b140106f62f189b8831b17844ed418b8bca20c20c2c03f0fd9060600782e682df00e44e4416d8bba1c1a0b5c84f120d053e2f58758829b00f43d04147807a1e6a0a2c5eb0e2903162f780c482870c7c4fb4141807e207a082c327130903f627886ec81f70d744a640f989ce1cca07bc4610e3d03a602082ce81bb17bc07b40d586c21682065c1a900020792062c04507ad02ae31e85d4815311441bc40a7889a029c4688a80814b14dc2c985348147153c373409b85ea1b043734081802208da03ecdb71b8a102c6dd403181f60a1c204872e805b4234373402b8b36063c0c88343152e00c4015810f022202042b3807d005a160c2c3856110ba026c43482e30dba1ebc4e780a30e061c142ef8140814706440ca818f0fd2182c30d8a8110c9026e0c78191152e02042b380310056044408787bf15420d2c2d186e680fb0d2c2d186ab0dce2902016c18f03222a5c040856700fa00c4015810f0326044440d84e1032a1fa4386859b030a0d0c04d832b060e2144051802d10d21b743d88787088e1134221885b10ca21742f8861d153a1c0a016c07d0e1a2a5c018802b021e04440c781930322206c270809b065602042b3830510aa0c1c42880a301561d5415b832f032a1fa40c2802d0f06273c054885b018a11042fd80a510c9031602781ee8153063c0c885f901522192051c18f03221efc1a585a30a7a028c43440a9832206540c787e9014b03a40d7884c8137063c0c88a970102159c03e80310056043c0c98111103613840ca87e90f7e1c342cd8343014a1e64054844105be08f4055858b0a7a14ec434885b0bf2219431b860b013502ae3d9818f030a06442c886dd005a21a2054c191032a063c3f4818501521644223844d10b617f443240a9831e064405540a580fa2a5c018802b021e063c0c981910222206c14d81950fd21c340c280a908820294055c53d0a7621a42ff885a814b2a5c0c8818f006200ac088818500fa1c3408781950fd2064c40d829b01521104040856709c21efc2cd8343014a21a42fa85fb10ca1f343058a090e0502a616f823d0da5029603e8a97006200ac087818f03260644088881b053613840ca87e90e1a061417186dd0da61ec4122823d0f0e219422084470bfa216a040c07d152e00c4015810f031e064c0c8811110360a6c27081950fd21c340c286b30ac60c2c04088690a7a0b8c36e87b10f661e1c3698447089a08f442d88650bfa1102040c02b061600c42b186b300fa2a5c087818f03260644088881b053606543f4870d0b5206142d680810a7614e442d885f0bf217fc4328441048a0b7c3a886d30b7216ec3dd8859031a1bac1b8860d0cbe0ebc42e838710c1020654b80310056043c088802d0616158c359807d031e064c0c8881b09c21c341a8818506861d843da86eb0cba1984146885480f7008c07d402d832206540c787e9088e113442d85f910c900ae0188a970102043440e80a9152e00c40168081021a064429d888b0a72223c0ca87eb0056224c03e881d00f60292054c191032a008c3f540a5832a06443f5844d048a0a6c27085a90b4602a439388b7102e1e5c07e8919017a16ec2588371111100b60ca819100622a5c040810d0fd600ac449844d048a159403e881d0536138438681850b22266c01180a5015100ae0ca819100622a5c040810d0fd6159403e881d05361384386859b031e06141a180dd005621b406285910f061e1c4cd87370ede1ec40168871047a02ac44585f90196169c43b86ab0d5a1d8c2b3830f0e06187443c402d81ba06540c887eb103a0a6c270835106960d542fd85a70f0a21f40cf8283017a03f401681c90b9e2222055c19503221fac2d485ad047a013c05583e3005a0d9444485cf0771032e06e81910bfa17e443b86dd0b4d03160188a97010204340c8802b10da06543f5807d103a0a6c386818f088e110c225888b111a22242fe85cf10e2051c11e856706260514065402b952e00c408680dd032a06443f5856500fa207414d84e10e1a166c0c78185068603542238443111622342fc85a700561aac35680c4805704340c881950fd6061440e856501ba0354223888b0bf2169c2fe887700561b743d6881701f503760c8853d0a76169c2fc888a81ab00ac12080a50b22266c05440cb832a06443f581850b16111c44585fd0bf221dc2d386d30f661b72040c07d152e00c440e829b09c216a40ca818f0322168c3f988570a7e020445d802b01ba159c0658145088e113446c88e30bfa17e4220806505d2012c56984db01aa10043ff88dc81bb063c04088bb032a1fcc03e8031152e166c1a180dd088e113445888d911c61c1438185f10bf2050206ec81d031e06543f9802b0482064442b853f0f8a0a6c270870d030a0d2c2d181430f66164428180dc81d316f448c4081831e1f140ca87f3152e06442d68355010228ec11e82390882)) (q (ReplayFast.packedGroup 6 0x3b9473a8e89057e142435b81fb12a21b6430148638916260a3bace810eea3a2204fc9d51d923b14284809e90c3178443085e308323a0a430c4190bc63a043278e8889a71adc1ee84d30229215642a8e590176397c05e848b131e1f3242dc01d1ab1215642a885110b6218442780b51062377a42dc85b10c318ec7678491131e313a42dc73110b5217e3c681ac90bb007462c485b816a378c3318ddf10b31414834485590a2215442bce630bc6214c727485590a2215476985e310a63a0a42ac0b50bc61cc46f1869b10a70af420b4851801603d2427c48d0e5d1dfe3bf81de909b001c4ba483993f206e42dd4837884e2ac48544835858223d2418c48b0e5d137626e83d2905b109c86447c3800e1f0a3f8c7f11d0120a600387eb156a1daa412c0ef15fd20862038836903f007462b481d9cc602d46f1471d8e3a1a0a40dcd59016a353a2c6c431138616343d685cf0715206673080b51bc11e6628487989027000c4b441f783ee282a047c00b0006001c3d88ab906860d540a0808f046520464b48c44900b1ec40e1834b130e06aa3ffc7b115720d0c1aa82328fef2ca46b547f38b3e165c22b853107a51fc60038ec316561faa3f6c34306960b5401547eb844e17a403947bb816a3bc2390c38710911bbe37781750e421eea3f4c48d1419023e21285e7059e43242db84ff0b3616a404747cd984e02d462047c99bba02d472e47c59e3202d472047c389fe4322356c0030d5a1efe59787b0843b0b6c10e82c903bd1ed616181fd03bd1ece0d588c104f91ec655c81c3035624cc0d447af88ae256a017c99d005d1c6634386830e32432218dc31b0e091eb621882310c5a241a3d4c0070f4f05342c347a582121a9a167c5e7059d1e8615d82bf1e511e7e2f583588f37142c3ccc2bf11e91e5e75980b71ba91e5672a80b91d651e3e1368f488f130074626421984321cd23c2c3390f07397c05a8dde8f03373405a8e4c8ef7393c05c8e828c4b0c9431288968eeb141c04f477389820e323b8cd6d0edf007462a4769803a310a3b3cecd016e37723b2c4191dd514d61fd85348ec71d7c68f4761892238123afc3dd0a051d6e15d87e48eb3089c4164755837616ea39fc73f0ef51d4e217842106b51d46261842f21911d3629588ae8e9715ec04b4747898610b486447418a560f5a249c1ed09251cf6003830a8b1b0e3c2188231120e270c2c680608e77380405a8ef68e7311a4259893f2191137e1ec84df07ad1cde1428ad8861705041854733884e050449c4731891a2a2c33b472f800e0a0a393c007071e08c4483843102860272392c58102fd1c7e15f8f8a8e3b1a1c38cc321112d1c561d4870f897a0e32185c963084e0c2a386cdd1016a3942383c2a30d511bb677f80b91f9d1bae74a80b91ca11b7674a80b71ba11b6e73780b91c991b4e05c8ea48d5f3a0c05b8dce8d5b3b2c05b8dda8d4f02f405d469b9b9e02d47274699937627022e2c70f0e1a171234bc40701391a0676780b71bbd19e61c98677891a0db233acecb0172396a32fd04f1d9d18ee32f80b70c7519ce6eb80b71d7d19be6ed80b51cb50e0e1c189268cc7375c05a8e568cc3373405b8e6e8cbf372c08480b90c75193e24583448c77376405a8e588c6f33dc05b8cd88beb15fc0bf45f389163a6a2f8c15f05e60bf40f245c1891a17022e6c48d09163392097c269025e16ea2e5c26b04d2382213cc279105517062458e08866b09b419a45bd8a560f622ddc2690335169e00f8c468b433df478682bb1f69164600f8c488b1f06dc14f81b28b1b09542c2458b8576074a2c4c289036d161e1128811127916160d98583836e0a7c0e4456993ce097a2b3c01f1835031e13680c6804f08ec01380c68acb0e543d44563803e3132080c4e9020115862c9859f0865152600f8c4e8a8b12441b740c98006001c13780c88a83122c2468e308a7f007c62a453d864605fa29dc5930b3a131a29bc2db218a16a4263453588060d6a281c9f506d514060a880ec85c700e4171835b08360f5227fc3d907aa15c42a6853089bf108c171441583220654036434d87260d32110c22103610bde17c82f7082a0d2417c82f7016201b226dc4e30961133e0e282da895f02dc13f411d823a01d2256c507078a0e0c2364493902a26da23ac341069e071439c4473864a1a1220ac07508b601b21f4c31505b50b8e1f482e2856f06dc50b81b2850f0a1c15b42a1854206d4155908485430a848424111862a1052087c33d06920d1c14681c903690436086811110a6043c4674111822223f2086c87d13260434465447180ea01b41fd80b088cf084c4e5819a8897167c4be895a888f1b0c17a86e6888335dc6b984198576105e4d48262882b0c5c0db440f8c56189c11787008813155c34b43f38b26165425843e3a0de01da1f0c01f182d0ed620588f2875f0c8c0c1439f883e18fc316439d83260644075424b849602c21c4c4b907520e32107c1310a65081e107820705b50d361ca8c20867309ac199433585760982199c19b025f06e409743319452066a197c4b907190cb62a5855307ad0cae21290c8862302dc6a74307a1ea0c1a185c93707b10c26292814f0d320f62183cb4706d90bb6257859d09590bae135819a85d30a1412e42e78576413a172c26b1b290b8e1f9835a85c314c401542df84d60b7615f8260859f) (q (ReplayFast.packedGroup 6 0x216642684ad10b1193e39785f30016223432790971d8d1cbe426872f096a254c29f488f896a254c76e485b896a254a397c85b0e5e17cc4478813113522861ec86c50c4d223e00590971ced216e426885b096a1cbc4a9888e90b71cbc2f9800b212e216c73b47ed829a08940a489f903c60b2c0e387b88e5f1fb4397848b08323a22432c6d910c9226e00590971d151fb63f6853f1099223600590971dc52136434888d1cfe21344098e6a8507122c141488d909a21a4446486583d2181a426c869109a39fc15d904f1d712136434884d1d62193c75c484d90d23ae43f6c5f30bd61fb23a0c5eb0e8116f62f585bc903b21442f9477583f603a22f9c5f30eea2074434884f1d791dd6426877510ae21bc749484d909a1dd4427c48d07012136426877510d2178442b8eb0909b213c42682bd0eea000c42b826104ca09a44b08e6c909b213c3ba848d109a226c3ba848d12622194736484d909e1dd4246884d113724c4740484d909a1dd2427c84f0ee922367358b2701892136134884c8f030a2c11681b68eeb1dd42f988530e191c2e384870b0d691dd62f987750bc61a6a3bac5f3111a1a6c3c08775018a02d457f488d911a17cc386488d8be6223434d48959caa02d46ea488d8fda1e0a36fc01f18fd17ce2f98e9f08321b7a431c4f9115d1b7e2f98e8d0dbe178c2f9889511191b7e2f988691d7917ce36f85090be611aa36fc4190dbd1d0e00f8c448dbf14248348863057e3a241318021050a24f46b642998e860a6436f4897883239fa431c86310d23ae2035c06b04c522560038895044a210a44ac109029224f4449c31505a91dd62f18007018a07ec3ba488f966e031473a4381870211a2446c0211ae1222e284850720152226205896c910f1424805486988c621a2442cd5f1107007462341ff8bc607fc16181e4823b22bc1fa820d023a262a058c255016122062bc86fe90f710c41c7890704620e2c272839f0771195e347865690d3023c4348e9310db17842f9872e90d3023c39887a49053117c1dc47a593aa1c32340c63d0bad023e340812f011e1e94340466f803a31d2047c66f011e1b6c405866f189e1a0433a89951d9d1ea61fa86068f330ce47cd46818cde1e6433083390d011e663378799165e03123ccc66f0d5e19bc409863a8ee30c9c382466f8e6221b43b8887b0cde21a42f188290f321ea443ccc59003a35c2414c08f0bc61ea441487f68ee321e419c85ed0f521dc243dc08f10f20ce477148798bc61ea4337887490ef18c430b47ad8c7a1eb2437c5e1109d21b6398866f10d219bc20c8e6506723a22434c7850f0119be337808f06ca202c43380c483ef07dc45c82da90cf166c2d484c903b1216e59e80c48e7b108c8644727988a00746ae466f8cde1cc42f0873d0e4e10646ae801d10b5219659580c490b7000c40887cc90b3000c40dc66312d23a02405c003169519be398866e8fe314bc01547c3838606a23bac34306960b540f2466f8cde065c047877510ca042420c80bb11721f0c062834316660a3459847c3963a21a23bac3650006001c2dc87750bc6073406281fb12ba168c2d6841510151dd63f887c308321dd23e1c98f09161e0a337c08f00062d2c398866e8e4f1f3400e881a8cdf1c9c436866e8e4f182c42c80b50e4e1f0a3f8c7cd13aa31323e1c85b0f86193c20c87f090b7216c3e648599bbe1c5461348418bba07ec42048578a0a20aa402c0030c7a2012418c75f1a1d03162f180c48fff0bdc13e47ed84d621323dfc51507ad1c56245898e85c3122c183409f8922409a047c08f013e0ce476742df857a1f9204fc715021202ec05e800b05c216dc323808f0f7e0b7c04f873d0ee1027e15f809e8f87275476247bf86723b9238ac00b05c216dc32387150e6220c43c147158e2a02f405a86630f06216473147158e2a1cc433188590f051c563988de285c3177c38a85e10bc61efc284841905c23a023dfc9d51d911c562f085df0e62198c35680b510ad1ab66f184d38a0a0b864e890e0818b000c00381fb1259027e28490691d8a2ce42698a14811f027c42887bf021202ec05e808f0d5a39ba047c109000e1fb42f0873d0f86106c21187ff0e2a199404780c50686168c1a582d505c103162f0835b00e60fc410d8223018a0b6c2a781ff0c0d023e084808f083239923ffc98d1ad11fb608480a50ffe21b443387a90fda21da433c1090006219a436cec10c9e3b5a3ffc10900061ffc2f18867850200ac3d8886193aa39b23ffc9d51d811efe04f80030ffe1b6c3df86748fff214404f886710ca02f405d886d10c21cf443280bd00061fa420d8423084a21bc38a86650ffe21e41ad834b163609f40fd81ac90f30fc428a80c48fff000c3ff887490c30d9443280bd05da12344338865017a21bc332885310c21ea443b85a30696166c5958b370a5a09f4282826d134521de00187b110eb310c438c01d1ab52186430886890df001c7388b331dae09b45078261050a0ac415e81b51d0a07040f948679682219a432c86515fe02d458b486d8bc221442f1886110ce214c434c0031d0a1ec4732486780063b6c3d88e7890cb000c33787b10f0121861a185a3069606440c7859b162e0b4c296813490ab09b416e409f90aa218404f8c4f08323a0c3d4801d1acd027e42888550212218404f87c30b72001c20c872f0916) (ReplayFast.packedGroup 6 0x20f641e844510ce22861af8272907b111445084c12192219c0ed859b0b5a10e441e8ab9012221643c9483d888a228426090c910ce0d7c2d481d9107a423423e48a1888a0d7c433908d0d91219e32486470d9120f60ed80190b3616b4583820f0fe210e2222c195031e06443fa8445107a11f401d80b9012e04cc20384f9078a063c0c887f5107a11f401d8445017204c41588195012a084c0ea8b7a907b1114413c64b06c64232222c7f503b60d440ca818f0686111401d80a7012e0d7c203828d101e06d40d081c310ce16a42d184ab104d1fee00f8b2680ff1fec03f8ba4904f0df41ed83c116551fee03f8baf07322a4a3f8c00904e51e4e23e820f0d93166c1a585a306860b4c296802a888b166c1a585a306861b22107c18f03220d2c1a180b9088a1e4a0edc34b06aa08443f881db032a0644003883c83b71fc41aa834b042206540c8820f00de002401a847d0bbe076c2db452f8816104457141db88fa166c2d1864b0a5e076a107c00506aa0d2c1088001041e063c0c88343211a1e4c23e4533800a16da23ec59b0b4614cc23e47f180ba0d2c1aa821108022c92364c2d10fe1017602e83c7832a063c0a387f480bb0d940c78191069616b42d1834300ba101436483c7079600ac3fd813305a11fee2f987fb01722cba3fdc02b06960d0c16846c9832a063c3648007012e1fd656b86cb803a2a1a364c6c900020d541a5805d042206842fe85f70b4616b41b28405032a063c04b83610b360d541a185b7036a06cc1198627114219f438046c98b4616b41b2805d080a0d841a58343001a04841e688fa80d306540c7806888fb00ac1a5834305a511e62d481910b46064c25380ec80ff267c5518395178501a646280690ff602143fa4069832a063c23c405d80ba01a403f83db07ea17dc47c407f86ca07a41ed85ad0b460eec202820d040217dc2fe806900ba23f403f8b5d014e2b0456e40a78b3606540c785ad012a025c118843280ff23f40248195031e11f4364807f0462025203fc60b0b5a0d942d483b10776166c0ca818f086a18ac36585d7104e1f1c3de87d70fa201fc0534827933e0f04576840d17851b2e0d7836b136e1b2a364c3bb0b3616b41aa83430866209c11989e488fb23f42db83bb041e17cc23e8bbf003e2a7a107c59b031e06441a585a30686076c364864b05a6083a364c59b031e06442d1852f0a5a1b2409841db8b52166c0c7834b0b5a0d0c01581db05a123f61af87ab001a17cc23e808f172911f61a5834308f923e61a5834311f20d7c3d5800d0be62f4423ec0b908fa23ee168802a91f32a6c5dd839506d523de25184a506b50aa607d80fd074a0aa446848f1838206d2264c577099123be47581b706460b6a476c01911a21ee40d648eb836a09240db48e789ca40da472c2550165238e17d86e691bf113c3edc4050ab2180a2a3c5470a861f6a443c8df1e1e221c80048df91be40542858f1091bf141c2828f1682430d8409041e7863a0c540f348dd88b6181246dc2fd03bd0fa614e83e891b3087c500416581d603c42ab816491af235c46c85070a123fd246ccffd0a163faa46bcf0d1e0a141478148d591aa3bc477785051dd92356850850b0a123d3a469ca110875234600c81aa83e701142f781f2919f178c48648cb808a17bc0f142978a960a5c25548c995f6132a2fac0950bea02620f3c5e303cd230e2308644849b0c7412682da918310b450248bd8c7a22ee302860103bb0bfc0ee48b78a96138c2b8835a847f42f41be823f0909201e1fe837c8fe7219432d45d3a17a0de427188ea874f0e9c55d85d28f6b04c42ba81388ec30fbc1bc456d89161d82071c42709bd019e03380e31241087601d821c823715b408d42e3806a0b8a384c4510fe509063848240814300f4050479f86c21e7a369c6d31ca50c262f583088e8300f440345bd806a1ed2115c5e104551486021874089bf010c2de41ff808207fa038c3f500e222ba171c2e30a42137a45ac15102610b8e26f851505c5176e1b085da8f4f00f400685b30f4d22c61af9040915b0ce47c94587829a00f42c348a5986600546384807844a05342c48806899f27e40a68781038e133a44dc2b103bd223e112814d007a178c03947ed850a416a050c5ed0fd900de01b80a090db191c42c4869a10a16740b2485986be423240ec0050f61201e4fc82250f02201a402c5eb06c2425a386c5e10615036e1b080da8c9f109c1c5430b807e0c2a2f9c64f100a1c3424688691d2217cc428889a900b2294246888f01a22294447881d100a19e476c4805914a123405e881d111e2164097880510d92166452848d103a223c42c88ad025e202c40e888f1cee39cc25a8894915b034476348a5903a223c3278819096a254c3c14895881611a452283670781223e3278869112a123440e8ebb111e21a440e88a5101639aa453c2fb04f92296434864f025e225244dc0d11d39223e75c8a231d6921be00e8c6090db034473b485990de193c4348895109b007c3e646a799b202d4674464f8d4e193c426411d8006001c08e464f8c9e21b2426c64f095a3a4a353c8691d22193e08484630d4e193a397c5071055193e2f985df0e5e193c42c889a8c9f2134327872f1136229444480071082223a452c0d109163b1244dc84d0c9e12d43978927113505ae0a6816a913739b4446c3391d89)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ba43ec00310e71304241c4870906219e86488bf0ae6152c4c0819283eb178c0fa43e985de0fa241ec573089e064a41dc4f10d4913862bb84e08ee70e943b9482f888a16da1a5c315035a06ac14f834a815302a45254825948629241d2862d8aee1fe2125c13b02660bcc490408d811a092a030c43100c203dc3164823882218e240ec0410e23178c0fd871103ca078c0d6891304921ec240bc3ed1d491fee14d83ed00d11fe600b8379217a113c25b46c587160e3422781728a27144c362819308ba189a3fac0950e8a02723f3c7e707262afa3f3ca271e250c66099831902710b2602081e503c60b2416187e68fe30e4c1cd8cb08fd702bc03747e7843606420b0c16101d91c9619387248fb3095c14f81908ddf0bbc44946138de2179431440858ade021430986ee8faf1694273838d08751f5619e834904651c0619287008a3712741bb87d50b3a164c1c3851b0c921332123c601048e18123eaca6b09011f4e1e987cb80020df2156d05d13420ab451f8a428f8f0edc1bb45478a8e0b3a3e0c2f503211ef612b85cf121513d67f482bd1ee10abe15784f521091ee62a984570325018e22d8062805b00b435f80a28f630bbc18b81908cab098423586550d6d01862188061071d1e4e00c81b3036a23443abc1a9005f0c74017475380820f8a1dec63d07790a6e395818d0536029a0b7d06d095205ba3a2c45511c91b2e22881928d93130c86446ab9d3a39dc1358ee28d0f32441c98c928c4b0afc15d8c8e8c23240c2e9c39907363e9a2dfcea11d6a0e6c62545af85760af478e441f883e064a2d6c40106f916a627c81388b4727ec79c8f57092237da2b6c56d1eea123c6ff459b8b823de2250c4a104d209bc7ed44a19c8e09ac70b434f86920d3c13e40ff854e03fa012c0b7002e1284012455f8ae643222aed0c9117e15cc0c945478012420229bc13305e60b4a29ac3550c4a1a22180c55d0602058a297c50f18da31ec1368c2a8a1f143c64e826f185d143e135826918750eae22783ab06f108fe2f5830a804b120c012823e805f009401744e1804a174a25bc02511ed0936012824c83e700940f944a9804a22da1f4c02507d111f601288ec88f300944694477804a23ba171c02505c51116012881c83ef00940fb4443804a14d220ac0250f610f8e01287ea818b0094062421d804a087201bc025006d0ae601282b8878f00943a94309804a0c22167c025059d081e012820681bf009406f439d804a25e2101c02504050d6e012897a82e700940b941d7804a075a1a8c02512d50d2e01287b8847b009411e4343804a24e20f7c02503dd01ce01280728473009411c42db804a143a168c0250b7d0a6e01285ae832b009486a4193804a0d6a0c8c02505b5062e0128423084a0d6c2aa818a831f00941f6837d06ee00041d283a3074208ac167818d06b6153c0c5c6010c0e094c4854171884e1caa0a6c03f1519018e0318250828300640d48b690bfa175a085c03b02f22d3a060c3ed0e5600041bc40bf8bbe28f203fc3ed0bc2180203dc00308ee0df2034c03f12ad01760f6858a804b009459b402b83da0742012c6cb15ae00941328b2100562c5c02e8260805700ac01286cb15ae2c8405a810b056227fa02ec2bb029a2c72015c34b004a0d4413e40258fea00ac02e8025164a2a1c1b783dd00fe2caa02ec02b164a06440c9848909222092012c02b164a06540c88abd006601a40a08b27004a01bc02e8414804b2c940128a8680d300ac1ce8aff164a12440ca8191029a01a41f1402b832a06443658ad700562af400980330ead00ae3658ad7017e01ec59782d115fe030401584f908ee042c58b818b20c9042e0c7819105350306168817115fd02fe3fa80bf00f62cbc1688aff031e06440c98b2104da05c41a180c11046042c4174343832221f40c5c14d16422c740c582bb162d05c6590826d107502fe1688aff032602fc0b889b11065042e0858b1701720a6e01d813082e30b4457f826d164101ee365807a817f06540c881930ffa1fbc05f87e680f701ec590407f82821fea03dc5a305a216a423184ab15fe123c0ca819304da1ff4419807b163626d411d407b85a22bfc24785a30b52118c255819304da20cc03f81950ffa063c46688d106f603f44d2848f09c20a6c234846b0abe05c43a2881700f50b460c8834b0686064c00b80ef217212242508b2f08d613e401583c705a10e762d481910b46064c077800f094e02dc1ce43558c8e1a1a107c873009a1fe2012c5a90b5a0dfc01241db83da035a012c3b10049062e01d820e814f0fb41bc407f831e064443f88cd02160982034c445107a01a403f80a710ce1fc203fc1db107a166c2d6843500d2111403f847d031601a422286c904831924139418b8b36063c0c885a30012002c1b1852d026501fe2d485ad076e19741a88195031e06441a585a306aa0d0c35582150de2062c002835d00160d8c23c84a900fe14dc2fe87d10f7a1f043e387d30fb21f542a3844309a209020edc83d0b3616b421a8069088a219c3f887930c7a062a034c3550686166c2d6883d08662314119844503b616a455c83b70c8a219c30885b711f21c0c2fb8b6900fe01a45738af10a5e12da308c5ad06aa19142d483b706ba01fc3e887cb0fae01a43088af091f31114433908c918b11140ca818f012e294401d80f508f9) (ReplayFast.packedGroup 6 0xafc15d8f8a870f115c25f84b907ca106c1c388fd06ed115e52584bf09720f9447e85190fa50f46482851907a1030e06180130485096e213825a884b167c2d284ab07420ddc2278a4a881f130c4c943eb87ca127429286cb06f10f961f583e4879b0fc42f089a507aa106c28c43bd8bc2063c1f68905095206341e88001070e029a1d4c5710aee0f42195c51b03250b3e32580be804b192401242b5881e115c21284c5056a2714021832b09660b3c21285e707da0f4215ac2b506550b3e72990a91d5d0ad6167840f08c6115c2b885310b3e1674212838b0752115c20784630ae214c42a585e7084a13fc1e683bd06f903ce33e894281db03cc15a80ec859f010c16744c5881e0cac259846d084a179c27c83d107b61094262440f884a103c1c585e707a20e441ed836b0a19103e22b82cf00861434207832b0ae214c42cf8365084a0e2c27283a987520ee2286c40f0a19146628c88f68a1b115c21285e7102e0f4419585711272152c0c78ea4881f115c21285e707160cac27284c1097e0fc41e8850d081e064a1f8c3f107ce064a207c45d081d147e2d0851f05820af477d451fa13e3bd222bc3a908ad144e4a6850e88af10941c5832b09ca179c2a3851307a2115c1f683b88a2710941c5832b09ca179c28f8512856b0a9c15a43bd80020b3a1d4c4250bce05b41de863d0fde19ec38085470d7618041f383f107160ea40c9467b884a0ef41b0832b0cf609ca3f7c5e711ba0caa172c1bf0382064207cc03f07da1d640c6837d122a12aa028c0f9054620ec1c6404f83da0b92025c04b0fde013c44f404b8096014440443ef8a820fbc80849a985c2348a476c28501a503c6073891c81d703c4075898111d9267e132819a80cf019c09c472d8e5a251486448b5940e04e23e0c04301720c223b0c0430a5604ea0c4c48b0701044e0c3818902250c5e18b87c08ccf00ec04e445f88be02ca316c341133d10262ee866687df124471543cf806a22d2121c361048505be1c5862d0719037e37186028187000c00383ef20da1d8406f80c313020e8421384230812064a06fc0df079e05ba4d2c9d707ae0fc40c949a38852064a4d0c70f0006001c1c586c9047a064c48a83d2865f0e8c197499f84aa17d2387c3a30e1d26164bc8fd70a163f0a4bcc5070a123f323f1c1b70b1e16141a0828c8e97397c05c8ece8e4b0274392862e8a7b088c0c84149803a36ba07fc00721921d2c29e40e18032038407f827509e642f2095c5ef0fc62124095814891ef14340c948b784d60a3a069c68f01a619aa382c7030c8e1c122a7c31f02fd0a3e0dd819a805b153c0164031851e00c212dc0b904b51f5e27887d68d0f0a7445b45d38ba61a1a085c597021522f62ee88bc862723dc49a41f7802a07da0bac31302e9255e15289788e3702d438d403986c200e2499c57f1265253e0078956831f17840c74171807e05c2473c5e3129d23062f288c090fb1144473476180261d8241ec64910f91ee62a6883c8ee313ac3dc44478a9e111a2c0c5810ee107de0e681f684371c4c200820d0102262c3de8ac311ed07d610d81f48163117c058497792b206ca47bc35700320df45b489770c12181c2ee87bc8d0b0d74833453b80060eaa273c003000e027404b88f7130a2d32263c68b0d0a14ec263857b09ce064a47bc00711ee2d3a4cdc00707c5265600382310139261e15d81d48af315dc2bc862e91bb15dc2bc86268adf09b44c341758ade05d2230c46111b9264e25e8192820b15ec46481050d09264648c848f09223eaa3c7c48d01a1033e3c78fbf019e3cb2461c6e30d9d096612c88c2930f09a47ae430f861e37424c2c45b06f11e3e3c7826904d638c23c7c78f1be50b961728d8892f7148c0c9431b8af20c6a4bcc24f217525d62ce85a50809094e129864492d7156c18c496191fe14740c9486585160a240c845258bd614941e8475987da029c275837c80af0fb4395822b00ad138600184e10719196e32d886521b5015e880805708a212da08ec733008a1784482818d04561cac0c787590a9611e201cc0390022047400642cb859606424afc35f011e00324abc1512165096e293804304b60f4c2d8842308361214243831909c6155c0c9495188ae0ec627883b08ff3108c20d8017096e1fe411e837c87570e941d5453d812e14f404c424186c609023f0c3230fc124ee49d8ddf1d561234767493b927637642488ea4929b06ec25049479cea399c1368dcc9277123c2458dd292730f441ea80430a6124de16386ce92670d7c1b0808b08691ed600580090f690c3e134826f1d3502161878084925b06a40d38015069d166e2d38fb88adb15b42cd8f9a9233385470d848b1c1d245e6fb8e4504d63852033c2f900cd243600c8414898f165c2d284c687cb0f940c94575800215cc2ba809c92130f4425490c8920b106c52548f985de044447588f88e37054438d4903807e0c2247fc487090a23f625f849d0325196e247826f0cb523ee1f583e5084608f4387819291f326740c848f788a2117c04b43ab871a0e2c1d584e089930e34264838a875f15fc04983ae883f10b420f48ef8aa6064a046c455011923b62ab84a691a71fb40da4757836a06ac3ab81b291a30d7c83b430180ee181c8678300919b00cc53348c58c960d8c84048b7851a0cf413e48938b4a42920b7d0c91496)) (q (ReplayFast.packedGroup 6 0xc3c23342438bb6090c330ce7b079b085c6774311879a356c1e687d70abe198409783108cc3176c12186cd1b32085c66b43cd90b239cc42c87d708c621e400380b70cc239a42f082b90f56108c32483cd1cee39d44a3838909222894738487990b21f5c2af866b0bb6048414088791c9a0afc13d80831e4d21e67788f290f4209ea42ccb290fae157c42c885d08c604bc31d82bf016e04bc8278dde90b319ac2ed812104860a0442c88791cc20afc7458263050a26dc0f68cfe90f3020c191c9d11c9d020e37482bf04c60a140db821315c21e741918325010623a242cc8591df2085c68448599d1a0aec13d481f83da2402406c28518451f5e3eb8803821a39b23ebc10d1d26043444647b99a3a085c7b3477390a63632394c5eb0c961eaa377c25508e11ac611782e48c4306dc46e81b28afb1d7c67645599cea3a2410b8cfc821b157c08643b38afa188421c410d821a1564358888480ab1a3c3748055076612cc5a38ae88d631ac46b8809b0d9b214c6ae46b19ab61aae19c8d6c8ab3221400e810d0ab2007462c801d0136214c62243319cee3a2c35583308d433b9419c8e788ab3310c19c8c54813707341af85e30d4207ec368895d0c0618142ac809b0ef21b9a352c0110e511a860fd83e3044e1dac3a986ee8c5b1aac199455f8c962162152c2a5132e09f2086c10d082a20f424ccb31038606cc18e8475051a0a7415181a7015607ec119410d904e04321f5c49907d50ea624c83a88a3b0d9436640a387da028a124c2490c59146e35286a08a23203436d4501816a1402262c49911f90f4e48583d2893f17844d244558b2a1f5a228c5710abd10b61f684c4879f02d41e740f185f203c20c5c4551265061e228818a820b200c0824107830e041a1f9c0b90a210ab686488bf087205f62ca81d8821b21e41dd838907e61dcc1568a43074a20945248a77083e10b447e851b02fa14741bb889f050239942ad87b904fe04342e58e7a87e70fcc24f889e8c5f089c358876b0b9e23ba24fc7270a3a127c47686491ae2142c44282bf1ade23d46b5451d9336089c3b5866b0e5a2a4224fc8ed0c9221742858885057e2ca447a881e87e71c9c02080b90cd60e2435283a706c602e4006849f097e1474864857f09020fcc0728132893f127c0c9862f003520d628588348a23258428888fe93a7007463f49d1857a09ea43cc88510a621e224fc363108e02e40c98511093e00044e846a58d4a29e45b2496b94a6312228dc51101720eac28d800112d5127e05c8155093d27460068a390631273e4798e9e855b290c52484bf0872114c156462f806a02e42c981590a220c622bcc5e5071e18bc2bc86f1119110862108a4a9397336c48d8e0e9393000c51949c5891e3fc24dec9d5113d26ee715808f1c4924667c0808f1ee91cfe23d8eb88d9b24644c8848d1fa51546098855121cd14e662b821518a5135e01d852302f204ca24acd1d025a3f2218dc6cd06361b52133c00f0e51052e16b8aa5125d014e0f683dd21c60674029836f06d614e413582670296135c39f84949313262409d49b9891a38e24dac3a5139926c6246848b1c7920362f98e688d870fb429044e18a42137c211823d089e1382100c5eb115e0fd440682010d86181a07cc39115d1015e01f805701f126be6708c9b1c09050e52188250756292421280010026103c1f1814312f90a7e4fc893d007a0a7c0f3828c90e727e4112803d10e5050e4fc893d084223940a18146935b214c73149ab802e28ca4d1c26b0b31264e0978de6929b123c5124271806609c244ac21f14a911962058895070211941e24945891a263a3bfc8f505621dfa4a1c411113125062f187409273103c38c48f7803e3102477c72d0c5123b61b186d091bb06e4476489f9c9a397c19c8e5090e718b42c243718816119a198c2bd05d20cc216dc401220106562608649065e0e3445f90c90a1a0b6c1b8851b032902fe32380be90df21bc6ba41cf839e28c4498481788162262404c35d04e505b60b6894515211fbe25a90e08fa70f741b7472387ba1c8c1e143c7878e0e32377c1bd00021bbc0d64791952203cc0b6477186b61e3449a42298436177411446c58d8a2da239ec3fd06ed11ce432819108e606da336c1b3036a084c142879d128219b238fc00f11610ece0dc81b3036a084c14283b28e0f122406846c7868e0a4a1e3c3c707151a0e363868288cf119c3ce466b8c9221ca209c4b50cd5103622788ee80fb01f4209902d081a405a209c4130822400a380c40b0c7114de29b813a8dff0bbc16946cb8dce18021e3c4b9078d1a2e2be86fe8cfb15dc0c9467b8ee20e2a079c57d01e516865248547880e2262292c48b0cb1143634187070d1513fe5618312898b178430340c188a61174060449d802601d2051c5e100fe06340518604832b11440ca44878bc222ea1e8c41d13450bfe5b48949121a13ac1db40a385fe028a195c3d106550f4e3c880c084b7010c293825b07a50f5e2c9859509550ea624e851903260f5c1d48007090d0f4624c83a306ed0cae262890507a21464211832a898b0e1c2d88a6f093212741c683a10e7a064a1b8c649089e2a3c23f837109c1116e00c881c80bf095422d805f016512a624c85188837106c7b2871f1ded106e254841b05823f02254cefd057a3c5a22bc5b107b10fce1f984808837) (ReplayFast.packedGroup 6 0xd9e3af833910a60c1c28183db06ce35243af81bb13d2171c0f4863115863532328c62d094215f2316c4a10abe39f4218c431116e085c69444a1890618b42af835f0ca2275444f884706721cc44298333060e140c1ed8367094206ec4f485c703d218c45618e4a8ca3120c1af89d5113e211c184462d89060d7c4ea889f108e15e619c812f1c4d157e2af85790672185628183dd182115e66408217180d157e241835f13aa227c42384c08aaf214c61f44c189821cc4262c339187513060978c308907020c73781cb890612640e584c107c60eae00083aa8983072c24184990776223c5218a490aee20940418425884a10e2204c63d0fb61022039c0730cda088c0e381908907131424c851b111e13020e5c4990396020c241808f1d49146e00e84c489e3010426dc0b50d0913160418c4e8983020c6df88b71b8112fe3fa81b28933020c73784bf093213040418339042e3512260c35f108e020c19c812f1c8912fe25f8083190e1264041835f025e00747028d8f002e0cda25fc08306fe24642414499893212e620c889e8933020c74144838906126425c84bf111e020c6b344bf803a020c3af8c0c8973020c25c84bf111e35fa25fc0830cdd12e61af8291097204bc041888f1aa912e600e835f0522020c0978c368933020c643883101063c8c00e8d8f0e3e12160978e048907020c6528f75003a223c6d44481842e347223fcf2b042e3462233c48f1445115628290e28863085c69340978076020c864809702f223221f9c3391fe10f362188578871f0ce48134195931606b40fd8046821b04fc285811481070434324835f0da2020c08684c1107a2c1c41681951cae19ac2318e930ce63a0419a8ec4832b043432487df0106043433580b709820e341c7883d138e19240ca855f0e3a1a7c2e887b3032a020c08684c1071a271c324838f0abe1c742e8883d160e101c44f89cf11e6234c746419581060434260838d071e271c3a88649032a1c7427883cc832b19241af85b709820e340ca81d9130213c4341847e879b143423386a8878f142c1609064871307541e282130d2d0e1e0ad81388117022c03b4343843e09240d9410d81060a7c086432f816e1a1218dc5ed0b0d0976334865104b9091e440868b219108463258b0d0a522d5c2ef84db0dc20c6a072c0b9161a14a45ab813901ca155c26d410d8106091c210832f04220432197c0830862241c46282310e5a04a2086c10d1d32091c08680831d0e3b7c76a8edd18a622dc1218e73057600645838e5c848f020c12387ad021a3a64123810d1d0e209c76e8ee1057a268c58c8e72848f020c386808310f6091c0868e98848f0434123808310f60d7c7618ea90ebe33ec35288471ce60c8e0978ddc848f020c43d810d1d0e106472e410d81060c8c210810d04230e9452183c7098a1cf2086c323021a020c23182111d3a39ec74b86eb1ca23a6c48d8b070c4233bc00c82130056399a108c55f0646020c210832f021a182c1088246866339e40158d00848f396c7308e4f1cc6397c15e8242842302e41f98971160e16c400c87e3021e087c4ac8211048e1e2c30143238abe04341af832306623a7473d8e9f1ca23a6c33681b90386399c1e6823b108e3742198c55f06460e24086808306be0d0c01d80b90a360e1c19881c316622ae440785d5050a084c318845518463b9a22ac4550dd2185222acee5141e378a198c38708aa0cc477344558076115415e866d034a23d40e3821309f206dc1228479851a05dc09d44559cf204bc10b8de30e3e34021c3ce8b1d1a3a2433681b903860bac73243439c9e398c44f832b857a2c62191c55f06463a7474f8e9700aa3a6a191c0830e1a157c086832306560d0c4d686a5070e214c764438790a61d7c68043438646157c42986a086573a3c4298eae8647157c7458e8d1d0a0154744427b93662ae212dc2b1082d0436086855f04b610647498e9d106a3a7a12dce811cf63a2c3cd8e8c84331ba43db410d8e1a020a04dc3dd09b1020e041825b1ab222140418387056a1ca419584551ad6020c1c3809b1ade0d0c20c8d5c81370e1c3948d7081070e1c19583870106043439484550932026a041c55f01060e1c15a825b1cc639441918e5c8107157c1c382b5010639ec74c82191d3d020e2af8455070e0ad4084828101060aec13d88531dc1020e7458e8701063a32233c33f0e05115641e864909820e1c15a810d082a271c1c68719117e11541dc425b870e0ad405c804304b50e1e2338480854b262c1528080821b04343eb832b870e0cac11ec38d2192108c11e43c9825e375a184c5cb0665090e4258620821b043412182b51aca090c00e830886231f946eb4309821a0ad46264243910a090c6b582431651096e293825b062216c415c89d708460f22121c4791ab611e41218481061220f46b74309861219b40dc819b04d635b2184c00300020c246b84481821a359223cc24308f2200c240883d1ced120624089d106863992240c00300020c2473c44798486119c41e84790c5a19b40dc819b04d62744744834383de20841a144798486119c001800106122172233c10d0f110f2618c855b08f2064c25c84808623096c29384830f56121425f83c90cf50b7613482dc84871f5c2af83111cce090c74c430f90761752121c243016e001c74f85e105721eac20386491d3a))) (q (q (ReplayFast.packedGroup 6 0x3eac28e886a88df167c2b080b30131110650e8666884b39f47578c231d1d017e04c805f0365104649d846a86e70d6c30242f3827604cc179811105a50d5609d85ab026509fe1698550847b182c0384201a192042c46440c3884e030c27341ef8b2e05fa038c1ef00e104761ed874880e3399c08084a100e208f408e82010906168c13f841106aa31bc4b68c5b0fa60dcc60043558906007413fc5a3060e35e2100c4a1023a120c0388101084a080400e8c2b18ee14bc63d848f0cb2283c2348a250d1a0a14259835518f9080605f8440823b08f42508071023a39b402282010a29047611e8101094209fc08e8c7284ff007408e8d7c847b09fc250823d0202120c237801d08e911be6bc82e11b0509fe03884a1020208f4212848310e209fc615425792ee095c4ae44419aa2360c6c084671b0910961dd8a43149215dc212423d847a040425080711cda1104021874d0a2908f608084a100e211bc736823d0883110462d841918d5110600e8440847b010c26f84e10a561484061823d11f6092c3f087e288df12841d583bd1cd9040673384a100e20404237447598de0b8463d446f847e0b8c2d183071cd110c61708f5282030404621427f98ee02fc63e852f129a31ea080cdcd00e2128411f82e304fe14ec05f810084ff01c4250823f05c602fc01181019ce239dc73a89471299008e13f891b08420e9452184750992040473a894701662604247883300461ff2063c48f018d01c652b8071081b020c73541ef81061282046c981081901c6733808d08de01c453288550ed2360a038c0711c99023673381ef00e2023444f806b857e01aa171c4831e9d050e399887302860a7a046c4a1011a0b8c24c8f4e85c701c404684a102bf218444f408d83de02344298f22811b128404681ef00e220dc0af417187161c244ad415f9dd210c46f2408d8942023424c81711e9d0236038828103de12840b880a511aa023444f815f13aa37d20afc89f057e215417189d51e42342c09f89871122084c0af81b30692160a171c9b51ea507be7ac80711de212844ea870d1ea9023605d891a80e3399c2508071095207bc241808d111e0b8c4a18c1885c7141400e8d7910563542046cc7f111e02320f7c071094212a40f780131cf2073c24141ef890639e428281ef111e20fc60c41ef803a356c2418041044a27e421088e50a8e0262046c01d1b0d01c626084c500e237d47a787311e6d01c625485ef008207bc15c808d00e2006c28a85db1e6217cc79540718bde0b8c2ce80708a33219425e86888a2b006c4af8e68898b130425484c51cd913c62b9852c898b01041de44c194ae3d042548a5718e20fac53144a99cce39944298e788943295c73543bd877a0634433818e88df274c6c34431884e1fa21ffc8531e3d0fae2f7858687a7000c51a42c3807a089426782c311b604e21d4c59d0b2a14b2196c63919d508ae24483db2201053e25a8707142505161f685e10c96053c0a283a90002165c1f541ff87da1cac0c680a3018214642548377075a1ef43be81b2838f010c0c680a30a2a03041e9825306921b9c21641c586c2211a0acc003000e015c14d413d87da063411585310b3a167c19687c6814313e42f0813c809f028407481ff038a0ffc38781c708421d440c9803b009e376c41c8e850d3207a40f6815919f1013e074848308621d5419c804e88630d7c41c846f0d59071e00e81c687ff26f424141c79a9e1d546b441c583fe005c241835f038a02840ff835f038e227c2788847003a333c10b8d5c838f2754241415987fe056424e40a1814203a40ff8483017e071a050c0bd03fe120c4ea889f09e202821b3c9f9127a1614142821d849e226c13141ff89060874398833903fe377a10ec57903ff0874241835f067200740ff89d5113e211c3288367111e15f20ffc21d090603a41af89d5113e134c42384311d5e25ac0ff8e7c838f04bc0e3421d8906130424189d5113e0d7c42383390c2a32a20ffc5ed0e8107d600b81c5866e26f2074c12f01d201cc5218a49080e12cc1d28a21090503a619c80e91c8e03a403981f5038a3e7a0fac48306be085c4ea855f1a9103a619c80e900e6013c14f81c5003a355a0e2c1c50905013e02784830666275444f85cb0f06085c4b88ce4809f06ec00b848306be0ccc4ea801d113e06644238337009e33520e3c4d3187d03a60978073090603a426281c589e226f2074c0730143028410b83391915028605083391821028624189d5113e1f344b8407381d201cc0fa848306721cc44ea889f014200740e2829f0ca107160ff89f9044a06e40e381c50b7a06640f4821c83ff0d7c4238d4e814318541af80a083eb01cc241830713aa227c041835f0292211c49d414986721562050c847187501ce250862d01d2120c19c80a100e617a43a9862f139a227a039c0e90c5a128424183390142275444f801d0082223c2f181ff03ea36cc6d680731b610286050814888f300ec23c44a18906275444f8339025e0d7c7bc8e27042e211c69442ad8a0a23d2074c48301d20ce43988083011e128414f82ad06be00746ab82910ca3140c1ee8cd4855b120c07483390106023c250835f09820a4430a40e989420a7c241862d0776275444f801d0ea636ac4f482ad03d212cc07490e11b6518b619c8ca88abf211c44f44a1890618b4250855f0ca2) (ReplayFast.packedGroup 6 0x1ed4296859d0a960a84280445781121e0400d8457125e003c0a882d288af0b641ff82d9088f0ce429f418d8ac213c2044c18d07aa0b6401d801b085e211c0078151048a08b4037c2d3079e1ed4044852d0a9a01ba169c2d305de1b1a122c1b70b1e0adc122831f079d10be085852d0b3a05542a582a101de0994199410b8ae6042a208c1b7056e0c7c17942f1836e163c1228478831b006c16c83d5007606344978151022204cc15b82d301120bc44a7418d87fe182c0c643ff86723e1c10b8d3287ab006c16c814986c2211c0a443c9836e131c049845687074084699881f1f0d0bce01d8667012a1d140d942d994ae0ffc7a642ad844a06cc0dc85870b6200f40b589cd0ba206640f481df0562044408b82b702d21c8438c429789c238ca0baca5700e1006e00d894102e9072e01e822502d6133c44a82c30b7a15d4237852c82eb0a7c00d408589da3f0200dc01b010a05d47918f6903961c347c6417582ea006c04281ed89063a520bac085003616340ba870d204905d6042823d07060a5a087ce7d136a3a12042c17500360e0c087889f014a07b404289d51bad02163c0875102fe0a0444f858d025e39ec4bc87810ea21c0c32e8e931d3e0b044f988e10e6a021444c41ed821e0a041c180a50036227c0ba858d048e07b41798dfd1c3238747098e1f05b20ab2179c0e91c0638fc71d8e41057624a20f6c281113e16340f682f3075b27547b342f392f2091c4ea82df9f8e3f2c7e686e9058227ca0f6c58d048e0a0444f873101d207b47c88f9512563e5a0f6c58b03da0b747fa891b1a81043e0878dd1021e373c087801b070605d416f82f31bc624ec49842f3867238f216fc91b1bae013c2d08e4b1592339a087c10f075a39ea087c01b070605d408782df1d263a7c42b8e8e85bf246c7498e9f0b42311c67782f31d2d043e00d8383021e05d413482df0b321cc475742df85be10843a8870f0326246c3c0803b1d92013c52488950cca101c0c883c502b613e409c82b103a607b4680410f821e374400d8383021e05d40748dd6821f006c1c183ad021e0f241c883d50822432420388991d25104625989a71d1d0f5633b8fb487930e341c584b3080e0f2444c89a71f510f264d38fb4821f00ec00d891b021e246c01d801b071610bc264859d130214b41bb849904950eb60978174821f0e94087820087071c3400d41758036163411e8f611e4a214c799401b82ea0e0c0ba8e7f003605d41d683c91c6a214c70843c9879206dc0da821303720f5475e802b08210f562dd8fb687930a141ea83c8882333cc498891b091a3a821eacc231d210f264e08fc0875b3d3478f80711e5a203448343839e8640547c08e2b05be3ee2187c38311e50c262568f968533308c733417582ea295c1848e7a838f39ec2dd8dce82eb05d40e3890682eb295c0ba8ed31d2a0b7c6ec4297a05638dc16f8fc282eb006c52b81eb02ea0c8a103cee108ca3aba0f5c3c91d25071e14283231846169a0c6c3230ac605d644c840b011504f600f8cc281af08c43f1402d8672404200dc02d0036106c06d805f00e2035c70087e51ec9035e00d8e91003600b420d8416803700b406b801b027a295c1ea84748037035c52b830f005a071c06b817501b61e0444a86650322081c00d417581b6017c52b803f123605d481a8fd1103e350a0bac18d07da1cac051829706ee101c31885cf12e6185a06bca57005a0eb406b83d90822260c09e856c81af0eb40168a5700f2111c429813d098a1424160898301ae1ae408a81170d6e26440f581750a860a62262ceff1bd219e477d444789da10a609784191bdd0eb652b802d075a0f64208850906123dac23d8dfc8823264c77943d99c1a04bc7b743ad838e1e043328895032200b452b83ad07b2081c49d8983042e33a2103c5e1115e259c10387a908521b9429843d9803e32b44278c3e875b295c48d8323003e214c2978ac718090c8e00f8c5884ff007c6544279891a09e209ec03f0bc204f20e3c02d01b6017c13f81c706460eb480a8f811e22404c80782c107a3218c47a43ad915e13e428a8ea08647036c00d81c784fe3acc13f803f031a13e40e3427f81b60c8c00d854914ae22bc27c827e864717843268a3c861f38140978f6885e706ec64d41c78e7e3752038c0711e8d04c618785d68117007c629402d81b6017c0458447005a022c52b81c706463f4470c8faf0cf23f62034c03f05e612641ec402d8116036c20887810cca017c0348f471f0a38bc016901d025a34c2034c0db00be1044332878101161784016813107a20eb434e85d903722c4c2628a5680bf00fc215823100be01a2262c5bb033609ac72444479e8e3ef480f8f8505be38ba208c0db0bc21934299427f89ce169a098c01b01b5022e11e827f1236104445784f9019e13141998fb8805b00fc1b085e112ce0fd445782070c0e111c0168157011604c2208c27f123622bc27c84110a9114564158dd489db007c65044e7825e11b425a84e1803e30f2262c46b066615047d343d5825e245c199427f8bc208f430580db00360f441ea81c6821f1f8c087822d012609fa1eac03f075a0fb41bb848909da1c5c0dc83d51d9e08ec4d743d5953206321e8c03f07aa10a41e883e50f7d0f5601f810b07ca0f52260c1b30b0a095404c44ab8b3e1694255449982ee024c15b44759f9e)) (q (ReplayFast.packedGroup 6 0x241c14282991cc9049e035801b000605d452b80b51e9a072c44f406b87d6006c0358087021f17cc73e406b803617cc087806a823304bc6f1410f810e214c747410b896a33fa043c01b00af000c02b406b803617cc0018057021501761188907029a10ac2f38295024e1f742a7401b80d6006c043803d83da3afa015cf6909063e3200dc06b0056006c043889f00ba05ac01e8367052224f43428285021e046487b8fb8823343dc089410fa02a40d48158d470e023ff202ec06b010e00ac44f810f00360294140805d030a09c408c8171031906164e181b9120e0a140c281e721ee3da20f3c2850582326c1318d1e830b3e7464d8d4680bb0a04052805d04e204640c2818d9ed23e3415f850b0f9d0616052817185821f3c429898482333e7420c8fd680bb3b4c02e8f811f320ed47c6405d82323ee402e8d2c8233076c69c83b51a85044e7e883b51f85043e0358e6e810f01ac00d8e6f07d60d841388e83042e33da035c06b023200ac043810f00361c7c0b8803d022505c644f818d13aa3a043dc8143903e33d2089c93d022627e208cc02b00d6021c00d871f021e227c08c82a0821f021c00d871f00d60d94015803f084e20b41c581710e1222540598185013208b44fb40878056043c052806b0036021c0b589070502227c14281e703de221c20d87cf04e23af40a182631ec9050e0a182e31a3507be0f3810f0056021c44f8907050a05ac14080a5003607bc284821d04e21f3c15f85a6843b43dc33041ef821e00ac44f84ad1d91079e043816b0951021e015801b010e089401e8367052206dc0d9811383ce026e01e82250bea1d1447281ef1091021e015810f014a01ac00d8281010e044c443889f08361f3c75e8271043a3dfc04d8d0c843b050c20c8d1a8287207c8718fb68227021c087802b0502029400d8113113e050c10e830f1f21087640b8e808287142416087cf04e2050c0ed84ad1a79050e40b88530901044e035810f0056227c184811308ca10647e64113895a40c2043c02b010d043e06d801b001e00ac1f58087021e036c00783eb022639fc1f587428227085c4298cee821f3a34731810f083622ac69b410f803e328460a86251155021e52b8f2d1dd6106478f406b8056006c10e806b0e1a02940a1888f113e1c7c1408087075a0b044ea88ab1a39021e44f808702263dcc02785b9021d044e412804f190a3e3c45b8f92810f275475190a91306134415f8509022a150c08b856b022612cc864858d00f21a144128091010e095c2c2880113da08d4455870b089a125a0a1c02b00d6006c10e870d113e0abc0a18ff511ae0ab67da82ad009d0abe44f82af13aa3f32157c4191efa3e5c412804e80d700ac00d82af05860b640b5803d0d0a227c0358faf1f52205c7d342e38582098a16cc01b0056087415782d905860b8c44f8e81061e39fa171c89f05c6076c67742e39306122417184ad09b20f6c02e91011a490b8e16088ab19e90b0e00d82c3007a1a1408542c39d1a006c015821d055e0b641618907113e0a1482d808485b30a0405280331236003c006851f11ae1f3a161c89f010a0aec2498d4b1a82222469b42af81b6005c122c5911d410876015801b043a09140af42a193aa3d52122c0db105a005c2598ee921523cfa10ec01b005639e452b8eeb1e6a005c06d81cb9e8224c4244837d07b613620e4c05f01b5042e1918fe880df1b7c7a6402b911e00ac00d803b09b601bc38f810b029207247e187631f5507262418f8d2056207c69c414985c63cc2085c70d00df00ac2cd802b0036072c03782311386163c0dc8149001e05444cf829280df072c0e4802b003600ec26d810b108e003c0a882d900de1e04237410b9d4a3b4c0858d0f1f1a3e643808f80839700ac73741c980560f542cd41499da61e64085c81f0a9234b2015c88f0055022e84282af09d21c62015c01b00561c7c04586611ccd022e015808b00361c7c0858149067206344298d1308aa3e4a0c6cd010ebe3b220a4c71f021639e408cce6d08aa33aa085c03b09b639a47578e7d0076136c15e88ab19e1022e386802a80df211c1b082d9031a01ba015c02b0113169c748402b807600ac1128367072e02243a085890bde24f44fc81cb050a08740e44089853e00ae044801b0056022c3c0810b108e003c0a8836108dd042e00d810b029208c448382f3050a046456c82310b1e0a4c02f852d0b3a152c15080ee82930b0c52b8cfb1d0e207c770408b8056006c045884706c201bc0c68231048901be423836102a2003c01d8b4500de1102015c08900360b640158e6b1d6e270c0dc819b04d60e0a015c1490076006c26d82d90116022452b802b079208c448389c30982101c0dc8285084a10bc67686391d0110be64d8c231a010f2667d82171d0d00ae01d878105b22254332819102a604e4158802b138606e40cd826b0a7d00ae1318285036e084c67d802b1d0d052601d801b05b2022c3c0853702f202240a6870307920a140a48f851846407a0a4c14914ad0b660078151125e0444169408b81121044118808a85873e147a3901f103e34c2045c08b1d6d022601d860b011208941b3839705860b643a085ef0396063426043678b66161a161c089044a00ec16c82c306cd0b6600d80890f4e003c1128410811302243c083d505b2006c22b842f108e003c0a8846f85a6) (q (ReplayFast.packedGroup 6 0x13e016858d009d008e00d8023017e39a2011c02d018616341af80231e563ccc0fa823c804700b4061858d13aa227c01d8107216e008c00b8e68804700b406189d5113e16340838125047a37e463c8f5f1eba15bc2478023144a3d6a061c01b005a0c6c2c6823f06be3c8479b8f511e5e08f400b8337097102967f584831f5501ae203820080af145c1688386809f08f4739402d80360c6c027859b009e00b47378057025e1aba02bc0570576197a02bc12f0c75013e016801b009e002c10a8231056e2bac31e80d6809f013c73d804f1d22013c733802d0be63a3c00d805700d6015c1e98e9280af17cc0ac8e8e809f00b402780a500ae17cc73e80c307a63a02061c12f0d35015e016804f00ae043a052ca571e3d01ae00580f500d6029476f8edd14321f22052c003029e297440c8ee307b604b44df848f0192042a035cec70cc62864762404f805a128409784190f0900b6027859b009e39bc035802c810f1fc4806406b8a92013e0278e910b4e013e052806b113e013c48389c3050a06e4043818505d63e1a043d05b1e3d013e035889f009e141c052808701863e1c834847b142a11ac7b8822b1c01030e28382bb022a28544b6892708d6150c26882bb022e0b9c0ea8bc90235021e2838f47047a3d2483489ab1e69013e027806b113e02947a08f7f0576413c803406b803600ec0438231120e270c2c780ef00d6030a077c2310b1e270c48385df0c8e1e0430986f101dd021e052801b010e040419c8f868203021c20b833307fe0ac4132814b019d021e01d8f47047a136c79a81011e92122c0438f45131e31c2043cf47047a2a64043410180763d1c11e84db1e6a3d2c7a489fd12a5021e3c0803b112a19940c882d1010d03be32087d905a2230a061c09504aa0d5406b85df152218f435e860300c61802052c44714ad026e3718936811b26c44e28e228117007c655406b84622872027c04f0b36013c035802d1cdd021e0a9813880e70664289819c80df10b4129807e809f013c06d801b0bd601bc0398f65042e346c0078e1107ea196c7df407381b60ffc00780cf066501be2d3806b888e013a02fc01f1915013e00d8a571e3e3cb43b283611e3e17ac84b803f0a56137c1b080db00be3d1c11e82711e5a1044049825b027500f600f8c9c8037223c00d804f007a01ac3868e950906023c7f5406b809e3a0c0278ed310a6166a01ec04f003601ac037803c80d7013c00d800700d6021c44f8073011608c448389c3049220243c885848117022c7eb81131f71022e7418ed31d663b3415d83b5209e409a039c04f1cdd01ae027859b0036013c0358ed3016a214c242406b8036042436d804f80d6029449e82850b0e16c4112858f13f21ccc027858d003617cc00180070186227c46b8101024e01cc3a887810176022c1a1817f0136064442481fd02ba077c03a82ef011a03ba039c9f9037208942c685f3000e01cc7d7877f1f6501ce399858d0be601cc15f8fef11ea3fca093c733055a3fd2080cf2b21ee3cfa061c06b014a013c00d85f31d1e02d42f9858d024a20e46e940a5809e01ac00d80c3014a0402092c23d1e7504062f9889f13aa3a8a061c04f00d6163400d85f3016a02940618e8f0be602d47578e7d0be60af426987e51c45030e0808f3a814b1c34035404f80d6006c003853b009e08944fc88730b0a09541278147024a077a027c04f00d6134c061804f003601ac037858d0842000c05287510e1e064c09380bb096e201a093c10900de0632052c247029a029444f82810a12049c7618509057e27cc3748ec6824f0b7c7b340c380d61634061801b00d601bc05a815e820f02d4061c1011ce5013e00d806b00de163429d81070186013c74f40c39f2e030c7e6410785421eec11e8f608187106409787c480df1084213882d01860e2c4d08aac80d7223c035801b0be601e4037812702e23fa47b88ba71f4e13d47ef8505038e227c82d8983022e04541e183c5124e15ac1868543087e041a0e3c5f309ea02d43f28e2082e3006c2f98e7d003605c42f984ad1d4505c600d85f302e2241c747828518463aba0b8c01b0be63a3c00d85f3031a081c15e81710fca374a0c6ce57029b02d40f5412780de006c2f98a571e6901be00d806f024e241c4e18285037205340c68f651f1643dc2dd873a831b01ac0a6812700de006c001818d111628cc0f3900a831b000c44f80b5031a071c0e78fc0838f270c0dc8003039e16ec71a418da01606347db414d824e01bc035801b029a071c0e5898513923d9a0e5c01b038e241c14290f71d19071e44f80b5138606e40e3414d824e01bc035801b029a06144c289c91d2506163f68906829b227c05a814d09da0614749414d938606e44838285184616ec6f1412780de006c093814d03963d940f682bf04c209ac7c341ed9eca04bc39d41cb829a049c035801b0396079e001898309120df41ed84d91d61072e0a6812700d601bc00d800302e2072c0e78fb68397063415e800312621224455837d080233ca0c6c2bd0fca38a20a6c14d024e01ac00d8e81030b000c0e7414d824e01ac0a688531d2605d61da8e98829b049c035806f029a3a4c40b8e98829b006c0a68171816a227a0a6c06b00360af4001814d02e224c424485ac82e3098413488ab0d4d053615e8310824f0c8c75e410789a2041a037c12700de) (ReplayFast.packedGroup 6 0x1d1c5428192829f1d443878421032505362bd90c882970f0c1ef89308293073c6cf40fb81f61aa202bc34700ad039600080e4828f00040ca41438106132209ec083079904be041895e825b223c0424127801e140201ec03d0109009e0138084811f020c047401b80360212038c3fd094a4402012c64901060d8c139802500e1028e1f6863d117a1f2c0514125881a39ba08dc63f0c3e256a08cc01f1999045e00e8cb680ff0074655406f80fe030403741158c7e0eda04dc6f10135044e2f98fa6821f02c4180410b937617cc71040c981924042083c1e9148d040600e8cca81f3084c15b40c385c2366a05fc5df120a030c1de83ed031e00041bc8981017d004e00985ac8137177c04d40ef85ae13bc38d40e9837203e206ecc970be6324206bc01d1b3902160428884819317cc7f24085810a21d2061c3ab077902fe0c38908814b00746da40858d560ce43b74069803a188c659405f803a312a01ec5a70036209c016888f0e8500b64298322804f006c413829f003600b40418e91004e006c01e80b9113e00b40348231120e0adc18f8995080e23cc276403d805a006c041803d00be3d947dd8c930036020c796836303760a3c64d8d1b04e2033a039c5dd101218a4079862a80d305d4276405f805a169a01ec02d003600f4029c0831d2100f60298027005a00f402f8175113d017e01e802d004e2c4c205904709f20bc4109879d0c323db435981d4807b13b4016c29f005a009c00d8083007a02dc05c889f00be39fc0348231120e270c15b81b9063e265420388f30b763832034ce8d076a3a1a02fc03d004e006c05c889f000e020c02f82bb1d7a142c08b81690711017e0168027003602e444f82bb016e118c02f8815120d017e15d805f076a0b743b3403d807a035c01e8053920e08c40b6404f803e2ffa01ec01b010600f473f803d003600b4429808306c6085c0978d3704e238d201ec027005a006c029803d113e01cc15f83b5209e3e8201ec12f06c600f402780691eee381c1388d1119120e54066406986c602141388411042601a468a87011ef5021600f8c2c809f3834138804e807b00ec197803c80a712e4013802d00360d8c04280a500a60af405f82711096104205fc2bd025e0694724821304d60ba40db405382120d8c23181191ffe02f413880531a950296013904709f202940d2821305e1029600d802d06c60464138841104260cc2042c03b005a006c48d832f0822084c09781a51bc501ce19c8fa480d3102c3ce404f9f46345c3808f7c807b04bc1ec85cb1c0e0dc4705402d803600b405b80b9047a227c739816b120e1e8440a402d911e00b4118890702da035a016c0270036020c52b8e731e963d3478f803d005a227a01ec2bd043100b600d8363047a09c40418f4d15121042013c01b104e009c7498027003600f405c889f005a223c2318e81057609841348672805b006c0138083005900f60138e93111e009c74080270036020c0168363009e09c4041803d057a1f9461a801f1c5100f6041803c809f009c00d8083005a050c01ec13d2015009e00d879f009e178401f801b004e02e401e80a4804f009c027801b07d601a401e8e9d1cf6020c015808506c601cc064826f017e0b0445580c304e233ba064c19b037206cc10987351ca1030e00f850e817f37a413882171a0900f60138339009d009e02785e1007e006c01e80b9004e0296052822501ba232c42181e905aa278c0f840a580563a7473d8083017202142d380739f7a106c47a88ab09f222bc68d4027803600f4027802b111e02e405b8083004e3a2c2d7826104d20a5a013c0730172009a039c0b9016e118c21482bd11560984134876707a218da02fc26104d2378a01ec01b0106017c01e8fbe80bf0fac027801b00d2020c039805f1f0d01ce1b18419025e37b410b82711a0d01a62f0852700d1017601f81fe809f00ac00d808314ae399c7a38f4b047a02dc4818f4d009e01741f58f1e80bb1ba415e81a50d6a084c4f3825c809f295c7a4402d94ae3d02015c05d0391009e2318e8d1c9e0b743574023a052409c0699022803700b400d835f01ea006c016823f0046052418d802b0bbe009c2418fd5192e3f4c10b8d1f009e029428183db00e602f436e871e80e73f4c28e8e1504de1fcc86d404f92361c4c29d839115963f3a013c38f1f85008e00d802d06be03d400d802d0046009c027831b01d217cc039871f0cc101ce016801b0046009c02780e90a3a0c1a027c31b047e030c11f804f00d70b847e4404f8be60ce43988e3d0e3e085c69f4027803600b41af80f5009e008c00d802d063603a473d804f005a008c074835f00d63ec4648847f13aa227c4238e0f132209bc013406b809e00b41af81f5009e006c016858d004602fc29d825713aa227c03981e915860f6c200806b078102fe0168023009e03a448d80bf0192085c4e58d21180a06ec11d40c9923600b41d28a4314920eac4da84b3113e1044264809313020ddc48f824a817f085c691404f8046006c016823f009e02fc1f98fa8809f008c00d802d047e0c6c02780c3915a3d9a027c02d0046006c11f804f1f963ea464a8fc90186384c412816f1f8a0e4456540c39f921254247891b08020322027c01b005a08fc4468023803600b41af80f5003600b411f8023086217cc4ea889f009e1c7c10084070659))))) (q (q (q (ReplayFast.packedGroup 6 0x305c0b28287131e35a2061c0830186368202ac0551109032e04281c3019605f202ac0ab010a015400080d301fb07340fd85e303ad034e04280550022041411e81271ac207c41034055820a08f409380850156105412b814901fa05ac225817d038e06b40d581e901a606dc10981d11b22364c6cb80551b31034e04281270156105412b814902fa06e418e80d2838f238c4ab860882fb08240da416b84aa22cc2bb817c829307ec2f1885e81fb021420a825701fa0a24145820905ca0d6c0d5878d05f616c43048255089e22cc1d985770b2a143207ec085036a070447581b704660c940da897f029219c407e838c829323ac0db8233064a25fc2d887d504ae0524344838b098625f445986ca8293095c0db87d504660c9423986890a3216c443e83b904aa167c3654105847a049c04280ab0d8a00643c9890d07220e8c1d082a90372070410e8149049204440de810500e2064c6b4816b0516103c37e868882d72ba40b540d3824e02140db82851ad2034c0b54105810a0064486806f0f261b143de824902220cf40e082a907420e8c0878083038e09f40d6814704b607ac4a4897d122a22ec86481350b62041212dc08306be17dc1fe85b7032619343648573049f05ec09a4249810a1e4c0df81c10d8a1ef415483a10ee20d6c2d885e309fe08cc1fe8939056d0526042812701560064486806f0106052210ec085024e02ac00c890d00de020c10e81499b4a05246d0421d810a006438880831ace07c66b884d30ee505ae6e481ef1b2d049e2ef835f212e02ac0f880830492049c0b580851b86307c6d4839b131e2ba414381b9043905ae124816a824f020c6df81271b55092605585df06be425c0f88d69010a0d7c04185df212e02ac0f882570f26037c18181c1044606e43628391003202fc2e280e90b8e17246e38af91b86368c6cb8dbd0c6618d43488693082e0acc519833b09f613f43c340df8382177c172835b01bd082604281b3063a08cc102892c83e302140e180cb16622ae4028831d049d054e00a88b906b608940d440ab815608f2079c01511720d6c112835681570214079879303721b141c880ab0bba1eac04181f10c9a054c1fe8d6912922b3c45d40f3810a02ac2ee87ab010607c41048081049206e40db839f12b603cc31486310c9a19fc1c6839104b509761dc814284130ad4104838d096635b46b08953040d08260f88085015608240db839f12b60e442ee87ab01e618a431881b30372096e2e38d688413021405585dd0412096c08d860484b70ad412a861f11bd09563d7838a8413089c10982b503d235840e88cd10ebe3632055c2b50386243453b8ab901560204104822f12aa0d6a129c64d02a60ff4189820b06b6219423b81110df608bc1944249810208344c585dd0f5608bc17289970f1a0fec3be895a83e309240f88d6681d31b14074879283e31774042822b0c1608f41af8d6d04a61b143c98391037207c45748d6884a708f40b5cd61024f05ac183407d9ac601f40938d6704a609541ca8c2484ab05ac1b6425381a205ae2458d6c824f359c6b78085024e24342b341278ace2c8c6b68085096a1c1c00c894906f60fb41c88127142636ea093c68f070a112430685c280fb177c0429097100a1114591835d06ea10dc03e8c1b1b4e049c20587d080fb0d741ba8437069a1f44205807d183a263c0b58d6c824f0e541cc8daa821f043c4c580810e261004106812705b5093e11986430ba9032e0e181cd03f6178c0658b3107d2069a124c083047b0f846b1423b838208f2111c1cd047606f2094c24707460e84041801b0f26070400c8071044a064c37c822f083e04a20f2c035122106ae0d581ad04160b920f1cf6d1ec63da442d8f6a837b073412481bd0ef214f20ebc1e303ca088c0eb823f05ea0b940d383e911f1027e246809e83ef07340fb823b044606f2124c2270379091e04186c50035029600f80a4832b0a9c15581aa808b0734022884103f6232c08181d7047e0c5c0e08195034d08fe0fd8777119d07ce0e6823b03e508f64ce81a684770b141654239810a1d0401340a3856a028a11acc8d1906322c643885b190108ae417864702e10896172835b141504f6118813c82e3070c055895502e1087600a87568433004420a4099807602620a0c1c3028202ac4aa883a829714140a5420f832e04b2104c5dd0811081e0418cd30ebe36e20ffc5cd15dd044e0898fb883fb244c453410f80220204106822908021c4c2ef810e83eb07a449a41f19ade08546b541ef857a25920f6c1910c820dca0e5c1cb1989077637988a2839740cc0e58e428097281c07b804b041d01be1f6806f06fa077418941eb86f204dc1be41e782ee02520efc49106da1fc466281cba01a15947fb41c9922a14b20e3c91d12420df20ddc35b062503066978a251a69029e2f98794814700641f687590146029c1be83b70182121a0cdc6d70b0204d20ccc5e107da08e20c3c1e904ca069a0b2c18702c906563c6818f8c8a1db42cf88e3119d063600a8277041206b20c3c869052506160c882d102eb05dc1e741718d0220ec055416f8bca1bdc35d835b0c0505b6227837282d736e42458da682d3005c251875c82bf0b6c200820d1316039c24e40e1802e02d40a884d702ba12dc070415d80660fe43f5412781ce02c403b40e1824e038416b41538e1e) (ReplayFast.packedGroup 6 0x400417689b1009504ee09b85df105e012408b816f015a0d8407a818100cd02b6024811701b200240568fde81b3012409b816f0012045c01c8fdf02ae4002024c13700c6002408b85df02a6005419e8341059a01240d687c3001e04ec06c864b16ae2314078c0f1033503660a982cd002a1f0c45c8341067a003c35181ad04ca045c1ba80b502ba010c3b0813902f6132c06c80e709ee127a0aecfdf200e400c80490010d1e1492024c153002a207405a8009022e01240ae813b8a5204ea0aec2cd0bbe1b5436b815d064e439c02a413b89f214ac7ef900720d24002024c1e902a6005440e85b5066e01540ae816b0a563dfc09d804882d70b340328321064a06da0aec1e90bfe17ec2908aeb1efe01265239004801301240048137041a045c060413b859a177c37b908b15d617ec31f86cf00ca16d42918337086903062df8cf3019a3a82024c137009201a600a84148093002409b811702de012455c8b31063a0d6c15187a307223a84759854106d90126004816f026e083408b820b040a003c02480679fca3f8c7108fe108ce3f9a024c3ef06de0f746998cdd04da0302007c865036a07040ad82e4801304dc1dd800f0092019c1ee80ad02a6005405a85df0012437402a8069127e422a004c8b9059a02d41ee8009026610f409d415b8c8e0a2c0ee40ad822e177c0b7801b02ea02b43238533035a244c13e86e30283038436a40ad82de006c0ba80ad02e205040048005001606b44898a0304fa1b8c0ad414182de006c0b8827302ba00040018a03047605040adc1170bbe038403286070c0605ac09c86f512ea11640c8815b032505760b7801b0bbe045c0d68913035209f419e86e301be0384032861d0d0e06da056c16f003606043e1816f0036045c2ef8001000605740708065015a181a0c0c36f06d61504043417585620b1c16682e513fe069a0b7c11706c6231407a821082d70d042ef86070c0603843b686f700c9019e08b8ea0801f045c750811702d60f6c03380630806055c007801b004e2d5c58684bb0961003e031800f1c561514808415788c6006c00880811316244c0df82d10be600d4031854104fa11ac0ab85a880cf05ac1ed83bb022e177c413801b1a5a17cc0b78d2f0f86070c598815d0002069c49683e901c2019a0b7c90f181105ae2ef81311a66181c413801b1a5a17cc2458c0902ba263c697415d8f8620bc00080150d82050635f88b48263018c0988137904e006a098c5df0022262c30389130dc609f2007cb57161a138c05c8117001e00d4008820d1316244c1a784b100ae09f208bc35d01d2045607a802681d3209c00940ad8b02092a03ec39d012d004e00c835d01ea01f44048013015a091c094879307462a145018137038204c4168855501d20192056c01300fa0d7407a8141022e054c25180ad15d604545b441178026122403e835d01ea050400c86c30bbe12ac1eb816b015610d484581ab04ca057408b8eb9144a3ad20aec35d01ea01f400984ab02ba05ae46c823105fe0adc200892301dd057601080aa802700641be83fd07ee42f403e835d01ea05043c981c1037e0b4400983b70262064c46086f502a317e4032401380fa1e4c0df81c105a200641be83f700262394404835d01ea1b0c0748151046203bc15b415180321d741be83db0bbe02ac44986270bf2019427c83c30f1103a60b786f70c3a0ada056c153059a02b203ec07d06ba03d400f80e8815b0fdc25b8523049e1be407380ad00c903a600c835d02122434010805521ba315c2a4853f188e1f342338c5080fb006420a807d06ba03d40a88c4b18a203a462b415198aa01f610d807d048e1e4c1d087bd037e02cc06f80ef0287007402a4133867a0c7c23b40ef807608b40f3407d86ba03d400c86c300fa105407790dd014901f600c841506ba006422d80f51d6e177c07790dd00fa188c1ed837d16d2122427583b708ba2b0c30081e90db2291c7c38f830cae3e22077c0b51d663aec75c8e911d6a119c6ea40e18c0e180c22c8122815b17fc49a406384ce006c007c151006a003c05a81d700c604cc0bb80ad040609d40ca871a815b018c497800f016a05440eb8035026605dc0b582d3058e03841338181119a071c0c882750285018e05a826702a200d400780630b2a08340c0815f03d5018e05a8151001e018c2ce854b0d29018e031818103ae0764056815d038a099c296819301de09d416881750405018e0eb81d9015a0714133800f0a9a018c296818d122606120ecc151001e07c20aec0b503ae099c0a8800f0b3e16940ae81d883e3083485941eb838e0766253869483af054401a800f041a0204377894e838f16742a9869482d7099c0a88035001e02d400d87a7039a07e4238414385ae277c38d4131922a25ea061c1c31662030c55c412783b228bc0a141058896256c21c85950cfa0762069c1fb0bc608ec164405580aa35b2022c5e10089030e126813080ab02ac042823d0106049c08280cb04ae01542f08653008a034c00080150572108c0b586050c060f6c1f8878b0faa06dc142864d097a030c1c68391141e0dac6a9416b810a08140d081b3150606d2069c085047a015432985e10156032c12b812701061d5c0e0885f06b6034c145864c81a706dc042823d00aa1d5c0cf80ab024e178402287d50382041401c80cb01863584041808f0242)) (q (ReplayFast.packedGroup 6 0x1ac12a842712d501ae02b8ea10b22015e01b805700d602e43cf8e6280d717cc375808f0f2a18ec05e800301763b4c29083db007a1054492867480af00dc2f986eb011e1e5431d800300ae1444033c4150cea0e4c1b684910e95015e2f9863b0dd609a42cc819d03d21f9415881030ef500de02b80370006001c00e8c490be60194097804c806f015c0848003006e35847508427010643241c5801b01fe139420a8828806f015c0848003000e17cc032812f1d66358c3cb80b700563adc0338ebb004e10544b48e7f0bde00dc095879f0be233cc3458ebd027e0dd42df86e91139019e2f98007000601940978eb30c92035444b406580a63a5202bc5a7003e015c01e80031021015e062803c80a32ba400f83910d8a3952022c04503e607ec11d404d8042017a025c1fb0bc6052447386030002252c3c5400f8a0e11ea004c04d0012003c08b85df026e111484b804b04fe046401083e10076203c00f878f1875012e0c4808b031212d4222802107c200ec40789bf1ba50026004804d001e045c2ef813700ce1dd40e184450456425c02884df0096109c0be40519d1e015c028806b1f6d015e4d48d1a80a30f740e1811f1f7e3f7459881b302fa014410980570baa101c43b404d801e045c2ef80930eea013400481c3104e08ac0338fb91f5605f468f830b0ebe3f0a026c8270a91012e00785df105e023403381c3022e14ac26f8521079602b42fe81a9034e000c00a899d03461ec40ab400f822e177c007800b017202d484b804b009a026c2f98548809b02e408b80090225012e00780b50172045c084804b01ba3a3c2f9851d131e1bb2007c00f0f8214ac26f852107ce006c026808d00fe005445c815301b60b443b0857f064e10ec03285f915d501fe007836101ea148402687c10a420f6c08b807f012e026e752893b01a23ab204bc93b06dd024e00d803d010601fe0048e90801f01fc041800e80ff024c09b8067012e033406440498c7e2baa007c137013601fc105800f011a019c08b835f0096032c0c880490366068409390dd0b4a030c08240498416045c18e80490b4a049a065c20b117207042c78757024e00042d28989075e256a04dc137011a045c2ef82d10382026c3d5804d03661b04300811b12b9026e09b80670562003c3ba809b03d2045c04b81d3003e08d204dc13700ce1dd408b808d012601fc04b82b105a222e40e081a704ca1a1c0d8821304c207540f14093801e04dc0468092812f045c004809a8127024c586407f801e04dc03381170bbe025c462807e812f025c06580cd8a92062429f40cb812e032608b859080ff039403f81ac812f04dc03381170bbe002404b86050136095c061c87b1109026e7dd8d1b1f4e3edc2e980cc812f002408b83db009a3eec7d385d306d5003e09b808d00ce045c2ef80f50c8e003c1b0820b0dc60b1c0a040938bbe132c325852902de2d5c45c815309360b4426686f90dad023610281bf125901fe3258b570a5203c2033c063006a08340088081131604c43e18913037e09f419e82f701be1db4483828d0c8e026a004c04b0011015e04182008097020c08b801b10da012c0268003016a1054047808300cd0136041801b10da0d7c08b85df03ca01340e1822b1662032c028803b01c623642ea83a7080a17f402b823b018501361af80830036079408b85df04aa113c026834904161b8c16386030eda186c15a812300c9013608b8083003621b41af81e500fe0954490804d008614ac38684230631013612a844f009901fe12a844f0106006c1af880f008601364ba825c80970d7c041801b10da034c08b85210096018c4078153002a00ec20a8055009a07a403f808d0126007404b8621042608bc0e88c89190a208c60140978c2a32fa049c083003a32f46078cc519920f742458738811b0074660875f182501fe041801b002a10544b7807f1d56188410981d11cf90136041801b082a2b0c0d6825704ca08bc2b4404b8106006c436835f211a177c152804b0476181c56186e3140e1b0435f80c3026a095c09981ec8097020c00d835f211a0a9443685df040a082c025880b04562cc40658ab9050a014401d87a308be025c04988c71311012e041801b06be4234152852110da045c025804d00cf3a9c7528ead1d56119c6e9404d8106006c105886d022e023c09385a500920a14033804d04bd019e3af8cd8809b020c13687311d9d012e2908083022e0234025826d204e40bc7f88067197d012e08b80830a420234025804d1fe102367118e37186a38e4033c08d131d0136290808310da045c0258feb1fe6119c7f6404b8106006c105835f211a0a9408b82ed0a4221b4047809f024e33d42ce85a502ce0944024868710fe266402687fc8093256c041801b06be06d40db81a105ca1df486e8aeb0209002600480490a423ac2024c0670092012c2fe813707b6045c0b78181015b070c42289510ba9019e02585fd009204dc0b78009022e3f7c1b083e701ea019c0e1884507621752025c049026e05bc004811701b2012c056813b0086137c29585210c8e032403387c303862cc400181a7125a0fa40ab40c98012012409b816f01b2012c09d8647015a148429584df0086045c0ba8157021603242f9880b03bd055e2ef824b027215fc503860302d6019430d87048097045c2ef83db0a42181c5618fdf1a56) (ReplayFast.packedGroup 6 0x21601380cc80f708bc03d4083810a0cf40414085804e006c5018865036e1ac40da4083804e054c00d4013804e006c65c801318c101de12383a102d2005e00b8193096e055405d405b896e0f944a4405980ce1e4c12380b102d202ac45c801700b2009402d80bb212201da02dc0e700b6252202cc017126a0164054407b920e021417282210321014e1ad82e50351009e03d802700a501ee01385a680df0e4c2e3405f814601ba025c01f18be0cd4618403d82c60bf4454402d803225a2014c21f045a0642013c029004e158c01480410e8600a43cf802c8053020c0138eb10f3e020c0208e7f10a63af2013c02700821d0c013801f0052314c462885318b100a601e8029004e020c1b1840b003e01ac04d863917fd00f601e80270b2200a41678019004e07bc191403d804e01043a14029807a009e041804b1d4200a432e80270032010473f81ef12d23af4026c0091ca9012e014865d004e020c1b2804d1d7a012c04081b903863ad42df8ae91d71012e3258083009501361b280290cba009c04180411cfe0cac0f7801100f500a6231808b009a020c02f8d63016a33cc0338ea106c602e46ea8269189600a42488eb8816b020c02082171cfd022e041805f1ac63aec0418363013633cc3c08649008239fc07a81531d7a37541e38e550076003405a8ea080bf020c02f407b81060302025c0b519e501161f4834a80830114045812d082a223c0208710808b022c09681cd0bd2089c3b58045035a0fa40f0404583f604b2020c0410116012c09681cd008a07ec03d81fd028d022e00083e301fa04b2025c12d002a022c096801500961c42045c3670115012e020812d002a10540e6804503f6054c0a3804b1226088c0de818f062a1daa025c12d002a07ec025891303ed00361ae80190019000e00190dc818b000c07540c38006059205ec003131102ee00186948173000c13840b780061c7a05ac0030e4502ce00180ec815b000c0b040ab80062342054c0030525029e00181208137000c54a4093800622c2047c00301b5023600190768117000c1cb400d8006003203fc003027101162f78045047101f620e80b280df0064037407b8bc608fa017c02f210901ce19f815a80e30cfc09940238106008a033c0031235018600190b680bb000c01d90b680af01840d5403792d23c42017c4f309d20e32012c19f036a00bc0d9400b9dfa28547db400792d2006a001c00b000616440124003800e17cc31d802500ba000c033400780ba000c0038711004a015c001805d12d21d0a012c0370016017475080a700ae00944098e7e806f002c02b808f006e3a8c0418ea500e2394c039850500123aba039c0370016015c0478ea301060d4c7524071806e002c02b808f1d46020c4ea8ea480bb00f4005805d00e200f402b85f3011e04943cb820f0eb639fa038c03d00ae01c404780a680e3002c01e805d9d42020c00d405780163a3c2f985a700c9013601e8124809315fc0a6400b801600962f180c50471002e02b8049006e002c00380250802086c08a801b010602e419784af113e01ec75880cf1d7a106c1408368804b015c0058025032e045400d80830172227c02e8cf303b63af2012c0570092000c0038025009a39fc1238757188a0e840df801d01660154039807109b60e7407f407380061d5c0e08083017601cc03e404d80ae001c026846301060cbc7488dd50f2a0cd475c404d80ae0094024800b009a03d403f807380061d5c05481c1037e1c3c001841504ae091c00580f50552022c1fe814f032601cc37e82488117091c154800b01ea000c1be83131176082c2d8847280e7053c207824905161a22026c057004a022c0038073017a136c026808d1026397c02b8003004a105472d8757037201443e6408d9d221e94032407380ae000c20a80bb01d201fc3ab80a90382239403e8055110601cc6f18ee71dca3b6c2338ed280fb03a403e80ef07fa06ea045c0570006105401b8eb11d82091c3ab83910372022c7638ae91d89022e01b8e9310a201cc764402580360094013405780ae00f2030c78100a9015e03080490006001c3888057006e0c8c0458e931d32205c74a408b806e01cc7438e81102e3a0a039c00303dd018600180070e22015c05c80611ca2398c0f78e4e80c3169c409874280af002c2ef8359022e000c00380bb017a04dc3888057006e000c40d8e9280af02ec05e884d00060f4c74a89691d05013601b8ed1103228dc7634049809a231402b807306fe01840268117006e02ec2ee80f3045e1bdc575908b009206dc21a82ff062a15cc0a84073809a002c10a81170006009c20a88c50eae02ec0dc81c1044a04a45758ebb1d723ad43188b50809b015c03080ab009a000c00582730eae0704501808304a50186001805700c20dfc045890704620a14039863f05fe17f40d6826504be169a045c0570016085408b8007138608c446281c1056e02ec0998aeb02be03dc04a406180ae00dc005827300c23ac403f864b022e3acc51b8e5480ff00dc758800700061c4473f8e9104523af4679814b057a1e54086879680c308c4483813d0452018202bc0270482006a01bc003000e00dc3fd8057006d01ae026823c80af05640a2805680bb020c01e8e7e80af000c003815900ba0a6a01bc057006e01ac2f0896312d500de02b80370da6118c00d8003082a))) (q (q (ReplayFast.packedGroup 6 0x69c0d681af00021fd2011c027050a0044017801506b60814116831f0066008c01c8c0b1a7634e44a28cde807301a4013804f001606cc0d0805d19d210644ea8d1e8047008c01ac085001500ce01f829500fa0252011c02f06b61e0403481e903a2084c00a81b303720684047875f004626c41834025803e0282008c98b013600942d98011082a00cc0178035120e06dc01482fb05f2180c12c806c806b00bc01a8011013600940d485b3082a00cc0d78039063e014c17d82f90c0601b412c818b0e4900e601380110136009401c802f006a0054049800b0b66105401e805305f6181c1ed89250396062478d8a15205d00f6008809b004a06a40d78033012a02bc04e828503720994049800b0b66105401c8321007a10cc3a7863100de012a01ec0110126002c0198593007a01d41ed89250097097c74b4035807200d201dc1e904f601a2017c1c10c1e0cfc07c88f103820a740d381e903a201a200ac073004e01a40258063001222e400a8085014e002c01d802f00aa031400e82650b323162039c04b00c6005444280a70075012e0258085001602dc442804b010a002c05b8055003a00dc620404b802a105401388b902a60cf40258341002a0214005802f004a020409386a9010601cc239895d0b621e32040c59d130202b2025c015010100de20c80688027004c1228c4901723a8a009c0b1002601a401380b31e0a3eac01b8968802702c401b80b30026394c4b4806880273244009804b10da022c7da404b8166012a040c98b0185012e77d8fb30a0e0f142368407096612d4864800a806f02cc0028015010203d402580a3006e3ec477d850708f6383a01bc0b513aa00da05acdeb1e0e3c2c2338f08814701a40e18ab91662084c14280a31d1d012e013806901663c147d582bb1632009c03480b31e0a001400a80811f560aec07a8ffb1fee3fe40258243001502ce00480808117134c12240818b22002c75784d3004e3a9203fc52d00fd00ee02080090076000c2d9808102a606ac37f899d004a09f417c82fb01c201fa040c03b067a05dc088808b017900d60138011041a244c031803513160024040827d00060bbc17c807f00ea1ed41d4844281530624059408d909e0232043c395001501a602080690e86002a034c727016a021c054809300ba01a44ea8d0280d31d7c03440b98e1a050a05ac70d1d0102ce183800a815301a405480870b820c1c1c0800a8153009c00a801a814b123433b83070726002a046c7310015021e0138e8280d3009c7418e7d00d20234043800b00423572046c0b10032023c740808d146e02c2046c0b106ba00640018e4e810f009c00d8e7b010e3a243c981b9048e0e445748e8a810f1e4c0e085b901f6091c1d080191d12021c03890c90966103c23489bf0912373c4a4855b016501c612383a102e601c2043c2850516283c0a98dce80e314d40db40458f2607040df80190222011447c847c80930124038818280b7091c1d083a30ff21b2402d40699d0a39f4013890d0035013601f84270c9e0e441b583db09ba20b201bc4ad0015004e00f800b804e006c0548cf3002602340058eb08027009c0469001202200dc7f083dd06de0dac2488e2b00d2021a005c04d0012002c01b80bb00260f747f28f010a0e0aec4b2847b002a3882009c04d0012002c01b8013014a285478040a58176243c08f90191e2a070c15d872f16920054718404d801600dc00980bb009a0f74487811f20320cac810404d808213d47f48fe50a0a1952005c027006e02347dc8fb71f4e0f7405a8027011a3ee4004800a806f009c009808d003200dc7dc8fb7009a28d477e404d80320d7400180d6806f00641ae8013011a00dc02680b91cae000c05240b9803225a405d4037804e006405d803700320d7405c404d946e004c026814b003228dc1ae8f170173000c0a14013804e02346578cb10172328c51b814b002502e60468caf004e0f74658811f196902a601380a91d6502060088081131607043ff40a9815202e410c80c11c5a019c7108541131d03060548e9100ce018c10c8011017625a47808f130e2a3c5205cc0b90153324c00880bb131609944b485990152318205cc2190172019c7d386110ced02e605d821900ce02e420b88530012010427a8945203502e603380bb0432106405c8f0080cf019c08740bb804e01040468f7f1f0202ec7b88019039e28d47c580091ded02ee0138041011a3dfc7c08f8709160d1477b800912623e2a05cc48d0fce0db2046c0271d66178405c80410176066404680c1001209e47d38fe51fd209b42cc8f7081833c541418f00817700fc021886e811b17840cc8361011a38c41418e208173009c05c8041017603047c08c830916047c23583db09f2142400e8f8b0e92362a060c0bb0172009c20c8fb9192641a400e84f90a12047c6ce811d1f8102ee01380b906c201047c39011196a3efc15d801d03aa35b4109803f1572023480c89451c6102e675080ab00d502d67db84551f81028664980a11d26315c05a84b5124e02d43f78c410012316205ac027189d02c6013801a8157009c00d8019011d0286013803f0036023c0068c97004e006c00a819701562294651848d08d602841b740ab98ae31243c78c268153002465c40a383a2061c12f408b804e006c46c803b117206440148071097d01a601380690035) (ReplayFast.packedGroup 5 0x372c72c89bf1cbd001e01380110026006c00c835d000602ac0068015036e024486484b3003a001c6338c63137e30a2003c027000e01a200ec02700390056013801b00320d7400980030156005400ecc95192e28dc62e4015804e01a4005896918ce318c6148a0f1432031c4df8965060a13540184013804e006c4868055131a009c02a80210016004c15a860b00360074013835d110a31546278c27189a119c0a5853918b1004e013804100d2006c0088055036a07040db801d0faa09f4629810712690046013801500360064008801300f20a1456c8056802b009c00d801906ba00440098781046e0d6c07a831307fa053c044400f804e3a6c6e88e51001e3a52009c069004e006c008890d00320d7400180ab00261e4c0dc801512d2310472f8e6100a2396a00ac00b1d2639444ea8064802700441bf8025050a098c0138069003600641ae80110006243414282bb003e009c6338c6318d2104c6324011804e0044033801a8023009c020806b0012012402a888500361e4c0df890d00320184142805f008e0044009828b10ca0be40d54013804e01a4004801b0c9a228412f8265126a07a452387f68013009c020801b0032018405f8009008d0046013801b003201840228043026a11440e44005993232745748c9e8003000403580b100260004002851b00a9001602a80050e62002400a8011003a30ba008c069003a155a002c0150e62007400240018162004c015801500660004183804d0ebe26c2000c033004600bc1cd8001036e08b40da89071662095c0088015009a19dc66f84d301be339a019c027005e008c0088015006607fc4c740338e1a009c4c7875f013e38da017c027002200bc606875f0e1a32ea017c011002a0c1c026848d186a1d7c5fe4023804e00045988023198a00543988c38804700045988011002a00bc0198001166200bc00a875f009a26e401140338e62338a017c02700022cc4765402b806a004a000c027002a000428e802b004e147401380231d29000639b8000805732740548c96800300040e1803b034d008e1b68307010d00160348c2f083230a2000c0270066004418f8023034e06bc0d68001007205e40028015005600bc01e8ecb011a376a01ec027002200541cd803d1bb20efc6ef403d804e029467b8027121e02941ee85e11d7d00be00a8c51184e00442f0803d001200ba01ec027180a325464b845500123282017c069004e214c0528cc6805700bc14681af212e0b940df802f002a004401e8099007e00ac1ed8027012d00ae01383730c0e191450382f50dca00ac03f403f88a605b201ec46111c900e60bf85f50b2e2392019c0230022)) (q (ReplayFast.packedGroup 3 0x2434009800b002206dc10981d103d224d413b802908ee06941238059074601142c9801d21921574203813501ce25241ed83c100123b2200ec069004e006c00c80a7000622e44868013001600440db821303a207a449a8277005211dc00781a500b201142b8813501ce25241ed8055001204043118ec8802b009c020801b121a0164006801100b601c402386c900ed004e01380210006006c01b801906ba23dc19b8054801f009c034801b117200440db821300f6001e0e8827703e9000e01380110026006c00c835d000602ac0068007003e002c0db8091219212cc00a801d001e3a4a00ec02700d200b400d4015804e) (q (ReplayFast.packedGroup 2 0xc45c8011036e084c0038028800b01ac01380090036000c45c890d01f600440da8247002a06e41c881430009002601380690082006c006890d000622e40088013001606dc02c8213001e074412b81e9126a09dc014800906a2011a004c0030026002c12383a10746005c03480270036006405380031172) (ReplayFast.packedGroup 0 0x2009c03480050036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32131 : (runProg 6 (evenMask 217) (s32131,get4 s32131 0) p32131).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 58] [15] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [63] 0 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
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
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h11 h50 h51 h53 h57 h68 h75 h83 h89 h114 h115 h118 h122
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u54 := (R u118 Z2734 118)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s32131 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z4854,Z7769,(R u65 Z20 65)⟩,⟨(R u118 Z1131 118),Z5764,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u118 Z1969 118),(R Z6717 u68 68),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 (R Z2781 u114 114) 118),Z7229,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨Z310,Z5122,Z310,Z310⟩,⟨(R (R Z1358 u89 89) u122 122),(R Z5956 u68 68),(R (R Z1358 u89 89) u122 122),(R (R Z1358 u89 89) u122 122)⟩,⟨Z2131,(R Z6819 u68 68),Z2131,Z2131⟩,⟨Z3044,(R (R Z7335 u11 11) u75 75),Z3044,Z3044⟩⟩,⟨⟨(R (R Z613 u68 68) u75 75),Z5306,(R (R Z613 u68 68) u75 75),(R (R Z613 u68 68) u75 75)⟩,⟨(R u96 Z1561 96),(R (R Z6172 u11 11) u75 75),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2310,(R (R Z6931 u11 11) u75 75),Z2310,Z2310⟩,⟨Z3260,Z7444,Z3260,Z3260⟩⟩,⟨⟨Z774,Z5580,Z774,Z774⟩,⟨(R u3 Z1774 3),Z6472,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u112 Z2437 112),Z7089,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3759,Z7653,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z4916,(R Z7795 u122 122),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u83 Z1181 83),Z5801,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨Z2010,(R Z6742 u68 68),Z2010,Z2010⟩,⟨Z2827,Z7248,Z2827,Z2827⟩⟩,⟨⟨Z354,Z5160,Z354,Z354⟩,⟨(R u96 Z1445 96),(R Z6004 u68 68),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2171,(R (R Z6838 u68 68) u89 89),Z2171,Z2171⟩,⟨(R Z3099 u122 122),(R (R Z7353 u11 11) u75 75),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨Z653,Z5374,Z653,Z653⟩,⟨(R u96 Z1605 96),(R (R (R Z6250 u11 11) u75 75) u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2336,(R Z6986 u89 89),Z2336,Z2336⟩,⟨Z3339,Z7504,Z3339,Z3339⟩⟩,⟨⟨Z921,Z5631,Z921,Z921⟩,⟨Z1845,(R Z6530 u89 89),Z1845,Z1845⟩,⟨(R u112 Z2479 112),(R Z7121 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3862,(R Z7682 u122 122),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5028,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u32 Z1218 32),Z5836,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2038 48),(R (R (R Z6764 u11 11) u68 68) u75 75),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u118 Z2870 118),Z7271,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z472,Z5217,Z472,Z472⟩,⟨Z1486,Z6046,Z1486,Z1486⟩,⟨Z2229,(R Z6861 u68 68),Z2229,Z2229⟩,⟨Z3138,(R (R Z7371 u11 11) u75 75),Z3138,Z3138⟩⟩,⟨⟨Z677,Z5427,Z677,Z677⟩,⟨(R u96 Z1645 96),(R (R Z6290 u11 11) u75 75),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2360 48),Z7015,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3460,Z7531,Z3460,Z3460⟩⟩,⟨⟨(R u83 Z1017 83),Z5679,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6576,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2648,(R Z7155 u122 122),Z2648,Z2648⟩,⟨Z4152,(R Z7704 u89 89),Z4152,Z4152⟩⟩⟩,⟨⟨⟨Z287,Z5067,Z287,Z287⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5867,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u112 Z2076 112),(R Z6784 u68 68),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3006,(R (R Z7305 u11 11) u75 75),Z3006,Z3006⟩⟩,⟨⟨Z501,Z5263,Z501,Z501⟩,⟨(R u32 Z1522 32),Z6132,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2261 48),Z6910,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u118 Z3192 118),(R (R Z7394 u11 11) u75 75),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z719,Z5543,Z719,Z719⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6372,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2403 48),(R (R Z7058 u11 11) u75 75),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3618,Z7563,Z3618,Z3618⟩⟩,⟨⟨(R Z1090 u81 81),Z5727,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R Z1948 u54 54),Z6632,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R (R Z7186 u11 11) u75 75),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,⟨Z4728,Z7734,Z4728,Z4728⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4869,Z7774,(R u65 Z30 65)⟩,⟨Z1138,Z5771,Z1138,Z1138⟩,⟨Z1988,(R Z6722 u68 68),Z1988,Z1988⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z7235 u122 122),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z334,Z5138,Z334,Z334⟩,⟨(R u83 Z1395 83),(R (R (R Z5968 u11 11) u68 68) u75 75),(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2136,(R Z6825 u68 68),Z2136,Z2136⟩,⟨(R Z3050 u115 115),(R (R (R Z7340 u11 11) u75 75) u122 122),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z618,Z5330,Z618,Z618⟩,⟨(R u32 Z1575 32),Z6204,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2314,Z6945,Z2314,Z2314⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7450 u122 122),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5584,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1812 u115 115),Z6488,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2461 48),(R Z7107 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3763,Z7658,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u3 Z150 3),Z4932,Z7801,(R u3 Z150 3)⟩,⟨Z1188,Z5816,Z1188,Z1188⟩,⟨Z2018,(R Z6749 u68 68),Z2018,Z2018⟩,⟨(R Z2835 u115 115),Z7257,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z378,Z5177,Z378,Z378⟩,⟨(R u96 Z1452 96),(R Z6016 u68 68),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2184,(R (R Z6845 u68 68) u122 122),Z2184,Z2184⟩,⟨(R Z3104 u122 122),(R (R Z7358 u11 11) u75 75),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z659,Z5393,Z659,Z659⟩,⟨Z1624,(R (R Z6260 u11 11) u75 75),Z1624,Z1624⟩,⟨Z2340,(R Z6998 u122 122),Z2340,Z2340⟩,⟨Z3395,Z7511,Z3395,Z3395⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5642,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1852,Z6536,Z1852,Z1852⟩,⟨(R u112 Z2483 112),Z7130,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3874,(R Z7689 u89 89),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z247,Z5055,Z247,Z247⟩,⟨(R u96 Z1232 96),Z5849,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2047 48),(R (R (R Z6769 u11 11) u68 68) u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2933 113),(R Z7287 u122 122),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5230,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1506,Z6080,Z1506,Z1506⟩,⟨(R Z2238 u75 75),(R (R Z6871 u68 68) u122 122),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3150,(R (R Z7376 u11 11) u75 75),Z3150,Z3150⟩⟩,⟨⟨Z692,Z5472,Z692,Z692⟩,⟨(R u96 Z1649 96),Z6312,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2364 48),(R Z7024 u122 122),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3467,(R Z7536 u122 122),Z3467,Z3467⟩⟩,⟨⟨(R Z1041 u68 68),Z5700,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1900,(R Z6591 u122 122),Z1900,Z1900⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7172,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z4236,(R (R Z7709 u89 89) u122 122),Z4236,Z4236⟩⟩⟩,⟨⟨⟨Z292,Z5071,Z292,Z292⟩,⟨Z1315,Z5871,Z1315,Z1315⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z6791 u68 68),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R Z7310 u11 11) u75 75),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z505,Z5267,Z505,Z505⟩,⟨(R u32 Z1533 32),Z6140,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2275 112),(R (R Z6917 u11 11) u75 75),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3222,Z7401,Z3222,Z3222⟩⟩,⟨⟨Z724,Z5558,Z724,Z724⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R Z6392 u122 122),(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2407 48),(R (R Z7062 u11 11) u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3658,(R Z7636 u89 89),Z3658,Z3658⟩⟩,⟨⟨Z1095,Z5731,Z1095,Z1095⟩,⟨Z1954,Z6652,Z1954,Z1954⟩,⟨(R u113 Z2720 113),(R Z7191 u89 89),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z4751,Z7740,Z4751,Z4751⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4896,(R Z7779 u122 122),(R u65 Z67 65)⟩,⟨Z1142,Z5781,Z1142,Z1142⟩,⟨Z1993,(R (R Z6728 u68 68) u122 122),Z1993,Z1993⟩,⟨Z2797,(R Z7239 u89 89),Z2797,Z2797⟩⟩,⟨⟨Z342,Z5143,Z342,Z342⟩,⟨(R u32 Z1420 32),(R Z5984 u68 68),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2156,(R (R Z6829 u68 68) u89 89),Z2156,Z2156⟩,⟨Z3066,(R (R (R Z7344 u11 11) u75 75) u89 89),Z3066,Z3066⟩⟩,⟨⟨Z634,Z5362,Z634,Z634⟩,⟨(R u32 Z1581 32),(R Z6224 u122 122),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2328,Z6978,Z2328,Z2328⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7454,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5601,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1818,(R Z6500 u89 89),Z1818,Z1818⟩,⟨(R u48 Z2471 48),Z7112,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3828,Z7663,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z161,Z4981,Z7814,Z161⟩,⟨(R u83 Z1193 83),Z5826,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨Z2022,(R Z6754 u68 68),Z2022,Z2022⟩,⟨Z2840,(R Z7262 u122 122),Z2840,Z2840⟩⟩,⟨⟨(R Z404 u68 68),Z5185,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨Z1466,(R Z6024 u68 68),Z1466,Z1466⟩,⟨(R Z2188 u122 122),(R Z6849 u68 68),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3115,(R (R Z7362 u11 11) u75 75),Z3115,Z3115⟩⟩,⟨⟨Z665,Z5410,Z665,Z665⟩,⟨(R u32 Z1632 32),(R (R Z6268 u11 11) u75 75),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2344,Z7005,Z2344,Z2344⟩,⟨Z3433,(R Z7515 u89 89),Z3433,Z3433⟩⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z5647,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨(R Z1866 u68 68),Z6548,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u113 Z2515 113),Z7135,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3878,(R (R Z7694 u89 89) u122 122),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z267,Z5059,Z267,Z267⟩,⟨(R u96 Z1241 96),Z5856,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2061 112),(R (R (R Z6773 u11 11) u68 68) u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2959,(R (R (R Z7296 u11 11) u75 75) u89 89),Z2959,Z2959⟩⟩,⟨⟨Z491,Z5246,Z491,Z491⟩,⟨(R Z1513 u89 89),Z6096,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u48 Z2243 48),Z6889,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3154,(R (R Z7381 u11 11) u75 75),Z3154,Z3154⟩⟩,⟨⟨Z702,Z5507,Z702,Z702⟩,⟨(R u96 Z1653 96),Z6336,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2378 112),Z7039,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3531,Z7542,Z3531,Z3531⟩⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z5707,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1918,Z6602,Z1918,Z1918⟩,⟨Z2674,(R (R (R Z7177 u11 11) u75 75) u89 89),Z2674,Z2674⟩,⟨Z4560,(R Z7714 u89 89),Z4560,Z4560⟩⟩⟩,⟨⟨⟨Z296,Z5091,Z296,Z296⟩,⟨Z1330,Z5918,Z1330,Z1330⟩,⟨Z2112,(R Z6797 u68 68),Z2112,Z2112⟩,⟨Z3028,(R (R Z7314 u11 11) u75 75),Z3028,Z3028⟩⟩,⟨⟨Z509,Z5287,Z509,Z509⟩,⟨(R u96 Z1547 96),Z6154,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2285 112),(R (R Z6922 u11 11) u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3248,Z7410,Z3248,Z3248⟩⟩,⟨⟨(R Z746 u11 11),Z5563,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1749,(R Z6450 u89 89),Z1749,Z1749⟩,⟨(R u112 Z2428 112),(R (R Z7067 u11 11) u75 75),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3677,Z7643,Z3677,Z3677⟩⟩,⟨⟨(R Z1121 u54 54),Z5745,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u118 Z1958 118),(R Z6692 u122 122),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 Z2763 118),Z7205,(R u118 Z2763 118),(R u118 Z2763 118)⟩,⟨Z4763,(R Z7745 u122 122),Z4763,Z4763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4903,(R Z7784 u122 122),(R u65 Z71 65)⟩,⟨Z1164,Z5786,Z1164,Z1164⟩,⟨Z2002,(R Z6734 u68 68),Z2002,Z2002⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R Z7244 u89 89),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R Z349 u67 67),Z5147,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1431 32),(R Z5996 u68 68),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2164,(R (R Z6833 u68 68) u89 89),Z2164,Z2164⟩,⟨Z3077,(R (R (R Z7349 u11 11) u75 75) u89 89),Z3077,Z3077⟩⟩,⟨⟨Z648,Z5369,Z648,Z648⟩,⟨(R u96 Z1601 96),(R (R Z6236 u11 11) u75 75),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2332,(R Z6982 u89 89),Z2332,Z2332⟩,⟨Z3331,Z7467,Z3331,Z3331⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5618,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1828,(R Z6512 u89 89),Z1828,Z1828⟩,⟨(R u112 Z2475 112),Z7117,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3832,Z7669,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5007,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1209 32),Z5831,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2027,(R Z6758 u68 68),Z2027,Z2027⟩,⟨Z2865,Z7266,Z2865,Z2865⟩⟩,⟨⟨(R u65 Z450 65),Z5192,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1482,Z6032,Z1482,Z1482⟩,⟨Z2217,(R Z6855 u68 68),Z2217,Z2217⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z7367 u11 11) u75 75) u122 122),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z669,Z5415,Z669,Z669⟩,⟨(R u32 Z1640 32),(R (R (R Z6283 u11 11) u75 75) u122 122),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2349 48),Z7009,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3452,Z7524,Z3452,Z3452⟩⟩,⟨⟨Z989,Z5658,Z989,Z989⟩,⟨(R Z1870 u68 68),Z6568,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2628,Z7145,Z2628,Z2628⟩,⟨Z3884,(R Z7698 u89 89),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z281,Z5063,Z281,Z281⟩,⟨(R u96 Z1247 96),Z5863,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2070 112),(R (R (R Z6778 u11 11) u68 68) u75 75),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R Z7300 u11 11) u75 75),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z497,Z5259,Z497,Z497⟩,⟨(R Z1517 u89 89),(R (R Z6108 u11 11) u75 75),(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨(R u48 Z2254 48),(R (R Z6901 u11 11) u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3158,(R (R Z7386 u11 11) u75 75),Z3158,Z3158⟩⟩,⟨⟨Z706,Z5519,Z706,Z706⟩,⟨(R u96 Z1657 96),Z6356,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2388 112),(R (R Z7053 u11 11) u75 75),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3572,Z7551,Z3572,Z3572⟩⟩,⟨⟨Z1071,Z5715,Z1071,Z1071⟩,⟨Z1923,Z6616,Z1923,Z1923⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z7181 u11 11) u75 75),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z4588,(R Z7719 u89 89),Z4588,Z4588⟩⟩⟩,⟨⟨⟨Z300,Z5104,Z300,Z300⟩,⟨(R Z1354 u89 89),(R Z5942 u122 122),(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2119,(R Z6802 u68 68),Z2119,Z2119⟩,⟨Z3035,(R (R Z7319 u11 11) u75 75),Z3035,Z3035⟩⟩,⟨⟨(R Z588 u11 11),Z5298,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1557 96),Z6161,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2295,(R (R Z6926 u11 11) u75 75),Z2295,Z2295⟩,⟨Z3253,Z7433,Z3253,Z3253⟩⟩,⟨⟨Z765,Z5570,Z765,Z765⟩,⟨(R Z1761 u114 114),Z6460,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u112 Z2433 112),Z7085,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3710,(R Z7649 u122 122),Z3710,Z3710⟩⟩,⟨⟨Z1127,Z5750,Z1127,Z1127⟩,⟨Z1963,(R Z6708 u122 122),Z1963,Z1963⟩,⟨(R u118 Z2774 118),Z7211,(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z4806,(R Z7751 u122 122),Z4806,Z4806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4860,Z7770,(R u65 Z21 65)⟩,⟨Z1133,Z5765,Z1133,Z1133⟩,⟨(R u118 Z1970 118),(R Z6719 u68 68),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 (R Z2782 u114 114) 118),Z7230,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨(R u3 Z318 3),Z5127,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨(R Z1359 u122 122),(R Z5960 u68 68),(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨Z2133,(R Z6820 u68 68),Z2133,Z2133⟩,⟨(R Z3046 u115 115),(R (R Z7336 u11 11) u75 75),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z614 u75 75),Z5309,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨Z1572,Z6186,Z1572,Z1572⟩,⟨Z2311,Z6934,Z2311,Z2311⟩,⟨Z3261,Z7445,Z3261,Z3261⟩⟩,⟨⟨(R Z775 u75 75),Z5581,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u3 Z1783 3),Z6480,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u48 Z2456 48),(R Z7092 u122 122),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3760,Z7654,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z4924,Z7797,(R u3 Z146 3)⟩,⟨(R u83 Z1185 83),Z5810,(R u83 Z1185 83),(R u83 Z1185 83)⟩,⟨Z2014,(R Z6744 u68 68),Z2014,Z2014⟩,⟨Z2829,Z7249,Z2829,Z2829⟩⟩,⟨⟨Z359,Z5164,Z359,Z359⟩,⟨(R u96 Z1446 96),(R Z6006 u68 68),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2177,(R Z6839 u68 68),Z2177,Z2177⟩,⟨(R Z3100 u122 122),(R (R Z7354 u11 11) u75 75),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨Z654,Z5381,Z654,Z654⟩,⟨(R u96 Z1606 96),(R (R (R Z6252 u11 11) u75 75) u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2337,(R (R Z6989 u89 89) u122 122),Z2337,Z2337⟩,⟨Z3392,Z7505,Z3392,Z3392⟩⟩,⟨⟨Z923,Z5633,Z923,Z923⟩,⟨Z1846,(R Z6532 u89 89),Z1846,Z1846⟩,⟨(R u112 Z2480 112),(R Z7126 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3863,Z7684,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5035,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1219 32),Z5837,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2039 48),(R (R (R Z6765 u11 11) u68 68) u75 75),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u118 Z2879 118),Z7272,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z475,Z5224,Z475,Z475⟩,⟨Z1500,Z6048,Z1500,Z1500⟩,⟨Z2232,(R Z6862 u68 68),Z2232,Z2232⟩,⟨Z3141,(R (R Z7373 u11 11) u75 75),Z3141,Z3141⟩⟩,⟨⟨Z678,Z5430,Z678,Z678⟩,⟨(R u96 Z1646 96),(R (R Z6292 u11 11) u75 75),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2361 48),Z7018,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3462,Z7532,Z3462,Z3462⟩⟩,⟨⟨(R u83 Z1019 83),Z5681,(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z6578,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z7156,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z4172,(R Z7705 u89 89),Z4172,Z4172⟩⟩⟩,⟨⟨⟨Z289,Z5068,Z289,Z289⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5868,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2083,(R Z6786 u68 68),Z2083,Z2083⟩,⟨Z3009,(R (R Z7306 u11 11) u75 75),Z3009,Z3009⟩⟩,⟨⟨Z502,Z5264,Z502,Z502⟩,⟨(R u32 Z1523 32),Z6134,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2269 112),Z6911,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u118 Z3193 118),(R (R (R Z7395 u11 11) u75 75) u122 122),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z720,Z5547,Z720,Z720⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6376,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2404 48),(R (R Z7059 u11 11) u75 75),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3619,(R Z7633 u89 89),Z3619,Z3619⟩⟩,⟨⟨(R Z1091 u81 81),Z5728,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1950 u54 54),Z6640,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 (R u113 Z2714 113) 118),(R (R Z7187 u11 11) u75 75),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩,⟨Z4732,Z7735,Z4732,Z4732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4875,Z7775,(R u65 Z32 65)⟩,⟨(R u118 Z1139 118),Z5773,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1989,(R Z6723 u68 68),Z1989,Z1989⟩,⟨Z2787,Z7236,Z2787,Z2787⟩⟩,⟨⟨Z335,Z5139,Z335,Z335⟩,⟨(R u83 Z1404 83),(R Z5972 u68 68),(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2144,(R (R Z6826 u68 68) u122 122),Z2144,Z2144⟩,⟨(R Z3051 u115 115),(R (R Z7341 u11 11) u75 75),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z621,Z5336,Z621,Z621⟩,⟨(R u32 Z1576 32),Z6208,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2315,Z6951,Z2315,Z2315⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7451,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5585,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1814 u67 67) u115 115),Z6490,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2462 48),Z7109,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3764,Z7659,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z158,Z4942,Z7802,Z158⟩,⟨Z1190,Z5823,Z1190,Z1190⟩,⟨Z2019,(R Z6750 u68 68),Z2019,Z2019⟩,⟨(R Z2836 u115 115),Z7258,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z379,Z5182,Z379,Z379⟩,⟨(R u96 Z1456 96),(R (R Z6018 u68 68) u122 122),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2185 u122 122),(R Z6846 u68 68),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3105,(R (R (R Z7359 u11 11) u75 75) u122 122),Z3105,Z3105⟩⟩,⟨⟨Z660,Z5394,Z660,Z660⟩,⟨(R u32 Z1627 32),(R (R Z6262 u11 11) u75 75),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2341,Z7001,Z2341,Z2341⟩,⟨Z3397,(R Z7512 u89 89),Z3397,Z3397⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5644,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1856,Z6540,Z1856,Z1856⟩,⟨(R u112 Z2484 112),Z7131,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3875,(R Z7690 u89 89),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z261,Z5056,Z261,Z261⟩,⟨(R u96 Z1235 96),Z5851,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2048 48),(R (R (R Z6770 u11 11) u68 68) u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2936 113),(R Z7291 u122 122),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z486,Z5236,Z486,Z486⟩,⟨Z1507,Z6088,Z1507,Z1507⟩,⟨(R Z2239 u75 75),(R Z6880 u68 68),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3151,(R (R Z7377 u11 11) u75 75),Z3151,Z3151⟩⟩,⟨⟨Z694,Z5484,Z694,Z694⟩,⟨(R u96 Z1650 96),Z6316,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2375 112),Z7033,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3514,Z7537,Z3514,Z3514⟩⟩,⟨⟨Z1042,Z5701,Z1042,Z1042⟩,⟨Z1901,(R Z6592 u122 122),Z1901,Z1901⟩,⟨Z2671,(R (R Z7173 u11 11) u75 75),Z2671,Z2671⟩,⟨Z4384,(R Z7710 u89 89),Z4384,Z4384⟩⟩⟩,⟨⟨⟨Z293,Z5072,Z293,Z293⟩,⟨Z1316,Z5872,Z1316,Z1316⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z6794 u68 68),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R Z7311 u11 11) u75 75),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z506,Z5269,Z506,Z506⟩,⟨(R u32 Z1534 32),Z6144,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2279 112),(R (R Z6918 u11 11) u75 75),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3234,Z7402,Z3234,Z3234⟩⟩,⟨⟨Z738,Z5560,Z738,Z738⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z6396,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2408 48),(R (R Z7064 u11 11) u75 75),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3660,(R (R Z7640 u89 89) u122 122),Z3660,Z3660⟩⟩,⟨⟨Z1100,Z5733,Z1100,Z1100⟩,⟨Z1955,Z6660,Z1955,Z1955⟩,⟨(R u113 Z2724 113),Z7192,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z4757,Z7741,Z4757,Z4757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4897,Z7780,(R u65 Z68 65)⟩,⟨Z1148,Z5782,Z1148,Z1148⟩,⟨Z1996,(R Z6729 u68 68),Z1996,Z1996⟩,⟨Z2807,(R Z7240 u89 89),Z2807,Z2807⟩⟩,⟨⟨Z346,Z5144,Z346,Z346⟩,⟨(R u32 Z1425 32),(R Z5990 u68 68),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2158,(R (R Z6830 u68 68) u89 89),Z2158,Z2158⟩,⟨Z3067,(R (R (R Z7345 u11 11) u75 75) u89 89),Z3067,Z3067⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5363,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1582 32),Z6228,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2329,(R Z6979 u122 122),Z2329,Z2329⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7455,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5603,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1821,(R Z6504 u89 89),Z1821,Z1821⟩,⟨(R u112 Z2472 112),Z7114,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3829,(R Z7664 u122 122),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4984,(R Z7820 u122 122),(R u65 Z221 65)⟩,⟨Z1198,Z5827,Z1198,Z1198⟩,⟨Z2024,(R Z6755 u68 68),Z2024,Z2024⟩,⟨Z2846,Z7263,Z2846,Z2846⟩⟩,⟨⟨(R Z405 u68 68),Z5186,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨Z1471,(R Z6026 u68 68),Z1471,Z1471⟩,⟨Z2189,(R Z6852 u68 68),Z2189,Z2189⟩,⟨Z3121,(R (R Z7363 u11 11) u75 75),Z3121,Z3121⟩⟩,⟨⟨Z666,Z5411,Z666,Z666⟩,⟨(R u32 Z1633 32),(R (R Z6270 u11 11) u75 75),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2345,(R Z7006 u122 122),Z2345,Z2345⟩,⟨Z3434,(R Z7518 u89 89),Z3434,Z3434⟩⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5649,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R Z1867 u68 68),Z6556,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2516 113),Z7136,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3879,(R Z7695 u89 89),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5060,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1242 96),Z5859,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2064 112),(R (R (R Z6775 u11 11) u68 68) u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2962,(R (R Z7297 u11 11) u75 75),Z2962,Z2962⟩⟩,⟨⟨Z492,Z5247,Z492,Z492⟩,⟨(R Z1514 u89 89),Z6098,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u48 Z2248 48),Z6894,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3155,(R (R Z7382 u11 11) u75 75),Z3155,Z3155⟩⟩,⟨⟨Z703,Z5508,Z703,Z703⟩,⟨(R u96 Z1654 96),(R Z6340 u122 122),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2385 112),Z7043,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3533,(R Z7543 u122 122),Z3533,Z3533⟩⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5712,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1919,Z6604,Z1919,Z1919⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R Z7178 u11 11) u75 75),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z4564,(R (R Z7715 u89 89) u122 122),Z4564,Z4564⟩⟩⟩,⟨⟨⟨Z297,Z5095,Z297,Z297⟩,⟨Z1333,Z5922,Z1333,Z1333⟩,⟨Z2113,(R Z6798 u68 68),Z2113,Z2113⟩,⟨Z3029,(R (R Z7316 u11 11) u75 75),Z3029,Z3029⟩⟩,⟨⟨Z510,Z5288,Z510,Z510⟩,⟨(R u96 Z1548 96),Z6156,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2286 112),(R (R Z6923 u11 11) u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3250,(R Z7423 u89 89),Z3250,Z3250⟩⟩,⟨⟨Z748,Z5564,Z748,Z748⟩,⟨Z1751,(R Z6452 u89 89),Z1751,Z1751⟩,⟨(R u112 Z2429 112),Z7068,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3680,Z7644,Z3680,Z3680⟩⟩,⟨⟨Z1122,Z5746,Z1122,Z1122⟩,⟨Z1959,Z6696,Z1959,Z1959⟩,⟨(R u118 Z2764 118),Z7206,(R u118 Z2764 118),(R u118 Z2764 118)⟩,⟨Z4773,Z7746,Z4773,Z4773⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u68 68),Z4904,Z7786,(R Z87 u68 68)⟩,⟨(R u83 Z1175 83),Z5787,(R u83 Z1175 83),(R u83 Z1175 83)⟩,⟨Z2004,(R Z6738 u68 68),Z2004,Z2004⟩,⟨Z2821,(R (R Z7245 u89 89) u122 122),Z2821,Z2821⟩⟩,⟨⟨(R Z351 u67 67),Z5152,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1432 32),(R Z5998 u68 68),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2166,(R (R Z6835 u68 68) u89 89),Z2166,Z2166⟩,⟨Z3078,(R (R (R (R Z7350 u11 11) u75 75) u89 89) u122 122),Z3078,Z3078⟩⟩,⟨⟨Z650,Z5370,Z650,Z650⟩,⟨(R u96 Z1602 96),(R (R Z6238 u11 11) u75 75),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2333,(R Z6983 u89 89),Z2333,Z2333⟩,⟨Z3333,(R Z7476 u122 122),Z3333,Z3333⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5624,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1834,(R Z6520 u89 89),Z1834,Z1834⟩,⟨(R u112 Z2476 112),(R Z7118 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3859,(R Z7670 u122 122),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5014,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1210 32),Z5832,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2028,(R (R Z6761 u68 68) u122 122),Z2028,Z2028⟩,⟨(R Z2866 u54 54),Z7268,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R (R Z455 u75 75) u89 89),Z5197,(R (R Z455 u75 75) u89 89),(R (R Z455 u75 75) u89 89)⟩,⟨Z1483,Z6036,Z1483,Z1483⟩,⟨Z2218,(R Z6856 u68 68),Z2218,Z2218⟩,⟨Z3132,(R (R Z7368 u11 11) u75 75),Z3132,Z3132⟩⟩,⟨⟨Z670,Z5416,Z670,Z670⟩,⟨(R u32 Z1642 32),(R (R (R Z6284 u11 11) u75 75) u122 122),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2350 48),Z7010,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3455,Z7527,Z3455,Z3455⟩⟩,⟨⟨Z1005,Z5661,Z1005,Z1005⟩,⟨Z1871,Z6570,Z1871,Z1871⟩,⟨Z2645,Z7146,Z2645,Z2645⟩,⟨Z3886,(R Z7699 u89 89),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z282,Z5064,Z282,Z282⟩,⟨Z1255,Z5864,Z1255,Z1255⟩,⟨(R u112 Z2071 112),(R Z6779 u68 68),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R Z7301 u11 11) u75 75),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z498,Z5260,Z498,Z498⟩,⟨(R Z1518 u89 89),Z6112,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨(R u48 Z2255 48),(R Z6906 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3164,(R (R Z7387 u11 11) u75 75),Z3164,Z3164⟩⟩,⟨⟨Z707,Z5520,Z707,Z707⟩,⟨(R u96 Z1658 96),Z6364,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2389 112),(R (R Z7054 u11 11) u75 75),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3615,Z7553,Z3615,Z3615⟩⟩,⟨⟨Z1083,Z5716,Z1083,Z1083⟩,⟨Z1924,(R Z6620 u122 122),Z1924,Z1924⟩,⟨(R Z2679 u115 115),(R (R Z7182 u11 11) u75 75),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z4596,(R (R Z7720 u89 89) u122 122),Z4596,Z4596⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z5110,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R (R Z1355 u89 89) u122 122),(R Z5943 u122 122),(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨Z2121,(R (R Z6803 u68 68) u122 122),Z2121,Z2121⟩,⟨Z3037,(R (R (R Z7332 u11 11) u75 75) u89 89),Z3037,Z3037⟩⟩,⟨⟨(R Z590 u11 11),Z5303,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1558 96),Z6164,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2300,(R (R Z6928 u11 11) u75 75),Z2300,Z2300⟩,⟨Z3255,(R Z7434 u89 89),Z3255,Z3255⟩⟩,⟨⟨Z766,Z5575,Z766,Z766⟩,⟨(R Z1762 u114 114),Z6462,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u112 Z2434 112),Z7086,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3715,Z7650,Z3715,Z3715⟩⟩,⟨⟨(R u118 Z1128 118),Z5751,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u118 Z1966 118),Z6712,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2775 118),(R Z7212 u122 122),(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z4816,Z7752,Z4816,Z4816⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4863,Z7772,(R u65 Z23 65)⟩,⟨(R u118 Z1134 118),Z5766,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1972,(R (R Z6720 u68 68) u89 89),Z1972,Z1972⟩,⟨(R u118 (R Z2783 u114 114) 118),Z7231,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨Z320,Z5133,Z320,Z320⟩,⟨Z1360,(R Z5964 u68 68),Z1360,Z1360⟩,⟨Z2134,(R Z6821 u68 68),Z2134,Z2134⟩,⟨(R Z3047 u115 115),(R (R Z7337 u11 11) u75 75),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z5311,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨(R u32 Z1573 32),Z6188,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2312,(R Z6935 u89 89),Z2312,Z2312⟩,⟨Z3262,Z7446,Z3262,Z3262⟩⟩,⟨⟨Z777,Z5582,Z777,Z777⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R Z6482 u122 122),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2457 48),Z7093,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3761,Z7656,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u3 Z147 3),Z4926,Z7799,(R u3 Z147 3)⟩,⟨(R u83 Z1186 83),Z5813,(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨Z2015,(R Z6746 u68 68),Z2015,Z2015⟩,⟨Z2833,Z7250,Z2833,Z2833⟩⟩,⟨⟨Z365,Z5167,Z365,Z365⟩,⟨(R u96 Z1450 96),(R Z6008 u68 68),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2180,(R Z6841 u68 68),Z2180,Z2180⟩,⟨(R Z3101 u122 122),(R (R Z7355 u11 11) u75 75),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z656,Z5389,Z656,Z656⟩,⟨(R u96 Z1607 96),(R (R Z6254 u11 11) u75 75),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2338,Z6992,Z2338,Z2338⟩,⟨Z3393,Z7508,Z3393,Z3393⟩⟩,⟨⟨Z926,Z5635,Z926,Z926⟩,⟨Z1847,Z6534,Z1847,Z1847⟩,⟨(R u112 Z2481 112),(R Z7127 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3864,(R Z7686 u122 122),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5041,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u32 Z1221 32),Z5842,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2044 48),(R (R (R Z6767 u11 11) u68 68) u75 75),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2891,(R Z7275 u122 122),Z2891,Z2891⟩⟩,⟨⟨Z478,Z5225,Z478,Z478⟩,⟨Z1501,Z6054,Z1501,Z1501⟩,⟨Z2236,(R Z6863 u68 68),Z2236,Z2236⟩,⟨Z3143,(R (R (R Z7374 u11 11) u75 75) u122 122),Z3143,Z3143⟩⟩,⟨⟨Z679,Z5453,Z679,Z679⟩,⟨(R u96 Z1647 96),Z6304,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2362 48),(R Z7019 u122 122),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3463,Z7533,Z3463,Z3463⟩⟩,⟨⟨(R u83 Z1022 83),Z5684,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6580,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z7159,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z4212,(R Z7706 u89 89),Z4212,Z4212⟩⟩⟩,⟨⟨⟨Z290,Z5069,Z290,Z290⟩,⟨Z1307,Z5869,Z1307,Z1307⟩,⟨Z2084,(R Z6787 u68 68),Z2084,Z2084⟩,⟨Z3018,(R (R Z7308 u11 11) u75 75),Z3018,Z3018⟩⟩,⟨⟨Z503,Z5265,Z503,Z503⟩,⟨(R u32 Z1531 32),Z6136,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2273 112),(R Z6914 u122 122),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u118 Z3204 118),(R (R (R Z7396 u11 11) u75 75) u122 122),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨Z721,Z5548,Z721,Z721⟩,⟨Z1712,Z6380,Z1712,Z1712⟩,⟨(R u48 Z2405 48),(R (R Z7060 u11 11) u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3620,(R Z7634 u89 89),Z3620,Z3620⟩⟩,⟨⟨(R Z1093 u81 81),Z5729,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1951,(R Z6644 u122 122),Z1951,Z1951⟩,⟨(R u113 Z2718 113),Z7188,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z4741,(R Z7738 u122 122),Z4741,Z4741⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z4882,Z7776,(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R u118 Z1140 118),Z5778,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1990,(R Z6724 u68 68),Z1990,Z1990⟩,⟨Z2795,Z7237,Z2795,Z2795⟩⟩,⟨⟨Z336,Z5140,Z336,Z336⟩,⟨(R (R Z1409 u75 75) u89 89),(R Z5976 u68 68),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2145,(R Z6827 u68 68),Z2145,Z2145⟩,⟨Z3052,(R (R Z7342 u11 11) u75 75),Z3052,Z3052⟩⟩,⟨⟨Z622,Z5337,Z622,Z622⟩,⟨(R u32 Z1578 32),Z6212,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2326,Z6973,Z2326,Z2326⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7452,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5586,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1815 u67 67) u115 115),Z6492,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2466 48),Z7110,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3826,Z7660,Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z159,Z4969,Z7804,Z159⟩,⟨(R u83 Z1191 83),Z5824,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z2020,(R Z6752 u68 68),Z2020,Z2020⟩,⟨(R Z2838 u115 115),Z7259,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z382,Z5183,Z382,Z382⟩,⟨(R u96 Z1457 96),(R (R Z6020 u68 68) u122 122),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2186 u122 122),(R Z6847 u68 68),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3108,(R (R Z7360 u11 11) u75 75),Z3108,Z3108⟩⟩,⟨⟨Z663,Z5395,Z663,Z663⟩,⟨(R u32 Z1628 32),(R (R Z6264 u11 11) u75 75),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2342,Z7002,Z2342,Z2342⟩,⟨Z3399,(R Z7513 u89 89),Z3399,Z3399⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5645,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1858,Z6544,Z1858,Z1858⟩,⟨(R u112 Z2485 112),Z7133,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3876,(R Z7691 u89 89),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z262,Z5057,Z262,Z262⟩,⟨(R u96 Z1236 96),Z5852,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2050 48),(R (R (R Z6771 u11 11) u68 68) u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2942 u89 89) u122 122),(R (R Z7293 u11 11) u75 75),(R (R Z2942 u89 89) u122 122),(R (R Z2942 u89 89) u122 122)⟩⟩,⟨⟨Z488,Z5240,Z488,Z488⟩,⟨Z1508,(R Z6090 u122 122),Z1508,Z1508⟩,⟨(R Z2240 u75 75),(R (R Z6881 u68 68) u122 122),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3152,(R (R Z7379 u11 11) u75 75),Z3152,Z3152⟩⟩,⟨⟨Z695,Z5487,Z695,Z695⟩,⟨(R u96 Z1651 96),Z6320,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2376 112),(R Z7035 u122 122),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3515,Z7538,Z3515,Z3515⟩⟩,⟨⟨Z1044,Z5704,Z1044,Z1044⟩,⟨Z1906,Z6596,Z1906,Z1906⟩,⟨Z2672,(R (R Z7174 u11 11) u75 75),Z2672,Z2672⟩,⟨Z4512,(R Z7711 u89 89),Z4512,Z4512⟩⟩⟩,⟨⟨⟨Z294,Z5077,Z294,Z294⟩,⟨Z1317,Z5879,Z1317,Z1317⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R Z6795 u68 68) u89 89),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R Z7312 u11 11) u75 75),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z507,Z5272,Z507,Z507⟩,⟨(R u32 Z1535 32),Z6146,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2280 112),(R (R Z6920 u11 11) u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3235,Z7403,Z3235,Z3235⟩⟩,⟨⟨Z739,Z5561,Z739,Z739⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z6398,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2410 48),(R (R (R Z7065 u11 11) u75 75) u122 122),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3672,(R Z7641 u89 89),Z3672,Z3672⟩⟩,⟨⟨Z1101,Z5743,Z1101,Z1101⟩,⟨(R u118 Z1956 118),(R Z6664 u122 122),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u113 Z2725 113),(R Z7199 u122 122),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z4758,Z7742,Z4758,Z4758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4900,Z7781,(R u65 Z69 65)⟩,⟨Z1152,Z5784,Z1152,Z1152⟩,⟨Z1997,(R Z6730 u68 68),Z1997,Z1997⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z7241 u89 89),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R Z347 u67 67),Z5145,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1426 32),(R Z5992 u68 68),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2159,(R (R Z6831 u68 68) u89 89),Z2159,Z2159⟩,⟨Z3074,(R (R (R Z7346 u11 11) u75 75) u89 89),Z3074,Z3074⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5365,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1599 96),Z6232,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2330,Z6980,Z2330,Z2330⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7458 u122 122),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5614,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1822,(R Z6506 u89 89),Z1822,Z1822⟩,⟨(R u112 Z2473 112),(R Z7115 u122 122),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3830,Z7665,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5001,Z7829,(R u65 Z225 65)⟩,⟨Z1201,Z5829,Z1201,Z1201⟩,⟨Z2025,(R Z6756 u68 68),Z2025,Z2025⟩,⟨Z2847,Z7264,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z437 65),Z5189,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1476,(R Z6028 u68 68),Z1476,Z1476⟩,⟨Z2203,(R (R Z6853 u68 68) u122 122),Z2203,Z2203⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R Z7364 u11 11) u75 75),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z667,Z5413,Z667,Z667⟩,⟨(R u32 Z1636 32),(R (R Z6272 u11 11) u75 75),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2346,Z7007,Z2346,Z2346⟩,⟨Z3437,Z7522,Z3437,Z3437⟩⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5651,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R Z1868 u68 68),(R Z6560 u122 122),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u113 Z2518 113),Z7137,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3880,(R Z7696 u89 89),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z276,Z5061,Z276,Z276⟩,⟨(R u96 Z1244 96),Z5861,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2065 112),(R (R (R (R Z6776 u11 11) u68 68) u75 75) u122 122),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2965,(R (R Z7298 u11 11) u75 75),Z2965,Z2965⟩⟩,⟨⟨Z495,Z5253,Z495,Z495⟩,⟨(R Z1515 u89 89),Z6104,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2249 48),(R Z6898 u122 122),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3156,(R (R Z7384 u11 11) u75 75),Z3156,Z3156⟩⟩,⟨⟨Z704,Z5514,Z704,Z704⟩,⟨(R u96 Z1655 96),Z6344,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2386 112),Z7046,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3534,Z7545,Z3534,Z3534⟩⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5713,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1920,Z6606,Z1920,Z1920⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z7179 u11 11) u75 75),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z4568,(R Z7716 u89 89),Z4568,Z4568⟩⟩⟩,⟨⟨⟨Z298,Z5097,Z298,Z298⟩,⟨Z1347,Z5930,Z1347,Z1347⟩,⟨Z2115,(R Z6799 u68 68),Z2115,Z2115⟩,⟨Z3031,(R (R (R Z7317 u11 11) u75 75) u122 122),Z3031,Z3031⟩⟩,⟨⟨Z511,Z5291,Z511,Z511⟩,⟨(R u96 Z1549 96),(R Z6158 u122 122),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2287 112),(R (R Z6924 u11 11) u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3251,Z7424,Z3251,Z3251⟩⟩,⟨⟨(R Z749 u11 11),Z5565,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1753,Z6456,Z1753,Z1753⟩,⟨(R u112 Z2431 112),Z7073,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3684,Z7645,Z3684,Z3684⟩⟩,⟨⟨(R u118 Z1125 118),Z5747,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u118 Z1960 118),Z6700,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 Z2769 118),Z7207,(R u118 Z2769 118),(R u118 Z2769 118)⟩,⟨Z4774,Z7747,Z4774,Z4774⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z4910,(R Z7791 u122 122),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1177,Z5788,Z1177,Z1177⟩,⟨Z2007,(R Z6740 u68 68),Z2007,Z2007⟩,⟨Z2822,(R Z7246 u89 89),Z2822,Z2822⟩⟩,⟨⟨(R Z352 u67 67),Z5156,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1440 96),(R Z6000 u68 68),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2167,(R (R (R Z6836 u68 68) u89 89) u122 122),Z2167,Z2167⟩,⟨Z3086,(R (R (R Z7351 u11 11) u75 75) u89 89),Z3086,Z3086⟩⟩,⟨⟨Z651,Z5371,Z651,Z651⟩,⟨(R u96 Z1603 96),(R (R Z6246 u11 11) u75 75),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2334,(R Z6984 u89 89),Z2334,Z2334⟩,⟨Z3335,Z7488,Z3335,Z3335⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5628,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1843,(R (R Z6524 u89 89) u122 122),Z1843,Z1843⟩,⟨(R u112 Z2477 112),(R Z7119 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3860,Z7672,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5016,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u32 Z1215 32),Z5833,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2029,(R Z6762 u68 68),Z2029,Z2029⟩,⟨(R u118 Z2867 118),(R Z7269 u122 122),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z459,Z5203,Z459,Z459⟩,⟨Z1484,(R (R Z6038 u11 11) u75 75),Z1484,Z1484⟩,⟨Z2223,(R Z6857 u68 68),Z2223,Z2223⟩,⟨Z3134,(R (R Z7369 u11 11) u75 75),Z3134,Z3134⟩⟩,⟨⟨Z671,Z5417,Z671,Z671⟩,⟨(R u96 Z1643 96),(R (R Z6286 u11 11) u75 75),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2351 48),Z7012,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3456,(R Z7528 u122 122),Z3456,Z3456⟩⟩,⟨⟨(R Z1014 u19 19),Z5662,(R Z1014 u19 19),(R Z1014 u19 19)⟩,⟨Z1873,Z6572,Z1873,Z1873⟩,⟨Z2646,Z7150,Z2646,Z2646⟩,⟨Z4012,(R Z7701 u89 89),Z4012,Z4012⟩⟩⟩,⟨⟨⟨Z283,Z5065,Z283,Z283⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5865,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨(R u112 Z2073 112),(R (R Z6782 u68 68) u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2999,(R (R Z7303 u11 11) u75 75),Z2999,Z2999⟩⟩,⟨⟨Z499,Z5261,Z499,Z499⟩,⟨(R u32 Z1520 32),Z6114,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2259 48),Z6908,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3182 u54 54),(R (R (R Z7392 u11 11) u75 75) u122 122),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z714,Z5534,Z714,Z714⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6366,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2390 112),(R (R Z7056 u11 11) u75 75),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3616,(R Z7561 u122 122),Z3616,Z3616⟩⟩,⟨⟨Z1084,Z5720,Z1084,Z1084⟩,⟨Z1931,Z6624,Z1931,Z1931⟩,⟨(R u118 (R u113 Z2708 113) 118),(R (R Z7184 u11 11) u75 75),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,⟨Z4620,(R (R Z7727 u89 89) u122 122),Z4620,Z4620⟩⟩⟩,⟨⟨⟨Z308,Z5116,Z308,Z308⟩,⟨(R (R Z1356 u89 89) u122 122),Z5951,(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨Z2128,(R Z6804 u68 68),Z2128,Z2128⟩,⟨Z3038,(R (R Z7333 u11 11) u75 75),Z3038,Z3038⟩⟩,⟨⟨Z591,Z5304,Z591,Z591⟩,⟨(R u96 Z1559 96),Z6168,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2306,(R (R (R Z6929 u11 11) u75 75) u122 122),Z2306,Z2306⟩,⟨Z3256,(R Z7435 u89 89),Z3256,Z3256⟩⟩,⟨⟨(R Z772 u75 75),Z5578,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R Z1763 u114 114),Z6464,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u112 Z2435 112),Z7087,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3716,Z7651,Z3716,Z3716⟩⟩,⟨⟨Z1129,Z5752,Z1129,Z1129⟩,⟨(R u118 Z1967 118),(R Z6714 u68 68),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 Z2776 118),(R Z7227 u89 89),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z4831,Z7753,Z4831,Z4831⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4867,(R Z7773 u122 122),(R u65 Z28 65)⟩,⟨(R u118 Z1137 118),Z5767,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1977,(R Z6721 u68 68),Z1977,Z1977⟩,⟨(R u118 (R Z2785 u114 114) 118),Z7234,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z330,Z5137,Z330,Z330⟩,⟨(R (R Z1385 u11 11) u19 19),(R (R (R Z5966 u11 11) u68 68) u75 75),(R (R Z1385 u11 11) u19 19),(R (R Z1385 u11 11) u19 19)⟩,⟨Z2135,(R Z6822 u68 68),Z2135,Z2135⟩,⟨(R Z3049 u115 115),(R (R Z7339 u11 11) u75 75),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R Z617 u68 68),Z5312,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u32 Z1574 32),Z6200,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2313,(R Z6943 u122 122),Z2313,Z2313⟩,⟨Z3264,Z7447,Z3264,Z3264⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5583,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1796,(R Z6484 u122 122),Z1796,Z1796⟩,⟨(R u48 Z2458 48),Z7094,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3762,(R Z7657 u122 122),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u3 Z149 3),Z4927,(R Z7800 u122 122),(R u3 Z149 3)⟩,⟨(R u83 Z1187 83),Z5815,(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨Z2016,(R (R (R Z6748 u11 11) u68 68) u75 75),Z2016,Z2016⟩,⟨(R Z2834 u115 115),(R Z7254 u122 122),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z377,Z5173,Z377,Z377⟩,⟨(R u96 Z1451 96),(R Z6014 u68 68),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2183 u122 122),(R Z6842 u68 68),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3103,(R (R Z7356 u11 11) u75 75),Z3103,Z3103⟩⟩,⟨⟨Z657,Z5391,Z657,Z657⟩,⟨(R u96 Z1608 96),(R (R Z6258 u11 11) u75 75),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2339,Z6995,Z2339,Z2339⟩,⟨Z3394,Z7510,Z3394,Z3394⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5637,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1850,Z6535,Z1850,Z1850⟩,⟨(R u112 Z2482 112),Z7129,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3873,(R Z7688 u89 89),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z244,Z5053,Z244,Z244⟩,⟨(R u96 Z1229 96),Z5846,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2045 48),(R (R (R (R Z6768 u11 11) u68 68) u75 75) u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2930 113),(R Z7280 u122 122),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5227,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨Z1502,Z6068,Z1502,Z1502⟩,⟨(R Z2237 u75 75),(R Z6868 u68 68),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3145,(R (R Z7375 u11 11) u75 75),Z3145,Z3145⟩⟩,⟨⟨Z680,Z5459,Z680,Z680⟩,⟨(R u96 Z1648 96),(R Z6308 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2363 48),Z7021,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3465,Z7535,Z3465,Z3465⟩⟩,⟨⟨(R u83 Z1024 83),Z5692,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨Z1899,Z6588,Z1899,Z1899⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7168,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z4216,(R Z7708 u89 89),Z4216,Z4216⟩⟩⟩,⟨⟨⟨Z291,Z5070,Z291,Z291⟩,⟨Z1312,Z5870,Z1312,Z1312⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R Z6790 u68 68) u122 122),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z7309 u11 11) u75 75) u89 89),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z504,Z5266,Z504,Z504⟩,⟨(R u32 Z1532 32),Z6138,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2274 112),Z6916,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3207 u122 122),(R (R Z7397 u11 11) u75 75),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z723,Z5550,Z723,Z723⟩,⟨Z1723,Z6388,Z1723,Z1723⟩,⟨(R u48 Z2406 48),(R (R Z7061 u11 11) u75 75),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3654,(R Z7635 u89 89),Z3654,Z3654⟩⟩,⟨⟨(R Z1094 u81 81),Z5730,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R u118 Z1953 118),Z6648,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u113 Z2719 113),Z7190,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z4744,Z7739,Z4744,Z4744⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4888,Z7778,(R u65 Z66 65)⟩,⟨(R u118 Z1141 118),Z5780,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1992,(R Z6725 u68 68),Z1992,Z1992⟩,⟨Z2796,(R Z7238 u89 89),Z2796,Z2796⟩⟩,⟨⟨Z341,Z5141,Z341,Z341⟩,⟨(R u32 Z1419 32),(R Z5982 u68 68),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2146,(R Z6828 u68 68),Z2146,Z2146⟩,⟨Z3054,(R (R (R Z7343 u11 11) u75 75) u89 89),Z3054,Z3054⟩⟩,⟨⟨Z628,Z5349,Z628,Z628⟩,⟨(R u32 Z1580 32),Z6220,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2327,Z6975,Z2327,Z2327⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7453,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5597,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6496 u89 89),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2468 48),Z7111,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3827,Z7661,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z160,Z4980,(R Z7805 u122 122),Z160⟩,⟨(R u83 Z1192 83),Z5825,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z2021,(R (R Z6753 u68 68) u89 89),Z2021,Z2021⟩,⟨(R Z2839 u115 115),Z7261,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z383,Z5184,Z383,Z383⟩,⟨(R u96 Z1458 96),(R Z6022 u68 68),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2187 u122 122),(R Z6848 u68 68),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3109,(R (R Z7361 u11 11) u75 75),Z3109,Z3109⟩⟩,⟨⟨Z664,Z5396,Z664,Z664⟩,⟨(R u32 Z1629 32),(R (R Z6266 u11 11) u75 75),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2343,Z7003,Z2343,Z2343⟩,⟨Z3432,(R Z7514 u89 89),Z3432,Z3432⟩⟩,⟨⟨(R u83 Z967 83),Z5646,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1865,Z6546,Z1865,Z1865⟩,⟨(R u112 Z2487 112),(R Z7134 u122 122),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3877,(R Z7693 u89 89),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z263,Z5058,Z263,Z263⟩,⟨(R u96 Z1238 96),Z5855,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2058 112),(R (R (R Z6772 u11 11) u68 68) u75 75),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2958,(R (R Z7295 u11 11) u75 75),Z2958,Z2958⟩⟩,⟨⟨Z489,Z5242,Z489,Z489⟩,⟨Z1512,(R Z6092 u122 122),Z1512,Z1512⟩,⟨(R Z2241 u75 75),(R (R Z6885 u11 11) u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3153,(R (R (R Z7380 u11 11) u75 75) u122 122),Z3153,Z3153⟩⟩,⟨⟨Z697,Z5505,Z697,Z697⟩,⟨(R u96 Z1652 96),Z6328,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2377 112),(R (R Z7037 u11 11) u75 75),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3528,Z7539,Z3528,Z3528⟩⟩,⟨⟨(R (R (R Z1064 u17 17) u53 53) u149 149),Z5706,(R (R (R Z1064 u17 17) u53 53) u149 149),(R (R (R Z1064 u17 17) u53 53) u149 149)⟩,⟨Z1911,Z6600,Z1911,Z1911⟩,⟨Z2673,(R (R Z7176 u11 11) u75 75),Z2673,Z2673⟩,⟨Z4536,(R Z7712 u89 89),Z4536,Z4536⟩⟩⟩,⟨⟨⟨Z295,Z5083,Z295,Z295⟩,⟨Z1327,Z5882,Z1327,Z1327⟩,⟨Z2110,(R Z6796 u68 68),Z2110,Z2110⟩,⟨Z3026,(R (R Z7313 u11 11) u75 75),Z3026,Z3026⟩⟩,⟨⟨Z508,Z5280,Z508,Z508⟩,⟨(R u96 Z1546 96),Z6148,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2281 112),(R (R (R Z6921 u11 11) u75 75) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3236,Z7404,Z3236,Z3236⟩⟩,⟨⟨Z740,Z5562,Z740,Z740⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z6400,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2411 48),(R (R Z7066 u11 11) u75 75),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3675,(R Z7642 u89 89),Z3675,Z3675⟩⟩,⟨⟨(R Z1119 u54 54),Z5744,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1957,Z6672,Z1957,Z1957⟩,⟨(R u113 Z2726 113),Z7201,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z4761,Z7744,Z4761,Z4761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4902,Z7783,(R u65 Z70 65)⟩,⟨Z1163,Z5785,Z1163,Z1163⟩,⟨Z1999,(R (R (R Z6732 u11 11) u68 68) u75 75),Z1999,Z1999⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z7242 u89 89),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R Z348 u67 67),Z5146,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1430 32),(R Z5994 u68 68),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2162,(R (R Z6832 u68 68) u89 89),Z2162,Z2162⟩,⟨Z3075,(R (R (R Z7347 u11 11) u75 75) u89 89),Z3075,Z3075⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5368,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1600 96),(R (R Z6234 u11 11) u75 75),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2331,Z6981,Z2331,Z2331⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7460,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z883,Z5616,Z883,Z883⟩,⟨Z1827,(R Z6508 u89 89),Z1827,Z1827⟩,⟨(R u112 Z2474 112),Z7116,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3831,Z7666,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5002,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u32 Z1203 32),Z5830,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2026,(R Z6757 u68 68),Z2026,Z2026⟩,⟨(R Z2864 u54 54),Z7265,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R u65 Z441 65),Z5191,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1480,Z6030,Z1480,Z1480⟩,⟨(R Z2214 u11 11),(R Z6854 u68 68),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R Z7366 u11 11) u75 75),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z668,Z5414,Z668,Z668⟩,⟨(R u32 Z1639 32),(R (R (R Z6282 u11 11) u75 75) u122 122),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2347,Z7008,Z2347,Z2347⟩,⟨Z3439,Z7523,Z3439,Z3439⟩⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5652,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨(R Z1869 u68 68),Z6564,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z7139,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩,⟨Z3881,(R Z7697 u89 89),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z277,Z5062,Z277,Z277⟩,⟨(R u96 Z1245 96),Z5862,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2067 112),(R (R (R Z6777 u11 11) u68 68) u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R Z7299 u11 11) u75 75),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z496,Z5258,Z496,Z496⟩,⟨Z1516,(R (R Z6106 u11 11) u75 75),Z1516,Z1516⟩,⟨(R u48 Z2253 48),Z6900,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3157,(R (R (R Z7385 u11 11) u75 75) u122 122),Z3157,Z3157⟩⟩,⟨⟨Z705,Z5518,Z705,Z705⟩,⟨(R u96 Z1656 96),Z6348,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2387 112),(R Z7050 u122 122),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3566,(R Z7549 u122 122),Z3566,Z3566⟩⟩,⟨⟨Z1070,Z5714,Z1070,Z1070⟩,⟨Z1922,Z6608,Z1922,Z1922⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R Z7180 u11 11) u75 75),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z4576,(R Z7717 u89 89),Z4576,Z4576⟩⟩⟩,⟨⟨⟨Z299,Z5100,Z299,Z299⟩,⟨Z1350,Z5938,Z1350,Z1350⟩,⟨Z2116,(R Z6800 u68 68),Z2116,Z2116⟩,⟨Z3032,(R (R Z7318 u11 11) u75 75),Z3032,Z3032⟩⟩,⟨⟨Z565,Z5293,Z565,Z565⟩,⟨(R u96 Z1556 96),(R Z6160 u122 122),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2292,(R (R Z6925 u11 11) u75 75),Z2292,Z2292⟩,⟨Z3252,Z7425,Z3252,Z3252⟩⟩,⟨⟨Z764,Z5569,Z764,Z764⟩,⟨(R Z1759 u114 114),Z6458,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2432 112),Z7083,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3708,Z7648,Z3708,Z3708⟩⟩,⟨⟨Z1126,Z5748,Z1126,Z1126⟩,⟨(R u118 Z1962 118),(R Z6704 u122 122),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2770 118),Z7208,(R u118 Z2770 118),(R u118 Z2770 118)⟩,⟨Z4779,Z7748,Z4779,Z4779⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z4911,Z7793,(R u3 (R u1 Z92 1) 3)⟩,⟨(R u83 Z1180 83),Z5795,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z2009,(R Z6741 u68 68),Z2009,Z2009⟩,⟨Z2823,(R Z7247 u89 89),Z2823,Z2823⟩⟩,⟨⟨Z353,Z5158,Z353,Z353⟩,⟨(R u96 Z1444 96),(R Z6002 u68 68),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2169,(R (R Z6837 u68 68) u89 89),Z2169,Z2169⟩,⟨Z3087,(R (R (R Z7352 u11 11) u75 75) u89 89),Z3087,Z3087⟩⟩,⟨⟨Z652,Z5372,Z652,Z652⟩,⟨(R u96 Z1604 96),(R (R Z6248 u11 11) u75 75),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2335,(R Z6985 u89 89),Z2335,Z2335⟩,⟨Z3337,Z7503,Z3337,Z3337⟩⟩,⟨⟨Z920,Z5629,Z920,Z920⟩,⟨Z1844,(R Z6528 u89 89),Z1844,Z1844⟩,⟨(R u112 Z2478 112),(R Z7120 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3861,(R Z7675 u122 122),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5020,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1216 32),Z5834,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2032 48),(R Z6763 u68 68),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u118 Z2869 118),Z7270,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z471,Z5211,Z471,Z471⟩,⟨Z1485,(R (R Z6040 u11 11) u75 75),Z1485,Z1485⟩,⟨Z2226,(R (R Z6860 u68 68) u122 122),Z2226,Z2226⟩,⟨Z3137,(R (R Z7370 u11 11) u75 75),Z3137,Z3137⟩⟩,⟨⟨Z676,Z5423,Z676,Z676⟩,⟨(R u96 Z1644 96),(R (R Z6288 u11 11) u75 75),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2352 48),(R Z7013 u122 122),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3458,Z7530,Z3458,Z3458⟩⟩,⟨⟨(R u83 Z1016 83),Z5671,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z6574,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨Z2647,Z7152,Z2647,Z2647⟩,⟨Z4124,(R (R Z7702 u89 89) u122 122),Z4124,Z4124⟩⟩⟩,⟨⟨⟨Z286,Z5066,Z286,Z286⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5866,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u112 Z2074 112),(R Z6783 u68 68),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3005,(R (R (R Z7304 u11 11) u75 75) u122 122),Z3005,Z3005⟩⟩,⟨⟨Z500,Z5262,Z500,Z500⟩,⟨(R u32 Z1521 32),Z6130,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2260 48),Z6909,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3184 u54 54),(R (R Z7393 u11 11) u75 75),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z718,Z5537,Z718,Z718⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6368,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2402 48),(R (R (R Z7057 u11 11) u75 75) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3617,Z7562,Z3617,Z3617⟩⟩,⟨⟨(R Z1089 u81 81),Z5724,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R Z1945 u54 54),Z6628,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R (R (R Z7185 u11 11) u75 75) u122 122),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,⟨Z4720,Z7733,Z4720,Z4720⟩⟩⟩,⟨⟨⟨Z309,Z5120,Z309,Z309⟩,⟨(R (R Z1357 u89 89) u122 122),(R Z5954 u68 68),(R (R Z1357 u89 89) u122 122),(R (R Z1357 u89 89) u122 122)⟩,⟨Z2130,(R Z6805 u68 68),Z2130,Z2130⟩,⟨Z3041,(R (R Z7334 u11 11) u75 75),Z3041,Z3041⟩⟩,⟨⟨(R (R Z612 u68 68) u75 75),Z5305,(R (R Z612 u68 68) u75 75),(R (R Z612 u68 68) u75 75)⟩,⟨(R u96 Z1560 96),(R (R Z6170 u11 11) u75 75),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2308,(R (R Z6930 u11 11) u75 75),Z2308,Z2308⟩,⟨Z3258,(R Z7438 u89 89),Z3258,Z3258⟩⟩,⟨⟨(R Z773 u75 75),Z5579,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1765,Z6468,Z1765,Z1765⟩,⟨(R u112 Z2436 112),Z7088,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3758,Z7652,Z3758,Z3758⟩⟩,⟨⟨(R u118 Z1130 118),Z5760,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1968,(R (R (R Z6715 u11 11) u68 68) u75 75),Z1968,Z1968⟩,⟨(R u118 Z2780 118),Z7228,(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z4848,Z7765,Z4848,Z4848⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32131 ok32131)
