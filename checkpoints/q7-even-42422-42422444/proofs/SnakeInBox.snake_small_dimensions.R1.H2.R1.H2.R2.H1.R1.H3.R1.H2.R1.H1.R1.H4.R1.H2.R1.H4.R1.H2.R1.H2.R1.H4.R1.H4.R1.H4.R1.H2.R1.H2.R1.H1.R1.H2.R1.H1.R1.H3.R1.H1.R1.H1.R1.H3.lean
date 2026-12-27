import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s27043 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 963880282359513160) (lf 1138823) (lf 1138823)) (node (lf 11363716799950966136868) (lf 9003074032256896827400) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 6241869901) (lf 13557252170) (lf 6241869901) (lf 6241869901)) (node (lf 3522857) (lf 1126029663308562540) (lf 3522857) (lf 3522857))) (node (node (lf 113810124972175) (lf 9298077833243826683932) (lf 113810124972175) (lf 113810124972175)) (node (lf 8389107741) (lf 115458116501516) (lf 8389107741) (lf 8389107741)) (node (lf 1117020816129196200) (lf 90170288586788) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3178857)) (node (node (lf 1288063580436160526) (lf 9298239994716249522262) (lf 1288063580436160526) (lf 1288063580436160526)) (node (lf 8486466157489704943750) (lf 738668406764765198) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13724936101522781667380) (lf 1107975676205809700) (lf 13724936101522781667380) (lf 13724936101522781667380)) (lf 734172511369134104)) (node (node (lf 59926403964965) (lf 111059801817096) (lf 59926403964965) (lf 59926403964965)) (node (lf 113813078204559) (lf 16778428538) (lf 113813078204559) (lf 113813078204559)) (node (lf 139105067245757) (lf 1098989367538040874) (lf 139105067245757) (lf 139105067245757)) (lf 1134999476013858856))) (node (node (node (lf 1188989886728962057) (lf 981897979403911246) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 7986405415) (lf 81373256040460) (lf 7986405415) (lf 7986405415)) (node (lf 8523604047) (lf 13153894438) (lf 8523604047) (lf 8523604047)) (lf 3473729)) (node (node (lf 79724190736521) (lf 7896134291938117009438) (lf 79724190736521) (lf 79724190736521)) (node (lf 4228309023) (lf 945866981818056716) (lf 4228309023) (lf 4228309023)) (node (lf 137454793089226) (lf 135250265948198) (lf 137454793089226) (lf 137454793089226)) (lf 3506545)) (node (node (lf 1315079681447624741) (lf 13288611910) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 128106595147913) (lf 1098956382188912654) (lf 128106595147913) (lf 128106595147913)) (node (lf 65428660084791) (lf 1098993768806121508) (lf 65428660084791) (lf 65428660084791)) (lf 1116982327987077144)) (node (node (lf 1433647) (lf 738665108229881864) (lf 1433647) (lf 1433647)) (node (lf 119861130453186) (lf 115459727982628) (lf 119861130453186) (lf 119861130453186)) (node (lf 3416479) (lf 1126035154961088554) (lf 3416479) (lf 3416479)) (lf 94568939765804))) (node (node (node (lf 10403045515) (lf 136350381621368) (lf 10403045515) (lf 10403045515)) (node (lf 3825541145) (lf 738675010679635980) (lf 3825541145) (lf 3825541145)) (node (lf 860263) (lf 16509747242) (lf 860263) (lf 860263)) (lf 3490121)) (node (node (lf 1261038684137005064) (lf 819747499614322728) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 96718788214909369626001440) (lf 81373390225422) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 139104127393965) (lf 1126007669317910596) (lf 139104127393965) (lf 139104127393965)) (lf 3375485)) (node (node (lf 1324114369164197927) (lf 7453115184498247565320) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 8634058124478159274122) (lf 8707754993589701623822) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 113643749955257345633878072) (lf 1044942872669356070) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 1116982328255512604)) (node (node (lf 3288702993) (lf 1107960283042988040) (lf 3288702993) (lf 3288702993)) (node (lf 1540295950055702615) (lf 137448886583338) (lf 1540295950055702615) (lf 1540295950055702615)) (node (lf 3457297) (lf 8707773038774536716358) (lf 3457297) (lf 3457297)) (lf 837768497676632116))) (node (node (node (lf 95118293082253) (lf 7600842268271616311320) (lf 95118293082253) (lf 95118293082253)) (node (lf 138001394393243) (lf 8707601870102859120652) (lf 138001394393243) (lf 138001394393243)) (node (lf 66528037642281) (lf 129755928952906) (lf 66528037642281) (lf 66528037642281)) (lf 3490139)) (node (node (lf 981886983818403978) (lf 9298113871936450363438) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 178126521466949) (lf 111060204470286) (lf 178126521466949) (lf 178126521466949)) (node (lf 16175177961) (lf 1126027460527210600) (lf 16175177961) (lf 16175177961)) (lf 756694357259911184)) (node (node (lf 128104984289417) (lf 81372987572232) (lf 128104984289417) (lf 128104984289417)) (node (lf 112713566560397) (lf 9224434964440348983310) (lf 112713566560397) (lf 112713566560397)) (node (lf 139105067163867) (lf 891820483057057834) (lf 139105067163867) (lf 139105067163867)) (lf 1134996726899245086)) (node (node (lf 3959873589) (lf 9002902895471056437256) (lf 3959873589) (lf 3959873589)) (node (lf 8120901657) (lf 129756466151532) (lf 8120901657) (lf 8120901657)) (node (lf 3440927) (lf 1126015369120530506) (lf 3440927) (lf 3440927)) (lf 963870386754863158)))) (node (node (node (node (lf 1597579) (lf 1135017068199903304) (lf 1597579) (lf 1597579)) (node (lf 103915996881045) (lf 6051171644292049518604) (lf 103915996881045) (lf 103915996881045)) (node (lf 8389369941) (lf 16510042230) (lf 8389369941) (lf 8389369941)) (node (lf 3309867) (lf 9076861061328427384936) (lf 3309867) (lf 3309867))) (node (node (lf 113811198828687) (lf 7896161312436369653788) (lf 113811198828687) (lf 113811198828687)) (node (lf 16980091067) (lf 1125976880844193804) (lf 16980091067) (lf 16980091067)) (node (lf 8255283307) (lf 1044925283839049764) (lf 8255283307) (lf 8255283307)) (lf 3342697)) (node (node (lf 105014032031887) (lf 9127075848) (lf 105014032031887) (lf 105014032031887)) (node (lf 57729259986953) (lf 945846091231035406) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104664330421) (lf 8560172045895129923620) (lf 139104664330421) (lf 139104664330421)) (lf 783715955561054232)) (node (node (lf 97318390243469) (lf 134149546344456) (lf 97318390243469) (lf 97318390243469)) (node (lf 1974479) (lf 107762475499588) (lf 1974479) (lf 1974479)) (node (lf 139104597409980) (lf 134154512400426) (lf 139104597409980) (lf 139104597409980)) (lf 819749701120606252))) (node (node (node (lf 110511187370119) (lf 113260637438030) (lf 110511187370119) (lf 110511187370119)) (node (lf 135252682408119) (lf 1098959682335047692) (lf 135252682408119) (lf 135252682408119)) (node (lf 12987084340327049003040) (lf 15570108454) (lf 12987084340327049003040) (lf 12987084340327049003040)) (lf 3178821)) (node (node (lf 9731940489) (lf 8855401012569777553438) (lf 9731940489) (lf 9731940489)) (node (lf 12819325111) (lf 1062964970176479244) (lf 12819325111) (lf 12819325111)) (node (lf 59930564993069) (lf 14094123050) (lf 59930564993069) (lf 59930564993069)) (lf 3211639)) (node (node (lf 1315079681447624741) (lf 108861986488353) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 15638012041) (lf 909805195020812302) (lf 15638012041) (lf 15638012041)) (node (lf 113039213253971786519593014) (lf 9224416962136467374116) (lf 113039213253971786519593014) (lf 113039213253971786519593014)) (lf 756694358065217564)) (node (node (lf 3154468903) (lf 7453223270889304653832) (lf 3154468903) (lf 3154468903)) (node (lf 1531287651155116117) (lf 1125990076729212964) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 3547567) (lf 9224281871739832057924) (lf 3547567) (lf 3547567)) (lf 900815593925050414))) (node (node (node (lf 1155085) (lf 7600743184681767469072) (lf 1155085) (lf 1155085)) (node (lf 12416639129) (lf 891797398010511372) (lf 12416639129) (lf 12416639129)) (node (lf 974951) (lf 14094467140) (lf 974951) (lf 974951)) (lf 3244363)) (node (node (lf 101715094446217) (lf 927833890671411240) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548473) (lf 909808498119360526) (lf 1548473) (lf 1548473)) (node (lf 1135037413930401964) (lf 1098987171065266246) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3506557)) (node (node (lf 22542605918217) (lf 78074452492296) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 8560199055398266290190) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905708437688) (lf 115462009045030) (lf 136905708437688) (lf 136905708437688)) (lf 774708756708950046)) (node (node (lf 7583703057) (lf 909801896485928968) (lf 7583703057) (lf 7583703057)) (node (lf 14430126278) (lf 1126007668915257412) (lf 14430126278) (lf 14430126278)) (node (lf 3408153) (lf 1044950575559278662) (lf 3408153) (lf 3408153)) (lf 954862087988478004))) (node (node (node (lf 918820095555379338) (lf 711654511487467548) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 137451571470490) (lf 882782497342275596) (lf 137451571470490) (lf 137451571470490)) (node (lf 13282196222757367775272) (lf 15570976872) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3408225)) (node (node (lf 1279072873855819788) (lf 1080959576537169966) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 116561924366530) (lf 134149948997646) (lf 116561924366530) (lf 116561924366530)) (node (lf 132506990739632) (lf 1108019659087462516) (lf 132506990739632) (lf 132506990739632)) (lf 819744752043212816)) (node (node (lf 1044936279962452104) (lf 115458654142472) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15906480269) (lf 1261716) (lf 15906480269) (lf 15906480269)) (node (lf 138555311341754) (lf 1062957271447273514) (lf 138555311341754) (lf 138555311341754)) (lf 878297596123529256)) (node (node (lf 7718002741) (lf 8707773004689676255240) (lf 7718002741) (lf 7718002741)) (node (lf 1558312547588472923) (lf 1099005862360285288) (lf 1558312547588472923) (lf 1558312547588472923)) (node (lf 3178789) (lf 9224416983027188301898) (lf 3178789) (lf 3178789)) (lf 1135007172595253302)))) (node (node (node (node (lf 13355835527) (lf 963882481382768716) (lf 13355835527) (lf 13355835527)) (node (lf 1098981675520925860) (lf 945833996468731916) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8389369885) (lf 107763145932836) (lf 8389369885) (lf 8389369885)) (lf 3326259)) (node (node (lf 7600842271574581174410) (lf 9298122869240100470812) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12684992669) (lf 9002893890470824935436) (lf 12684992669) (lf 12684992669)) (node (lf 876619) (lf 1125990077131866148) (lf 876619) (lf 876619)) (lf 3211631)) (node (node (lf 12751986830) (lf 9396297740) (lf 12751986830) (lf 12751986830)) (node (lf 12101460469257547055112) (lf 9076536752677232869390) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 136355885252788) (lf 945864784405381156) (lf 136355885252788) (lf 136355885252788)) (lf 878304192119652376)) (node (node (lf 130304812884133) (lf 84671522488328) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679505) (lf 129752708055148) (lf 1679505) (lf 1679505)) (node (lf 1056895) (lf 1099005860212703274) (lf 1056895) (lf 1056895)) (lf 918841537910636588))) (node (node (node (lf 756688309946753158) (lf 981902377450422358) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1515577) (lf 107761535320076) (lf 1515577) (lf 1515577)) (node (lf 1925351) (lf 16778215462) (lf 1925351) (lf 1925351)) (lf 3293509)) (node (node (lf 117108525703317) (lf 6715398561528040243240) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819292319) (lf 8707908114877520871436) (lf 12819292319) (lf 12819292319)) (node (lf 68726792233005) (lf 135250265948202) (lf 68726792233005) (lf 68726792233005)) (lf 3408249)) (node (node (lf 98967322140834) (lf 5239505895649074839560) (lf 98967322140834) (lf 98967322140834)) (node (lf 1486246156383649867) (lf 1098956382188945422) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 136905775308983) (lf 107756703268902) (lf 136905775308983) (lf 136905775308983)) (lf 819744752848519196)) (node (node (lf 12752126127) (lf 9076536749378697986056) (lf 12752126127) (lf 12752126127)) (node (lf 134704470319253) (lf 127553281785894) (lf 134704470319253) (lf 134704470319253)) (node (lf 3178765) (lf 8707908145663846449220) (lf 3178765) (lf 3178765)) (lf 954858789453594670))) (node (node (node (lf 42334217805837) (lf 7527046280379342618640) (lf 42334217805837) (lf 42334217805837)) (node (lf 16711622837) (lf 1098962980869931020) (lf 16711622837) (lf 16711622837)) (node (lf 7986798631) (lf 14094483526) (lf 7986798631) (lf 7986798631)) (lf 3440973)) (node (node (lf 101165338624136) (lf 963862687690440744) (lf 101165338624136) (lf 101165338624136)) (node (lf 1614019) (lf 1107966881724022798) (lf 1614019) (lf 1614019)) (node (lf 8523751471) (lf 127557442945128) (lf 8523751471) (lf 8523751471)) (lf 3408255)) (node (node (lf 57727112241161) (lf 639585916695986184) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551661581) (lf 9224281842053018107918) (lf 59928551661581) (lf 59928551661581)) (node (lf 69827377979451) (lf 1062960569982205990) (lf 69827377979451) (lf 69827377979451)) (lf 837759151492251678)) (node (node (lf 16174686383) (lf 7305793433487435923464) (lf 16174686383) (lf 16174686383)) (node (lf 5973401673) (lf 1062958373643583558) (lf 5973401673) (lf 5973401673)) (node (lf 3522841) (lf 1126015368852095046) (lf 3522841) (lf 3522841)) (lf 1116991674574110772))) (node (node (node (lf 1171471) (lf 7600842270470639566876) (lf 1171471) (lf 1171471)) (node (lf 4094124077) (lf 1044912086343532556) (lf 4094124077) (lf 4094124077)) (node (lf 136904835915977) (lf 16778936442) (lf 136904835915977) (lf 136904835915977)) (lf 3514795)) (node (node (lf 86322065875085) (lf 1135007170112225334) (lf 86322065875085) (lf 86322065875085)) (node (lf 1468229558850879559) (lf 84671925108750) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 8255365235) (lf 891802890870767652) (lf 8255365235) (lf 8255365235)) (lf 927831143100301328)) (node (node (lf 1342130966160048171) (lf 1107966881321369608) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 5302214727) (lf 13154549828) (lf 5302214727) (lf 5302214727)) (node (lf 2072701) (lf 909835981346619434) (lf 2072701) (lf 2072701)) (lf 900812295390167080)) (node (node (lf 942135) (lf 1062964969908043784) (lf 942135) (lf 942135)) (node (lf 138003407855771) (lf 1126029659147812972) (lf 138003407855771) (lf 138003407855771)) (node (lf 3309861) (lf 9076897073632771997770) (lf 3309861) (lf 3309861)) (lf 927843788759089210)))) (node (node (node (node (lf 40133852274697) (lf 1135019267223158860) (lf 40133852274697) (lf 40133852274697)) (node (lf 1499191) (lf 9076437672385918910476) (lf 1499191) (lf 1499191)) (node (lf 6376087583) (lf 127554355527716) (lf 6376087583) (lf 6376087583)) (lf 3350935)) (node (node (lf 10035172900632860393480) (lf 7600878300367170224158) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 4228341815) (lf 8707754992490189996044) (lf 4228341815) (lf 4228341815)) (node (lf 7181262891) (lf 14094123046) (lf 7181262891) (lf 7181262891)) (lf 3342703)) (node (node (lf 270353) (lf 311329) (lf 270353) (lf 270353)) (node (lf 128106595147973) (lf 909805195020779534) (lf 128106595147973) (lf 128106595147973)) (node (lf 69827109511223) (lf 9224263839749136498724) (lf 69827109511223) (lf 69827109511223)) (lf 954852741401444376)) (node (node (lf 1062952877965025444) (lf 1044919785072951304) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1080977173958426768) (lf 90169885900836) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 3219847) (lf 1108015258624950314) (lf 3219847) (lf 3219847)) (lf 981879287706239020))) (node (node (node (lf 900812294652559497) (lf 117658683949142) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8120639543) (lf 127552744914956) (lf 8120639543) (lf 8120639543)) (node (lf 1925283) (lf 1720362) (lf 1925283) (lf 1925283)) (lf 3227975)) (node (node (lf 116558702772373) (lf 783718702595293224) (lf 116558702772373) (lf 116558702772373)) (node (lf 516145) (lf 9076861010750892507148) (lf 516145) (lf 516145)) (node (lf 139104127639757) (lf 1044942876025094212) (lf 139104127639757) (lf 139104127639757)) (lf 3187075)) (node (node (lf 56628540203047) (lf 630578717172793352) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058124478226456770) (lf 8707745986390446866446) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 135805122822326) (lf 135247849406502) (lf 135805122822326) (lf 135805122822326)) (lf 927831143905607708)) (node (node (lf 3288719401) (lf 909801896485896200) (lf 3288719401) (lf 3288719401)) (node (lf 134154714497172) (lf 14094073898) (lf 134154714497172) (lf 134154714497172)) (node (lf 3244303) (lf 9224434994127162933316) (lf 3244303) (lf 3244303)) (lf 1116988376039227438))) (node (node (node (lf 95117487743115) (lf 6420178589958019465240) (lf 95117487743115) (lf 95117487743115)) (node (lf 9150418326558640242840) (lf 7305649320498383061004) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16577781959) (lf 135253218738246) (lf 16577781959) (lf 16577781959)) (lf 3539285)) (node (node (lf 120409073885339) (lf 9297969755648862617644) (lf 120409073885339) (lf 120409073885339)) (node (lf 1613893) (lf 9529769998) (lf 1613893) (lf 1613893)) (node (lf 13503584173789402480686) (lf 137453047595130) (lf 13503584173789402480686) (lf 13503584173789402480686)) (lf 3539327)) (node (node (lf 128104984289445) (lf 8559928836122088685576) (lf 128104984289445) (lf 128104984289445)) (node (lf 13758980293) (lf 1108000966584483854) (lf 13758980293) (lf 13758980293)) (node (lf 69827243499579) (lf 1062977062656868390) (lf 69827243499579) (lf 69827243499579)) (lf 927831144039825438)) (node (node (lf 11879653521) (lf 9002893888271801679880) (lf 11879653521) (lf 11879653521)) (node (lf 8120901717) (lf 1062960572666839114) (lf 8120901717) (lf 8120901717)) (node (lf 3490077) (lf 1044950575827714122) (lf 3490077) (lf 3490077)) (lf 900819991971561526))) (node (node (node (lf 43433863667727) (lf 7822239228152575868956) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094074909) (lf 1125976880844161036) (lf 4094074909) (lf 4094074909)) (node (lf 136904835670185) (lf 135256305746036) (lf 136904835670185) (lf 136904835670185)) (lf 3228003)) (node (node (lf 103364630364308) (lf 9298113888429124780108) (lf 103364630364308) (lf 103364630364308)) (node (lf 8486466157489772093634) (lf 115459056844814) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68727597867061) (lf 1062939679260983332) (lf 68727597867061) (lf 68727597867061)) (lf 1080953530431176720)) (node (node (lf 26941055131685) (lf 9127116808) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302181903) (lf 15570468968) (lf 5302181903) (lf 5302181903)) (node (lf 114852675792889672658288700) (lf 1126008766681628714) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 963862690173468712)) (node (node (lf 3825639461) (lf 8707908112678497615880) (lf 3825639461) (lf 3825639461)) (node (lf 137453652033690) (lf 1261606) (lf 137453652033690) (lf 137453652033690)) (node (lf 3227943) (lf 1108013065775792232) (lf 3227943) (lf 3227943)) (lf 102265521160250))))) (node (node (node (node (node (lf 1335431) (lf 981894680869027912) (lf 1335431) (lf 1335431)) (node (lf 101716973625493) (lf 9224470989938833129480) (lf 101716973625493) (lf 101716973625493)) (node (lf 8389369947) (lf 1720474) (lf 8389369947) (lf 8389369947)) (node (lf 3162411) (lf 1108019662845558900) (lf 3162411) (lf 3162411))) (node (node (lf 113811198713999) (lf 7896134290838605381660) (lf 113811198713999) (lf 113811198713999)) (node (lf 12685107381) (lf 1044912086343565324) (lf 12685107381) (lf 12685107381)) (node (lf 1117024664621220008) (lf 882795697253416996) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3211625)) (node (node (lf 1288081174635479071) (lf 1135024762298269782) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 1646665) (lf 738668407033200654) (lf 1646665) (lf 1646665)) (node (lf 139104933028053) (lf 1125990074983727140) (lf 139104933028053) (lf 139104933028053)) (lf 734173610880778264)) (node (node (lf 59926403964941) (lf 14093975560) (lf 59926403964941) (lf 59926403964941)) (node (lf 113813011087502) (lf 90170289455140) (lf 113813011087502) (lf 113813011087502)) (node (lf 139105067180221) (lf 1126010965704917034) (lf 139105067180221) (lf 139105067180221)) (lf 92369916510248))) (node (node (node (lf 84122371432583) (lf 1080977171206242382) (lf 84122371432583) (lf 84122371432583)) (node (lf 65425170161703) (lf 882786900220870668) (lf 65425170161703) (lf 65425170161703)) (node (lf 6375989279) (lf 13288128550) (lf 6375989279) (lf 6375989279)) (lf 3506497)) (node (node (lf 97316511015053) (lf 9298086841542593069086) (lf 97316511015053) (lf 97316511015053)) (node (lf 8523341879) (lf 8707773006888699510796) (lf 8523341879) (lf 8523341879)) (node (lf 1941613) (lf 137449289236518) (lf 1941613) (lf 1941613)) (lf 3539313)) (node (node (lf 160531650773029) (lf 1720353) (lf 160531650773029) (lf 160531650773029)) (node (lf 15638012101) (lf 1107963581577871374) (lf 15638012101) (lf 15638012101)) (node (lf 69826975162455) (lf 1126015366570393636) (lf 69826975162455) (lf 69826975162455)) (lf 1134996726496591896)) (node (node (lf 26941189349415) (lf 738665108498317320) (lf 26941189349415) (lf 26941189349415)) (node (lf 1744981) (lf 1044925283436396580) (lf 1744981) (lf 1744981)) (node (lf 3449251) (lf 9002902928456405270596) (lf 3449251) (lf 3449251)) (lf 810743601377476654))) (node (node (node (lf 13624270987) (lf 138549404876924) (lf 13624270987) (lf 13624270987)) (node (lf 8120639513) (lf 84671790891020) (lf 8120639513) (lf 8120639513)) (node (lf 7986815079) (lf 16778215466) (lf 7986815079) (lf 7986815079)) (lf 3539273)) (node (node (lf 1261056277933719577) (lf 7822347321140702724136) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 1564861) (lf 81373390258190) (lf 1564861) (lf 1564861)) (node (lf 1135039063399416012) (lf 115462009733190) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3391869)) (node (node (lf 1384489) (lf 945832896688652296) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 9002902898769591320590) (lf 1679437) (lf 1679437)) (node (lf 136905775554793) (lf 1062957271447273510) (lf 136905775554793) (lf 136905775554793)) (lf 1134996726765027356)) (node (node (lf 7583703085) (lf 1125974681820905480) (lf 7583703085) (lf 7583703085)) (node (lf 12618104422856315822150) (lf 891820488291565636) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 3490065) (lf 9002920943954426413126) (lf 3490065) (lf 3490065)) (lf 900818892459933748))) (node (node (node (lf 112711552868493) (lf 6715326497336932417564) (lf 112711552868493) (lf 112711552868493)) (node (lf 138001528610971) (lf 9076536751577721241612) (lf 138001528610971) (lf 138001528610971)) (node (lf 62129453998121) (lf 134153975529546) (lf 62129453998121) (lf 62129453998121)) (lf 3539291)) (node (node (lf 981886983952621706) (lf 954858786970566702) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 954875284611965122) (lf 14094024718) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 132507057856689) (lf 1099008061786194028) (lf 132507057856689) (lf 132507057856689)) (lf 774708755769425936)) (node (node (lf 828759099802157192) (lf 81372987605000) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 130305886871693) (lf 9076897040647423164430) (lf 130305886871693) (lf 130305886871693)) (node (lf 139105067032763) (lf 909834881834975274) (lf 139105067032763) (lf 139105067032763)) (lf 89620801896478)) (node (node (lf 450613) (lf 9224263824355973709832) (lf 450613) (lf 450613)) (node (lf 1794139) (lf 134154512662644) (lf 1794139) (lf 1794139)) (node (lf 3473695) (lf 8707908148962381332554) (lf 3473695) (lf 3473695)) (lf 981884785264377910)))) (node (node (node (node (lf 106663500660870) (lf 109962102554696) (lf 106663500660870) (lf 106663500660870)) (node (lf 134702859460773) (lf 639588115450806284) (lf 134702859460773) (lf 134702859460773)) (node (lf 6241820701) (lf 16778477690) (lf 6241820701) (lf 6241820701)) (node (lf 3326251) (lf 9224480049914646020200) (lf 3326251) (lf 3326251))) (node (node (lf 6420178585566483398790) (lf 9298113862040845713436) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12685058221) (lf 7305793435686459179020) (lf 12685058221) (lf 12685058221)) (node (lf 7315742795) (lf 1062939682348564516) (lf 7315742795) (lf 7315742795)) (lf 3178861)) (node (node (lf 10671571086) (lf 9127862280) (lf 10671571086) (lf 10671571086)) (node (lf 57730333745221) (lf 8560027918612425900046) (lf 57730333745221) (lf 57730333745221)) (node (lf 138555110105300) (lf 8707745998485074772004) (lf 138555110105300) (lf 138555110105300)) (lf 810737553325326360)) (node (node (lf 130304007577765) (lf 135249057988616) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695889) (lf 108861987127366) (lf 1695889) (lf 1695889)) (node (lf 8523833463) (lf 135254024044586) (lf 8523833463) (lf 8523833463)) (lf 837764099630121004))) (node (node (node (lf 110512261111943) (lf 963886879429279828) (lf 110512261111943) (lf 110512261111943)) (node (lf 16510288055) (lf 10335911948) (lf 16510288055) (lf 16510288055)) (node (lf 942183) (lf 15838576678) (lf 942183) (lf 942183)) (lf 3195205)) (node (node (lf 11879456905) (lf 9298122870339612098590) (lf 11879456905) (lf 11879456905)) (node (lf 12819325103) (lf 1098993767195508748) (lf 12819325103) (lf 12819325103)) (node (lf 68727060930637) (lf 127553684439082) (lf 68727060930637) (lf 68727060930637)) (lf 3252619)) (node (node (lf 99517413531813) (lf 108861986971718) (lf 99517413531813) (lf 99517413531813)) (node (lf 1044945627757707400) (lf 115458250719246) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 113038991888536552793096246) (lf 9076861023945032040484) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 774708756574732316)) (node (node (lf 3154468879) (lf 945846090828382216) (lf 3154468879) (lf 3154468879)) (node (lf 12544308438262711230532) (lf 107762072191014) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 3178761) (lf 1098993770953605188) (lf 3178761) (lf 3178761)) (lf 918829992434565166))) (node (node (node (lf 24740957921293) (lf 7600761199080276983824) (lf 24740957921293) (lf 24740957921293)) (node (lf 16711622839) (lf 115459056828428) (lf 16711622839) (lf 16711622839)) (node (lf 843847) (lf 127556503011396) (lf 843847) (lf 843847)) (lf 3293515)) (node (node (lf 10268868744) (lf 954855488435683368) (lf 10268868744) (lf 10268868744)) (node (lf 1548465) (lf 115458654191630) (lf 1548465) (lf 1548465)) (node (lf 1135039063399170220) (lf 1107994370320023622) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3539325)) (node (node (lf 57727112241189) (lf 693632417067548680) (lf 57727112241189) (lf 57727112241189)) (node (lf 51132458688525) (lf 8707773007988211138574) (lf 51132458688525) (lf 51132458688525)) (node (lf 136905708339384) (lf 1044943972181000230) (lf 136905708339384) (lf 136905708339384)) (lf 783715955963707422)) (node (node (lf 11879702701) (lf 1044909887320309768) (lf 11879702701) (lf 11879702701)) (node (lf 16510542034) (lf 909835986312708166) (lf 16510542034) (lf 16510542034)) (node (lf 3424537) (lf 1062964974068793414) (lf 3424537) (lf 3424537)) (lf 963869287243235380))) (node (node (node (lf 918828891648401546) (lf 6420223628153316507676) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 137451705688218) (lf 891789696731234316) (lf 137451705688218) (lf 137451705688218)) (node (lf 136905372803303) (lf 15839412332) (lf 136905372803303) (lf 136905372803303)) (lf 3440993)) (node (node (lf 1279072875734892573) (lf 9297996781644673400884) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 1630279) (lf 135249460641806) (lf 1630279) (lf 1630279)) (node (lf 7986913395) (lf 1126034057596977268) (lf 7986913395) (lf 7986913395)) (lf 837759150552727568)) (node (node (lf 1044936280432255112) (lf 1044916486538067976) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 130305886822541) (lf 11007066148) (lf 130305886822541) (lf 130305886822541)) (node (lf 138555311210682) (lf 1098986069003108394) (lf 138555311210682) (lf 138555311210682)) (lf 810740302842593320)) (node (node (lf 942133) (lf 9002920909869565952008) (lf 942133) (lf 942133)) (node (lf 12765696389844770185290) (lf 1108013061615042664) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3195173) (lf 9003074068540780544074) (lf 3195173) (lf 3195173)) (lf 100066497904694)))) (node (node (node (node (lf 108861181722759) (lf 981896879892283468) (lf 108861181722759) (lf 108861181722759)) (node (lf 1098981675520925844) (lf 8559928838321111941132) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 6376087639) (lf 108862657576996) (lf 6376087639) (lf 6376087639)) (lf 3391797)) (node (node (lf 7600842271574581174406) (lf 1080949680932519964) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16980091053) (lf 9076680866765797359628) (lf 16980091053) (lf 16980091053)) (node (lf 876587) (lf 10335109158) (lf 876587) (lf 876587)) (lf 3244399)) (node (node (lf 270367) (lf 738668412871671822) (lf 270367) (lf 270367)) (node (lf 12101532535098123534344) (lf 9224110705267177717774) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 138554908508340) (lf 8560181053094384680996) (lf 138554908508340) (lf 138554908508340)) (lf 900809545872900120)) (node (node (lf 130303739076749) (lf 882790198487318536) (lf 130303739076749) (lf 130303739076749)) (node (lf 1974473) (lf 134150754566260) (lf 1974473) (lf 1974473)) (node (lf 1056893) (lf 1108013059601661994) (lf 1056893) (lf 1056893)) (lf 927836092177694764))) (node (node (node (lf 900803498022609030) (lf 1080981569252753494) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3825655861) (lf 108861046964236) (lf 3825655861) (lf 3825655861)) (node (lf 1892547) (lf 13153894442) (lf 1892547) (lf 1892547)) (lf 3342661)) (node (node (lf 117110136316053) (lf 7527055300772736909352) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226783) (lf 9003056020057410568204) (lf 12819226783) (lf 12819226783)) (node (lf 13429788193594314408012) (lf 137449289236522) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3424633)) (node (node (lf 98967590576290) (lf 666609719791681544) (lf 98967590576290) (lf 98967590576290)) (node (lf 1486246157188956235) (lf 1107963581577904142) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 136356019618006) (lf 108856349114406) (lf 136356019618006) (lf 136356019618006)) (lf 837759151358033948)) (node (node (lf 11812593806) (lf 9224110701968642834440) (lf 11812593806) (lf 11812593806)) (node (lf 134704470204565) (lf 107762072191018) (lf 134704470204565) (lf 134704470204565)) (node (lf 3293453) (lf 9224416979728653418564) (lf 3293453) (lf 3293453)) (lf 963865988708352046))) (node (node (node (lf 1207006483456327693) (lf 9297942718657935556624) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 12416524441) (lf 1107970180124688396) (lf 12416524441) (lf 12416524441)) (node (lf 6912794663) (lf 127556637229126) (lf 6912794663) (lf 6912794663)) (lf 3457357)) (node (node (lf 102815008792731) (lf 1116985075021316136) (lf 102815008792731) (lf 102815008792731)) (node (lf 1630403) (lf 1125981280233537550) (lf 1630403) (lf 1630403)) (node (lf 7583948847) (lf 129756466200684) (lf 7583948847) (lf 7583948847)) (lf 3441023)) (node (node (lf 57727112224777) (lf 7231763262812585050120) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249124504285601153092) (lf 1044950571801182222) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 68727731871803) (lf 1107996566926999590) (lf 68727731871803) (lf 68727731871803)) (lf 878304192522305566)) (node (node (lf 11879686313) (lf 7453367386077380771848) (lf 11879686313) (lf 11879686313)) (node (lf 8120901719) (lf 1107994369917370438) (lf 8120901719) (lf 8120901719)) (node (lf 3375389) (lf 9003074066341757288518) (lf 3375389) (lf 3375389)) (lf 1135006073083625524))) (node (node (node (lf 25840603766799) (lf 7895990175650529263644) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094124061) (lf 1062926485121449996) (lf 4094124061) (lf 4094124061)) (node (lf 136904835915945) (lf 134155988795496) (lf 136904835915945) (lf 136904835915945)) (lf 3539297)) (node (node (lf 103914386186389) (lf 9298086864632337252424) (lf 103914386186389) (lf 103914386186389)) (node (lf 1468229559387750471) (lf 84671925141518) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 974963) (lf 909817289648685092) (lf 974963) (lf 974963)) (lf 954852740864573456)) (node (node (lf 1342130966965354539) (lf 1125981279830884360) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 43435743043599) (lf 13288767558) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727732084845) (lf 115462009045034) (lf 68727732084845) (lf 68727732084845)) (lf 918826693899681832)) (node (node (lf 942139) (lf 1098993766927073288) (lf 942139) (lf 942139)) (node (lf 138003407790235) (lf 1126034057194324084) (lf 138003407790235) (lf 138003407790235)) (node (lf 3326245) (lf 9224471026222716846154) (lf 3326245) (lf 3326245)) (lf 954865386523361338)))) (node (node (node (node (lf 40134926016521) (lf 112161125810252) (lf 40134926016521) (lf 40134926016521)) (node (lf 3825655847) (lf 9933258764) (lf 3825655847) (lf 3825655847)) (node (lf 6376054863) (lf 135250937036836) (lf 6376054863) (lf 6376054863)) (lf 3375425)) (node (node (lf 10035244966473436872716) (lf 9297978755151535980574) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 4228341791) (lf 9002902897670079692812) (lf 4228341791) (lf 4228341791)) (node (lf 16846266603) (lf 127553684439078) (lf 16846266603) (lf 16846266603)) (lf 3441009)) (node (node (lf 1351843) (lf 1056806) (lf 1351843) (lf 1351843)) (node (lf 110514274869385) (lf 115458250686478) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528440148023) (lf 8707773020082839044132) (lf 66528440148023) (lf 66528440148023)) (lf 963859940656201752)) (node (node (lf 1062946280693858444) (lf 1062934183582466056) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 120410953392339) (lf 90169885933604) (lf 120410953392339) (lf 120410953392339)) (node (lf 3252619) (lf 1126029657402867754) (lf 3252619) (lf 3252619)) (lf 1080958479508570156))) (node (node (node (lf 9597722763) (lf 1117024659922944112) (lf 9597722763) (lf 9597722763)) (node (lf 3825639465) (lf 129751768203276) (lf 3825639465) (lf 3825639465)) (node (lf 1597603) (lf 15570108458) (lf 1597603) (lf 1597603)) (lf 3293511)) (node (node (lf 116560313385109) (lf 7379517376979811090472) (lf 116560313385109) (lf 116560313385109)) (node (lf 499761) (lf 9224434963340837355532) (lf 499761) (lf 499761)) (node (lf 139104396091597) (lf 1062957274534608964) (lf 139104396091597) (lf 139104396091597)) (lf 3219847)) (node (node (lf 10847144912193109426215) (lf 630578717441228808) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 8043708269824413548682) (lf 7453376396575170412558) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2039929) (lf 891820483057057830) (lf 2039929) (lf 2039929)) (lf 954852741669879836)) (node (node (lf 3288719377) (lf 115457848033288) (lf 3288719377) (lf 3288719377)) (node (lf 134154714382484) (lf 127553281785898) (lf 134154714382484) (lf 134154714382484)) (node (lf 3375377) (lf 9224471022924181962820) (lf 3375377) (lf 3375377)) (lf 1135002774548742190))) (node (node (node (lf 112709673787531) (lf 7600770210677578252312) (lf 112709673787531) (lf 112709673787531)) (node (lf 1531963) (lf 7453223273088327909388) (lf 1531963) (lf 1531963)) (node (lf 135255501365446) (lf 137452242026566) (lf 135255501365446) (lf 135255501365446)) (lf 3424599)) (node (node (lf 120409073901723) (lf 9297978763947629002798) (lf 120409073901723) (lf 120409073901723)) (node (lf 46734412161093) (lf 9529802766) (lf 46734412161093) (lf 46734412161093)) (node (lf 1974385) (lf 1062977065743908968) (lf 1974385) (lf 1974385)) (lf 734170311808974864)) (node (node (lf 101716168319113) (lf 9933225992) (lf 101716168319113) (lf 101716168319113)) (node (lf 15906480331) (lf 1126015365093998606) (lf 15906480331) (lf 15906480331)) (node (lf 67627683373115) (lf 1108013059601661990) (lf 67627683373115) (lf 67627683373115)) (lf 954852741804097566)) (node (node (lf 16174686377) (lf 945864782526332936) (lf 16174686377) (lf 16174686377)) (node (lf 5973385241) (lf 1098989369685868618) (lf 5973385241) (lf 5973385241)) (node (lf 3522845) (lf 1062964974337228874) (lf 3522845) (lf 3522845)) (lf 918834390481076278))) (node (node (node (lf 1216014783430770703) (lf 8855256896282189807644) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8389107765) (lf 882782497342308364) (lf 8389107765) (lf 8389107765)) (node (lf 1117024664621465800) (lf 137455329034356) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3260771)) (node (node (lf 103364630364300) (lf 9298239990318203011150) (lf 103364630364300) (lf 103364630364300)) (node (lf 7896134315035445444742) (lf 1044919785475604494) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528305913909) (lf 891802890870800420) (lf 66528305913909) (lf 66528305913909)) (lf 1116982327450206224)) (node (node (lf 26941055131661) (lf 9127149576) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 15838904428) (lf 13893198023) (lf 13893198023)) (node (lf 114852675792889672121417788) (lf 115462277513258) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 981877088682983464)) (node (node (lf 4094074917) (lf 9003056017858387312648) (lf 4094074917) (lf 4094074917)) (node (lf 137453651968154) (lf 1261610) (lf 137453651968154) (lf 137453651968154)) (node (lf 3309863) (lf 1126027464285306984) (lf 3309863) (lf 3309863)) (lf 918844286085726280))))) (node (node (node (node (node (lf 1597575) (lf 1080973872671359048) (lf 1597575) (lf 1597575)) (node (lf 134702591025317) (lf 666610819571761164) (lf 134702591025317) (lf 134702591025317)) (node (lf 6241869853) (lf 15570518120) (lf 6241869853) (lf 6241869853)) (node (lf 3195179) (lf 1126034061355073652) (lf 3195179) (lf 3195179))) (node (node (lf 96217938911367) (lf 8855364982673246896156) (lf 96217938911367) (lf 96217938911367)) (node (lf 12685107373) (lf 1062926485121482764) (lf 12685107373) (lf 12685107373)) (node (lf 1925227) (lf 891802896508174372) (lf 1925227) (lf 1925227)) (lf 3228009)) (node (node (lf 10551960982613844549646) (lf 630578723279699976) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 57729259987013) (lf 7305649321597894688782) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104933028021) (lf 7305793448880598712356) (lf 139104933028021) (lf 139104933028021)) (lf 756694357796782104)) (node (node (lf 59926403915789) (lf 127552476479496) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695949) (lf 10335977510) (lf 1695949) (lf 1695949)) (node (lf 139105000128700) (lf 127557442535466) (lf 139105000128700) (lf 139105000128700)) (lf 783720904101576748))) (node (node (node (lf 92918464454791) (lf 1117005968225271886) (lf 92918464454791) (lf 92918464454791)) (node (lf 11437512784544570728486) (lf 115458654175244) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 8523603999) (lf 13556596774) (lf 8523603999) (lf 8523603999)) (lf 3522881)) (node (node (lf 9731956877) (lf 7896161313535881281566) (lf 9731956877) (lf 9731956877)) (node (lf 8523341871) (lf 9002920912068589207564) (lf 8523341871) (lf 8523341871)) (node (lf 68726792478797) (lf 107762474844202) (lf 68726792478797) (lf 68726792478797)) (lf 3277173)) (node (node (lf 160532187643941) (lf 1720449) (lf 160532187643941) (lf 160532187643941)) (node (lf 13490495625) (lf 882783596853936142) (lf 13490495625) (lf 13490495625)) (node (lf 69826975031351) (lf 8707908128071660404772) (lf 69826975031351) (lf 69826975031351)) (lf 89620399243288)) (node (node (lf 34637770743847) (lf 7231862342004387381256) (lf 34637770743847) (lf 34637770743847)) (node (lf 64327403610181) (lf 1062939681945911332) (lf 64327403610181) (lf 64327403610181)) (node (lf 3482023) (lf 9002920942854914785348) (lf 3482023) (lf 3482023)) (lf 819750800632234030))) (node (node (node (lf 13624369291) (lf 5829855753602429288464) (lf 13624369291) (lf 13624369291)) (node (lf 12416639157) (lf 84671790923788) (lf 12416639157) (lf 12416639157)) (node (lf 7047274567) (lf 108864805060676) (lf 7047274567) (lf 7047274567)) (lf 3162443)) (node (node (lf 10330573028833030774792) (lf 7896134297435675148328) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1564857) (lf 882786900355088398) (lf 1564857) (lf 1564857)) (node (lf 1135039063399415980) (lf 1044943975536721990) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3416479)) (node (node (lf 26940786663461) (lf 8559919828922833928200) (lf 26940786663461) (lf 26940786663461)) (node (lf 51132458688581) (lf 9076689875064563744782) (lf 51132458688581) (lf 51132458688581)) (node (lf 136905775554745) (lf 1107993268392067110) (lf 136905775554745) (lf 136905775554745)) (lf 89620667678748)) (node (node (lf 3288670225) (lf 882780298319052808) (lf 3288670225) (lf 3288670225)) (node (lf 135804116164807) (lf 115461875466308) (lf 135804116164807) (lf 135804116164807)) (node (lf 3522833) (lf 9076707920249398837318) (lf 3522833) (lf 3522833)) (lf 918833290969448500))) (node (node (node (lf 112711552966797) (lf 7822131141761518780444) (lf 112711552966797) (lf 112711552966797)) (node (lf 104466222637210) (lf 9224110704167666089996) (lf 104466222637210) (lf 104466222637210)) (node (lf 66527500509225) (lf 135253487173706) (lf 66527500509225) (lf 66527500509225)) (lf 3318163)) (node (node (lf 1286173) (lf 9298122879135705120814) (lf 1286173) (lf 1286173)) (node (lf 112163609419970) (lf 127552879132686) (lf 112163609419970) (lf 112163609419970)) (node (lf 16175177905) (lf 1108015261040951404) (lf 16175177905) (lf 16175177905)) (lf 783715955024183312)) (node (node (lf 1044936280432255140) (lf 891794099207192584) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 15906480325) (lf 9224470993237368012814) (lf 15906480325) (lf 15906480325)) (node (lf 138004481663163) (lf 115461874810922) (lf 138004481663163) (lf 138004481663163)) (lf 774711505823563816)) (node (node (lf 7717969973) (lf 945866981549621256) (lf 7717969973) (lf 7717969973)) (node (lf 67626206978123) (lf 135254024290422) (lf 67626206978123) (lf 67626206978123)) (node (lf 3490079) (lf 9003056054142271029322) (lf 3490079) (lf 3490079)) (lf 1080963977066709046)))) (node (node (node (node (lf 9597689991) (lf 927853684363739212) (lf 9597689991) (lf 9597689991)) (node (lf 134702322458773) (lf 639588115719241740) (lf 134702322458773) (lf 134702322458773)) (node (lf 8389369933) (lf 11006165028) (lf 8389369933) (lf 8389369933)) (node (lf 3457325) (lf 9224480056511715786868) (lf 3457325) (lf 3457325))) (node (node (lf 7600770206283894702214) (lf 954848891365916700) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12685058205) (lf 945863683283124236) (lf 12685058205) (lf 12685058205)) (node (lf 7315742763) (lf 1098968479367594020) (lf 7315742763) (lf 7315742763)) (lf 3195245)) (node (node (lf 12751986842) (lf 738665108095639560) (lf 12751986842) (lf 12751986842)) (node (lf 48933166948361) (lf 8707601871202370748430) (lf 48933166948361) (lf 48933166948361)) (node (lf 138555110105268) (lf 9076680879959936892964) (lf 138555110105268) (lf 138555110105268)) (lf 819744752580083736)) (node (node (lf 130304007577741) (lf 137448081276936) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679561) (lf 14094123156) (lf 1679561) (lf 1679561)) (node (lf 69827243728991) (lf 137453047332906) (lf 69827243728991) (lf 69827243728991)) (lf 900814494413422636))) (node (node (node (lf 92919001391241) (lf 1080980469741125716) (lf 92919001391241) (lf 92919001391241)) (node (lf 135252682408119) (lf 9395552268) (lf 135252682408119) (lf 135252682408119)) (node (lf 942187) (lf 16375513126) (lf 942187) (lf 942187)) (lf 3227973)) (node (node (lf 792713258540826760) (lf 963857190132301854) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12819325087) (lf 1108000966450266124) (lf 12819325087) (lf 12819325087)) (node (lf 68727060930605) (lf 129752707727402) (lf 68727060930605) (lf 68727060930605)) (lf 3277175)) (node (node (lf 810742502202319010) (lf 108860308766762) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1663051) (lf 1044913185855193102) (lf 1663051) (lf 1663051)) (node (lf 113039213249465437307715638) (lf 9224434976534976888868) (lf 113039213249465437307715638) (lf 113039213249465437307715638)) (lf 783715955829489692)) (node (node (lf 3154436111) (lf 8560027915313891016712) (lf 3154436111) (lf 3154436111)) (node (lf 134704470319301) (lf 108861583835174) (lf 134704470319301) (lf 134704470319301)) (node (lf 3211529) (lf 1108000970208362564) (lf 3211529) (lf 3211529)) (lf 927837191689322542))) (node (node (node (lf 42333143965709) (lf 6198817656675055681552) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416622761) (lf 1044919785341386764) (lf 12416622761) (lf 12416622761)) (node (lf 843815) (lf 135253084520516) (lf 843815) (lf 843815)) (lf 3342667)) (node (node (lf 12349284500) (lf 8855401018067335692328) (lf 12349284500) (lf 12349284500)) (node (lf 1515697) (lf 1044916486940721166) (lf 1515697) (lf 1515697)) (node (lf 8523751527) (lf 1126008768829538374) (lf 8523751527) (lf 8523751527)) (lf 3359103)) (node (node (lf 57727649128487) (lf 6051171642093026263048) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928551710733) (lf 9002920913168100835342) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905574121656) (lf 1098987168514752550) (lf 136905574121656) (lf 136905574121656)) (lf 810737553727979550)) (node (node (lf 11879702697) (lf 1098953083654062088) (lf 11879702697) (lf 11879702697)) (node (lf 16510542022) (lf 115462009684038) (lf 16510542022) (lf 16510542022)) (node (lf 3473689) (lf 1098993771087822918) (lf 3473689) (lf 3473689)) (lf 981883685752750132))) (node (node (node (lf 918828892453707914) (lf 6715371533333206204444) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1548349) (lf 909804095509151756) (lf 1548349) (lf 1548349)) (node (lf 132506789404873) (lf 16376283252) (lf 132506789404873) (lf 132506789404873)) (lf 3473761)) (node (node (lf 10478164998020239958028) (lf 9298086854736732602422) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 47834058006599) (lf 137448483930126) (lf 47834058006599) (lf 47834058006599)) (node (lf 8255348851) (lf 1126035157108605046) (lf 8255348851) (lf 8255348851)) (lf 900809545336029200)) (node (node (lf 32438747504683) (lf 1062930885047582728) (lf 32438747504683) (lf 32438747504683)) (node (lf 1062962225558880396) (lf 1212454) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1135045110511911098) (lf 1107993268392067114) (lf 1135045110511911098) (lf 1135045110511911098)) (lf 819747502097350696)) (node (node (lf 483383) (lf 9224281838754483224584) (lf 483383) (lf 483383)) (node (lf 138003407855819) (lf 1126027460124557416) (lf 138003407855819) (lf 138003407855819)) (node (lf 3227941) (lf 9076861044835752968266) (lf 3227941) (lf 3227941)) (lf 900822190994817082)))) (node (node (node (node (lf 1122313) (lf 1080976071694614604) (lf 1122313) (lf 1122313)) (node (lf 1098979476296204436) (lf 8707502790911056789516) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6376087631) (lf 111061680865316) (lf 6376087631) (lf 6376087631)) (lf 3424567)) (node (node (lf 7600842271574514024582) (lf 1134992876461064220) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16980091037) (lf 9224254819355742208012) (lf 16980091037) (lf 16980091037)) (node (lf 8255266891) (lf 107762474844198) (lf 8255266891) (lf 8255266891)) (lf 3285391)) (node (node (lf 270365) (lf 78073982926862) (lf 270365) (lf 270365)) (node (lf 12101532535098123517960) (lf 882783596853903374) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 2023543) (lf 8707755005684329529380) (lf 2023543) (lf 2023543)) (lf 918823944382414872)) (node (node (lf 130304812884109) (lf 891797397742075912) (lf 130304812884109) (lf 130304812884109)) (node (lf 1646737) (lf 135250266194038) (lf 1646737) (lf 1646737)) (node (lf 1056889) (lf 1126027458379579434) (lf 1056889) (lf 1056889)) (lf 954857689941966892))) (node (node (node (lf 900812294115631238) (lf 1117010366271782998) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 3825655849) (lf 111060070252556) (lf 3825655849) (lf 3825655849)) (node (lf 1892515) (lf 13288128554) (lf 1892515) (lf 1892515)) (lf 3162439)) (node (node (lf 117110136348821) (lf 7822203205952626606120) (lf 117110136348821) (lf 117110136348821)) (node (lf 860289795624386718) (lf 9076842996352382992396) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 13429734148749316948012) (lf 891820488694218820) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3449251)) (node (node (lf 30239724216359) (lf 76974940848136) (lf 30239724216359) (lf 30239724216359)) (node (lf 1486246157188972619) (lf 1125977980355821582) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 136356019617974) (lf 14093205542) (lf 136356019617974) (lf 136356019617974)) (lf 900809546141335580)) (node (node (lf 12752117902) (lf 882780298319020040) (lf 12752117902) (lf 12752117902)) (node (lf 134154714497220) (lf 108861583835178) (lf 134154714497220) (lf 134154714497220)) (node (lf 3326221) (lf 9003074065242245660740) (lf 3326221) (lf 3326221)) (lf 981880387217866798))) (node (node (node (lf 1207006484530069517) (lf 9298086833846011674640) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 16711622825) (lf 738667307253137420) (lf 16711622825) (lf 16711622825)) (node (lf 16577798375) (lf 129755660517446) (lf 16577798375) (lf 16577798375)) (lf 3375445)) (node (node (lf 120407194837147) (lf 1134999473530830888) (lf 120407194837147) (lf 120407194837147)) (node (lf 1663171) (lf 10335928334) (lf 1663171) (lf 1663171)) (node (lf 8523472943) (lf 134154512711796) (lf 8523472943) (lf 8523472943)) (lf 3473791)) (node (node (lf 89464347826477860678582280) (lf 7305550239107557474312) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12249124504285601153036) (lf 1062964970310696974) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 69827243696219) (lf 127557442535462) (lf 69827243696219) (lf 69827243696219)) (lf 900809546275553310)) (node (node (lf 11879686289) (lf 8560172030501967134728) (lf 11879686289) (lf 11879686289)) (node (lf 5973401625) (lf 1126008768426885190) (lf 5973401625) (lf 5973401625)) (node (lf 3391773) (lf 9076897071433748742214) (lf 3391773) (lf 3391773)) (lf 98966986276916))) (node (node (node (lf 43432789811215) (lf 9297942725255005323292) (lf 43432789811215) (lf 43432789811215)) (node (lf 8389107771) (lf 1098955282677284876) (lf 8389107771) (lf 8389107771)) (node (lf 136905372803273) (lf 135255500439656) (lf 136905372803273) (lf 136905372803273)) (lf 3162467)) (node (node (lf 103914386137229) (lf 9298122893429356281928) (lf 103914386137229) (lf 103914386137229)) (node (lf 1468229559387799623) (lf 882790198889971726) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1007731) (lf 115459727081508) (lf 1007731) (lf 1007731)) (lf 963859940119330832)) (node (node (lf 1342130966965370923) (lf 10335879176) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 52232104534031) (lf 13557203018) (lf 52232104534031) (lf 52232104534031)) (node (lf 114852675792889672658419804) (lf 1062958370958917674) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 927833893154439208)) (node (node (lf 1378164162030911540) (lf 1108000966181830664) (lf 1378164162030911540) (lf 1378164162030911540)) (node (lf 137453652033738) (lf 1126035156705951862) (lf 137453652033738) (lf 137453652033738)) (node (lf 3162407) (lf 1062977069502005352) (lf 3162407) (lf 3162407)) (lf 963872585778118714)))) (node (node (node (node (lf 40134926082057) (lf 954876381639639118) (lf 40134926082057) (lf 40134926082057)) (node (lf 65424767508519) (lf 738671712144752652) (lf 65424767508519) (lf 65424767508519)) (node (lf 8523604055) (lf 137449960325156) (lf 8523604055) (lf 8523604055)) (lf 3408193)) (node (node (lf 10035244966473436872712) (lf 7896107270340352737310) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 8523341883) (lf 9076689873965052117004) (lf 8523341883) (lf 8523341883)) (node (lf 15906726091) (lf 129752707727398) (lf 15906726091) (lf 15906726091)) (lf 3457393)) (node (node (lf 1351717) (lf 344097) (lf 1351717) (lf 1351717)) (node (lf 15638012103) (lf 1044913185855160334) (lf 15638012103) (lf 15638012103)) (node (lf 69826975260759) (lf 1044950573277577252) (lf 69826975260759) (lf 69826975260759)) (lf 981874339165716504)) (node (node (lf 1062952877965025420) (lf 1107970179856252936) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 117661972979906) (lf 882795696850763812) (lf 117661972979906) (lf 117661972979906)) (node (lf 3318163) (lf 1108019656671526954) (lf 3318163) (lf 3318163)) (lf 1116987276527599660))) (node (node (node (lf 10403029131) (lf 1135039058432458864) (lf 10403029131) (lf 10403029131)) (node (lf 3825639449) (lf 134149814779916) (lf 3825639449) (lf 3825639449)) (node (lf 128658297077922) (lf 15838576682) (lf 128658297077922) (lf 128658297077922)) (lf 3342663)) (node (node (lf 116560313417877) (lf 7822239234749645635624) (lf 116560313417877) (lf 116560313417877)) (node (lf 1056829) (lf 9933275150) (lf 1056829) (lf 1056829)) (node (lf 139104396091565) (lf 1098986071553638468) (lf 139104396091565) (lf 139104396091565)) (lf 3244411)) (node (node (lf 1324114368627277863) (lf 7231754255613330292744) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 8634004080183119200394) (lf 945864782928986126) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528440393833) (lf 909834881834975270) (lf 66528440393833) (lf 66528440393833)) (lf 963859940924637212)) (node (node (lf 7583703087) (lf 1044909887320277000) (lf 7583703087) (lf 7583703087)) (node (lf 1761367) (lf 129752305074218) (lf 1761367) (lf 1761367)) (node (lf 3408145) (lf 945866985710370886) (lf 3408145) (lf 3408145)) (lf 95668451393582))) (node (node (node (lf 95118293049483) (lf 7822176175558769311768) (lf 95118293049483) (lf 95118293049483)) (node (lf 8254873643) (lf 945846091096817676) (lf 8254873643) (lf 8254873643)) (node (lf 1908841) (lf 14094516298) (lf 1908841) (lf 1908841)) (lf 3359067)) (node (node (lf 837756402579759242) (lf 9298059828740921819182) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 178125984563269) (lf 107761669537806) (lf 178125984563269) (lf 178125984563269)) (node (lf 7584194665) (lf 1099005862762938472) (lf 7584194665) (lf 7584194665)) (lf 734172510832263184)) (node (node (lf 128105521160357) (lf 84672328564744) (lf 128105521160357) (lf 128105521160357)) (node (lf 13758980237) (lf 8707908115977032499214) (lf 13758980237) (lf 13758980237)) (node (lf 114248139091603013227069498) (lf 1108015258624950310) (lf 114248139091603013227069498) (lf 114248139091603013227069498)) (lf 963859941058854942)) (node (node (lf 16174686353) (lf 8560181037701221892104) (lf 16174686353) (lf 16174686353)) (node (lf 8120901705) (lf 1126010967450140746) (lf 8120901705) (lf 8120901705)) (node (lf 3359007) (lf 1098993771356258378) (lf 3359007) (lf 3359007)) (lf 927841589735833654))) (node (node (node (lf 87420906365063) (lf 9297996768450533867548) (lf 87420906365063) (lf 87420906365063)) (node (lf 4094009373) (lf 891789696731267084) (lf 4094009373) (lf 4094009373)) (node (lf 1117024664621465768) (lf 137455463252086) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3309923)) (node (node (lf 103364630315148) (lf 9298122900026426048596) (lf 103364630315148) (lf 103364630315148)) (node (lf 8486430125394151096454) (lf 1062934183985119246) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68727329169461) (lf 909817289648717860) (lf 68727329169461) (lf 68727329169461)) (lf 1134996725959720976)) (node (node (lf 33538124898341) (lf 107761266884616) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893197967) (lf 16375775348) (lf 13893197967) (lf 13893197967)) (node (lf 114852675792886373586534460) (lf 1044946171204288554) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 1080956280485314600)) (node (node (lf 7852236853) (lf 9076842994153359736840) (lf 7852236853) (lf 7852236853)) (node (lf 1126020317460381850) (lf 13154598980) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326247) (lf 1099008065544290412) (lf 3326247) (lf 3326247)) (lf 918844288233209928))))) (node (node (node (node (node (lf 1335435) (lf 1117002669690388552) (lf 1335435) (lf 1335435)) (node (lf 134702591025301) (lf 78074720927756) (lf 134702591025301) (lf 134702591025301)) (node (lf 6241820749) (lf 15838953580) (lf 6241820749) (lf 6241820749)) (node (lf 3244331) (lf 1126035160866701430) (lf 3244331) (lf 3244331))) (node (node (lf 113810124955783) (lf 9298086840443081441308) (lf 113810124955783) (lf 113810124955783)) (node (lf 12685107357) (lf 1098955282677317644) (lf 12685107357) (lf 12685107357)) (node (lf 893035) (lf 115459728031780) (lf 893035) (lf 893035)) (lf 3309929)) (node (node (lf 10551960982613844549646) (lf 81372988317704) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 40136939708425) (lf 7453223274187839537166) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905641074869) (lf 945863684893736996) (lf 136905641074869) (lf 136905641074869)) (lf 774708756306296856)) (node (node (lf 90673421238059478307651596) (lf 129751499767816) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1695945) (lf 10335977514) (lf 1695945) (lf 1695945)) (node (lf 139105000063164) (lf 129756465823786) (lf 139105000063164) (lf 139105000063164)) (lf 810742501865848876))) (node (node (node (lf 92919001325703) (lf 1135020366734786638) (lf 92919001325703) (lf 92919001325703)) (node (lf 12752191671) (lf 1062930885316018188) (lf 12752191671) (lf 12752191671)) (node (lf 778329) (lf 1720358) (lf 778329) (lf 778329)) (lf 3547567)) (node (node (lf 9731956873) (lf 9298113863140357341214) (lf 9731956873) (lf 9731956873)) (node (lf 8523341855) (lf 1044950571666964492) (lf 8523341855) (lf 8523341855)) (node (lf 68726792478765) (lf 108861986488362) (lf 68726792478765) (lf 68726792478765)) (lf 3342709)) (node (node (lf 160532187676709) (lf 16509747233) (lf 160532187676709) (lf 160532187676709)) (node (lf 128106595131529) (lf 891790796242894862) (lf 128106595131529) (lf 128106595131529)) (node (lf 113039213253971786519593046) (lf 9076843009546522525732) (lf 113039213253971786519593046) (lf 113039213253971786519593046)) (lf 734173611149213724)) (node (node (lf 25841409253391) (lf 7305649318299359805448) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327672045637) (lf 1098968478964940836) (lf 64327672045637) (lf 64327672045637)) (node (lf 3514795) (lf 9076707919149887209540) (lf 3514795) (lf 3514795)) (lf 837765199141748782))) (node (node (node (lf 909811796654784651) (lf 6420151563962208682000) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 12416639145) (lf 882790198755753996) (lf 12416639145) (lf 12416639145)) (node (lf 7047274535) (lf 111063828348996) (lf 7047274535) (lf 7047274535)) (lf 3195211)) (node (node (lf 10330573028833030774792) (lf 9298086847040151207976) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1564849) (lf 891794099609845774) (lf 1564849) (lf 1564849)) (node (lf 1080994218401956012) (lf 1062958374046236742) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3473789)) (node (node (lf 31338833174565) (lf 8707493781512778776584) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551710789) (lf 945866981952274446) (lf 59928551710789) (lf 59928551710789)) (node (lf 136905641238713) (lf 909835981346619430) (lf 136905641238713) (lf 136905641238713)) (lf 756694358199435294)) (node (node (lf 7583703081) (lf 891787497708011528) (lf 7583703081) (lf 7583703081)) (node (lf 135254360342726) (lf 1098986071150985284) (lf 135254360342726) (lf 135254360342726)) (node (lf 3375385) (lf 9224281872839343685702) (lf 3375385) (lf 3375385)) (lf 927840490224205876))) (node (node (node (lf 774704907479523466) (lf 7895918118056491204636) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 137451705696443) (lf 76968632827916) (lf 137451705696443) (lf 137451705696443)) (node (lf 13282160193960348811304) (lf 137452510462026) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3375457)) (node (node (lf 1279055281669775372) (lf 9298239972726016966702) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 116561655931074) (lf 129751902421006) (lf 116561655931074) (lf 116561655931074)) (node (lf 16175145137) (lf 1126029659550466156) (lf 16175145137) (lf 16175145137)) (lf 810737552788455440)) (node (node (lf 1044931881915941000) (lf 909808497716707336) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 13758931085) (lf 9224480000436622770190) (lf 13758931085) (lf 13758931085)) (node (lf 138555311341786) (lf 1044942872669356074) (lf 138555311341786) (lf 138555311341786)) (lf 783718705078321192)) (node (node (lf 483381) (lf 8560199052099731406856) (lf 483381) (lf 483381)) (node (lf 67626341195851) (lf 137453047545978) (lf 67626341195851) (lf 67626341195851)) (node (lf 3522847) (lf 9076843030437243453514) (lf 3522847) (lf 3522847)) (lf 1116992774085738550)))) (node (node (node (node (lf 13355786375) (lf 954875282128011340) (lf 13355786375) (lf 13355786375)) (node (lf 846777897163456660) (lf 7305550241306580729868) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 6241755165) (lf 11006197796) (lf 6241755165) (lf 6241755165)) (lf 3227955)) (node (node (lf 7600842263877932630150) (lf 8855401011470265925660) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16980091061) (lf 8707745985290935238668) (lf 16980091061) (lf 16980091061)) (node (lf 1007723) (lf 1107975678622351396) (lf 1007723) (lf 1007723)) (lf 3244397)) (node (node (lf 104464276209806) (lf 81373256753164) (lf 104464276209806) (lf 104464276209806)) (node (lf 57729259970569) (lf 9002749776382260445198) (lf 57729259970569) (lf 57729259970569)) (node (lf 1135043461982617780) (lf 7453376408669798318116) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 837759151089598488)) (node (node (lf 103915460010125) (lf 84671522455560) (lf 103915460010125) (lf 103915460010125)) (node (lf 1974477) (lf 127553684799592) (lf 1974477) (lf 1974477)) (node (lf 115457138711704186634616894) (lf 1062977062656868394) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 918828892922937388))) (node (node (node (lf 110512261243017) (lf 116559172321364) (lf 110512261243017) (lf 110512261243017)) (node (lf 16510337207) (lf 9395585036) (lf 16510337207) (lf 16510337207)) (node (lf 194621209395302) (lf 16509747238) (lf 194621209395302) (lf 194621209395302)) (lf 3260741)) (node (node (lf 99516339658901) (lf 1134993975972691998) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819292335) (lf 1126015364959780876) (lf 12819292335) (lf 12819292335)) (node (lf 62129722466349) (lf 134150754304042) (lf 62129722466349) (lf 62129722466349)) (lf 3375481)) (node (node (lf 94569275629730) (lf 135254024134774) (lf 94569275629730) (lf 94569275629730)) (node (lf 50033081294923) (lf 1062927584633110542) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905775440087) (lf 9224480012531250675748) (lf 136905775440087) (lf 136905775440087)) (lf 810737553593761820)) (node (node (lf 104465417232526) (lf 9002749773083725561864) (lf 104465417232526) (lf 104465417232526)) (node (lf 117112149942421) (lf 14094073894) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326217) (lf 1126015368717877316) (lf 3326217) (lf 3326217)) (lf 927848737299611694))) (node (node (node (lf 42334217707533) (lf 6420223621556246741008) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416622745) (lf 1062934183850901516) (lf 12416622745) (lf 12416622745)) (node (lf 7986798663) (lf 111063962566726) (lf 7986798663) (lf 7986798663)) (lf 3391821)) (node (node (lf 12349284488) (lf 9298122875837170237480) (lf 12349284488) (lf 12349284488)) (node (lf 104466222612656) (lf 1062930885450235918) (lf 104466222612656) (lf 104466222612656)) (node (lf 8523751503) (lf 1126010967852793930) (lf 8523751503) (lf 8523751503)) (lf 3383707)) (node (node (lf 31338833174537) (lf 639585916427550728) (lf 31338833174537) (lf 31338833174537)) (node (lf 51132458639373) (lf 9076707889463073259534) (lf 51132458639373) (lf 51132458639373)) (node (lf 2056315) (lf 1107994367903711270) (lf 2056315) (lf 2056315)) (lf 819744752982736926)) (node (node (lf 11879702673) (lf 1125974681820938248) (lf 11879702673) (lf 11879702673)) (node (lf 5973401685) (lf 1044943975134068806) (lf 5973401685) (lf 5973401685)) (node (lf 3490073) (lf 1108000970342580294) (lf 3490073) (lf 3490073)) (lf 1080962877555081268))) (node (node (node (lf 918828892453732493) (lf 756690507761254428) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4094124085) (lf 115458116468748) (lf 4094124085) (lf 4094124085)) (node (lf 132506789404841) (lf 16510500982) (lf 132506789404841) (lf 132506789404841)) (lf 3490145)) (node (node (lf 10478164998020239958028) (lf 9298113876334496874550) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12027736550504854519879) (lf 738675010813853710) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 958579) (lf 882795691481808932) (lf 958579) (lf 958579)) (lf 918823943845543952)) (node (node (lf 10994736881380318609451) (lf 1098959682066612232) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 1695823) (lf 1212458) (lf 1695823) (lf 1695823)) (node (lf 138004414546106) (lf 1126007667169984554) (lf 138004414546106) (lf 138004414546106)) (lf 837761900606865448)) (node (node (lf 7718002743) (lf 1044950571398529032) (lf 7718002743) (lf 7718002743)) (node (lf 120410684874907) (lf 1099008061383540844) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260709) (lf 9224434997425697816650) (lf 3260709) (lf 3260709)) (lf 918836589504331834)))) (node (node (node (node (lf 22541666230281) (lf 1117004868713644108) (lf 22541666230281) (lf 22541666230281)) (node (lf 1098981675319459988) (lf 9002650696090946486284) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8523604059) (lf 14094204964) (lf 8523604059) (lf 8523604059)) (lf 3506491)) (node (node (lf 9346855575561) (lf 9297915704756752678942) (lf 9346855575561) (lf 9346855575561)) (node (lf 1564735) (lf 945864782794768396) (lf 1564735) (lf 1564735)) (node (lf 8255266859) (lf 108861986488358) (lf 8255266859) (lf 8255266859)) (lf 3309935)) (node (node (lf 270361) (lf 78073982959630) (lf 270361) (lf 270361)) (node (lf 13490512069) (lf 891790796242862094) (lf 13490512069) (lf 13490512069)) (node (lf 69827109511255) (lf 9076689887159191650340) (lf 69827109511255) (lf 69827109511255)) (lf 927831143637172248)) (node (node (lf 846773498580074636) (lf 115459056795656) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1974417) (lf 137449289449594) (lf 1974417) (lf 1974417)) (node (lf 1056881) (lf 1099008059235991594) (lf 1056881) (lf 1056881)) (lf 963864889196724268))) (node (node (node (lf 900812294652502150) (lf 1135024764781297750) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 3825655833) (lf 14094008332) (lf 3825655833) (lf 3825655833)) (node (lf 1925315) (lf 13556596778) (lf 1925315) (lf 1925315)) (lf 3211591)) (node (node (lf 98966516727957) (lf 9297942731852075089960) (lf 98966516727957) (lf 98966516727957)) (node (lf 516157) (lf 9003074034455920082956) (lf 516157) (lf 516157)) (node (lf 13429788191944845393964) (lf 115461875515460) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3506553)) (node (node (lf 56628003282983) (lf 6051162634893771505672) (lf 56628003282983) (lf 56628003282983)) (node (lf 129207314784459) (lf 7453367389375915655182) (lf 129207314784459) (lf 129207314784459)) (node (lf 1117028512710705334) (lf 129749620178982) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 918823944650850332)) (node (node (lf 1450033) (lf 891787497707978760) (lf 1450033) (lf 1450033)) (node (lf 117112082825364) (lf 111060607123498) (lf 117112082825364) (lf 117112082825364)) (node (lf 3211535) (lf 9076861041537218084932) (lf 3211535) (lf 3211535)) (lf 1080959579020197934))) (node (node (node (lf 1207006484530167821) (lf 9298239956233342550032) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 16711622809) (lf 7231862344203410636812) (lf 16711622809) (lf 16711622809)) (node (lf 15638257863) (lf 134153707094086) (lf 15638257863) (lf 15638257863)) (lf 3391829)) (node (node (lf 120407060603019) (lf 6862999537914772619308) (lf 120407060603019) (lf 120407060603019)) (node (lf 1728707) (lf 90169483231246) (lf 1728707) (lf 1728707)) (node (lf 13503521123394619293742) (lf 135254024339574) (lf 13503521123394619293742) (lf 13503521123394619293742)) (lf 3506559)) (node (node (lf 97318121808009) (lf 7453124191697502322696) (lf 97318121808009) (lf 97318121808009)) (node (lf 12249124504285601103884) (lf 1098993767329726478) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 69827243696187) (lf 134154512400422) (lf 69827243696187) (lf 69827243696187)) (lf 918823944785068062)) (node (node (lf 16174686381) (lf 8707745983091911983112) (lf 16174686381) (lf 16174686381)) (node (lf 5973385289) (lf 115462278119498) (lf 5973385289) (lf 5973385289)) (node (lf 3473693) (lf 9224471024023693590598) (lf 3473693) (lf 3473693)) (lf 837769597188259894))) (node (node (node (lf 43433863553039) (lf 7600878299267658596380) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094074925) (lf 1107962482066243596) (lf 4094074925) (lf 4094074925)) (node (lf 136905372803241) (lf 135255768875116) (lf 136905372803241) (lf 136905372803241)) (lf 3195235)) (node (node (lf 86321998758028) (lf 9298239987019668127816) (lf 86321998758028) (lf 86321998758028)) (node (lf 127008023109831) (lf 891797398144729102) (lf 127008023109831) (lf 127008023109831)) (node (lf 2007157) (lf 1044925280483065892) (lf 2007157) (lf 2007157)) (lf 981874338628845584)) (node (node (lf 1417261) (lf 90169080578056) (lf 1417261) (lf 1417261)) (node (lf 5302214671) (lf 1720468) (lf 5302214671) (lf 5302214671)) (node (lf 114852675792889672658419772) (lf 1098987168514752554) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 954855490918711336)) (node (node (lf 1482805) (lf 1126015364691345416) (lf 1482805) (lf 1482805)) (node (lf 120410617757850) (lf 11007115300) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211559) (lf 1099005866521034856) (lf 3211559) (lf 3211559)) (lf 1080966176089964602)))) (node (node (node (node (lf 1188989886728896521) (lf 963883580894396494) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 4228309031) (lf 81373256007692) (lf 4228309031) (lf 4228309031)) (node (lf 6376054815) (lf 344102) (lf 6376054815) (lf 6376054815)) (lf 3440961)) (node (node (lf 10035244966473436856328) (lf 9298059819944828796958) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 4228309039) (lf 9224263826554996965388) (lf 4228309039) (lf 4228309039)) (node (lf 16846250187) (lf 134150754304038) (lf 16846250187) (lf 16846250187)) (lf 3482023)) (node (node (lf 29140078370853) (lf 13288128545) (lf 29140078370853) (lf 29140078370853)) (node (lf 13490512009) (lf 1062927584633077774) (lf 13490512009) (lf 13490512009)) (node (lf 69826975260727) (lf 1062964971787092004) (lf 69826975260727) (lf 69826975260727)) (lf 1080953530968047640)) (node (node (lf 1062952877763625100) (lf 1125984578365767688) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119860996235458) (lf 891802896105521188) (lf 119860996235458) (lf 119860996235458)) (node (lf 3350935) (lf 1126034055449444394) (lf 3350935) (lf 3350935)) (lf 1135001675037114412))) (node (node (node (lf 13624254603) (lf 131952335110256) (lf 13624254603) (lf 13624254603)) (node (lf 8120639541) (lf 135249326424076) (lf 8120639541) (lf 8120639541)) (node (lf 1892455) (lf 16375513130) (lf 1892455) (lf 1892455)) (lf 3424585)) (node (node (lf 1253401) (lf 9297978760649094119464) (lf 1253401) (lf 1253401)) (node (lf 401441) (lf 84672328613902) (lf 401441) (lf 401441)) (node (lf 132507057627309) (lf 1107993270808395844) (lf 132507057627309) (lf 132507057627309)) (lf 3277179)) (node (node (lf 1324114369164148775) (lf 7305541231908302716936) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 8634058123378647646346) (lf 8560181040999756775438) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 113643749955258445145505848) (lf 115461874810918) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 1080953531236483100)) (node (node (lf 3288703017) (lf 1098953083654029320) (lf 3288703017) (lf 3288703017)) (node (lf 65426915254343) (lf 135249863295018) (lf 65426915254343) (lf 65426915254343)) (node (lf 3440913) (lf 8560199086184591867974) (lf 3440913) (lf 3440913)) (lf 819754099167117364))) (node (node (node (lf 112711552835723) (lf 9297915701458217795608) (lf 112711552835723) (lf 112711552835723)) (node (lf 11585104751533025091626) (lf 8560027917512914272268) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 66528037642313) (lf 127556905664586) (lf 66528037642313) (lf 66528037642313)) (lf 3391835)) (node (node (lf 981871590655615114) (lf 9298086850338686091310) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 178126521434181) (lf 108861181181966) (lf 178126521434181) (lf 178126521434181)) (node (lf 13577380161132188991536) (lf 1108013062017695848) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 734173610343907344)) (node (node (lf 128104447385737) (lf 738671711876317192) (lf 128104447385737) (lf 128104447385737)) (node (lf 130305886871749) (lf 9003056021156922195982) (lf 130305886871749) (lf 130305886871749)) (node (lf 114248065300118170422165562) (lf 1108019656671526950) (lf 114248065300118170422165562) (lf 114248065300118170422165562)) (lf 1080953531370700830)) (node (node (lf 8855234388183685070992) (lf 8707754990291166740488) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5973286937) (lf 127557442895976) (lf 5973286937) (lf 5973286937)) (node (lf 3408159) (lf 1108000970611015754) (lf 3408159) (lf 3408159)) (lf 954863187500105782))) (node (node (node (lf 96217938927759) (lf 7822338307344378200092) (lf 96217938927759) (lf 96217938927759)) (node (lf 8389107757) (lf 909804095509184524) (lf 8389107757) (lf 8389107757)) (node (lf 1080992019110232232) (lf 90170288554020) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3342691)) (node (node (lf 1302559) (lf 9298239993616737894484) (lf 1302559) (lf 1302559)) (node (lf 8486466154191170060422) (lf 1107970180258906126) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13724936103172250681396) (lf 115459727114276) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 89619862372368)) (node (node (lf 24741897609229) (lf 108860778528776) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893165199) (lf 16509993078) (lf 13893165199) (lf 13893165199)) (node (lf 139105067245805) (lf 1062960569982205994) (lf 139105067245805) (lf 139105067245805)) (lf 1116985077504344104)) (node (node (lf 7852171301) (lf 9224416946743304585224) (lf 7852171301) (lf 7852171301)) (node (lf 6241869909) (lf 13288816710) (lf 6241869909) (lf 6241869909)) (node (lf 3424553) (lf 1108015264799047788) (lf 3424553) (lf 3424553)) (lf 927851485340483656))))))
set_option maxRecDepth 524288 in
private def p27043 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19ce1688ee68c3f0a4475145ff82aa0b0430f86b50bfd189616084290ce618927b2c1810bd1186e30d82c09ec70b0431386249ec300441804f5f807602840354f5d892a125c2448d7e9c3b124c2438d9a965b13cc27a8e068d2710bc70e8692836b2cb40d48b1c836706cc16381b49eb70d1c16e4f5989220cc27aacf55074138b631b85ea8bd317a409146758cea10ba2cec59d066a0f8c71683a185ae0e827abc4911c8d3d561f18e469e6f112c79b4e2d877a38b2720ce41066918a631a86b90c513d4e1828f519daa0bc27a7ced305b904860ff81209d0b3a140a04f2b88a63caa7a6c151027d3d2e1f783408d5b1a5435646bf8d2a1afa7a4c00f00153d1e7108e769e8b0bd47a1c6370c093aee0c081729ccb049c2f4c42f1d7617a235ec4870cf519e679e86388abf13b424785731cca157c35e86789e83137426b463b8c76050279fcf350c713cf635586929e77385c3154f399d7a0b8279bc48f1c5904a60a581289e6b1aac34984d89e67124c7144f318c0e0bd2797c3ef079119ee33d842e9e5b396409f46918d761a42795ce69028119fe33f842e8cef19dc2174f29835605c2793c1ab02e938ae18282dc8c8709740b945d1885e38ac17840c7818e0c4c32185d09e4b00640e0804b0d6d3c8e2cb81c708c6137a34bc49109ae0cc42eec64b0d2d032606480ba8577009c0674105852a161a076c1050bba1b3c2dd85d301360aec0764f218a12161278fc1d503393c76140857a8b8f3bcc2e34f1b849203322f3c47508ee00d21abc2db06ad0c461eb82db062116a608183e90b52179a174c4c105d13c661ea80c29e2f0464026840f01dd3c5608a827d009603ba789c2d707620e7a788c03f06753c3e0d8808e9e1b0c6423d4f0b86c200fc03445c58b8a190e31386429ddf102c7774f098d42170e33885c29e0f072404d4f0588aa10f2781c2d306360b92780c11704860f840618ef90a813bd620882811de93a0636485d98ce217622eac49b0ad10f6674084de81d70f6408a8243018e175407546298c520b8277fc04300153bf608a80ea9ddf045c7774efb8582031430f85cb8d6a172a76dc61f05811ade08b8eda8b9f172c35a85be8b4f0f8408b86b70b4e173c0614ef98d6e3bde33885ce9d9f06f426f46578236002a2e0c4f91d9d16862d08657075116962d285c08b5316a43314ef58afa1b242d385d901d53bce36785dc9de30b441744eef818e175407746a98d761aa2776c47b02c9016602c800a9dd700fc0054131823604c2774c0b50a153b9e19382e49d8b3b140924ee58b521712771ce2b085d39362178e4d066117562ea86c50b913b8608a8411050215f436485a70bb203b234ec5a50d393b7e012800a8b47045c2d1869a8c0316a43004edd808a002a76dc09f0b7e168e2d185cb0189017e02f800a9db3114c76bc2f31dab0b7c769ce390c693b460e484de9d9f09ec2be46b18d621b0e36286c29d9b38840b94ecb85c218cc764c5f3024d3b1e305813e9d8b17c4318c6650c613b0e2d485d09d8304ac0b24ebf85ba3af621786291d771ae433a4eb9807a002a428c34902fe025c42845ab8d7216aa75bc04100153ad60e9812b02c50c0616983009d6722c40774eb1807a01aa757c59107fe1564366c4290b1e3a7c33346c18d9a1b3c3604ead85520b3a755c2af044d3aa61ce83f69d4f0b34430c2c5035d216603b807510b1216e42d807310c1187630e82c09c3f10bc70f81709d4b137422084d685cf0b441734e8d8236058a469c03d00cd19ce2d48672918316442ca88d28d67168c35948b1885217543628668854b230415288b081cf3a340734ea380ca03ea750c6c50cad19be2d3866f08513a7e36786cc8c271b143094e9d8936132274dc4790a993a6624d84c69d2f074c145812b032d3a560958e9385160842748c28b03a60b3a747c49b08793a362ec82c10b4e188a745c0cf016d39fe1688e7e9d13094c0674e459c8a05ca2fbc42f0bee04f2743ce170c8d3a1603d85f90b731aac2dc42f985a60be2741c6c50ba93a06160869d0d3e188273fc3af073d1af635586bc9cfb10a432e86cf0ccd39ee301868b8d721a2a73cc20d026518ee73382f08c0f199431d459b8b36181a73bc1a702e939d6092860b9ca217d22cfc59f0c1539ce30582dd0b3e18ca738c499066a39be72281749cdb39041784e6b828217f62cf85fc9cd317f417a859f0c7916de35d85b69ccf18ec33285fa9c8f391c21746498d561922732c487085d17ce2cf85f29cc70b541b082e89cc3060472fc1271cbb39443014e5b835205c272cc42f0bef17dc35d86769caf052c0924e55835a0502729c30505e1394635c85e88b631ae42d84e4f8b3a0cca726ce1d0c91392e050800d1c9300ec0474e478cfa192c19a4e458c12192e332864a8b3b192c217859d0cf9385622681a90b323852721c03b0022002a720c6370c8d38fe1a38e3d86660b8471dc6451c731ae43144e37807602840474e35828604f22ccc6050b3217dc09e4437887210dc719c03b001a002a718c03b001538be1a382e09c5b10bc17a8e2b8cee18de35d86368c0f181c0b94e29885e387c0ba4e278d56181a712c1751c37114c70d4e238cf210ba708ce111c4310bc70fc6071c3b1aac33c4e1b828238663028e178d7617da70ac1a91c27124c0ba4e11835205d2707c1a90281) (q (ReplayFast.packedGroup 6 0x181c60b8e37161205c452a83771f3e304a584c1a9035633c40088b008d533edc32644b38d52112421786311c4619242598b09158233d41988ea306e20f8c7e78d0499eb1aa4224842f0c0e388c32484b316122b041a38e371a09295619884af09ad1aa62248e231e7a192471384b315821aa40b881750306096c52a83311d460dc41bb83e3160a296471884390add295622484af09ae0dc460946a9889210bc3038e230c9212cc5848ac1035238dc67844b396122b042248e23085e19dc71386490cfa18c43548a5519ea0cc4751836f07c6341c0ba84b304b63ebc2678d1107420ef4110852c9a2333bc70f8cf69a0f112471186491d460f8c217863103523f3c6774cf594aa2b041a38c1094ab112433b8e171c4619245608a5519ea0cc4259836f1f6233dc110814094ab1124711867d0c922b040d081a903562c0467a83311f460dbc0c18a55014a392267ac3171d212c265608b0919ea344234cc59f0d3133d622483711f2a341c711842f0c92181c7674b09958233d40d48ac1089210bc3188b091a0e0d1c7ca84b306de347470fc4571f052c2656081a9089238840b8818314ba19dc70b8d4d161238c40d48e2102e219dc3368e230c9210d47c88d1d09663df41a181511e0626aa6a6c2211ca92b0622481811c4610bc71386490c0e05c40d48ac1184e353471b8c229a9b004470f4ac1958211247118649030219f471381711f460d1c0d48c2095833fbc56084491c4619240c0867d1c4e05c433a8e51085e181c0c08fa3068606a46a68e3786e20cd41f183a1077a3e92560cfef0892388c32481810cfa389c0b88fa3069a0d0c0d581a9034219d47288ac1086a115c7d08f031f4d2b067c88fc91ee63f1c1d78a1f158225841bf8e369f933f245d84fef8892388c0c08e2702e206a46134fed874638ba7f5c56f0ace0a242c44fe9851e16227f3c24b0a913f667ec80689fc73f8c19a4fe5863a0bf27f1c3e3073d3e4618c8f9105f93f861b98ece9fbf166c2f64fdd85ce0e34778422f8fc208ae11782c504553b3e76782f09f9f0d1c7e74fdb885e18c47e74fd9852206627ebc3471fab388c21786490c623f4e1998fd187c63f3e1cf83a305c13f361d682e68b5310642d44fcb87e20e7a7e4c3af1f8f0c5c1714eef86063bba7b7c6091c4e18c43258e2305ba0cc421f8f6e9f7f0ef47df4fc584aa15226a6cef1075a35327d3ce311f4d3e461b78f909f870c641724fc1866a3efe1f183a09f7b0c0c17e4f31885e0dcc7984fbb86e23932458c4dd08cd0c3618688b09f730c9c173462584de18922b5c1cf036112ce26e842f1c46192c713867d066605d425983e304b615aa7dbc59f02e13ed618d82e69f670c5c17e4fb188ae0c6417e4faf896615ae2b8856a9f5b05240914fab9dc63e9270fcad9089206ac70f4fa9870a0b927d3ca711ee624e27d2c37105e90bbe1b882ee9f470cc426984b49f43060458e8fa109ba3c0c1a184b49f432c747b9894e9f3f004456b4f9d8bca0b027cdce1902e13e6635986d28c2f179430b4223834e050210ec223043a18927cbcee305e535367c78d4c9f2b0d1c7264f939d7a3d6a7c8ce9106613e3e0ff81269c7738ec1984f8d9c46069c7c5ce2702e13e260a485f69f0f069c0b84f8586120bca7c1c2fd06063d6a7c0c1771efa3dfe0a1812e9efb0d0c25782e50606119a7bdc30f13293de61308263059d3dde12d81729eeb025c02a4f7383023dca777ceef05f93dce0a981229ee30a4c2c44f6f86060dbc17e4f6d82e23dae72e81229ed318b433e84b69e970b4421e452b8a7a19dc354852a9e3b0a140ce4f198cde1b5a780c57109b612ca77ac183069a12da777c36f06613b3e1988eaf86063a461a182e490b7046c21e4859807a03c407046cf86e60bd2362c0f101791aee1d98ef081db045407640c787be031a2d4c1130b511ae608a8eb281cf045407346b5853a3aba355c2471d551a961ed8eee81d7102c075469f822a3bd234ac85910b51a3e0228f4a8c77114c31d42bb84a60aea341c5951e010ba616882e88ce3045c78c4357880e0d5a332c5931e3917062ca85c08cc3165c7674627849a3a422a0c5950a8114fe2ca853e81d3045407440ef822a03ba2c7c5910b1d026608c80988aef164c2bb409f8232027a04dc1190135137e2cb84de8187045c06140c1822e0302062c117018915e62c985788afb164c2be45758b2615d22bdc5930af5176e31385da8c8319c433046198ce219022f2c6710bc9184630c86108b6b18642da45af8c3216ba2d9c6650b65194e34f86528c1b1a7c306465b8d6a196a31fc6b50c7d185635a86148cbf1b1432f464f8d8a193a32ec6cf0cb91a0634a86a48cfb1aac347466d8d761a0a2d6c6bb0b5919ae35c8680885f19f421744298cda10a2334c66b0851199e33484288c47199c21442c18c460b02310c62105813d9e2c5848f08921362718c2d11c61040e08981028203044c080409d82320272083c113020d38762478e1c9e23114c0a04f0785aa3c42773c1191e0d3b462cb8ed09d6b093475a4e95849a3a52172c2d105c90cf616a833c873b0b5c1ce4ea389320cca171c2d105c50bfe16982fe85f70b4c17d42fd85a60bf21cfc2d7073d0ce616a833886830b541a0433b85aa0cea19fc2d5067d04be08d812e9cab113472a412d823604b2099c11b0265) (ReplayFast.packedGroup 6 0x43e614c90f8a14704648514fcf89163f3a458c441116112ce24584b29deb122c77a4f2587be3c92877c28521dd42f608d90bc81d3103c0744671847a19c2834c27f20d141be245906ea04b111c812413b88a204ea177c44b05dd3e962258fa48d3f164c34f4ea187c23a82870c45521c111f622a847ca15b1044856416987660b9a0b3c169059a059a85bc03f216d427601f909ca0e3127c83850678306419a80cc44d2031444624c8330a21f114c1794ac188ae2b02347c2d70d1d19962088664a21b0ac4086419f88ae067a885c2570a99442612b80cc9cf3046c73c5107861e0b7a882c2930b0d440e1bc81ad1e55440616382cd044d0d5620383548a5b13c429650ff9e7a17e287ec3dd08be14fa0d7c1cb035d43ee0c9812ea1f309bc119862096932cfc1b88b48a1ef0b34165820ea1eb10c4879c35921e30b941c3833ca1df15941334ea1848614fa1d5c0c507563a842e443d983920f6285dc34305c218c485d4f8b892606a47c59036a1db0f141d050eb9d063bf2740c69909b103be74080ee8a5b11242c5852ca1d3127401f8363067d439e1d6839ea04713cc81145d78bae027a872c4030aa60faa871c15f025d3bee1208efaa1c3150c23d447d8a8611f2857c489215d437e1bb81ab0d513bee00b81c51df50f06334865b078143762d28620a1b717f47884f9d846e3e7408350d988a604fa86bc17f0245435621a8433001a3ada7cbc3051f2d434e0d5849309ad434606a80faa19f0944283854c9d77123475d430185fe0e1c1804e21885a3882253c4a70a014336145820ea1970a4c0e58196a193126c2b750c7867e43161c28340a18719b42f550c185ae216a80bc31b202d42fe1d180bca17b066c3c750bb892610ba85cc3ef074142de1b0833a9fd7127c7f54f4188aa3d2a30bc4411c463cf47a0425f8536097c30b8106a16b115c18c847ea167123c2fb460b8c16048a858c5430a1942be2b984ed1feb3fd425b4e459d46126472245d38ba63bf2856c2810af142ae07785d7013542a62a184808127064c099409181220004049419f8642003c17e419b83360b2c0cf50a7806e0e540184e5388820de47294fef89223fba852c0c50b9e0272851c4070cd1062e0c8818b059d06260c4818f059d3c861478f208d0f18c434350a187260e5c01a509f8afe15a2174c2e90a1d16ae2d5801ea13b0d8c0c9806aa13718e41785099870e0b9284bc4dd096942561a482dc9c770d2471d82e0a12704cc126812ea123056c098508f861e0b72846c097003d422e097828b026142262a68534a10f0c1c16e50859e7a3d9a841c3ed074142061bb8334a0ff0ac4088507d855a044283dc1d3050a0b3a83cc26701b941de1478584a0eb0bc4839c6070d0d41c61f6833ea0df0d1c198506d855a036c086506b852203e27f3c5311fcd3a6e12a8e9aa0d3104402884b101de3a042bd40e9809a03a2833c48d02e13fe61af8ff8a0cb0a4c2608586a0c710d423e506187da0e7a7efc36b05c909ae05e80b904d3093c067421784d20b0c1354215842e0b2410a4f439e860bc2266c34306de0cf20b7c4ad09a213340b7469388921a4a764c4d91e7a40da710cfdf024d1a9e2808ec90d4d05be710816e9d8b3b1416f505f86de0bc282ec3610ce51b3621282a70d9940ae220902b0ced416e1f880dea0b30e6c1fb505781b2099282ac4390ace036c2b4505381de3b9c2ebc5a50bad41460a8813ca09f02d407e504d868e1aa2803c371200d412e226813ca093114c09e504784ba38a2822c4f1085d410e22385f6a0831a2c322503f8a6a0f2a81ec6751ca20492726c3491c991a4e7b384f10d2540ee01e80f100d940e622282f08ba30c142e85037889a388a81ace591ca940ce0068f76a06301141f7833ea05f00fc1b0833ca05b006435b502b8cda22c252ac48b14a939b61b98e6c8d5f1abc74f858ea0530e6c1e545d38ba63bcc0814eb3822a09f40288eb2a04f09740ba4e6f9cde0cc2812c14b02791aa624c86a88d1317f434446a98d520cc2811c4431c4540860bf901f892605c280ec60705e1406e1cd83b4a03306b409e5017801e0bfa80ac77d0f0613443b350138f7a133c3db4f6b9ed605ca808c6c30ccd403e7688f091dcd403675e82de8a5314a4356867aa017126472650099d8e048a803c44b1cdb39b41985005813a090c1f085bf0b960312801c49b1e95400624d885a9fff127401f8363067917a60bf85e89f373e6c09e4ffd860a3d3a769ced305e13d3e7a782f08ba311142e84ffb801a00d27fcc49d067903de07b80fb051a02ea7fbc29103393fd633e8e2294ab0ddc0d58a549fe70c0c23f4a559c46389c3248f3d14a93fc612482289d2306a47484fef86e20cc22cdc59b0c713f4e0d485f68c3b1b0c30e4fcf9e7a192471383770356295652a81709f93069c7484fc788f214427dbc2ad04c93ebe1de8fa787460e727d1cef1074614027d0c3f107413dfe0bb8f7e9f230a0c1324f83868e3f4a7bec2d71d713dde16b8eb69eb70fc42b74ecf8516072c167413b844204ea748ce230cee389c70b8e3582e205dc71a812e9cfb388c21786490c0e3f82724ce7d07d138de1b983309c630c1c4cc4e1f861e3d6a688c1771eed341e126816a9a0b057467ac20502612c2607280569583057c190847e896712cc56084491c4610bc71386491e7a))) (q (q (ReplayFast.packedGroup 6 0x3bfa354c1a906e21aa2917c255245b074c0b54eff801a3bfa915c253019948a61828ed6a44f0d2471e522596320dc458b52238256144a910c24f015e0332360c41d0aa2163c3608578a43f0b941db4edd8162033232fc2d51db90fae19784010cce197c1f5431385da0c4a90ec2b1044d1c4638787110015486e1488196a433074c0cb52178552089a90ac1d5032d1906320857881af035c005422d855208b2909c2c3044d1d4e3a887530015484614382648d631ac42a0520f83a63fda906c28d01f9446612480ce8c1b052c223830505e218d431e8e512231061e0e1860d0352061a756c2451d59412e0d4904a8bab15fc2ea4e7b9cf605c2905c45708793546191847e9a7b02cc0664a6d9aa234f41a88a6c847709bc11d861aa4130e2c0345207898e130c1498584a40b10c486344ad903242f42568814a4070d2419952018726130a8ffc2ad04cd47f6240847b03b63a328fdc267055a037a8fcc44505e547de1238162a3eb10d41268251090117be3e187c705da1f2a27fc5ef09fd47ce1b082e4a3e31edc3c284ad0f7539ae0d48e6b228147be1068130a013111c80451ed81e245428f5c4591a4d47a622b84591b253e761508f9c87f30e1c1fc4ffd888a3ff21d5c40b07550f662cb83d88d9b16443664ea588a23a928ddc4912375333e1968ccea32f0b548cb5071893e41c2770c5931dc13d362238f4ca36f12348db518b808a462a1a0c04506813e0e22b8f829ff702847fd51e7808a324a8f2c0cf0175478e16a80111dfd478607880dca3bf093c10840ff80f60f8c12d80ff01c5390e1698e42a3bb074c149819ca3b70a14132514188824502804c14b201147660fb80bf01753d261698f48a38b057c0985115833e0c848d24f61877a44521c0c3811ec13fce8e28ff29d3b15fc74e4ea58442088a33ccea50cf20bc28ebc57f09893fce22986371c2e0bc47f99048a317127c8c54341893e0d022aec5910b2615728eac5430a15474e8e98dc7093235e28e9c497092a35c28e8cc35092e316a6a3c44d1a8d473e2bf84c2a39b395457951cb893212546214ff382863fca8e4c4492281471e01b803303b20592296c449091e14b28e2c4db09ad470e0bb84c6a38315fc2b351bf8afe144a8decd4d15e546ee2498d7ea373123c6c14def8922123c6f751b7892e12646f74ccf8922123c66751b5869205fc722517383ee45cc28851b3869228ea8d8c48f0922319a8d7c4f3185d45168a28122a35b11342248d38a35711342248ca0a3530edc8d051a7878a31c272fc1ff1cbd45ee0fb917aa34b0e24870452d8cf61ab429651a384ba26ca1fcc38d07f20cea67bc44119ed46862a185109f37083473c813102ee050c7cd4e35835238d28cfc5430a6546762a18133220b4414286519b89ea36328ccc3b70a210bee18182faa32f127c21e4bf589e613d45fa4bbf89e62efa71fc48b1c7d465614182129cf739ec25a5193890e3a928acc18102e1430e22091588cb3430c45845db8bb61962777c5f10c62192c77782dca1d30fcc8745191858e06628c7c49106ee1104723518d89221104217518b87e60cfa349c48f0d2546261bb8696a30f02840345185855a043282fc3731c821b3a328c3150c7e194277ccea11df20312364c4450d91392e82f8e4aa307385c788517f83064602761c14b21ad182e0a5860b20491b268bf86748d470e5401b46418c821b22300cec30d9505560aa86010d4534de1a88e2a94cf34dc0c28a66a30312340b9412d82d604b28bfce391c5545f627784f51c090d061f983409da70c1c769517b8ae2451a8bcccb3091232b28bbc4f51bf545d62dc807aa2e714ec234517188a611146a0516f814200c28b6c2730d4945ae0a590d8a2d3052c4584ed39da6421a8b3c305135934be27984f51a5d459618382f0a28b451425a516389ea2d6a7c2c4451f0945860668030a2bf135c87f9024a2bb0acc086515b81f2019a8acc4910cfd455e0a5814912b1455607880b8a2a7075c0ee806aa2a3019c1c8806ca29f0a2c0cc514d889a2c6a8a5c44d16013eae108828d01713b162488faa96a30c3c7624b35966a2d4424b8b289d8b054c7625129860a44a28a4c28304213d4e2228f52a28f049c25b91458cfa17b229bc3bd0a6d450e1b480a900d54506249867ea27f0ca401a513d81b244ee14380f8a0f3044483c4f9389160c1c7c95139890e0d1c7dd513786e23d4289ac069052201aa899c371169544c67798106a25f0acc088512d890e10ba895c3bb073906560ca818d059d44a61838958a24f2b8424c8adaa24b06a48124f55877a3d52891c49906694486182910ea18b0f341ce4ed9860e3b62838c3ed218a41c288fc447223b052c88dc67f0be644662fe812503c604fa7c1c00f06420bfa353c3c5073918be0a584a983fe0492253c48b1f0512960ff9119094a0b84319862f0be61a042538126894b12a425286a6a23319ec33f8f390d0217cc28084b1024d3f5e2458fd6966b125424c8b348bdf1a042f75117888a0c148064ebb868e2b9a72fc25d0302397c75d5115843214da5b0d115092e12345b05115966a1224597511389323f227cec1171f39185e243861682df12340b743ab87b60eaa1ecc11907b13bee08c8efa9f2f11147cb46cd82261b32815c48720553ace2078eb29f2b122c7ca40c7822e031a35ac4170d69) (ReplayFast.packedGroup 6 0x4abc12a82510496095c11882c9058a02ec05b83b10a0619a430989828cd3045c3b6876b0ee21e0437083df0b26006406285cb0cd20784201876f20ae1dea063c0bb076202dc21a800305fa13dc08d83c7018e065c07892b712ea184c3ba877105da1de2309c017003a1bb2063c43500060bf438c86130f8617bc0634613886a000c17e811b04021e34376811f002e25da100c3df003a03142e48613018e4b0c08f82770401031e00e811b134e26dc0a580c68e3310d400182fd13bd0eae95785450a8e000c21c811b086a0954128824b04ae0b2416682c5075602ec05b83b10766140c1ca82fd0e320e5c1c883c7098606643aa89df8ed61dc495f92b88eab046c21c84c30332468c4ef87550fb61f643c487e5256a12bc93b49df886a000c17e87c30f0e1f142f787cf003a12bc4ef4755886a000c17e84391ab215b4132903b01a61d526acc439000e0cf421a800305fa0fdc81d80d50eab02b495b8071257e1e34404875504ee06fc2c98f9c8e331c343828d590e250eae95785450a8e0954125825707560e547e690c50e261c3438287190a0635663918439072e0e4438f8715098612ac2318e090442356238cc3950e26046c38c839707221c7c38a846305b635044ea81491a11431621a800307560e5417e854502360b24166926d0332065c03192c90a0643128b6c76b0f861cbc3e4801d22d94b2621c8397098549b61d58547255e0e542a2843904aa094412582c9058a468c936826507e23f2c954c5030acd49b616282c90496094412a85470a8a4abc1d58395234610e496483f11f96140c2b651a384ce4aa43df876b0f821f0c00e91a31386052c93649c3983e09744e152a9a552046c965878b0fae1fb408f801d259b26c411089a0a5974b2c0f092b4a597468c08f81e10f11468e08d91a313454b262a392af07560e5412a825104963f345ce92c90ed61f0c00e895ca5934aa408f92c78f1207843c552a9a5521db2962c767023e1e121d5c39107554aee1108b7ea56b1db400e87d887574abc2a2854709ee000c21a825504a2095c11882c9072a0b9417e921f078e4aec21a800305fa0b941d592b925690eae17285ef256a0eac95880fd00c24afa961c79305da1e5a960c78d023e2e7295fc11b25820bb43ba92bf0f254b0608d87790f2e4afe00e811f12ed4af6001843505fa0b9495dc7130e2a1c6438d871705b60bb462252b7a56e4ae66228c53061e25fa95bc11b0ee2309c609814912fd4ad65ce8771184e4ace0a4895a903b07843f643aba5660bb43ba880d07562072959c779105620441d5c01d05b60eaa958c7350e7a0bb439c52af80064ab612a8257214d4aae08d8049032e03f438380510e014aa60f0876ea54f1f1c26a87d4a54b0b34951c2c503614a8638281350e114a7e0f08710a2db1c2c8b687c0a53b1f240f087f28c37165c0e3861aa537107c2128838a533046c057820e8beb40642fa8e171ca24a5e09281eb0ced4a567e5810c9667307c00180070f5a02540d68b32a527046c00a8019002e1f0c3b5847902cd15ee206809b0af61b0c2de5291800e10e41ae920906792e7608d8b99173a257c5d1830f02a21dc2947c77d0efe117c3b8528d83a63a32945c0030066046c8a78199016e0b2414981630dfa202428687d30f02006c4b7528182364a02944cba503062872943c4a3030a0d3485e52838236074c941528582364a0e142819697d3094c003806d00d2074c0168e8c8d6312fc0cd45c183fe2fa2077c04d01dd13e611f85c109f21ac225ec293023612f4940c1d7033149fe0ff8beea4fb072c0d84db982fe29ca6cdc17314f7180c7288f8e94af046c52b818114f60d1c53f4a5794ae0d1c52d4d0382361fbc40d85510bb236e40c281831a05176608d8abb1b3634b2160c2c10bb23bf26dcc11b14ca06045444d699b7209746b44abb957609745424ce399c60604657527b809601343c75279806a033a93bc46313f149d621c811b0336130c0eb819687d710541f54a5d94ba49ce0c08a809aff046c68d817f1afe0d246b44d1b9a160d2468d52719552347c0bf8d869b3705fc6cd50f7823643da7c8c2ad1f212e9e08d81670eca1e743ca87870a2202ec27d896f174e054c5f4526f937a49b611089fca4d7072404e526985960b341095267875e3f72932c3871f51498e0bf8f8ea4c305fc093525f81be0a1c1335229888a48a292ec48f089a40d292dcdeb03fe346a92cc29501f125be4af81ff12dd27ee4fd81ff1359495e1c2925586460b928dbc3fb07413d7616b8e8e80b3003c169811b21c6057c02c8def8642003c01a4d83a36e3d746f7848b1b0539a612e8cd88ffb114c73490488ff71fec3fe843ca25b112c8965253862e470e1ac82e49db716441518edaa1a73cf471383790356124c869817109b6470a221c4431e7138ee2168e3aa4a311641db924f878a0c02926c3c51f4146ee24391baa497192c7f74e6f893239ba2cdc1770b3549261a48ea28b8f0e8c71e41018b8e040233cc4870cf1491e228813ea48b05fc80448b7916e231c03c8896a48706047fa5237a46e39da920c17f1c4148fe1af82e4a057054481545658aca10f2295c4430a5548f60d58692a47712640b852399f0e48de70c82229e53124c794523582c611fa305c1a70c153d3e18384531e9d48ce2498172a46311cc2864eff85aa)) (q (ReplayFast.packedGroup 6 0x428c31f8310805300a406742b785720adc8554d158a4a163a2e9c41f0ba5296652c8edb1aea061453e4a599a2a29640c18cfa9db706040bf8a989d4f08f48164e9b868612c416d84cb05c62a3a4dfc5131d3526be58d81ab1a6926862488185069a19f626e9144896b137424388b1096a19f4342490d9ff20e1c91f47cd8aa605ca32cc1530cb23dca365c371035239c2351c1411c3248ea20cc3ad1fb90dd620c87ea84030dd44bc40c18182080421a825504ae0e2c1c383890bfe11fc2f7c3db065f184c36586da84971eb441184d1105105363ee81350f59031e950870c818308041288257018205343859293003a1b9c1ca87c28183095c12a85ff0402031c0018007087210d412880c10f8e243417e87c304960e5c1c887cf08fe0cf417287c508c627544ee89e705b617bc19787c920361f32125c25704a209542ff80c104961efc10082cd058a1a8a486c25704a209542ff80c104961efc10082cd058a0e54351c1b10dce1f1c00180070f46023c09a8077129d17fe00190a6829b095c12a82010496078c38692b5002e0e5437440c18402031c08d85ff029a04d4060447583521e92060c2cd058a03040d887bc83fb1f9480786e8829b092c3f580c1818e046c100824b04ae08c416682c508ea27ec2ff814b029a24344d789a303fa06c40d487090f4a3b6c2e580c08bff26fc0ff89a088eb164406382010496095c11882cd058a11740d884750f5a1f7438b829f037204d408b89bf03fa17fa23ac5910402031c12582570592135426787090f4a1edc151839708ea138437287a90b120f7c3dd827b1df5080675382570006095435182009353318c0ff8c148403080412882550ed6031c4d44ea784aa0804128876b018e000c12b8031135133e6370800300621dd40038747011a01d44a449a9823625dc0ff89888a8f1df43ba84cf0f05080612a82570e0a20843ba82cd058a06c43b384d50f05031e12a8257018e080438288210a8d25c62928c6e90430e2c1c3876f8dc215f600c87708a8f095412b82010e0a031c1c58547070e0f7c3b845478402095437082570e0a031c957811b04620b241668389070a1df40e4857d084f1dcc3be86e1000e10e40358765098e013c25789468403031c9578547084e08022bec6b70092065a213c38b070e184c1ed44198fca13443d243db823626144bb814b12f10eae0a98c2886eb08844c54201818e0e141c582570afa1c52063c2550756031c3ba84210f05031e1d58251018e1f1c21087d4818f0b1412b824b04a2151495783ab07b60b243b782010842031a100c7dd03c225c43f880b704ca0364069882108321d62063d2af04aa0eac118825707b61dbc21380070872046c16482cd018e0e541c686ff067a071435b80c5009217340cb85a5013a01c41ba80771d4e4b144d440c78756106c12582550a8e1514118825704a24abc1ed876f05920b3410087eb12e202ec1d980c697470e6c28942018a8e4abc12585450756095c1ed876f072e08044b887d90fca118c4b5420187560e441cb843500060bf4118825704a213dc2a292af07b610e408d82c9059a02ec28183b109860f1c0cc820110011dbe00e80170cd2108437f8395101519a63ff83950de10f6e38b84210e490eae08d825705920b341d583db0afa1c54334870703320da40cb46cb80361c4a334c25707b60eac36d857d0e2a095438282510e16092c38692af0a8a046c08f838d0e26006c9664625973205445d1457d84ae095438282510e16092c38684f7000e046c16482cd058a0d0c2be850301764aac312870700d6047c50e46258006001c08d81990afe099c94f457d8db6071408c811b04620b2416687230b2609ec20684030e0e06640cb84a3009215f436386cb0b4a3d8c04d829f00e23a9c38444038686001c21c811b02ee047c02784b100d6132453043db8756151408d825504a2092c12b82c9059a100c334876d0ed61b8431281970eca09dc1c68773009e0f6c281878119f212c4539822115710f6e05d877701fa0f6c2038729121e1ae2312c2550cd20eac2018625071a1dca312c2550dc209443b5824b0eda045c003811b04620b2416682c5068601ac0cc8cf90a0615fc25e877704ce1df41ed84070ede165c0e4862499f30d0c21c92008cd319a420183ab0a8e001c21c811b04a2092c11882c9059a0b1400b86e919f20e34377806b0332415c2819200a0af1b9c08b85130de615fc25e83db080e099c37c86eb0b2e071c312c2990c4933e6373811b032e1b8c08f81e10dd6099c67c838d0ddd33e6371811b06863a741c986f9095e34940a88cf88cd3100c95785450a8e000c21a825104ae19a405d83b107660cac1e583009ab31f743e381e10fe1340e3c78d031031277e0a589a8903b0cbc8724669a55e15142a38255049619a2201c3ab255e15142a382550496100c17383b3103a1dc43098668903b19a400e875580321b82334c9610236257c40e876d029625aa201c43500060bf41d592af0a8a151c12a824b0cd2100c3aa876d0dc200644b8c961103b08844b84803829626d418289b68eab046c309864112d61c660a589608c83269c8b389a48807094412587d90f86207412887c304aa1dc4957854702360b2416682c504ca099c201857f03324b02201c54f0f8613dc2898809076e09ec1f88803080619041f446698756) (ReplayFast.packedGroup 6 0x1312448c40b0812224248dc1c309bd169e2d38ea092330de491e469986f23cda34bd1d51e02438217cc459078a0be2342c487212d02ce1938fb9238a057c059803887830c1c8874339893e0fb419c405f9412060c586405b945207fc50e4059823642fc7198ad900b2308402d8c2300be30943428c29183e1a5c1b98445078230aa34bc3251fbd1a163398fb9064e438c8e2815f00c600e430bc24f1a790f060d58fcf09ba1a643428f810d2d017e08d90bf1c662b6402c8c2100b6308c01f890d06c247cc6158673060630a460f81ab0cf1016608d90bf1c662b648698c1f00b2309401f8edf001630ac007848d184645741bc81ab0cfe185c2cf8c291e5205dc871405ba17e3ed4781831b001e046c005805f00b604cc8498d3d0065016602c91931845016608d90bf1c662b64869891912360dcc92383c100b230a21e0c4990d920c142228f97068a3d4472383cf0781491e08d90bf1c662b64869849906e6113c7ca842f1856181c0c982f121c60c146145193823642fc0078eb917f13b7e01f811b21f63b7c84e4059a2ba434c87180590326308c89c8c2aa2bb11042258c2900b2308a869cb6d21a642fc2778c27185a0ec4976813101760aec32b50d3841a13bc61650bf85ae309a7c3c20d017916660d385991f0d426e07888d29e7b0fbc022837b06752ec680c8e191e5123e68258e19203d23ae110924689af0de480c81ad0bf23cf426b48d986f2112c24e923f06be0c0c869909a91af156426c488d811a4574047469983563ca434c919281cb16c471c805705c2039485f488b830248ea444c14902a62ec21a9c40706a509fe13f88d904e223aa13fc27f04f609d446b488190f22224292888c89fb13f434f487f911621fc204840b110121fe445887f082223e2445c407081a103c445435385b60d4a987c1190cdd4c3628183b48a0b0a3c282530ba43a14e2984c2270a7133e608f896a8edf046c3098718817f02fc3b78cf89a13076c0b24cef8b221084214496b92d6190418783071a2525ae4d28d0902a233ba38cc96b0e32257a464c937128a052c49c48b988361074464485d87ae0f7c42e465384ae152a152c2a505460a7c45c4429880e0f5c214865306ad4bce0a4814b139526be4d78aa3835206b456d4a79883a231252dca7f1546060452d44b98972161a282c2510a0a084253ac2a70b1d07be53a8a6f143e29e48a28a4283cb07940f78e20a43f4bcc1c2921f1392127c3478990a43f4c244e283a306860ef4170921f0c554c261d78962a60f127c19c5305a43e191a817c49f205e268e1c391f28657271c16c89a3183e272c0b3832b02960c143b85303888e052c76353018a8610c4870848103b6058a97fc49b238141162279044a45f083473c91ef245e144297ec0f1016d4bee0219070a5f30ef47d245d78382175a835c06920d601aa890c19306d23a725d1c56317453b5e2158ed69dab0c1476a9120a5ef0b141648266a5eb0e1c1ca808c9c830dc47208fa4a5e73f2c4c852f1801e4bbe7d482fc9fef3fdc7455073a0e640e2976ce79041a0ec402e80bca5d7150c1da52e985520ac406e52e7860a19e2736c48b1cd919e622283790cf101be03784c91d624962972c391098d440e0ac812e9c0b08848814e039c0a13c4701508189224202927c459249d44ae1e2912aa5c72ebc0a48ba0818708dc06152e1838210442eb52df855641ea756c2831d59495e92b819ea4cb0c6422b83c524ca0be2905c2d324154b7601f9070a33f11548cf52db86d619ca96cc4eb09654b5e1b982f09f633ec418c8fa89e87112c79483791e854b561a8908690c307344308162a0ef05fc91d501f8352407a198c37709220d24198413da0ee04f2969c2211e994b4627984ef1c054b3e129816aa59b0c248c652cb832640ea964c3491ffb0dc47fe511d86be3122812cc39184e124c0d48b770882409460b8f9b18da13bc71481ed1cd540960a58e75a23a40940f58e74a52f07c40f58ec6a08f17ec3038e528bd717ac94b4f7b89ea411a674c4f309de33a2718cf7b060a38c27bdcf7b19893eae7d580baa587052c1108ec79d8e04928a3c351030a451a63cc4f309de31e2960c3711c7546ce1a391b2a57f037c83e80e0a57300f407888591c8641f406f52b796e60f145bf52b587463f2a179c2f3085d4abe0bf86429be713d42778df29f4f0dcc2ce4e0d89ea13bc70642f38c0e18c417982df877a3e9c16f52ab891a060c76645c7873a0f8c2e352a185960b341084e6d868e39b294fc371068e3ff28c6c371231a4a4e3039038899b181c31882f1099a0b7293bc1ab1c5136ee27a84ef1b7549b60528068a43f18dc7d246a7875e1a9a904c3af1f95468e63283c5189d459e5bf914587623f2a07bc0f7017141de03b801e9f3303c49044d15883a345278ac58520ee0a5405e45d79e2a012c2eb46ad833a40040cb4527889213cc29386ad0d79089611a813504490556791801b08c6055229fc417054614642c78f990a7d43ae1508423020d439600c823707be0312865d2bb16d9431626190cb098d3a9e1ef8ea6a1570954167501187620e722a0c11508224044332423f847e150282bc5030a99406e1cd921e8d73013435c44438932110a7fcc29b020d3f7687586669ee7140c2a44edb80e606ec04e4413846e03121e0c41307810c4612b80ce8573)))) (q (q (q (ReplayFast.packedGroup 6 0x100c3dd447182364522235c3d707a220aa210c40d081e1d0a1fbc80f0eae108440d4313823600540b38311065e208438242bf80a23a6a128c8190f1e4b8439b42258b2e165441d4065823625ac032815302923502032c11b054a275201cc065071246fc69e806503ae15fc285825105160b3c2ea8ead055a08941cb8038844b0e4c03240398afe126c8df8d3d0516142c128806503ae0b3c05f80390626024474e85d525fe0a5c44a84bf02ee128c27b854f0a96145476082bd05c614bc15f8f81227a44242e985e107ee11ac112858f09aa29e2112c8d111aa22e4112446b916621ac026884e87ef28bc5038bb114590b8e21e82e30d590c4e8df8d3d051615fc285806503ae3a742ea92ff097e128c23584770aca1ab415e82e38ee61dd43bb87710f06012467740bf855615a201cc1430afe142c8df82511a7a0a2c0328895097e00e421a8007000649d417e803500d24a6419780bf079a15fc8ea83da854b200c32040bf8006050c01a80bf257900e669e8065097e0b8c8df857f0a1609440eb88951d3a05dc24d843d08d6152c22c852f0ad24bfc12d83e3057e44241528887028600e4048817706720c4c34a895b02a200746118f43183d0c4e58d815112950afe145820d073a065c7ff83f6854b02440a18039130a2b946258c3b18a60c1c7a140658afe126c0328568845b0ab406d810e82070a7c15188e880cb01942bf849b0206475415f85e480cb15fc28591bf04a234f424d84c302063a748ea86cd072208b422e84a309ee153c189835b2382187c03282a5110215d4363869d1d523de40db84df112621ec292888e854b15fc24d84c307220c4c25184f70d3d01962bf849b0986142c0818e9d23aa0e148df82511a7a0e4415f8719012208b49058065054a0d0c0bb84a309ee171434f84708b8b354c59190df1a7111c60488471168a37140d6837710e111c60488471169e12441b890071096221443b862510e111c60d6837910e1106e5b692b316d50c4e8df857f0a16094469e86cd0936040c8ea8e9d057e10f4116847109860e1403282a509460c4c47988ed11be215431288fa8627040c2bf850b1d3a126c15f843d08e2130c1c291bf1a7a0194152845d083623dc42b890111fe239c1eb801b038a01dc18985c50139106e2bf91bf0936142c0818e9d057e10f423884c3070a34f403282a508ba128c20d84d310a5106e0e384df0d42186426988e111ca23741e7801b06250afe2bf849b0986142c0818e9d070a46fc69e82bf00cb11742bf849b0986094425184f708e610f474b804900c601942b486cd0c2a3b8439686dd0e72106c39f4615904e20f437e87bb083701dc80742a58afe040c8ea849b054a106c2f2d20b0799106e2bf849b09860afe21a8ede854b040c22e8e9d0afe142c24d84a309ee153c1528471087a1dd43bc87810eee1df420d82250aea0afc363869d09bd0a9632d82a4857b044c08c884c854b4bfc08187190afe46fc24d850b04a2475411684c31a7a128c27b854f0ad21b3430f82a5103e22e42f287610b261854292886d11760af445e46158c2a232a40fc8c511a2133c466476191aa149445f4719873a211a116c22d0ad11b361558ece8cb715fc24d835b0985040e8df857f0a160944081854a8c3f036430f41038afe126c26191bf1a7a0a2c285825106b6040c167856925fe096c13183e3070a0fdc1c6836905f2065c10688868c4b072450445e58ba618542c786d10dae1b0c2f28575117e225c45b90eb118d185646888d510de0f3c75045e18da21b4c36185cb0aea233c42f8f01117d174e46588b509aa230a2a0c94f06f226da1e1c71911121892081c57f0936040c2b44225879e3cda081cd3d03960b1c2bf849b09863a748df828b0206089421e800304ca3f2c1c2838d05fa0f2441987b309a6207a112c225020634f40e5857f0a16145424d84c3094613dc2a7852f25fe3ed484b80d9070a0f0c47e88f512062244210c3d70d990f0e34f8883111e134c4394225820615fc285849b0986128c2a782250a5e4bfc7da909701b603641c288a91142219c456889d115622942cb8421057b0f5c2a042259a7a0b1c74e91bf0516126c21e82651f9615fc25184f725fe211c06c82248207425c69e857f1f96074c0e5849b0a2a130c25184f70a9e4bfc42380d9070a0e348808102844b1d8434f8726820708941e78103057a044c20f8f3711da236c26a88f0857b2264431410382060af41518d15083a0f3c36886d30d86196c1e18575113e0bb44514575881215d215ec8af0d3e21a2081c3cf0226107c1508f37020621d4779840b0ba60af4311422590ca107c43c82a1020617842f286150dae3454465822511c521e643c869f11dd2196432869f114d3cde2c984091e6d425e69e82c723b53ed61c692009d3b3a7416b82d507ee4bfa7c0c28b0326083a79bc6670d8615d2781c11907a2199a780c3cf01853b7e1c6847e9d3b15fc24d850b237e094469e8895098600141c88369071a15a497f826301b23a5c0c590cd017200d41884a09846a04d40aa4895893615fc424c1d71ef215a2423c49b0afe15a497f80db07ed211690b8568817f02fc19789748d2b1a54424884500f2211a443cb6f16da2dcc3658b7490eb221c44a84d510e9226e5048e9c9133226444d841b1d43164c2a04d3d9d3a126c504c57f071e) (ReplayFast.packedGroup 6 0x3bc437786ed04761bca37ec3070292352a34fc43901aa1a7a258c0510ddd12ae25884aa8dbf046c5398a610292251a028d27b00a21b8a36cc37114b51b5693d905284a3094437746d38dc60064383402d8236076401681628da3027c0e481bb0f6d1b3608d872b25622962330c439086a1e343fd873520d2202203bc007072e0e24001808f071e0e4c1728439067a10d4180915303ae13940ed84e70cc2177c363832b0f1a1fec3ff80770f510cae08d801b00ca25ac40188c9065627744fc89bd13ce06141a886a88d8f046c3bc87650eea0bb43b846c383a206c234ac00302361a5234fc0d30ad91a5612986718066059a255c79b09561e7a03bc04f00ee199e52b8a148cc3046c37a86e30de21bb4176c2ed14b1196e37486e70cab078437546418fb61fbc312c1e10f89187e10f90dc8c3307340d8461595b606a456c460f8c1e1d2c03b86de8c1f01e403a86e48c031df43ba84d30ecd1786060811b0bc1179e1cb80c10006046c2ef85e71a11178623b8d088bbf000c85045c9988230bc0d38aea8b43000c003808b0716025227cc40508021cda1e9c3d307a2201a22fc45f09f1163e003843921e60eda2bcc439070a0e242614577844231ba0e7c003000e06c40d981cf0119148e001811b238d0eae29183db02920eaa291c11b07b630340a88c188823046c1e143bf886a12041c9906286ab046c1aa815102a62c021aac11b1616052458e41e98006001c0f4427b83661eca0f4c0a70115078e08d828d041e3ba410841b9844230220b7c439023606e40f4816f107208ac3f082210a3220d406081e30f96141430c856883c708ac0f187e082df06e4115816e837f1ef428b87b882df07a40b781b90a3613540608549187240445b7416f83d206fc94d81b90456146c26a85e10c2a14942c784f702de158c28187e30fbe0f3c1ff827b0caa0ea213dc54f0cba0fa20b7c22b0a36135430a85250b4207dc2c784f704b60304279929b0872153c2b385130fd20d5413d816f077e033489e870d0e6242b43008670877f13dc80883be82df096c2ef86c30aee15e40b7840d0fca0e3c3ed43bf84f6149429182a70456153c2e486c308220efc62845c98aee12346139237020d104629285910226172433384110e6202c4338870c8b431494153825b0a36135406084f32536046c3df81f508e21414283860f09ee1fa43ef8e270b42177c2498f27020d16861e784090b411856115851b09aa03043f582210c2a1f5430cc4710a0e0e746134615823630340ff90cb185a404461345e183d206e4115851b09aa10e408d85690a0a17843f587f90bcb07843ea45e183d206e4115851b09aa10e408d85690a0a14943eb81e70f7d163e06085488acb0d94172451b8a2e146c3f544d5908214943f343d5849a11c20f4c1b918123e8463741bf8372153c3ae876304561d3c1518d150da6172c0df870301870f5406141bf83721d8c0df875b03d21d742a7822b0e9e0a8c68a86d90a4a164430b874d04561d3c119811b124e30bc60d81fb1ec631040d18179028a1d2c3a4874704a64b7a0f4c75d0ec606e4115874f0a4a06fc3ad843903d215a21aac003086a0c020f4c00700061d4c115874f023607843a68c090a12085405a80dc837f1d8c0dc83a3073a08ac3ae89710e9d06e60018007086a153c28a85390a6603042f081b9037e1d743b1841d0b220d543ad83cf03d2158c3a9829d0b1e1b5c1c287570716101c98786de83d310e40f44355837e1d8c3ae841d0372178421a8533018214e428a843903d2140c2c8811b0a0a1d3400180070a9e158c1c28753070e1d5c172829d04de0e241c583bb0b1e1d7c36f86d10db2072408c8e831ec63c5c11e872701621c0a0dfc4350a66030429c8eab037d0c4e1be81b2837f10d429980c10a72484c0df84350a6617840dc929b0226030428a8003000e10e408d854f070e0bfc1c2838907160b940458383065a420c9869015062611742a185890946131c0e98197251a012400a84d514ea1b4436a864f0b4a1a742b283550f623b6c3794565902a19843d544d5907e202c40d882f0b2e10a2189c1b9070a10d429983870bc2030429c854d0afe0c4a235c3cf08d62002189c38b07120304001811b22020c4c0b28199006a109a0dfc1b90712000c21a81b90a6614e4060822705520e1c17f82972202050c2f0929b0226046c28285150a9e11fc1c2838b0a9a415c17280350afe13540cc859114ea159474f84d1037d1356172881b101620bc11dc2db00c906e621a8533018214e421c81b903d3485c2b741b9886a000c29985e10a721454003854f0ac6185414b82c7055e02540dc87630eb213543a541b98182046c0dc816508ee092a0dcd29b0226046c28285e50ff220a43ea87830f7a06e403c81e904763bcc7fc41e98236244c48b8915023e07a47c545e58226164453a8e9f0c3213540dfc7a30ece17940e381bf0f6e12f43c246198fe21f1c3ba87ad037208ea30ac4350a66030498445e58f4e08ec3b345e1886a14cc0608539087221122e9c0d924210afe05e85d30b8a1f243e9872f0f860afc3c345d3a3e212c4268879a896312bc258883c8b8b046c93f8ba48aeb02f421c84c910361e8442184b117c1100e20187aa8acb046c3be88050f3633e43e7452f871600d2125c24b20261354269883e88071d9c3d187850dca)) (q (ReplayFast.packedGroup 6 0x28a2116c4350902000c01b811b0e0a1dac3b8928f0dc200644fd416f8afe1432081c7370ee503460288a3e80ef05bc003810307120e3c1cb839305ca0bb40688077058a0b24060841125021624035871b00a208b4126810d016e3e848cc422d800600cc21a830102360efc3638145865e232203bc00302060e5c1c980d1006601dc176838f05ca10e40038389067a10d4180816f02363a34120822d097a01ac0a2871b0d8e184c02886df1276250449e893f127224dc1e9c181068e1aa2120c10300ee000c1cb839301a200cc74682ed071e0b9421c800707120cf40b7843b048215a42b382ad1ef211c42e98ea9016e0eea120c003072e0e4c019838f05ca0e2421a8301000e046c25e85891fd201ac1368295028a1b1c05b80510d9a090430986a5077625bc3e440d1820601dc17683970712000c0b7800701a208b42c482c307a508b60b781d1887215a4836856681a3040c1c4839702de08b4272810300ee0bb41cb838f02de001c25e858101a201ac38d407783a201da068c38f072e4a04028800700d610e41c4833d09b610d40018301059e0ac41598539011e46ec27480d1028611dc1148a77153a286426bc44d09ad034608d85df077e0344282850301791396176810307260e5c1c78389086a000c180816f000e046c16682c90182092412981990a6608a41df806b0d8e10442c4871b00a2298c53b814b1569104616482c5087215a42b380db04c90bb6081800707120e5c001816f09ca104408184e105da046c68485df019d1c5e08d91de85db05bc0818389072e08b42c1857f09ca000c003811b05da0844208c2c507a706c40478110845b10e42b482ad04590bb608184e10236000c1cb83930066059c272838f05ca0e240b780070afe0bb416280c103620964047810b1f4211841da841085db040c1c78007072e12f403585830afe138400184e508720e2421a816f0a9a0b3c29982b1055a0acc114856f011e042c8688fa100a22ab2081c16f07a6040a0a2c2ed0e2d040e0b78145018210d4081845d2616152a116c003000e10e42b4856701b608b47db808f0d5f0b2c0d84671887213042b48567055a036c8ed44b182360b0c8c8410382060e340b78145018210d425882b3038e11fc984854a8963040c23ac3850495040e0b78145018210d42a786710a72152c2a485cb0d5e1c6c08d843500060c040cd80510962296429c875b04960e1c23a8761107e20cc37c8805102a1f94081873f0b22107408c83d11a2a103c78c4761895e206c26887aa88eb2ae45398a85044211d23adc0070872046c0d9851b00e20cf452d83710de2208c40684af201d12c63d0879b09aa133c28d879280a312c4028878e8eb3046c38c8a208e3710e423080fb0b020a1c2b446af8006001c08d843500d601a4148846103320b1c0e981cb021e11fc1c3808e8ce30514060921d02dd172e21c91ce88c310e406a80d30add0fae0018387006610e4263800700d6046c0b38239065e19c44d68945250e27e211cc003070e0e2c01a83eb0e0905160b784350a6605142308229000e10e408d854f07a608e412582b3036249f40e382cd20c6172c1c6833d00d6131c06783250d5e349c55a8de7250e3822357c439098e001c03586af09ba1be440a879b009e295a357c11b1a56357455c8d990c33052c2b545cb82de05141e9854f0472092c0e382b303620b3400192788ad705fc47c4239886a14cc23083d300060c041b78385070e08e428dc089036508e621a847b05ca08a429982391ab635146a783050a33202c402851789a21ea211cc2e5045210d4299811b0472145c6868d171a020c140d487a8847310d423d82290a66364c0d487bd0f661ee43db87a50f52107411c821f0d5e43f228bc43508f60b9400384390236052c947825302ca074c03584c709aa29643068db71ada060c54944d58f421e6c268878488c30ac47f842298452135441a414582de05141e9c38b045f092c159856a828b05bc001811b028a08bc0198329038e172c08882c5058e0592117c11b038e172c08882c5058e058a114c51b107214643f041c7856618620a2c145070e151c2ff8145070e08a483184350a66046c0e3883f10661be438f8517038a005c11789b1029627020e3c5ff028a0e1c11484350606418c29981c708c20f4c1178725099e1c5a117c017045d0f4e37f84cf0cd108a6420883b099e20920a2c5ff0eb205140dfc1bf1076118c40341bf88c2119440241458bfe1d641979063086a14cc4fe81450e361c9428b8720828b046c4d689bd028a272c21a853313fa49bc0b7822f106a1bec3f382b104520f4c95281a7037d08be4fe822f0dfe145c37a422f93fa49bc117816f0a360ac480289ef00e23e840874759a0c610d429987830efe1b843bc8705251e1dc428b801913f9169e12185a68e87046c197867106e226dc4ee814b134d19c608d89e713be26e22e5c003000e046c21a808f070e11ec33843d38482071404e90050b7e20d42e583d301890fae1c28821084d0bb608d871b0e260bb438343e18efe1b8438287730ef60f841f547378efa12bc3b2405189620144395472796962ce41a48a148823000c08d80bd1e3600cc0b384110dc21dc43b58705003225ba258c727009612c2393c6dd009e1cda38cd28902fe060451346558caa1ba21f5c11907d51c0e52b8a3a8477) (ReplayFast.packedGroup 6 0x3143b28147016e0a02062c4a30dc61e341ef82370da6071435b80c500a2173434e838f1e461e6a077c4391135031e21d8439023610d40cd86ad250a184a025c04d000603ac0198117045e10ec08d84350a9e1c3438986db0e02012c383819b094603bc385823304f2031c35692850592160c38781630e460a6438285930cca071430e40c7836e074c0e581d70e0a031c0aa871e81df046c0cd8003000e0a2c0cb82c72542072c0eb810f0b960e14047404b8db61c040018033022e012c07781470e0a0cbc11a8144828f046c126877902c64a8487b850701ed03be36d8701009607040018033022e02dc3858933065e1c140778e8d058a0b24060810f1f6e1c84038870f0b2a026c2d290f881df0b2c7db81e10e1d013600180eb006608bc08d804d0182190405b80ef0e1a1b6c380870b046609e40a381c1009624cc19787050bc2058c0e6871f0e12165c14f80e6828f03bc075804d0c8202dc08d8707033641542bf83dc81df03ac0268641016e000c019822f01de41540a3823107bb03040018033086a153414084bd251a11fa140c0030066046c3c687870da625ba118c11b0afe150c0cd81670ede1d920a3c07701823dcc7e583ca81df03040018033022e03bc3e187bf0e5e1b9c3b0823700960516482828081df030407781450e6a012c376414582ee01441c2838f022e0f7c0a2804b0e721cfc2678744828b09dc36e86f90de2165c32a80db0dee101420a8fdc81df09dc11e80b7000600cc08d81450bde24cc00e80190dc21b740b181b701dd051613b823d0fb21cd437681c101df243c50f821f01cd013600180eb006608bc21d811b086a153c0a2814701de1de40b381db0592093422e86ad016e103402688070e261f6439a86ed0096169c50f404d845e03ac2a78145028e03bc00180330ef2093408d816708ba10ec0ed843505921ab420682310e421bec02687d103823a9a118c22f000603ac019854f028a051c07787790462093408d816708ba10ec0ed843505921ab420685ef016e0f7430f870b03c21c3c06d871d0a7e1c9230fc11b0b4e307c50f817f1731169e11085a68bdf1c343748f250e61168e1108ef8881b02dc001803302361e743c687870e0e1b4c4af81ff0d0503be0018033022e046c3bf876d0ee21c1437087290b2a090c00c82810eca03bc0cd428184fa0704025809f0c3e24e2077c4a3097a12fc3c08773081a0a040778664809b046c37d8741009a012c40b86b10f39051e00180eb006610d40a184810bdd051600180eb006608bc08d843508f605143f484a310060cbc0df8329137a272c4d6814702fe207c3388f230b461a6c390870d0d66088487e46718ce21e3240fc6710f35168e1ef85a31e45200e0018033023610d423d81670eda1dc438286e1251e1df476886a11dee43923f4c0030066046c21a847b02ce066c3f487710e0a1d94370928f0e52006402589448fd3046c0cd843508f6000c019832f065206fc4de89cb13f2060c3c489ad03061d560f28f8a8653046c4644145800600cc08d843508f6059c8c582e50fce066c1948051028a1dc43aa84268fcf000c019811b086a11ec0b3843b0872130c2e584c70b061ab495080b7045b0f0c116471587360ee2363c1bd03921b9232dc7930f36133c3d046418236141482a45658a1202e21f0c11b142a29845398ab1151e2a641bc860c8653046c0cd87070e0a1c5412086da81d701dc117811b086a159416382cb059a0434075820f042245141e483cb063e033c29a811b0a0e141434f80b881d7001c03b838d0aca0e1c16381110d8e01ac1c98439098e000c04781c7021a0b3416580eb0652118482a80511d1616242818fcb1de20f2c8d4811b07861d643b2432980ee000c8538329063e03348859145079103ae0038077071a15941c382c702221b1c03583930872131c001808f038e043416682cb01d60054853831f019a0f247e583b11dba1624112c05104a212ac51d40eb87260894003838d0aca0e1c16381110d8e01ac21c84c70006023c0e3810d059a0b2c19e822f0a9e033c3f3864101d6035434f80fd07c2162405d865b0766090496387868483013c52b86de81d701dc06783bf000e0e34035800301c23a2c1f883c907960c5c9289199174e090407547e78aca0b340678387058e04440038003011e071c1df8393044a0e34086811b0a9e036c06983e11d160f0a1f0c3e10ee91f8e05880ca8f7710e4085907d1eb515961c983870496104615981b0845f000c003907f056244041178387072a3c3a117c077221a08ac23082b1044e092412280b70006091c8538411059214c4880907f000e046c21a854f09021e0c1e4907107e23f2c2b2816f075a06643d9822f07120eac11c422f8f760e5c11747bb886a12041d5877511820f823d9c0070722019c1b64565877615942c44783800610d43bdc37f05f90a1e1328287050602da3bcc11b086a3a340b381db08f51d8600a801d00321dac37381d91d191d6e39887890fb21f7c374840b0032175a366c28f0ad115f62be8c26822f046408b86da8d8f000c00381d50396023a352c439097a2122309c5830ad115f61108a3e89f706b40d58c1e89cb06cc1254477865e1b842be870481d702ec08d87d10e161dac3c387c90e5e4b8c13e80ea85db09041e1876a8483046c1e1877f0eee1b8439484fb0096))) (q (q (ReplayFast.packedGroup 6 0xabc0d9856f211201c41bf806703fa0f1c1cd823b03c2403c3fb410d858a012c08641558096000c003815484f349f40a284bd02ee0634125804b0006001c0458387006a0e1413c835509f61b9400d87a884f30b9400180070116046c12181bf0182415c12c875f0df22054402883f105a1094152859107ae0bac15c425988c6145c405424380fe272c4de8493089a078e91c81f11f1506360a28293097a046c80a81cb0332051425e877d0dc2012c3a380eb0092000c00384a3031a15fc0f1876724fa06cc1628071011a15348078387251d078e3be86e1000601cc80784d30eea0e1c01a822d251d0516075800703c60e3c0348145058a08ba118c007000602340d9811b021e0d5403f894d0296253a0a2c1e301d6001c1c7806905220e2408d9153033213841c9800301d6001c8a9811b02ca4284025808d036610e419e80770ace1a9482c8231021e0512118c11b01d6001c03482910332128c025843b087210d415e82e283c703ac0258003000e078c2588231070a08de04681af049508c607581e30962001c034822f8872159c2e98568841f046c58581ff16bd078e21c836909850746001803520c6001c045810f029a18020dbc77d09a61dd20a6c1bf00fd03ae00180eb0236066c260814d097e012c003857902ab0234272414d8236066c07584c1087207540a640eb887203ac25e81d7029b4a142b441478ea21bac03987a6828b046c578894b02922bba087c60f09f61eb2075c11b0336172c21d84350872130c14986ad2542074c166804b218a03ac08683870495043600180070116046c21a803508fe153480a81bf00fe13ec3d187a90dca006c4fd407f86aa2562025c07f0216012c0878435000601dc1ca82fd021a0fc41e4410f8716012a086c07f087241f42b740eb82360a4c90a407f809601fc04083970495013608d843508f6059c36f928f1561012e1178077086a03ac025804d0f0603de29a83cc813329840ff8ab6809b012c03b822f086a1eec81f404b80ee012c0758003000e10e408d80c10622442400a85e7006a0744282804d021604348c28071111a1e0c16182c7056615bc1c2837d079a059482c845d0a8602f42c480fb0946012404c86f90dfe134437240998132403c2de8805105a2054327835680cf1b9c80787ce809b046c03b804b01d607442828003062200d488480c1087210d423080bd0a06415c0b08f790ade0fc41e492f10769012e21c811b0096019c08780f70c821414026410f851a046c05a80f9042a142434f40f781d6000c019811b00ce051c0b3847700960a340fb822f000e10d417380f7058a084410781e30a6a00e438d8571096201ac1c7810f0eda4a3c937410f837e051207bd29501d60b9c00180330236019c0a3816708ee001c21c810f02aa03dc1c78389029a0cf43a187fe82ab1e0c088414d81d6000c019811b02ce11dc1178007087210d41c78389067a0bf415289bd0e861b0c0a6410f85ce046c0b3822f0006001c21c84350ee21ddc42e810f071e0e2419e877305fa1dd416d89d306e227420a3c43523ea47f20a2c11b139626b44ea89f9091a451c4a280f11331043e08d81670e0a1db43bf928f0486168c4de40f7837e27ba033c04b08c2019a063c47b0d29031617e83c88173000c019811b086a11ec1cc8167047206fc1f54067809602e414a80eb00ee001c21c925900ce03ec05d810d0ade4164087835d0afe12c403540b9809610e434f856900cf0ab4143913a809703ac1178007009601240348067017202dc07b81450a260e3c05b80c7036e074c062414580ee10e41b383b70736159a07bc0070096019c034811b097a0a4c2608199039611d2062c43508fe02dc001803302360f0c382876d0ee21b8442e8237205902e6003804b00ce01a4075811b017215c428284c125163dc42b290f6817341540aa404d9f2215a2025c0eb00ee10e408d804d00963e4405c821501ee03142b6810f873641648e183b4818b01dc026811b009602e410a80f701d6000c0198147018a08bc21a8505051e3fa4240821109460b140878783028a1f9c4018365065e06fc1da89dd243e0ca40bf89ac828b000c00383890d86023a05cc04b01d603140bb822f023603bc11885050a121fa405c81448463013402581559f2210e42b4411787120e3c19e404b818a03ac117811b016e045c0258155018e00e43ac8719177a06145cd40c7800600cc08d8435045a11ec063816704b108b608d8435045905560258117016e000c0758033045e046c21a815507760b941b287e9045b030491a854c82ab01dc02580b7018a05dc02680eb045e10e407787e90a0615a42b38ba30b1e4162025c0b7009a03ac03b80070872012c1c4838f067a0b9482c83bb02aa14342c08fb70add055603b8439000e0e3c1c4833d20b24aa2025c0b7018a05dc0258039028b1d641c780508097012c0628177045e03ac3ad8237016e045c00180330872046c0a282c3058a0ab40b185690b1212ec028805b22d90516026810c822f013408b40c7800600cc08d84350ef2120411640c5809a03140638117858e0432062c04b009a000c0758033045e10d43c4878d0dc61b4c11b83df018a045c0a38765038a257407b86b700a20e3c3f4847f219d045e395811b016e1e1c4b6896112be258c4838279091a087c0f08efb1ed50316001803301de) (ReplayFast.packedGroup 6 0x16c1c684bb05ce11ec0b28523020d016e21c84c7000e01b407583890726043c02d4145a4260132031c43902364a841228ead0d9a0842026c061000e018c0a2804d071601aa045c0830365013608d804d01164a8412f408b8a9e01dc0308063028a022c0268179070e0b940258007087202f41da839b20b615bc15586af04c905e60d9807107160e1c02dc11b042a01441728a1f144228a450e8a23089a124c02d84ef0cf61e1c37387c30e5e1f14340827d030205e416d857b0a0101360458063028a0184025804d002a0e2c2d08051029a1e1439686e50f56103c2eb414d89f6282c0d48a0c809b022c0a2806300c20534026838b0712077a026c389070e10e408d8435098e11fc11681550716014452f8a83156629c402684ef02fb06047c5414d80c60e1c08d843502ce05340be8162829b012c0038063028a022c030838705ca10e408d854f058e0b2c16681db25421de426385490b1214542b4826520b619841da857510fe0afc1fb408b828a018c1c380610872046c0a6808b02ce06fc3bc8e8d0bc20b1c16581c2837f0e1c21a817d818204e61c4847a817f046c0e692a302c5022e0a6814500c6018421c8389098e05f40b0808b017e06c2045c14d0006018c1c38061028a0e2c0198253071204e400a82e50096001c0458edd04c20bac0df823684c301dc003838320e20f2211dc74900e61b8a0dfc0030716001c04584390712131c26a84fb04f206fc14c837b03fe1b9c3e2804f0ccd05f60a6800300c60e1c08d843900c205141c5803304a60e242638165058e0b2c0be416d8f0a1b9402787aa829b018c1c3843502da05342a6820f871211fa0a6c063071605141c380610096000c0038435090208ec12f808b029a0a3414a84030712055427d820e829b0514031838700c2012c07d918b0299097e0a2806300c210e41c481b1098e02fe1618589017d08ee031814500c210e416382cb0712070e263817d8b1208ba0b6c14500c60e1c030804b058a0b3416480c1036203ec8c5838b029b10d42408003000e10e404583890172131c0aa81390b12083c27d8402828b0e14031c0610096000c003843900c606cc0e7808d058602fc0758588820f0f0c5ce81550b821daa075c39725c9018e030804b0006001c04a806301d605143c2874b0f5a1e9437282a10846070408385e30b4a026c14c817f15b50516031804b038504e6146871681d7018c1408341000e012c001809500c2153c07580e301ba0f8c0a28139022505161ca800302361e943d381e10f4608541468211049a47d405780c1214e1d9c1cb814c827310d4001839505fa449c11d81dd09de051409c922516322c5c2258e468273449c09c8135207905163a787890fba1f5c211827102da097a075c0070096000c04a828100c6098407580c1050e051438b861502f9070e0038003012a18520bec0070096000c04a829900c21e143a587ad0f4a070c3dc8709084616547ce817d15b50a6608d8ad6850f096c003804b00060254140834100c6449c08d828716062c3c8a5811309de38a2143c0eb0182018c003804b0006025403081dd0f0a1d2c3d687a503861ee49628277084616541298f9d0e1107760ff823a828b4a9c3d140eb80c60a04003804b0006025403084711ef207640ee80eb0476044c0ff87cf09a61f1a089c11b028903ae3c2874b0f5a1e943d187670f6e044c1508423046609dc898861a80c7012c031810f0502001c001809502360a1c12d81e101ba03ac10a92a1051a1c5c10880f1049a429c0564287850213ec14341c380c21e140e183970f6d0a1e02587ad021e0d04001843506f20ddc1ca82fd1b8635c46a384ef1e650a06025824b05020e5c0874281800e012c001809515a9090e0f087a6841f083c0da87a2821b0e3c12540eb8f461f1c03c874c80c304341ca806080c71d3c3ee80790f490186075810d015203ac0868061014a06ca030c0eb021a018c17281770006046c21a8281072e01840fe847f07160bf427d87a90f6e1d9c4b5846300ca1bf4121428180961682030c06305ca0184001811b086a0e5c1c5929105fa06543d487ad244a07f43b3847f00fe054415241fd823610d40b3928d018211ea0cac43500060bf40c68195037e0c1c58a81a9164906fe58b81a9164d065640284d30ffd06364a881a9129d05560df928e82431ea43dc84650ecd04360258003000e046c090810d034213ec0458145960606a4580410d824201dc0a284bd021a10d40aa838708f6046c149847f03a606642bf8fe701824a3400a84a30a0a050c1b7845d01d601241de843905024b7c0d983130ade01c41bf83e300ce07f40ca87fd183e063467941958236343c0c68cfa824301dc0a284bd021a10d40aa838708f6046c149847f03a606642bf8fe7018203ac0ca8297251a005425185050a76050c22e8571009205dc025812104f20a0496f81b300e2019c0fe81f903c207ec32a83d90fed0a063db86e50d8e137c78486d084f3000c00381a109f6022c11dcb3103522c8211bc74b0f6e1b943de87a90f561ec4212859707ae0ae20c6c1e11ce1048627781ff09fe04820aac145097a0552086c145097a012c0018007023604340e98165058a1a541c38236821b051425e80eb009201dc0018439023610d40c68279058a12c4251857f098215347498155070e00d40df810d0556)) (q (ReplayFast.packedGroup 6 0x8be1a38e2f05ba0e8c1818696845b07fc0df4215835a46220efc1491d8d07760e0804f0af5074608a840b0c45070e1d782e6837f054c09241bd88a24b0a0dbc48d1cf506d613a86c0832b13ac295405b870e016a0c6c389047105e62488e40829b105440e4145807a3e6208bc4971ef5044e27784a480ff01fc099410f891a4562083c44d19ed040e1d1846a81eb124c79340ef89e63832076c2a31a2903ae2498e34818b111c8af40b9856e03b205bc4f10a5902b62a1850b051e468204ccfdf06d6064c04983931d3201fa045c19b03a63f6203fcef105ca3c841c984ca80ef06042f88f8e80eb0f2429c4061888e4142026c08b0065012e025807f00e2013403083970366043a037c80d0eae01d437740658e921e4c03a86e280c30194026c07f00e201dc037804d00c2000c003838701de0e2c1c4838500d600d40d987670f0a1eac3db86e5095e013c36f407f80ee01bc026806101320e1c0778435071211fc001838b006a02b40d987670f6e1ea4231807e815b0e141728435071211fc001838b006a001c035837d06fe02b43b2878d06561b8a056c43508fe000c01a800700d6046c52c80b7015a1df43b886e10ee6109c184804f201d02b617286df1afe02b205bc2e5086a11fc0018035000e01ac08180ad048212bc37c40ad85ca10e421a87fb06561bba04cc09900cb01dc037804d00c2012c0018007086a03bc032838d072200d423f808d046206cc3b340658006001c056808d25ea1e0c05380a50cb60b9421c8007067a01943ba8823101a12bc6bf86de80cb0b940328815099e206a032c11b14b210d423f80b70e6e12bc52b880506a2019205bc11b1afe1b62056c439000e0cf4001843503661e143d687ab0f6e12bc05c8fb305fa0c7c1ca8094813301dc037804d00c2012c0018007087203bc1cb85df07260e3c04682e5067a06cc04a405f80be05fc0c08a14812b001c03587670f0a1eac12086e480ef001c02581a1000602b404a84fb00de0134030843501de01dc1c7838d072211fc01a8231036d01de0038439067a01dc03580a9072a0e5c172819480ef044c04c807705ca0c94191818d03520c0c0da8659163d02b627d81a100de0134030804b000e10d41c380ef0b420e2c1c4838500d611fc17281b5013202b412c901480ef046c5818b29165e4a1c506406f80de068402580070b4201dc83889ae80ef012c03781a10b42013403080ef000e01dc1c3838b070a01ac17284fb0133044c0a680790f1e1c9c1a68351166d01e60bf8185165d01de04c804b00de06842d08061000e01dc1818395071a01ac0a684d30f2619a4027880c80ef0264025806f03421684026806101de000c21a82fd016e01dc05c84af01d60684087807907221d5a03bc06f09f6012c030804d00de03bc04c80b70342168403b8391101a12bc58f81a9165d01de025806f03421684089843500060bf403b804d00c203bc04c83bd016e03140de84db02360e6437887b306da012404d85c30d420f2408b81670d2a041c0198165228a02bc07a82c704ca44046ac411789b6068421a845d08f6438448d853b030213442938b32820f000c08d8167245600ca062c43500060bf47e683c8816f134c3c94099809601bc0d085a1009a018407781430006001c21a80c5020e045c1c98389072e0b9417e810f00d6044c04c878f0f261c9c912814d03524a1c5944099a37602dc40680990de1045e8dd81a10b42050c003875f0f36205408b838707160b9403580990df1045e001811b086a208c03c8113016e0bf418e831f02cd041e0d085a1000610d41c2838f071a0e44411879b05fa043c075c0b702250316030806f009601dc0018007086a41c40568385018902b60d085a1000e10e419e838b071201ac3cd86f9102a013c0a6406f809a01840258077000e10e403780ad20e203bc07581170f6d03ae2d080070f0a136c07587ad070e0e141c5837b05ca1eac372806b078e12bc02790e107c103ae0018007087210d41b7833d018b0e3406240ad80c201bc3c2804d0096000c21a80ef0b4202b41ca8391072e0e2c3d587b70f5a0bf425780b981720de41bb8dc08173046c05b8b0c815b16843c28003023610d40568385071a1eb408782fd016e2c1c1b88b04816f02dc5938181168102de899818106e22ca2056c6e523761e140a18007023601ac3d5809905ca0c9419181668133013c08d8a57142a2984539844d0be901be026804b00ee000c003811b0366073405f81b1058a059497a8783014e02348d283cc80db13cc2594063823612ac2e2926700c6346c92d81ff069236d2031c11b0131016e1c58385071202e2026c05b059a0b140d8804d0492091c164806300ee3f9c030804b0872046c2ff83bf0b4201b42c480eb00de131c1c9838908ee043c118894d0ed607743b3406f89760e341c281d080db012c02d82cd058a06c42d08077009a3f9c12383bf049217fc164806300c2001c21c811b045e15a405b915104ca02b482d83b905da2e9a02dc04d220201340308077000610e421a8145059e0aa42b4856f0b12016c03683c900de0bf41c28389098d01be1c68393098d01b6031806100ee001c08d839b07e23eac05e80fb2286446202dc1450872013416782a90ad216242b782af00c601dc030804b0a9e016c07e8369098e0e5c037405b9e363f9c08d84350e2a) (ReplayFast.packedGroup 6 0x8ec2c140818f521c2400c86e480b7046c21a822b220214c4123813902c9007608d801d0342016c11591010a62159404082470b46058a040c05b045614c4880856500cf10d42408003006e0e241c5815508ee261202dc003010614bc040843500b6178429a405b81060054040805b003a06840388fa90396012c0018439023610d41be838506fe0e2c1e485a100660424066853500ce15340b28f130596074c06a8f5f098e01442c3825109562a140d48a7280cf10d429a838b070a00540e58007087211740b08543059e44d407980f720f60f5414484c700a2094403184ab00cd03de1c583850396012c00380e107363c5405e85790c4e340c02883c28107020402d801d034201c40e5804b000e10e408d80f701060df41bf83c90b420e241c2838b0212048426f8163251a150c16584c700d608442c282671a06018c373827f0fa612ac3e087d50f0e15440ee4121886a11fc23b8985020225e40d08135202904063ec876d08c61f92041c4cf0101016e02d808186fe0f3202dc0c1099d007604187a900b6020407b870902021e9400e8121049a165412187a2803b1ea40018007086a0adc00e83890f6e11fc23189bc8243012c08d8163058e0b2c0ec82670dca1e9c00c89c28203046c11591010a6247dc3d48003000e10d415b8481024200744de40898b2a485a040c0830f5201c400a808901021c243a583df0202162c3d24101854204042094089802a020c038800309f21e9c2c58389070a0e2c3d287b70f561b9401a8597039249ac08c922b0b7a169474190f901d21e8c057872c80b7016c1de836f00061ff40a1852f077a0dbc02d87fd1e56020c3d480f70e120e2c00e83df046a01c437281c52149020e02d83bd06de000c21a808301121ff40a18035071211fc1d540898106016c175808901ee013423b8978809b046c26f81cd009a03040b140f7a23203da044c0830112012c0e58003000e10e408d81b1006600d412d82532456073406e837d079a0e140b28fa9052a03cc9108edd0712486c8d090c50b0a340c2558a6d1ad20d2455d40f7886a0c441bf80f680b70dfc02d842503621e9c27c85a3810216822cac04b25ed13e603881cb0096000c2d08389070a0e2c08480db01a61edc01a86e504ce1ed439684f904a641ec13686d48363072c0258003000e10e408d8089010600cc01a8253245607340b2837d07920f340d88389070a0b0c15590e10fde037414a82110b0a486c86280630f81016e21a805b06fe0e2c1e68595017e14d4188847712fd165621a87a90dca14d44bf831100321c22267c4350a69016e11591190a6210d41be838906fe0e2c02d847b03fa11dc267458ba20208ac298856500060e2c01945658006046c21a91190492029c1c48eed006910961bf8424899f05544ee4425809630d412e8c5a884705fc21141cb8b16072a153c003000e0e242b242178a66030411341cb8096085c3fc81cb0fe20a9c1cb84ce854f072c2ca8003000e22320e5c04b042e168c3d387f90b2a01c4001800707160e241c2851b0dd61fdc3a982a7084a072c77391310b75072e3f784390236012402790c503961e2a2d1cbf903522fea2cac58b0366012c10b87a70b2713ec30a42ed89ea0bb22c7c7110fda0064375458b80962fec2c4c25d1815133e26787f6809b000c21a8481009a02fa2c1c7ab0f620b6c3d445818612018473390388af730d47218ada8397072c0d882c3033115d64dd89ef029626aa2b6c03f20d515a624e92068acb0e5c047453f833244d40cd453d92ae26e40d389c88a5b13740d481b68a5741942c3828f026514a65ad857316ad149e653825d1999148e934851785160672040c081010e00ca285c13321264652280c501155205fc68f45018306297227fc1d31e3913961b382e489bf046c0b344d583021662269c31705cd132e1ac9099067113061ad849d008a0dec19e44bf8096115c7ae44bd875a00e225dd3051fdd0ae632682b8895f0f142e390ec894b112c896837920390a6e24c81a7044648dc74285fb0536192c8919111080216a2244c04507de481223ac31b02d111c60a8904288770d4421d4185830a49ca235c4671c02125c6c34467891212346c644659e76423a230d11d18d510ee739906680f30544223846680bf017c50680791605109e0d38060884706a470d901e881b082c167405582fe0d2402a9076824746848bd91d480ab182430185b30c62394402a82dd0036048a205c3671d6110160e990aa880711342488ec887ef13ac70143eb889a112453b43e182963cb21eece591e210f1e24681811ed50f0e51891b314690d5e27884950cfd0d560a58447034e17da197c4930bed06fe0df8e2d1f0909962c58264847b13b424b8674830f111c18781530bee19fc33b85af0be617f4336801f00423eb47a68467038208f413b8187053e1882195c497092a29fa194c48b1c5e0d1c7b44323877a02da18fc3791e8a03d2176c4971e8d0b8e0229070857f0d2477790d6857b114c8b242b98c66129a15bc7690ece002a154c4f123910a662288e5904450a5601e91e0850f0b547754281861e423213cc377035639c213ac091230a034c03441b7830606da132c53d09d614a2130c3b30175097e0a8904a84b313bc5f1424189de13cc6ea4239878a405a11bc497093236a20efc22108a2077a118c25b0add))))) (q (q (q (ReplayFast.packedGroup 6 0x7400c803704a600b4026806300ce4a0c1c282e50106200437a883910221e5c027808901b603643ae873d2536103c05c807100e609ea044c253005a1bd4408804f0b2204640038439067e20c452b8417080210a44158e89019a02c400a85d70e79020e94184350a72094c01680830fd6206c40586ff0f420f440278089074215f2044c1cb01b603643b18745083e24447594083a50610d429c8253005a072c041852501120364068408982860e840444083883a164417281cb000e10e43ec86e90fb61e241e88119009e3acc398808301b210a419f8a568113309c2928a3f023631042b58c1a80cf0e1400c803704a6019c0e54063803200dc12981cb070a018c033cbe901e20332031c01d086a013429c8019006e094c01682e500c6019c1d1839d011202bc04f86ed0dd20b6c2928c4c815f309c3f5880b04420b6c626409f820602bc04f87ec815f046408184070b22107433786d7086a14e404f87d90a4a03b412e8c40813f10742c890a30c7e10d429c82db013e08a4626409f8622194c00a845d0629022600e8435009a14e41d1839d0206006401b8253005a012c3ed86ef0fde206c29281190d6a204c1fa837d062617243d54067809a006403387db0fde203c30b862480cf018c00c803704a600b403386ed0dfe1bac37983d10b22107430b80cd01621b9c36e826f022a103c7ee4067809a006403387eb105e1fe430b85e480cf013400c803704a6012c033840f01060334044873308421cec79081e10e5d022605780b12539020e3ef8edd0e61019e031841d0b22013400c803704a6019c3ec87df1e0603340588e8301d21cc2033c063003200dc12981cb000e03341c480670fee1fcc05884d101ba146c3d3406784a603340f08067015e02c43e4406784a6033c00a80670c2e3a5c3ca85d70e75019e20e85910f861cbc1e882730d71018e00e8435009a14e400c803704a600b437a87e1107220443fa81190b220a8c031882b0c2e03343e580b1071208cc137873d1066103c0e482c080c71bd4400881105ca001c08d8103080e0b6c031879703a6022c74b819724360a4c25187cb0e7a13f441b40638b220464025804f038209c45498a69152a163410e404d803200dc129802d086a000c00e82ff0396012c003811b045644043558089044e14cc0b1816505860ac488485e1002a117487080dd03d20a542c283850162486c1c1857902420cb46818a3b00ce040c031804d1001019e379804f0f29018e1e78519009b0d4c16d8650806f0064001804d049200da026c04d0032000c2978310809b007421a8539090208a41c4815518e900de29780ce80330e2c0318037086a000c00e80331d1a440429c8063006e000c0198e8d058e012c16582672202076c3bc928d009a00740e584390236019c00c90f7254214147d4909b09ee13141c281211a06261c21a800305fe012c0408083157635a41a7809f1016200440487d9053e14940da409f82361b4c1838a588107000c003858e80cf000c019800706ea08040f0858e8033000c01987bf0f861c2c37380190401018e01b80c1086a0e241c580c6806f00dc031808300ce030411382af0b41020e00e80370456018c0e584350212085a01bc38b086a083c23b8003006e007421a83890a720804080898480c7000c01b838b08ee10d400e82ff009625fc4bd898d12f22524229805b84ba0bb200ec05b003a3ea40e5804b0006001c08d843507120e141c5814708fe00d40318477013e01a4041819b0af20a4c0cb82c720f1027e02d838b1f5200741c48385028e018c23b8003006a10d423f81cb0096001c08d80bd009203c489a8eb102ee032c04f85790962066408881af04ce0b3487b80e32036144c2c1854d12de14f40aa87c5068e27e204fc04b013e1612065c11b12a627544da89c50c16269204fc477000600d421a847f07b613dc23b804b0ee21c143be87730dc20f7c0e482db013e1ddc2df8f210a061acc3b58155047e1dfa05ec05b07163ea400e8389070a051c0318477000600d421a847f0396012c003811b0106066c90d8291094615e4163910101fa044413380e307ea0e6c05d85050756200a041c3db0319018e0018035086a11fc0e5804b000e10e408d80cf062209a406582c5059a0b242ca81550222037414a87e3032e14442638585024228ec4fc8b5d1bc6363c69288511b61016e00e8fa90396012c0038439023610d402d808304a600b41c4838501ee051c05e847b02ca0b1c16581d30222099c03584c701c6037408283f52442143c0908a3b00c61fec3e2880f1032205c40a83d70812117a031cd7f00c61e1a05ec253019e00541c28389019a072c08d80bd244203cc078921904a600b402584390236131c0828513221611740b082cf052e048451d81391afe346c3cd87870dc607ec0fc83d8828f072c003843906f63cbc86341398fb61f1485e88150dde08cc13b83d8824310e426384ab095902f61c2838904a600b408d8be9017a141474b8579044903de0e5804b000e3b7495f839b07920dec1fa4083803a3ea40e5804b0006001c21c811b086a0e241c2838b0066218426f81fd08f601ac26380c102c60b1c165811104ce161c07180dd01fa020c1cd92eb2051020e0e58111000e038c21a847b018210e4263806b0096046c7d5854307960fbc68184ab0e4e051c55d8d691afe) (q (ReplayFast.packedGroup 6 0x3d2c7dc848512ba13cc0d841e9a4ae0c640ee81c3180507762798b9712ba12540d841db82d22e320c6c495085e192c0c68ea2839f42d47e28f0c839b0fec87341cb990e031c0e4d2671705071e007831b25dd071626e8371035203120d8c4510181040e063810319ae499c5ca4103818e300c60081b109e6040a0e0c3ad194e06f61cf81b5873a06be1f183bd02f1040e0018f5d035e114424886770c6e331c6568fa506e206a40818525080506c600192671eba06c427584d3075a2e4a0d8cc07035f12cc5fd41978006400a063c0c717f906360c087cd1fe905b60d49026818f031c604416780060b5c0868e3314a5059612e8ecc82c7114c24a81a906e2058c0b285570ab613642ee912282cb0dc40d48453092a1b2c0ba85551d01058e0d484951c52391c2ac840282c3000c16b8e33021a290a0aac3491c6d02fe0a580be829b129c6454119999a45ac67040c7818e0462082c0030209046608c8bf8828f000c8228607089e0b5c278891906e22bc47269165148638cc4c7411f89d613c46754119980204645fb8451199e088427986770cfe385c2cf8611028e32a46618e6903ea436408f8172828f000c667845109e619dc70b863705ae10f408681391c2201bc2934139994e47345228371086e45944c8412183520dc434941198442046208dc1f5023e3cb208cc00309e60b4c21e848508a219dc70b8e0f17f5045684285f8821b0d247ea410595ee26547198a4882071144663837100de06a4080cf111e5617e428e8f3481fb32041b8906f0352460c32340cb80221dea063cc09018e032c5fc40f78916126465640ed80063d7206cc4f31e59033e001843c80d701ac65740cb800630040678cb71eba13cc06540cf9802033c27980ed01b103ce0c086a881db12cc66380e9844201ba06cc451194e32b42799138819f000c7ae8c02818f30240638c01019e2fdc06c80db993a13cc2598c9281b3300406984f3093212cc88f8cda81a711446568cab044213cc24583e080d701ac65540d180060b4c21e40cf80060b4c74740c785a6002c60080c717fa067c1b78c0117f6033c6478ca119ca06040d4904c819f01b460340c780060b4c8d5843d090a002c0638c8f19623284672818103521d5435140cb997612cc65240c789e62fec259899b193a322c060c149017f088479640bd82923cb205cc20d1cf20ecc17440b18cfe19d480685f30cd60e8c8b98124805f08340b4802f04c102be857857306863e8a053c20d07664684917409f8006115416885431e0a4c0424082470a6902561bc81ad0ff9023e0af8ac1072e37ba046c2c91d15022e001920a8113000c782408183fe2d42039c44b063d01be8e481a921b501ae0ff81bc80c3441c79d806080cb080c848406380063d2202fcfa506e23cfa028c4550afe150c87085d52162138c7568534809b06b433c404b888a0c14736403586ee3e52019c003050d00b60d690b28037122c00cc347095d005e2468f8c8017000c74740078016000e00180330035000e001801700360e341c880350032001c04781c70119006e016801b002e00640258003000e10e402681b3014e0234159841124fa0b2c03584c70b0e048451d404d80e600b6003801908720cf400d80170182046c1c983970bbe02c427080cb05ca022c3d5806b0e061e1200dc0c102360124016804d00360e5c27080cb033605b2026c017005a022400c8003000e0e44019808f08220232019c1b300320432016c0170032000c08d80b100360e341c88033006a094c0b281cd0495006e0168049002e030421c811b00361eac862804d014e06ca026c049217a046c0cd80190396012c001800700a2041440c804d011a034c06a87ef1026154c2ec404da17a03043d58019023644bc037805e805b012400c843902360d0c0168063033500b61a1801b000e006421c833d0092005c00a81cb0096000c263802d0732014419281051afe1e7c3c986e30f360134038808d24d6034c06a85bb0f161e6432e814c809b03043c28007003210e41a1833d0e4e44bc032402d88720d0c263801b000e006419e801701820e5405382e51afe06cc3c2401b8092005c0e5804b000e046c251819b0242161c08282890586014406e80a70221005e00c81cb0096000c0038439086a006c05c8081012a11fc6a88395071a0cf404f81b3005a0234084841124fa0b2c75884c70b0e0484681804d002e35fc36f8546813f02040394095810202fc0394081803602e405e80c10032072c0258003000e10e408d84db07260e5c1c784e109ce032c172833d1b061eb404780810a8202bc04a8eb10f0a050c04f805e815f001c08d853e8037030400c8003000e10e408d843502ce031c1c98397071e0bf4172833d01961eb437287670f52023c00d82a5015d032e1cb80190396000c00381b30d86042404640c78236059c00c83ab0a8d030600c81a10b260a9c12540bd8032000c21a8fe48173033c1888253077d02c6001811b07260e5c2ef803304a6342200bc7070dc6005c3b240af96920de41bb8dbe81570dcc738409f8236066c27d84d714b21e12044c0ab0006058489f408384423192016c02d00320aac20881ce805b012c01640738032092a033c25d1ed5018e862824a809f0dc4726404d928e275c1a489e8806f497c071402d858e0b2c133401d8292262a00cc3870396) (ReplayFast.packedGroup 6 0x4845c2406f83520dc4037842f0806181c2928fa4824310fc22a845724ce04845c5814709220dc40d481bd075a09dc27582c1084618ec35182b306063f7c67141478922115c22a843f03820ac413b4121892231fc6408c8506e206a464782211e223cac2fd83bd0c963f02074cc010032115c074812104a23262090c45708aa06c40a38c95197e32d465281211981051e248845708aa059c6508147192d059e22b8455050e0ae422a8457050e13cc248843f0cee385c110816700de46f2143c4911996329c66681a9050d0ae6658816319d9051e6498147194506c663f8c811922323c0908c8481d3006422a81b119ae0ae464c84f301d232a215cc01908ae330a080c2c1020106c6600801908ae115421f81b109220ae4248827705d20dc42a784f319622bfc0f8829a8583148428f805e8573325c6658ca715ee0aa62798221053106c622b84550362325465f8cb5057232920d8c45708aa0b04219807103620aa40f4845505b6059a174c4f319410b6e27981f303d632c49208a5282cf10cc03881b1055207a42488455087e05840b3810d01d22912154c49108aa0dc4154898f13220ae44ce41b18922115c22a843f0866325c66584f30362043408242c198fe32046478c85057313cc07442b782fe3e2a159ca5109d6294a158ccb109d632ba154c43f054f0c1c1394035889200d2152c37104e73d4413982f08547112c89c42a189ea324214fc37308963d5434c429786e23e947df91228527167c15c4289892a19fc2cf86770d2206ac07a918f06ee235a143c2a90b3e409a13fc31d019509ee225827786e2167200cc01917f106d61d781b51cfd09ce31c83a30c923f8a138cb87172203f624880fc84d30dc483988b084a7167c8c040ad85a2022435d83b3015a12e48ea423580223ec200cc019046a300a04fd2570632027a11ad26716d105d62778b9282db13bc65741399456087456a401980322ff209ac14b088e13741b889a109ae291c57a81e913260c2483a916880f308d416b8cc502960d1c26e89a1042a04141878e1f0d0e01e2063c4f509de33aa00cc019018e2fdc09a8139180208d46678175048605b40be826e82db388c713817d02d9090e0be8ca682eb33846558163198904e611f8c02826b031c00c8bf704863004128844d1802333c0ba8e231c4e19d4728867705ae043409c80cf04a632bc09a84a882eb333c134826f0352006c302817484df13d4666426989ea32ca09cc54305ae033c2268ccf021a19dc71186371c2e389c09c8253803605b60b68ccc8273113465381391ec23e9209ace170c6e1134653813906e204d4081425199b232a40b18cc28487090c11f824b89ea3362121cc01199e2fec11f8e69089a384211fc3c5236d08ee182918c846b114c2238cc48007000c2bd4233800640ca117c003257108ae0018eb68453000c77f40d78006035a112c0030cbd08760018e42841f000c8f142018006465a0fcc0031e8107a60018e328397000c7be41c580063dda079c0031d7101460c08122803706a41b881028033300c60080c700a2006c00c800305ae10f4242849b01e632ec65a8cb9038a3292079c1cb068e03cc0a581e9030219f20f4cffd194d03ce65580f31989072e66d8cc702fb0dc430640199802031c028801b00060b5c21e84850936006465d8ca5197203f60c080f7a24a386472d4019878a00640f4800f0601006e6418c8901da322c1a3801b1ffa3212028c051180501de1a380770c62192c717906f1d460e941d384151c91014602880c7180203f40be80f6838f0dc476940f780063d7407b81cb038e03dc1a381f903021aa47c581fd89de33220fcc347194e32bc22984ef1f75072e0018f5d039505f660080c700a205f20edc181034e076c087417d80060f147c18f5d01fa03dc0f4801902fa13bc65e41e9800632ec4cd8cad0352052402a904b149e17ec1d0864b1c860f8c8408afc81fb320c0018f5d19160d1c2458c810352006c64283711fde040c3234051818e300407e8cb7190e014465441dd891618ac346822e82470d1c245812307460ca4765857103ee42c2028c1dd198601441e98cd280a3114c01c805107460c0c89b41dd80060b4c7478cd3222a32a40d489970302222c0edce5d1f5903f600180c718023d7406d80fd039607345c38bff07a62e220e6c00305ae3c141d88f130ac247520e5c0f7198e32b422983710352040c302867702eb07cc0ba41c7994a32d40d483711116040c302417d82fa3292081c4530d223fca07ec5431906322c642834701fa086429b84ba81b70f148cf40c78206326408180c71802036c0ee8b8481b732840cb80da8233499c5c241039812072c08180c703b6073408c411f892a447a08ccc01038e333c08f84510cee385c110811907c219fc3088cdd03fe07d412e8caa838f300411081e9038e25d20f4c11f08a207e424a80bc83bb0fec73f41cd818e040c0e581db08a2300427981cd19b2334424a80be839b040c0e680c683b730040f481db180630040fe81dd064e25d20eec1fd040211441ab85fd038607743398221041e050c10bc38f08fd083e86c8b8a8403267c19381c3172d07f62288015029207740e183af060607e41ab85af0be600848ec812483f305242288ceb044207fc76341db89e630040fc8cd9092a06c44cb832703b507e600183ad24ce))) (q (q (ReplayFast.packedGroup 6 0x12645658a05249a04342288ad0821f2b6c03dc07b022608bc035829b021e2dc405f8c48821f12640d3822f00d6153c0fd82a903c6043c6348fa1017e2f3c1e28bea821f1264154822f00d6043c7d080bf256d043e0d38b77064a043c17f860903ee18c47f686c4864b12641548c5105a631bc635849b01110a6e5ba8c5d017f03c401e80be84ef09dc6ed924d1bd909de169849b097e02246ef421f97b22f5c25f8bca822701ec117806b007a2dbc0788c3907e24afa05fc3f120b641f442c407b845e09dc03d8113017e12640d38a3903f7052c2238e74817f069c05f90770c12180c2d986310c96394402b8c4a822728d405f8c5e80f709dc117854f00f628d408981e388a60dcc14d8499034e07c40f68e28822708bc03581fb04ee01ec51a8113151a2a2c7d09145078a12fc5488a9325b22a3a089c22f00d628cc51b8fa11f9645141e284bf074628f451d83eb022501ee13b81a7045e01ac2a7817f03c6126491d86050c12180c2db8e170b6618c43258e511d4a015c19283731c6e3c44891807b0696087c2d4432598923e8462283c51899078e0bf832508a6078a192c17f045e01ac18f8fa1234613cc7c5431f845e317213bca2f03f608bc61b822f00d609dc619834918723f2c8a283a305c218cc2f98c3b0c5e30fa13bcc33045e01ac1a4827708a630e47d08fcb077a0e8c31486ce863713cc6c54277845e01ac13b8c391f423f2c8a283c5097e0e8c61f91ad022630f213bcd73228a35dc277827683f7286c1178b6f034e2dd483b86090c0616cc318864b1ca22dc402bc17f06924924093805705c20b741ff81ff03f63bf41eb85db07510c562798be486271b141b583b485ff398444542fd86ee3d62139c30706e2124413942fb83fe2ba20cacae515d6065457442bd9cce0af2177d019012a17ec1de864b07420f8c84042ed88ae499426983ad039e0e3c7e142e987c643b216dcd4d18810b060a582b9835a12442fb42b3a4ae0c9c0b48dcc85631154854410386f206b408142a584323952150c1490ae90a2622c8196850f3a1c80c4277866212443249036845f08bc13b9071008a2fda140c30f205509de60b822f850208bc97d8c02845f09dc96e8ae304ee300c874849f05aa30e4117828708a631ac0c08270845f0fcc1178b76850f372c0c0860b1b9209c404484511b9d09de13b828186820e148c5427797f609dc2298ad5145605fc0f1c49303c509de56a8a2b017e08045ff8457180909c624681e284df123433f42518b5618d2121c149029b11340a642318352124c2268e28845b116410041fd82a20a020e4d1eb1a25070618384cc837b00fc24f837d06ba0cf20dcc4ef16ad06c616a81e8835f12345f04175877a114c1bc8f45203d005e0c0801682c32d4c7618a10821f069c0874153891a13520a6c1a9065d051e2468f64827300fc87a4135801a001a08cc49303523e22062c35b0189040624f90c681ef003c01940c587da3faa05fc17f0c1502c61b88f5680d7300c00cc06b017e006427a8ca2803301ac05f80c7003202c422c826f18020a8405e817d083213d466040bf80d6300400c80b1199e116405e80bf192e070408c40bf980202f407e8bf68163300400c806b017a031405f80f7199e328c08c80b1131e10fc0b08af10512324a07bc4f309ea33b205fcc0909e6302406280bd00d6300400c8ccf087e02fa062c0bd00d603a400c8c011922323c24a84f1018a32140d883710ba102f60748c0480f3300400c80e901ee02f4080845900f203f421684ef02a604d45c4841902e904d62199267026a04e203cc0fd02fa07f45c5810500f2331a080c0bd18020064074810101ed04e69338cbb197a04161d88038820303f40dc81eb260503f6248911e817b03a46008019017a03f466284ef19ba04845c740fd817a040466240bd81ee10fc21984591936041466f84f3092219dc70b82211a9a02f457d899903d2043452640f7836232240628c85060a4634642830506e240e431c86490c6a38e42778c8d035e0532062c43f08b2323c63f81b1092208842798c89204619d433b86491c72385c72a8aef043a29041a48fd1240501ae074801918022fdc0358105027204640a381bd086213bc0629267172612f413840c5893232f41b881a901ee03f406281771976136c8eb41bd8932052c21f8fd28273300400c8bf701d201ac08281470272046608c8c94827304e422c8152827304e467484f3197e12f407e8ce4827304e40a9ccb524ce2e2a082c1c9197101ae602806b020a1264182843f0549041664982eb04863012035c06b08b22ffa035cc0500d604141748499087e388c71384310162263c0b08af1037a463a058c43f0cea3944116830f02a602c464f4105820a052c0c3c1f31c2904160a58499087e10cc1aa8675085e17a47288e390c96395c2538139125624a40c381048273126421f814b0bd20d5409c40d386de0bec806406b9962324c03580d300720ec45c34147828e32920e4d267171d0706182843f085e445c30383a3073a0ef417741bd81ea0f8c11841b18392320a0d7c03907463d4a0b3c1ad1ecd048678981af2021040621f849104ed03a60748c99003211540748cd7180200640748491024232a421f8c0106e206a4080806e8243006422b8cc301d3300400c812101d1051e9338b868243499c22a8b9524ce) (ReplayFast.packedGroup 6 0x77c1de8274853700d40f6c44d0cfe167c81a822103da39dc620427f889a09de1bb827684f313d42778c7a84ef0ba472342759f06252211fc4f509de2d92069c0d31c8d07ae5b78b7f157a2dec2798a54817b13cc27a8c7c810309740bf8ecc806b020401a924d17f100d6040803516da30bc6148bf9235e499c05f8fcb184228b41d18c1f0692110a040c32d010207ac1e290ed073a0f8c5b683a30d4e08fc5b68c31184212549138e3d1c7e28b41a192cb1855020605e81eb078a493c1ce800f16da0e8c1d79011184230344bc8081185909c69338b6c847312644e7421f89e613d470541c389e613bc6af403585a6070c01a83c5011243b41ce83e30746307c71f8c2b093630c456c825d04f100d60e182d903d612fc8d78034842b083468283b123c9070e5b68c210632070a0f5cc3115b230bc1bb923d183d017e225805e8163112c05841db823a0a820e7c03d23d9073622b81ce814f00bc05341bf889a0852017c02f23dd06ee28a83f68337126c8eb417d851a413a00fc11d003d03ae22680ea8227111c73540bd983e0cb405e81131819046612e817f1b35044e614811308ae0c041e281188227044c18c82e7075e2db2089c00f023243b406d912b07c60c7417c836f070a448c0a28645145a2b644bc8c210b62044a08ccc3115b20464617403595b230846178035185504661bb923c822705fc1a48f7481db007c60b40d986fe3eca04dd04b0d1222c2014c2070051007e06c809b003e30ea06cc0ed03b6014404d801f18d24514119844d18e603644c240ed8136007c5bc409b81da409404d8051045e2dd40358fa1228a08cc1de89a9037e2602076c0ed013608bc61b40ed80a208bc04d9025189e004410e924f146a020c922409b813603b45b7902524ce05f461940ed81364094223814b00a230d4008924f1882088427984911e59026e223814b0932030a042c23300d501de020811280c713cc6e7402185620e4c23e401f83b60144117801f1f423f2c1de83a3004208cc904914500c6026c076819b241208cc4be81eb05ae0fc48a282330082153c4858909131224d403b80f101e621644c3905b010a01f41b4808704e903b64bd8ed91865026e0f19145241208cc61a897f188a052424c854f18ae248448f807718aa030c21f80ec80c7078c1de80630136114c4c08ed9039a046204dcdc303fe026a031c3bd139236046b181ff1db2026a010c1db003e3e841de83f100a201041178b6f00c60bb408990e700422dcc4ad819b8292048e0d483710ff90086010896717b60366277811880c72dbc0ed801f00a208bc5ba806301b22dc47d083bd1f960e8c76c895a81b30b5c0f48b7103d6286a031cb6f045e014400f8b7500c612640ed8b73083649345bf92bb08a20362031c06316e5032e0bf83491d95026e4c081df2345018e19080ca803f01440ed822f003e30e4031845318ba126404d814901874a5c88d409b8082044c4c14063846a3142010c4531a8d007e0318983189205240288071045e317461c849902463144229830703d617ac31b85ad1c2e0f04010801f21b2412406181bb0b9e026a091c14900a2004422b821d146e01b624c82be80c7312418f805103b601045bb8135045e153c61c806303d6087c0cd80a1213605dc491892518d601dc636812300da31ba0cdc50103362aa210fc21f146d07ae22981eb00ad018e02881db0082018c628419b868e066a10fc369008203c48c3414188a619dc7148e1703da05020e6c4f309de369c0e68da483f70dc415e904a83370db40cd879083c7115c13f41db845e01aa065c4570195061e2778df082270b4409a410d8296111c796406f92ca499c4ed405180de014457180fda4ce2af204fd1570bd224c2037c051045e153c037809f03c603f204fc0511872499c5b7407b89de3622037c051045e01ac037807b013e0434087924d24ce2dfa087d02518d1043627980fd09320d54634926716f103f662e80e5a4ce2dd204fc09f093203949338b7281cb37240a5818706a9027e6de9267179501ee0d3822f00d601ec17680e501fa31bc144809f18d631b40ff82fe81fb495c176827703b62792072c0e518b901ee168807b01fa1154005810d03021134138410d9b96499c5e840fd9b9e499c5e9407b88a213cc75285fd04de01ec072c499055101ee6de9267043d01be028822f00d601bc03d80e5021a03f4215929702964bcc6c28d9323d208e2086c4f301fb2dbc93380fd1b0903966b983f11cfe2ed203dc05100f60bb461c407b9ae6499c5da406f80a208bc5db926718b9014603d8add01ca043c117806b00f62b84089806f00a204347d08fcb017e0ef41d18ed5159904360be8b5280a313bc2798051017e2af2028c2eb16b22d5c22a805116aa002c0d9838303520dc43d7406f845e01ac0898499223e01bc5a980bf159901be2298499085e181c117806b021a114c24c867700de2d6422a801a80df114c24c806e8227044c27781eb1422285c8a28a0483d705fc0f981eb1c41044e24c8453085e015c3038a11021b4be47d040e580f62b74117806b00f6039455e80bf15c50396087822f00d601ec570810d140e12640bf8349022607dc0f3817301ca180a089cecb07463f2c5714057893219fc21785b50be618c43258056821b043c117806b00f62b84563810d09e62b2c9268ad0821b)) (q (ReplayFast.packedGroup 6 0x33440208b53033e10ac0bd419f834e0d2424c801d05a60aa47b78df920ce11648008df482770d242a782d3003a003c0038499088e0274279813b008205ec5ac8459200214b45aa417b83e607c491b413b803a0b4c66b8459200214b4669409d888e0d2424c800f002a00747b7867f0cea393c111900b0b6a17f471c841508b20b74170911306160ffc1f486630cba3b940d4901f02ee05ec097809d0286014c09d892f03a104de169801d001e001c047849914962a9c0208a1105522ab422c9001037e2aa2036c01d001e0b4c0798c0280af09fc00e81f5043e0a6415082bd06920afc02b8d231a3a09740cf836f035239ba02bc00f003a015c596917722fa116419082b1028601b202bc34909323dbc02b9077087e04dc03642bf803a186469184f5023d0af600e8a36854b13d488f42a1803e0a6e00e8c168533003c16980f300d509fe00e8c3884ef007460142758936342a111c349093210bc805863106de3ef484a421f803a309a101c17f02e507d600e8c48836f0d440db41ed85fa192c09241b789ba06da0f5c4ef22fa355c00f8d20837f0d1c26e81be83c713cc6d64061868e0bf200ec01d0022493c03041df89da05320e2d1cb186d05f61958a8881cb11947a640e3861e0d2475f406180c2078c00e40d983063e2a05bc0b71af9018600e8011038a30245fc822109e62fec0898c0480a3042407140358022036200ec035003a2b5201ac061003a302c5fd805117f1007601a80451e7a0fbc00e84c106ba4afc1cf80db82fa041a062c4c7098606442c24061806a018410083ed2106031417b930680c300d41f692dd093e007483092ff0ace142409891dd026500d6030803515c1020e1f892fe80c3018401a80e480c300d40418061186e036c028c4f5089a0142030c061006a0bac25f91bb010630dc15481ea80c3077c17580352346020c0f68c4718be30dc0d3924f073a003c1d18061130107b60ef803518c907ae8d18fa11801077e041803503be08842798451044617f48a08c5e83bf00d461b41c9892646e2041c0351849007600e9253010506561f78045218d03f60ff8573228d036e01a8c6680a3123c12e9276803b020c028801d01fa3e7c06d40fd983a303427a8bf707de43b460d822124b9020624b8080803b020c028801d15da13d42478add15b2113456a83ef1e7a0d0c7ed401d810603f40ca83ef044a43b400781c9091e13d40d6844d24ba17dc110801c839330bc60f84490356045a0cac48f09ea06540078bf9035a11342fb814912e9065624784f505a6493c003819504ba06ac8d58e28832b123c27a91ad0cfe17f48f38d4d196103f6041805118160fbc11290ed001e31f4618898d03be07fc5c08f1318f5036e1128aee810700d460a8051006a2b8401a8083249e003c6128c672362260427a81ad089a3e22041c03518ce13d4612808324b9014602883ed045e41841bd9307018a0ec45b64051806a0142069cc15003e3092028cc1500a2309205ec31709c901e61d8922e806b02f40698459092201e416980fd15ba00d480080da806b02f457684f5006a2b6c08fc25d0461034e08f8035017a113457584f303922b9c06981051579034e05e8035089a2bac11084f303922b9c25f8ae5092206541de867f0bfa2af496983a1073a499c4a483e307462b7400780d2839302f4248842f0c62192c55e84a724ce2b7208fc1c9017a047a0e4c0bd006a113403c80ef039103f605e80fc83930cb459a8aeb15da2b6c110835704ba18440fa8ecd03ee05dc09941258bf6182407540bd892202f422c83c5006a0ddc87683e303da0cd205ec49103d600d405e81c900f204940828b7e824b31e409241eb806a01e427981248393124405e81c903d6459c60441eb806a080c933844d03d5080e01a81c9040631320e4c0bd006a087c20c84f303922dc48a28bfc843f087c01a4265826248b4099421f88a2088463c9034840731e40e440bd817a11641e2803521da0f8c84081ed8c8e385c1528538817b01e401a80bd065a46c4092c44d0cee385c6a681248393113433a8e230cee38e43248e17094e353463b4125a2263102083c131241e04ca045c203026101e601a808b003e2b5c01a808b065a041c9268078820f00d4045801f1836007c248812481b73aec25740d1893212546b740b7892a3652045c0b701a2022c1e290111579034605b8459011600d416980cf090a036c1e2901101a2041c13b84f5183903460688b78816f02dc045811f806a2af45768aeb20220884191411589e613d45b340b7806a02dc22380d1092234bc08f40d1888e052c94b832d2362447a05bc03505d6045422b80b701a2072205bc491043e02da08ac0bd05a6045414d41258552303a08ac485019d022e045845901de115c21f8035022a2b94861812516222c3c589849104420992092c5fd0be600d40a5812503fe23ac5b1411588b210fc08a82c10922047e81a82211835045622b8459092202dc69380d19a520ddc0d681151a99022e08f808b006a034411f803515ca430c56b814b0be60bec09240d184f20344242827e823f022c01a80ef023e03bc19691b103d9047e56b8aed023e2b9205bd11f18ea088414c8c3a811702dc0458485006a0f147c18275047e2b5c4a4824315b509d613c827e816f0cb48d880ef006a0a6c5758ae915ae2bb411081ff016e) (ReplayFast.packedGroup 6 0xdfc033845108a6372c03580ad1b9d01ae0358149078e09746e8406b93c2397c4f1406786fe360c03380ad0d760d0c596806b1bfe03044f8406b965a19fc2cf86751ca206047d689f7031a2792033cd8306fe31ac8be86751ca206047d689f31cbe27da014c0170a520bea003cc39000e387410781cd06fe00a4226806702d211d418182a109ea027a033c37f039a001c70e8029041e06140b0402986c21aec10780f7089a076c0a98e0103be37f2003c137013a360c0e6837f000e0b940c281db00cd001e0e6837f03f200a422380071bb100a60ae802900d5057604e815c83f3001c6ed415d85a205740a9416182c20bb40a5859903f10bb66fb84ed1bf5058633a8f8d1ca2058204fc09f05da455c2f48a1485db3e341aa82ec813f19d47288181002e3eb404f415383b6054c0a381f996ae13b45ad41cda4a60c640b48fc3071e073425081f88173043c05c82d1074212741af923f0ad211b442d43a1987231441cecc5d06cb114c09283710c0e192c8888eaf05e108f66e4823d16790bde1b2925481730ecc73c816923de1aec10680b920ca26fa13fc46b1f9107b692981ed021d08f62238fc883db30e47e18343046a2b8c0f68c5c82bb004417b40af802208aa016c02d182e043c25180af02ba0e7411a917d08ce31c411e8c390cfe300c2cf827f072228da1cec4a3015e05745b08b5b16ae45342768b2b1c46389c1c88a1104fe2be21cdc1330262041c27f80e0872309748bf40af805e0e6c0574173a59a25ea0aec15d02e608f62298c5082e730e46018c7122fa128c6c18ae318ba31b412e80410ae608f42af8e230d160f8c7138ef502e628dc0bb80f110b204cc06f828323fd06ee12e92aa82bb043c11a8ae2815f39e48f7815d03a64b3a053c4531cf900b6087837f014e128c1cd917d18e2362422686bd005a1a040a18131025e07dc0bb80ae816719cc1c880b2814f12340d380a7089a3e6c0dd8fc887370ecc0b491ef0d76083423c852b0a1d029e053917d091a11347e4439582ee050c2cc40a1801a0282027c491009d0b9600e82e4826f007409b42a5892e0a92016c44d0059061e2798186872700645cf4387801a45ba130c2d70cad057610682608117057404540af89da02ba00dc49100350ae622682b880530b4c01480f286ff00641bdcc17003a304a1bbc01d18690dd6249848f1add08e61ba849504710dd64f6849713910746319863d03a10dae27a8aae86af13bc55540f58b7203d21a9c4ef1b550d46227867e869f13cc63741af835e2ee21a5d179091a125c673434589ea37820c2c18524e10cfe1b58fdf007a03c41ca8068867b0114486433589ea2e0217dc48d05f50cbe2258ec4865b1214039432b892e4aba194c4ef13e50c962798b58864727fc1838db280530ecc0b486c500524552190c3ad1cc50c7e1f789a3216d02360cc914f01190c7616692a11d150c5e62b8119892e04620e3c44b038d0c2e24883711c76013a184c04307de0df41ae833a8603045c5c0427b892209ea17fc3071f423f2c1de83a31dad0bf627a84f31b41081e75e908e8147028c8ad416f840e05ba17dc181096d0be634290411fdd0bde115806a85db05fc55842e9890e124c5de42538302094c1374137826e35ea172c1371bc10a861508dfa809f112c02742df84ce0a0c04640a1814245820ddc1bb1c0613b470342a193ee1964700429f891e124c621429d860a0c1c4f34275891e124c659422389ea31c20e8c30505be47e20d5c36724a9040e081864682f30c1c111416788aa040a042c45508fd006600c8c0e80e70c1c179405f9a9a43fc0b3401982f202140e88c1705422b5c00c805f17ed0066225801907420ef403986cf04b618e42b78fcf04e905e604281d1182e2b5c2498c1d09ea0a7a02fc1ab0a9e0dc42498fa1077a01cc0bc84bb1f4a017c14e83450c7216a48ba4019865a0fc400c408583a2305c15082e5065a0212172cc1112ee09ce225827283a3305460b81d117ee011483883ef183a2b5c12e82e5074107465fb8043182e0b5c09a81d085cf0fbc1e683a083a3305c97d82e703a2305c1f7804305ce112c27a839f07460df485d833a83a30fbc4d983070926112c1d0839f077a0e8c0e842e785423042172c3bd00e50b0681d8d1110b10afe771916481eb389c32480f485430a8460b81b516d50a8660a82a124ce305a150cb8305420a6c5d042a1981a0a8415f890d008a010c46c8aee857f0afc15081a9045e112c24982c109de0b94696867f0b3e419c648827f14c90b9615081a90896045a160d2671a410afe150822f08962ea415ec1a9022d0a865cd926719fd0a6e1f790e68533150c29a416786f2059a13fc36101e23c2c1ca82e484970dbc85b413d8612054409e90388447133421741f5893a010c1be835b067906b61bc81ad0b01074676b900c800300047d8419f803a31ba09dc4f513ed04de003829a81ff2c2406e400784fe001c24c821f029211340614007865a001c09b40f5a1020ddc0d580ff01e904de00e8982813b001c047c01d18b9001e003925700db0074087405785a61164800400784fe00740fa821f001e0b4c02b808f000e01b409b813b18d20b4c00e800f000e1264223809d09ea092c0bd804116b5027608f809c8277292c5538aaf0082111c02d8a10826f0b4c00e800f000e023c24c81370276)))) (q (q (q (ReplayFast.packedGroup 6 0x33c215842d05d6015c73c91ef041a018418d845b02c20594059832480c3006c16a811880af03ac00d849f05aa0304968401b81d60494057807b041a47bc73c801b085610b411181431ae60c6c04e805702a60874595828700c1054e0e9819d23ba0b24858816a824b061403d40af80f603ac215842d044635ea03dc01b01d6004403d842b085a13bc0bd81b9015e335200dc125003647bc0a181531cf2064c0758185039a078a072c1f101c907368f78143085610b41118d87039a36120f1cd7b1bb63764182809a830b03ac215842d0002088c6b2412580360bac0c2401b80360004075835300f613bc6ee8df7060a04941b89292803703ac968815300f610b42778ddd003605c41b886050c8e0d0c8918cd507c60b020e6c30504d1054e0e6815301d6078c0fe842b085a088e0d48f9a83fb36146bd92c91501078e0e691ef028639e40bb800111f235920e6c15301d613bc8128df682a70bac0a98185811e0d3c075415381d601ec075800105d6054c27783571bba0d240b8d24b0249054e0f1808f06a503ae0a98171089a03ac1718185092600746534185889a03ac24981cd03fa054c0b8908320c20e8c1de8184839b054c0b8844d01d60b8c24981cc83fb054c0b8844d01d60b8c00e81fd0926329a0fec44d01d6124c0a9817125f6420c1de849f05ae02241718af31c0a32c2075c15302e20b8c97d801d03fa03ac0a9817121060ef417192fb04463e5c6558fc915f508ae84183bd07da127c7f590c906b6096c19c836f07120bd42cd84c68447054c0b882e325f600040e68fc915e903ae0a9817105c64bec00e80eb03fb027c65340eb82a605c483082d7093e022484183bd07464bec0008677085e18dc31882f506de0ce41a182e10cfe167c33b8e1701d62c947028d6c83f301c405f8c0082e311340b841ed8526419a014c151005107861d88f8683bf0d247e8924883b7411c21340c987620834288922f0192152a0e6c0011949067e00e8bfe831b0074627417182e2124c0c64197824a181c3258296831b3a440b8c153003a05c461a4185a45230ea0b8c15304f630da0b4c2d707623c4c73c91ef041a488c288856108e6033a057c2d3015d05968f7820d0afe48c4005416182620e54099415d802600ca030cd8700c22caa0a9c44d02a6124c61c41538cfe167c2fe80eb1871051e63a898b050231da08ec2db15b503d60c4812e81b335f44e481fd165102f67ff838b213900b60168e52817328bc61d8d37187902ce16a849f019e11cc28681bd23b9029e0af808b1d123a2c97e8106811f0f248cf406f889a00be2498e90802f124c003c1a902810006933800701da001c017800125a2029c008807b051208b404e806f085613bc1948ddd1bee37f412f85f91f9e005c0dc406f814e00040178011085601ec11a80b8802313bc6e64001800203b40034001817a000416880110165000608780bd24a602f418c8457011600bc03785490902050c61c8001033e23ac2fc8c03011e03d457140b38456300a037c06f000e02cc60140bd814e3142037c06f014e02f462780d9023a330a06cc099014e35cc6e58b3d089a2952037c2d1000e029c0a3849101b2126c02b8197011235cc11e8dc9035211c403790d5198503660a382d10922029c06c809d02a6113461c86772226385c57180110456265c12f8cd082a7029c0a380d9092211547e18235071e35440a1814b05722caa06ccd73152e03646e5414b889a3a420a3c007014e2a846bd8dbd051203646ed413784c63de40c591028253167c2fe80ea823b03c4080c03b06ce49b2053c007003e305c00380a7180604041ce8c38820301041f981008233127c060c089021d029e003801f06fe00bc05381b9000e300c00f837f005e029c00f837f085a114c27780c1024a01ea060c6070c963f840598ddc805f0304017410d88a6444a053c0a7021d02ce1ac918a814f001c00f837f18060bac05980a716560d945a340b3816603a60098224814f001c00f837f014e0bdc22991bb1f91029e6bd8491014d00be1d9802f245d03061d9816923de08347e340b9885a05ec0dc40ad85e2181c092409f9f922bda035ce231c4e05c461b4007a4ce001a033c4f509de367a01ac44708a6314a016ce67203100a604b825125ad001e003802903da02e2014cc39021e0dfc003806b005a00a200dc455003500b603592db0486260a014c11f056e2aba00bc4590069001e003811d005a31aa003cc39089a0dfc01480670052001c1bf8181013e005c8be917702d202b435d4017802e03041148b52818309bc2f9848d03020302056c3030686052c25a409f8302076c0a3917d22ee05a435d8303068612d2014c09f064e05a4003905d00520dfc7008dfd02322aa204fc02900d60dfc12189f0805301ac003837f091a19d4345809f064e19cc0b48343045200a204fc18100d609bc2f98fad091a05944fb406ba2fa02b45964007987211341bf8d83000e019c04f83b302d21aec18183430446060433a867f24863944335859f0ae201ac6fd818d1bb1027e0c0917d0cea394404f80c1821a04a40f08252813f37ec72f8df680d7052c094846903ee14ec28740679bea0a9470040079872001c1bf806700d6114c6e58dd11cbe0aca035cc6b00ce0c9c0b4917d0ce60d0c6c1837f05a219d43458029001a08ac0744067800e) (ReplayFast.packedGroup 6 0x17f40098c0504be25d2009c057000601e4008827900ba01ac217801300c600ec042897b00c2070202ec0570022000c031805d00960fbc037808580ae000c03c801d0022019c61b8c3b02e630d2031c057000601e4008806300d6031c02b801d1c620bca031c00300260104031805700f20044038c2791d21018e02b800300f200740088067145e10bc3188c3b186a25ec187806102f2425461b40038002000c0088057042a36ec33f81291865000e02b82d7042a0044001806b00c600d405780730109018e0358011018e018a035c19f00ad018e02b832d12e9018602b801100ce0cb44bd402f9cf2078403d819101f5000e008805705ae0854009802f011603c47458061015e00d4038801d010a01cc62d8c5900d6000a030c0f1008210c4052909b00d23a541c68216805f015c16b8013042a022c00e8011005e00d40578061010a018c61a8c5b00d63162042c011131a25ec4c5806b84ba025a031c001002219fc2cf842f0c62018c18382bf201a0b741b783a30686031478a8397099205dc0c58109012206840a0806b069228ba031c06305ba0c1c49a8987131a0e444bd4063a3660f0c61b8c6707223182030c37d0d1d00be02b8013042a0044017827900ae007421786310c960184196818d186a077c5194061930224d40ef897a805f0104045801d093a0fbc173839f06fa0cec1c7838d010a05640538209016a0b3c08480de8027015c00e8001002600bc2298c44805f004c008800106ea004c04a80010022015c009802f00f2027c00e8b251ace35840d689c4805f004c02b8011000200bc0308237092e018c660409f9b763f2204bc2211e5a3dfc76640618026018404ac00115b9018600080130022015c10a8dbb1f9200be009802b800230ca009c44d0026015c00e8011005601e401780c7012a018404f4095805e00ac00984930022015c03c80c71f9201cc4a5402f80ae004c00e8ca70022004c13a8057005601e40088067002619fc33b85af0bfa18dc6558af3027a2642015c057042a004c008802b018e00ba030c4971999014e19681c080570044033801300ae007465380570056004413a403585ae0222015c073132100a600e82d7012d006e27784f51bad004e00d805705ae03cc02b801d0025006e02b802b00f2006c00e80348037004402b80630056007400080c10036126401480b3047e2cfc4aa80e3141d00a624c8011016608fc33f842f0bfa18c489490951426097c498401b803a006c8e98b35047201840be8029016d006e033801d00a6025400d40c180ae00740088df3018203240678b350472125c0ed8de8819f0a741798056819329fc06c8d7d0b5e0742015c057003a0b5c0158097802603ca029c91d00ce2c9c53e892d1af2271c1a480971c9e19fc21783e507ce16d43188f7500a6425413e830d1df903066b88dc700b62cea059c17b1f91006e0338951003624ea04ac307054e10bc1b98631212a2832015c05700c6015c10a844d002246c402b8095016600ac02b801d085e052c3258b27066229f2059c37100ae004415380b309de13d450140b384f6015a057c08901dd025602b801d002246c46f980af012a3a446b840af9d22272204ace91057e0de4594407b841a041c0f04063803a03a2030c29d060a125419140578022015c8be842b085a088c8cd405d85960b24104818f0259015e61c811f002231c2025c0f1007a47ec42c402d8412063c099401b86e63932008c0eb002200b400d92fb003a10ac21684ef009635dc0bd8b42809713bc215842d045630fa023c6310c96077a016c3b1228a39e48f7820d02d2078491780bb052203ec02e802704c1006e00882d700360ec47899011228a39e48f7820d02d203240f0922f244614442b18531052203ec0f4810b080a06cc15a401b81d613bc2798011003a006c0c38241032e367200dc01101d6006c015c4ef003a315a00dc01105ae00ac24d8089000203ac277801b008e43ec0a18057032e379403d802d009627aa02bc4ef187d011e2778061032e379409481d08057004407584ef003a315c0158001002203ac277801b05ae015c097817700c6011c0cb8de500f60c144f58f43009707a45a640479b02365c6c88047009607a459840638056000400880eb09de006c16b845500c6065c03d89eb03d207e45a6407b85fe3002031c42d1b02365c023834703d22cc40818e3680af13bc16b814300ae057c0f48063032e37940168b4c80c736041778b3080af13bc02b8047032e3002023cd811b2e27341b883471e9d00ae000801101d613bc00d801d00562a6c6e98dc31aee06a40f6402b8002004407584ef003600ac098812f0a2e075c0308197008e0c0c18280851bc901862778063256a05b2023c197035237ac21d8aa48057000400880eb09de006c0a180610056011c1198056808f13bc03d816c805703ac00880010036050c1b6802b1f963e841d183bd00c602540cb8b4c805700741c1804704c2004c015802502ae13a41cc407b832e06a46f58aa5036e3792030c1430002004407584ef0036022c0af815900ae0184099820901f609ac1d18063032e318a031cd8125822a1a030ce971fed015e7d082ff077a273409189ea803700746d18d6b032e3692008c01b01d610ac216805700220834030806306360584107832480234b44116801080af006c24f80eb05aa)) (q (ReplayFast.packedGroup 6 0x4cc0ac840c801b438c0c9800c812b151488240719f5e38ea024c15b19e900be20c800e8057000c5bd400f80561134024802f017a003a017c44d0006003c01782e9000601c412c8fc9157a08745b94071800600745b9402f8092003c001807105d2004401f8003012a3f24017895b04522af204ad2dd012901c6007804900060ba404b8003013a19dc31b807116e1025e0018097013b13bc04a902f178d025e0018fc9012e2b1418f8abe812f025c5b84071807e0d848f990f1060601c412582f0812f0c7c1b080a50ad90126015844d00ee004404b80490006444c55e4097803a13bc0cb8c56809301fc024808585ae07a2012c1cb004a234a02ec30506e202b2024c07f0006012402e809321f6064c24d803124d20934683821308de0a3c262405d803a000c04b8b730006126402e895b00e62dc202ec003093213bc02e8bef010a2f1a02ec4ef140201744ec4097803a029a024c07f0092000c87d8143012a0532024c01d00fe000c04a809d12b601245f88bd51f262f22024c4990006025433f85fd003a19ec35f895b0092097408b8ecd0aba068c0d2817716e604cc8498097042609b41468283051e039c43e8b7b1f2615cc5e3409d8006025424c8b8104ba3b340bb8133025e424c93481ab02d5025627784f517e501fe226800e8063126c860400d82be0284006803080e30cdc05b406b888e114c5e740538926014a02ec34702e1015e0f48ae28077035404840138076062405182ce801f004c0078057003a027402e831b045a466a02ec09d003a13cc0018071003a13d4279842d1c0e11640bd91a707022d6a02bc02b001e01ac008800300ae0172035c0130022003c216800302f62dcc0cb8c0104662b22018c15f238a00c412780cc8087057c010400f8056004c007804300fe000c035848d012a132c5c682d908c2462a04ac06b093201de0018b7480d701ac009807f00ee3f240018abc8087004c0018043172e2e2c24b809504523f2455f409580fe0d94600404380fe004c0018077012a0cf40218b76812b01fc001809516e6000c0868b74812b000c5638365159101fe009807f001f0274007822504ed01fe0018b71012a000c00d807f16ee124c001819716ea420c17183bd1f2e2e3a03fc013012a006c871817700fe000c0cb8b750452420c1718175157d0256001811f170101fe00180171799010e14d807e8027025400984ef00062ddc20c8b7c8027018c021809f0026000c03c80af016a132c05c8bb9035e3f2456540b986be02de1dc8ef0816b02bc021800325f62dda059d113158d010e04f8043015d01fe02280b48087000c5b7800300262dc4021807f016602dc1a58fc8816f000c0098b71008601fc059804504fe02d61f7839b0a46483428580e08167281456981bb159d01fe1af923f067a01fc1818abf171605dc7a14043808624345c08a1b03762dea057c02b0026000c5b880a780062dcc1b28b74813f0254001841916ed025e10d814f21b10256009807880f72ee420c8bb280f3000c5b84071845a2f92031c01d0021004e0098003003600745bb401b80062dca009c01b0026004403182ff00d7000c5b440638026017600183348027006c009801100ba00aa030c00300ad0176001807309322dd402bc2e316d1004e001801300ae258c4b9816312cd015e00980030056015c24b849917b9015e03980108057000c5b740138026006e001895a8027006c008802b092e004c0018b968057006c00880030055014e0d48e2480570afc0a0836f005e0cb40d3868f00862afa00dc0031442000c4b180110006006c0098b86803700ac5de801b170d00be029842e80573af496a401b808a12740bc401196ee000e226801100ae00ac000801b1b76000a015c07b005d000e000801b0056000c02b805d012a08cc5fe405d800200440318fc9186500ae00d802b000200441ba402b800608a400d800100563f2456e402b8056006e02e801100c2004402b805d00f6000c16b81e90036029c748801a80bb015c008802f04f2017400d4031825e422c78f8030803701c4035801b00ae004403d91b100f101ee016820d015e024c2c340798022019c001805705ae01ac0f4801b186e3e9c56d406b80d601c61bb805680d7000c02b806b04662fea035c01100ae00bc00d81c500d500be16b83b1041a47bc78981e1005e02ec15d80d680d7006c0088067085e30dc3258adb02aa28ba00dc057002201c400d802d00f201aa00dc0710006015c114801d0022027c00d807b23a2015c00e8fc915bd01ee02b801d186a01c602b801100f600b405e80790b0e02bc04b834b00e102be1d8820d0a25025e0088057005a01e45fd407b8006015c1148011013e025c03d80a7885a029a03dc097015e01ea02ec05d1d2102be02b849d032a00442c48230813f3c4c1f7802e812f01ec24e8057032a2fea03dc0030452025c008805700f6387404f80a782f608fa04fcfc91f162b9c0c18a06812f015c03d80030452004403380111c3a19fc33b842f0bfa18c456d811d02ce02e2001c44d000502161a390870c5618b431b864907823efc199407987de012a031c0d1046e358a030ce1d239602f40e4400380060176008829e80271214347903106de0d0c7a740038002015c00180790022004c6dd867f0bfa312c619825f12f9004e02b800300f2004413c867f00ba) (ReplayFast.packedGroup 6 0xa5482d838501220aac16f402181e200f40148021015201a2010c1cf004202fc01280bf005a0a148ff402d81e200f400582c3058e0da40cc4025852a0da40284021805203c40108025025d00860018c25007a00a405f8023076200740788177005a0f8c054802080a30a148c882668047008c0e740279c4e48cc60f4023804603c413540239f961b14145804b07c605dc8aa81cb003a03c401e80090046009c034836920f20b1c0cc800323de3094010c06906862b64028864d0b3e008486f8067016102161da86c480ff0444004826a807f03c401e806903aa40ea009c03f0025004601f801080f700fc07e4079807e0d4203bc03f1e6101d601f8fa680e700fc1014071807e05ea037c03f028101b601f82a880d700fc0614063807e447a030c03f20bd017e01f8f3880bb00fc33f4059807e3992028c03f0665012653381811b7100de01f8072801300240f4400b82220372004c00900060162004d0bf000b002c16280510092011c0028245049241fc00482d705aa0ff497e8b768013011c16b8009006d001600284330a6900de01b8c02800b0014956404988660174024853480bb095412b838680a3018422882d7182e007c2798c71005e30e2005c03f00be0b5c028805d165a0b4c62885770015017e028805d00c20b5c1698c5115c6017c638406185ae31ba02ec2d701d90146028800900c2089c97480f100b9018616b82d3086601d202ec2d716ed014616b8c02809b00fc22983dc809309241238386805b00b402540478006007c1bf403f892200fc001829f045e007c2498cfc8087062c871403f8926307a01dcbe7000236ba017c4970cfe088412e859f0c22046c321402b843e308a010cf291a65006e220844b1a95004e0bf8f6c8023011c217400f807e03c41f792be801b010409a400b88a619dc79686371c2e050c7888ffb03420c0c7254007803e000c00083928007018c00880070016000c1738b68800f003c03f8007012e0b0c005803f017a0b5400180890086008424f919d025600348a880e901f10036001807f001e002c05e8007012e0b54044849f058e467404f802102562ddc161803f001a02948ad400d87de0142003c00300262eec00180131772004c00384850016000c0068b86800f004c003844d00fe006c00e821d063619dc70b811c8037004c0018bb90036004c003800305fa2ee40158013186a002c0018f97077a42e45c3402b8006004c03d800e8027018c003800b05aa004c24f845b10b5006e030800a80270044009800b000e1134001802b001a121400d8fc9157900ae009800b000e113403f80bd06963a4400dc17b0229004e009800316f1004e03f821d00062ddc005800700fe0b54007832108b6080400981e90016001c03f80bd0036051c1108112803705340a8897c8027000c5fa4007801601fc00980f70026000c0038bbb1772000c005807f017a003c5de8bb506424b7400d8bb317822b0c18284f50949001e001802f17be00bc001800b00fe02f4009800703622f845e68bc5135e4b9c56540078006002c03f80bd05d240bc0158007179900be001800b00fe113496e802f057a2fb2017c00b00fe4b742268013057a002c03f800f0642012405e800317e22f545e48305009a026c56981430141006e00581b100fd004e036807f00160574005807f037a002c03f800300262eec0d48bcf017a0ba45f684f50281004e0018b6f001601fc0de800316ee000c007800b00fe02f404a801312b605441848003001601fc05e8b89172238c404d401386420814105801b0312004c052840a803700fc09c83611cc647cc283837d0146040405283f900763c1a006c4892181002e03b800d00fe00bc02e82d308ae002c87d81430036000c00e806f17cd0176036802f801e003403f8003013200bc02e83b7007100be017800d00fe064c87d800f00ba00c4237819a80bb000c006802f00fe064c87190fb0286026402e806b176a01be12e8e1480d713d4001801716dd01765ea8bc9178207ec4b9402f8006003c03f800d224200bc0158099236202b45e6800300de0dc42e88bba805f000c02e806b001e01fc0069121013200bc27a807101662ed2038c00300f208ec00b8bba80bb003c001807f001a43ec04982050416064c0428d07058e07640098eb10686000c007807f001a448404c91b1005e13d45bc8b710d922dca017c003015e2f02015c4f517cd003603b802b00c6003200dc01d00062ee2006c05d005e023c00d807100ba00bc001809d1772114c0078d05000602b47c9911312d20034565409d805e114c7eb8078811f000c5b98003013a023c18a409d832e000c04e8bbe80bb01b40018b7b000600bc03580a7178a2f345ef805d1771029e01780710006029c5d98bb5253e2eea053c003014e02140cb8bc3179e06fc56340a78916000c035819712ca2f0c5e78347014d02be001806b17922f5402e8bec80e3018c015802f000601c45e680af069a043c0078003015a071c4b48043062a0a8a057c003144902b60018bc480e300bc038801a814f03941034071814e000c0388b70814f000c50d402f805e0042038c34706e212ec03882a2811f023c00740a3855e14d204fc4551d5a0a6204ac133012a099204ec44d001e11542a1919f0a6a0ef410c8021028604fc2fd8e170c0e3e946b081dd1ae9025e682818901ea))) (q (q (ReplayFast.packedGroup 5 0x6400a803105c63094138827318410066229802f003100c660680131c26180c7288b6d005a498c61684191e2630841f780551849004e12e8c3103e60974001801d00de278c2938bd51a32002c0a48013153d00966128c15004a313c5ba8c6708a6002c0108a34805f05240354029805224e2016cb6d001628b2014c00b12c1009e278802e804b008c069400580060012011c0031849008627a8080802310ac038400fa4c630b2003c047000e0b8c6134007984a001c00892ff001e30b4277827b00162eba008c00b07e22eba003cb6d002230940038ad9184e003c7d08031228a0ef421f8c2d09de01da003c021002230940038c21001e0d240118fef0c8a16c471c8e2b1aaa00940e389ba804b010403290e3008604dc0bb810901fd008e7e58031228a0e8c21f802d185900860088c25001e001c2a78a6914de3e8401883bd087e07bc2778077006e2b641198938802328b4612800f181a004400380231a7e00840f5804e8047003c24d8fa1006a020c1de81c3065d00460038011185a00845d591451a7d0046007800709de07fc0278010804300e41d1830b001d00468b8805902fe34c2007c21f1a92003c67880071a760b8c1f88031184a34cc21f802114d6004497f8c2c802313bc00840219f960fc4003802125fe0eea007c0071a7635241718fcb184a0e8c699800f019629ac0058bac801f07fc5d681051859001e003800f0002007c5b54007984e0074933800716d9003e00792670037000c5b6400f85ee043a005c1cf0036008400582c3058e0664011826309360cfc84f82c50586008400782110109006e010800b05860b1c0cc8363028a3ffa005c01b001e0084078803d00160a14133804704b605dc95f83e321de158c1f98c25004a0d0c034803f072e130c0cc40259c8a34d2011c00f07ea012a00dc0f10046002414a82df04b6006c0fb81770052007c09380270bd9008e00780210012006c75a81f7043a05dc078803d004a008c03f83a3020202941da80690a0e0d0c1b4838d071e120c019801f1d96014461240338032304a014c00f0042305a011c02300650096007801b051603c401e804b07ea00cc03e835d00d1006e004802101e24bf40128e8b06220b34164819902de099c0fa801a804b0024010800f01e200a418980f1007a49b2011c08706810086001800f184d006e00783f510b1003e078803d00360b8c1f7800f10b2037c11982ad05bd006e00e80f1007a008c1d183af0762008411980a511a601a40bb8343004a04241b48029000630940c48c2d0116006c01680519a82350c17c8d3a805b13bc02f4029863a0232012c03d01e2008405280690466) (ReplayFast.packedGroup 4 0x36006801b0001003600382e300020fbc02282d70016004c24e839f01b6038495f80df001a042416f4013832a001e000800317f1000600e800117fe00045fc800117f6001c0f981f100a5001e000801717f5000600e800116e600041bd9267000e0004005801d14663114007864d0c66077c627848907de0804789831718b5001e1bb8001800e303c009845300d60524003800105ae25ec0068aa28027307c003c007181a2db4016800f0c9a18cc0099267184207440ef8c29184a11541008c3108960082009d1af00f230ba007c5f30b3e49840f38072800f06a4000c0070026000400a897a8003001c2298001001d004e03781f303e2386c709400f96d62dbc00f83008003001c0238001001e09e4037400f803a3c4c1f781210049000616b800d000e114c0008f1320220f8c1f783bd15b6018461b4001800e0b5c006804706fe0004005845300ce018c026822118862b6c6198a2f187e30ec620807b006a30f403a849d186d001e00a837f183e001c01489612042180c7289263185a10647899145136a0f8c1f78013236a3092003cb6d0016003c1718007228a30940248c2d14f648ea007c00b1862097470986031ca2006461283ef145a3c4c00740199862097470986031ca20b5c0068ad901560f8c7898c2d24c600b200ac019183e)) (q (ReplayFast.packedGroup 3 0x27d40048aac8017000c000801900260034003801700b601b47034005800600041a74003802a0034003802f0032001c00980150002000c09d89f7132e01744b4859f00160cac4a14003801a0004003801300060014008805b00ad004600c800118e1000e00180070026005400680010032006c319805d03d613d41b5817f03ca01ac008803b2012050c8b19177056208a418190950689006e00a80130002003c51b4019808e003200bc00115c500561bf80038002000c6134013800230e2003c44d043e001a006c001184d001e2258c5100030004001802b0002000c5b68007005a00340118121036a30b461084ef009d) (ReplayFast.packedGroup 0 0x5002a001c00680130002000c005805d00d6003c0a48011004e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27043 : (runProg 6 (evenMask 217) (s27043,get4 s27043 0) p27043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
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
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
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
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 10] [15] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 10] [63] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h25 h50 h55 h66 h75 h83 h85 h89 h104 h110 h114 h119 h121 h127
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u25 (R u9 (R u1 Z414 1) 9) 25)
  have u11 := (R u25 (R u9 (R u1 Z420 1) 9) 25)
  have u13 := (R u25 (R u9 (R u1 Z423 1) 9) 25)
  have u41 := (R u25 (R u9 (R u1 Z426 1) 9) 25)
  have u32 := Z1625
  have u96 := Z1626
  have u40 := (R u104 Z2030 104)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u104 Z2474 104) 112)
  have u108 := (R u112 (R u104 Z2481 104) 112)
  have u128 := (R u112 (R u104 Z2484 104) 112)
  have u80 := (R u112 (R u104 Z2485 104) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s27043 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z4566,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1333 u10 10),Z6875,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2350 48),(R (R (R Z7299 u11 11) u13 13) u75 75),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3515,(R Z7826 u41 41),Z3515,Z3515⟩⟩,⟨⟨Z335,Z5163,Z335,Z335⟩,⟨(R u32 Z1535 32),(R (R Z6975 u41 41) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2678 u114 114),(R (R Z7399 u13 13) u85 85),(R Z2678 u114 114),(R Z2678 u114 114)⟩,Z3793⟩,⟨⟨(R (R Z745 u11 11) u13 13),Z5858,(R (R Z745 u11 11) u13 13),(R (R Z745 u11 11) u13 13)⟩,⟨Z1817,(R Z7082 u83 83),Z1817,Z1817⟩,⟨(R Z2971 u50 50),(R Z7510 u85 85),(R Z2971 u50 50),(R Z2971 u50 50)⟩,Z4050⟩,⟨⟨Z1102,(R (R Z6771 u11 11) u75 75),Z1102,Z1102⟩,⟨Z2016,(R (R (R Z7187 u10 10) u11 11) u75 75),Z2016,Z2016⟩,⟨Z3191,(R Z7664 u85 85),Z3191,Z3191⟩,Z4306⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4630,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u25 Z1375 25),(R (R Z6905 u10 10) u85 85),(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R u48 Z2409 48),(R (R (R Z7322 u11 11) u75 75) u83 83),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3617⟩,⟨⟨Z380,Z5286,Z380,Z380⟩,⟨(R u32 Z1578 32),(R Z7009 u41 41),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R (R Z2731 u85 85) u119 119),(R (R Z7421 u13 13) u83 83),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,Z3831⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R Z6259 u11 11) u75 75),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1854,(R Z7104 u83 83),Z1854,Z1854⟩,⟨Z3015,(R Z7549 u41 41),Z3015,Z3015⟩,Z4110⟩,⟨⟨Z1148,(R Z6793 u83 83),Z1148,Z1148⟩,⟨(R (R Z2135 u73 73) u121 121),(R (R Z7208 u10 10) u41 41),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3331,(R Z7687 u85 85),Z3331,Z3331⟩,(R Z4366 u127 127)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4726 u127 127),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1430 32),(R Z6932 u13 13),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u55 (R u49 Z2576 49) 55),(R (R (R Z7341 u11 11) u75 75) u85 85),(R u55 (R u49 Z2576 49) 55),(R u55 (R u49 Z2576 49) 55)⟩,Z3658⟩,⟨⟨(R (R Z586 u10 10) u11 11),(R Z5362 u127 127),(R (R Z586 u10 10) u11 11),(R (R Z586 u10 10) u11 11)⟩,⟨(R u32 Z1642 32),(R (R Z7040 u10 10) u83 83),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2780,(R Z7452 u13 13),Z2780,Z2780⟩,Z3873⟩,⟨⟨(R (R Z962 u3 3) u17 17),Z6723,(R (R Z962 u3 3) u17 17),(R (R Z962 u3 3) u17 17)⟩,⟨Z1923,Z7140,Z1923,Z1923⟩,⟨Z3078,(R Z7591 u83 83),Z3078,Z3078⟩,Z4178⟩,⟨⟨(R u32 Z1215 32),(R Z6816 u83 83),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2212 u11 11) u41 41),(R (R Z7237 u10 10) u85 85),(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,⟨Z3395,Z7771,Z3395,Z3395⟩,Z4426⟩⟩,⟨⟨⟨Z287,Z4971,Z287,Z287⟩,⟨Z1502,Z6954,Z1502,Z1502⟩,⟨Z2646,(R (R Z7372 u11 11) u75 75),Z2646,Z2646⟩,Z3739⟩,⟨⟨(R Z669 u73 73),Z5570,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z7060 u11 11) u75 75),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u104 Z2878 104),(R Z7478 u13 13),(R u104 Z2878 104),(R u104 Z2878 104)⟩,Z3986⟩,⟨⟨Z1034,(R (R Z6751 u10 10) u83 83),Z1034,Z1034⟩,⟨Z1957,Z7166,Z1957,Z1957⟩,⟨Z3139,(R Z7643 u85 85),Z3139,Z3139⟩,Z4246⟩,⟨⟨(R u25 Z1255 25),Z6853,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R u48 Z2261 48),(R (R Z7273 u10 10) u41 41),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3463,(R Z7802 u41 41),Z3463,Z3463⟩,Z4490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4582,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1350,Z6887,Z1350,Z1350⟩,⟨(R u48 Z2360 48),(R (R (R Z7305 u11 11) u13 13) u75 75),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3524,Z7835,Z3524,Z3524⟩⟩,⟨⟨Z346,Z5172,Z346,Z346⟩,⟨(R u96 Z1549 96),(R Z6981 u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u49 Z2686 49),(R Z7405 u13 13),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3800⟩,⟨⟨Z764,(R (R Z5965 u11 11) u75 75),Z764,Z764⟩,⟨Z1828,(R Z7088 u41 41),Z1828,Z1828⟩,⟨Z2991,Z7525,Z2991,Z2991⟩,Z4066⟩,⟨⟨Z1133,(R (R Z6776 u11 11) u75 75),Z1133,Z1133⟩,⟨(R u112 (R u104 Z2064 104) 112),(R (R Z7192 u10 10) u13 13),(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R (R Z3210 u110 110) u128 128),(R (R Z7670 u41 41) u85 85),(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩,Z4322⟩⟩,⟨⟨⟨Z176,(R Z4646 u127 127),Z176,Z176⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z6914 u10 10),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u48 (R Z2471 u40 40) 48),(R (R (R Z7326 u11 11) u75 75) u83 83),(R u48 (R Z2471 u40 40) 48),(R u48 (R Z2471 u40 40) 48)⟩,Z3632⟩,⟨⟨(R u104 Z392 104),Z5299,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u96 Z1599 96),(R Z7017 u41 41),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2744,(R (R (R Z7427 u13 13) u41 41) u85 85),Z2744,Z2744⟩,Z3852⟩,⟨⟨(R (R Z909 u2 2) u50 50),(R Z6313 u13 13),(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨(R u104 Z1863 104),(R Z7110 u85 85),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z3021,Z7556,Z3021,Z3021⟩,Z4126⟩,⟨⟨(R u55 Z1161 55),Z6798,(R u55 Z1161 55),(R u55 Z1161 55)⟩,⟨(R (R Z2159 u10 10) u41 41),(R Z7214 u10 10),(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,⟨Z3339,Z7747,Z3339,Z3339⟩,Z4382⟩⟩,⟨⟨⟨Z247,Z4743,Z247,Z247⟩,⟨(R u96 Z1445 96),(R Z6937 u13 13),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u55 (R u49 Z2586 49) 55),(R (R (R Z7355 u11 11) u41 41) u75 75),(R u55 (R u49 Z2586 49) 55),(R u55 (R u49 Z2586 49) 55)⟩,Z3665⟩,⟨⟨Z605,(R Z5396 u127 127),Z605,Z605⟩,⟨(R u96 Z1648 96),(R Z7045 u10 10),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2785 u114 114),(R Z7458 u13 13),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3878⟩,⟨⟨Z992,(R (R Z6732 u11 11) u75 75),Z992,Z992⟩,⟨Z1931,Z7146,Z1931,Z1931⟩,⟨(R (R Z3101 u108 108) u128 128),(R (R Z7598 u41 41) u83 83),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩,Z4194⟩,⟨⟨(R u32 Z1221 32),(R Z6821 u85 85),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2237 u75 75) u108 108) u111 111),(R Z7256 u10 10),(R (R (R Z2237 u75 75) u108 108) u111 111),(R (R (R Z2237 u75 75) u108 108) u111 111)⟩,⟨Z3433,(R Z7776 u41 41),Z3433,Z3433⟩,Z4442⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z5072 u127 127),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z6961 u83 83),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R Z2652 u50 50),(R (R (R Z7377 u11 11) u41 41) u75 75),(R Z2652 u50 50),(R Z2652 u50 50)⟩,Z3759⟩,⟨⟨(R (R Z693 u10 10) u13 13),(R Z5583 u127 127),(R (R Z693 u10 10) u13 13),(R (R Z693 u10 10) u13 13)⟩,⟨(R (R Z1763 u66 66) u114 114),(R (R Z7065 u11 11) u75 75),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R (R Z2888 u119 119) u128 128),(R Z7486 u13 13),(R (R Z2888 u119 119) u128 128),(R (R Z2888 u119 119) u128 128)⟩,Z4002⟩,⟨⟨(R Z1039 u83 83),(R (R Z6757 u10 10) u41 41),(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨(R u104 Z1966 104),(R (R (R (R Z7173 u10 10) u11 11) u13 13) u75 75),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R Z3153 u121 121) u127 127),(R Z7647 u85 85),(R (R Z3153 u121 121) u127 127),(R (R Z3153 u121 121) u127 127)⟩,Z4260⟩,⟨⟨(R u25 Z1261 25),Z6858,(R u25 Z1261 25),(R u25 Z1261 25)⟩,⟨(R (R Z2318 u13 13) u41 41),(R Z7280 u10 10),(R (R Z2318 u13 13) u41 41),(R (R Z2318 u13 13) u41 41)⟩,⟨Z3488,Z7807,Z3488,Z3488⟩,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4598,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1355 u89 89),(R Z6894 u41 41),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2364 48),(R (R Z7310 u11 11) u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3561⟩,⟨⟨Z350,Z5181,Z350,Z350⟩,⟨(R u96 Z1559 96),Z6998,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u55 (R u49 Z2693 49) 55),(R Z7410 u13 13),(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩,Z3820⟩,⟨⟨(R (R (R Z775 u75 75) u80 80) u111 111),(R (R Z6039 u11 11) u75 75),(R (R (R Z775 u75 75) u80 80) u111 111),(R (R (R Z775 u75 75) u80 80) u111 111)⟩,⟨(R Z1840 u40 40),Z7093,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z7532 u41 41),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,Z4080⟩,⟨⟨Z1139,(R (R Z6781 u13 13) u85 85),Z1139,Z1139⟩,⟨(R u112 (R u104 Z2071 104) 112),(R (R Z7197 u10 10) u13 13),(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7675 u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z4336⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4674,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1413,(R (R Z6922 u11 11) u75 75),Z1413,Z1413⟩,⟨(R u113 Z2511 113),(R (R (R Z7331 u11 11) u75 75) u83 83),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3639⟩,⟨⟨Z498,Z5328,Z498,Z498⟩,⟨(R u96 Z1604 96),Z7022,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2754,(R (R Z7432 u13 13) u85 85),Z2754,Z2754⟩,Z3859⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z6713,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z7115 u85 85),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z3035,(R (R Z7568 u83 83) u85 85),Z3035,Z3035⟩,Z4142⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z6804,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨Z2172,(R (R Z7221 u10 10) u83 83),Z2172,Z2172⟩,⟨Z3372,Z7754,Z3372,Z3372⟩,Z4394⟩⟩,⟨⟨⟨Z267,Z4804,Z267,Z267⟩,⟨(R u96 Z1452 96),(R Z6943 u13 13),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u49 Z2590 49),(R (R (R Z7363 u11 11) u41 41) u75 75),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3674⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z5407 u127 127),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7051 u10 10),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u55 Z2796 55),(R (R Z7468 u13 13) u41 41),(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z3882⟩,⟨⟨Z999,(R Z6736 u85 85),Z999,Z999⟩,⟨Z1943,Z7151,Z1943,Z1943⟩,⟨Z3109,(R Z7607 u83 83),Z3109,Z3109⟩,Z4210⟩,⟨⟨(R u96 Z1236 96),Z6839,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2247 48),(R Z7260 u10 10),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3439,(R Z7781 u41 41),Z3439,Z3439⟩,Z4458⟩⟩,⟨⟨⟨Z300,Z5107,Z300,Z300⟩,⟨(R u32 Z1521 32),(R Z6965 u83 83),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2662,(R (R (R Z7382 u11 11) u41 41) u75 75),Z2662,Z2662⟩,Z3763⟩,⟨⟨Z702,(R Z5707 u127 127),Z702,Z702⟩,⟨(R (R Z1788 u3 3) u33 33),(R (R Z7069 u13 13) u83 83),(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,⟨(R u49 Z2904 49),(R Z7492 u83 83),(R u49 Z2904 49),(R u49 Z2904 49)⟩,Z4018⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R Z6762 u10 10),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u55 Z1989 55),(R (R (R Z7178 u10 10) u11 11) u75 75),(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨Z3158,(R Z7652 u85 85),Z3158,Z3158⟩,Z4274⟩,⟨⟨(R u25 (R u9 Z1270 9) 25),(R Z6864 u41 41),(R u25 (R u9 Z1270 9) 25),(R u25 (R u9 Z1270 9) 25)⟩,⟨Z2340,(R Z7286 u10 10),Z2340,Z2340⟩,⟨Z3495,Z7815,Z3495,Z3495⟩,Z4522⟩⟩⟩,⟨⟨⟨⟨Z159,Z4614,Z159,Z159⟩,⟨Z1360,Z6899,Z1360,Z1360⟩,⟨(R u48 Z2405 48),(R (R Z7314 u11 11) u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3613⟩,⟨⟨(R Z375 u40 40),Z5250,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u32 Z1573 32),Z7004,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u49 Z2700 49),(R (R (R Z7416 u13 13) u41 41) u83 83),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3825⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R (R Z6241 u11 11) u75 75) u83 83),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1847,(R Z7099 u83 83),Z1847,Z1847⟩,⟨Z3006,Z7538,Z3006,Z3006⟩,Z4094⟩,⟨⟨(R Z1143 u85 85),(R Z6787 u13 13),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u104 Z2079 104),(R (R Z7202 u10 10) u83 83),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z3320,(R Z7680 u85 85),Z3320,Z3320⟩,Z4350⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z4690 u127 127),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1420 32),(R (R Z6926 u11 11) u75 75),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u113 Z2517 113),(R (R (R (R Z7336 u11 11) u41 41) u75 75) u85 85),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3645⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R Z5339 u127 127),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u32 Z1629 32),Z7029,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2768,(R Z7447 u13 13),Z2768,Z2768⟩,Z3866⟩,⟨⟨Z954,(R Z6718 u83 83),Z954,Z954⟩,⟨Z1918,Z7132,Z1918,Z1918⟩,⟨(R (R Z3051 u121 121) u127 127),(R (R Z7576 u83 83) u85 85),(R (R Z3051 u121 121) u127 127),(R (R Z3051 u121 121) u127 127)⟩,Z4158⟩,⟨⟨(R u32 Z1206 32),(R Z6810 u83 83),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2185 u108 108) u110 110),(R (R (R Z7231 u10 10) u41 41) u85 85),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3385,Z7762,Z3385,Z3385⟩,Z4410⟩⟩,⟨⟨⟨Z276,Z4923,Z276,Z276⟩,⟨Z1463,Z6950,Z1463,Z1463⟩,⟨(R u113 Z2615 113),(R (R Z7368 u11 11) u75 75),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3715⟩,⟨⟨Z654,Z5441,Z654,Z654⟩,⟨Z1712,(R (R (R Z7055 u11 11) u75 75) u83 83),Z1712,Z1712⟩,⟨(R u55 Z2813 55),(R (R Z7473 u13 13) u41 41),(R u55 Z2813 55),(R u55 Z2813 55)⟩,Z3886⟩,⟨⟨Z1028,Z6742,Z1028,Z1028⟩,⟨(R u104 Z1951 104),(R Z7156 u41 41),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3121,(R Z7618 u83 83),Z3121,Z3121⟩,Z4222⟩,⟨⟨(R u96 Z1244 96),Z6845,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2254 48),(R Z7267 u10 10),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3456,(R Z7797 u41 41),Z3456,Z3456⟩,Z4474⟩⟩,⟨⟨⟨Z320,Z5131,Z320,Z320⟩,⟨(R u32 Z1531 32),(R Z6970 u83 83),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2674,(R (R Z7395 u11 11) u75 75),Z2674,Z2674⟩,Z3769⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z5800,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨Z1812,(R (R Z7075 u13 13) u41 41),Z1812,Z1812⟩,⟨Z2959,(R Z7496 u83 83),Z2959,Z2959⟩,Z4034⟩,⟨⟨Z1096,(R (R (R Z6766 u11 11) u75 75) u83 83),Z1096,Z1096⟩,⟨(R u55 Z1996 55),(R (R (R Z7182 u10 10) u11 11) u75 75),(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z3181,(R Z7659 u85 85),Z3181,Z3181⟩,Z4290⟩,⟨⟨(R u25 Z1309 25),Z6869,(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨(R (R Z2344 u110 110) u111 111),(R (R (R (R Z7294 u11 11) u13 13) u75 75) u83 83),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3501,(R Z7821 u41 41),Z3501,Z3501⟩,(R Z4550 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4570,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1347,Z6882,Z1347,Z1347⟩,⟨(R u48 Z2351 48),(R (R (R (R Z7300 u11 11) u13 13) u41 41) u75 75),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3517,(R Z7830 u41 41),Z3517,Z3517⟩⟩,⟨⟨Z336,Z5166,Z336,Z336⟩,⟨(R u96 Z1546 96),(R Z6976 u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2680 u114 114),(R Z7401 u13 13),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3794⟩,⟨⟨(R (R Z747 u11 11) u13 13),(R Z5862 u127 127),(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨Z1818,(R Z7083 u85 85),Z1818,Z1818⟩,⟨Z2984,(R Z7511 u85 85),Z2984,Z2984⟩,Z4054⟩,⟨⟨Z1105,(R (R (R Z6772 u11 11) u41 41) u75 75),Z1105,Z1105⟩,⟨(R (R Z2029 u111 111) u119 119),(R (R Z7188 u10 10) u13 13),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨Z3193,(R Z7666 u85 85),Z3193,Z3193⟩,(R Z4310 u127 127)⟩⟩,⟨⟨⟨Z172,Z4634,Z172,Z172⟩,⟨Z1378,(R Z6907 u10 10),Z1378,Z1378⟩,⟨(R u48 Z2410 48),(R (R (R Z7323 u11 11) u75 75) u83 83),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3618⟩,⟨⟨Z382,Z5290,Z382,Z382⟩,⟨(R u32 Z1579 32),Z7011,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2734,(R (R Z7422 u13 13) u83 83),Z2734,Z2734⟩,Z3832⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z6265 u11 11) u41 41) u75 75),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u104 Z1856 104),(R Z7105 u83 83),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z3016,(R Z7551 u41 41),Z3016,Z3016⟩,Z4114⟩,⟨⟨Z1149,(R Z6794 u85 85),Z1149,Z1149⟩,⟨Z2136,(R Z7209 u10 10),Z2136,Z2136⟩,⟨Z3333,Z7738,Z3333,Z3333⟩,Z4370⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4730 u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1432 32),(R (R Z6933 u13 13) u83 83),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u49 Z2577 49),(R (R (R Z7342 u11 11) u75 75) u85 85),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3660⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z5390,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1643 96),(R (R Z7041 u10 10) u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2781 u114 114),(R (R Z7454 u13 13) u41 41),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3874⟩,⟨⟨Z989,(R Z6724 u41 41),Z989,Z989⟩,⟨Z1924,Z7142,Z1924,Z1924⟩,⟨Z3080,(R Z7592 u83 83),Z3080,Z3080⟩,Z4182⟩,⟨⟨(R u32 Z1216 32),(R Z6817 u83 83),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2214 u11 11),(R Z7248 u10 10),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3397,Z7773,Z3397,Z3397⟩,Z4430⟩⟩,⟨⟨⟨Z289,Z5061,Z289,Z289⟩,⟨Z1508,Z6957,Z1508,Z1508⟩,⟨Z2647,(R (R Z7374 u11 11) u75 75),Z2647,Z2647⟩,Z3741⟩,⟨⟨(R Z670 u73 73),(R Z5571 u127 127),(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R Z1759 u114 114),(R (R (R Z7061 u11 11) u41 41) u75 75),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2879,(R Z7480 u13 13),Z2879,Z2879⟩,Z3990⟩,⟨⟨(R Z1036 u83 83),(R (R Z6752 u10 10) u85 85),(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z1960,Z7170,Z1960,Z1960⟩,⟨Z3141,(R Z7644 u85 85),Z3141,Z3141⟩,(R Z4250 u127 127)⟩,⟨⟨(R u25 (R u9 Z1257 9) 25),Z6855,(R u25 (R u9 Z1257 9) 25),(R u25 (R u9 Z1257 9) 25)⟩,⟨Z2295,(R (R Z7275 u10 10) u41 41),Z2295,Z2295⟩,⟨Z3464,Z7803,Z3464,Z3464⟩,Z4494⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R Z4586 u127 127),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1351,(R Z6888 u83 83),Z1351,Z1351⟩,⟨(R u48 Z2361 48),(R (R (R Z7306 u11 11) u13 13) u75 75),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3525,Z7842,Z3525,Z3525⟩⟩,⟨⟨Z347,Z5176,Z347,Z347⟩,⟨(R u96 Z1556 96),Z6992,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u49 Z2687 49),(R Z7406 u13 13),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3810⟩,⟨⟨(R (R (R Z772 u75 75) u80 80) u111 111),(R (R Z5967 u11 11) u75 75),(R (R (R Z772 u75 75) u80 80) u111 111),(R (R (R Z772 u75 75) u80 80) u111 111)⟩,⟨Z1832,Z7089,Z1832,Z1832⟩,⟨(R (R Z2993 u114 114) u121 121),Z7526,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,Z4070⟩,⟨⟨Z1134,(R (R Z6777 u11 11) u75 75),Z1134,Z1134⟩,⟨(R u112 (R u104 Z2065 104) 112),(R (R Z7193 u10 10) u13 13),(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨(R u55 Z3222 55),(R (R Z7671 u41 41) u85 85),(R u55 Z3222 55),(R u55 Z3222 55)⟩,Z4326⟩⟩,⟨⟨⟨Z177,Z4650,Z177,Z177⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z6917 u11 11) u13 13) u75 75),(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,⟨(R u49 Z2496 49),(R (R (R Z7327 u11 11) u75 75) u83 83),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3633⟩,⟨⟨(R u104 Z398 104),Z5301,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u96 Z1600 96),(R Z7019 u41 41),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2748,(R (R Z7428 u13 13) u85 85),Z2748,Z2748⟩,Z3854⟩,⟨⟨Z920,(R Z6315 u13 13),Z920,Z920⟩,⟨(R Z1868 u108 108),(R (R Z7111 u41 41) u85 85),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z3023,Z7559,Z3023,Z3023⟩,Z4130⟩,⟨⟨(R u55 Z1164 55),(R Z6799 u41 41),(R u55 Z1164 55),(R u55 Z1164 55)⟩,⟨(R Z2162 u10 10),(R (R Z7217 u10 10) u83 83),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3351,(R Z7751 u41 41),Z3351,Z3351⟩,Z4386⟩⟩,⟨⟨⟨Z261,Z4760,Z261,Z261⟩,⟨(R u96 Z1446 96),(R (R Z6939 u13 13) u41 41),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u55 (R u49 Z2587 49) 55),(R (R Z7356 u11 11) u75 75),(R u55 (R u49 Z2587 49) 55),(R u55 (R u49 Z2587 49) 55)⟩,Z3668⟩,⟨⟨(R (R (R Z613 u75 75) u80 80) u108 108),(R Z5402 u127 127),(R (R (R Z613 u75 75) u80 80) u108 108),(R (R (R Z613 u75 75) u80 80) u108 108)⟩,⟨(R u96 Z1649 96),(R (R Z7046 u10 10) u41 41),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2786 u114 114),(R Z7459 u13 13),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3879⟩,⟨⟨Z993,(R Z6733 u13 13),Z993,Z993⟩,⟨Z1933,Z7147,Z1933,Z1933⟩,⟨(R (R Z3103 u108 108) u128 128),(R Z7599 u83 83),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩,Z4198⟩,⟨⟨(R u96 Z1229 96),(R Z6823 u85 85),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R Z2238 u75 75) u108 108) u111 111),(R Z7257 u10 10),(R (R (R Z2238 u75 75) u108 108) u111 111),(R (R (R Z2238 u75 75) u108 108) u111 111)⟩,⟨Z3434,(R Z7777 u41 41),Z3434,Z3434⟩,Z4446⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5074,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z6962 u83 83),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2659,(R (R (R Z7378 u11 11) u41 41) u75 75),Z2659,Z2659⟩,Z3760⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z5606,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨Z1765,(R (R Z7066 u11 11) u75 75),Z1765,Z1765⟩,⟨(R u49 Z2895 49),(R Z7487 u13 13),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4006⟩,⟨⟨(R Z1040 u83 83),(R Z6758 u10 10),(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨Z1969,(R (R (R Z7174 u10 10) u11 11) u75 75),Z1969,Z1969⟩,⟨(R (R Z3154 u121 121) u127 127),(R Z7649 u85 85),(R (R Z3154 u121 121) u127 127),(R (R Z3154 u121 121) u127 127)⟩,Z4262⟩,⟨⟨(R u25 (R u9 Z1264 9) 25),Z6860,(R u25 (R u9 Z1264 9) 25),(R u25 (R u9 Z1264 9) 25)⟩,⟨(R Z2319 u13 13),(R Z7281 u10 10),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3489,Z7809,Z3489,Z3489⟩,(R Z4510 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R Z139 u75 75) u83 83),Z4602,(R (R Z139 u75 75) u83 83),(R (R Z139 u75 75) u83 83)⟩,⟨(R Z1356 u89 89),Z6895,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u48 Z2402 48),(R (R Z7311 u11 11) u75 75),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3564⟩,⟨⟨Z351,(R Z5189 u127 127),Z351,Z351⟩,⟨(R u96 Z1560 96),Z6999,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u55 (R u49 Z2694 49) 55),(R (R (R Z7411 u13 13) u83 83) u85 85),(R u55 (R u49 Z2694 49) 55),(R u55 (R u49 Z2694 49) 55)⟩,Z3821⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6115,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1843 u40 40),Z7094,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R (R Z2997 u114 114) u121 121),Z7533,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,Z4082⟩,⟨⟨Z1140,(R Z6783 u13 13),Z1140,Z1140⟩,⟨(R u112 (R u104 Z2073 104) 112),(R (R Z7199 u10 10) u13 13),(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7676 u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z4338⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4678,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u32 Z1414 32),(R (R Z6923 u11 11) u75 75),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u113 Z2513 113),(R (R (R Z7333 u11 11) u75 75) u85 85),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3641⟩,⟨⟨Z501,Z5331,Z501,Z501⟩,⟨(R u96 Z1606 96),Z7024,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2755 u50 50),(R (R Z7433 u13 13) u85 85),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3860⟩,⟨⟨(R (R Z934 u66 66) u114 114),(R Z6714 u10 10),(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z7116 u85 85),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R (R Z3046 u121 121) u127 127),(R (R Z7569 u83 83) u85 85),(R (R Z3046 u121 121) u127 127),(R (R Z3046 u121 121) u127 127)⟩,Z4146⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z6805,(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨Z2182,(R (R Z7228 u10 10) u85 85),Z2182,Z2182⟩,⟨Z3378,Z7758,Z3378,Z3378⟩,Z4398⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4824,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1456 96),(R Z6944 u13 13),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u49 Z2591 49),(R (R Z7364 u11 11) u75 75),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3675⟩,⟨⟨Z647,(R Z5416 u127 127),Z647,Z647⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7052 u10 10),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u55 Z2797 55),(R (R Z7469 u13 13) u41 41),(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z3883⟩,⟨⟨Z1005,Z6738,Z1005,Z1005⟩,⟨(R Z1945 u40 40),(R Z7152 u41 41),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z3115,(R Z7610 u83 83),Z3115,Z3115⟩,Z4212⟩,⟨⟨(R u96 Z1238 96),Z6840,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2248 48),(R Z7263 u10 10),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3451,Z7788,Z3451,Z3451⟩,Z4462⟩⟩,⟨⟨⟨Z308,Z5109,Z308,Z308⟩,⟨(R u32 Z1522 32),(R Z6966 u83 83),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2663,(R (R Z7385 u11 11) u75 75),Z2663,Z2663⟩,Z3764⟩,⟨⟨Z703,Z5766,Z703,Z703⟩,⟨(R (R Z1789 u3 3) u33 33),(R (R Z7070 u13 13) u85 85),(R (R Z1789 u3 3) u33 33),(R (R Z1789 u3 3) u33 33)⟩,⟨(R u49 (R u25 Z2908 25) 49),(R Z7493 u83 83),(R u49 (R u25 Z2908 25) 49),(R u49 (R u25 Z2908 25) 49)⟩,Z4022⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R Z6763 u10 10),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1990,(R (R (R Z7179 u10 10) u11 11) u75 75),Z1990,Z1990⟩,⟨Z3163,(R (R Z7653 u41 41) u85 85),Z3163,Z3163⟩,Z4278⟩,⟨⟨(R u25 (R u9 Z1273 9) 25),(R Z6866 u41 41),(R u25 (R u9 Z1273 9) 25),(R u25 (R u9 Z1273 9) 25)⟩,⟨Z2341,(R Z7291 u10 10),Z2341,Z2341⟩,⟨Z3496,Z7816,Z3496,Z3496⟩,Z4526⟩⟩⟩,⟨⟨⟨⟨Z160,(R Z4618 u127 127),Z160,Z160⟩,⟨(R u25 Z1362 25),(R (R (R Z6901 u10 10) u11 11) u75 75),(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨(R u48 Z2406 48),(R (R Z7318 u11 11) u75 75),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3614⟩,⟨⟨(R Z377 u40 40),Z5256,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u32 Z1575 32),Z7006,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u113 Z2712 113),(R (R Z7417 u13 13) u83 83),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3828⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z6243 u11 11) u75 75) u83 83),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1848,(R (R Z7100 u41 41) u83 83),Z1848,Z1848⟩,⟨Z3009,Z7541,Z3009,Z3009⟩,Z4098⟩,⟨⟨(R Z1144 u85 85),(R Z6788 u13 13),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2110,(R (R Z7203 u10 10) u85 85),Z2110,Z2110⟩,⟨Z3322,(R Z7681 u85 85),Z3322,Z3322⟩,Z4354⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4710,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1424 32),(R (R Z6927 u11 11) u75 75),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u113 Z2520 113),(R (R (R Z7337 u11 11) u75 75) u85 85),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3649⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5353,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u32 Z1633 32),Z7030,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2774,(R Z7448 u13 13),Z2774,Z2774⟩,Z3868⟩,⟨⟨(R Z958 u17 17),(R Z6719 u85 85),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨Z1919,Z7137,Z1919,Z1919⟩,⟨Z3052,(R Z7588 u83 83),Z3052,Z3052⟩,Z4162⟩,⟨⟨(R u32 Z1209 32),(R (R Z6811 u41 41) u83 83),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2188 u108 108) u110 110),(R (R Z7232 u10 10) u85 85),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3392,Z7767,Z3392,Z3392⟩,Z4414⟩⟩,⟨⟨⟨Z277,Z4929,Z277,Z277⟩,⟨Z1466,Z6951,Z1466,Z1466⟩,⟨(R (R Z2626 u83 83) u119 119),(R (R Z7369 u11 11) u75 75),(R (R Z2626 u83 83) u119 119),(R (R Z2626 u83 83) u119 119)⟩,Z3719⟩,⟨⟨Z660,Z5530,Z660,Z660⟩,⟨Z1723,(R (R (R Z7056 u11 11) u75 75) u85 85),Z1723,Z1723⟩,⟨Z2840,(R Z7474 u13 13),Z2840,Z2840⟩,Z3974⟩,⟨⟨Z1029,(R (R (R Z6748 u10 10) u11 11) u75 75),Z1029,Z1029⟩,⟨(R u104 Z1953 104),(R Z7157 u41 41),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z3124,(R Z7621 u83 83),Z3124,Z3124⟩,Z4226⟩,⟨⟨(R u96 Z1245 96),(R Z6849 u41 41),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2255 48),(R Z7269 u10 10),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3458,(R Z7798 u41 41),Z3458,Z3458⟩,Z4478⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5134,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1532 32),(R Z6972 u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2675 u114 114),(R (R Z7396 u11 11) u75 75),(R Z2675 u114 114),(R Z2675 u114 114)⟩,Z3771⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z5833,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1813,(R Z7076 u13 13),Z1813,Z1813⟩,⟨Z2962,(R Z7503 u85 85),Z2962,Z2962⟩,Z4038⟩,⟨⟨Z1098,(R (R (R Z6767 u11 11) u75 75) u85 85),Z1098,Z1098⟩,⟨(R u104 Z2004 104),(R (R (R Z7183 u10 10) u11 11) u75 75),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3182,(R (R Z7660 u41 41) u85 85),Z3182,Z3182⟩,Z4294⟩,⟨⟨(R u25 Z1312 25),Z6871,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨(R (R Z2345 u110 110) u111 111),(R (R (R (R Z7295 u11 11) u13 13) u75 75) u85 85),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3505,(R Z7822 u41 41),Z3505,Z3505⟩,Z4554⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4574,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1348,(R Z6884 u10 10),Z1348,Z1348⟩,⟨(R u48 Z2352 48),(R (R (R Z7301 u11 11) u13 13) u75 75),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3519,(R Z7831 u41 41),Z3519,Z3519⟩⟩,⟨⟨Z343,Z5168,Z343,Z343⟩,⟨(R u96 Z1547 96),(R Z6977 u85 85),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2681,(R Z7402 u13 13),Z2681,Z2681⟩,Z3795⟩,⟨⟨(R Z748 u13 13),Z5955,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1821,Z7086,Z1821,Z1821⟩,⟨Z2985,Z7522,Z2985,Z2985⟩,Z4058⟩,⟨⟨Z1114,(R (R Z6773 u11 11) u75 75),Z1114,Z1114⟩,⟨(R u112 (R u104 Z2058 104) 112),(R (R (R Z7189 u10 10) u13 13) u83 83),(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨(R (R Z3207 u110 110) u128 128),(R (R Z7667 u41 41) u85 85),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩,Z4314⟩⟩,⟨⟨⟨Z173,Z4638,Z173,Z173⟩,⟨(R Z1385 u11 11),(R (R Z6910 u10 10) u41 41),(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u48 Z2411 48),(R (R (R Z7324 u11 11) u75 75) u83 83),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3619⟩,⟨⟨(R u104 Z383 104),Z5292,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u32 Z1581 32),Z7013,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2742,(R (R Z7424 u13 13) u85 85),Z2742,Z2742⟩,Z3847⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z6267 u11 11) u41 41) u75 75),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u104 Z1857 104),(R Z7108 u85 85),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z3018,Z7552,Z3018,Z3018⟩,(R Z4118 u127 127)⟩,⟨⟨Z1159,Z6796,Z1159,Z1159⟩,⟨Z2150,(R Z7210 u10 10),Z2150,Z2150⟩,⟨Z3335,Z7745,Z3335,Z3335⟩,Z4374⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4734,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1440 96),(R (R Z6934 u13 13) u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u49 Z2578 49),(R (R Z7353 u11 11) u75 75),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3661⟩,⟨⟨(R Z590 u11 11),Z5391,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1644 96),(R Z7043 u10 10),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2782 u114 114),(R Z7455 u13 13),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3875⟩,⟨⟨Z990,Z6725,Z990,Z990⟩,⟨Z1929,Z7143,Z1929,Z1929⟩,⟨Z3082,(R Z7595 u83 83),Z3082,Z3082⟩,(R Z4186 u127 127)⟩,⟨⟨(R u32 Z1218 32),(R Z6819 u85 85),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2229,(R (R Z7250 u10 10) u41 41),Z2229,Z2229⟩,⟨Z3399,Z7774,Z3399,Z3399⟩,Z4434⟩⟩,⟨⟨⟨Z293,Z5066,Z293,Z293⟩,⟨(R (R Z1513 u85 85) u89 89),Z6958,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2648,(R (R Z7375 u11 11) u75 75),Z2648,Z2648⟩,Z3756⟩,⟨⟨Z671,Z5575,Z671,Z671⟩,⟨(R (R Z1761 u66 66) u114 114),(R (R Z7062 u11 11) u75 75),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u104 Z2882 104),(R Z7481 u13 13),(R u104 Z2882 104),(R u104 Z2882 104)⟩,Z3994⟩,⟨⟨(R Z1037 u83 83),(R Z6755 u10 10),(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨(R u104 Z1962 104),Z7171,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z3151,(R (R Z7645 u41 41) u85 85),Z3151,Z3151⟩,Z4254⟩,⟨⟨(R u25 Z1258 25),(R Z6856 u41 41),(R u25 Z1258 25),(R u25 Z1258 25)⟩,⟨Z2303,(R (R Z7276 u10 10) u41 41),Z2303,Z2303⟩,⟨Z3465,Z7805,Z3465,Z3465⟩,Z4498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4590,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1353,(R Z6889 u85 85),Z1353,Z1353⟩,⟨(R u48 Z2362 48),(R (R (R Z7307 u11 11) u75 75) u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3531,Z7852,Z3531,Z3531⟩⟩,⟨⟨Z348,(R Z5177 u127 127),Z348,Z348⟩,⟨(R u96 Z1557 96),(R Z6994 u41 41),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u49 Z2688 49),(R Z7408 u13 13),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3811⟩,⟨⟨(R (R (R Z773 u75 75) u80 80) u111 111),Z5973,(R (R (R Z773 u75 75) u80 80) u111 111),(R (R (R Z773 u75 75) u80 80) u111 111)⟩,⟨Z1833,Z7090,Z1833,Z1833⟩,⟨(R (R Z2994 u114 114) u121 121),Z7529,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,Z4074⟩,⟨⟨Z1137,(R (R Z6778 u11 11) u75 75),Z1137,Z1137⟩,⟨(R u112 (R u104 Z2067 104) 112),(R (R (R Z7195 u10 10) u13 13) u41 41),(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,⟨Z3223,(R (R Z7672 u41 41) u85 85),Z3223,Z3223⟩,Z4330⟩⟩,⟨⟨⟨Z184,Z4658,Z184,Z184⟩,⟨(R (R Z1411 u75 75) u83 83),(R (R (R Z6919 u11 11) u75 75) u83 83),(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨(R u49 Z2499 49),(R (R (R Z7329 u11 11) u75 75) u83 83),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3635⟩,⟨⟨(R Z400 u80 80),(R Z5302 u127 127),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u96 Z1601 96),(R Z7020 u41 41),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2749,(R (R Z7429 u13 13) u85 85),Z2749,Z2749⟩,Z3855⟩,⟨⟨(R Z931 u114 114),(R Z6459 u85 85),(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1871,(R Z7112 u85 85),Z1871,Z1871⟩,⟨Z3025,Z7560,Z3025,Z3025⟩,Z4134⟩,⟨⟨(R u55 Z1167 55),Z6800,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2170,(R (R Z7218 u10 10) u83 83),Z2170,Z2170⟩,⟨Z3352,(R Z7752 u41 41),Z3352,Z3352⟩,Z4390⟩⟩,⟨⟨⟨Z262,Z4768,Z262,Z262⟩,⟨(R u96 Z1450 96),(R Z6940 u13 13),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u55 (R u49 Z2588 49) 55),(R (R Z7360 u11 11) u75 75),(R u55 (R u49 Z2588 49) 55),(R u55 (R u49 Z2588 49) 55)⟩,Z3670⟩,⟨⟨(R (R (R Z614 u75 75) u80 80) u108 108),Z5404,(R (R (R Z614 u75 75) u80 80) u108 108),(R (R (R Z614 u75 75) u80 80) u108 108)⟩,⟨(R u96 Z1652 96),(R Z7047 u10 10),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u55 Z2792 55),(R Z7460 u13 13),(R u55 Z2792 55),(R u55 Z2792 55)⟩,Z3880⟩,⟨⟨Z996,Z6734,Z996,Z996⟩,⟨Z1934,Z7149,Z1934,Z1934⟩,⟨(R (R Z3104 u108 108) u128 128),(R Z7602 u83 83),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩,Z4202⟩,⟨⟨(R u96 Z1232 96),(R Z6826 u85 85),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R Z2240 u75 75) u108 108) u111 111),(R (R Z7258 u10 10) u41 41),(R (R (R Z2240 u75 75) u108 108) u111 111),(R (R (R Z2240 u75 75) u108 108) u111 111)⟩,⟨Z3436,(R Z7779 u41 41),Z3436,Z3436⟩,Z4450⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5076,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1519,(R Z6963 u83 83),Z1519,Z1519⟩,⟨Z2660,(R (R (R Z7380 u11 11) u41 41) u75 75),Z2660,Z2660⟩,Z3761⟩,⟨⟨(R Z695 u13 13),Z5685,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨Z1770,(R (R Z7067 u11 11) u75 75),Z1770,Z1770⟩,⟨(R u49 Z2898 49),(R Z7488 u13 13),(R u49 Z2898 49),(R u49 Z2898 49)⟩,Z4010⟩,⟨⟨Z1044,(R Z6759 u10 10),Z1044,Z1044⟩,⟨(R Z1975 u110 110),(R (R (R (R Z7175 u10 10) u11 11) u75 75) u83 83),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z3156 u121 121),(R Z7650 u85 85),(R Z3156 u121 121),(R Z3156 u121 121)⟩,Z4266⟩,⟨⟨(R u25 (R u9 Z1266 9) 25),Z6862,(R u25 (R u9 Z1266 9) 25),(R u25 (R u9 Z1266 9) 25)⟩,⟨Z2338,(R Z7282 u10 10),Z2338,Z2338⟩,⟨Z3491,Z7810,Z3491,Z3491⟩,Z4514⟩⟩⟩,⟨⟨⟨⟨Z141,Z4606,Z141,Z141⟩,⟨(R Z1357 u89 89),Z6896,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u48 Z2403 48),(R (R Z7312 u11 11) u75 75),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3575⟩,⟨⟨Z352,(R Z5192 u127 127),Z352,Z352⟩,⟨(R u96 Z1561 96),Z7000,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u49 Z2698 49),(R (R Z7413 u13 13) u83 83),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3823⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6119 u83 83),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1844 u40 40),(R Z7097 u83 83),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2999,Z7534,Z2999,Z2999⟩,Z4086⟩,⟨⟨Z1141,(R Z6784 u13 13),Z1141,Z1141⟩,⟨(R u112 (R u104 Z2074 104) 112),(R (R Z7200 u10 10) u13 13),(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7677 u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z4342⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4682,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u32 Z1418 32),(R (R Z6924 u11 11) u75 75),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u113 Z2514 113),(R (R (R Z7334 u11 11) u75 75) u85 85),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3642⟩,⟨⟨Z504,Z5333,Z504,Z504⟩,⟨(R Z1624 u127 127),Z7025,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R Z2757 u50 50),(R Z7444 u13 13),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3861⟩,⟨⟨Z941,(R (R Z6715 u11 11) u75 75),Z941,Z941⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z7117 u85 85),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R (R Z3047 u121 121) u127 127),(R (R (R Z7571 u41 41) u83 83) u85 85),(R (R Z3047 u121 121) u127 127),(R (R Z3047 u121 121) u127 127)⟩,Z4150⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),(R Z6808 u83 83),(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨(R (R Z2183 u108 108) u110 110),(R (R Z7229 u10 10) u85 85),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3380,Z7760,Z3380,Z3380⟩,Z4402⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4881,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1457 96),(R Z6946 u83 83),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u113 Z2603 113),(R (R Z7365 u11 11) u75 75),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3707⟩,⟨⟨Z648,(R Z5417 u127 127),Z648,Z648⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z7053 u11 11) u13 13) u75 75),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u55 Z2807 55),(R (R Z7471 u13 13) u41 41),(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z3884⟩,⟨⟨Z1014,Z6739,Z1014,Z1014⟩,⟨(R Z1948 u40 40),(R Z7153 u41 41),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z3117,(R (R Z7612 u41 41) u83 83),Z3117,Z3117⟩,Z4214⟩,⟨⟨(R u96 Z1241 96),Z6842,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2249 48),(R Z7264 u10 10),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3452,Z7794,Z3452,Z3452⟩,(R Z4466 u127 127)⟩⟩,⟨⟨⟨Z309,Z5113,Z309,Z309⟩,⟨(R u32 Z1523 32),(R Z6968 u83 83),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2671,(R (R Z7386 u11 11) u75 75),Z2671,Z2671⟩,Z3765⟩,⟨⟨Z714,Z5777,Z714,Z714⟩,⟨(R (R Z1791 u3 3) u33 33),(R Z7072 u13 13),(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,⟨(R u49 (R u25 Z2911 25) 49),(R (R Z7494 u41 41) u83 83),(R u49 (R u25 Z2911 25) 49),(R u49 (R u25 Z2911 25) 49)⟩,Z4026⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R (R (R Z6764 u11 11) u13 13) u75 75),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1992,(R (R (R Z7180 u10 10) u11 11) u75 75),Z1992,Z1992⟩,⟨Z3179,(R Z7655 u85 85),Z3179,Z3179⟩,Z4282⟩,⟨⟨(R u25 (R Z1276 u17 17) 25),(R Z6867 u41 41),(R u25 (R Z1276 u17 17) 25),(R u25 (R Z1276 u17 17) 25)⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z7292 u10 10),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3498,(R Z7818 u41 41),Z3498,Z3498⟩,Z4530⟩⟩⟩,⟨⟨⟨⟨Z161,Z4622,Z161,Z161⟩,⟨Z1369,(R Z6903 u10 10),Z1369,Z1369⟩,⟨(R u48 Z2407 48),(R (R Z7319 u11 11) u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3615⟩,⟨⟨(R Z378 u40 40),Z5271,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u32 Z1576 32),Z7007,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u113 Z2713 113),(R (R Z7418 u13 13) u83 83),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3829⟩,⟨⟨Z883,(R (R (R Z6245 u11 11) u75 75) u85 85),Z883,Z883⟩,⟨(R u104 Z1850 104),(R Z7101 u83 83),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z3011,(R Z7546 u41 41),Z3011,Z3011⟩,Z4102⟩,⟨⟨(R Z1145 u85 85),(R Z6791 u13 13),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z7205 u10 10),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3326,(R Z7685 u85 85),Z3326,Z3326⟩,Z4358⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4714,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1425 32),(R (R Z6929 u11 11) u75 75),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u121 121),(R (R (R Z7338 u11 11) u75 75) u85 85),(R (R (R u113 Z2521 113) u114 114) u121 121),(R (R (R u113 Z2521 113) u114 114) u121 121)⟩,Z3651⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5356,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1635 32),(R (R (R Z7037 u10 10) u11 11) u75 75),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨Z2775,(R Z7450 u13 13),Z2775,Z2775⟩,Z3869⟩,⟨⟨(R (R Z959 u3 3) u17 17),Z6721,(R (R Z959 u3 3) u17 17),(R (R Z959 u3 3) u17 17)⟩,⟨Z1920,(R Z7138 u41 41),Z1920,Z1920⟩,⟨Z3054,(R Z7589 u83 83),Z3054,Z3054⟩,Z4166⟩,⟨⟨(R u32 Z1210 32),(R Z6812 u83 83),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2189,(R (R Z7233 u10 10) u85 85),Z2189,Z2189⟩,⟨Z3393,(R Z7769 u41 41),Z3393,Z3393⟩,(R Z4418 u127 127)⟩⟩,⟨⟨⟨Z281,Z4945,Z281,Z281⟩,⟨(R u25 Z1484 25),(R Z6952 u41 41),(R u25 Z1484 25),(R u25 Z1484 25)⟩,⟨Z2628,(R (R (R Z7370 u11 11) u41 41) u75 75),Z2628,Z2628⟩,Z3733⟩,⟨⟨(R Z665 u73 73),Z5549,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z7058 u11 11) u75 75),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u55 Z2841 55),(R Z7476 u13 13),(R u55 Z2841 55),(R u55 Z2841 55)⟩,Z3978⟩,⟨⟨Z1030,(R (R Z6749 u10 10) u13 13),Z1030,Z1030⟩,⟨(R u104 Z1954 104),Z7158,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3127,(R Z7625 u83 83),Z3127,Z3127⟩,Z4230⟩,⟨⟨(R u96 Z1247 96),Z6850,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2259 48),(R Z7271 u10 10),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3460,(R Z7800 u41 41),Z3460,Z3460⟩,Z4482⟩⟩,⟨⟨⟨Z331,Z5146,Z331,Z331⟩,⟨(R u32 Z1533 32),(R Z6973 u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2676 u114 114),(R (R Z7397 u11 11) u75 75),(R Z2676 u114 114),(R Z2676 u114 114)⟩,Z3773⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z5841,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨Z1814,(R Z7077 u13 13),Z1814,Z1814⟩,⟨Z2965,(R Z7504 u85 85),Z2965,Z2965⟩,Z4042⟩,⟨⟨Z1100,(R (R Z6769 u11 11) u75 75),Z1100,Z1100⟩,⟨(R u104 Z2007 104),(R (R (R Z7185 u10 10) u11 11) u75 75),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3184,(R Z7661 u85 85),Z3184,Z3184⟩,Z4298⟩,⟨⟨(R u25 Z1314 25),Z6872,(R u25 Z1314 25),(R u25 Z1314 25)⟩,⟨(R Z2346 u110 110),(R (R (R Z7297 u11 11) u13 13) u75 75),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3506,(R Z7824 u41 41),Z3506,Z3506⟩,Z4556⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4578,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1349,(R (R Z6885 u11 11) u75 75),Z1349,Z1349⟩,⟨(R u48 Z2359 48),(R (R (R Z7302 u11 11) u13 13) u75 75),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3521,(R Z7832 u41 41),Z3521,Z3521⟩⟩,⟨⟨Z344,Z5170,Z344,Z344⟩,⟨(R u96 Z1548 96),(R Z6979 u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u55 (R u49 Z2682 49) 55),(R (R Z7404 u13 13) u41 41),(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩,Z3799⟩,⟨⟨(R Z749 u11 11),(R Z5963 u10 10),(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1822,Z7087,Z1822,Z1822⟩,⟨Z2988,(R Z7524 u41 41),Z2988,Z2988⟩,Z4062⟩,⟨⟨Z1119,(R (R Z6774 u11 11) u75 75),Z1119,Z1119⟩,⟨(R u112 (R u104 Z2061 104) 112),(R (R (R Z7190 u10 10) u13 13) u85 85),(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨(R (R Z3208 u110 110) u128 128),(R (R Z7668 u41 41) u85 85),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩,Z4318⟩⟩,⟨⟨⟨Z175,Z4642,Z175,Z175⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),(R Z6912 u10 10),(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,⟨(R u48 Z2457 48),(R (R (R (R Z7325 u11 11) u41 41) u75 75) u83 83),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3620⟩,⟨⟨(R u104 Z386 104),Z5296,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u32 Z1582 32),(R Z7016 u41 41),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2743,(R (R Z7425 u13 13) u85 85),Z2743,Z2743⟩,Z3849⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z6285 u11 11) u75 75),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1860,(R Z7109 u85 85),Z1860,Z1860⟩,⟨Z3020,Z7555,Z3020,Z3020⟩,Z4122⟩,⟨⟨Z1160,Z6797,Z1160,Z1160⟩,⟨Z2153,(R Z7212 u10 10),Z2153,Z2153⟩,⟨Z3337,Z7746,Z3337,Z3337⟩,Z4378⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4737,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u96 Z1444 96),(R Z6936 u13 13),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u49 Z2579 49),(R (R Z7354 u11 11) u75 75),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3663⟩,⟨⟨(R Z591 u10 10),Z5395,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1645 96),(R Z7044 u10 10),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R Z2783 u114 114),(R Z7456 u13 13),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3877⟩,⟨⟨Z991,Z6726,Z991,Z991⟩,⟨Z1930,(R Z7145 u41 41),Z1930,Z1930⟩,⟨Z3093,(R Z7597 u83 83),Z3093,Z3093⟩,Z4190⟩,⟨⟨(R u32 Z1219 32),(R Z6820 u85 85),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z7254 u10 10),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3432,Z7775,Z3432,Z3432⟩,Z4438⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5067,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z6959 u83 83) u85 85),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R Z2651 u50 50),(R (R Z7376 u11 11) u75 75),(R Z2651 u50 50),(R Z2651 u50 50)⟩,Z3758⟩,⟨⟨(R (R Z692 u10 10) u13 13),Z5582,(R (R Z692 u10 10) u13 13),(R (R Z692 u10 10) u13 13)⟩,⟨(R (R Z1762 u66 66) u114 114),(R (R Z7063 u11 11) u75 75),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u104 Z2885 104),(R Z7482 u13 13),(R u104 Z2885 104),(R u104 Z2885 104)⟩,Z3998⟩,⟨⟨(R Z1038 u83 83),(R Z6756 u10 10),(R Z1038 u83 83),(R Z1038 u83 83)⟩,⟨(R u104 Z1963 104),Z7172,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R Z3152 u121 121) u127 127),(R Z7646 u85 85),(R (R Z3152 u121 121) u127 127),(R (R Z3152 u121 121) u127 127)⟩,Z4258⟩,⟨⟨(R u25 (R u9 Z1260 9) 25),Z6857,(R u25 (R u9 Z1260 9) 25),(R u25 (R u9 Z1260 9) 25)⟩,⟨Z2309,(R (R Z7277 u10 10) u41 41),Z2309,Z2309⟩,⟨Z3467,Z7806,Z3467,Z3467⟩,Z4502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4594,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1354 u89 89),Z6892,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u48 Z2363 48),(R (R (R Z7308 u11 11) u75 75) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3557⟩,⟨⟨Z349,Z5179,Z349,Z349⟩,⟨(R u96 Z1558 96),Z6996,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u55 (R u49 Z2692 49) 55),(R Z7409 u13 13),(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,Z3813⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z6035 u10 10),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1834,Z7092,Z1834,Z1834⟩,⟨(R Z2995 u121 121),Z7531,(R Z2995 u121 121),(R Z2995 u121 121)⟩,Z4078⟩,⟨⟨Z1138,(R (R Z6780 u13 13) u83 83),Z1138,Z1138⟩,⟨(R u112 (R u104 Z2070 104) 112),(R (R Z7196 u10 10) u13 13),(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨Z3234,(R Z7673 u85 85),Z3234,Z3234⟩,Z4334⟩⟩,⟨⟨⟨Z187,(R Z4670 u127 127),Z187,Z187⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z6920 u11 11) u75 75) u85 85),(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,⟨(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R (R (R Z7330 u11 11) u75 75) u83 83),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50)⟩,Z3637⟩,⟨⟨Z497,(R Z5312 u127 127),Z497,Z497⟩,⟨(R u96 Z1603 96),(R Z7021 u41 41),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2750,(R (R Z7431 u13 13) u85 85),Z2750,Z2750⟩,Z3858⟩,⟨⟨(R (R Z932 u66 66) u114 114),(R Z6647 u41 41),(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨Z1873,(R Z7113 u85 85),Z1873,Z1873⟩,⟨Z3033,Z7566,Z3033,Z3033⟩,Z4138⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z6803,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2171,(R (R (R Z7220 u10 10) u41 41) u83 83),Z2171,Z2171⟩,⟨Z3359,(R Z7753 u41 41),Z3359,Z3359⟩,Z4392⟩⟩,⟨⟨⟨Z263,Z4785,Z263,Z263⟩,⟨(R u96 Z1451 96),(R Z6941 u13 13),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u49 Z2589 49),(R (R Z7362 u11 11) u75 75),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3672⟩,⟨⟨(R (R (R Z616 u75 75) u80 80) u108 108),Z5406,(R (R (R Z616 u75 75) u80 80) u108 108),(R (R (R Z616 u75 75) u80 80) u108 108)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z7048 u10 10),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R u55 Z2795 55),(R Z7467 u13 13),(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z3881⟩,⟨⟨Z997,(R Z6735 u83 83),Z997,Z997⟩,⟨Z1942,Z7150,Z1942,Z1942⟩,⟨Z3105,(R Z7603 u83 83),Z3105,Z3105⟩,Z4206⟩,⟨⟨(R u96 Z1235 96),(R Z6828 u85 85),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2243 48),(R Z7259 u10 10),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3437,(R Z7780 u41 41),Z3437,Z3437⟩,Z4454⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z5087 u127 127),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1520 32),(R (R Z6964 u41 41) u83 83),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2661,(R (R (R Z7381 u11 11) u41 41) u75 75),Z2661,Z2661⟩,Z3762⟩,⟨⟨(R Z697 u10 10),Z5691,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R Z1786 u33 33),(R Z7068 u13 13),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u49 (R u25 Z2902 25) 49),(R Z7491 u83 83),(R u49 (R u25 Z2902 25) 49),(R u49 (R u25 Z2902 25) 49)⟩,Z4014⟩,⟨⟨(R Z1064 u17 17),(R Z6761 u10 10),(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1977,(R (R (R (R Z7176 u10 10) u11 11) u75 75) u85 85),Z1977,Z1977⟩,⟨(R (R Z3157 u121 121) u127 127),(R Z7651 u85 85),(R (R Z3157 u121 121) u127 127),(R (R Z3157 u121 121) u127 127)⟩,Z4270⟩,⟨⟨(R u25 Z1267 25),(R Z6863 u41 41),(R u25 Z1267 25),(R u25 Z1267 25)⟩,⟨Z2339,(R Z7284 u10 10),Z2339,Z2339⟩,⟨Z3493,Z7811,Z3493,Z3493⟩,Z4518⟩⟩⟩,⟨⟨⟨⟨Z158,Z4610,Z158,Z158⟩,⟨(R Z1358 u89 89),Z6898,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u48 Z2404 48),(R (R (R Z7313 u11 11) u41 41) u75 75),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3595⟩,⟨⟨Z354,Z5206,Z354,Z354⟩,⟨Z1572,(R Z7002 u41 41),Z1572,Z1572⟩,⟨(R u49 Z2699 49),(R (R Z7414 u13 13) u83 83),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3824⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6123 u85 85),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u104 Z1845 104),(R Z7098 u83 83),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z3005,Z7537,Z3005,Z3005⟩,Z4090⟩,⟨⟨(R Z1142 u85 85),(R (R Z6786 u13 13) u41 41),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u112 (R u104 Z2076 104) 112),(R (R Z7201 u10 10) u13 13),(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7679 u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z4346⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4686,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u32 Z1419 32),(R (R (R Z6925 u11 11) u41 41) u75 75),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u113 Z2516 113),(R (R (R Z7335 u11 11) u75 75) u85 85),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3644⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5338,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1627 32),Z7028,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R Z2759 u50 50),(R (R Z7446 u13 13) u41 41),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3863⟩,⟨⟨Z943,Z6717,Z943,Z943⟩,⟨Z1905,Z7129,Z1905,Z1905⟩,⟨(R Z3049 u121 121),(R (R Z7573 u83 83) u85 85),(R Z3049 u121 121),(R Z3049 u121 121)⟩,Z4154⟩,⟨⟨Z1201,(R Z6809 u83 83),Z1201,Z1201⟩,⟨(R (R Z2184 u108 108) u110 110),(R (R Z7230 u10 10) u85 85),(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,⟨Z3384,Z7761,Z3384,Z3384⟩,Z4406⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4899,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1458 96),Z6949,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u113 Z2604 113),(R (R Z7367 u11 11) u75 75),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3708⟩,⟨⟨Z653,Z5432,Z653,Z653⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7054 u11 11) u75 75),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u55 Z2810 55),(R (R Z7472 u13 13) u41 41),(R u55 Z2810 55),(R u55 Z2810 55)⟩,Z3885⟩,⟨⟨Z1027,Z6740,Z1027,Z1027⟩,⟨(R Z1950 u40 40),(R Z7155 u41 41),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z3118,(R (R Z7615 u41 41) u83 83),Z3118,Z3118⟩,Z4218⟩,⟨⟨(R u96 Z1242 96),Z6843,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2253 48),(R (R Z7265 u10 10) u41 41),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3455,Z7795,Z3455,Z3455⟩,Z4470⟩⟩,⟨⟨⟨Z310,Z5130,Z310,Z310⟩,⟨(R u32 Z1530 32),(R Z6969 u83 83),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2672,(R (R Z7390 u11 11) u75 75),Z2672,Z2672⟩,Z3767⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z5784,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1808,(R Z7073 u13 13),Z1808,Z1808⟩,⟨Z2946,(R Z7495 u83 83),Z2946,Z2946⟩,Z4030⟩,⟨⟨Z1095,(R (R Z6765 u11 11) u75 75),Z1095,Z1095⟩,⟨(R u55 Z1993 55),(R (R (R (R Z7181 u10 10) u11 11) u41 41) u75 75),(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z3180,(R Z7657 u85 85),Z3180,Z3180⟩,Z4286⟩,⟨⟨Z1307,(R Z6868 u41 41),Z1307,Z1307⟩,⟨(R (R Z2343 u110 110) u111 111),(R (R (R Z7293 u11 11) u13 13) u75 75),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3500,(R Z7820 u41 41),Z3500,Z3500⟩,Z4538⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4626,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u25 Z1371 25),(R (R Z6904 u10 10) u83 83),(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨(R u48 Z2408 48),(R (R (R (R Z7320 u11 11) u75 75) u83 83) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3616⟩,⟨⟨(R Z379 u40 40),Z5275,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u32 Z1577 32),Z7008,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u113 Z2724 113),(R (R Z7420 u13 13) u83 83),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3830⟩,⟨⟨Z894,(R (R Z6257 u11 11) u75 75),Z894,Z894⟩,⟨(R u104 Z1851 104),(R Z7102 u83 83),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z3012,(R Z7547 u41 41),Z3012,Z3012⟩,Z4106⟩,⟨⟨(R Z1146 u85 85),(R Z6792 u13 13),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z7206 u10 10),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3328,(R Z7686 u85 85),Z3328,Z3328⟩,Z4362⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4718 u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1426 32),(R (R Z6930 u11 11) u75 75),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2575,(R (R (R Z7340 u11 11) u75 75) u85 85),Z2575,Z2575⟩,Z3654⟩,⟨⟨Z565,Z5361,Z565,Z565⟩,⟨(R u32 Z1639 32),(R (R Z7038 u10 10) u13 13),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2776,(R Z7451 u13 13),Z2776,Z2776⟩,Z3870⟩,⟨⟨(R (R Z960 u3 3) u17 17),Z6722,(R (R Z960 u3 3) u17 17),(R (R Z960 u3 3) u17 17)⟩,⟨Z1922,Z7139,Z1922,Z1922⟩,⟨Z3077,(R (R Z7590 u41 41) u83 83),Z3077,Z3077⟩,Z4174⟩,⟨⟨(R u32 Z1212 32),(R Z6815 u83 83),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2197,(R (R Z7236 u10 10) u85 85),Z2197,Z2197⟩,⟨Z3394,Z7770,Z3394,Z3394⟩,Z4422⟩⟩,⟨⟨⟨Z283,Z4950,Z283,Z283⟩,⟨(R Z1490 u13 13),Z6953,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨Z2645,(R (R Z7371 u11 11) u75 75),Z2645,Z2645⟩,Z3735⟩,⟨⟨(R Z666 u73 73),Z5564,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z7059 u11 11) u75 75),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R Z2866 u40 40),(R Z7477 u13 13),(R Z2866 u40 40),(R Z2866 u40 40)⟩,Z3982⟩,⟨⟨Z1031,(R Z6750 u10 10),Z1031,Z1031⟩,⟨Z1956,Z7160,Z1956,Z1956⟩,⟨Z3130,(R Z7630 u83 83),Z3130,Z3130⟩,Z4238⟩,⟨⟨Z1250,Z6851,Z1250,Z1250⟩,⟨(R u48 Z2260 48),(R (R Z7272 u10 10) u41 41),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3462,(R Z7801 u41 41),Z3462,Z3462⟩,Z4486⟩⟩,⟨⟨⟨Z334,Z5158,Z334,Z334⟩,⟨(R u32 Z1534 32),(R Z6974 u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2677 u114 114),(R (R Z7398 u13 13) u83 83),(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z3774⟩,⟨⟨Z724,Z5848,Z724,Z724⟩,⟨Z1815,(R Z7080 u13 13),Z1815,Z1815⟩,⟨(R Z2968 u50 50),(R (R Z7505 u41 41) u85 85),(R Z2968 u50 50),(R Z2968 u50 50)⟩,(R Z4046 u127 127)⟩,⟨⟨Z1101,(R (R Z6770 u11 11) u75 75),Z1101,Z1101⟩,⟨(R u104 Z2010 104),(R (R (R Z7186 u10 10) u11 11) u75 75),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3189,(R Z7662 u85 85),Z3189,Z3189⟩,Z4302⟩,⟨⟨(R u25 Z1316 25),Z6873,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨(R u48 Z2349 48),(R (R (R Z7298 u11 11) u13 13) u75 75),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3510,(R Z7825 u41 41),Z3510,Z3510⟩,Z4558⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27043 ok27043)
