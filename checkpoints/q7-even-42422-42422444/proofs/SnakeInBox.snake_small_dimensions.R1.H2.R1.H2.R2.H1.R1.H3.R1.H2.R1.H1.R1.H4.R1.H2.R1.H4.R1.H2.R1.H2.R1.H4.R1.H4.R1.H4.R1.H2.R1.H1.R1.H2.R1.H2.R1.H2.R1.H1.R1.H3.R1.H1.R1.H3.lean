import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s9691 : Store4 := (node (node (node (node (node (lf 141837671120900) (lf 1826977) (lf 141837671120900) (lf 141837671120900)) (node (lf 14631256220) (lf 3211543) (lf 14631256220) (lf 14631256220)) (node (lf 1098981675520925844) (lf 765690008958222350) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14497218761) (lf 1107978974741200938) (lf 14497218761) (lf 14497218761))) (node (node (lf 109962438246537) (lf 1639378441399271468) (lf 109962438246537) (lf 109962438246537)) (node (lf 1319057) (lf 3342661) (lf 1319057) (lf 1319057)) (node (lf 1531963) (lf 82470351978518) (lf 1531963) (lf 1531963)) (lf 14027448525)) (node (node (lf 9731956873) (lf 1675407238955171892) (lf 9731956873) (lf 9731956873)) (node (lf 12483674283) (lf 3244397) (lf 12483674283) (lf 12483674283)) (node (lf 12685058205) (lf 4966613030) (lf 12685058205) (lf 12685058205)) (lf 135804250415255)) (node (node (lf 118208171548823) (lf 1056893) (lf 118208171548823) (lf 118208171548823)) (node (lf 16174686383) (lf 17247830054) (lf 16174686383) (lf 16174686383)) (node (lf 1564849) (lf 135247849668646) (lf 1564849) (lf 1564849)) (lf 137453853442267))) (node (node (node (lf 4630683653) (lf 1777873) (lf 4630683653) (lf 4630683653)) (node (lf 1548445) (lf 3227941) (lf 1548445) (lf 1548445)) (node (lf 12819292311) (lf 78072305500174) (lf 12819292311) (lf 12819292311)) (node (lf 1679437) (lf 135247849734214) (lf 1679437) (lf 1679437))) (node (node (lf 5033517067) (lf 17047617742) (lf 5033517067) (lf 5033517067)) (node (lf 2751782919) (lf 3260747) (lf 2751782919) (lf 2751782919)) (node (lf 16845889723) (lf 4563714084) (lf 16845889723) (lf 16845889723)) (lf 50033618231379)) (node (node (lf 14027202705) (lf 1153058410180837560) (lf 14027202705) (lf 14027202705)) (node (lf 15906250925) (lf 3252619) (lf 15906250925) (lf 15906250925)) (node (lf 12819325103) (lf 135247849619494) (lf 12819325103) (lf 12819325103)) (lf 14564384969)) (node (node (lf 84122774184073) (lf 2105585) (lf 84122774184073) (lf 84122774184073)) (node (lf 16174686353) (lf 74771354402824) (lf 16174686353) (lf 16174686353)) (node (lf 9445588753034933305504) (lf 93463454973994) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 14832804045))) (node (node (node (lf 1543626759) (lf 974953) (lf 1543626759) (lf 1543626759)) (node (lf 10671546511) (lf 3244331) (lf 10671546511) (lf 10671546511)) (node (lf 3825639465) (lf 81368558387220) (lf 3825639465) (lf 3825639465)) (node (lf 15906513101) (lf 137447141605446) (lf 15906513101) (lf 15906513101))) (node (node (lf 13691617424) (lf 17047339182) (lf 13691617424) (lf 13691617424)) (node (lf 22542605918217) (lf 3227987) (lf 22542605918217) (lf 22542605918217)) (node (lf 2056379) (lf 93463454760996) (lf 2056379) (lf 2056379)) (lf 1744981)) (node (node (lf 117110136316053) (lf 2072701) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702671) (lf 3391869) (lf 11879702671) (lf 11879702671)) (node (lf 12819292319) (lf 6979895334) (lf 12819292319) (lf 12819292319)) (lf 14564270233)) (node (node (lf 119309428007049) (lf 3260675) (lf 119309428007049) (lf 119309428007049)) (node (lf 1523894) (lf 74772294189064) (lf 1523894) (lf 1523894)) (node (lf 1459212463857246212) (lf 1107978974740922410) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 17114587355))) (node (node (node (lf 4764917767) (lf 974887) (lf 4764917767) (lf 4764917767)) (node (lf 8191210140627843072142) (lf 3408193) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12416639129) (lf 82467935797270) (lf 12416639129) (lf 12416639129)) (node (lf 43435743043599) (lf 1126035154961088582) (lf 43435743043599) (lf 43435743043599))) (node (node (lf 113811198828687) (lf 1153054011597390000) (lf 113811198828687) (lf 113811198828687)) (node (lf 1342097980676988938) (lf 3318163) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 12685107381) (lf 93463454760998) (lf 12685107381) (lf 12685107381)) (lf 64327135043605)) (node (node (lf 1237015) (lf 139105067245805) (lf 1237015) (lf 1237015)) (node (lf 3288719401) (lf 119858981978166) (lf 3288719401) (lf 3288719401)) (node (lf 17114325151) (lf 137447141326886) (lf 17114325151) (lf 17114325151)) (lf 51133398278219)) (node (node (lf 7969822190145161560200) (lf 3350935) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16443187381) (lf 765690004797440014) (lf 16443187381) (lf 16443187381)) (node (lf 12027664488512367419398) (lf 1062942977796161578) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 17114587295)))) (node (node (node (node (lf 2483101701) (lf 1810649) (lf 2483101701) (lf 2483101701)) (node (lf 14631256222) (lf 3277079) (lf 14631256222) (lf 14631256222)) (node (lf 1499191) (lf 78070829072398) (lf 1499191) (lf 1499191)) (node (lf 1486230763086635018) (lf 6979895364) (lf 1486230763086635018) (lf 1486230763086635018))) (node (node (lf 109962438312073) (lf 132507057627309) (lf 109962438312073) (lf 109962438312073)) (node (lf 1315075283132653572) (lf 3342663) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1548475) (lf 1098960780235685910) (lf 1548475) (lf 1548475)) (lf 14027432137)) (node (node (lf 11879456911) (lf 136356019486902) (lf 11879456911) (lf 11879456911)) (node (lf 1417261) (lf 3285391) (lf 1417261) (lf 1417261)) (node (lf 16980091061) (lf 5503483942) (lf 16980091061) (lf 16980091061)) (lf 122060287959190)) (node (node (lf 100066162573463) (lf 1056889) (lf 100066162573463) (lf 100066162573463)) (node (lf 11879686313) (lf 17247830086) (lf 11879686313) (lf 11879686313)) (node (lf 1548473) (lf 6979993638) (lf 1548473) (lf 1548473)) (lf 14832853205))) (node (node (node (lf 4630814725) (lf 1777825) (lf 4630814725) (lf 4630814725)) (node (lf 1810589) (lf 3309861) (lf 1810589) (lf 1810589)) (node (lf 16577454263) (lf 1107963581578412046) (lf 16577454263) (lf 16577454263)) (node (lf 44535388921925) (lf 129749620686918) (lf 44535388921925) (lf 44535388921925))) (node (node (lf 13758734493) (lf 17047617710) (lf 13758734493) (lf 13758734493)) (node (lf 3154436103) (lf 3293515) (lf 3154436103) (lf 3154436103)) (node (lf 16845889723) (lf 4697931812) (lf 16845889723) (lf 16845889723)) (lf 185823237144659)) (node (node (lf 7674638256168252850312) (lf 139654890217658) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 15906349229) (lf 3424633) (lf 15906349229) (lf 15906349229)) (node (lf 12819325087) (lf 137447141310502) (lf 12819325087) (lf 12819325087)) (lf 14564368585)) (node (node (lf 119307280507029) (lf 3162371) (lf 119307280507029) (lf 119307280507029)) (node (lf 12550856885) (lf 74771488620552) (lf 12550856885) (lf 12550856885)) (node (lf 46734412161093) (lf 93463454990378) (lf 46734412161093) (lf 46734412161093)) (lf 14832738461))) (node (node (node (lf 2617368583) (lf 860231) (lf 2617368583) (lf 2617368583)) (node (lf 14966579351) (lf 3309867) (lf 14966579351) (lf 14966579351)) (node (lf 8120639541) (lf 81368826822676) (lf 8120639541) (lf 8120639541)) (node (lf 15906611405) (lf 1126029657402867782) (lf 15906611405) (lf 15906611405))) (node (node (lf 13691617436) (lf 1974385) (lf 13691617436) (lf 13691617436)) (node (lf 57727112241189) (lf 3277139) (lf 57727112241189) (lf 57727112241189)) (node (lf 16845856939) (lf 6979895332) (lf 16845856939) (lf 16845856939)) (lf 64327135158341)) (node (node (lf 98966516727957) (lf 68727732084845) (lf 98966516727957) (lf 98966516727957)) (node (lf 11745452175) (lf 3416479) (lf 11745452175) (lf 11745452175)) (node (lf 17114325175) (lf 129749620408358) (lf 17114325175) (lf 17114325175)) (lf 16711884953)) (node (node (lf 6789122479188201341064) (lf 3293443) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1482805) (lf 74773770584072) (lf 1482805) (lf 1482805)) (node (lf 5839069255) (lf 1125993373518839850) (lf 5839069255) (lf 5839069255)) (lf 14967070879))) (node (node (node (lf 4765048839) (lf 581671) (lf 4765048839) (lf 4765048839)) (node (lf 1319071) (lf 3178821) (lf 1319071) (lf 1319071)) (node (lf 12416622761) (lf 82468070014998) (lf 12416622761) (lf 12416622761)) (node (lf 14027448463) (lf 129749620686922) (lf 14027448463) (lf 14027448463))) (node (node (lf 95668115996815) (lf 2007157) (lf 95668115996815) (lf 95668115996815)) (node (lf 1342104577746755594) (lf 3408225) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 12685107373) (lf 93463991631910) (lf 12685107373) (lf 12685107373)) (lf 134155184308437)) (node (node (lf 10256632915856673923078) (lf 139105067180221) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 11879702701) (lf 4697931809) (lf 11879702701) (lf 11879702701)) (node (lf 499769) (lf 5503533094) (lf 499769) (lf 499769)) (lf 52232909905995)) (node (node (lf 12550660253) (lf 3449251) (lf 12550660253) (lf 12550660253)) (node (lf 12685058197) (lf 78070023503886) (lf 12685058197) (lf 12685058197)) (node (lf 1646665) (lf 1098971775351996458) (lf 1646665) (lf 1646665)) (lf 106390194915959185433296928)))) (node (node (node (node (lf 4630585349) (lf 1810641) (lf 4630585349) (lf 4630585349)) (node (lf 1286173) (lf 3178789) (lf 1286173) (lf 1286173)) (node (lf 12416639127) (lf 1098956382189174798) (lf 12416639127) (lf 12416639127)) (node (lf 1486237360156401674) (lf 6979928134) (lf 1486237360156401674) (lf 1486237360156401674))) (node (node (lf 2885804043) (lf 138554573168812) (lf 2885804043) (lf 2885804043)) (node (lf 1315079681179164676) (lf 3162443) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 16845873339) (lf 1125982378402562070) (lf 16845873339) (lf 16845873339)) (lf 16174948557)) (node (node (lf 114908697059465) (lf 113643749955258445145505848) (lf 114908697059465) (lf 114908697059465)) (node (lf 59926403964965) (lf 3178869) (lf 59926403964965) (lf 59926403964965)) (node (lf 4228341807) (lf 6979878950) (lf 4228341807) (lf 4228341807)) (lf 5973401673)) (node (node (lf 117659959279767) (lf 2105599) (lf 117659959279767) (lf 117659959279767)) (node (lf 11879686289) (lf 137447141326881) (lf 11879686289) (lf 11879686289)) (node (lf 1548465) (lf 137447141605414) (lf 1548465) (lf 1548465)) (lf 14832853197))) (node (node (node (lf 1006706695) (lf 1712289) (lf 1006706695) (lf 1006706695)) (node (lf 14832345237) (lf 3326245) (lf 14832345237) (lf 14832345237)) (node (lf 16577388695) (lf 81366410887188) (lf 16577388695) (lf 16577388695)) (node (lf 51132458688581) (lf 134148204068934) (lf 51132458688581) (lf 51132458688581))) (node (node (lf 11544002704) (lf 16107815086) (lf 11544002704) (lf 11544002704)) (node (lf 3691307015) (lf 3342667) (lf 3691307015) (lf 3691307015)) (node (lf 1532075) (lf 4966367268) (lf 1532075) (lf 1532075)) (lf 185823505580115)) (node (node (lf 10182836931263069331460) (lf 138555311210682) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1062952877965025450) (lf 3187075) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 17114325179) (lf 4966629414) (lf 17114325179) (lf 17114325179)) (lf 16711885013)) (node (node (lf 101715094462601) (lf 3227907) (lf 101715094462601) (lf 101715094462601)) (node (lf 1491124) (lf 765686708410073096) (lf 1491124) (lf 1491124)) (node (lf 1459208065542299652) (lf 93463991861290) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 14967070935))) (node (node (node (lf 4764852231) (lf 860199) (lf 4764852231) (lf 4764852231)) (node (lf 12819095695) (lf 3326251) (lf 12819095695) (lf 12819095695)) (node (lf 12416639157) (lf 81370840088596) (lf 12416639157) (lf 12416639157)) (node (lf 129757137731789) (lf 1108019656671526982) (lf 129757137731789) (lf 129757137731789))) (node (node (lf 43433863536647) (lf 16175177937) (lf 43433863536647) (lf 43433863536647)) (node (lf 57727112224777) (lf 3293523) (lf 57727112224777) (lf 57727112224777)) (node (lf 8389107771) (lf 93463052107814) (lf 8389107771) (lf 8389107771)) (lf 46734814781461)) (node (node (lf 116558702772373) (lf 114852675792889672658288700) (lf 116558702772373) (lf 116558702772373)) (node (lf 12819226767) (lf 116559910174766) (lf 12819226767) (lf 12819226767)) (node (lf 12819226783) (lf 134148203790374) (lf 12819226783) (lf 12819226783)) (lf 9150562459341049888920)) (node (node (lf 7969822190145161576596) (lf 3318163) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 64324987297813) (lf 1098953083654291464) (lf 64324987297813) (lf 64324987297813)) (node (lf 4899528711) (lf 93463991894058) (lf 4899528711) (lf 4899528711)) (lf 14967038111))) (node (node (node (lf 92369178460297) (lf 66527500509225) (lf 92369178460297) (lf 92369178460297)) (node (lf 1319069) (lf 3227973) (lf 1319069) (lf 1319069)) (node (lf 12416622745) (lf 82470351716374) (lf 12416622745) (lf 12416622745)) (lf 14966972559)) (node (node (lf 113260302041231) (lf 1675407239156768852) (lf 113260302041231) (lf 113260302041231)) (node (lf 1342104577880973322) (lf 3440993) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 12685107357) (lf 93465468026918) (lf 12685107357) (lf 12685107357)) (lf 1761367)) (node (node (lf 10256777044239291965446) (lf 17114816759) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11879702697) (lf 8657616934) (lf 11879702697) (lf 11879702697)) (node (lf 96718788214909369626001440) (lf 6979928102) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 67626072694859)) (node (node (lf 12483543196) (lf 3293461) (lf 12483543196) (lf 12483543196)) (node (lf 16443220149) (lf 78072305205262) (lf 16443220149) (lf 16443220149)) (node (lf 57729259987013) (lf 1125993373518872618) (lf 57729259987013) (lf 57729259987013)) (lf 1827033)))) (node (node (node (node (lf 2483200005) (lf 1810593) (lf 2483200005) (lf 2483200005)) (node (lf 1286293) (lf 3195173) (lf 1286293) (lf 1286293)) (node (lf 16577405111) (lf 1125977980356050958) (lf 16577405111) (lf 16577405111)) (node (lf 1486237360290619402) (lf 6979993670) (lf 1486237360290619402) (lf 1486237360290619402))) (node (node (lf 5033287691) (lf 138554371571884) (lf 5033287691) (lf 5033287691)) (node (lf 1315079681447600132) (lf 3244363) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1564859) (lf 93461307244580) (lf 1564859) (lf 1564859)) (lf 14027432081)) (node (node (lf 11879456905) (lf 136905775325369) (lf 11879456905) (lf 11879456905)) (node (lf 11879686315) (lf 3309941) (lf 11879686315) (lf 11879686315)) (node (lf 12819325111) (lf 129749620391974) (lf 12819325111) (lf 12819325111)) (lf 14564384981)) (node (node (lf 1253401) (lf 2105593) (lf 1253401) (lf 1253401)) (node (lf 16174686377) (lf 74769341120520) (lf 16174686377) (lf 16174686377)) (node (lf 1515697) (lf 93463186538538) (lf 1515697) (lf 1515697)) (lf 14832853149))) (node (node (node (lf 2617319431) (lf 9445732885817342951584) (lf 2617319431) (lf 2617319431)) (node (lf 1302559) (lf 3162411) (lf 1302559) (lf 1302559)) (node (lf 1107989974287310998) (lf 81368424169492) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 59928551710789) (lf 135247849914438) (lf 59928551710789) (lf 59928551710789))) (node (node (lf 13691486352) (lf 139654084542638) (lf 13691486352) (lf 13691486352)) (node (lf 1384489) (lf 3162451) (lf 1384489) (lf 1384489)) (node (lf 16845856939) (lf 6979633188) (lf 16845856939) (lf 16845856939)) (lf 185823505596499)) (node (node (lf 10182981059645553156100) (lf 139654822838458) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 25841409253391) (lf 3219847) (lf 25841409253391) (lf 25841409253391)) (node (lf 12819292335) (lf 5503500326) (lf 12819292335) (lf 12819292335)) (lf 14564368537)) (node (node (lf 101715094446217) (lf 3252619) (lf 101715094446217) (lf 101715094446217)) (node (lf 1523892) (lf 765686710423339016) (lf 1523892) (lf 1523892)) (node (lf 1459212463588810756) (lf 93465468256298) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 14967070927))) (node (node (node (lf 2617434119) (lf 974919) (lf 2617434119) (lf 2617434119)) (node (lf 14966579343) (lf 3350935) (lf 14966579343) (lf 14966579343)) (node (lf 12416639145) (lf 81370840350740) (lf 12416639145) (lf 12416639145)) (node (lf 1695823) (lf 1126034055449444422) (lf 1695823) (lf 1695823))) (node (node (lf 113810124972175) (lf 16175177905) (lf 113810124972175) (lf 113810124972175)) (node (lf 12349472937) (lf 3342675) (lf 12349472937) (lf 12349472937)) (node (lf 8389107765) (lf 93463186325542) (lf 8389107765) (lf 8389107765)) (lf 64327135158293)) (node (node (lf 116560313417877) (lf 114852675792889672121417788) (lf 116560313417877) (lf 116560313417877)) (node (lf 855780697969082510) (lf 119858445107246) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 17114325167) (lf 135247849635878) (lf 17114325167) (lf 17114325167)) (lf 1794139)) (node (node (lf 7969822190145161576584) (lf 3326211) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416622741) (lf 675618016410648590) (lf 12416622741) (lf 12416622741)) (node (lf 5839052807) (lf 93465468289066) (lf 5839052807) (lf 5839052807)) (lf 14966972575))) (node (node (node (lf 109961364504713) (lf 1639371844329504812) (lf 109961364504713) (lf 109961364504713)) (node (lf 1319065) (lf 3293509) (lf 1319065) (lf 1319065)) (node (lf 16711622809) (lf 82468875583510) (lf 16711622809) (lf 16711622809)) (lf 122059751022734)) (node (node (lf 113261375783055) (lf 1675405039931916340) (lf 113261375783055) (lf 113261375783055)) (node (lf 12483657899) (lf 3178861) (lf 12483657899) (lf 12483657899)) (node (lf 12685058221) (lf 4698177574) (lf 12685058221) (lf 12685058221)) (lf 47834326425623)) (node (node (lf 100615985504407) (lf 9445881521099733975230) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879702673) (lf 17247551526) (lf 11879702673) (lf 11879702673)) (node (lf 1564857) (lf 129749620441126) (lf 1564857) (lf 1564857)) (lf 16846151899)) (node (node (lf 14631026844) (lf 3326229) (lf 14631026844) (lf 14631026844)) (node (lf 16443154581) (lf 765690006676520974) (lf 16443154581) (lf 16443154581)) (node (lf 57729259970569) (lf 93465468354602) (lf 57729259970569) (lf 57729259970569)) (lf 1827025)))))
set_option maxRecDepth 524288 in
private def p9691 : Prog := (q (q (ReplayFast.packedGroup 6 0x27c15182ad02f205ca07cc0f901fa05a2046c08d04a20af41344295863a084c18d427581f2041c0764225861a0c3c19441c1810e00b20d4c02507e9061e12c8224801b000c006417d83fa080c0f04125824a092a073c21b070502de07380b682a305440b4412b86520cbc0be832a811b06dc07a8274807307dc01c808c81c303fc1f64079852a08c407083ea80c70b4c03181c100f1010e048804302d204ac1db404381a2010c01d417982f206a40c341ef83de06841064317839a0c5a177c07f05de02021efc0ef07c609da04dc2cb01360f7a127c129049e054c078415782ae097a1eac1f103c1037e07480de85df052c04c42e383d2068c1064149827205240b442df8122018a029c08700a504be00583ba816702c405982ee8147028c05d409b813604ba15fc09b07f1064604d81908197026c065427781360b7a095c09b0255083e04d8276841b026c1074169813605a2105c10d01e1081e0cc82c2830b07740c2420183ba0f520aac1bf00320afa04ec1970521026e1068201013a082c04d82e2813b080404d809d040e0a640f0413383c201fa06fc0df045d04be08a813302aa04ba1fdc10701ee03b209ec0ed01de045c09e4193832602e21fcc1e303e2083a1fbc105023a018a1c8c07d02a203c21c7c08700fd0cf619b8213067906e60dc808286af021c03e421186a208441ab4365842a0e3a113c259044d008e0e7802284a309440618226862f071c12142f984260d92141c215072109c6014818680bb09c4141805c851f00a401382f8843f085418b4193851e087a0c8c19103250fd606280b887bb09241d383ba870f08541b7435d842a0e1a03ac07502e1013e042804e83f708541c241d3808200ba0dcc1d3049d06ae109835c82ef06e40fd4175836a05d404f81aa82eb05dc0ba83dc86ff084c1bf430d8016002418643f38436084c1a243f1808200721dfc0410059094e12983be85cf086c109832e80e701cc00e407585ce0a72039c07300ea074401041938326083a1f7c21907dd05060438054809704fc0664033828204fc0198165028204fc025802c83f7002c0fd429b821a0b2a0aac14f05bd00ce01981a7005902360aa809880af023402b421d81be012a065c0cb019205a20fdc285053607ec052816f043a08fa0d5c00902e70adc15081ab02e605ba1f7c21506150f7e09680ee85fb086c17e41ad856606b217ec21305f909b6013826c83f305640fc41d382b20f7a08fc11f03a50fb608680ec87d7053c06b43e984ba093a0d7c1bf035d034e09180ee8183034c06043e781760ed61da80a687cb096412641f983f2097a1f1c0ef022a03c21f0c1b503590f66069812e87ab06d41ea43a180160e82136c01503320f6413641f5831606340fa43df83f202621eec1ab076605ba1edc1b307a908e6114823101c208e2153c1dd054d0f6614482c287af07dc0fc823087ab05c41d981ac8493063c0c141d383a609221e9c033005e039402543c180ae015408e807685bf0b7c1e042e385be0b8a095c2df025509de16f8276827b0b7c09e420f85be083a0b4c2df02d10a7e0b8829f058d0af615e81ac826704cc05f43d1818a0b021e7c12d01e10aae155828a82db002c0b643cd836605ba1e5c08700650f26142826e878f002c0b843c582da0e9c0c143a1874205b2167c00b059d060e0148182878704b406042c583ba0b12178c00f05e10576168815c878304fc06d8168877f06cc12043bd834a08e2173c2890309001600282e68777063c0b843ab83ae06241d54001800205c2187c007061d0ee6021802c858b0b140d743b7811201f21d8c13105690a9e0c382a703590b8e03f809d0116083a170c00b00060ba2000c29b00010a5e10c8296801b003413942cd812200ea095c125025605a2164c15101310b1615383aa858309b4000839f050a02ec053812104fd0af61d8828a857706cc0d542b9826203ba15ac08701010a5e10b821106a109fe07980ee84fb021c02b427782360ad2122c26304890956130825484af098412b409f852e027a135c29704fd099e15c827c84cb0b2416041fb859a0b120fac2bd03f5028615d81fa800309ac000409f84ee0002030c1f500c1012e050804a8133026c04c4079813e01e203ac09f00e90926133824884bf099412f427184e2000216fc2e305be084c17042e38436085417142d381220192149c0290525018604f806101310b3e0b882cf01490b4616982d0875b002c0b883a185420a3405342cf85160a7e15c829e859704c407842c3804e060a15fc1af0567000415982c304e10a66098807c84d303d41d0414783ba06b209ec09d027a051c0b4423984d208e20aec29902b909ee13d82ca85030b3c14042b5827e038c0b44073813e01ca149c183052602ea03bc09f00ed0a9e14482b0825f04bc060429584ba08a213ac1ad056a090413a82c6851f0a3c16682be85070b0c1414291875a061a136c26d000109e613c829484e7000413a827285130b24153426f8016029a051c291014609bc144428d84f20a321dac285051d0ece14d82ae874700041d180a687630ae415a43af85860aca142c2cd05090eb600082a7059209b21d5c02903090ea600580a285270a4c155c2b905550e9e152829b859a0a6a01fc041007d0e96052800107470a14166826a8743001c053439f85920a421cec041003d) (q (ReplayFast.packedGroup 6 0xb0c152828504de066a00cc01d00f20104166803f0076065c0fb80950056059c00c812100f6074c1dc81890342030c07180cb0042050c0ca817b01b2015c0798013003e0a4c19a83a1064d007e19683a106810066015816702ca0074020803b012a023c01f8197059a01e407880ef020603cc01c80850116021c0808073015e083c0188189034206540c3803d02f6007c0338013052a089409580a5050e0a2c140826700b6013400c8310807b01e401e8013052a089419e804702fa06fc19f4047878a01160d5834c807b00f4000815e807b0d0c112835b078a0cea01cc1670102074c1dc81e50342032c0ca402b803a010401d8095005603bc1f18169011204fc1df402b803a010401d8095007e07dc16680790262048c03d816903a60efc0668191044608ac03881f9073a041c12381c30485007603c80a9003a059c0b183e301ae04c401e80d5008e033402281d300fe06441118091007201c411483f10056045c0764045815201e40b380d7007a0f8c0458044808f02a403c816701ae00f402083e3006200b40f5804580f6011403883f1013a04f200ec0a900f2007406b8169024602241ef83be803b037402380db003a008401881d1027102a60a7812681470bf417d40a184360bfa04fc34f07b60d52012c025051e0ce2046c361042e0d32036c189053d01a602c818a80c70614103836c8037084c1b14011802a004418d4017862202341aa4013800206da007c1b507c20ecc09a4001831a039c10d8159034600a4000800b00b2003c07f8069024209f40d88013015202ac05180a1028e077c0d381290725004e02c81570351003e01480010016016400780a9015602840ea81b5028e077c00d8063034d003e014800b00b2027c15b81d5036a051c0d44001831a086402c80010026003c00b80ad00da02f41cb8395060a0bd419181dd01aa043416c40bd815602a4014800b00b202840d982bb028e06f40ef801b0236069a050c2b1055e0e7c1428149017901b600b821903b2072c1c4831f0082043403640018052085410c805903460e34005809f05420adc13982c705760f340d981c5028e06b4000812f05ca076c050404b80de021c1e5802f008e012a037c0f501ee01bc0294063821a082c031813701a104a6043815d025103d6069808702ba05a4065818080970334025813b01dd01b603680f081ab03d401e81e080db04dc03640d1808201b203ec0cb044d01b606882df00da01f2068c0d5029501f60b480d105990116106804500f904a61fd80d3010e053201ec041033a00f2084c129021203c20a8c12d079e0f8c0a841e7825a020200dc01b002e0c920efc01b00260c1a0ecc01b05e1075610d821e824f049c07840738076024403941cb8036072a073c21501cd072e0098302836f086c1c341a984360a0a0d3c21904360e620c5c2e70656056610a81588303011c0e04177818a0f9a07ec0270332005404f80fd04d905ae0cc802702d505ce0b28100824b096c092415f86fe0db20a1c04100e504160a1817281f3057c0b3810501f105d6004817481f303e4076406387da043404883f701fe018a08dc10d05a503d60f281e703a50016170800506510036127800c817f03d40bb409d81ba046a046c1b7011901e61e780bf029e0f0a02cc07907b2060410a821b013a005c02c8079034e0ae409883e301e60dbc01481a9002e069c0c583a4835301041d283a3015e030c0e08072834f002c1c1418b81620bca0c0c21b0302085414d832082df05740a6c0cb0299010e16582b9022a042402140cf84360daa04ec21b070901e610a80790016039a03cc1a9013a085409882cb01360c2418082970616082c12e83e905ee01e40eb81ca813b026c15c80f3042a062c04e80cf043605bc1c5409d81360ae407982cb002608540c580270262086404e838083170e6c1bb81a7031507261f283ab044d06a615c82cb022a04c40d4820b04ba0fa412581df04b207220d4c18d03520fba0e4c2c904b60d5c08041a984360b2c00980270262026c0c0809d84ba0fa403c81d70139063610d81fa81430634050418383060e9c0b8416f82de069e06283b48347086c1ae416d82da0f1c0bd81b103a9061e07c8237030d042e085812901e1062e06781a8830308641b2417384b204020b5c01503ba0a420adc189059d055e01482b3028d025e07983ec807b025c01e404f809e020201bc1a70439007e01b801e8273068c0c040a3818a028a09bc0f1027203b2089c23902ae097c1168161077901a607f80ee80ab01a402a40d381f6034a050c16b031607d4050827b05a204dc122815b0226095c1204137847e08f409b825682d70984131823c81fb03f40b581728293048413f80a48237046c0a4411d823a09da0e1c1c903850036078824d01de050c08a81688007000c006828a8297052c01d41cb832e005c05c417d866a0d041a182c5069502d60e582be800702d400180a482df00a41fa415d824e0e420a2c17d022104d6005816e822307940f740d983960b8a05cc0290521029e005818f018a00a403a83bb03b20a74150839f04ca0a3405d80b904420ea4053814501b204d412a811102b909460d381948337086c1b34179843608641b841598666086c197407d807a067403e414d877205a203ec19b041900ae107814d02b200ac03e40bf825a0f0c1ef80be81fb) (ReplayFast.packedGroup 5 0x3fc07d80f7010e06ec0ae820902d206540114003828203fc0dd80170316028c00c802501e6021c10483d3000a062400882e900060d12008c141039a071c0c580170146006401281b102da01d414e8289040e00441a74017810e000400c801701a6057401080f301ee03fc0b480230312007c0a081b103d206ec104819500de062c05982ce803f034c043815d004203dc0b48051003e0ee4006806900620f0410181fd03c20bba018c021010e034c0ae80f702d2007c1dc8069038203a4011800d006e00c40f2814503c207c41174031803e0034069808702ba03dc0b481c100920ee40748023006e01fc049819f0459007e02880d3010e057407b8169004606240798019019200bc16580310406079400f40318312021c00c819503fe08240f0801f80fe00ac048801f031500be028808701d60ad41ab81e500be0654104802b801a0f02011c08700450086043815d01a603b4029811902d20084011c02f01ca0f2a010c0870032007403f82b904fa078c0f081ff00a6073c0dd80ed023200040ca806f00ee03840bc401d81da014c08c827d039e017c00680768033021c04d812d03ce0d5c0f981e103c6079413e83cb01f6031c0a840178002066a00ac009040100460eb83b106b20774022400d80f2007400c818b0026028c012800d06b60d041a6800b002a023400881d7002e03c4105808302060a5404781bf00b9005e03c80a3004a02341a0800b069a0ce41ad812102ea0c4c043806f00fe0d7c1eb8177012e0bba008c0190316004c03c80a3004a0034046834100160d341ad817502aa0c4c14a80870096038402a810d03d20c5c0dd400d80f2006400980a3004a062c0088343066a0cfc0cc800d068e085c0628349002e09c415482ad075e09e405d8121041606bc18c401783ae07741a58131053606e2006c0190026028c008833f033200541a18079004a01bc112816b05220d2c0eb82b902620f8c006401180f2006400980a3004a062c00e800b00560d3c19b802106a601bc18881b50046060c153818906b20ae409883e3001a075c05c80170022089c08480ca801b00341f28172804701e419b834f032e08b411b802303ae07741ac81310019008e0cb822d046a08c41a78311036a002c03a8189002e00c401a801105ae0b5407c80b5057e02dc01140318582055c061822706b1008603c83370016063c0628021032e08b41198193006a0f42010c00b07ba00840d881b501e609f4188402b8032062c0058013014603f4013c0130035008612480c507920a92009c0790025007e03480010186033c0508027003e06641b3837304de0aac031401f8002028406780c30002))) (q (ReplayFast.packedGroup 4 0x92c0a98009021e003415c82cb022a032c021818700660402004c2b905960454065825d030e04940804005836a0024002809f03ae07740b88359054209ac15c813101e6013a002c23b05b60b740da832b078e005414e835905120ae4098809b01e60cdc1d680a7018607241a9400385f20d62000c0190006021c002800b01e603dc07d80ff008a00040ae806f06620da41ba837b02d20bb40d980230162056a005c00300420112002c003010e011400080d302ba0cc41bc836906ea0164010800b06fa03cc07b80ff02d20dec0118253036601b2001c0050006014c04380d302ba03b408c8168800b000c13e802303d2059c0b08053039e0ae400e838f022207841ea81ff032a032c06f81c08007021c07b80fb02ba05a401181610006021c0028203041207f4035801101320ee40648194802307f41018299026500160018051010e001403f8011001a02441e0401181fe000c02880050762021c03f82b501d6058403080110126064400b8205033e047c1218112802f06440b0820d04a206840d2802d023a08b2008c08700550016001800503e60d5c07581ed03fe07940288087032a01bc03283c0800b07940f08191005e0b2a001c141000a00340014005803203ec07b808703d20f2c011815d01960332001c14101f603dc043800302de) (q (ReplayFast.packedGroup 2 0x5ac051812d018100161a78045067e00041888005031e00241a9400b8426000418a4009867e0004188800503120024005835480130cfc0008311036a00241ac8147055e0cac05f83508017084400583590656011400681dd05d60004188800f02fe0d42005c10b04ea01f2004c001059604c415c8115020a) (ReplayFast.packedGroup 1 0x400980048003086c00180270426086c000831507e6086c0ba80290089000e19e800300360012001c18b000a000c003800a8007026c0228003000a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9691 : (runProg 5 (evenMask 217) (s9691,get4 s9691 0) p9691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  intro h9 h50 h51 h57 h66 h67 h70 h73 h77 h82 h83 h89 h116 h119 h121
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u77 (R u70 (R u65 Z225 65) 70) 77)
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
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u81 81)
  have u98 := (R u113 (R u97 (R u65 Z1695 65) 97) 113)
  have u99 := (R u113 (R u97 (R u65 Z1701 65) 97) 113)
  have u101 := (R u113 (R u97 (R u65 Z1704 65) 97) 113)
  have u105 := (R u113 (R u97 (R u65 Z1705 65) 97) 113)
  have u114 := (R u113 (R u97 Z2509 97) 113)
  have u117 := (R u113 (R u97 Z2516 97) 113)
  have good : Claims4 f s9691 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u112 Z2476 112),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u77 (R (R Z669 u69 69) u73 73) 77),Z3424,(R u77 (R (R Z669 u69 69) u73 73) 77),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,⟨(R Z1359 u82 82),(R Z7112 u116 116),(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨(R (R (R Z1865 u98 98) u99 99) u116 116),(R Z7676 u116 116),(R (R (R Z1865 u98 98) u99 99) u116 116),(R (R (R Z1865 u98 98) u99 99) u116 116)⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z2759 u50 50) u53 53),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u112 (R u96 Z823 96) 112),Z3641,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1466,(R (R Z7364 u99 99) u116 116),Z1466,Z1466⟩,(R u112 Z2058 112)⟩,⟨⟨(R u70 Z380 70),(R (R Z2971 u50 50) u57 57),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z3813,(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨(R u96 Z1557 96),(R (R (R Z7589 u83 83) u98 98) u101 101),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2225⟩,⟨⟨Z545,(R u48 (R u32 Z3280 32) 48),Z545,Z545⟩,⟨(R u96 Z1236 96),(R (R Z6428 u83 83) u116 116),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u96 Z1645 96),(R (R Z7610 u83 83) u101 101),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R (R Z2342 u101 101) u105 105)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u112 Z2481 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u77 (R u70 Z705 70) 77),Z3491,(R u77 (R u70 Z705 70) 77),(R u77 (R u70 Z705 70) 77)⟩,⟨(R u89 Z1398 89),(R (R Z7146 u101 101) u116 116),(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z1924,(R (R Z7780 u99 99) u105 105),Z1924,Z1924⟩⟩,⟨⟨(R u1 Z213 1),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u51 Z946 51),Z3666,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R u89 Z1505 89),(R (R (R Z7491 u82 82) u83 83) u98 98),(R u89 Z1505 89),(R u89 Z1505 89)⟩,Z2084⟩,⟨⟨(R u70 Z395 70),(R Z3104 u116 116),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R u70 Z1137 70),Z3854,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u96 Z1600 96),(R (R Z7595 u83 83) u98 98),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2273 112)⟩,⟨⟨Z593,(R u112 (R u96 Z3310 96) 112),Z593,Z593⟩,⟨(R u96 Z1247 96),(R (R Z6808 u83 83) u98 98),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u96 Z1658 96),(R (R Z7644 u98 98) u101 101),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u112 Z2385 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u51 (R u49 Z2577 49) 51),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u77 Z761 77),Z3521,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u32 Z1424 32),(R (R Z7218 u83 83) u99 99),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u70 Z1966 70),(R (R Z7786 u99 99) u116 116),(R u70 Z1966 70),(R u70 Z1966 70)⟩⟩,⟨⟨(R u70 (R (R Z296 u66 66) u69 69) 70),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u70 (R (R Z296 u66 66) u69 69) 70),(R u70 (R (R Z296 u66 66) u69 69) 70)⟩,⟨Z992,Z3701,Z992,Z992⟩,⟨(R u89 (R u77 Z1511 77) 89),(R (R Z7504 u82 82) u101 101),(R u89 (R u77 Z1511 77) 89),(R u89 (R u77 Z1511 77) 89)⟩,Z2136⟩,⟨⟨Z501,Z3158,Z501,Z501⟩,⟨(R u119 Z1184 119),Z3874,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u96 Z1604 96),(R (R (R Z7599 u83 83) u99 99) u116 116),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2286 112)⟩,⟨⟨Z611,Z3323,Z611,Z611⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R Z6849 u99 99) u105 105),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z7658 u99 99),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,(R u112 Z2430 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u51 (R u49 Z2590 49) 51),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z775,Z3615,Z775,Z775⟩,⟨(R u96 Z1445 96),(R (R Z7322 u83 83) u98 98),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z1990,(R Z7796 u99 99),Z1990,Z1990⟩⟩,⟨⟨Z346,(R Z2892 u116 116),Z346,Z346⟩,⟨(R (R Z1065 u17 17) u53 53),Z3756,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R u96 Z1546 96),(R (R Z7570 u83 83) u101 101),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2156⟩,⟨⟨Z512,Z3189,Z512,Z512⟩,⟨(R u32 Z1206 32),(R u97 Z4496 97),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u96 Z1608 96),(R (R Z7604 u83 83) u99 99),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2300⟩,⟨⟨Z617,Z3328,Z617,Z617⟩,⟨(R u89 Z1337 89),(R Z7095 u83 83),(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R Z1787 u33 33),(R Z7662 u101 101),(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R u112 Z2437 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u112 Z2477 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u77 (R (R Z670 u69 69) u73 73) 77),Z3427,(R u77 (R (R Z670 u69 69) u73 73) 77),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨Z1360,(R (R Z7138 u99 99) u105 105),Z1360,Z1360⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R (R Z7735 u98 98) u99 99) u116 116),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),Z2776,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R Z906 u17 17) u50 50),Z3651,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u89 (R u77 Z1498 77) 89),(R Z7367 u99 99),(R u89 (R u77 Z1498 77) 89),(R u89 (R u77 Z1498 77) 89)⟩,(R u112 Z2067 112)⟩,⟨⟨(R u70 Z382 70),(R (R Z3049 u115 115) u121 121),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1095,Z3823,Z1095,Z1095⟩,⟨(R u96 Z1558 96),(R (R (R Z7590 u83 83) u98 98) u105 105),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R (R Z2237 u99 99) u105 105)⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R u48 (R u32 Z3283 32) 48),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1238 96),(R (R Z6580 u99 99) u116 116),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u96 Z1648 96),(R (R (R Z7612 u83 83) u105 105) u116 116),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u112 Z2375 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u112 Z2483 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u77 (R u70 Z706 70) 77),Z3495,(R u77 (R u70 Z706 70) 77),(R u77 (R u70 Z706 70) 77)⟩,⟨(R u89 Z1399 89),(R Z7161 u116 116),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z1925,(R (R Z7782 u99 99) u116 116),Z1925,Z1925⟩⟩,⟨⟨(R u70 Z293 70),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R u51 Z955 51),Z3668,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R u77 Z1508 77),(R (R (R Z7492 u82 82) u83 83) u99 99),(R u77 Z1508 77),(R u77 Z1508 77)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨⟨Z404,(R (R Z3153 u117 117) u121 121),Z404,Z404⟩,⟨(R u70 Z1141 70),Z3860,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u96 Z1601 96),(R (R Z7596 u83 83) u98 98),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2279 112)⟩,⟨⟨Z595,Z3317,Z595,Z595⟩,⟨(R u89 Z1281 89),(R (R Z6809 u83 83) u99 99),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z1723,(R (R Z7652 u99 99) u101 101),Z1723,Z1723⟩,(R u112 Z2389 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u51 (R u49 Z2578 49) 51),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u77 Z763 77),Z3524,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R u32 Z1426 32),(R (R Z7219 u83 83) u101 101),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u70 Z1970 70),(R Z7790 u99 99),(R u70 Z1970 70),(R u70 Z1970 70)⟩⟩,⟨⟨(R u70 (R (R Z298 u66 66) u69 69) 70),Z2840,(R u70 (R (R Z298 u66 66) u69 69) 70),(R u70 (R (R Z298 u66 66) u69 69) 70)⟩,⟨Z993,Z3703,Z993,Z993⟩,⟨(R u77 Z1512 77),(R (R (R Z7533 u82 82) u99 99) u116 116),(R u77 Z1512 77),(R u77 Z1512 77)⟩,Z2144⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z3163,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u119 Z1190 119),Z3875,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u96 Z1605 96),(R (R Z7600 u83 83) u99 99),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2287 112)⟩,⟨⟨Z612,Z3325,Z612,Z612⟩,⟨Z1307,(R (R Z6850 u99 99) u116 116),Z1307,Z1307⟩,⟨(R u51 Z1773 51),(R Z7659 u99 99),(R u51 Z1773 51),(R u51 Z1773 51)⟩,(R u112 Z2431 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u51 (R u49 Z2591 49) 51),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u112 (R u96 Z813 96) 112),Z3632,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1450 96),(R (R Z7323 u83 83) u99 99),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u119 Z2013 119),(R (R Z7803 u101 101) u116 116),(R u119 Z2013 119),(R u119 Z2013 119)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z2946,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R (R Z1067 u17 17) u53 53),Z3759,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R u96 Z1547 96),(R (R Z7571 u83 83) u105 105),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R (R Z2183 u98 98) u105 105)⟩,⟨⟨(R Z533 u9 9),Z3193,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1229 96),(R (R Z6413 u83 83) u99 99),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u32 Z1632 32),(R (R (R Z7605 u83 83) u101 101) u105 105),(R u32 Z1632 32),(R u32 Z1632 32)⟩,Z2306⟩,⟨⟨(R u77 Z647 77),Z3333,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u89 Z1339 89),(R (R Z7098 u83 83) u99 99),(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z1818,(R Z7664 u101 101),Z1818,Z1818⟩,(R u48 Z2471 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u112 Z2478 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z671,Z3488,Z671,Z671⟩,⟨(R u89 Z1389 89),(R Z7142 u99 99),(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R (R Z7770 u99 99) u101 101) u116 116),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z2782 u114 114) u117 117),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z907 u17 17) u50 50),Z3661,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u77 Z1502 77),(R Z7369 u99 99),(R u77 Z1502 77),(R u77 Z1502 77)⟩,(R u112 Z2070 112)⟩,⟨⟨Z386,Z3077,Z386,Z386⟩,⟨Z1102,Z3842,Z1102,Z1102⟩,⟨(R u32 Z1574 32),(R (R (R Z7591 u83 83) u98 98) u116 116),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u48 Z2247 48)⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R u112 (R u96 Z3300 96) 112),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1241 96),(R Z6597 u99 99),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u96 Z1649 96),(R (R Z7622 u83 83) u116 116),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u112 Z2376 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u112 Z2485 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u70 Z715 70),Z3496,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u89 Z1402 89),(R (R Z7202 u82 82) u83 83),(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z1929,(R (R Z7784 u99 99) u116 116),Z1929,Z1929⟩⟩,⟨⟨(R u70 (R (R Z294 u66 66) u69 69) 70),(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u70 (R (R Z294 u66 66) u69 69) 70),(R u70 (R (R Z294 u66 66) u69 69) 70)⟩,⟨(R u51 Z956 51),Z3670,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R u89 (R u77 Z1509 77) 89),(R (R (R Z7493 u82 82) u83 83) u101 101),(R u89 (R u77 Z1509 77) 89),(R u89 (R u77 Z1509 77) 89)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨⟨(R Z480 u9 9),(R (R Z3156 u117 117) u121 121),(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R Z1143 u82 82),Z3866,(R Z1143 u82 82),(R Z1143 u82 82)⟩,⟨(R u96 Z1602 96),(R (R (R Z7597 u83 83) u99 99) u101 101),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2280 112)⟩,⟨⟨Z599,Z3321,Z599,Z599⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R Z6821 u101 101),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R Z7653 u99 99) u105 105),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,(R u112 Z2428 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u51 (R u49 Z2579 49) 51),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u77 Z764 77),Z3525,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u96 Z1440 96),(R (R Z7221 u83 83) u116 116),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z1971 u98 98) u101 101),(R Z7794 u99 99),(R (R Z1971 u98 98) u101 101),(R (R Z1971 u98 98) u101 101)⟩⟩,⟨⟨Z319,(R u119 Z2869 119),Z319,Z319⟩,⟨Z1005,Z3704,Z1005,Z1005⟩,⟨(R u32 Z1523 32),(R (R Z7568 u83 83) u98 98),(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2145⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z3181,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u119 Z1194 119),(R u97 Z4396 97),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u96 Z1606 96),(R (R Z7602 u83 83) u99 99),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2292⟩,⟨⟨Z614,Z3326,Z614,Z614⟩,⟨Z1327,(R Z6853 u99 99),Z1327,Z1327⟩,⟨(R u51 Z1775 51),(R (R Z7660 u101 101) u105 105),(R u51 Z1775 51),(R u51 Z1775 51)⟩,(R u112 Z2434 112)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z2648,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u112 (R u96 Z819 96) 112),Z3635,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1451 96),(R (R Z7326 u83 83) u116 116),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u119 Z2023 119)⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z2967 u50 50) u57 57),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R (R Z1068 u17 17) u53 53),Z3760,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R u96 Z1548 96),(R (R Z7572 u83 83) u116 116),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2189⟩,⟨⟨(R Z538 u9 9),(R u119 Z3248 119),(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1232 96),(R (R Z6415 u83 83) u99 99),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u32 Z1642 32),(R (R (R Z7606 u83 83) u101 101) u116 116),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2312⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),Z3418,(R u77 (R (R Z665 u69 69) u73 73) 77),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,⟨(R u89 Z1340 89),(R (R Z7101 u83 83) u116 116),(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z1821,(R Z7666 u101 101),Z1821,Z1821⟩,(R u112 Z2473 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u112 Z2480 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u77 (R u70 Z702 70) 77),Z3489,(R u77 (R u70 Z702 70) 77),(R u77 (R u70 Z702 70) 77)⟩,⟨(R u89 Z1390 89),(R Z7144 u99 99),(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R (R Z7776 u99 99) u105 105) u116 116),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z2785 u114 114) u117 117),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z908 u17 17) u50 50),Z3665,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u89 (R u77 Z1504 77) 89),(R (R Z7489 u82 82) u83 83),(R u89 (R u77 Z1504 77) 89),(R u89 (R u77 Z1504 77) 89)⟩,(R u112 Z2071 112)⟩,⟨⟨(R u70 Z391 70),Z3088,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u70 Z1124 70),Z3848,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u96 Z1599 96),(R (R Z7592 u83 83) u98 98),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2269 112)⟩,⟨⟨Z565,(R u112 (R u96 Z3309 96) 112),Z565,Z565⟩,⟨(R u96 Z1245 96),(R (R Z6793 u82 82) u83 83),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u96 Z1652 96),(R (R Z7643 u98 98) u99 99),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 Z2378 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u112 Z2487 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z724,Z3517,Z724,Z724⟩,⟨(R Z1411 u83 83),(R (R Z7217 u83 83) u98 98),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z1930,(R (R Z7785 u99 99) u116 116),Z1930,Z1930⟩⟩,⟨⟨(R u70 (R (R Z295 u66 66) u69 69) 70),(R u119 (R Z2838 u115 115) 119),(R u70 (R (R Z295 u66 66) u69 69) 70),(R u70 (R (R Z295 u66 66) u69 69) 70)⟩,⟨Z989,Z3697,Z989,Z989⟩,⟨(R u89 Z1510 89),(R (R (R Z7495 u82 82) u83 83) u116 116),(R u89 Z1510 89),(R u89 Z1510 89)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨⟨(R Z484 u9 9),(R (R Z3157 u117 117) u121 121),(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1160,Z3868,Z1160,Z1160⟩,⟨(R u96 Z1603 96),(R (R (R Z7598 u83 83) u99 99) u105 105),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2281 112)⟩,⟨⟨Z605,Z3322,Z605,Z605⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R Z6823 u116 116),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R Z7654 u99 99) u116 116),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,(R u112 Z2429 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u51 (R u49 Z2589 49) 51),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u77 Z765 77),Z3613,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u96 Z1444 96),(R (R Z7259 u99 99) u116 116),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z1977,(R Z7795 u99 99),Z1977,Z1977⟩⟩,⟨⟨Z335,(R u119 Z2870 119),Z335,Z335⟩,⟨(R (R (R Z1037 u82 82) u83 83) u116 116),Z3706,(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,⟨(R u32 Z1532 32),(R (R Z7569 u83 83) u99 99),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2146⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z3182,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R Z1195 u83 83),(R u97 Z4404 97),(R Z1195 u83 83),(R Z1195 u83 83)⟩,⟨(R u96 Z1607 96),(R (R Z7603 u83 83) u99 99),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2295⟩,⟨⟨Z616,Z3327,Z616,Z616⟩,⟨(R u89 Z1336 89),(R Z7062 u116 116),(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R u51 Z1785 51),(R (R Z7661 u101 101) u116 116),(R u51 Z1785 51),(R u51 Z1785 51)⟩,(R u112 Z2436 112)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z2757 u50 50) u53 53),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u112 (R u96 Z822 96) 112),Z3639,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1458 96),(R (R Z7363 u99 99) u105 105),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R (R Z2025 u99 99) u101 101)⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z2970 u50 50) u57 57),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z3810,(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨(R u96 Z1556 96),(R (R (R Z7588 u83 83) u98 98) u99 99),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2204⟩,⟨⟨Z544,Z3260,Z544,Z544⟩,⟨(R u96 Z1235 96),(R (R Z6416 u83 83) u99 99),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u96 Z1644 96),(R (R Z7607 u83 83) u101 101),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u77 Z2337 77)⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),Z3420,(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨(R u89 Z1343 89),(R Z7109 u99 99),(R u89 Z1343 89),(R u89 Z1343 89)⟩,⟨Z1834,(R (R Z7667 u105 105) u116 116),Z1834,Z1834⟩,(R u112 Z2474 112)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9691 ok9691)
