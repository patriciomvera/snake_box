import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s31123 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3342675) (lf 9224317900536851087428) (lf 286731)) (node (lf 1378133375436873762) (lf 9150296715071022415900) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 61029271330831) (lf 141303754063990) (lf 61029271330831) (lf 61029271330831)) (node (lf 16174915757) (lf 6051225688587089690638) (lf 16174915757) (lf 16174915757))) (node (node (lf 114908697059469) (lf 3383707) (lf 114908697059469) (lf 114908697059469)) (node (lf 16711622839) (lf 7600896314765679738910) (lf 16711622839) (lf 16711622839)) (node (lf 121510330785989) (lf 13288128545) (lf 121510330785989) (lf 121510330785989)) (node (lf 69826975031351) (lf 693636807732150292) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 85837127663781805736280076) (lf 1116991671687872547) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819292335) (lf 8855337970971087274030) (lf 12819292335) (lf 12819292335)) (node (lf 51133398212635) (lf 882783601417551886) (lf 51133398212635) (lf 51133398212635)) (node (lf 140204310388927) (lf 9224480004834669281302) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 3825541157) (lf 6420241635954756255760) (lf 3825541157) (lf 3825541157)) (node (lf 110514274869385) (lf 9372062984415078187066) (lf 110514274869385) (lf 110514274869385)) (node (lf 14967038111) (lf 1098955282677137420) (lf 14967038111) (lf 14967038111)) (node (lf 3178789) (lf 9002920925262728740900) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13490266249) (lf 3539297) (lf 13490266249) (lf 13490266249)) (node (lf 93091568025198314593337364) (lf 7822230220953321111580) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8781650092566125297862) (lf 909805198712061966) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856700463) (lf 9076536752677232869390) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 47830836387863) (lf 954846689523687448) (lf 47830836387863) (lf 47830836387863)) (node (lf 11585104751533025091610) (lf 8043744273325080887326) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 52232641470487) (lf 17248977012) (lf 52232641470487) (lf 52232641470487)) (node (lf 8121131065) (lf 882795691481792532) (lf 8121131065) (lf 8121131065))) (node (node (lf 52228882882575) (lf 1117002666804314147) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564849) (lf 7600878312461798129716) (lf 1564849) (lf 1564849)) (node (lf 122610245066907) (lf 134149546344468) (lf 122610245066907) (lf 122610245066907)) (node (lf 3187075) (lf 111061009776666) (lf 3187075) (lf 3187075))) (node (node (lf 1351112876781576204) (lf 7896125277042280857616) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 58829979639883) (lf 9372081006510169096264) (lf 58829979639883) (lf 58829979639883)) (node (lf 1810649) (lf 107761535320076) (lf 1810649) (lf 1810649)) (node (lf 3522861) (lf 7231925408891845099558) (lf 3522861) (lf 3522861)))) (node (node (node (lf 42333143965709) (lf 3342703) (lf 42333143965709) (lf 42333143965709)) (node (lf 65424633258023) (lf 8043708243428550230044) (lf 65424633258023) (lf 65424633258023)) (node (lf 14027448525) (lf 17248206870) (lf 14027448525) (lf 14027448525)) (node (lf 1974385) (lf 7231925395697705566222) (lf 1974385) (lf 1974385))) (node (node (lf 10330573028833030774804) (lf 927828389891694622) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8389107771) (lf 7896026211044618059816) (lf 8389107771) (lf 8389107771)) (node (lf 135804653068499) (lf 1157540566243360838) (lf 135804653068499) (lf 135804653068499)) (node (lf 13946297033705294348346) (lf 945866977925742612) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1319057) (lf 1144046255204073507) (lf 1319057) (lf 1319057)) (node (lf 614467) (lf 9150539922645040398388) (lf 614467) (lf 614467)) (node (lf 6241820749) (lf 1098969577671262246) (lf 6241820749) (lf 6241820749)) (node (lf 3358987) (lf 9224263834251578359834) (lf 3358987) (lf 3358987))) (node (node (lf 11142328850567662002190) (lf 6641539518842936737816) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 1679437) (lf 9372026971011221946454) (lf 1679437) (lf 1679437)) (node (lf 1876133) (lf 9076689873965052117004) (lf 1876133) (lf 1876133)) (node (lf 3440961) (lf 134153572876356) (lf 3440961) (lf 3440961)))) (node (node (node (lf 43432789794827) (lf 3342711) (lf 43432789794827) (lf 43432789794827)) (node (lf 9076653869361651925158) (lf 6862972508620426952734) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119861130461395) (lf 1157562554194542628) (lf 119861130461395) (lf 119861130461395)) (node (lf 139104933028021) (lf 8781541969884674048014) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10404369013426501148682) (lf 927836086473351212) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 16980091037) (lf 9150548923247225389096) (lf 16980091037) (lf 16980091037)) (node (lf 8120901717) (lf 76974940913676) (lf 8120901717) (lf 8120901717)) (node (lf 14020102025499227619388) (lf 115458787917846) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 30239724216359) (lf 6715317483540607893520) (lf 30239724216359) (lf 30239724216359)) (node (lf 47834058006599) (lf 9372080996614564446262) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376087639) (lf 1098989368880562250) (lf 6376087639) (lf 6376087639)) (node (lf 3277079) (lf 108862657576996) (lf 3277079) (lf 3277079))) (node (node (lf 3288670225) (lf 8043618169236979400728) (lf 3288670225) (lf 3288670225)) (node (lf 13758980237) (lf 141296774742030) (lf 13758980237) (lf 13758980237)) (node (lf 1958123) (lf 1071934784021889038) (lf 1958123) (lf 1958123)) (node (lf 3342663) (lf 135254024044626) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1368201) (lf 3424599) (lf 9002920943954426413126) (lf 1368201)) (node (lf 12483723443) (lf 8043537106642709839900) (lf 12483723443) (lf 12483723443)) (node (lf 114912858300559) (lf 10805673996) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980222125) (lf 7453178238191565750286) (lf 16980222125) (lf 16980222125))) (node (node (lf 7674638256168252850312) (lf 3539327) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416524441) (lf 9150422816960100646942) (lf 12416524441) (lf 12416524441)) (node (lf 134705007206597) (lf 13556596769) (lf 134705007206597) (lf 134705007206597)) (node (lf 1684415537855774774) (lf 945838390622994452) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 846764701413228684) (lf 963870381587218467) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 17114325167) (lf 9371864819434403758126) (lf 17114325167) (lf 17114325167)) (node (lf 50033349713947) (lf 1098956383531728910) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445881521099197104318) (lf 7453223280784909303834) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 101716168335497) (lf 7895981161854204739600) (lf 101716168335497) (lf 101716168335497)) (node (lf 7969930299079227113608) (lf 7896161336625625464904) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 778329) (lf 7305586270103599759372) (lf 778329) (lf 778329)) (node (lf 3326245) (lf 9224443983734231646244) (lf 3326245) (lf 3326245)))) (node (node (node (lf 900812294652559497) (lf 3260771) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 134702322573477) (lf 7379535384781250838556) (lf 134702322573477) (lf 134702322573477)) (node (lf 8781650092566125265038) (lf 141297579147284) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13503521126143666798638) (lf 8781397854696597929998) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1252047977422454807) (lf 711654507528044572) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 138001528610995) (lf 9371927861033094037534) (lf 138001528610995) (lf 138001528610995)) (node (lf 65427317907479) (lf 16778272890) (lf 65427317907479) (lf 65427317907479)) (node (lf 9445854497302812229816) (lf 11945787412) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8191075032088930599054) (lf 1080977167783411747) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1548465) (lf 7527109350565335220276) (lf 1548465) (lf 1548465)) (node (lf 138003407855771) (lf 882787999464062998) (lf 138003407855771) (lf 138003407855771)) (node (lf 3252619) (lf 135250265948186) (lf 3252619) (lf 3252619))) (node (node (lf 11879686285) (lf 9150512881256066826256) (lf 11879686285) (lf 11879686285)) (node (lf 99740291233317385855918146) (lf 9372062994310682837068) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1777873) (lf 130851279847436) (lf 1777873) (lf 1777873)) (node (lf 3277107) (lf 107764085456946) (lf 3277107) (lf 3277107)))) (node (node (node (lf 112710479126669) (lf 3506545) (lf 112710479126669) (lf 112710479126669)) (node (lf 101717107957927) (lf 9150566931048665137180) (lf 101717107957927) (lf 101717107957927)) (node (lf 14027432137) (lf 1157560354231730198) (lf 14027432137) (lf 14027432137)) (node (lf 1153054011731607728) (lf 9002812826777043746830) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 972878685320454280) (lf 981871586225709086) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094009373) (lf 9371783751342576058408) (lf 4094009373) (lf 4094009373)) (node (lf 135804116164759) (lf 945866983227408458) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204578791643) (lf 7231817313704694988822) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 1351717) (lf 5756068777307456864272) (lf 1351717) (lf 1351717)) (node (lf 11953868503918762827842) (lf 9150566944242804670516) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 6241755165) (lf 13557104714) (lf 6241755165) (lf 6241755165)) (node (lf 3408145) (lf 9224443978236673507354) (lf 3408145) (lf 3408145))) (node (node (lf 855780697969049742) (lf 6641584554839210524696) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 44535388872717) (lf 9372063002007264231514) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121098313) (lf 9076743917160580661260) (lf 8121098313) (lf 8121098313)) (node (lf 3547567) (lf 115462009143366) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9961593105864873598986) (lf 3187075) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 9076653868811560468630) (lf 9371729702649489375262) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1744981) (lf 17248337958) (lf 1744981) (lf 1744981)) (node (lf 139104664461525) (lf 7748542316153569624078) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 102265185861787) (lf 900815587817930787) (lf 102265185861787) (lf 102265185861787)) (node (lf 4228341791) (lf 9372026945722454507560) (lf 4228341791) (lf 4228341791)) (node (lf 14564384981) (lf 9396355084) (lf 14564384981) (lf 14564384981)) (node (lf 16980599029) (lf 137449020801046) (lf 16980599029) (lf 16980599029))) (node (node (lf 100617059377319) (lf 7822122127965194256400) (lf 100617059377319) (lf 100617059377319)) (node (lf 1468220762757849154) (lf 8043699252721969889338) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 6376054863) (lf 7231763265011608305676) (lf 6376054863) (lf 6376054863)) (node (lf 3408153) (lf 134151425392676) (lf 3408153) (lf 3408153))) (node (node (lf 11879702673) (lf 6346391615862070296604) (lf 11879702673) (lf 11879702673)) (node (lf 14832738501) (lf 141298251137060) (lf 14832738501) (lf 14832738501)) (node (lf 16040943819) (lf 6051207674188580175886) (lf 16040943819) (lf 16040943819)) (node (lf 3293515) (lf 137454926381166) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1630351) (lf 3391835) (lf 9076743951245441122378) (lf 1630351)) (node (lf 29140480991253) (lf 8043555121041219354652) (lf 29140480991253) (lf 29140480991253)) (node (lf 131405532717255) (lf 1125988426924900364) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135039063197843628) (lf 90169483231246) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 46732801155093) (lf 783705504496336912) (lf 46732801155093) (lf 46732801155093)) (node (lf 1531963) (lf 7600977379558972555294) (lf 1531963) (lf 1531963)) (node (lf 1098997070630109380) (lf 14093533217) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 140204310192311) (lf 738675003700232212) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1302559) (lf 927843783054745658) (lf 1302559) (lf 1302559)) (node (lf 516153) (lf 9150512897748741242926) (lf 516153) (lf 516153)) (node (lf 104576584825608357357895706) (lf 90169080578068) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056893) (lf 9076536759274302636058) (lf 1056893) (lf 1056893))) (node (node (lf 828759099802173604) (lf 7600842263873569800208) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 972891882211803272) (lf 8043744296414825070664) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1056857) (lf 84671790792716) (lf 1056857) (lf 1056857)) (node (lf 3260711) (lf 107763280150566) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1812062219) (lf 3211625) (lf 1812062219) (lf 1812062219)) (node (lf 1098981675520925874) (lf 8043618171436002656284) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 7583965263) (lf 108862456250388) (lf 7583965263) (lf 7583965263)) (node (lf 132507191861423) (lf 107761669537806) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 118209782161559) (lf 783713199668355102) (lf 118209782161559) (lf 118209782161559)) (node (lf 9224227824150620029082) (lf 7379481348182792060968) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 103367511432038939215052822) (lf 1157559256599134258) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69827377979499) (lf 14093533204) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1318945) (lf 1080980466318344227) (lf 1318945) (lf 1318945)) (node (lf 1515681) (lf 8043618184630142189620) (lf 1515681) (lf 1515681)) (node (lf 9224371956933029675162) (lf 801725405194502170) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3318163) (lf 7748434236359582302234) (lf 3318163) (lf 3318163))) (node (node (lf 12684992653) (lf 6862891440528599253016) (lf 12684992653) (lf 12684992653)) (node (lf 99740291233317385788735498) (lf 9150666037728258162766) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1712289) (lf 7453286323483111211020) (lf 1712289) (lf 1712289)) (node (lf 3424565) (lf 130853829984306) (lf 3424565) (lf 3424565)))) (node (node (node (lf 112161729937549) (lf 3277173) (lf 112161729937549) (lf 112161729937549)) (node (lf 105015642841239) (lf 6641584558137745408030) (lf 105015642841239) (lf 105015642841239)) (node (lf 16174948497) (lf 17248239642) (lf 16174948497) (lf 16174948497)) (node (lf 66528305913909) (lf 7453367389375915655182) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 50031738724379) (lf 1134993975837745182) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107373) (lf 9150485872852442087464) (lf 12685107373) (lf 12685107373)) (node (lf 9076770979996205891734) (lf 1107996569813041226) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1144052860663447770) (lf 7453223278585886048278) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 99517413531813) (lf 7526956208386795044880) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111747322053) (lf 8043618185729653817398) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353243) (lf 16509894774) (lf 16980353243) (lf 16980353243)) (node (lf 3522833) (lf 91270471270436) (lf 3522833) (lf 3522833))) (node (node (lf 8781505959783715618958) (lf 7600842268271616311320) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724082885) (lf 88520082333708) (lf 114912724082885) (lf 114912724082885)) (node (lf 197920146980904) (lf 738668406630416398) (lf 197920146980904) (lf 197920146980904)) (node (lf 3260741) (lf 137452242026566) (lf 3260741) (lf 3260741)))) (node (node (node (lf 927837191354318991) (lf 3375485) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825639465) (lf 7600869293167915466782) (lf 3825639465) (lf 3825639465)) (node (lf 64327135158341) (lf 11945787425) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982748852) (lf 9224281842053018107918) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 119859250970779) (lf 927837185984978990) (lf 119859250970779) (lf 119859250970779)) (node (lf 8523341879) (lf 9371765739143089799212) (lf 8523341879) (lf 8523341879)) (node (lf 14564368585) (lf 1098955284020101132) (lf 14564368585) (lf 14564368585)) (node (lf 2089087) (lf 7453376400973216923670) (lf 2089087) (lf 2089087))) (node (node (lf 100067236446375) (lf 9371648630159615164432) (lf 100067236446375) (lf 100067236446375)) (node (lf 117661570236615) (lf 8043735281518988918842) (lf 117661570236615) (lf 117661570236615)) (node (lf 6375989279) (lf 675616911396077580) (lf 6375989279) (lf 6375989279)) (node (lf 3162395) (lf 9224173767756588924964) (lf 3162395) (lf 3162395))) (node (node (lf 16174686381) (lf 6862900449926877265948) (lf 16174686381) (lf 16174686381)) (node (lf 8117504253868195217548) (lf 1114241) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980467917) (lf 7231799294908138962958) (lf 16980467917) (lf 16980467917)) (node (lf 3490125) (lf 8781532982476628590642) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 891803995751956616) (lf 3440993) (lf 9224471046013926146158) (lf 891803995751956616)) (node (lf 64325255864357) (lf 7527055294175667142684) (lf 64325255864357) (lf 64325255864357)) (node (lf 131405532717199) (lf 17248141326) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826572574827) (lf 7453223274187839537166) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1243039680132481045) (lf 963849490866397200) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 34638576115739) (lf 8043708244528061857822) (lf 34638576115739) (lf 34638576115739)) (node (lf 48934106587207) (lf 15972966510) (lf 48934106587207) (lf 48934106587207)) (node (lf 1144050661371592886) (lf 891797393312530452) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 34636696870927) (lf 1144016568389754938) (lf 34636696870927) (lf 34636696870927)) (node (lf 1056825) (lf 9150666020136072118318) (lf 1056825) (lf 1056825)) (node (lf 138003542139083) (lf 108860778528788) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105597) (lf 9076545766473557393434) (lf 2105597) (lf 2105597))) (node (node (lf 828759099802157192) (lf 7822230214356251344912) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 43435877294091) (lf 9371927884122838220872) (lf 43435877294091) (lf 43435877294091)) (node (lf 1827033) (lf 7453232280287582666764) (lf 1827033) (lf 1827033)) (node (lf 3391789) (lf 130853024677926) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1155085) (lf 3457387) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 9371783744745506291740) (lf 1499191) (lf 1499191)) (node (lf 5436448785) (lf 137449758998548) (lf 5436448785) (lf 5436448785)) (node (lf 1144046262788374702) (lf 130851414065166) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 963870386419859607) (lf 819741998096760862) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1548349) (lf 9150368779262130241576) (lf 1548349) (lf 1548349)) (node (lf 119311441748119) (lf 1157562556342026308) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727732002875) (lf 16778215444) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 270353) (lf 1144031961552699427) (lf 270353) (lf 270353)) (node (lf 2105505) (lf 9371864822732938641460) (lf 2105505) (lf 2105505)) (node (lf 6241869909) (lf 747687707224096804) (lf 6241869909) (lf 6241869909)) (node (lf 3449251) (lf 7453367395972985421850) (lf 3449251) (lf 3449251))) (node (node (lf 61026184060967) (lf 9297861658262689251352) (lf 61026184060967) (lf 61026184060967)) (node (lf 119860593524939) (lf 9150548947436481200212) (lf 119860593524939) (lf 119860593524939)) (node (lf 1925349) (lf 7748515293456293724172) (lf 1925349) (lf 1925349)) (node (lf 3522875) (lf 108864805060676) (lf 3522875) (lf 3522875)))) (node (node (node (lf 25840603766799) (lf 3211639) (lf 25840603766799) (lf 25840603766799)) (node (lf 135801968418967) (lf 8043537107742221467678) (lf 135801968418967) (lf 135801968418967)) (node (lf 1522266157712302146) (lf 11006148641) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 1675405039931916340) (lf 9076680867865308987406) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 50031738707979) (lf 1080956277062393896) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685058205) (lf 8855364989270316662824) (lf 12685058205) (lf 12685058205)) (node (lf 5973401685) (lf 1157562557281550418) (lf 5973401685) (lf 5973401685)) (node (lf 1144052309766652090) (lf 97866601611286) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 125355869667493) (lf 6198808649475800924176) (lf 125355869667493) (lf 125355869667493)) (node (lf 125358017413317) (lf 9150539923744552026166) (lf 125358017413317) (lf 125358017413317)) (node (lf 14832803997) (lf 909834885995774020) (lf 14832803997) (lf 14832803997)) (node (lf 3293461) (lf 8781397866791225835556) (lf 3293461) (lf 3293461))) (node (node (lf 3288719377) (lf 7379508360984463310872) (lf 3288719377) (lf 3288719377)) (node (lf 13758980293) (lf 88520082391052) (lf 13758980293) (lf 13758980293)) (node (lf 8255299691) (lf 882783596853755918) (lf 8255299691) (lf 8255299691)) (node (lf 3211591) (lf 135253487173706) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10035389090458612408334) (lf 3473789) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 8120639513) (lf 9150395795362336374814) (lf 8120639513) (lf 8120639513)) (node (lf 102762974726248130400632852) (lf 13153894433) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 9076870019049658892302) (lf 2023543) (lf 2023543))) (node (node (lf 51129237069845) (lf 1116988373153112110) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819325111) (lf 7600878309163263246382) (lf 12819325111) (lf 12819325111)) (node (lf 14564270233) (lf 693632417067646990) (lf 14564270233) (lf 14564270233)) (node (lf 115457138711704186097745982) (lf 9224281846451064619030) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 2751782949) (lf 7895918111459421437968) (lf 2751782949) (lf 2751782949)) (node (lf 5436416071) (lf 9371927876426256826426) (lf 5436416071) (lf 5436416071)) (node (lf 17114587355) (lf 891789696731086860) (lf 17114587355) (lf 17114587355)) (node (lf 3391773) (lf 7453376408669798318116) (lf 3391773) (lf 3391773))) (node (node (lf 1466419) (lf 7822131141761518780444) (lf 1466419) (lf 1466419)) (node (lf 52232104534031) (lf 141300532838470) (lf 52232104534031) (lf 52232104534031)) (node (lf 16175112397) (lf 8781325797102559870990) (lf 16175112397) (lf 16175112397)) (node (lf 3195219) (lf 9224480020227832070194) (lf 3195219) (lf 3195219)))))) (node (node (node (node (node (lf 141841429446666) (lf 3424597) (lf 9003083072441500418116) (lf 141841429446666)) (node (lf 102816619602099) (lf 9297870667660967264284) (lf 102816619602099) (lf 102816619602099)) (node (lf 100949364644899552838074382) (lf 747674506507853836) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980418765) (lf 84671925010446) (lf 16980418765) (lf 16980418765))) (node (node (lf 114908697059465) (lf 3441023) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416622761) (lf 7822257243650597011486) (lf 12416622761) (lf 12416622761)) (node (lf 134705007206611) (lf 13288874054) (lf 134705007206611) (lf 134705007206611)) (node (lf 1684415537923154006) (lf 10066509844) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 85837127663781805736230924) (lf 1116991671687995444) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819292319) (lf 9150485876150976970798) (lf 12819292319) (lf 12819292319)) (node (lf 67626206978075) (lf 891790800672309262) (lf 67626206978075) (lf 67626206978075)) (node (lf 9445881521099734106334) (lf 6125057707475405668378) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 97318121824421) (lf 6715389541134645952528) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912455598217) (lf 8855365006862502707272) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114587343) (lf 6124994649384040972300) (lf 17114587343) (lf 17114587343)) (node (lf 3195173) (lf 9224281854147646013476) (lf 3195173) (lf 3195173)))) (node (node (node (lf 110511187435657) (lf 3162467) (lf 110511187435657) (lf 110511187435657)) (node (lf 93091568025198314593222676) (lf 8043591149838238384156) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8191291231262545068174) (lf 1157536164438687758) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826438324303) (lf 9224110705267177717774) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 47832447000599) (lf 963853888912646168) (lf 47832447000599) (lf 47832447000599)) (node (lf 103916399648923) (lf 8855419026968287068190) (lf 103916399648923) (lf 103916399648923)) (node (lf 65426781003847) (lf 17248993398) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445950812216) (lf 945846087204503572) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 86441664369572614550765582) (lf 1117002666804314179) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564833) (lf 7896026217641687826484) (lf 1564833) (lf 1564833)) (node (lf 138003676356811) (lf 135249057988628) (lf 138003676356811) (lf 138003676356811)) (node (lf 3195139) (lf 115459056353306) (lf 3195139) (lf 3195139))) (node (node (lf 11068316686594672459788) (lf 9150503874056812068880) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 50033081278475) (lf 9371873843126332932172) (lf 50033081278475) (lf 50033081278475)) (node (lf 1810641) (lf 108861046964236) (lf 1810641) (lf 1810641)) (node (lf 3359023) (lf 7453376409769309945894) (lf 3359023) (lf 3359023)))) (node (node (node (lf 42334217707533) (lf 3408241) (lf 42334217707533) (lf 42334217707533)) (node (lf 65424633258007) (lf 8043735265026314502172) (lf 65424633258007) (lf 65424633258007)) (node (lf 14027448521) (lf 1157533965952270358) (lf 14027448521) (lf 14027448521)) (node (lf 13577380161132323012656) (lf 7305712371992677990414) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 972865490711134344) (lf 927828389891956766) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4094074925) (lf 9371765736944066543656) (lf 4094074925) (lf 4094074925)) (node (lf 122609976631447) (lf 1071965573770756166) (lf 122609976631447) (lf 122609976631447)) (node (lf 13946306040904549089338) (lf 1071967769371164692) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 303139) (lf 1135043453861691427) (lf 303139) (lf 303139)) (node (lf 680003) (lf 9150548929844295155764) (lf 680003) (lf 680003)) (node (lf 8389369941) (lf 11946491954) (lf 8389369941) (lf 8389369941)) (node (lf 3211535) (lf 9224281848650087874586) (lf 3211535) (lf 3211535))) (node (node (lf 131403519221927) (lf 6862900447727854010392) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535388921925) (lf 9298239996915272777818) (lf 44535388921925) (lf 44535388921925)) (node (lf 16443547845) (lf 7748542315054057996300) (lf 16443547845) (lf 16443547845)) (node (lf 3473729) (lf 135253084520516) (lf 3473729) (lf 3473729)))) (node (node (node (lf 43433863536651) (lf 3408249) (lf 43433863536651) (lf 43433863536651)) (node (lf 9076653869361651925142) (lf 7600842271570151194654) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14363033811) (lf 11140382753) (lf 14363033811) (lf 14363033811)) (node (lf 136905641205973) (lf 9002902898769591320590) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 120407194837147) (lf 810743594935025710) (lf 120407194837147) (lf 120407194837147)) (node (lf 9298010295745849426076) (lf 9298140890235679752232) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 5973385241) (lf 675616919046504460) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792889672658288700) (lf 130851950936086) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1324083581899038754) (lf 6862891436130552741904) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 12027664488512367419458) (lf 8043681238323460374586) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 6376087631) (lf 1107996568135319626) (lf 6376087631) (lf 6376087631)) (node (lf 3293463) (lf 111061680865316) (lf 3293463) (lf 3293463))) (node (node (lf 7583703057) (lf 7896125281440327368728) (lf 7583703057) (lf 7583703057)) (node (lf 14027432133) (lf 10805641236) (lf 14027432133) (lf 14027432133)) (node (lf 2056427) (lf 1098956382188765198) (lf 2056427) (lf 2056427)) (node (lf 3195211) (lf 137453047332946) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1630345) (lf 3490135) (lf 9076707920249398837318) (lf 1630345)) (node (lf 12483739827) (lf 6862963500321660567580) (lf 12483739827) (lf 12483739827)) (node (lf 131405666967751) (lf 17248124940) (lf 131405666967751) (lf 131405666967751)) (node (lf 1135039063198040268) (lf 8781343811501069385742) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 7674638256168252833928) (lf 711647908310794256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711622825) (lf 9297996769550045495326) (lf 16711622825) (lf 16711622825)) (node (lf 9003002018649834406084) (lf 13557309514) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204444672215) (lf 1071939182068416532) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 990895282853224602) (lf 1116992771199516707) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 17114325151) (lf 7896134300734210031662) (lf 17114325151) (lf 17114325151)) (node (lf 67626072694811) (lf 1107963582786486286) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445881518900173848766) (lf 7748371185964799000602) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 97318121808009) (lf 9150359758868735950864) (lf 97318121808009) (lf 97318121808009)) (node (lf 936859236700815496) (lf 8855392028460266979400) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 778321) (lf 7748308127873434304524) (lf 778321) (lf 778321)) (node (lf 3162407) (lf 9224471005331995918372) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1006739467) (lf 3309923) (lf 1006739467) (lf 1006739467)) (node (lf 134702591025317) (lf 7527109337371195686940) (lf 134702591025317) (lf 134702591025317)) (node (lf 8781650092016033906830) (lf 270356) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13503584176538449985582) (lf 9002758783581515202574) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10256777044239291973655) (lf 927827290380328988) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 138001260109979) (lf 9372026940224896368670) (lf 138001260109979) (lf 138001260109979)) (node (lf 65426780905495) (lf 17249026170) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153058410315055288) (lf 13153894420) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 8191210140627843104918) (lf 1117005965339246659) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1548449) (lf 7600896326860307644468) (lf 1548449) (lf 1548449)) (node (lf 138003407790235) (lf 1107967980832997398) (lf 138003407790235) (lf 138003407790235)) (node (lf 3260675) (lf 137449289236506) (lf 3260675) (lf 3260675))) (node (node (lf 103915460010125) (lf 9372026932528314974224) (lf 103915460010125) (lf 103915460010125)) (node (lf 99739700883462732043010058) (lf 9372081008709192351820) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2105561) (lf 134149814779916) (lf 2105561) (lf 2105561)) (node (lf 3309875) (lf 108863597101106) (lf 3309875) (lf 3309875)))) (node (node (node (lf 112711552868493) (lf 3539313) (lf 112711552868493) (lf 112711552868493)) (node (lf 135802102669491) (lf 9298140883638609985564) (lf 135802102669491) (lf 135802102669491)) (node (lf 14027432081) (lf 1125988427595989014) (lf 14027432081) (lf 14027432081)) (node (lf 2007157) (lf 9076599803072016171022) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 1080950779504255006) (lf 1269787) (lf 1269787)) (node (lf 8389107757) (lf 7600959370658021179432) (lf 8389107757) (lf 8389107757)) (node (lf 9076798002144061571270) (lf 1071967772794011722) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204578791611) (lf 7748326147769501958166) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 1315075283132653602) (lf 5829855753602429288464) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1459208065542299714) (lf 9298140896832749518900) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 8389369885) (lf 14093975634) (lf 8389369885) (lf 8389369885)) (node (lf 3440913) (lf 9076897047244492931098) (lf 3440913) (lf 3440913))) (node (node (lf 1071961176731410598) (lf 6715371531134182948888) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 51132458639373) (lf 9372063014101892137072) (lf 51132458639373) (lf 51132458639373)) (node (lf 8121098281) (lf 9076870017950147264524) (lf 8121098281) (lf 8121098281)) (node (lf 3178821) (lf 130855172161606) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13892722831) (lf 3219847) (lf 13892722831) (lf 13892722831)) (node (lf 3825655861) (lf 6715425577628246376478) (lf 3825655861) (lf 3825655861)) (node (lf 48933972369477) (lf 909818394999078950) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104664330421) (lf 8781559984283183562766) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 119857371906203) (lf 900815587818102830) (lf 119857371906203) (lf 119857371906203)) (node (lf 8523341883) (lf 9372062974519473537064) (lf 8523341883) (lf 8523341883)) (node (lf 14564384969) (lf 801717708613107724) (lf 14564384969) (lf 14564384969)) (node (lf 16980599005) (lf 7453286328980669349910) (lf 16980599005) (lf 16980599005))) (node (node (lf 11745435815) (lf 7895909104260166680592) (lf 11745435815) (lf 11745435815)) (node (lf 118211393167559) (lf 9371864826031473524794) (lf 118211393167559) (lf 118211393167559)) (node (lf 8523604055) (lf 7305550241306580729868) (lf 8523604055) (lf 8523604055)) (node (lf 3424537) (lf 135250937036836) (lf 3424537) (lf 3424537))) (node (node (lf 16174686383) (lf 6420178592157042720796) (lf 16174686383) (lf 16174686383)) (node (lf 121509793800333) (lf 141298385354790) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846250187) (lf 6124994650483552600078) (lf 16846250187) (lf 16846250187)) (node (lf 3342667) (lf 135256305746036) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1368215) (lf 3318163) (lf 9003083075740035301450) (lf 1368215)) (node (lf 64324987412517) (lf 9297933718055750565916) (lf 64324987412517) (lf 64324987412517)) (node (lf 113813078204559) (lf 9529729038) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135035764260307116) (lf 6567779558648170446862) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 46732801187861) (lf 837748700024881168) (lf 46732801187861) (lf 46732801187861)) (node (lf 33539064487963) (lf 7896125284738862252062) (lf 33539064487963) (lf 33539064487963)) (node (lf 1098999269653364932) (lf 14094180434) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139654621749462) (lf 10334978068) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 17044242358287) (lf 963872580610580538) (lf 17044242358287) (lf 17044242358287)) (node (lf 516145) (lf 9371873826633658515502) (lf 516145) (lf 516145)) (node (lf 121510733439179) (lf 91268592222228) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056889) (lf 9224110711864247484442) (lf 1056889) (lf 1056889))) (node (node (lf 792726454291169416) (lf 8043564121643404345360) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1663051) (lf 9298122893429356281928) (lf 1663051) (lf 1663051)) (node (lf 1056849) (lf 90169349013516) (lf 1056849) (lf 1056849)) (node (lf 3309863) (lf 108862791794726) (lf 3309863) (lf 3309863)))) (node (node (node (lf 5033287691) (lf 3260777) (lf 5033287691) (lf 5033287691)) (node (lf 1098979476296319140) (lf 8855274910680699322396) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 5436465169) (lf 111055640731668) (lf 5436465169) (lf 5436465169)) (node (lf 140203773485263) (lf 108861181181966) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12282224791) (lf 783713201077731358) (lf 12282224791) (lf 12282224791)) (node (lf 1126004373065261210) (lf 7600842277067709333544) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 103367511432038389123694614) (lf 1157562555134066738) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 69827377979483) (lf 15972810772) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 270367) (lf 1117009263874179107) (lf 270367) (lf 270367)) (node (lf 2105529) (lf 7600959377255090946100) (lf 2105529) (lf 2105529)) (node (lf 9224371956933029609626) (lf 882790198487318554) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326211) (lf 9002812833374113513498) (lf 3326211) (lf 3326211))) (node (node (lf 846773498580074636) (lf 7526974227183351070744) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 120410416455883) (lf 9298239990318203011150) (lf 120410416455883) (lf 120410416455883)) (node (lf 9445732885817342951584) (lf 7748434228663000907788) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3424567) (lf 134152364916786) (lf 3424567) (lf 3424567)))) (node (node (node (lf 112161730035853) (lf 3309941) (lf 112161730035853) (lf 112161730035853)) (node (lf 135802505322675) (lf 6715371534432717832222) (lf 135802505322675) (lf 135802505322675)) (node (lf 1728595) (lf 891801247240732698) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 7748515294555805351950) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 32437673615371) (lf 783718698635870248) (lf 32437673615371) (lf 32437673615371)) (node (lf 12685107357) (lf 9298059825442386935848) (lf 12685107357) (lf 12685107357)) (node (lf 9076798002144061472918) (lf 1157560357721391178) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1144052860663447738) (lf 9224110709665224228886) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 125906229469349) (lf 7600743184681767469072) (lf 125906229469349) (lf 125906229469349)) (node (lf 125908377215173) (lf 7822320307239519846454) (lf 125908377215173) (lf 125908377215173)) (node (lf 14832853149) (lf 16778330234) (lf 14832853149) (lf 14832853149)) (node (lf 3178773) (lf 7231871364596804927524) (lf 3178773) (lf 3178773))) (node (node (lf 1071961176664227982) (lf 9371729699350954491928) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027432139) (lf 111061479989322) (lf 14027432139) (lf 14027432139)) (node (lf 197919609782312) (lf 747675606019375118) (lf 197919609782312) (lf 197919609782312)) (node (lf 3293509) (lf 115462277578826) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1187857) (lf 3391869) (lf 1187857) (lf 1187857)) (node (lf 3825639449) (lf 7822230222052832739358) (lf 3825639449) (lf 3825639449)) (node (lf 46734814781461) (lf 11946696754) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982617780) (lf 8781596013080202592270) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1286173) (lf 963865983540813870) (lf 1286173) (lf 1286173)) (node (lf 4228243487) (lf 8043618180232095678508) (lf 4228243487) (lf 4228243487)) (node (lf 16711885013) (lf 1107962483274858508) (lf 16711885013) (lf 16711885013)) (node (lf 69827243729007) (lf 8781559988681230073878) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1384489) (lf 6346391609265000529936) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 8855419042361449857082) (lf 1646665) (lf 1646665)) (node (lf 8523603999) (lf 693631310173995020) (lf 8523603999) (lf 8523603999)) (node (lf 3244315) (lf 7748515306650433257508) (lf 3244315) (lf 3244315))) (node (node (lf 11879653521) (lf 7379409283991684235292) (lf 11879653521) (lf 11879653521)) (node (lf 1695823) (lf 2105480) (lf 1695823) (lf 1695823)) (node (lf 16980467885) (lf 7305586271203111387150) (lf 16980467885) (lf 16980467885)) (node (lf 3539277) (lf 7453376416366379712562) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 10268844169) (lf 3473761) (lf 9224480053213180903534) (lf 10268844169)) (node (lf 33538661720085) (lf 7600842270470639566876) (lf 33538661720085) (lf 33538661720085)) (node (lf 131406606491847) (lf 891801246435426318) (lf 131406606491847) (lf 131406606491847)) (node (lf 62129856929871) (lf 7748371179367729233934) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1243039680132513813) (lf 711652306357305368) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 67624193450035) (lf 9150512888952648220702) (lf 67624193450035) (lf 67624193450035)) (node (lf 48934106587159) (lf 17248927854) (lf 48934106587159) (lf 48934106587159)) (node (lf 139654554370230) (lf 1107970178647539732) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 52228882915343) (lf 927851479636181059) (lf 52228882915343) (lf 52228882915343)) (node (lf 96718788214909369626001440) (lf 9372026949020989390894) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 121510733373595) (lf 111059801817108) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105593) (lf 97866870046746) (lf 2105593) (lf 2105593))) (node (node (lf 1417261) (lf 7527091316375616405520) (lf 1417261) (lf 1417261)) (node (lf 58829979623499) (lf 9372026963314640552008) (lf 58829979623499) (lf 58829979623499)) (node (lf 1827025) (lf 7748380185467472363532) (lf 1827025) (lf 1827025)) (node (lf 3440941) (lf 134151559610406) (lf 3440941) (lf 3440941)))) (node (node (node (lf 24740957888523) (lf 3211631) (lf 24740957888523) (lf 24740957888523)) (node (lf 31339772796967) (lf 7600977378459460927516) (lf 31339772796967) (lf 31339772796967)) (node (lf 7583965257) (lf 10066599958) (lf 7583965257) (lf 7583965257)) (node (lf 1080995317913600174) (lf 134149948997646) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1253401) (lf 837756396606275614) (lf 1253401) (lf 1253401)) (node (lf 4094124085) (lf 9371729708147047514152) (lf 4094124085) (lf 4094124085)) (node (lf 135804250415303) (lf 909835987185123398) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727731871803) (lf 909824986230177812) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1319071) (lf 1117012562409111587) (lf 1319071) (lf 1319071)) (node (lf 9445588753034933305504) (lf 7822347327737772490804) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241869901) (lf 11006967844) (lf 6241869901) (lf 6241869901)) (node (lf 3482023) (lf 7748515301152875118618) (lf 3482023) (lf 3482023))) (node (node (lf 34637770711055) (lf 9371648634557661675544) (lf 34637770711055) (lf 34637770711055)) (node (lf 128656686547147) (lf 9150666041026793046100) (lf 128656686547147) (lf 128656686547147)) (node (lf 1917156) (lf 7453376395475658784780) (lf 1917156) (lf 1917156)) (node (lf 3350935) (lf 111063828348996) (lf 3350935) (lf 3350935)))) (node (node (node (lf 43432789811215) (lf 3252619) (lf 43432789811215) (lf 43432789811215)) (node (lf 135802505322663) (lf 6862963501421172195358) (lf 135802505322663) (lf 135802505322663)) (node (lf 1522266157846519874) (lf 11006910500) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1675407238955171892) (lf 9224254820455253835790) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 10404224882845128286218) (lf 1116985074618007587) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 16980091061) (lf 9150512894450206359592) (lf 16980091061) (lf 16980091061)) (node (lf 5973401673) (lf 1157559260625666158) (lf 5973401673) (lf 5973401673)) (node (lf 2072701) (lf 107762206408726) (lf 2072701) (lf 2072701))) (node (node (lf 125356406538405) (lf 6346382602065745772560) (lf 125356406538405) (lf 125356406538405)) (node (lf 125358554284229) (lf 9371900852629469298742) (lf 125358554284229) (lf 125358554284229)) (node (lf 16980353229) (lf 945863683014803524) (lf 16980353229) (lf 16980353229)) (node (lf 3326229) (lf 9224119724561060380708) (lf 3326229) (lf 3326229))) (node (node (lf 3288703017) (lf 7600869289869380583448) (lf 3288703017) (lf 3288703017)) (node (lf 112713566560397) (lf 76974941806604) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449960523) (lf 891790796242714638) (lf 7449960523) (lf 7449960523)) (node (lf 3227975) (lf 137452510462026) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10035389090458612408332) (lf 3506557) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 12416639157) (lf 6863008537417445982238) (lf 12416639157) (lf 12416639157)) (node (lf 102762974726248130400518164) (lf 13154656324) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69827109511255) (lf 9224443971639603740686) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 33537051025421) (lf 1135002771931029550) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819325103) (lf 9371765740242601426990) (lf 12819325103) (lf 12819325103)) (node (lf 16711884953) (lf 738668413341433870) (lf 16711884953) (lf 16711884953)) (node (lf 115457138711701987074490430) (lf 9002956946363166375958) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 3288670247) (lf 8043492064049366286352) (lf 3288670247) (lf 3288670247)) (node (lf 5436416069) (lf 9298239979323086733370) (lf 5436416069) (lf 5436416069)) (node (lf 14967070879) (lf 909804095509004300) (lf 14967070879) (lf 14967070879)) (node (lf 3473693) (lf 9224263839749136498724) (lf 3473693) (lf 3473693))) (node (node (lf 32439284441139) (lf 7895918118056491204636) (lf 32439284441139) (lf 32439284441139)) (node (lf 61028197556239) (lf 115459526557778) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175112365) (lf 9002686725987477143566) (lf 16175112365) (lf 16175112365)) (node (lf 3227987) (lf 7453376426261984362564) (lf 3227987) (lf 3227987)))))) (node (node (node (node (node (lf 1171593) (lf 3539285) (lf 9224444001326417690692) (lf 1171593)) (node (lf 102266796671155) (lf 9371657643955939688476) (lf 102266796671155) (lf 102266796671155)) (node (lf 114912858300615) (lf 747674512614801420) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980418733) (lf 7231817309306648477710) (lf 16980418733) (lf 16980418733))) (node (node (lf 97316510998665) (lf 3473791) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416622745) (lf 8043618172535514284062) (lf 12416622745) (lf 12416622745)) (node (lf 134704470319301) (lf 13288611910) (lf 134704470319301) (lf 134704470319301)) (node (lf 1684415537923153974) (lf 882787994900283412) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 103914386186381) (lf 837769590745808950) (lf 103914386186381) (lf 103914386186381)) (node (lf 17114325175) (lf 9371846805035894243374) (lf 17114325175) (lf 17114325175)) (node (lf 52232909905947) (lf 909805199181824014) (lf 52232909905947) (lf 52232909905947)) (node (lf 9445881521099734106302) (lf 90170288537626) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 101716168335525) (lf 7527046280379342618640) (lf 101716168335525) (lf 101716168335525)) (node (lf 119310502109321) (lf 9150512912042392404040) (lf 119310502109321) (lf 119310502109321)) (node (lf 17114587295) (lf 82472767504396) (lf 17114587295) (lf 17114587295)) (node (lf 3260709) (lf 9002956954059747770404) (lf 3260709) (lf 3260709)))) (node (node (node (lf 110512261177481) (lf 3195235) (lf 110512261177481) (lf 110512261177481)) (node (lf 101716973740197) (lf 6863008536317934354460) (lf 101716973740197) (lf 101716973740197)) (node (lf 8781587041621250719886) (lf 945844441963970574) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 69826438324271) (lf 91268994875406) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 47832447049751) (lf 1116976278524944408) (lf 47832447049751) (lf 47832447049751)) (node (lf 138001394393267) (lf 9150566932148176764958) (lf 138001394393267) (lf 138001394393267)) (node (lf 47834326425623) (lf 16778215457) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153058410315284696) (lf 1098968476816801812) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 87421577519247) (lf 1144024264971190307) (lf 87421577519247) (lf 87421577519247)) (node (lf 2105535) (lf 9371765743541136310324) (lf 2105535) (lf 2105535)) (node (lf 138003407855819) (lf 693636815114158102) (lf 138003407855819) (lf 138003407855819)) (node (lf 3219847) (lf 130852219371546) (lf 3219847) (lf 3219847))) (node (node (lf 97318390243469) (lf 9371864802941729341456) (lf 97318390243469) (lf 97318390243469)) (node (lf 58829174300683) (lf 9371927886321861476428) (lf 58829174300683) (lf 58829174300683)) (node (lf 2105565) (lf 111060070252556) (lf 2105565) (lf 2105565)) (node (lf 3162419) (lf 8781559997477323096102) (lf 3162419) (lf 3162419)))) (node (node (node (lf 42334217805837) (lf 3457393) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424633159703) (lf 8043744272225569259548) (lf 65424633159703) (lf 65424633159703)) (node (lf 16174948559) (lf 909815645481811990) (lf 16174948559) (lf 16174948559)) (node (lf 16175194321) (lf 7453286324582622838798) (lf 16175194321) (lf 16175194321))) (node (node (lf 972878685320454294) (lf 963857187447529502) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094074909) (lf 8043618178033072422952) (lf 4094074909) (lf 4094074909)) (node (lf 135804116164807) (lf 1157560357452955718) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204713140411) (lf 1098989367538040852) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 319523) (lf 1144050653250650147) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 9298122882434240004148) (lf 1613893) (lf 1613893)) (node (lf 6241820701) (lf 13154451524) (lf 6241820701) (lf 6241820701)) (node (lf 3244303) (lf 9076743924857162055706) (lf 3244303) (lf 3244303))) (node (node (lf 131404458746023) (lf 7600770210677578252312) (lf 131404458746023) (lf 131404458746023)) (node (lf 51132458688581) (lf 9372026973210245202010) (lf 51132458688581) (lf 51132458688581)) (node (lf 16443547813) (lf 9224281840953506480140) (lf 16443547813) (lf 16443547813)) (node (lf 3506497) (lf 137452107808836) (lf 3506497) (lf 3506497)))) (node (node (node (lf 43433863667727) (lf 3424633) (lf 43433863667727) (lf 43433863667727)) (node (lf 9076626847213796245654) (lf 8043564129339985739806) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14631469267) (lf 11141390374) (lf 14631469267) (lf 14631469267)) (node (lf 136905641205941) (lf 9076689875064563744782) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 120409073885339) (lf 819750794189783086) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228341815) (lf 9371927866530652176424) (lf 4228341815) (lf 4228341815)) (node (lf 5973286937) (lf 693631317556019212) (lf 5973286937) (lf 5973286937)) (node (lf 14020102025499227422780) (lf 134150485868566) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1324087979945549858) (lf 7526974222785304559632) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1468216364308684866) (lf 9298059835337991585850) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 8523604059) (lf 639588114242846732) (lf 8523604059) (lf 8523604059)) (node (lf 3326231) (lf 115459727441956) (lf 3326231) (lf 3326231))) (node (node (lf 11879702701) (lf 9372026936926361485336) (lf 11879702701) (lf 11879702701)) (node (lf 114912724033677) (lf 17248092180) (lf 114912724033677) (lf 114912724033677)) (node (lf 1925323) (lf 1107963581577723918) (lf 1925323) (lf 1925323)) (node (lf 3244363) (lf 134156391448686) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1237135) (lf 3539287) (lf 9002956972751445442630) (lf 1237135)) (node (lf 1482805) (lf 7600833263271384809500) (lf 1482805) (lf 1482805)) (node (lf 114912858267791) (lf 1098955282677243916) (lf 114912858267791) (lf 114912858267791)) (node (lf 1135039063198040236) (lf 9002704740385986658318) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 29139004497941) (lf 711647910458277904) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622809) (lf 9371783745845017919518) (lf 16711622809) (lf 16711622809)) (node (lf 990910679573217476) (lf 13557047370) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 140204444672183) (lf 1098960780235292692) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 8117414157133615939724) (lf 1116992771199623222) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9371806279240076607646) (lf 8043708253324154880046) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 67626072629275) (lf 1125977981296001038) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105473) (lf 8781388854094412939290) (lf 2105473) (lf 2105473))) (node (node (lf 101716168319113) (lf 9371720687753653223440) (lf 101716168319113) (lf 101716168319113)) (node (lf 972888033719779464) (lf 9150539933640156676168) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 761945) (lf 9002686724887965515788) (lf 761945) (lf 761945)) (node (lf 3211559) (lf 9224480012531250675748) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1812045835) (lf 3342691) (lf 1812045835) (lf 1812045835)) (node (lf 846777897163571364) (lf 7600896313666168111132) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 5436465229) (lf 1318932) (lf 5436465229) (lf 5436465229)) (node (lf 140203907735759) (lf 9076545759876487626766) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1252047979033067543) (lf 981870486714081308) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 855787295844221082) (lf 9372062969021915398174) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 103366625961301253300994070) (lf 1157536166854606898) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153058410180837560) (lf 13288128532) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 8191210140627843104910) (lf 1144027563506122787) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2105533) (lf 7822257255745224917044) (lf 2105533) (lf 2105533)) (node (lf 9224371956933029675210) (lf 747682209665957914) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3285391) (lf 7231925402294775332890) (lf 3285391) (lf 3285391))) (node (node (lf 12684992677) (lf 5829873772398985314328) (lf 12684992677) (lf 12684992677)) (node (lf 99740291179273090748661770) (lf 8855401038958056620110) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1777825) (lf 137448349712396) (lf 1777825) (lf 1777825)) (node (lf 3326259) (lf 111062620389426) (lf 3326259) (lf 3326259)))) (node (node (node (lf 94568470151309) (lf 3178869) (lf 94568470151309) (lf 94568470151309)) (node (lf 135802102669479) (lf 9371927859933582409756) (lf 135802102669479) (lf 135802102669479)) (node (lf 16174948553) (lf 10335035418) (lf 16174948553) (lf 16174948553)) (node (lf 68727597867093) (lf 9224173755661961019406) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 32437673631771) (lf 1116979577059827742) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107741) (lf 7822320299542938452008) (lf 8389107741) (lf 8389107741)) (node (lf 8191327264458147414166) (lf 1157555959674814538) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204578660539) (lf 9076491721079005593622) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1315079681179164706) (lf 6346364587667236257808) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 1459212463588810818) (lf 9371927873127721943092) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 14832853205) (lf 15973023854) (lf 14832853205) (lf 14832853205)) (node (lf 3457297) (lf 9224470999834437779482) (lf 3457297) (lf 3457297))) (node (node (lf 1071953480082833550) (lf 7895963151853741735960) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 12249052440094493458444) (lf 9372081028500401651824) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 7583899689) (lf 675618010907705358) (lf 7583899689) (lf 7583899689)) (node (lf 3195205) (lf 134153707094086) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13892837519) (lf 3244411) (lf 13892837519) (lf 13892837519)) (node (lf 3825655849) (lf 6862999530218191224862) (lf 3825655849) (lf 3825655849)) (node (lf 51132995625029) (lf 1157536166049300518) (lf 51132995625029) (lf 51132995625029)) (node (lf 134705544077493) (lf 9002920913168100835342) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 981886983952629915) (lf 918829986596020270) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228309039) (lf 9372080988917983051816) (lf 4228309039) (lf 4228309039)) (node (lf 16711885015) (lf 909804099670196236) (lf 16711885015) (lf 16711885015)) (node (lf 16980598973) (lf 9224173760060007530518) (lf 16980598973) (lf 16980598973))) (node (node (lf 12282306727) (lf 8043483056850111528976) (lf 12282306727) (lf 12282306727)) (node (lf 13893181639) (lf 8043708259921224646714) (lf 13893181639) (lf 13893181639)) (node (lf 6376054815) (lf 7453124193896525578252) (lf 6376054815) (lf 6376054815)) (node (lf 3490073) (lf 137449960325156) (lf 3490073) (lf 3490073))) (node (node (lf 11879686313) (lf 6641539521041959993372) (lf 11879686313) (lf 11879686313)) (node (lf 13758931085) (lf 1114145) (lf 13758931085) (lf 13758931085)) (node (lf 16175161549) (lf 82472901722126) (lf 16175161549) (lf 16175161549)) (node (lf 3391821) (lf 137455329034356) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1630359) (lf 3375457) (lf 9076870052035007725642) (lf 1630359)) (node (lf 64324987412501) (lf 9371720694350722990108) (lf 64324987412501) (lf 64324987412501)) (node (lf 131406606491851) (lf 10805690382) (lf 131406606491851) (lf 131406606491851)) (node (lf 1135039062795190444) (lf 7231862345302922264590) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 1243022086335823893) (lf 927820693310300176) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 67624059232307) (lf 8043699237328807100446) (lf 67624059232307) (lf 67624059232307)) (node (lf 1098999269854716100) (lf 17248698450) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 139654621749430) (lf 801725399422943252) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 34636696870935) (lf 1116994970222805027) (lf 34636696870935) (lf 34636696870935)) (node (lf 499769) (lf 9150539919346505515054) (lf 499769) (lf 499769)) (node (lf 138003542139091) (lf 1114132) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056881) (lf 91269800181786) (lf 1056881) (lf 1056881))) (node (node (lf 828755251310133384) (lf 8855220860888101011472) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 50033081294923) (lf 9371909869724328706120) (lf 50033081294923) (lf 50033081294923)) (node (lf 106390194915959185433296928) (lf 91268860657676) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3326247) (lf 111061815083046) (lf 3326247) (lf 3326247)))) (node (node (node (lf 5033385995) (lf 3309929) (lf 5033385995) (lf 5033385995)) (node (lf 1098981675319574692) (lf 9150422815860589019164) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 5436448841) (lf 111061479538708) (lf 5436448841) (lf 5436448841)) (node (lf 140203773255855) (lf 111060204470286) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14429708439) (lf 810734797835231262) (lf 14429708439) (lf 14429708439)) (node (lf 1126003273486450842) (lf 7822203205952626606120) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 119311441748167) (lf 1157533969039278148) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827377979451) (lf 16375513108) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 270365) (lf 1117010363385823267) (lf 270365) (lf 270365)) (node (lf 1450145) (lf 7822320306140008218676) (lf 1450145) (lf 1450145)) (node (lf 9224362949183415074970) (lf 945840593270620186) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3350935) (lf 9224173762259030786074) (lf 3350935) (lf 3350935))) (node (node (lf 1433647) (lf 7895909108658213191704) (lf 1433647) (lf 1433647)) (node (lf 129207314800843) (lf 9372026966613175435342) (lf 129207314800843) (lf 129207314800843)) (node (lf 876579) (lf 9002812825677532119052) (lf 876579) (lf 876579)) (node (lf 3359035) (lf 135251876560946) (lf 3359035) (lf 3359035)))) (node (node (node (lf 918828892453732493) (lf 3342709) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 100617327796375) (lf 6862945487022662680606) (lf 100617327796375) (lf 100617327796375)) (node (lf 50033618231379) (lf 909815645750247450) (lf 50033618231379) (lf 50033618231379)) (node (lf 1675407239156768852) (lf 8781532962685419290638) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 50029859659787) (lf 900812289283219496) (lf 50029859659787) (lf 50029859659787)) (node (lf 16980091067) (lf 9371846801737359360040) (lf 16980091067) (lf 16980091067)) (node (lf 9076798001593970114710) (lf 1157562556744679498) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1144052860663316666) (lf 91269531746326) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 98967590600869) (lf 7895891089861657165840) (lf 98967590600869) (lf 98967590600869)) (node (lf 1026937276964864197) (lf 9371846809433940754486) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 14832804045) (lf 909824990391124018) (lf 14832804045) (lf 14832804045)) (node (lf 3195157) (lf 7305658340891777351716) (lf 3195157) (lf 3195157))) (node (node (lf 3288719405) (lf 6715425574329711493144) (lf 3288719405) (lf 3288719405)) (node (lf 114912724082829) (lf 137449759055994) (lf 114912724082829) (lf 114912724082829)) (node (lf 197920146653224) (lf 9529622542) (lf 197920146653224) (lf 197920146653224)) (node (lf 3342661) (lf 130855440597066) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10035244966473436872716) (lf 3416479) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 3825541145) (lf 7896017198347805163550) (lf 3825541145) (lf 3825541145)) (node (lf 64327135158293) (lf 11946434610) (lf 64327135158293) (lf 64327135158293)) (node (lf 1117027413064843444) (lf 9002956941965119864846) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 15944730714125) (lf 1080959575597105187) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341871) (lf 7600977387255553949740) (lf 8523341871) (lf 8523341871)) (node (lf 14564368537) (lf 78074452541454) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711704186634747998) (lf 9002920917566147346454) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 26940786663461) (lf 6862900443329807499280) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933166964805) (lf 9150566947541339553850) (lf 48933166964805) (lf 48933166964805)) (node (lf 14967070935) (lf 747674506507747340) (lf 14967070935) (lf 14967070935)) (node (lf 3277083) (lf 8781532974780047196196) (lf 3277083) (lf 3277083))) (node (node (lf 16174686377) (lf 7526983236581629083676) (lf 16174686377) (lf 16174686377)) (node (lf 61028197556295) (lf 141300398620740) (lf 61028197556295) (lf 61028197556295)) (node (lf 15772262573) (lf 7453160223793056235534) (lf 15772262573) (lf 15772262573)) (node (lf 3490127) (lf 9002920932959310135346) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 11342585993) (lf 3490145) (lf 11342585993) (lf 11342585993)) (node (lf 64325524299813) (lf 8043564128240474112028) (lf 64325524299813) (lf 64325524299813)) (node (lf 122609439662223) (lf 1157533965415399438) (lf 122609439662223) (lf 122609439662223)) (node (lf 69826572574799) (lf 8781388847497343172622) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1237015) (lf 783709902542848024) (lf 1237015) (lf 1237015)) (node (lf 67624193450011) (lf 9371873817837565493278) (lf 67624193450011) (lf 67624193450011)) (node (lf 65426915254295) (lf 16375513121) (lf 65426915254295) (lf 65426915254295)) (node (lf 2039929) (lf 1125984577425457172) (lf 2039929) (lf 2039929))) (node (node (lf 52231030431771) (lf 963880277192015907) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564861) (lf 9298276001523035996206) (lf 1564861) (lf 1564861)) (node (lf 122610245066955) (lf 115457848393748) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105585) (lf 107762474844186) (lf 2105585) (lf 2105585))) (node (node (lf 33538124849165) (lf 8043618164838932889616) (lf 33538124849165) (lf 33538124849165)) (node (lf 50032947060747) (lf 9298276015816687157320) (lf 50032947060747) (lf 50032947060747)) (node (lf 2105567) (lf 9076545758776975998988) (lf 2105567) (lf 2105567)) (node (lf 3457325) (lf 135251071254566) (lf 3457325) (lf 3457325)))) (node (node (node (lf 42334217674763) (lf 3244399) (lf 42334217674763) (lf 42334217674763)) (node (lf 34638307680295) (lf 8043699236229295472668) (lf 34638307680295) (lf 34638307680295)) (node (lf 5436416017) (lf 10805755926) (lf 5436416017) (lf 5436416017)) (node (lf 1144046262788145326) (lf 135249460641806) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 84628054252200188107210772) (lf 900806791724818462) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094124077) (lf 7379508369780556333096) (lf 4094124077) (lf 4094124077)) (node (lf 135804250415255) (lf 1157536168196784198) (lf 135804250415255) (lf 135804250415255)) (node (lf 69827243630651) (lf 909835981346619412) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 1319069) (lf 1117024657037197347) (lf 1319069) (lf 1319069)) (node (lf 565315) (lf 7896134304032744914996) (lf 565315) (lf 565315)) (node (lf 8389369947) (lf 11141185574) (lf 8389369947) (lf 8389369947)) (node (lf 3514795) (lf 9224254827052323602458) (lf 3514795) (lf 3514795))) (node (node (lf 61026049777679) (lf 6198817661073102192664) (lf 61026049777679) (lf 61026049777679)) (node (lf 128657491853515) (lf 9372026969911710318676) (lf 128657491853515) (lf 128657491853515)) (node (lf 2007269) (lf 7748524300655548481548) (lf 2007269) (lf 2007269)) (node (lf 3375425) (lf 115461874925636) (lf 3375425) (lf 3375425)))) (node (node (node (lf 43433863553039) (lf 3277175) (lf 43433863553039) (lf 43433863553039)) (node (lf 135801968320663) (lf 7527046288075924013086) (lf 135801968320663) (lf 135801968320663)) (node (lf 120410953392339) (lf 17248321572) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028069) (lf 7453376396575170412558) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10404368998033204142090) (lf 1116985074618228776) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12684992669) (lf 9150539916047970631720) (lf 12684992669) (lf 12684992669)) (node (lf 5973401625) (lf 1157562559160598638) (lf 5973401625) (lf 5973401625)) (node (lf 68727732084829) (lf 108861718052886) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 125356406571173) (lf 6420169578360718196752) (lf 125356406571173) (lf 125356406571173)) (node (lf 125358554316997) (lf 9372026953419035902006) (lf 125358554316997) (lf 125358554316997)) (node (lf 14832738461) (lf 909835985507401798) (lf 14832738461) (lf 14832738461)) (node (lf 3162391) (lf 97867541135396) (lf 3162391) (lf 3162391))) (node (node (lf 3288702993) (lf 7896017195049270280216) (lf 3288702993) (lf 3288702993)) (node (lf 14832738507) (lf 141296640524300) (lf 14832738507) (lf 14832738507)) (node (lf 8255266891) (lf 909805195020632078) (lf 8255266891) (lf 8255266891)) (node (lf 3260743) (lf 130855977467986) (lf 3260743) (lf 3260743)))) (node (node (node (lf 79724190736521) (lf 3539325) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639145) (lf 8043600158137004769310) (lf 12416639145) (lf 12416639145)) (node (lf 119311307530437) (lf 13154394180) (lf 119311307530437) (lf 119311307530437)) (node (lf 69827109511223) (lf 9076897040647423164430) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 51129237069837) (lf 1144009971319816227) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819325087) (lf 8043618181331607306286) (lf 12819325087) (lf 12819325087)) (node (lf 1794139) (lf 9530572814) (lf 1794139) (lf 1794139)) (node (lf 140204578889967) (lf 9224443976037650251798) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 3825541159) (lf 7379454313390888255504) (lf 3825541159) (lf 3825541159)) (node (lf 114912455614661) (lf 9372026955618059157562) (lf 114912455614661) (lf 114912455614661)) (node (lf 14967038159) (lf 945832893064839180) (lf 14967038159) (lf 14967038159)) (node (lf 3490077) (lf 7748542328248197529636) (lf 3490077) (lf 3490077))) (node (node (lf 1378131176279400482) (lf 8043492070646436053020) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 61029271330887) (lf 141301338144850) (lf 61029271330887) (lf 61029271330887)) (node (lf 16980517069) (lf 9076473702282449567758) (lf 16980517069) (lf 16980517069)) (node (lf 3277139) (lf 7748542345840383574084) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 1237129) (lf 3359063) (lf 7748542346939895201862) (lf 1237129)) (node (lf 12215287987) (lf 6862945485923151052828) (lf 12215287987) (lf 12215287987)) (node (lf 131405666967755) (lf 9395511308) (lf 131405666967755) (lf 131405666967755)) (node (lf 15369609389) (lf 7305604285601620901902) (lf 15369609389) (lf 15369609389))) (node (node (lf 7674638256168252850316) (lf 3506559) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622837) (lf 8855274911780210950174) (lf 16711622837) (lf 16711622837)) (node (lf 134704738771141) (lf 17248600134) (lf 134704738771141) (lf 134704738771141)) (node (lf 1684412239320891446) (lf 891795194289242132) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 121506572230797) (lf 954863182198259747) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819226783) (lf 7600977388355065577518) (lf 12819226783) (lf 12819226783)) (node (lf 67626072694859) (lf 945833996200853518) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445881521099733975230) (lf 7231862351899992031258) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 92919941079177) (lf 7600833256674315042832) (lf 92919941079177) (lf 92919941079177)) (node (lf 972891882211819716) (lf 9371873840927309676616) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 778333) (lf 7231799293808627335180) (lf 778333) (lf 778333)) (node (lf 3309861) (lf 9224317882944665042980) (lf 3309861) (lf 3309861)))) (node (node (node (lf 110512261243017) (lf 3228003) (lf 110512261243017) (lf 110512261243017)) (node (lf 103915996995749) (lf 8043600157037493141532) (lf 103915996995749) (lf 103915996995749)) (node (lf 8781650092566125297806) (lf 1157555955648282638) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826438094895) (lf 7453232281387094294542) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1252030385236410391) (lf 711654505380560924) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 105015911276699) (lf 9298140884738121613342) (lf 105015911276699) (lf 105015911276699)) (node (lf 65426781003799) (lf 16778535034) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153058410315284664) (lf 11140382740) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7010483411371519295630) (lf 963883575726948419) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1548473) (lf 7379535397975390371892) (lf 1548473) (lf 1548473)) (node (lf 120410684874907) (lf 10067443734) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227907) (lf 134150754304026) (lf 3227907) (lf 3227907))) (node (node (lf 11879686309) (lf 8043708236831480463376) (lf 11879686309) (lf 11879686309)) (node (lf 58829979607051) (lf 9372026965513663807564) (lf 58829979607051) (lf 58829979607051)) (node (lf 1810593) (lf 115458116829196) (lf 1810593) (lf 1810593)) (node (lf 3195187) (lf 9224281855247157641254) (lf 3195187) (lf 3195187)))) (node (node (node (lf 95118293082253) (lf 3482023) (lf 95118293082253) (lf 95118293082253)) (node (lf 93696104730989123407757334) (lf 8855419025868775440412) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14027448465) (lf 1157540563022135318) (lf 14027448465) (lf 14027448465)) (node (lf 16175194289) (lf 8781451897892126474254) (lf 16175194289) (lf 16175194289))) (node (node (lf 7969822190145161576584) (lf 963857187447791646) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107765) (lf 9297996775047603634216) (lf 8389107765) (lf 8389107765)) (node (lf 118211661586583) (lf 1157562556476244038) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067032763) (lf 84672461881366) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 417827) (lf 1144050653250650179) (lf 417827) (lf 417827)) (node (lf 46734412161093) (lf 9371909858729212428340) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369933) (lf 13288669254) (lf 8389369933) (lf 8389369933)) (node (lf 3375377) (lf 9224317877447106904090) (lf 3375377) (lf 3375377))) (node (node (lf 131403384938639) (lf 8043492068447412797464) (lf 131403384938639) (lf 131403384938639)) (node (lf 42336231399437) (lf 9298276025712291807322) (lf 42336231399437) (lf 42336231399437)) (node (lf 15369543845) (lf 9002956940865608237068) (lf 15369543845) (lf 15369543845)) (node (lf 3522881) (lf 111063962566726) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9961593097067841052682) (lf 3449251) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 9076653869361651826838) (lf 8855220868584682405918) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14631485651) (lf 11141128230) (lf 14631485651) (lf 14631485651)) (node (lf 136905641074869) (lf 9224263827654508593166) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 120409073901723) (lf 837765192699297838) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228341807) (lf 9150666016837537234984) (lf 4228341807) (lf 4228341807)) (node (lf 8120901657) (lf 747674513084563468) (lf 8120901657) (lf 8120901657)) (node (lf 14020102025498824769596) (lf 135249997512726) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1324087980348203042) (lf 7600761199080276983824) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1468220762355195970) (lf 9371846811632964010042) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 6376087583) (lf 78074720927756) (lf 6376087583) (lf 6376087583)) (node (lf 3375385) (lf 130852890460196) (lf 3375385) (lf 3375385))) (node (node (lf 11879702697) (lf 6198817663272125448220) (lf 11879702697) (lf 11879702697)) (node (lf 14027432077) (lf 88521021915162) (lf 14027432077) (lf 14027432077)) (node (lf 16846282987) (lf 1125977980355641358) (lf 16846282987) (lf 16846282987)) (node (lf 3260747) (lf 135255903092846) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1368207) (lf 3359067) (lf 9002956974950468698186) (lf 1368207)) (node (lf 33538661834789) (lf 7822194192156302082076) (lf 33538661834789) (lf 33538661834789)) (node (lf 122609439695047) (lf 1098966829160628236) (lf 122609439695047) (lf 122609439695047)) (node (lf 1080992568731861164) (lf 6125057700878335901710) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 46731190542357) (lf 783705503086960656) (lf 46731190542357) (lf 46731190542357)) (node (lf 9150418326558640242840) (lf 8043681222930297585694) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1098999269854716114) (lf 17248632906) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905775308983) (lf 1107967979624251412) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 990895282853224588) (lf 1144014369366392867) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 516157) (lf 8855364992568851546158) (lf 516157) (lf 516157)) (node (lf 104576584825608357357961290) (lf 82472499068948) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1056895) (lf 9002749782979330211866) (lf 1056895) (lf 1056895))) (node (node (lf 6789194545579406164104) (lf 7527055287578597376016) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 972891882211819656) (lf 9371900862525073948744) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 761937) (lf 9076473701182937939980) (lf 761937) (lf 761937)) (node (lf 3227943) (lf 97867675353126) (lf 3227943) (lf 3227943)))) (node (node (node (lf 5033271307) (lf 3178857) (lf 5033271307) (lf 5033271307)) (node (lf 9002857885867424759972) (lf 7822257242551085383708) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436465225) (lf 2105364) (lf 5436465225) (lf 5436465225)) (node (lf 140203907735727) (lf 97866064740366) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1252047979033116695) (lf 1116978477548199964) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1126004373065261234) (lf 6715398561528040243240) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 103367511432038939215151126) (lf 1157540564901183538) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056315) (lf 13556596756) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140627843072142) (lf 963886874261880867) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1515697) (lf 7896044232040197341236) (lf 1515697) (lf 1515697)) (node (lf 8191345281055680184474) (lf 10335879194) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3293443) (lf 7305712378589747757082) (lf 3293443) (lf 3293443))) (node (node (lf 11611185293) (lf 6346382606463792283672) (lf 11611185293) (lf 11611185293)) (node (lf 99740291233316286277107722) (lf 9371909873022863589454) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 2105553) (lf 7305712370893166362636) (lf 2105553) (lf 2105553)) (node (lf 3391797) (lf 115460666966066) (lf 3391797) (lf 3391797)))) (node (node (node (lf 112160656195725) (lf 3195253) (lf 112160656195725) (lf 112160656195725)) (node (lf 105015642841255) (lf 9372026939125384740892) (lf 105015642841255) (lf 105015642841255)) (node (lf 14027399313) (lf 10805788698) (lf 14027399313) (lf 14027399313)) (node (lf 68727597867061) (lf 7305793436785970806798) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 50029859676187) (lf 1116979577060089886) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107381) (lf 8855337967672552390696) (lf 12685107381) (lf 12685107381)) (node (lf 9076798002144061571222) (lf 1098989370558283850) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 138004481663163) (lf 90170020102166) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1315079681447600162) (lf 6420151563962208682000) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 1459212463857246274) (lf 9372026952319524274228) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 14832853197) (lf 16375677044) (lf 14832853197) (lf 14832853197)) (node (lf 3490065) (lf 9224480007033692536858) (lf 3490065) (lf 3490065))) (node (node (lf 1071961176731410574) (lf 7527046284777389129752) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 12249052440094493409292) (lf 9372081032898448162936) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 8120770601) (lf 693632409685622798) (lf 8120770601) (lf 8120770601)) (node (lf 3227973) (lf 135253218738246) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13892968591) (lf 3277179) (lf 13892968591) (lf 13892968591)) (node (lf 3825655833) (lf 7379508364282998194206) (lf 3825655833) (lf 3825655833)) (node (lf 51132995624981) (lf 1157562554328760358) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135043461982748884) (lf 9076707889463073259534) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 119859250954395) (lf 927837185984806947) (lf 119859250954395) (lf 119859250954395)) (node (lf 4228309023) (lf 7527055302971760164908) (lf 4228309023) (lf 4228309023)) (node (lf 14564384921) (lf 945832896689225740) (lf 14564384921) (lf 14564384921)) (node (lf 9445872513900345000124) (lf 9002893895968383074326) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12282355879) (lf 9150287701274697891856) (lf 12282355879) (lf 12282355879)) (node (lf 14430101703) (lf 8855364999165921312826) (lf 14430101703) (lf 14430101703)) (node (lf 8523604047) (lf 9002650696090946486284) (lf 8523604047) (lf 8523604047)) (node (lf 3522841) (lf 7453286336677250744356) (lf 3522841) (lf 3522841))) (node (node (lf 11879686289) (lf 6715326497336932417564) (lf 11879686289) (lf 11879686289)) (node (lf 14832738445) (lf 1319048) (lf 14832738445) (lf 14832738445)) (node (lf 16175161517) (lf 6567716508253387145230) (lf 16175161517) (lf 16175161517)) (node (lf 3457357) (lf 137455463252086) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1630375) (lf 3408225) (lf 9224444004624952574026) (lf 1630375)) (node (lf 31339638464533) (lf 6862972507520915324956) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609439694991) (lf 9530515470) (lf 122609439694991) (lf 122609439694991)) (node (lf 1957999) (lf 7305649321597894688782) (lf 1957999) (lf 1957999))) (node (node (lf 1243039678521868309) (lf 927820693310562320) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 67624059232283) (lf 7896134291938117009438) (lf 67624059232283) (lf 67624059232283)) (node (lf 1761367) (lf 15973228654) (lf 1761367) (lf 1761367)) (node (lf 136356019486902) (lf 882790193923571732) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 52228882915351) (lf 1116994970222878778) (lf 52228882915351) (lf 52228882915351)) (node (lf 499761) (lf 9298140893534214635566) (lf 499761) (lf 499761)) (node (lf 121510733439131) (lf 107761266884628) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105599) (lf 6567788572444494970906) (lf 2105599) (lf 2105599))) (node (node (lf 828759099802173576) (lf 9371729694952907980816) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 58829174317131) (lf 9298140907827865796680) (lf 58829174317131) (lf 58829174317131)) (node (lf 1827037) (lf 7305658327697637818380) (lf 1827037) (lf 1827037)) (node (lf 3375405) (lf 115459861659686) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9814001127880497659915) (lf 3342697) (lf 9814001127880497659915) (lf 9814001127880497659915)) (node (lf 1098981675520925860) (lf 9297996768450533867548) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 7583965261) (lf 141303619682324) (lf 7583965261) (lf 7583965261)) (node (lf 1144046262788374734) (lf 115458251046926) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 118209782210711) (lf 819741997224189982) (lf 118209782210711) (lf 118209782210711)) (node (lf 1126004372998078618) (lf 8855220874082240544808) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 135804250415315) (lf 909834887673495620) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727732002907) (lf 16509747220) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 270361) (lf 1117010363385823299) (lf 270361) (lf 270361)) (node (lf 2105521) (lf 7896107282434980642868) (lf 2105521) (lf 2105521)) (node (lf 9224371956382669815962) (lf 1125984578365767706) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3416479) (lf 7305793443383040573466) (lf 3416479) (lf 3416479))) (node (node (lf 26941189316623) (lf 8043483061248158040088) (lf 26941189316623) (lf 26941189316623)) (node (lf 1053962173398221003) (lf 9372062995410194464846) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 194620672196642) (lf 9076599801972504543244) (lf 194620672196642) (lf 194620672196642)) (node (lf 3473723) (lf 137450899849266) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1171471) (lf 3162487) (lf 1171471) (lf 1171471)) (node (lf 135801968418983) (lf 7895963155152276619294) (lf 135801968418983) (lf 135801968418983)) (node (lf 1522263958689046594) (lf 1157562553523453978) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 1675407239156768820) (lf 9002893891570336563214) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 50031738740763) (lf 954855485616750627) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685058221) (lf 9371864816135868874792) (lf 12685058221) (lf 12685058221)) (node (lf 1777753) (lf 1157560358258262098) (lf 1777753) (lf 1777753)) (node (lf 1135045110511911098) (lf 7231871356900223533078) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 1026919682631073957) (lf 5829873768000938803216) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 116561924391109) (lf 9371873831031705026614) (lf 116561924391109) (lf 116561924391109)) (node (lf 16980353237) (lf 891820487486259268) (lf 16980353237) (lf 16980353237)) (node (lf 3277077) (lf 7748380198661611896868) (lf 3277077) (lf 3277077))) (node (node (lf 3288719401) (lf 6862999526919656341528) (lf 3288719401) (lf 3288719401)) (node (lf 121509793849541) (lf 76974941020172) (lf 121509793849541) (lf 121509793849541)) (node (lf 1925227) (lf 801718802353127438) (lf 1925227) (lf 1925227)) (node (lf 3162439) (lf 134153975529546) (lf 3162439) (lf 3162439)))) (node (node (node (lf 82209907429036952849072140) (lf 3441021) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639529) (lf 8043591150937750011934) (lf 8120639529) (lf 8120639529)) (node (lf 64327135043605) (lf 17248436274) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041811574325428) (lf 9003083042754686468110) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 33537051025429) (lf 1080959575597277230) (lf 33537051025429) (lf 33537051025429)) (node (lf 8523341855) (lf 9372026947921477763116) (lf 8523341855) (lf 8523341855)) (node (lf 16711885001) (lf 675618018558132238) (lf 16711885001) (lf 16711885001)) (node (lf 115457138711704186634616894) (lf 9076707893861119770646) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 31338833174565) (lf 7526983229984559317008) (lf 31338833174565) (lf 31338833174565)) (node (lf 4899528773) (lf 9298140900131284402234) (lf 4899528773) (lf 4899528773)) (node (lf 14967070927) (lf 9395404812) (lf 14967070927) (lf 14967070927)) (node (lf 3293467) (lf 9002893903664964468772) (lf 3293467) (lf 3293467))) (node (node (lf 16174686353) (lf 7600770212876601507868) (lf 16174686353) (lf 16174686353)) (node (lf 43435743043599) (lf 108862456791110) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980517093) (lf 7748308128972945932302) (lf 16980517093) (lf 16980517093)) (node (lf 3162451) (lf 9224443991430813040690) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 13490069641) (lf 3514795) (lf 13490069641) (lf 13490069641)) (node (lf 64324987297813) (lf 6862999529118679597084) (lf 64324987297813) (lf 64324987297813)) (node (lf 131405532684431) (lf 909805195020738574) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826572574767) (lf 9002749776382260445198) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 30238650343447) (lf 927825091357073432) (lf 30238650343447) (lf 30238650343447)) (node (lf 67623924949019) (lf 8043735266125826129950) (lf 67623924949019) (lf 67623924949019)) (node (lf 52232641470535) (lf 16375881844) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121147509) (lf 11006148628) (lf 8121147509) (lf 8121147509))) (node (node (lf 34636696838159) (lf 1080973869248479299) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564857) (lf 9372062977818008420398) (lf 1564857) (lf 1564857)) (node (lf 138003676356819) (lf 130851011411988) (lf 138003676356819) (lf 138003676356819)) (node (lf 3162371) (lf 108861986488346) (lf 3162371) (lf 3162371))) (node (node (lf 11068316686594672459788) (lf 7600977371862391160848) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 58829040082955) (lf 9372062992111659581512) (lf 58829040082955) (lf 58829040082955)) (node (lf 1826977) (lf 97865930522636) (lf 1826977) (lf 1826977)) (node (lf 3506477) (lf 137450094542886) (lf 3506477) (lf 3506477)))) (node (node (node (lf 24740957921293) (lf 3285391) (lf 24740957921293) (lf 24740957921293)) (node (lf 30239992635415) (lf 9371864809538799108124) (lf 30239992635415) (lf 30239992635415)) (node (lf 7583965201) (lf 10067386390) (lf 7583965201) (lf 7583965201)) (node (lf 1144045712696787118) (lf 137448483930126) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10330573028833030774806) (lf 900806791725080606) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 4094124061) (lf 7896017203845363302440) (lf 4094124061) (lf 4094124061)) (node (lf 122609976631495) (lf 945864784204152902) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827243499579) (lf 945864778902454292) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1319065) (lf 1117024657037197379) (lf 1319065) (lf 1319065)) (node (lf 581699) (lf 8855392017465150701620) (lf 581699) (lf 581699)) (node (lf 6241869853) (lf 801732002264268838) (lf 6241869853) (lf 6241869853)) (node (lf 3547567) (lf 9002902905366661087258) (lf 3547567) (lf 3547567))) (node (node (lf 11142328850567662002214) (lf 6420178589958019465240) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 128657491869899) (lf 9372062998708729348180) (lf 128657491869899) (lf 128657491869899)) (node (lf 1876165) (lf 9002902897670079692812) (lf 1876165) (lf 1876165)) (node (lf 3408193) (lf 130855037943876) (lf 3408193) (lf 3408193)))) (node (node (node (lf 25840603750411) (lf 3309943) (lf 25840603750411) (lf 25840603750411)) (node (lf 7010591510958326464662) (lf 8043555122140730982430) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119861130461395) (lf 1157559255659610148) (lf 119861130461395) (lf 119861130461395)) (node (lf 139104933028053) (lf 7748524301755060109326) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10404369013426366930954) (lf 1144006672784883747) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 16980091053) (lf 9371900844932887904296) (lf 16980091053) (lf 16980091053)) (node (lf 5973385289) (lf 1157562559563251828) (lf 5973385289) (lf 5973385289)) (node (lf 14020102025499227619420) (lf 111060741341206) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1368103) (lf 6641530507245635469328) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 9372062982216054931510) (lf 1630279) (lf 1630279)) (node (lf 16980353181) (lf 1071967771116290122) (lf 16980353181) (lf 16980353181)) (node (lf 3211543) (lf 107763145932836) (lf 3211543) (lf 3211543))) (node (node (lf 7583703085) (lf 9150395792063801491480) (lf 7583703085) (lf 7583703085)) (node (lf 121509793849485) (lf 88520216608782) (lf 121509793849485) (lf 121509793849485)) (node (lf 1630370142700265546) (lf 945833992576466958) (lf 1630370142700265546) (lf 1630370142700265546)) (node (lf 3293511) (lf 134154512400466) (lf 3293511) (lf 3293511)))) (node (node (node (lf 97316511015053) (lf 3359103) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416639129) (lf 7527109338470707314718) (lf 12416639129) (lf 12416639129)) (node (lf 134704738771155) (lf 17248583748) (lf 134704738771155) (lf 134704738771155)) (node (lf 66528440148023) (lf 9224470993237368012814) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 85837127663781805736280084) (lf 1144009971319988270) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 17114325179) (lf 7600959373956556062766) (lf 17114325179) (lf 17114325179)) (node (lf 51133398278171) (lf 801718808124735502) (lf 51133398278171) (lf 51133398278171)) (node (lf 140204578824383) (lf 9224470997635414523926) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 3288670245) (lf 7527028265980833103888) (lf 3288670245) (lf 3288670245)) (node (lf 119310502125765) (lf 9298276008120105762874) (lf 119310502125765) (lf 119310502125765)) (node (lf 17114587351) (lf 1071933684510261260) (lf 17114587351) (lf 17114587351)) (node (lf 3490079) (lf 8781559996377811468324) (lf 3490079) (lf 3490079))) (node (node (lf 1378133375302656034) (lf 8855148809891132719132) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 61028197523471) (lf 141303619846260) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980517037) (lf 9224047654872394416142) (lf 16980517037) (lf 16980517037)) (node (lf 3293523) (lf 9224281871739832057924) (lf 3293523) (lf 3293523)))))))
set_option maxRecDepth 524288 in
private def p31123 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb2e40987d2845f0b2c57888430e2e1c6c5af871916c21c745ae85cb15860ccc165822f0c1a42a48798b24845f210c38b871b16be1c645b08333065a17041178b250c9e32c48748c5e90871c5c38e8b5d0e362d7c2e48b550b962b0c1658333065a081c42185c1046d210e38e8719066e0ccc306815110852d5e0a882368edf1cfc3b74af18b7a16ea165c7170e362d7c38e8b5d066e0ccc16585cb0b922b0c5aa884380420662165c7170e322d8438d8b5f059619345ad864b186e43d42f285b90e3a2d742d785cb0b922b0c5aa8151219e1852165d0f7029217942dc87170e3a2d7438c8b610e1a16bc2d58039035e2bc430a90f103be0b2c0d183ed0f321e7439b873b108621e4373858f0c862d5c0028390a1ef43d42f285b90e2e1c6c5af871d16ba1c642d78ca10cde43c4867861502a2172c56150f58b721c5c38d8b5f0e322d84592867121e7193c65050f18e2e1c6c5af871d16ba17245aa4c378b7200e438b871b16be1c745ae871916c21c342d585a5186e05240d78af10c2a077c16581a307da1e7424a873b16b621e432685430dcd30de38b871b16be1c645b08333065a08dc592864f18be30dc1088207196143be1a587cb8b6e1f2c876c86910452d5e38b871d16ba16bc2ce8337064a185c0e7842715f618845ab50eb8b560ce419980c5000e0322874c211186d439e155820aa1cb0d0401983ac99bb331c1fa8cdca0a3171482850e38e3a1c642f0860a8ffb116c395c0030ffa20fc39550e1855603a20b3c78d02cd437e38c87170da214a422c50dd866e0c9400b80110391284e86e82c1057a284a86eca0b059628da86ac44921a9431e2ce8717218d436e09e810aa1b3165437b887f1029435e7c39098937f017402d89bea1ab0d441c450d389e2123a864c4430aee433486485b307664346278835ca19f0d442aa83f0a19b15342a7835ca1970ecc21149c5938a01644e847bf8f7e0c6a864c443219216ca7c3cf87063543261bf8422a18f108c21485e90c71431639f8820a18705a412f50c18f7e42fe43a8798a17b05ac0e4481d8e7a20742ca50bb8596151c0d183cf0f3e1fc640f87f09f0f1ef443fc88110fd1d7e435875e9f073e1c2848f828f5f21d43d750b9832e42de00b838ea16b13dc355477390b61dca859c5e30c2542c615490af849e082a856c5e30c1d42ae0f682d702a206ca063c13f018e16ac19d47b190ce1ec2854c15105ae08ba093c13b024d429e63b8c73067542966328c690675428e17c82ac985f30b4617833a818f04fc06350a182760bf409347fb8fca1fea84fc85b0e891bee387856b0df5427637e869a8f6b22043da509b8bce16ea84cc70f0ade1bea84bc70f0df5425643a877890db216c43650938b8a16ea403c881100d42463c68162904b20942db50878f221d8641f8760a04706f460c445982be1c7438b8337064a11642f386370c720fcc0da81c9083e10642dd9027028a321c2df85c118fe408c1bb9086a11f1ea41b247df90261f7a846c71b0b561694325849508ee2e32845c7270ee51e5600281968e6b1cd43ca47d98f2a0da439a87e08e4b1c9419f87d906d141061a190408e8721ac3a150898b5e167429280150845421e1b281630f531f7c40987928e5b1ea439690858e56000a827c343209d417e38e87170c6d413e251904186d2116c56fc7d910d61fe23f2c85b0fc9116638c8717208211643684ab5869e1c863e587210e3f1c7c0014829828a417a22cd04f210a421c22c8c9a8f131cd43c44459992a16942d585bd091617040af8325066e072c27e8717066606446508c7f204611c422c8adf0c4a2ad222cc343028a16dc414872d0ffa1164650847118fd19ce1a1871b0e3216dc41188290e421cb43c087fd029a116410684690ce5421e82085baa10b4104841c5bf0b7541ce38e871920e542061ed835ca0ff0d0c22c507da0921fda81fc003207e053a3a9c8690ea5037e01680f501bd41b60a2906ca0f70d0c327864d03fe41bc22c47ff90261ffa83bd0770b6d41e62db845920ef20a483ac83f0ff91e362db878d10d62092839c3d90c1541c61a1845b040241be3ff88130f5541b60de8166a09f4104292904ea0d705e40b25069828a090482ac5b720aa0802833c71b0e2e0ccc19286930d2a132412f506581ea026a831d0290f4d41860fe87a70e4a1e340b2505f8482080282ec8290b6d416e4348780a0b3415c82a85b6a0af084c0ff50559052414e41f87a88e4f216c39350518e361c641148670a06740cc1d8504f8b76413c64d47e990261fa2827c15f064a0cdc0e585af0b56167419985bd0b7e17040c8904f208e10841c38c8f18fe408c64383f506ee2b2a827d02306660cdc0af819119462b9c34f8ca095cf1c7438d871715d62b9c30f8ab88e530ebc3f28729209b1c9c0015033a0661f92825d0350fc5412643487caa08f1c6c38b84c50d2541161a085b6a087059c81cd0390f1941062f58c8f20823142398c5b710561cbe398872f0005410601a83410bae05142db882b0e621cbc0a28002a07f1e04434871ea07b0da481dc7d920731c94391c723000540de412903590d61f62819c7292063209c2db502f8d260964266502d898e119a815c85b104d40a6435878ca04f0cfc1a08cbca04b0514634502382f23172810c14502cd407e0a381fca03b0cdc19981690321) (ReplayFast.packedGroup 6 0xce40958aab019a2df430a85ab066611ee13b842f818a279213bc7170e3a0c942ce8151013a0ce40958aab0e322f3438d8bcb0e1a16ac2d284e704f2028404f8bc1045e117426785310cf21abc2dd82770c96193c2458b4f0b8e080c5d24277859a152c3718ac30d45008e38c87170e3a2f34166854b026a008438d8bcb0e1a16bc19c83370c9a1384371887310ee21ec39b87390e7a1da440b88030efa165423d90fd079228fc1d98bb5086610bc4d58b9b01162c240118ae913ca09dc0604615865a0c942f582b282a31c6438b871d179a0b342a5871b17961c34199832d17c21cdc4398151164a1b9c30a8b4e82a32f8439b88730fda1c6438b871d179a0b342a5871b17961c342d785ab0b4a16745f281510b821b9c325864d177a1e6451f860b21c6179424a83450702108462f83cf003f010400f89aa8f331c7438b8719179a1c6c5e582cd17c21cdc439854b0e1a1b9c3268bbd0c9605442d585a516b5067e2e3835a82a31c5c38e90bd174e05445a7808d175105465f2814917c21cdc3cc87170e3a054457b80050e321c5c38e8bcd059a00842d78339066e021c4d5803f03ba067a85ec33706660cb41928c2e983b1c7438b8073007e2bdc0a890eb00512f965f08737217a192c5f2871d0e2e308c5de85af066e0ce4010808b13561fb438c8bcd0a9616ac2d28c1d092a0d141a88a3f008210e41e750bd8e3a1c5c5f0873710e6309e38c8bcd059a152c38686e6983b1c5c38e8339066616ac06489e5011a2d3c2d783370042022c4d58ba7183a054401f8af698471c5c38e88730e322f34166854b0e362f2c386864d0dcd30760108bdc97c31c5c38e81350e362f2c3b490eb13ca139c13c80be975343ac4f24b5d826e152c04690fc96371c6c38b82570d291f0609b90f08ed71c6c38c84850cdd1d3618d80bf0f821d2e433876a87fb1f0418d410ba1820c6a010c02102160044002800f2215042e38b871b0e3a2f2c2d78339066e022400f801d1751008638e87170e96002419b8325000a26ac0858021173610f40e4800b0b5e431c1fe91008e97042c38b871d135616bc19b833307121d2c5cd843d16ba065c5fa816b218e0ff23a5cb3902150ff608587170e3a26ac38d8bcb21d62794273813700721c645e6870d176a1d2c58d863d00ba07646138c1d00ee0ff41fa874d18461cec1ed881b147e151c2ca474b866e0c9485e4389866e0ccc00b819682171c5c38e89ab21d6279409b803915d207840858ba717c21ce43a5807b00ea10cc02b8bb506da0e225f0c7170e361c745e5827909ce04dc2d785ab0ed602fc04e838f10cb1c7438b859d06720c941b68011176a2f84097805b1555042e38b871d13562ba40f090eb13ca1c6c5e5827909ce04dc01c8719179a1c342d785ab0b4a167419c8333065a0c94002800700160024014812f1556444403d874b0e721dac43280bf2212028404f8679178208bc35184cd04be19343278387177a2d3c1a8845d0406013c078810aa2231c5c38e85af0b56167421c8433147e2ed421183db070d443e09b80c100f644363b588670e95442e2d785ab066e0ccc0cb838f174d442638e87170b561674199832509a6099c5e080a3045d441e02d8be087131c5c38e85af066e0ce404489ab0b561674219843d08722ed45cd8a3f08460f6c1c4510586720ccc2d580c4a20712945e0476d903e1db2880cc7f06ee321a87fc71d0e2e071c31c50fd859a040a62fc71d0e2e10dc2168bb4964b193c5924ba98e3a1c5c5d485c918bd2ea638e871717522e6a87dc59521f31dac4338818a1ef1cec3a650f1818243c408150f58f4e21664358858a1e7061c5d541fd828e1c6c38c87170d261a5433884970472083422b906f03f943a62e28670a0c305148304c5f8b9e2ba25d5c5c502b52ea62e58ad4974f1c7438d871717962ba42e78b9a974b0ccc196822c8ea30d3c3e9814c8e7f1cfc3a84ba3a06e16da5b5c71b0e3219c259cc5af0b560cdc199802121712c262d78339066e00940454ad784c209041174823904616da51fcb39147e1c6438e86110e2e1c6c5d48ba7161205442e58ad696731c6438b871b17522eac59c8c5f21e52c2638c871d21d2184251fc7190e3a18440d790f5147e317c6504a3f80721c6438e8611035e2e9487a8717174e1c342d7859d066e0c9487b85bd0c16438c2f185e516d628fc02389a50272078c21f807b000a1d3c0e784270e7a2c245d188490c42190a87bc7190e3a18440d790a8a1eb1c6c38b8ba90e322eac199832d0c96193c11b8b38a1e31de443a8768974b1c6438e8611035e1c5c19b8333033243c456b4b6b8e2e1c645d5870d0b4a16741968325026a152c16686e710f61cf43be810101960acc2998b6b01a22e92878c71d0e361c5c5d485cb174d211639d88448c2b192c11b46118c2a16e430850e9866e0cb40d950a986660cb411b4cb18e361c5c34a4bf597f20ddc5fa4c5f8e361c6461bc5bd0ce1300638d87190b7a19ba5b0c1af0c192ab604e822f013e167419c8325155a04bc117871b0e2e00140078beb048a1a546004b5f8022134a575caeb025d2ab638e871b0e2e2aac2e48aac95d71c7438b8aeb0b92173c5ae8ae895d71c7438d8717179617345758b5d801e1e5619b83330f292d6e1a8849496ab41243eb4b25858e1b9a561c863108721d443947d38f0e)) (q (ReplayFast.packedGroup 6 0x2e545c886b317252b6e19f908f2041216e42d883c95af40a43e64acb828e4152556c71d0e362ab20b3c33f028a059a561cac315ae3312561cacb15852b665db8b110c3e2ec24f2c71d0e2e27945854ad79982129c6214acb894612ac6234ac98de628fa561ccd7094a312255bc5cb0b9a2c0a556cb19156e173c5804aab867e40f2533c6b90d7a11ea527d07708b529363c68164947f328c19b832506660cb48528ad7214d28e656c8adb0b922b2a50ac6f30c55281638e871b16222c3c2e48afe93cb2ebc30f8bac907721ac41d482d905a16da4d5c6bf0d7611ea4cac61d132a016c53349938c4e188400f4827904e41124c7c98f133e01944bb498d828a42424b8c87312f601944c9487380b6017453248658b6e40dc1b2474595fe2e1c30f8b828e4f044c03480030e4e1d12431c135011e09d406046698cd216ea401c1ef010d1e662bc870a871b11440fb808887170e2c2d4838c8efb110486547798892153c2d9476b8cd6155c37747378e320a1c33086a8821f04f4087427f859a1b92058c0b104fe1cda3b4c5bf06b11d3e2df835c8e7b13ac2be84430b65040e09a82c9007e040a39dc0032116036a39cc27909ce165487c80bc8e6f13bc062470d8b7e0d6a367c3db009d151604785450f811a8e4248615903e1d3a270c1e3087e01da23dc7190e2e1c6c5e7801f09c22e8459c847a89c31c5c38c871b179e172400f447b8b962bb2217c19b00a50e262a590fd04ee1b9a19cc38106b10ac62e1876a84ef21ec117c81f0ef905462e185ba8047008c5268a3901ae2812011c023151a033c5bc40ff98a232ac14f8c76818f1c7438c85bd0c19022e00f871b0e2e2e042e58ac8804703440668aa8804300844b880451319008602080431429007e38e87170b4a0ce41968021003e043c527401f80421c5c38e85af06720cdc00f808b1356008c51f804117b9008e38b871b0e3a2f2c19b832d0666007c2d783390042022c4d580230e322f3406380ff0c9a193c5de8b4f219e2e9c5ee803f16ae2bda07fc0c7003e2ffa063c5af0042008c2d283f10b7e1c5c38d871d17960cdc192832d0666054404e801f018e279413c84e70e322f34166854b0e1a16ac2ce864b0ed61b9c439873710c61a8c33c84cf1782129c5fe401f8046054404e87190e2e1c745e682cd0a96008438d8bcb0e1a16bc199832501fe2ef456189e509ce09e400f864b045e28fc8678b9b155a1b9c439873710c61a8c33c800904cd08be2d783370672008438b871d026a1c645e6854b059a03fc5de822f04ee040402082b0803f04d438c87170e3a2f342a582cd01fe2ef4117827702022b0c4f2871b1796139c13c8615011a2d3c2d585a506660cb424a82370b8e0e2451f801f06b10e2638c87170e3a2f342a582cd01fe2ef41178ac313ca1c6c5e584e704f218542d585a5011a2d3c199832d092a08dc09a8277020200842d78339066e0d4460e82b19356001404342778e2e1c7407f8bbd1586279438c8bcd0a960b34117871b1796139c13c8615011a2d3c0a8809d0e1a16ac2d2859d06720ccc19683250efa1cf443d82770c96123c24a8231056228fc1a88b9b155a1b941018b7d0d762f1422e8bc101422bac55542b18e321c5c38e8bcd0a960b3407f8bbd045e2b0c4f2871b1796139c13c86150b56169413b864b011a2d3c199832d046e12542e383450ef61cec3f7802307820d641c0801f078216bc2ce83cf18be438c21042778efa1cf443d87170e3a309a117c02302a2027438e87170b5616942ce833906660c94065812b155603340678b7d178a14cc367847a81ff008c0a8809d0e321c5c38e8bcd059a152c38d8bcb0e1a16ac2d2859d06720ccc192864d09c203fc065812b1556033c5e285330a5e1abc22986e310ee1ce44018479011e10ba07fc7170e361c745e58719179a054404e82cd0a9616ac19c8333085e138409a8279011e03fa011c27700461c7438b822f178a149c0a8809d0e3a1c5c2d5859d06720ccc1928005001604bc2668aab1782028421742778e3a1c5c0118151045e2f1429382b10e3a1c5c13b8389177909de38b871b0e3a2f2c19b8325065a0ccc0a8809d018e279413c84e7026a023c13b8c2287131c5c38e85af066e0ce4010808b1356054404e85ab17ba219402090d5147d0ac638b871d013a16ac2ce8ba707122ff4266910317f108be27e802301e603bc27e80230196054404e80f30e3a1c5c2d5859d06720ccc19282b10ef203ac09780c50ed227940468b4f040608bc0518bc10e361c5c2d5859d0d2a2d7a3bcc32d064a0aba3b4c151013a1c7438b85ab06720ccc062876913c90ac627e87190e2e1de2011c151013a1c7438c87170b3a0ce4192812b1556008c5e280cf1586279404f822f0ed202345a782b118ae1de62f586d085631c6438b871d179a0cb419286af0d762df410182b08ed31c5c38d871d179609e42738719179a0b342a58615826a03fe07f877904ef1cdc3b480c08047054404e87170e3a16ac19c8333085e008c38b871d064a16740a8809d067204ac55587190b4a02845e082770f322ef422e85310bd61b4a13bc7170e3a008c30a8277177a1e660478c2880471c5c38e83250b3a054404e833902562aac1968117019a2df43cc8bbd1586279404780230d5e0aca561c151013a44123ccc7170e3a0c942ce8151013a) (ReplayFast.packedGroup 6 0x42a45588ad515a22b4c5678abd0c3e193c66d497d807216ac2d7838700ae25f40028bf4a2630cdc199912f833200240c8497d8e3a1c645678ad312fa10dc2a384e1079a1fb43a4512d8bc218da895c5e5077544a614086aaa24f15342994289802e0732013c02705120322892c4f109d20dc2891c52908c9448634f85d0875b0fd41d6511f90861efa88ec4a708ad446e23484fd08c944661208164a22f09140b25115892e444e2348462a22311a422f510b8a52119a884c329065e08c2882c2430401440e16b81e5067543f634f85d4a1f319ac36b50f18482407a32bc69f0cad43b61c08196976f089c5db50eb89ea0312871c20d02b5412e0b281732095435642e8790a097412c0ad50cf822202ba66bc4a719ad432e25183669f0f3e1c37c50c78fca0eba862c283032d430e1148206a18313f483f48038896200a85ec49706d142d62348464a1230a0435448638fa6052a134c3f710c50996134831f04c9218e4318364a11f0ddc1a5508b8b8612141ae507b89fa125c233451f8a2a147c2d95077848a10aa839c48508c541ae03f804ca0af41241a547218e420d2a82ac3f70fbe0da2825c20d203d209e1d687e5104d41161b98354a07b0ec43fd907ea06f1bc4344502f8bce0542815c0eb027a041c2d94f7788ea115a752c24317f93a86234907e99af09140574ccd84f21f1a65ac6f10da92e8e5d18c5e98d311041ac4c5f87ea0da262bc011002a37c2624c2452041311e3af80ae8eff1dfc18d4c4389fa0ec2614d04b0761219e433885e984f2e8c1b34c23878211a41ae4c1d89fa116a5ffc213029d2ff6109901e97f30dcc234835a97cb1a1c2e7816497c30ddc1b34bdd91021be25e7c69f0cb12f3643385b697970fdc1d6904b06d12f161b38bc395be115a5e0c72f177b1eac80f4bb7854a08225dad01f0122115a5d9c215203d2ebe2e3815c87d70fac1ae4bad8f5a407a5d4c303025d2e9e1fb8aaa974b11c423a8ea097273ddc2398ea4969f1ffc3c34b25836a2e4a4e2c82510b21a1a4dfc5e72125265623884569103207444348758b8e0d72435c343000521a6155820890cf1ffc22b4863875a0dcc1e0835890a341f41a7484d8ca607fa423c50908b520fe1fb83689073190c42288148ce7050c33948318c4e265239cc1370e710e2609a838883fb0d0c0fe482f828e41ea2a2c4e30a8920ae4df89c4903f419c5a7481389c6218a13fc71104fd202e3898b248f9309f4861434f867a0d3a080c13502011bde38786f68df31c3c37c46f58e1e1bd203ac13900e90d2619e8348869b0cf41a6434b867a0d2a370c7110dc1052e0a1814a86c70cfc1b14367867e0d9a0a6c143029901ee09c807a80ef04e403b40c1826e030205ec137017902fe09b80be8dc71c4437146e78e221b9a36fc7110dbd1b9638886e4875b0d041d643af86820eba1d5c34107550ea61a083a887630d041d846438e2a190a3dcc7c90f711e863e487a08feb207c40547bb903e1fd23bfc81f0efd000e3dd80028f5b1eec3d647658f761d923adc7bb0eb51dde40987768ec7204c3b1475990261d622efc8470bbd1fbe42387ee8f3b211c3ce480990ce20223d9c8670f65204643a88108fdb21d43f64037910200da407c881101d208641f88508eeb20fc3ba4757907e1d5a40dc86b10612066434884c902f21a441745df9072177a2dbc82b0b6d16564108594902b206c2ca47c5903216523e1c8170b291d0640a859486371f1418d47338f860c6a01bc741006d000e399800288af0d0c22b445b8686116a03cc13900f12e860a3905683ff051c0ff4165828a05920b1c14502c50da619f8368824704cc0914b5b8bd62d6a3bec5770ef91e6638b87988ed71c643b54b9b8e3642d2401c1411005138609c84e08113050404440878282021a084c13d0211043609e810c825f04ec097412b827604aa324c71d0c91032609f80c8818704fc06140c5827e03125cac5e520e51ab638d86ac8e171c5c38546ab8e361aaa354c71b0d511a9e38d86a68d4b1c6c3524129827604a2096c13b02591c2638b87088e0f1c5c38347058e2e1c12381c7170e051bbe38c86ee871b05041c640b1827e02c25c9c64107e618ea3e3c31b0b2a43143e347bd8f7a0c6a5c8c31b0f921f1a5c3c07d00a120f609280f08857051483544258b6e40ac41e41d38856166c21241cd839a0c840e94b85837a0ffc3934a158bb228523d1c8810f452e0e81a87829703051c8384b0b8e361c5c2d5859d16152df638d8717003e2edc2e48b8696f317642ee8ccc96df1c6438b86d296bf007c38e871916de1ad45d94b5b8e321c5c29586d0969f1c6c38b85ab0b3a0ccc192825f099a1a62576c14315d92c3e2558368961740bc34a49a9953601644d4472780621c9a584c69f0d0d28e638e8a391612173c2e58b8296131c7438d8bb10b9a2e1257fc527077d2ae638c87170a4a1b4242ec83f10b9053e0a1814e90df20fc4374ab38e3a1c6c5598b110b962c3a22cc52b08b12ab638d8aac94731c7438d8a38956f2bfc6514aad955a2adc55c85c915612c0e63481bd19352bfe64a84a3190d08060a3820086cb0cfc1b24af7867e0cf465a4aed829e1e062db90ed0f011d460a1875095cb1c6c38b801f1792172c5724aeb8e3a1c6400f8bc30d6a2dca3ecc33f0fb240823a2c71d0e2e1d12574c7190e2e))) (q (q (ReplayFast.packedGroup 6 0xe1c533824713264404651869f173a1ac45cf42478bca091c55c8caa8c331e54321424795ba264c533801f0bca189457b815f0b5616bc5698387018e192c38e871b0e2e16942ce848b09962b645c48b8f171a2e2c561856b0d3e1a8430c85cb013a1bd4566888302d21ecc5a982f1048d2b66063864b16d62b6256eca67003e17943128af715b2031c3258ad30e3a1c6c38b85ab0b4a16745fa8beb1572122c2658b0119823314238869f17762efc5dc85cd0d022b745ac818720392c061bb8ad895cf2f0c1b44a678bca1894569910114ce417c5804a67803e17943128af716360cb41928ae7055e264c2d585af15a60e1c38c87171606299c5b386b116c92c0e1f9801f0bca189457b8b1b15ce2b646598cc706ca1f5c82d904908b2031c2f2871d0e321844305819b0b822ffc6304b0193262c042ec8c9a9603007c2f28af716362b9c6554af78e3a1c5c19b83250396072420c863695cf0cb41928b6f16b60ab24c9c0c70b5616bc5698625070e179438e871b0e320cdc199832d064a264c2e0860b0782440456a8147204a24848538b1b0d3e328a4c9cad915a6189438e871915ce18441e08af718ba44044c94ae795a6189457b8337065a06cc5ca83f3190e440443246838d3e1a0a56ccad318fd2b2624a84628c4b007c2f286250e3a1c5c208863695671f7c1b24ab18336052a4c9c14321dd1d160e78653801e072a312c337064a004400b81d0818f179438e8719194216f430583e1018e0cdc1968997036511661e0834a803f2acc00f85bd1941007e5588c9b0c4a007c2f287190e2e0cdc199832d064a194c2ec8ca3195632c436986d116b6428c22c8b1b2149194e3a2801f0c4a2b4c5648c7f067a050c38d87170b6e1ffc65190470d26325424b89948c4b007c5698c7f1562326c325801f15a6179438d87190e2e16ac2d286530bb232ac36885250d3e122c64a8471177e189458a4653803e1d14329869f1326104c00b8b028ca719e438d87170d3e264c58f8b010e321c6c58e8ac9067a192c00f8ad30bca1c7438b85ab0b4a1b4429283b30916184458a819b0ca62bb2564c01f0bca2aee4cb8c5c9567007c557c5e50b752ab643786c2949f06f40b1447b80621cba0c7c7cb0699007e55885af0b56167419b8333003e2fa423d8abb149e063c1c88aaf084e2ab2557c0110e89293e0058744947f437c852447b88f6170452749978b8216ea23dcab1193611ec5588b790d5e1d1438d8717132e411c5be8cb0932f2acc192874515621c5c2d7859d066e004400a800b002e109c097808916062c4c5349107132d281642187c288f71abc3a2847b1602005c51f447b864a0cb41998337214e323c35782af0e8a1c6c38c87170b4a16748238cb10d2614b464a8239092e141c5758b8108b620043d6901f041a281423d8c371941281630f8b168ce716f4502401f8e8a2ac400b8c9b0ce62abc33c801f15912abe2df8a4f8b76178c65546738b7e16ec2f18cab1946007c3a285bf0b76175c38d8717066e0ccc1968325208e1a4c24b90a7191e32540a38a4e803f19cc38d87170d2a328c5f487450ce6005c2df85bb0bc60cdc1998ad91622007c3798cdf18de4144630819102f22b9c33e8aae96232fa43a2801700222c0a56ccab10e8a005c34f80111621264e4c9871d0e361c5c56c4b1193261c6c2d7859d084e2c0c58846738e8a16fc2dd85e30bae1c6c38b8673208e2df63498257092e323c6558341204a417483a8c95160b141c22d4a4f8682141c52746739562326c2df85bb0bc632ac11c8b05191e328c2df85bb0bc6175c2d2859d0de6328415890510a5a325462e850715ca05cc3394b058b7e16ec2f185d70e361c5c5be8cd319aa1a7c379894716092df62df85bb0bc6175c655834119462c1638d87170d3e1bcc342894510ba417255dc0170e89007e38d8717163e007c19b83330b96172455d90ed16092c5e35a8b1696d732842388c9496bf176459cc23f15952c0e19b8333065a0c9481190a4960332ac559c6f319452816199832d045a2daa23dc71b0e2e11ec5e4864f0c9a407c4f2d06f20fd20be35a882e92fb1e0c8148164910b40e40b2486598ba050c432474592fa323c558874519351e5642288848e8b1d141fa8c868e8b27942d785ab156216744be84210f2a1d141c780091606001460c49e58b5e2ac42ce897d08421e543a28b3915651e564be85af156216742108373190e0fd450285af156216744be8421190e0fd41b98b010e3a1c6c1968325155a2df430f8bb1197227946558b5f055e2c6c3ca8b03183127961fa837316fa16ac2ce8ca30cf61a7c37989e519be0ac42654cb98b7e2c662f185ba9327264c38e871b0e2e2c6430e8b1e96032fa42d585af070e2ac42ce897d08422c025f5ccc706ee32e25f4cab119352e562f283e1077525f64be85ab0b5e2b4c1c38ab119362c068808744955b2ab44c98a388e8b1c7438b874513262c0430e8b0495ab2bdc2db82cb18fe44041a5497d92fa2b4e2df8b94959f0ddc5674ad196aa0d924bec97d07e6440463f8c87159f0d9482b87d6957b0ddc877497d8b3a16bc55884290bca1c7438c83c10c1617042df897d001e00145f4817917d52ac638e87170bc218e24bec5ab0b5e0e1c38e87190782184438d8717066e0cb41c984190bca182c2e085bd036644c44be807d17ea) (ReplayFast.packedGroup 6 0x12948204b1185b617f43b588748ab7183430782db0ab61bba585c4450c6207ac3244b0386ee174c1b28b018fbe20d257bc58102512bae05783690eca1f82574c4e915cb15f415b4ae38dfa1a4a56ec2fd0af6039c0954adb8bba14341d84ad9868240ca56ad029206a0d9c33f8164910b051411f888495a7013c566c2dd21b52b1e14086ac95871a3c8484abb89da1aaa55cc4c908c52a3614586ac94cf42fc0d04a5f8afe0c14348870694b70f648954a4d89f6031251fc525077928f61f683589473153c2aa8464946f014c02781ef0111007e00f91028ef3007c815451f803e147a39ec01f0ef116ce00f873c8677007c86442b7803e16ca15ac01f067508d615a831d056d08ce11a8327046527961e089c587e60eea37ac6f5154d264e0678a3690cb00ac39747d3869a1f4c0a6486388260efa41ec33d0e6120be2b982f721b1207e17b86f88e8b1d141a747d990fe1be23e5ca3d152a03345b447c98a5203aa3d9c9e914be034452d4781873a1cc23a2c1430f951c760a28a4c8e370d0483c4719847e407a38bc33d10591bd65bb80cd149516be0a185ae8c4b416c0a645af8c9e1e040a645ab8a1241fa2d2c035076110962128a148b3b0dcc1a6441f88e20d3219bd05d0667414c80f432d8782014a192c86306990ac60a2878d20d9091e29383bc83fb1acc54641c787b60eea0c8c469069903fe12189c4818f002c0cb408b8cf21bda00fc0c7191e1bd400f406f82f2058a00fcc87003e01bc55d80ff0115063e0c381588117007c0378abb01160dcc880876907da0f046058bf3005e28e464d81870bb631740a1882680df031c2d7859d0842108c2f090fe803f007c19b8325039607240378aba82df087c0a640ff87ea326a045c0c7191e063c1588191038e2dbc0fc81fd003e1c7438c816f01fe32c4655808b02d2407483385c10f6618348558ca1192a1c6c38c8507048e2dd43278b7681ff063c38d871701fe1a52123c71b0e321c5c5a48b4b105e2d3207fc19103f2063c15881c716de03fc0b7801f066e0c9412381690f9220f40e442478322063c15881c716de05bc0458caa82df063c1588191038e2dbc0fc80c7003e1c6c38b85a50b3a14b4833816f0d29071e0fc81470e361c6438b832d064a0a4415782ad0da21a4c34a84fd0a52125c11c907119290646158818f018e007c0da871b0e2e0cdc19683250322071c3a282af1636072c20f86951576409c11c899707e6091c65e8adb18d9091e2ee8865190d071e19b8333065a0c940e38b1b147e091a0e3c33706660cb419290a68323063c00f833706660cb4192819103962c6c8534191831e0ac45b787450b56031c00f871b0e2e16942ce8abb0322107c8238169163614b46578699195a141c1b5862483232aec0c782b116de1d142d580c7003e16bc2ce83370666108c0e3899703211d1600f81b50e361c5c19b832519662c6c0e58c6f083e1a4c34a8abb198e125c11c83f30fb116ae5b781fd018e007c38d87170b5e16942ce8333065a022c2969047132e1a4c26485ab1576108c0e3881f046e08222d5c993003d0ac600f8337064a17843a241fd818e007c38d87190e2e16bc2d5859d066e0cb419285bd19621a4c337846915e217842f181cb02d22c6c15789e50116335465981fd19b2411c15883870842337451c49e58b4a167422e852c848f2c6c20f8b0a831f031c38d87190e2e16942ce8ab908a6091c2f1818f0b7a1b4c368866f0ce20a4427e852f08d208341558c77091727940ff418f94ce2ae412384530e3616bc2d585a51946328434f818f0bb6326c55d8cb9091631fc2388b8d06da0e1a0c7cca10bc60d042dd85c10b7e317463f814308e2063a123c24719552ae61238ab919552aee38e871722592ae664a8a670bc61c5c38c832d064a1b44294899721be0d0400f81b50e3a0cdc1998c5d18a242940a18ab9193618dc87f83f318321c9c8448c409573007c19b83250c2e003c0e7472986821ca255bc239041a081a533c0c7191d26ae0b990e28117299c045441f803e1c7438b8337064a072c0e485e1083e18da045c08b13562b92533c71d0e361c6453389ab0d662dec5bf85cb158d299e38c8aeb14ce172c57186b51589299e38d8719178e1ad45ba4247848e007c19b83251946299c6508745156316f43394a67818e323c2ee8341003e1c7438b85af0b3a1a7c53386f31936178431b83f31562071c2118c1906d600cc55b814315752ade0638c8f0bba0d04818905d0fca20841d884fd0d66141c32a911119292ac61f98337064a0724812841f0b6e2acc6434a678d3e031c6478341003e1c7438d8717066e0c944a285b70fbe264c2f0863707e6299c0e4841f06ca321a533c7170bc21c7431b80c7003e16bc2ce81c706da108a4c9c337064a1d123d9c71d0e3217045b0479595621842123c2470deb437400f46258e321c5c5b18b990d6a2e5a123c2470b7e1c6c38b862519461a7c5cf86f3193619ce2f085ba8c4b031c35785ab0b4a167465082b10a5a132c55b8ae8848f031c813833706660cb41928247191e31fc65085dd0b7a1bd48538147104641243128673035e302c1e38ad48deb1c6c38c90510cde317423486a18286063a312c71d0e32184460083c108d20d22123cca30d3e0cdc199832d064a31fc8468c2e818f1c6c38c87170b5e16ac56980c70c4a)) (q (ReplayFast.packedGroup 6 0x27b450182c10dc244c6438887f15471bdc33c86aa93db04ec09f813d135a197c33089f913da024461c4a47827604f452380cd1545282609d813d1412033452c512f8b620cd4896c6730c912dd62cf832315621c2253dca4914f62dd237aca49027604f437a4b51a0c60592552d0650ea61c7a53dc13b027a2a92512ca49027604f45a88a7b019e2892886c5e30dae2c362f186030b751ee63dc887c934f050409d8a99134e01645865107898a119a877c1e30c8520e60f1843f107133362738ccca1c71bcc3444aa98bca0f841de476b84121dac23241fd83fa1aec35a8aa883fb07f45424a49827604f40768c4e903f175c39844e18ede1cfc871411d8ae6207a05ec11d087e078c3e3831b01f203f430a876d09c2044c05e411d83c6047239cc1e309ce09e41668739023b047408d8117063618543b68a488e730b342a5843f03c6139c13c87c70b2a046408a873f09c203d439c42ef82762a1409e82f705de008c3468b5089cb1db430a84e521dd440e2d6813b04ea09cc52c8a770cce2a32371c5ad066204ec444887d0dee19e4354864b0cbe1b8a880c5ad06621a2c35550df827604f417282eb14fa1a340114c6d84ea078418d8c6d0c2a437a87fc5ad06621aaa346c5ad06621a3435546e38dc62a9a877c43d21c7030486fc0f500f531b60f08c6d01814376105869108cd43663338a42a1931f1440484aea15704ec09e80d701a21aec50150a9828204ec4ba81e3150d28d609d813d1512033c51a4993827604f44c94a4b828204ec4ba843f08662a1c3168a80936304ec09e813f1362033c4e14a4989c203d405e4297828204c409e813f1462292c524896d136e291c14b829d0e2209e40f1843f214f2e444258642954b29240668aa4a14703342a58aa68eff04ec09e813f138e03344db4123813e09bc3bf8122a12304ec09e86bf0d6a1bd2545c13b027a1acc4c9c9931515198e33186aca11b095c10382572113179c37e8695213a0a1c27685bb0cca1ab283ec27b04cd3dde2518f76a0f340cc3f08364a0e3208c40c82150cb219fc19b4ba58aa6436a5c9cba517252b362a98acc8e571cac83f506f85460822833c343067a356a82fc77301b9309e19f8377184d415e142905189ea032205bc0b70b0204aa823c2870cce1ab2244c0310005121e2438489056d40f61ec83bca0670514001502b8bb600cc66d50278bc61b62812c3bd08820efa811c5e30dd21b5a80ec81b0f05337e2228648962306bc2e08c5d07da183c588861299bb03440ff4cdb86820fec8194cd98fd60ec25ccc54f033e11245cc4cd58a4e119a669c3db0771331e1da83b3172d2d4e17c815d16a62eaa574c4411472119c5748464998b0d2c1cb8364998311cc83f4cb38bd20efa656c2a904a6082a3a2c33d0e8932ae52d85770779328e1a19078992b13f42d3859f192a114c655852f0a5a32b409e813b21c231cc09e800d187a04ec0748291001e00446328ca3190532b66558c8e8e4b1c943fc4cab995a0ecc65e8cab001a32cc65683f3192a13f482084a5187932f60a0813d009d32ce6598cab0022320a659c141027a32b41d9804e995b31dc6564cb18dfa18da657c229175532b65ca8caa8ca7050409d83350646194c0384cab981200ac60a4ca3894a08fc5c04ca1801616b40a085b1027e0e1c6378028992b32540a0813d1926149c627802d18120f840274c9b828204f40264c9598ee323e64580331829321e6048c7f805e322a63bc00517dd31be1988335225d31b63a583fc98d7027c61e472d8e5a0802630c08f011a1f4a5fbc37717ed31760d7815c98a30ad41518262988b31ac1228c44988309ec2e0815a986f0ffc60cc37706c90eb62ed83ac89ab09e427380bf221a01e2268c4d50b321342600c585025d04b660c820b21420bf409684c3180130661818b4d181704b4600c57b08cd2ffe34d869509761ab25fac5970b46109a0d5c1ad034e0ad20d2c1a503560ad25f9c45720fa0d325f5c3050afe1a443854be985b61daa5f1c41307752f2637486d2978f17ac2dd4bc38bd210641dd4bbf89da1a925ddc5e907752ee6252845697631d6c3ea492983de056247ec44711df15dc21448b5828e22d447e48d187c206bc02848c1835e056245ac0091a8522c62e3815a911f233444788b4912b0c2c2c2812c911f193c468488b911e2304458888a911f23bc4478065112923be02c88b111dd23f60a381451f1d23d62388b148c3f23f430f88f50c4e24a230fc61f0c3a23ba496c5790d9a1c1a47ec92d1282188447e4b9f89ee13cc0cf4b9d860a1c1a5ccc575056e13ac274819e972f171c43a83bd06b213c42bb854d08860ada39ec5750e7922c602e805b11612e3e283903c971b15740874b8b8ab2043a5c4c15d050605625bfc4e909a52df6226864896f71a7c48547b78f3a1eda5bcc6950d362dbe27686ac9603160c384490b921624d434089448ff72c042ea44f98a0e1fea013c4f9004d2dae2bb857d08cd2d9e1bb834c96cb0b7c15a4b618a4a119a39ec4eb0e791fee1d887fb08b52d6e1408af10d592d6616980e521b52d4e13e8b4a969b0c0c05b8581025d1e5e3d18796969707b416882b4969311dc1a648a7822603d4453489b8226226a58fc335028a0c8c198832b214a2c760048bee963703d45f14b15962a0d3a58bc3c1069d2c5683e907e9627) (ReplayFast.packedGroup 6 0x3f409d89fd05d204fc4db8a490b5a0cc409886e510e221ec43e887f172209bc13c8273144e29ec511868d004615cc37b881d0cf2138c86c86a881fb04f403a8a31027627f4174813f136e05044b68a490b5a04c42c9858f087210fc21987cb148e290430085ed0bfa1bd450980bd0dca21f45c8826f04f2289c5ad8a7a817b29242cf813b027a0c8c35786b5011f008c316870880eb292458f81410276023c3bf80cd12f6232407e8119017a0c4414e82e721be29ec27381a30dea428c13f887710f221f43a590f70182138405f80f508661c9c03a41a39492023c3bf80cd01fa046405e90df14f6139c09d813d05d6008c1738a6505ca29f40a0897b057e167c09885b10346291c21f81fd0f66182454a80410a920b1442486150fe2207403b83cd07f2015c1c98a990c6a109a162c141027625ec21f8335064643bc2e5861714b208be0b481ca83fb10fc01f81a10f3e185403d41a3827605044bd813d0bfa17fc54a80550082302208cc1410276292404780cd12f604f438a8711148e2a9c2fe85ff152a01540208bd081fb050409d8a49011e03344bd859f027a0c8c0ee81d903c61ecc5328a470bde17fc07e81038c5e1b5c38440fd828204ec524808f019a25ec0f18a47027a07743d985ff0dea1b540fe8ca6817b04ec524808f019a0afc3bf8131027a0cac2d380bd0b12163426e84e309ce2a8454f8a7b2202440c0118b910dc61abc848865f0ddd02f609d8a49011e03343bf813d017a09bc13c827314fa29ec53b868d004603e437a90a3212209fc438887f01fa15ac550868f21fd03f637b867921fd03e619585a70cc203de81386ee817b050409d8a49011e03344bd82bf0efe04c43998b910f7e0c6c3ce87ef108a21f484a876d09ca02f463680f701fa1f1c07c80c081fb292404780cd02762a3c0a0897b057e16c419a858701fa190c523864902061bd437281fd0c5a18bc4398a988207050409d8a49011e03344bd82bf0efe04f42ff85fd0f662a5401f81a3020631841e740fd8b0e015c09d8a49011e03340a0897b0b3e04f42d883230c2e100454c842708520e4c2f2836b154215ac01187090dae2c3454a8041079903de098808f057e1efc05e8b9110fa1ccc42290f7028204ec52480cd12f6167c09e832301fa01dc2c3803f00821ecc3e586090c021bd452386e521de1abc0fe86170e1102f60a0813b1492023c066897b057e04f421c843f0f96291c30087b3007e299a047ca49028204ec098813d0b620cd409f8a8513c2267407b808f058a29ec38984e7023216f4811913100460bdc05e912d16e503f639987c721ee03f403b4119827e27841628a7b09ce1c4c04780f70282267409d8a85149204c41178b7303c610fc05e8119022a1352117c13b150a292409e85b1066a08bc17b82f300462bf4177c62f0c9108be1628a7b0e26023c11780f702822674098813d0b620cd432482ef17221ce443e8af3007e303c02a85fd0dea152c37342ef827e27841628a7b09ce1c4c11780f70282267409d8a85149204c409e81dd03b22bcc57e80fb0c0218bc37a8b690046152c37384390ae62812162c5ad06621ab452482ef011e08bc07b8141133a04fc4f0813b150a04c409e85bd204644c4011870f058a2dcc0f180bd17221634271887d16e21b9c32f8b76858b16f4897408f845e03dc0a0899d027e278409d8a85149204c409e831904de09e41398a2514f62cc434680230ae60b1433086670dea2dc42a584e3011e1b9c1c4887b007e010440e8af30f9610fc3008b72858b04fc4f0827914f609bc51285ad158d08be09f89e10b5a192c117826f04f228945638a7a845f0cac2d3864b058a2ddc37785e3027e27842d6822f011e2dc48418494845f05044ce877b15e6077407b813f13c22924098864d0b221634273810314f608bc177831a8c9b05044ce877b15e600fc0ee813f13c219342c7910e8c9b05044ce813f13c21dec579803f01ee1f02162cb5d14f619345b8864f166204fc4f08279058a05044ce877b15e600fc0ee864b01ee29242d683310656169c11b849502920d440d18b6309ca1e7a5aec64b158b16b419886ac858b192c2d6833116d20b140a0899d08721dec579803f03ba192c2d683310656169c327864d16622dc411b849502920d1485d477b8c9605044ce85ad06620cac07d86f50e72078456286ad14f6193c5ab8b308e7303ec37a854b0282267409d8a850b3e16c439c8b730c022da421c80410ef643dc3f78077079a015c02c805b07262bf45b68631084d1dee0a0899d01f61bd439c8b730c022da4020813f13c20cc4195877b16ba2cc411b81af18111ce63888141133a04fc4f0813b150a29242d6833102621ce4162c6ad14f503ee2f986050b7503de5248315062e0b2407d82c501ee0b345798b3116ee17fc5b98141133a10fc09f89e10b5a443c27184e716e2411c53d51338dce10e450251318b3e0c8c339870893db17f454547ed887201043e187ed079911e609d8a49204627b440280cf0a7e26c4325865f0cc22a0c53684e3011e09cc23c4805949227b44d890230c9604ec09e8b75004644c432f8661145e287c29c84e304e6024423ccc390a1611e4402876f018144c609d813d13e20bdc2b385ad0662264c545853d22621b7a4f6d0230c9629242d68331027604f406880d716ea008c35f856505d6)))) (q (q (q (ReplayFast.packedGroup 6 0x17f450986e5132502f603a8a4901ee033c09e814112c6022c4d882790e2604ec21c8433145628b43008a0b01f2077401182f7022e03f2047ca4900ea033c08d8141027a258c2b3808b136209e427387130b3e04ec0988323017a10e42198a2b145a17f44c981150d5e1acc0474115819e04f40a08963026226c42b3811b017a10e451585fd1326180450981e101fa1b9408a88770e9602fa08dc13d0a7a14ec4c985fd145502f60f08079817a165439f807881fb050409e89630262163c21c8a2b0c0217f45098993172221f437240f78116292403a89b104f216b40a0813b027a169c4ba89f101fa008c07b8117087210fc53f8a870c0217f43d986d5059200fc608854507da125454140fd827603f452a814112ea022c03a8a490b3e0c8c08d8439087e292c53f8a870e1217b42fe86d6823726c409d814112ea078409e89f10a7e09e42738713026213842ca85631502172c07c8a8681fb04ec0a08975149204f42d8833501fa42a40ee81d90f6629843008a7f08720bbc07b40fd80ea04ec09e89f10a7e05044ba808b149226c413c8713026203f4011811701ee10e421f843314fe2a1c54086010bfa2c2c3d9899314c20b2437282f5223d03de5248075027604f401181170aca27c429f808b1362139c38981310656169c40e887b04fe03dc4c941178656169c35786ef151503f603a813b027a27c429f808b149226c413c84e70e2603f409d813d13e205044ba81310b620cd408d8a870c92292c08b411b8262046621f811789c2165207ec13b149201d44d8808b0b3e0c8c2c58563150203e454380fd0e12178c4cb8c6e81fb04ec09e89f1028225d413c84e70c2e43bc270884a81f316c419a862d0c91022e03a8a490b5a0cc409d808b019e034454486ad00ea292404580cf02760344544853f027a16c419a864b0b7a408c89884790046264c2b28a8b059a1b9c438887f01f20c4c85486f90c2e192207cc64b0116292403a80d1019e04ec544847913260b3429f86e710e221fc09e85bd204644c40118a8b0aca16b419880f906222a8a07cc64b0116292403a80d1019e04ec544847913260b3429f86e710fa04f42de90232262008c38780f902622e4407e82f1144903f638785bd027604c419a832317220bd453081690ce6072a07cc0751492022c067813b01a22a2409f89c30a7e04f452a80f90c9616f4811913108f2008c4c98a8b059a1b9c43b874b10262a0c3338a6d011a30e207cca4900ea022c068813b019e2b14544408b80ea29242d6833101162014356408b827604f451a80d7140101d603a808b149204f4518814112da078c52381dd142217ec2f785ba817b044c08d90fb017d022e09d813d00ea27f409f89b7028225b45188a49011603f402b811300b2016c50e8a41023a02f418a82bb144603e453d84e7017e04f403a808b01fa015c09d89fd028225b402c8a1d00b6290408e8a31017a0aec51180f914f6292415e8a110bfe291c011811702360ba43b3887f0232172c50440bd827604f45248075011603f402b89fd028225b402c8a1d00b6290408e80230e1e045c08d811314620ba409f89b70b5a0cc4098812314f602f43de83fd10fe1d2c37b80bf0cf2138c354865f1485048e27382790e99047619a83230c6a073a08cc13d066a0c8c37b86f90cfa185c513816903a1045e09e8075027627f4524808b1462034c4568b1f0656169c08b40fd811604f403a8a31149204ec4fe80d3115a2c7c19585a701fa045e35786ef0b7a44c401186bd0e6103f604580fd027a01d4518813b13fa0ba40a0896d0b5a0cc409880790c2a045c08c8a7b0d5202f439b902314462f5415d831a823304f40a0807512da03f403c8615011628c409d89fd05d204fc4db81310e2609e408e4117827a050403a896d01fa01e43a3887f0c2a28c409d89fd05d204fc4db8a490cf2046453d84d5013e028408b8a27148a1bdc34880228233022c09e8075146204ec4fe82e9026202f408c811d86360af407d8a10823304f403a8a3114921c545ea8a470bc617dc2dd40bd827e04f403a89b704de09cc5138a230d1a03e2045c0fd027a01d45188a49027627f4174814112da02f42c381190246008c08e80790e8e068c43f808a834702f408c813d00ea28c437a82c10e2204ec4fe82e9027e26dc2d6833102621d2430a884306361b8413c864b0d5229ea08ec1230daa04ec09e8a49017a046403a89fd028225b42cf85b100ae044c02d8c4b1482047400a8428823b01d409e813b13fa05044b6805b1482016450e8a490246008c05e811901fa28c430b8631023a18645234123827a04ec52486f5017a151c3e5807513fa05044b6859f0646068c520812300b2287431a910d0e11048e03a813d0dea02f409d858714620b0438880fd13fa0ba409f89b7028225b40988122834704f403a86f5017a04ec2c38a3105821c4407e89fd05d204fc4db814112da04c402d81238246289c3468a7b04f21ccc87b807882331bd409d813d00ea28c4524859f06461abc35a86dd00461c242f08af1193d02f609e807514621bd4160871101fa04ec4fe82e9027e26dc0a0896d149204c408c86b5004602f4520805b0ae2048c6668a270d1a29ea05ec6af0b3e0c8c09d813d14921bd403a8a310d6a008c38486170b5a0cc405e863315e21ab414b4119827a01d451882c10e22) (ReplayFast.packedGroup 6 0x81c10482530a06137471b45038b720f841de84e50566149c71b44e586520b44169807b8b720ef41dd807b00a9132e26584e39c6610445ca44cb81ee133c26584a51bd9132e2dc84ca89c30eec1df83c109fa2c5226ec5251551135627e842f87820ef2079c0f3085d133e23884731bc5132e22b87f90fee40d4824834f13ca0da2134c03304d1022e0ea808a88f3176c66d4337828e0cda07fc14701fd10fe1a18bcc887b0cf43904439828e1ff2219c2f918a110060198ba687fb050c82c43f9826620ba1e7c14709110e262e28b5286932e5c1dd4319867a413218bc1430e5d0c560198bca83c70cf43a841158882045203bc1e300ed0c4e19f9032862309f4620430f87b232aa177c33f161d04662df8118832b179481e4193832a0cbc0c942e98bce32c2162c03515b50afe2f58a3e84ff152c13f429d8b82230203cc2ff00f102de18180b6852f13cc82342738b823172137c30b180107f627b8a8c83c313b456141dd8b7e28f20ecc28d1499070617f892c8347171c1ac412386ee047656a85d48237051419e837702ca1e4c81487df059620941b28397069104661ec8338822f053410982111bc504562d185a908860d641ab85c3091d040e2a083cc80ef10fc03b86a321dd03f629b85970a6903ee23a8ca281f3216c3c740f784b2081a05ec5510ddd023e0f281c8811707043cb81a080f7111c044808700a6002c3be40798d9a15e438440758b5a0cc42d883352171008e2cf813b027a0c8c524807500f2034406b807b004602f404585870b16158c4fb808f14060b043728879108a03dc38485e30dad03de09e81410276255c30b862d21de27fa047c13b027a292403d802300ea01e406b80d10282255c04785e3161a16ec4fa86050f6601540218c08811f0cac2d3808e817b0cac2d386af2156023e5ba86ee811704ec09e8a4900f6008c045807500f2034409f80d7135a139c0a089570e26167c0988323017a0c3c17389eb01fa023c50186e510f6207421c843f13ea27fc2f68102811f022c3898a4900ea01e406880d7027604fc09e89ad09ce02f418782e513de0b9c4f580fd01f21e84189814112ae04c419a8323011e205442280fb13ea04543d985ff13fe20e42e580f6822b010c0d040fb811e04ec09e85fd01f627fa07ec13b027a0cac2d3853d0a7614e450189f513f217c458686690ddd03ee09e813b066a0c8c2e5864301ef279c30b822e817b04ec09e8a4900f6008c045807500f2034409f80d7135a139c0a089570e26167c19180bd109603dc3d982bd03ba03e42c7853d0a76280c4fa85fd13fe190c30b8b0d0e1103e643e813b026204f42ca86e5011e280a07bc13d028204ec4ab813101ee165421c843f13ea18044ff40f7827604f407c40bd8116292403a807901a204ec09f813d01ae26b413c814112ae1c4c09880f70f6602f407cc53d0a76280c30489f4817b292409e813b00ea01e406b813101161c4c068814112ae04fc4d6827901ee1ecc05e80fb140503de15e81dd172102f60458a4900ea01e4068813b027e04f406b89ad04f2139c0a089570e2604c416086e5172221ec0f181dd103a27fc3d984390c0227d203dc08b149201d403c80d1027604fc09e80d7135a09e4273814112ae1c4c09886bf0aca0bac03d8a030a7a0b04372887b10fa20745c88439087e07744fa89ff0c021eca03dc07905d601d42b286bf01162924068813b027e04f406b89ad04f205044ab87130b5a04c42d8807b0a7614e44fa89f90bfa18244ff87b303c60af45c885c9111227cc37c86f706a2187433d838713ee0dac4fd407b949201d403c80d101ae023c17585650d7e022c09d813f027a26b427388a901b21c4c58f813100f627cc3a0887f101e1be437b86790cf627ec05e84530a1e176c39840bd827604f44548b1f0b5a167c265836b13ee188c398408f827a050409d8957087210fc4fa85fd13fd01ee03c82eb00ea159435f86f101162924068813b027e04f406b89ad04f2139c0a089570e2616b42cf833102620cac191843d0e82165443f876f0dee02fc33c867d0cf602744f789fb099e098c813876a80f301d409d813d149201ec2de902300f2033c89880230aca05044ba853f0c96022c4d884e70e2604c404783c1087201043f6881d0a1a21ec60886df00aa264c2f985ba811f01d45248079019e04ec09e807b0b7a408c89880230aca14fc04589b104f2139c3898a7f011e17b42dd408f827605044ba8131150e42a408c4079827604f4524807b0b7a408c898802300ea27c42b3814112c6192c04589b104f2139c3898131011e02f45198079062e077450586010bfe28ac899899280f304f409889b10282258c09d89f10ace02f451982f700f210e407e89ed145502f60f1843f00f1023e524807b204601d42818ca680f7292403a808f01ee033c09e853b145614e4517807b1466022c09e85ad0b4e172424a83511451023e0a0813d00ea292407b80cf12c601ec519843f03c6159c04589b104f2139c389813100f101ee0a0813d00ea292407b80cf12c6159c04589b104f2139c389859f027604c4191811b011e281c05e8595103a1cfc43d81151416077403d8a2b0bfa03e44c98a130d5e1acc3e3802305e61c243178a16822b046c09e8331065617fc4c9880b16ae287a03dc141027a258c0ee804300f503e608d813d0c02)) (q (ReplayFast.packedGroup 6 0x117c2198e110a7216e422e80470c9f074c316c535167516567048e0b07ea381a29ace351c660fd471c4077868a0e2c59a83771a05011e25b857508ba18b402380770b2a145c28a823480ef0f9c322863705d21c0415781b10a69011e25b857508ba0d1459680470b46145c2a983870252288459a8a73019a0ddc70340478c5a185c2ca83e70c8a18dc1748b3f04de14cc03b899901d2011c08286ef0c2118b630b84230c8a111c59f80771331138e045845f086638445ca8aa90a3a193c31684e28c5f18bc53a809f13b918b629c84d308ba13b45a0862d0dc5193e045845f1552144c5ca84330a3a384429c864f09c71aa42d48429172a18b4271464f88ba12dc2ca8443166a0ddc7194595868a0e1c15b8ca117ee2cd2219c3450412004c1038249023617f417c81c10d4e1b7432784630c86153427885a90b5a13942ca84330dbe1b843738e330dea37e46fa837707ea2cca37ac4ab1cde39e41bb83f50c391b9e59b86e71685193e009811b0dba081c12486a7068a17f4327845d09d61b845a08b350dcf0ddc371ce630d3e3992370cdd5043e38ea36fc5b90c8e18da36ece171bd238841bb84ab0c311aa61a286428c5f029405189c088670be415a8433054a18ba272c5250a4e1392327c0130236193c2fe45398a72378c1088e48822f053408b85391c91190e23184670a9a1252199c14d06661e12319c0e90a6518be29985990aea2b222fec46708ca13a424a859709a516565b584228b2715f4214445f8116005c22f45398426087c6eb445f9c6e022c71981b908bd14de66084dd8fee416c8248819029a131e1a685cf0cb1117e0098dec87531bf434a41b9894a115c3fc903517c1046e12b820681170cf4045811b08d2137426781b9028614dc7158e771cda176c82e85b7105a21743ef87e90752398c2318497098a131c73e8dfb048a1a8c8718e0d224639fa1d4c5db08d20fd462f8365092e0d1c1d4845e8a6f11dc2c985370a7211dc0a18469067a378482e882d20a621742318497098a131c32181431bba37341228ea50d46438c6eb8dcf10d2379a29cc4770a72164e6f085db1bb914e623b814308d20cf46f085b70fbe118c24b8ddb18be377226ec1b90bfa133c29c859509ba11dc73b85d90c5d137626e85928b2b050c234833d0b2a39dc82e885d08c6125c26284c71cfa37ec12290e30c5f137473f4595828611a419e84771bc2417442e8463092e13142638de51b9a091487184dd1bcd14e626e85390b2611dc73b85d91cfd164e6f085d91bcd14e60a18469067a16dc3ef8463092e2e541f983691c6506e629c8e1e8237159404581b90b26046c36f808b0372164c719858b8286162a08dce291cd639dc73081790ac6046c1098239040e391a2c9ce0f1c3a38642c98e17001633ea2c9c5db067a05142db87df07ea30620dcc1b9011638442b2859309ba16542ec862f1ccd16563178e608b2716e43a283c1077a0eec12385130a3a10a42238ad300a1086614882088373022c712814503721aa42c98e731cea39a42ed82188b27164c71c86df0b2a17b22c9c5930dbe165471a45938b2639dc7308df90c6603dc2b182131c8d164e0a285930dba1b7e2ed8e348dbb165421f84a51cb9164e7358e61094a164a354c145067a387470d8e190bb60e762db882d05961c6c1a7839d10d5198610f833d20ba16dc416882105961e2432c834d0b9e05ba10ec787029906e67128e11037238da10cc33d20ba16dc416882105961e241a686610cb2173c0a641b99c76022c71c8aa909fa41fc3fc87f72052416c60b8c1302f201bc0a68165029606e41768219043a042e08581a08cc3087c6ef41238a9a15541de408b9c763844354808b0246190c2fe8661099e11a423b86dd08c6131c6e646dd88c6125c35fc1790a1d1af63518801108d1aa671d808b1c22048c7198e3d1c4a1a3412286a90faa20dc42a834f078205e434f8165224219543c586410db6416c3ca46a98e6a10aa1d4c4fd07511a8e01a80028d1b00546f645938286164c21f450f848a059486a8b08899f143c2678e748a1f11c428746619cc611dc6ed465f842643c2091ce1101161514091464f8aea134a326c40707aa0eea321ce7d08ee379231ac4fd208118561b4860587e630741df41238c0a18540bc8377069a1f3440d81228c671854318c377069a2d5486546159cfa18542b1462f972a18b61f9862386ee1876568834c8c330d345aa83668b27050c19e859308ad185610f8de48c0b38b47158377069a1f444108bcf043e374a2ffc525057e2ba41df408b8116159a2fec5371c5517ce5ad85f189e6118a2f6c00b1a0916560a1833d0e8a1e0465145938fee41242c4834e8a8b375423b8e3a89971fac1d7449384261c62248c4930b421242045ce3b0996185c7128e110a8a022a192c17904260532045ce3502f20ddc2c9856302360c9410e82ed0115164e1bb806f0b232b5c1a645878b0e196a2c7c313105916362ee8e3e8b170cf42db82cb16cd16261cd839f0e55161e41087848ae3141c2ee8ca28997132c2b3ce330acb002c67e44cb8996389471d8e111c5e084c2a2856382f20ddc3e9454588ee375229fc49704721a7434b453988ee374229bc4771ba514d616a86108a071bc434d43df87be0ada245c29f0a16122a265c4cb0a05143e23b8dde89cb0acc1f084e48a07) (ReplayFast.packedGroup 6 0x2064263816493bb0d8434b472d847e1cb20c8c37303210f7e1f383de8d17087c23b868a93b716f46e3468b878e1a2a4ecc47720c9275e2ed882c883b40e4527440d883a103415b49d58a562aa24e4c0471add16362c6834e938b050c41e49c38bb616da4e0c52b077910962ec8424936316f47e6499d805a35b24ccc4d51981264e3c9816492fb0cf455a40e181c20294100497b8eea03824bac4a70486219e4338b0892db0d3c4b1c4d520fd24b611f906c9193035422d48c18d2e0c1458048ad88ea41fa454c03507ee1c8466c487f87ee30a441f487d894a0cfc2db87df0ffe193c22d83a30e6120563f788148ba31c5438985d090f70e8422d47258e4a0802393c33f07ee1c9a43bc135026e0252439c3770a6921c62e085bd1ed11ee63dc82a090d70cfc81d85348b5711c42d54861867e0f3c1fb87eb21c9212e3f583ac90930cfc55e48458dfa1b4a345c68b20c920e62528ede905f11c423b8eb08ef7044c3bd481d805a3c72409c3f32179203e38d81790f16416c3b3480b8b7a36aa402c6fd0db11ff60168143043e2a923f8c02d00051fb629a8adf17711f3e3a987a488b314d437387d709fa412422c83bc8f972ad400183c1100243041de47c188ea2ee23d9c47116cd1e7e016872e8f3b124c3cbd0630e35019e3a180668eef1ddc3d547958f5607fa3c0c97d0ecd1dfe0cb81548efb0cfc5c2477b895602ba3bcc79320411dae29583be8ecf08440a6475192fa05323a6c0310e611d261e086f48e8f0f044e283648e7f0ddc3f087d50e730d944f2908e8e6f1c6c74a447b867e11ea395c179029918b61f9862c8e3705e438d4725988e1e9a390c33f091101f603e804c8e3708fc0b24719841a053230ac7e110021852373c4a50dce14d237fc17902dd1be63fc8b810ebe034c05746f587e62b3a373cadf08b5087618b821c8dc32d3c0b746df8f1205ba35ec4a5067e1af231ac3c10c6914de23885368d6b11c4354c509006a1caa345cbb1069d19862398eac8cbb095c34b464f894a0da231ac37306ad18b625286348bfb12943928bb88bf711c42398eb48b2b2e541f9861c8b1b431c3e7454588e606e229bc34d16aa14d6252836689cb197436944e389d212321f7c04d00a2157486d43df87de0ada1eac577224d01ee01a8e02808f1594023807b07a90d8614386ac811718441c6805080f701ec004808a8313176c5d1407b9c660f7c03d8233002638440a1858b031208dc13d820b03620aac7018e3506ee0d820d8c58d1c6906261a2831d05b20b3c105823904ae06242fe80e90a4204ba03dc3df00f62aa41198237063e0924272820a80f70f8419482d9036201ea171c2cf04150b5e16c82d705c60ca416c82d70112013222fc4e909290f7e2678e3307be004c22f814309c639d46ef86231cd20ddc33083a5072e10f2271c1b91bd9117e70d81b91bd110ce12b817087bf2aa427e8b9507e608343118e171cc6397c29b8dda87ab151471980471c2208342b18e24808f15140234395a1ea2c221b0c035067a1a8c39887e10faa3312183c7e106cd0b8e029844b00990ab61ea83de811733d423b8d08808f022c00b804681ff1a7c07f41a985a6436a0c4c1431bda380c19e8e350d4638ec71e886109562c22068ce35019f176c71c40bb877e409457240478116004c045845f0866384427180470312119c29c83450c9e13a40e08495147215642ab81a90c9218440cd814f0f0e1e143ac90531c5e07fc14880ef15ee074c0678ded1baa026c04c8e2f0176407c11c809f060e29dc0688594835306a402a8611010a0e320c4c04708be0624233426f8b2e166424a41c18b4616a424a41898116117c02384e30866384429c83450b72070427484950b2e168c2d38a390ab2155c269842304de1de40c48235051f1bf436841898d5222d46f682ad0d221c0434582e3056a062400480c283130cf4183828f02e606240a681e320b6208c1cb8d0485c706c41714307964229c404f89da855b16e431b85fb0dc1033e5958a6d1662287c59480cf072a38220e0c45f008e119203bc5b90c6e17dc368404789c6022c22f84331c2214e445a8345067a011c03b81c1055a190c27884f30dce0c1c29a86f51cc6376c7328e6106c2397229acdfb1b9a37f46fc8df506c3176c83843079c861bd46f742ad83a614e431641c58faa0d320e0c53908ba15d42698e3309d60ddc59a40778a720d142dc807708c6153432185a90b3213c427a84f308461aa40e2910b0012022413782ad0382039431b85f90bf60152137c5b9025e09bc183863e855b14e407481050dde0ab46f6862f1c6614d45918b9d06c114d62558d0a86c32d145a386b51a190ab65978b2b164e1b7c1b08df2838b108c29c85b9224e1b7429a81c10c7e18dc0e285f90bf60ab416986e180aa00241c645358a6a1bfc6f6862f0dc21b8e5918a6b01422752370c26304fa1b843718a5114de173c53c46e38142277c4ec85cf13911b8659b8b430b9e2afa36fcb2f14da02844eb46dd8af604a203bc45d001201da29ac5b90c6e17dc369404789c6022c22f84331c2214e41a2804708c6153432185a90b5a166427a84f308461a4c13786dd1bda14d459e8a710142276a36ec697049a096c11c8ae30a66002435482b5011206c4082805507820d3c3ea8bad1c5d1aa62dc8647038618ea023c4e30116))) (q (q (ReplayFast.packedGroup 6 0x27547b6434b85961ffc1a5845b092e0dcc1b847cb9f261e360058d3c8dcf3d8435ac00b1a751aa64288d14894300146a3449389fa03c223cc00b1a9910be0158dd48753084475640c18182051c1bb85450dce14247574147818212940a3837710e6309c37387d70bae13f4824842f211d034e0ae8a3f02b1030606083a9002e034a070c5e315e1034e19e84a1006a11e424984a108f20cf4070829f006a051c06986a30d6a1c8c7f789d720523f9c38d89bf1ed511e619e80e1053e0a442848035028e1aa47cf89e708e23e6c3b184791f32179c37e8bc88ec7004471246a9867a00d40a386a90e4611c4814871b0e6221c454544a19f2a0cf411f846b1ec612847eb90930b8a1e32250c471098e3aba235c80f1d5d0ea619e83a908d60384148829f1f9e3f44253824312ea211c7e687f90bc61ba454143a9828e0cf41d48031079e281c400846b0a1203842d582911fa23f3423c86e90bc621147e543a98ec60ea2235c0c11f8d0ea60608147067a3f1c01a850901c20a641498f93190a32043d2888509421aa4536827102f60f0c235431b828e27b2070c509006a051c536904d01c24212060c0c1002e0c6c1d48797806238ca1d4c33d028e207c3308147067a1f2a18dc00f0183030418d83a900221e5c19e8493947a3e721d4cf930637030419e80d31f9e002c6a840c1828e0cf424989c901820c6c2dc80111ea217147128031079e20047cd847112c62ad218dc0c113920cf45e380111c4a281c7cf40c19392124c19e89ef002203041d4831b028e1c8c81485c10edb38444968f668183030418dc0310b823842060c23f028e1cb43d28885210a0a7c14c829313e209c40bd8761194a32a471f85c50636044c5048fed0eda029c24d8215018127be5e3833d092627244f7803114420cf40088e3f1c720a7c5af49ef8e5a1e9444289ab13e127264e484930b823d824e4cf9309260cf47b086f9005a139237cc7a513562212272c0d91b45124e19e86f913de00442498e25079e200442a8031028e0cf484290530a7e16f47cd43a98b7200441d444938b72004424989c88753104437e82e90c7e07ac0e4831f06020bec5ff84e50751272619e8149028e1c6c0bc8793110a1e7c01885bd139127be7c986f90b72124c4d846f9978e1be23cbc0311c491c964078eac8df30cf439286f91f3e0cf44f786f98df205e44428031002238fa37cc23f053e1be2392cfd1053e3e4c11f86f98f2e080206cc23f1481035e0048d4881ab129411f80d70df2036406a872481af08fc2528147210a10e406b872c8d6b051c19e8feb0d6a3f62503c147140d1d8e0078e3281a7129c0a38763147a1eac88280d301b21d7c3fc845a892711c424940d399ae034c51e47a5828e1e923c6c5d7028e1e3254ac00b1a9114fe23882130cb2115c29f901e92db20043ea896c8927124c3d582cb0ffe25b2547c4fd19652a2e2eb85ba951311cc2388ec483130cf40c44a878dd242ca542c4a3150a21423a3c7df0e8d284e2f58a12950b0fcc57343a590021f54238896c874312941d083a5074e2c4a1d0c14715560e8421c49c18bd627023b5c5eb0ed50e7619e839c95071b4c42c903681af1d8406b80ae88b30ddc22c46f9894a1be422d4a81841a419253fc7b5054129f611f904a812f04d409b809694f713a434b4a798bca3d8a53bc15b02ba06140d24a75805e368a539c133026e029a263c215098e2eca236c7650e6a11b2538c4fd155118b6554862d172929be73d85db1ce129b601a8509087128862f485ba93df288475347f1867a1fc2437c41910a11b06829886f03fe27bc36041c586260712535cfd10bba3f1a533cfd10bb23f2a532c4a50a0e0fd482047638ec61cba403c8070bba3d22530c5dd203129662ed85dd1fed169628485a494ab00bc6c84a51888e293e0f98088949b15fc381451b8bca146a525c1451da929262ed8ee2948f176c7d84a458bba3ba2509c6e91425290e23b8bce8f3f0cf43cf4a4184e60a7451fc20d02e64182464c5db1fb91d8e25387630ffe2322509c6770ce2048c5094a3d894e090c0a3908508721d8482980af01ae4412250c147067a22143968ab5087a10e40bd817d05320a4c1bd846b894211aa428c47307760efc1e084fd10a128d6120906c946740e48364a3180563612428c851198128be3ff8b04945b3e7c2ec8f98945717646a947cf8f9e407a514cfe30bb23f72513c035006239a2512cfd30bba3f8a4f3c14713cd288e7ed85d91fa91cb60a3872c8f1b3d8c3c68f9481c31dcc82980e0900f176c2ec8f428a37101420782b707ba146c1de44b1900e12c2510c21108e6122a50fc471194528762ec8ee8942f285c2ee85d91de5285e77c85db1df9284e279848c94231c2c3684a0b8afe1c224f9c24313e523264648cd6941300c40898a052109281e285829f12f700c4089897b21092306460869288db335c624805f000511ae236846b0f8d28163b080ae92eb11c44ba4a038bd60efa500c0331c4923d647a8d6e93ff051c3c6c78d047e0cdc4d581648cdf19dc33789fd850e2aea3a6c1450e9927e601a883c93e73b3411f8f1893df1b6c4f749f1853e3db24f7c20d0ced27b611f904293d720645e749e7867a1aa220ec14302f210724f2c2910401278640d85d293bf0cf40a28ab48f4b08fc5e044c78f4e1eac3d290290596) (ReplayFast.packedGroup 6 0x13bc062461f83ca1e8458f814508d211dc2638f908afb1f3c458438b800a34f2171c25705c6046a0f2c7a113de002445a888b030624840f28433002607c41908b1f13762504007801713ce236c1c585c70c3e426c0b8857d0c7a297c38389398af2119a2becb1f067615f230fcb1f1a9a1e6430f857d198e074a46dc8db1aa124864458183090515f6233846509d215f426948db9a9e1a7c49e89210b9a236a484c935121219f449c488b911622d41038209163e26ec17c82b505a205b40aa488b937622d458f8227056a093c858820b054e0bf417d8a9f0b4216a42cc888b09d21194004853315862aea445ca9f0b3216a42d08b1f137622d411382b5049e082c17d82fd054e0bfc85882291282251423385330012222c561c3b502e2054c2dd488b801e02244458e3d16f638ea54fcb1f137622d411382b5049e082c17d82fd054e42c41148ac508ce118c321854d1586166c2998a9f14b52b0e58f82b70aee2b0a562c8b5163e26ec11382b5049e082c17e801305f6005c4a0894509a6166c2be8ac380122aee0078089111633f24a2c9bb116a2c7c12b811b0d2a082c11382ff056925062f8811b052e08a45b784628be31aac55d85f0924b0ffc315438b8012005c1c548df928a24942e485cf128207d446f48cd8d3e23323ccc70b0f3215fc23349bb916a09244dd820693df050c4dc49bb828622d411289b9801234ea277c4ef09ea118a4d6c69f1269264e17f820a90ef1a5452084ed89da0d82408c20b05f6007c24147f38d3e22923e7cb4b02b91e866a581450ee300247cb475d916a2c7c4f347558e9e0e1a359c4e90aae0ada110c237034612420fdc26b03f60882288c7c310221442241c5c102b1097e104825e821b171c0ac4049809204321c4c45113dd006e00d80b683bf21944c941a984520e2204ac1ef03e6055200dc01b192208e46158a730eba1d843a987dd012e11a4239847518f232742e1835b06e60e0429a8c80803708e400d8c71035202540038c3b185608541088c9d18b243cc5d58c6302e629cc3b0879102c9025611c801b012a31c20d4c01b18e208e41068095985604dc09a87cf0129029e16c810e803730ac11c801b041a21dc3aa875f026e04cc00380a7187502de0038c3a81630b645c5408385b2157200dc13502660824148801b189a02c406d87710ea6020c0d48553090502c601880ab800a304a041cc2b003602ac05b8082815730ac09b8135026626b4058808388c611a404b401b841204dc09a8139026621a465280ab0106039c4d6801b12ad020e09b8135026204e4099846708ca297c05884e9129226b40ef8b4d0b02155c04182b6815730ac1048007187604dc099823901ca119c232849708d202ac3ae8753012d120e2ac8464886f120c23241df826e04d44db89b90d6626ea01ec33f02f2050c1bb8acf16060d9430e87d7206a150482d814d0586258c01e81df073e20920efc43703be0f343f987a103412afe1a1872e8c8f1784323855a8dc721648149035094609045f290ca8c5f18bc3714abd8a9a15e415b4aa799ba41fa552caa5154e14242858ffe954f40042868ffc954b3cf479d85071e712a8e5518f131e16141c7844aa39f0614342858f7c88bf119c22f84649543119c26184c104cd1cf6091873c953f2a7c663912710e92a7e2a783b30a652a66112824b040d2a0e2e0860c94db08a42e28156921f2ae4264825901ee02e600390570171242e485867b0cfe243a520c2570d3528fe105907d041128f60748a338606082a509c2bb142515762ac90da821b15740864a1384e21ef2503c32921b527be0fb80869147228c484809f1189279e114820707130e24104487388c6170c263484589ee1a9240fc60f0c161ebe16f876d8aae1bba39ec4e901750a3e2f3828e82ff05fc0a646f98a9a13a42ba82b6898f131c1ad44e5805e0f1c1d744c786ba1cf4232442f853e3e7a1dfc37719890d2e1ed835885cf3efc0de8f90844705140158a3282fb06f47d8417b867a05140bd85d70b7220b42db87350fbe1c6c43989ff0bd221147b0417b88b20cf40bd81470b821be20bdc14702f605f411f90931f9a11c42638eac82fb08fc20883bf0776138427e83c108e2002c1a587930f56059480f8d4f02e608345d5417b828e05ec0be84a11c6505f601584e482f708fc008800b02fa1cd44b6847302f505f68108cfd037a35320bdc0d9085e35da0a3c33d047e05140a387a500064214396888506360aec3b0817902f605f41738a7318b61efc4b687af08e211cc1114147828e1db43928f608edb10441df83bb09fa0f04005834b0f261c6c69d4147828e1e7423884e112da1db4100c4131ec1051e19e823f028e051440f8f611e3e3f3438d87912052414c412820114ce0a442959022903f0cf40a3814513de0044509882d140e3c14708881f13cd281e19e8145105a17642298345140d284e39a871b0ed9281e11f8179101e0ccc75a8eb9041a27c62de8a1293df3d9c4078eb293db01b407849e78056364a4ebc497219d27260028d148edb1cd43b640478072011a4e1c34113ad21fe019887e937f0d044e1477d828a1df24bac33f0e5d1a8e1a086a288730d0c21c4963867e41e21fcc70f07f1201e1c988068bff17ac2ff4871973221d203dc03300f50c3e2f2830e8c9b17a432648458e6a00443b6481f8bb2)) (q (ReplayFast.packedGroup 6 0x22d458f89e70cfe088434e801f0622000422988b503ca1244483892f040e08341e288530eb20264051833883cb05140a1801f1ea200042298b9f03fa067c0f281a283fb2e7c0fe8361116119fe110869d0002125c22b87f7103208141e2c1450286007c7a888b5041a08a432c8f9a844305140a1801f1ea20c440008453116a0f141108f9b08ea19fc34b8695092e115c3fb90490d8e0bfc3ae8f9109220d3449982070b9e08941138d3d11ae062c852475d803e05140f783811a791b1e10588b48cff007c0a28f9300020c4400f814504423e6c23a83c50d2e125c22b87f90fee40d4824836706e607bc3d98f908c630bfc159461f9f3a16d42f8c1450286007c3ae8f508b6b0c440008145003e3e4423984531f3612442c6c69f126515ce1888001028a007c7c884731f3a18c47c944e3894e0ce20f7c1450286007c7a8800108a6067c0f781a2878b007c0a28f9d062200041108f9b08ea08141068bcf10a61ffc22b8f77094e3e4c19cc015149508860a28143003e3d4486188b4803f22d458f801f13ce27ba00fc143003e26e20f7c4e903cb1554247401f803e0c4400088b506720bdc0f2822103de11d40048d4e83df002400983c5067224cc483800108a607bc58f88b5044e0ce417b82b50306235c499843303d6172c49843c592660ce445a83c513261a521e2c339120e000422981ef9aa219fc0f742f7844a081a0f2c1e504430ce4102c2071169079619c88b5163e089c0f281830d4e21dc4c982b483cb1a9c45a8339163e2044219401f8002114c45a849103ca007c27986ac83cb061411288b0803f0ce400f820509d213d400b86970012004c0008d5103ca0c2c1108ee505ee3b72110c001094e228a102c01f040a0c740008453091e168c2aa8221002e00241c742058002114c24888b1030e08142d085a30aaa42dc0d142058002114c24888b1030e0ce424784e90d2e22d419c8d5103ca0bfc102401f8002114c24885c7067222d458f801f0afa081200fc00108a612442e38339116a2c7c11382b50306056400f81708673000445a823904aa095c1e28ee706723b941e184a3091b005c76e4339916a095c12a83c51dce27bc19c824f049200042298b1f0452171408490e90aae15cc24684e31db613c400b8edd06ee128c48e43c593de22d458f89e7078915ce458815d03062d921e2c8b504ae00041e284a7094a134600b8fce878b002445a82570472353c6a883c38622000423a8866867322d412b8255049208e4188800102861a7419c8f6b1d9e129c343885f0ffe115c234847308ea3d7c7b485c317360d6a19ccb1f116a279c45a825704921a9a188c1451d4e002468a42f7894626b20f7c92f002e13420f4cb9f0d5507964858908800322d40a2814303ca3d4400080e5844a0c441034001828a079445387f3028a050c0f28f51116a1e845258001040e082c1068229044e3e6c8528ea7018a03947c8847703d21194231890711422b7446d809f0be107a60f281451f363a9c7c884770f4209bc0f4837309e20d3432187d111b620845e78f9c83d307940a281431ea234f40c580050052389409781e900163e4c1bb87ce81cb05140f288b502863d443d08207044e082c2e380e508ce118c866847d03de2c7c15b851f0a420aca072c145028607947a885c7116a3a9c1148f9b041a1e8458f84970c3e131c240847d05ee0dcc1a88d3d06720e0c7c982b706ce13043eb89eb1f3900060f287f3028a050c7a888b50f422c7c13388cd0002119c2328aa1096e11a446d8f910902039415b8227214a07be04a8145070634f2000c14503ca1fcc1338ea702863d443d088b5163e0004347845d10e23e4446d84771f36042611485c50ce900060a281e50fe623347538a4b02863d4445a87a1163e118c2a680010b8e11f40728227214a0bdc69e838303160adc0ac85210aee15ec0f781a5003e01c408442f7828a07940a18f51012b025469e40e5828a050c0f28f510b8e1fcc45a8b1f0afa082204ac5c7031624a40144001916a1e84231854d028a07943f988cd1d4e292c0a18f51163e06a4321826f09e200041138203214a34f40c58005005204bc04280a701d20422000c1e50fe6099c33c88b504122b7445a87a1041205140f28f9108c611a427e87f302863d4458f80010b6a06a47cd864309ae13cc27882f720de039429390a51f2a02542c683c1078e013c6ca42f7916a082446288b50f420824231846909fa1fcc0a281e518c6319c00085b5214a0acc3578b610d9a1b1c7ca88df111e163417b85730dee0f0c1e2888091b705140f287a1092e13147c9861986ee1862466c0c50f4123160a2814303ca3d4416885c102b922f61e3858c8fe71e843f984ef018a001c06447f3828a07943f988b79496229e0038d3c8fe705140f2838b0fe5226e17e8a32821305140f28d951c4a1e8445a8f15025a042445347f383ca051469e87f303ca051471281431ea222d43d08b1f13ce002c7cd8f9311363c5409681130be2094c10588b705fe028c46284b70d5a1a522f8c14503ca1e847ce85f11199226e0f288b50f4205142da82a70416094c1818f9d01e212ac27e852710fe3e523f9c14503ca050c7a888b50f422c7c44d82a70416279c1298f9b1f3a17c43f9489b83ca051471287a1116a3c54096889a91170a9c51e47cf917a23a4032861c818b) (q (ReplayFast.packedGroup 6 0x258a447c78904bd21f60218a0e812b025464d48718a4e0d8a435c01f0099219e2968c3c818f0cc419a80c690cb40a40f6484f894a1852424c02d021120f62398bf2906300c4819482d867e208c0b145a587f6176c2d248278fba21745844825a0ca1d4c18a482382121e4a408c4fd0f970d0c3e547f392d6262402289a08a5f050409d813d0a5e263c3f98aef007e28623f9c05900ba2a423bcc1090ef11fc6148820a8fdb40d40f647d78b7e184a3e7c141027a326c04a804e8f971d6422d47c181be1dcc18847a182122ef23cfc01f00a90d8e09d813d01d5015e02b8362860f0cfc183475d87b21da221cc439021213f43d589e500451d660018800860f000c183473b867a0d0465b44cb8006132a398cccf186a077c65b452f828204ec29787310e7601144b9806513011cee0a0813b027a257403289568e6304ec09e804300b601044f4452f8d92010429746c9828204f44c3804512cd007e58e801e86331f9418c46338c6632ec39d8cc28c670fdc1ff8cca8bdf02840f4401f98ee007a297c13b027a286c02c89f6811f0d9402bc0030fc1007e02b859f0b62108c191808f191e007c398833106560cd464590a5190630542f781af19060fdc0a0813b18121704297898f078e31ec300c35906e6258a297c5e10a5d17be2f783f7027604f402c89f7035e30242f080410a5e2a422f7c3f7035e05044c8813d143630242f08041160e14be300863a803f015c398859f0662050409e832b0b620cd419184210396194c0d78c8b192e429460a8c090e7606f450d899100820cd419181cb0b3e16c42108c8b003e14b60038bee83fb167c19585a7064607f202bc73100ae325c101c5e1132d07f615985330045015e02b80758022305202bc3350646185c0e5859f0b62015c21385ef0c66080c03a81fd00461d64155879e83fb167c09d813d0b4e1d74074852e80eb1cc42d685b1098a0dc4233800b0f8201d41c886c9195e07f434942038bde18cc2cf85b10c2e015c2138731027604f42d383230e1214b426283710d36119c00585330f8203a42dc820300ea056a296c3230b3e185c2d88057084e0cd40e585a70a5a1d646458c930a0e329a319c7a10c651f064cb87308f431cc4385c5e3132d17be39880150e1617bc4cb46338b3e04ec09e832b0b4e0c8c157863300451e7e6458c930a12313a3aec59f0b4e14bc155852c8e170c8c2cf86170e161d742d88057084e0cd40e58331027604fc133879f13a2298c6358af88ebb0cc4195833506461d723cfc3310646099c0a0813b07f620c46688c4515f51d760de90a48eb3050409d8971134d1cee1fa83fb18351cc604a8335065632f40d9472f87ee0d920efc33d08ee16d2000c00103bd1ca600088648e4f000455f4189800206221cec001073911b6000846c8e4700043f8472180021e7a2c7c0010b1d1c7e000883c8e2f000438b4571800215c2363c00113f11af600089c28d4f000450f46a380022822343c001137d19fe00088a88c3f000443e448980021222304c0011091181e000903e8beb0004393447b800211ea2f8c0010e4116de000886a8b6b000455a458d800225d22c4c0010d4515f600086bc8ae7000461340fb800203ea298c0010b11138e0008730880300042004491800240aa21fc001194510f60008ad8884b000421f43c5800210921e1c0010e510d8600088268633000418c433980021c8a18ac0010e3d0c46000904c85170004842425f800220b2125c00120b908860008822840b000481841ef800216da0f6c0011049000e000800283d3000455541e580021cea0dcc3ff06d106a6000897a833f0f040a2c0010879050e07485308213000439740c9800225f204ac5f50c0e16ea046c4fd0522008a00fcc83066204ec1958335064604fc64b90a5182a30f42ed83fb037a0c544e880a114c500060a28143116a007c7a881ed0002089413e824b050222c430f400183da08e40a28143003e3d4400080951f3a067c0dc810908d202347c984a308ae1fe481a885906ce1a1c1b9869d034603241e18f9a819305140a1801f1ea222d411490e90c120572046c1450286007c7a881b9116a2c7c04689e703c902360a28143003e3d440f688b5163e06a40a2801f012a3e747cd869f028a007c0dc80951f3a000404681ef09c624d2046c01f028a3e6c0848469037202540cf8f9d03da08e4188800108a622d427890d30702032486685590aae229449d88af128602344808bcf0406213c48a88590d761a1465a8f9e821306e400f8145012a3e740a18f510622000445a81e902123e6c23a858c837302540dc8572833f007c0a28f9d02863d442e285c70d4e16d204ac1ed028a007c45a8259149602547c8819f1f2606e60058204833f0c442a28000812b025400f88b503da0964129814502863d4458f85c70afa097a04ac01f116a07b412c8253028a050c7a88227214a06e43e580010622007c0a288b502863d441148f9b08ea292c3f68373033e43ac04a41b9803e05140f688b502863d44000831104523e6c23a825914963e44102800b03723e4a102c01f028a34f20f6c145003e0c4400082210d3a07b47c985f11f3611d410283c510a61ffc3e088b683db08840a28143003e3d441888001116a0ce4234847308ea3e447cd85c7033e08a4657815d07020a2c0f68196867305140a1801f1ea2) (ReplayFast.packedGroup 6 0x139e07a882481cf243c264804301ce119a157c0eb05a60aba265c57b0b02119a263d021210e02ba158c5d90561121e3d387f917690b862af82e121b5108e2f3880487ab118c1ea8466881b141c21e43f180660fdc27c43af875e118a1efc7a906d1007e00f89e6875f007c2634363803e1aca1a4c01f0e7902ee00f80ba8677007c4394335803e2af2198c01f0df10cae00f8a768647007c1ef42b7803e146a15ac01f08190ab600f85fe84eb007c156422d803e121a0d2c01f034906ae00f81aa82d3007c5744141803e2d2a09fc01f069104f600f851e8277007c2d94131803e0cea090c01f056d047e00f82b481d300cc00140dd803e2af434d86930502198a06dc7231b25031e1e883ba812b0f642df8a5b06da0d62046c3d90e9d015e0f88b7c808b104c52d404384b2082a020c1a703ea043201fc33d069e412411040238a120f0a010c5db0879007e011813d02821b3c01185bf1632007c01083f10e620cfc00187eb07820d8c27e83af19150086063887119260fc443384a50e6220441b1401f81d23054604809501d2031c011852d0b5a167c0a0813b027a0cac19a801f10e213341f880210366296c1f9803f008a2a4c4fd804112f100fe01181a306e6050409f803f008a010c4aa40458eea219a021c13d027e26d402089e2807f0cfc39888670142015a010c3f10e62219c06d808d00b617bc021401f90ce14b42d6859f028204c409e85b1066a0c8c00f842301b61b242978121023e18cc02d81c90c2e00fc04f808d09a619e41018045130a256c4c1842d0a921a3c348898b00421c4c27388812131011633c808d01b6219c01f809f028204c409e804512ca266c16481690d1e1a444bf89a3134a09d40ed871321ad011633c8331028204c409e832b008a25840b4868f0d22095c4ac896f004208b413a81db0e2642644af888905862e42046c86701b600fc0508141027a1fca01fc141027e00fc06e808c81d3194c0a0813b09960fcc03881b51812007c0a0813f01b603a443383f1067e1cc40848793001e027c8108c648997007c0a0813f1812036c39d80e8808700fc02184ca8e770fc443387310bdd1b2609e873b0d92010c0208a0c8ca7219c06383f11786194c1f988710ee61dd62528c928ee70fc40f48731992a0d8a367c6cf10d5169e08487ab2209143e262910a86c70d8c06343f1812a320a0fec5bf2135067e3f6864e82870f642f2860a818f031c2df8022818f16ec2f285bb0bc607f203ac4ab0a1d008e09d813d00ea03ac64a8023012b002c5f7402387e201d40658c7b067a008c1e081450b6a02542398377028502561bb8c3080eb1cc463d8023012a0fc41f085a700220cf40638bd917be2c6c03a40c7833e0dcc2d38141027e00a400b80c6833f008c04a819f18f51cc62d3800b17cd169e6418095004631ec19e83c100061f54847449b86ee051204acc4f09360254011449b805a30221d7c3af0bba329a1f8c5b10b4e008c3e783f08797125c0f440e9807e023402080dd808a2532046c141027a04fc01f89af0086252203ac86705161dd4046402398f6037403a80e910ce0f2c08980db00460cd41958039036610e62e08bc68797008c06e89c1189d01d601180dd1382313c01180dd057e01d4612800517f501d603a88670796129464143cb81ba008c2f583bd09fa03a401687ca879312940f440dd81ba1cc463f833d00461abc43385ad0262169c21c83c707920f2c5e98c55186a007c06d8319000612546678801224611dc6648457198215b424d851088731cc40118867003e00fc06d80a1013e313c19e813b027a1f248708c93087231ca06dc79f0ee500fe09e813f1366050409f89cf007e2542046c11301b60234412487d83360c623cfc141027604f43cf89f5007e25da3cfc141027604f4022804312ad1cc6011801f0632007c06e802d0e620f1c64f81df18591cc62d685a7092a00b40a0813d186a333c39880f508ee21f44b443198b7a2a1a011c02301d31f3c60440dd828204f43cf8c08804700e401180dd191631ec1e38c8701d213f40118c8b18f60f1c65385dd0072321c18c83ae916b0cf400140e988ca11a406440dd9916321c6538c930a0e03a2011cc7b10ce04ec09e802310e2324c07584fd192a03742f483bb082222a464140dd994e325c2ec871e804731dc6278c7b067a0374433832b06460acc60a802309fa06a2452c4a70f951dce0a0813b027a29744f4804112e51cee0a0813d133e2bd401f8a3a899704f409f89af0082273a0a1ccbf10e2314a074c73b18f6329c2658c0881bb31ec09e8141009e0a44452813b027a03a406e8c65067a313c14881430416095c0118209041a325427e886706620cac19a8323185e302407a877300223054412c11320be0c423b9c52d0b5a167c269846308d2209206eccbd0522008c09d813d01d2167c2d38533041608e41488023192a0cf4188877301ba31dc6048c150446325a06ec2910046325427e886706620cac19a83230bd20eec20c8c4f185e302460a80f5022603720a1c0230b3e04ec09e85a7028522be00183a489f3177427c48a9894a1f2a452c32b06460abc09d813d01d22292265cc8b078e177426548a586560c8c1578c730046325427e886706620cac19a832318f6329c627833d053e06a43968c15001e4292451d07f06ca11a482248a186ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2744f946118bba2e3a086c10d175d07862de81e083870c7c0e1458f849225022c2c5c70b090bc617886f6828716fc0a1456f89e21cf204bc0971921150e00d8c808a630d0429844df867e163a21dc33f16122f3c34f91210cae1a0c2ea843b0a860bc426f83690442186c2b786b117b915fe34b857f0d2916160ee83ed035e0a741398585215a0432012c44f004a293a086c10d0b8e1d3c0d18be90c22184c2f085848ae712942b942cd859a28423acc3430eb1133626683309287005c0c944518dfa2de21c6c451071924f66c7823f1b6d24ee5c1814a926b29fc3de493380663eb23a0c13d08cd12c6258874083e307c4324454f8a9e15d4090482b9056254c4a58065129d1fb61ff85d90fda0da2498c4c506e119ae3f88521024118c612c8043099201e434d45a187ea30a462f44d38dfa18c212dc57509a61684299424d84b6093408f43058a52448c43482ab21ce19ac87c86d5060a179c86e8798925f17ac29283b692530f642df90d10eb9020e2078405024213cc439405583ba0fb413981af053a0e0c1c28755004a020c02a4285850a43aa3a3c33d06ee18243a381ee804700d4011401d853a007446849218faa1e243e690290fb30594180cab7029908be0f38301045d1c3e29383b9081e1014232846710d613a42ac812080af1ba42e183590632015c30546fb867e138a355c6810df5021e1f080868ca7194c68844fb8e1e3e1a146c4fb051a1aaa296c1bd1bd9147e296851f1fbd1bee17886fa85d71c3c17587d9142513362cd85a9099924768478b5517c10f0e01783c2922b04ec1ac46df843e2f3c0bc86df10a9242e6748909805e157a483c3d1024124061bb8b48907b0ddc41e48e982f21d4246fc4f3052e44a410348db95c62ac433981e12139235e1a18220833f0d0c0cf48b7890a1192458c33f03dd031e20280c6909b0c3c116840914b517ce5158d4c83c316e40f085f290231a5c34a82ff14151fc623384650f8312fc398c48102411c5e4088bce8db700b43e0404f809e2b3402846d3835e0f9c18c46cb84ae439a147c6db20ea414c2f386fd051e1b4c27e8291109a41fa362c4fd087d193e1bb81e590ce2f8209bc409077504d634b8463052e081a055c01b0d96320200dcbed0156006c04b8c91005600cc0188c071912313405bc527155102a624b9110803702dc5f6801b0152322200dc33f0e2e30ec00d8497026d006e5f6801b067e025c6488135026633545b08c4d194a193c63887f103c919761f98b94826f04dc099865c8c9f04d4099829f03c90e8e84083db027316e41dd40b7867e04e409980b7116e304a05bc00517d902a61fb80aa812f04dc38b8c3b016e04cc3658c8101521d843ee853506e6193c362875f0ff21d9404b8c791772116c23483a306b632242dc86148e2f001c5f6440d8bba1032382c173116102de5f686cb1902129405b46cb80162fb22d8c41b0b610e6e2ee83f70819025e6158473012e1d5c3e8834f0782025c3a987f70eb611cc38b907f0bae0e6c27e83bd19111b161a181370266129432ec3390ebe02a204bc473012d17fe2ba853289070ddc2ff425d84ba42721c6c44b0c1d0bde2f082f686132a640d242f78b822e541f081af11a210641c6860e8397099c0c1811e83870c84127819682ab072c24183090492070c08f82d10e6205ac0aa41cb861209240e5870914161c142cc82570cba430c35641cb85ee0c2424181cb03d61b2c3628a8289070c2412482f70412089c08f81e70905233677085f51fa5139e01584e685ef0c2412481aa83970a9408f81cb0493092417b48c58066163245bc067067122262ec81ee82bb1314321414185f205740ad827d0281220e2798a7a8eb31d6422b48818a1241fc01a83430eb121ce23284630a2612dc09048718a4e0f6c1e883d708fa048416985818b023352169c0f101d60b4c5c6457795522e542bb83e10eba16fc08a874f09e2433409041c983ce072418f819690132024441486b81d60bf40774867892e444c1a6482f8bba3fb2343c3f515661a1a3a4c76b0e92270239cc7df05961ce23d4c5270f52119a412d1151611204640c82208f5316e429387a8900b149423247f3868600b414547cf88c6144c09d47c988ce1ea61a4846482570c2c09546f78ad61bda31cc007025d152e37e85e70c7114662f58518859b0aa436c8305041504062a582cd0201073e18e8329039d109e2bb84268e0f0c24383479f806a00b46d2450d806a14342ee843c8f0309043c04775890211923b9c4eb024116d601785b48b0b07d45be42618412098217ec2fd025d04ae2c2812a8e7b155422481208def1a0437b409f8e7a027c4e680a51395027e04f80a115811cf652b89bd0146294a39dc4c108cd1cc616782fb023d1c8e28383c28263296c2df819502621d7237cc47d02411b3e1b68443071d1b2619f87ed21950cee242833a8d672ab412546919a7e35041098d388d1f3bd476882131dd5198e10882411a45194e0bc8d128c670a7c6a941fb857607ea2ffc7ed06c917be1a081ed206a163c1cc83648b6717c471e45b1881604822d6c3ed06b9167e27e80ee8abf0d04271454997263dcc7c284771d45146628c83bc8a5f3ea47e2829f1e3914b64178fbd08ea3aaa28fc5fb1f81146e76282111fe906ce30581f1036513e62bb854d08fa0ad4090813118d1) (ReplayFast.packedGroup 6 0x1e9e6728d2d0056277a372ccf90f2200b447a46b1899e1b94208876b140617a41dd84fd001600445ca8ab107b21ac47028e571ad21fcc83a88ac8d6334cc1a184e7058e426a267c095099e002c68b44cf88221dac15685e907760f0400886b11b9e2e545588d65099e00b406446b188221dac1a18b950d62000c00585e915620e9469046e588221dac00a83430bd20eec00886e51b9a3a0455883d900623a344578e848dcb0054005801119ee10443b5801500163494208876b140617a41dd83c109fa00c43c880950dc91e4623980c88dcb0d0c00a86e5156220044568eee8dcb005400b8ec918ae20c476b46bf848a312486a86888d6300ac0188d728d3b11dc01f427f9c6e05ec6f64185882215e465941838306061408f427787b224a40ca835d219a2134247410184fe09dc08045358a6a2fe45dc4655894620fa328c5b916d610842ea87cf08c9175609184f1024115060bc8620879b1a5c16783cc885b0914255882717c10b1e4b3817f901616fc6d08103058e05fc6cf800b085a17540bc85bd19de131423185410f0640a42158239040e220c4ee454182de33821b3c7890e6a0d9a216c00b08e2005c2dc842d20fe13f42ea8541069e0f041de8ced0a620e722a0c7cd0faa40a43c48366885b1fe43fb902920b6339c1b3c1790fb10b1e0bf82c719d6002c08142c78206002c4058103002a0b1c679810319c6129c2a08366858f0b1c081842d13b6372432880171b3519460bc8651029a1e144108a431af9194610f8d7c8bab005c6ca439f8d3e0e7c2ea4621867a16be110825f20b61cd43ec42c78206002c16344d98bba097a163c2c7092e040c00a85bd09b233cc67885418d7e338a26cc10306cf005c67342c7820600542318017001611a446f836719da339c081800b19e6052408180170016064c00885bd19e205e41a085bf0d3e2b841638d871ad2127688b837b86661e4a163c69f02f22f6c5eb8ce3048a445c254849d0f261e2c3c89029059621740f6834f058e1a121b3c46708c615342de85b90a3a0dec090840506cd0dee00887a9025a2d8423184690016005c00a814909de0dec26c8d8d1b1e360c36f8d7089b305240c98ce702f2027c17c8267064e0aca1bdc209041628fc13d831d046d07963ef82cb03c90b1e82488190caa0d342a386b106f61f0c42182c6820725a40818d94873f20d441982cb10ba20941a6436787a60eea081c39f020610ac2de8dbf02f21e2c82d816f1af1040e1cf810306cd10b62df8db8820710ac3c5881720b61e4c1658735067e05e42de8377029a0d342e985d50e2a1944606810304bd107e4ae87e0879b0a1c11b439f9b2a05fc1b385bd047205e41e682071b6a36bc1bb839f0f061f340a687b3069a36cc32887fb0c9d0f360bc820d029a1e0c6d1839fa052058c0da881b206a16e41bb8be106ca17542e9849707e61a7456a86410c421a5c31d8dca82ff05fc1b3c5bf1b410cce1a0894882071f543f0837706ca0d9c8478cc5069a15a421681030a82136440a417f82fe202a0c0c03307ee023a0bfc17f12ce06040bc87bf1b2e002c6734181830211a41e6418192ce05fc20f837b04260ccc0a6878520a62e84410878705960cf42d7845308c606041cf8477002e35e22d7c7a7079b259c0bf841f06f6084c0a6878520a62e84410878705960cf41cfc34f0cb2196c16085af0d72151c37288790fde0f341cf81088f4f11dc2388d7c883f084c199814d0f06206c3c382cb083e1f4c23487a70f7f005c6d147a7847206042318d9b0482175434e896e8303060411f82431b2e366c2628d9c830306046de80151b1506060c080151572365c1208dc0830307e46c18d890482131449e417f92ce084c1bb817f083e24041a6846903021e9c11c87bf02f235d23d3c21317fa0ccc3d38179206a25ac6cd418182fe24040c047bf829a1e0c81a881b0baa1a7434f87bf12df1a5c2318dc892d7118c3dfc49717c106060048ce082ff259c10987d50f121eb40a6814f02fe2e845fe817903020af417281a1217e1efc4b4c00919d11efe6028c030f7d259e2dc89971b251d460bc82450ea125962ee8da48dab082c36b86d50bce2faa058c465041202c407746458f522882174c4a30c2901de46d86fd05d212dc03b864502790b1e32c8655058e1b924b0c7110e26195222ac4550755257e239896c92bb1cd43c487d892b72adc0b2480381ee0964844404b8096200a13ec27d0506081a4acc5bd0cee184c3bcc469162d131e1f08bc280c70fcc547405f867e017c26380af15d61d84031828a80bf0cfc02f87e106d20194030877880bf1cd4189805f204113b62768694890f40941de83dd0241105e20b8120815b121c0564691813e18bc0bc869092af177427140e981d21af24aac3431f910c5e0bc831692a700ac1454317862e1d9a4a8c50901f520ee44787668dc31b844564629907618a218bc3170f0d157e01a855e929f1424456494d848205e45a88bfc92972a9c04d494980660422173c2e71c61251628981209283038428f487780560512338c6710cee13cc89447ed806238da3dcc4f106691cf6159823505f2081a35dc6bb0f721b922a9c55316b1182e322860a8ccb08240a0820689db1994276408f867e023a2d0c5db0b411c8e19f87ec839709f40e546f78bba1c8a32bc25710ed035619f80d48c37)) (q (ReplayFast.packedGroup 6 0xb2413181b50682064c181887508ce0cd427c863d1abd0c0e02481b502520df40c9835104c60c0a1a8d07306fa0bcc42286ad05020d7434d833508cd0c0e00b804906fa064c83982f305920d04181848102420d4449c869286a311a4233833509f218f47bf9013202a3b0c36f8fa4860701241ae4193809212fc398835c825301241ac804903460bcc16482630b86002c00b835703260c0c094837112621fda094c40b02510c0e24087c10e8219ac1ea837085e711f41bf835685930b2406383b70f7e103c32c42c986d6118c3ec837d05731fec233426380920cf41a1805904c6139c2f2836b20e6031c0f886490b7e0234309832916c212043774263868201947ea41298682357a032c5bf0ce501760da83411056121c02e812900b626a202cc70d06860cf42738fdc8093019402486b10282016211ac3411dee016c40540878682021c34f8d62810f021c49b405b9dee1a7c77a4059846a1104024805b00b2098c13cc42708cd098e220841b024e118a11ac37100b20d4423141298146028445c41278aaa1be2043c0a1119d0196024870c80b700441a080490dad01661a0833d00923eea025c46708c6148437c404987b20bd41ec833d06860cfc02d812700b6021c0a083b30fa6335409684670a3a118c2b78343067e019449388c3123615b409982f300b2136c44b844b00961efc47084ef09e6075444f892b01421c4c13c84ad101a2e4415c82c9009222aa032c05b010e05041d987d319aa04b4233851d08c615bc02e8065089622fc3df84f3119e17244658b950711016e043814107661f4c66a812d08ce1474231856f104e2d841ec8343067e23c447988b311d615b426d812900b6224422587bf09de13cc44e88f9014209e4256880d0ede02fa094c33d06860cfc7278e5b09ce24c472a87031cb21bcc47f4087904e0ecc0a087d316c233541ec833d0806021c297823502510176032805d111904a619e8343067e22ec473891100ca049e72780171049021e2018827076605043e98b6119aa0f6419e8087046a14bc04e8895024e24141818c0a824f0d0c19f891911ce244448986270d0215a435588090965021e201814107661f4c66a882716c20f6419e8129024e4284131859b064214bc473891100ba021c449440387b20bd619e833f002200146ab426386820cf419f812b046a14bc47389191222244c17a86270ad2100c3dd8887212e1aac33c867b120a245c181828104c5209e19e83431062139c413483187b21f0a413c017102b00440e647d3867a0f643e947fb88fa1efa243c899124e016c46343b3890e0c3c1d98487902a1f0a1d9c81506860cfc0a083b3090e1fec7e44815876620540a084668107020c460482589ce0b9a40ac3d90016419a405c947126e1a0448647fb88fa11821c3c449070d1fde5df85cc8fe70f6c169473189d21cc23ecc5b906b11f3e19f8fca86d712d425f848706d60edc2dc87ce86d712fc25a8487080a0dac3e083568f9f12fc25a84870f9e0df41ac47cf897e12d424387bf07710ede06387bf076d0d2e09d834a8e1f104c3874707868235822e7c5c30cde154445b43eb89020faa2e6c5cf127e248c2e688dc8b9f173c46a85c911b1173e2e785cb123d1b5e19f8fc687070e0c09046b1867e0d047e3454f867a0cfc0918fb8890f0f5c48343e986c61b5a0a0c70702821f641f484bf07a71ac42f284870fe60eea15bc3d30bca0adc1dd43d38bca0f741e9854f01750fa61a183e90f9d1fce20287be8fdf08d447347d987d21b261a0833d1f750fa60a087070fb20f8c1f48121097e1b223ecc5bf06ba16fc0a0870706b20df43e081410d931b24386c34106863f4a364c5e5011a031c1988194828305041a4c33f12a905060a083490f8519663ba812086930f642df85e506ba11741a4414182820cf419f83411ff616fc38386c90cb204841f4835c8cb30cf419f83410cb23fea364c341067e050419e8ffb0e0e120409086599aba0e561f183830ed1050619e833f06823fec1a18497098215d436484c31de2119424290091aba0e547f98141048a00247d14141867a0cfc1a08ffb1d7a11a42df88df0d3e2c24486885710321964106821f041205047bc4395867e0d0475e90091de2090c1ca8bb28e0f13ac274870d0e0e1f0a3e9c3431f791f3e19e8fbc8f870cf419f8fb88e0f0cf41a184b51f791b2680884bf20151aa62128bf90d9118de240851508c91046090813d0986119a091c411001617a426786a9024517e667e802b19d1133e2f4841107760f6425dc00b1a89048e20881231965061610582cf040d048e20885e90776139c1a2800b07a60e44358818509760dc41b98b950782048c0088d0710ee33ba1c8c5990aea0e441b84185882217a41dd81850bf219ca0c2c4cf082217a431d8637030a1c1a3dfc51d1289139e09184e70f4f0f647de46b187ba1ac2091c1230bd2104465983bb0a3a144c1e981210dcb12d42314123882217a48928cb30776048c28e86b187a60482273c4111775133e20885e900160ab41dd84cf09ce0f646ad44e7899e10442f483bb07820ab400a876b0022139c7448ecb1bee2ac401881df1df5139e19e84cf0822280c27e82ad00161dac0088d071a6a34742738b9519dd133e26786b108e6002c208876b140617a41dd83c109fa004400b8b9515621b943d380310f21) (ReplayFast.packedGroup 6 0x170c2dd85d7067d113625187ca8897121483988b70b9e17fa221c25f0f1205bc74d444199720e0a21dca2f116110de239839c867f05e419f441b88a63c8455180271e261774125907519823a4220bc5dd0d4d0e0e1c18f2888170ddc2f786088813177479a81790f023a721c1c3831e42102478a4109804e0422204c40904723c141cf838488133c140138f2b09b21e2439a872b041a081c78d8407848210aa061c0c306e10ff601383fc8807081c10582cf05660c7c11b43df800a34ba1cfc5dd1e550e0e78e83b51e520e0c0708f051e2a08e41b78f231e4e3c7c0bc8377073d0866106821887870f1c017849a876b3c840708f27074f11c41ce438387063ca21cec39d0a6203241d38b1487070dbc78a8f1d1e0a03841da8382876f3cfc1928f2e87070e0c79343b581c2081c1068f1f1e4e05e41bb8302876734bc002807a872303847934389848a0cf21c2c17906790e0e4a68f1a87030054763436f801634ba1a9c24106790d462c285e116210d2612481ab14d90d0e25186a8868305343c1878520b640d440d8859104210ea19fc0270b5d0cf6013871c866f119c231820b0d3615e403c86fd224d012623384630c620964487909d00910cbe0138336860743f480e814c839719bc23280e103950b56013882320d9095613791268397154429941c3845217148618671038609540e582d504110bce013895685bb11fc1a442b5892e11a430c42af8a2a10da144c38507050a0637e8ae309e6011213cc02710f607ba132c16506ee1642119c377030107ae2ee85070785079e122805e83a315d43b941c9855e03c20c9c027131905061ef81648267084474940dd853e380a061c373004e1a8204fc4691101021e01384e280b73b740088dec804f0d0419e8133004e3eea024c4cb224d009e0998341004e1b5a022c693158e1a6a013c28902660114024834105e6009c005805b098a005483980c3010e166c1be80111262068c00b835708160724356829705020c7c1978207025e074404f868f11c5021e144805b098a01241798087220e037423140878512016c262804906ba0d641a881e680b705040c9805b06fa0dc202dc0490512009c005801505e6030c83986a5010e005c02d8815008a234c47c85cb11ed016e1449073008a19241908329065e07ac0208267046e23cc44e88e5040e028c02d4193810e04cc0c9801117e9064e0a080490512064c17982b50266021c35281c904f1027e04f8133068208cc32986910c5e3e0410a8f6e8393009c1be84450b99021e024828905e6021c2d8814108c605041b883530ce5021e144848100921d3a013c00b004e250a02dc13306821a3c02d8902804f0044144804905e605048398a8d034621d41be81e7002e002c00a8027026601141a08707039223cc47c889d00b6028c043826511c9079e34987b908cd021e00b804903460df414482f310ea12040908027028241cc546800b0266011413e84cb21da021c0f3889c851304cc38642618bca1f5a0e7c2dd171504ce099833f0686073c7e440c786fa1f6406341cf812a0d0c19e8fbd026701241308011057e0e041a1833d04c2139c09985570512073c37785e50cd10a261c08be90092098417a81f70722082410382d505f20aca099c04904c20bd40fb828907220114144826106860cf4273804905ea0e0447d8389080a103c1b788f311da151c3888467025a144c1da87bf1166020c2ea84d709e613d4099856d0e0623ac47c889d060623fa1c8c045067a14bc3f74389809244aa144c26106860cf427382888703179402483bb08ca098420286e50f7d0d26439851d08c90206040804e84c30cf419f82611f710c0e33d80a1086a4322130c04902820c0c839846308ce1fec1988235888a296a0c9c5c3090a41cc09d835482730a7c0ff40598b7e17940a18195046a183a022c0490326011402c82610606422c09c83318b7e0b2209cc2610282118a05dc481066202ec3fd804f089e111c09c8358817711f424084670176334c09d87d88663149c3d48467122a334a16fc35706ba110c328405980b21ac2164c5e5103d0ae6204841684c301641a4423585be02f202cc01700b200441a082351c6a06f47ca42358022064c02c804906860dac0fbc2f30591017666f8a5a808b064c02487690572064c02c8617009211343a784f106622df41908329065e07dc02080450e1a01240c9835309e2050424284810702048400a9051046e0d44022834106da1d0400887070fe219ac3dc857b0e7a1a4c130820900ba08d47228e270f3a3862022c19300b201241a182c9008a0dae7cb81bd1c6d0cc61a0833f1f8e01240c9874f089a0c3c278819306860cfc09084811f910ae60c980590c2e012415c8017071211343a78331001e0dac2c983b88713005c0c9875d06d50ae60c9804907121d743a7844d002e0ae41a44389802e0dae1a0833f0012357217ac527077240b438741938d920bd41b587c280b30d0419e805903263eea1bfc59b07210dae2a7833d002e0b9a0c9c0590a9e0cf47df412989e213ac231405980920164094836b032606d41a483350bd20d5c23284630a3a13ac09d8121089a18ea0c9c343067e3f24024847d03250dae02c87ce866b144c3ba430380920afa131c7bf0779064e2f483bb077a101c3df41298d62016602c85bf02520e041be804905e6))) (q (q (ReplayFast.packedGroup 6 0x189e3038603023a36840bc80010b4f2adc10e41fb9c6e149445b88051baa38ec23483b6833712ac2d3411d8336180c202811d0c1e38dc0bc86030672173c0fd8fdc823b10143078fe102f20ddc1898339106e0472307c52508ca11a4233849703d203241f983c1125d066e2f5860f0c4e180c393878702f2066c39546278c4e101430183130faa0ce407087b30c5e18c60bc81fa8c5f173c7f246278c1e1014301831306721f542028b6708e203847d986e31fd514fe717853f1c7518664a080c88c1f180c2f044a188e2038471d409386ae13f404944058942048c00884050262183a202c4050942002c0088cfd0bd600c40708003074a353a307cfbf0b9e38c2303c5bf178d066e29c86030e4e000c10e87870faa08340a5819b0dd22562301c02d0062359a2ffceb30b9e37522f7c3db038e0ef4035804e8943128420287970bde3eac18b8eac8bab000c2f583a50ba917de01680311ad517be3cb85e182f21c9c10e879312b517560708fcc8b9f00c420e45cd80620b522e5c031019117262a381648b6b11dc1db4405855a3f241b1c00b1a950b365e38b61097e149488388050bd60b341b18603080a24ba2d7cfc902463f722d3c245083d078e0f1816e8b430af449a44f78bb613da048c0910ac50d0610f81790dbe44541a0457b837a285227bc3f509b11126231857b08c90d6e1ad835d089213dc1c7459b806622922c9c7df0fd209a22c8c243065d16161f68b868877129421d457b892e13f42d0456f84860d0a2b6d055116101de20b80768ad3084c10e455780660fdc21e45338a0e1242271c61d06ca11a43ed84650fca310a26cc1e9072f41ec21e408f86ee271404783970289113e0ec8c5e839716f423184c30395106e0198086882f002469743e5918a22c21eac5db0e3d0d4e2eb871e80ef01dc78a41fba05240d437e85e702ca058c11c81b5213a204c31f41e38f12097a0ecd03503d9050619d84c5220e118c23e812b224d04f60de8192825715e402240fd87ca0d62052c1090f2901de03b8cb91e42113c0a040a39022082a048c469157101de790807707aa028c04880fd1e42105c052812b0bba235c12f835320920c4c09e8482825705e479a8f4d1e8211c410984d903c502960528556812301dc0518f21012203f67838f3d1e5a17740bc8532812302441ea80771e42106c79585dd0a0e235c125905b20ea33040bc872b02962c1424b82c302f217740f787e909ca07b4814864b00de0cf40ea823903421a6c3cd86f10f6207ec27140a58a0e17740f6824b205241d466080150e6e3a02051c07707aa114c07e80911e4215a47838aa51e7a17740bc88d720b6028c38c80f681471774125907503da40a4764842b160a08e405180a5092e1a6c34b812b03b2271a20bc4531e423c4c55184171e1d15a61ea80771e42106c79585dd067d155e1d38f4c873700cc1cd4555a0ea3a8436043d587aa3c722a7c3131095152e824822087ab01dc0488f0507aa3c8c790839f0a9e152c55883530aa30ddc0f281ee8a9f3c841cf85408a9705e478f8f2506ee0fd41b2803d12750f56791837f898a441c1ea837f08c5151e084879286ff449c005837e80ef01dc78e453389ea3a5a1dac20d01ed01de1da807689b30ddc26c83970c3913662c58352804f009c26c4515804e1c5a241c02709050c5e013831689f3009c4a9421d804e087227ac027107513ce013886481d3009c07440ff804e03fa278c0270db513be013888889d7009c2d344e7804e16d2271c0270d650ac601382b089af009c3d044b3804e2122000c027000112b601387288353009c0d4431b804e0c6a1d0c0270741122601387a4890f009c59c4223804e088a236c02708d9110e013872c8883009c4ff441d804e107220fc0270d451026013874c879f009c24443c5804e181a1dbc0270ff90ece01383ce8723009c4424383804e0f1219cc02706710c5601383148623009c188428b804e0a2a12fc02704bd092e013824a8443009c1104205804e08120f7c02703dd07b601381ec8007009c0014381804e2bb21a1c02715950b86013906883c311c41c8407780ee3c8a09ec399211d01de78e80911e0a078458c80e105c21bf446d8497096e01dc09e854b036a0e041a1806e827b16e42fb8445027a1b421c0c1791e3e107c5f04353804e223c1db42e185c23c821a1c7930f161f7c165905b0c9e0eda024c4c900910b8679285db028107860488f051632131488380111e42078403d8179004e0e044428f1a83c30cdc11c81e10d261b34104828d841a23a20a0c0270766138a048c0911e29024e234843e8123009c790844102823d3c2ee8f11070602447a58179088502460138f211e9e17742e1833b1e8a03f42838e9b02f215c412f84690f1205341068093012219d433b828d05c226da0a0c44107063c847828409090e050422784ac82833c842e18353028217740bc8343096505060138f351e82090425186e302f205043fc887b03d90d4e790800b1a6e0d4c69844b39e5e1e0474c44879e0a3c841c18441089e0cfa225c6f7184615c2204cf050882112c2438f21081212b601381ed04be40a43c484071e661bfc74a44879e0a0e0c220844b004e3c8422781ed205210ac11c8402889f0194403444b870611047828f21089e112c7a38f3106a717740bc8352889711042258382889f) (ReplayFast.packedGroup 6 0xc543a990490112051c0d98dbd200e1a2c070900c836713f428484731b760d3c1db90650782402410890230bc616f418c86e91fe605a615281b2828f3af42848ebe828b00d4018899c81ab0f1c0a283ab06e60fcc13c849706e102262fb828b20ea3ab46608fc880db0ab4044806d1ec902260a3852b0ed627040b4808900da18ea044c2ad00da022406a89d51e45035603680d5028e14ac3b589c102d21e9a06ac06d01aa07843b589c10a5602cc0b48e371f5e369c770823f095a1e4c21541e1811201b40f08f231b22380c015860e83c3035404481e11d8e04546c885451c050786044806d1e46045478f8f1b0c2e0b3206ac0d50e92051e044806d055a3c8a06ac06d01aa14ac3b589c102d200547e440d580da02247918f1f0a4a40b2036c06d13aa0352081c4a500bf08fc02f40d580da0354229857681ab035403681031e3a2e541f981e10c45045678f81231e49040e1b78f1e80db04544e083d900da040c08a82651eba27042958f5f02f6051c767410380da364c0368103022a3844015876b07e607a4252819a8207040c1888114820701b4081811504021daa08ac0d500da3c12081c06d08a638446c98f5f00560452036c06d0622040c06a83de84cb14ac3b582ab13d9051e09282d280db051c4e081030ed614ac03682d2828f09940a380d51e3a3a4c2398f1b0422158a132c14701aa3c74749847304c9051e08180d50bd63c7c2098f1d10a23a4a081c40f0206051a207c40f13820f6420789c107821dac1f984bd028e133c0158acf1c61133e1f981f912c60ddc31742e980060ba225ec40f062212f2059c52b0ed617ac05944bd881e051c06a852b0ed617ac25e802b1c5e02ce0598522897b1dac1f9852b0bd6000c0f484a5097a148c76c44bd8bd61cfc28c440f9972051c06a8f1d1c0600ac00187d503c22d9a0a3c147097a0c461ec89c0828f0c4420781471f72133c76d8fbf1c6236842a2c23f0445051e25e840f062217ac0a38ded0a8a3612207c311097a103c295876b0bd63ea4291c2ab0afe160c36c440f8ed614ac291840f0afe367c2a28e2e8aff439c1558ba901e115164e083c10a89148e7198da30056175225ec0d51e3e364406a81231c0600ac20e8f248623035425e85230ed6270429583f302be38c46d08fb90056048c18882e7213e01a408882d28a47005479b44bd897a27041e08523002a351a291c00b0a451516229802b0c31148e7198da31d5a00ac3c844bd81aa12f228ccf1d1f5202ce29590e7055602cc07844bd802a3c7a202c02b0005035622980d486af1bac86942e990021f840ca42819ec2048c7b34275802a3b3a08ac0030bd604544b640d581aa02240cec0051a7503560448e1101aa02240988f5e81ab03540448f65011200c41bb85b703373b3c08ec0071a750456070854881ab035404486b481ab3d84044c2ad0112035431d408981aa0ab43f6840504ea17ac04481090f0e04546ef8e5302a205e40b78e74822b066c3f68339033a18c47f04089823a0ab420280d504ea17ac0658fbd1dc20f6c0e38115000e0ef428c8089009d09d62f582ad0fda22d439f419d9c6e1df47ee40d5880a04740ce85eb01aa09d406585ef080a067406a8275000a351468a821108e6158a13ac453023a10141af85eb019609d41ed81c7022a0ef428c804f07e613f4291904f208210a424b8281011328dc5038088850317ac1ed83bd0a46054428c828906ae001c1408ee684eb101417485eb1a8a345413a8cfc85d317ac17483b5800e3b6a174c0071d0637b413ac4730be225b20cec11d0bd6032c0ce83db038e0ef4027806b023a06741ed85eb077a13f40e383f3080a2c4c17485eb023a067420281c707e60f6c1de84fd209e054413a8fb302f21b8213ac11d0bc200c471e82751bd90ba608e819d07b617ac1de84fd038e0fcc2028b13080a0d7c08e85eb033a071c1ed83bd0a46114c08a842907e613f482784bd1d6d0676202819d05d2111c2f584730bbe15140028d51076a003476c43b5876a349a223c0051a890ba64e4819d823a1014174819d0a8a38c425280310cba07a20cec5eb094a067430a42e98bd6101408e82e90afe111c71880310bc23ea2223c5eb08e616cc22385ff006218c419c4447888e17fe6f68e2f076b0ed42b1444786be17ac06585cb07820ef41dd85230852111c02745b38b6625b22bfc5eb080a0ba430385ff097b3aa44018e8284eb17ac07b804304b20a9411b82870afe1a5434b86cd097a09d41de46079d1e001c69142e985d2067417485f10bbe38c20cec5f11ba906562df83d9032a296c27e83f311450476303811d033a18f2328c2110c7f090426b463d855a18ee0028d4a83f703847ef419d83f604740ce802d0e4e1e1c00281791a2a05bc18b814b1f660f6443e41fb83f6181e202810386be17ac081426582f2158c55b82648207040c2dd45df88e62a120fdc4050bbe07ec1568fbc83f700b430781fa8bbf177c202802d0c0e18be7d48627862e3aaa303c02d0626114c2f5894112d9177e156819d03f700b414587571d6225040fd83b71fbd07ee4f889411501067601685e0823b07ec08e86031c5e0c5c6ea411d83f6047420286070c061abc1c9801b1f52368463e81090b9e05e43c38001029620b404382ed047607540ce85df0e6507ee08e86270c0638c46b385e103f5)) (q (ReplayFast.packedGroup 6 0x176c22740c9805e0322192d06b023d032600187eb078e139488d80c8862f12ec7dc42b5800a350a146c0051a4d0686036801b000a35220bfc02b1b49033e252840080bf001c67e401b9972017c0678e3100da006c03b856702fe38dc88582b5224505fe250839c819f033c02fc06d051a017c7dd80330c4d017e0bf828d00da006c03b805f006600e435783330f560c5c10881a0862f00cc00187e1062e0c4441f849722163ac218bc30506233ab40058d1483430f1410e84d703fe05d411e82bd03421edc150405f80da006c03b828d064a1abc6448c8d06223f4c88584971a92002c0038fc700be3b7a188c21108e60c443c387ab0ece053c0bb8175062d0c960368eae86230b2c3ff834f069a115c188907e862f407c0ff823d0b410abe088849282ff0a34157806d042205fc25687870e550c462b0853b09b610d4288430587ee00cc1ce8003030210043f5834708a905fe6d28033010e175c0bf85ba855f01b47578d1500da006c03b800b1d5a100424b910b1d563ac44a0839c851b0a34717828d055e01b400d8077062e0c1419280651f5e143c18843259f5e3ed4891846901c23ecc36f8ea8862f0abc146830500ca2ac47d983a71f510c467d483251f550c160be837b00dd0abe0368fad051b01b400d827b80ee439c11c828d10d107f68858529060a21a487382ab0daa09ec37682368397002c6aa415d952a3f1a010c3f5004101a66f88e570f3a390200dc01b00d201b40ae8311006a04243c380e1055d033e0368e3481130344043406980360574036808900d238d401a84f703960c5c55c836103fa12140674361800e340218bc1090f26001c18b43418b7e0e5431b83af08fa104218bcd0b080e33fa0e5c03500d2000c3ea808903962ae42348b668397022400d8069006a04243c384f7019601b418b81cb055f14e4395415d80da006c0ae41cb8bce0abc2de81cb0dd211a423f80c908220f0430543179cf237843288e46862337746fa880f1c8905760ae8e3480d3006c03680691a06341401a8cf5013e33fc407801519ed07861098dfa82c3151c88b415d806a027a034c01b001638ca00dc15d003600c4044815f00060ce408487e120521e1c0b081e107ee20fc26c84970bb6118c23480690ca605940a682390cc6427468f41e180620ce4814871b062e346400a8d0e82c3006c1888d4282bb01b400d803102ba0c5c68d415d8062027c7d640cd898a441c0ae84630b52109c892401b83c2006c0188089067240a41a083f70802136424b85db08c611a40038069064a1c6c74281fd1d1501a601881090f0e0ce43a1828b20a61d5c10887670136135c0ff80cd02c201a21a0c031067240a4003800b0e360c5c74341e1803601b40f08031067210747ea863100623abc3288fd883c301b40b4401b83c20224036831100350c960bc83f706ee00f449d872e803700c47d683f700363aa463a840109b2125c52388db1f6a22841a08fa920e63eca0f0c00b0062027c7d5416980163f1a09ec5db06c1025e0bc813c8113025c71b8169064a022403680971fa6289c19c86790d5e3ebc31881810802136c19c8743062621041fb88c91fba19fc43081bd03c10d562c981ee864b05a40368097144e0ce48148faf080e3f820f0c0690c5610d428083f882d301b404b8a27013d033e72381691ced025e044809700da38d419280cf197200d439387ab0626215440080e10a7e38c2067c3251c6a00d418988010afa211c26f8497019e07846f643259c6a00d4284844d1c79025e044803108f617c419c87870fc21fac188809707ee19540c085090b4a0c641b983ab078214c4234834706aa038406a836f0c620c94801436f8c623fc21aacfc301ab16fc1aa409780da025c0188339083a18c47ea40978d5e025c7ec8fad08f6217c3d587930062128c226850501a90c66284867e862300c404f4279800e3b7a0f0c2592139022604481e11c6d027e084809e83c301b40448a2703c23ebc0bc85cf043a3f741098ab11fbd07860368089144e01b47e98333013f1e4c0f04089811209e4188809f063238c471780e11c7616ac238821309b90c66065807b0bc10c4603682791c690bae00a8ede84f332e40368279128222020f0c17903c109e601887270f0e09e47d6872b0b9e084c7ea82a595623f5a13cc0310bc1027e1f6809f0e9d080600a8dee811332e404441e18b4e05920a2c5e302a102260448fbd011201b40a28e510a1205e40708e570dc237620a2c08900da05120b4c1790ad105160a280030fd63eec2d2828b20ea05a47e0894f1d5505a65588fbe828f176c09e40d5848228d488c882921e21a240ba82ea811302246d3808901aa01b40a283c70c3103560368dc31d8216d4070900e811301b40a2828b20ea02240a381690b5603540f085db138907866608d7f1562360206ac0030fd60a2c83a810901a905a60a2828b20ea0384544907e828f01b40a2828b20ea0c543a981090f5614240b481471af636c423981b38422252a0a3c4ff0a0a14241459075062a41243a9810910a61eac0a3834f069a10d40f080e1036507861db899512c230cc75d84db0182197c25841b39d8a146c83241698a1201b46d2850900da051418a9049028e0d3c28484fd00da05a47eb83b71d5d05a61e085e3204616f437481690631051e239847101c23b12044c06d028a) (q (ReplayFast.packedGroup 6 0x149c3e442f9824628b412f83cf1e2a149c17a8465078211a401f426782f21d44106820704120be413383270566149c3e485d70c4112fe00b84bb0926048c1738fc51f223efc03785d909e512ee24982cd00350bce01382f28953009c7ec449d804e38d200dc01b0246124e0138a9485e7005c7ca4223837a17640c940c38bb238fa01bc0271ec5006e0618fb1018638bc0618f5d0186005c01b801b1f6e0bcc7d485d90912088c0058d308913176420442f39f6e3e842ec825504463c5a061c017006e006c1af80c3050238447b68f5105e609d2230c031053e13aa061c0c308f1115600a8ee2888700c414f8442889b084409c40dd8bb20374243431ba0a6092a061c0c30ac9088e29382f5078242d43a240c3802e00dc00d82230636030c2939107002a002c2268ed505620904695444d85ea0f04293910705e617647ce81ed0e8a1bcc121885908d21a2424b84608187176400a800b0186097c1d98d248187176422684c5220e118c28984690106030a226c44d0062186c1588f14889b17644e2431b802a002c6948223006e0c6c2939107002e3f0c2038f908637005c00a800b1a520b9c78e8f9100620c6a111c017006e006c23f844d0a4e441c7f78f9f0482088c5548dac889b3e7c795823f0b990df62ec856e83970844018829f014900de0e5837d004e00dc00b801b0bda009c7ea8027089a176412f80870e6a00ac4968d98889b3e9c80b85451b8900de0138f63006e072e01381ca880f09141584037806e0df601382ea806f00e400b801b004e0df47138c21183e39c4735823f0bb20cbc1a18087067a0a7c14d803702ea284a1bec01b002e009c7ed8f951faa0bce11f82b084ab17640a0c3cf04bd006e01382ad002e3d8c00d8f9481db082c5a680ec822f119c12a8462819b2bdc36e846681130504262833b002a441c23185170a4211f4203804506fa24c42d8870911820c7c35640698482034a013c1170d1a045c04e844d004e01a401a8e030a52442c25f857e80d30e4c08b82f30111009e1c98027089a0bcc066845509ba045c03484cf1c7a0a74122817306791156179811700d2021a226c4dd022e009c2e086731c5e11341c98088889b03642674117822e1c2c013437187220dc424440cd803e03321c1c54b06990dfe31f911906e308343824117822e0bce1018027804e1374163c1a10d69009e2b28027098a0e4c17980cd20e6078400582c71a890336262814108c603341b8847d11820114356831f16010bce5588393004e0dfc17984ba86ff0504262837e867f17747e242f380160b1c16ac5dd1aa50b1e019844c85771f540c84027804e159208bc1e10835009e08b80270836176c2ee901a804f137408b802703c20cfc7b383831ed907862ed85dd1fd1045e03282bb022e0784100c5dd1fdd078626e833f004d075e0bc86211f85045e013801509ba045c52280150a823b6a08bc1170bba002c6a94117848a0e12034c39309fd009e0348e2f004e075c034c069004e384426e801502f207843c487350ece1c6c6e640279562009a034c02709ba00545588069006605e41c881471dc501a620d85db0bba3e22013c4dd004e01a47268e130bba05e412f8789022d075e52c841a80d31154013c4dd004e01a426e801503c2075c70e8de90bb608fc27241e18d7a097c2ee8e7a83af05e43c48735029a1c6c0f04069802a075a013c027002a131426e867300ca118c23481d7040201a470a4201808e103c16341d78666075c13881ee83af0ccc3c980330e3606ee1798ee8804f137401380150376296412f87350836392c70990771bdd06ee0eb82d50726285c20d402789ba06ec2498e4b1c9a384c0bc80270e6a445c10044938376137400a803309260bcc7b8449382f2106c2ee8eed093a3fe20ddc01503750aee20d82718bba3db20ddc4dd0376075e27384930bba39fc3ce8e22837700cc30b81bb010e17747808ed3129a3bfa0ddc033047e1224221833306720aec3c9885f0ebe29cc04383910636177413881d703761c6c7c68f8b0d3e2c2434284a909f513fe2ee8a6e85ab08fc01982d509123d9c1098a61010d139e6fe8dfb1bd237fc12082130bba0cba249c23f09250e0e1fd81bd0705139626e833d001605e467d44dd802e1e3226cc29d04e6089c0c144cf805e00cc6b344cd806638c21bfc46708c60dc42a6847d0b610dc6233846306e21534290912502420df4321419188c606441b8414182820dfa25ec20d0cc912c650080868943090c20f4493865e38ec1098e1088ff00547744457889e021a22ac41b089f17747db444d898a441c23184fd08d210f400183f30faa1674498442b8bba3e7a213c0151da9098e23e82628107048c041441d8a7a1aea1fcc59707f10cc61ec833080b30f6402c42778b7e09da166c12305990f461e8835c8823149c3f940e7806a2952024c0e7009109861ec826085ef11742664265803a0bda059c2650165031e1e880c6834305240d040578bc6015a207c3c709cd0fe628b83f908c9101e090851708c20fe62ac886a87bf042427743b78b2e041c28b886a874f01b47b140ad8fba40d43b080ac856b3d940d0c2b50342203c4e4801a86f73b840038d4a856b006c006828c84f7003469341a18036068415a40238046308c44041a1834201b404f803504f50dbe2ed8fbe86c3142401a843c868f) (ReplayFast.packedGroup 6 0x37e285829f01bd14365358086804b0094028450580263b72280c58110d50d2e29387a919aa1dd41a58cd289ff00ac4e244fb8b7e16b2279c3950dd207c2277c0e91f95128625384a089d7005c273c0091a8d13960158da687970f2c83944c58782247225fc02f0df512ee50e8ee2890b12147d844b59fde17647f344a99fda17647f2449d80fe0fba249c68910b207b2248c36f1f750b361668eae84c300bc6cf41f184c207c40a14489889e3eb2242c5d91f6d11e60f08a2281bf11343bb80de88c318a40f6445b894a092c0cf90750c09115e50e81ee855f15742324191894e064415788a480af0f6402b445580da3d42221c01b1ec1024e1b68092872f00cc1cb84008853074421442b5856a3d5a214ca5b061e016411a8428880f00ac2c643df806207a212cc02d000504761fa850c81ef3d9c08e825901ee3d7c1568f630bb60fd4241425981ee3d7c16f819d04b10be6255872284b30be470840f9946a03e412c418988ca2dfc233411d9ece3d9408e8d3b01ee0f7c76784a5031207e41af800900850f7e08e8d3b01ee3d7c7ae8ecf094a06247b1817b00123d420c4c1891ebd07a61ff81e8879b179457843c9938214ac16940f781ee3d9a17ac4c100950afe264846681ef03dc15f8d3b1ec613dc01980051c210afe2df8f65057e2c647b642bf81ee3d8c5328ecf0a0e00342488e1085030f6415f427787fe00ac1e4425987fe15ea0a0c277026103de2df8aae808705040218f791eaa01b47bd85d90501010e7b181411eba0bd455882f507be101c7b28f5f1ed215241bb8bc50a6e125c2518ecf1ed603dc12c83cd0085101e20382f4884f00b4145440787b22f0c09843df880e07447af83770bae0c9c7828f5f05c20f7c01884c71c21074624285c320e622dc19a81d0880f01947af8f6906ee3a7c2eb83271e0a3d7c23b859507bd098e1ec85bf072a098c1ae42f59ea201b416fcf6d0bb23d9a0a0c2df02823de430b828082830b7c7b182f50281018e0f787ff094a067c031845a87a31ffc3ef819485bb17a432687c905ba1efa0e8c3d907a2074406a4141880e3c1469d800502823842203c5e9064e3d9216fcf6305be3d8417ac2f51ebe3a7c1bb83a388e60e0a17ac19d02610b7e7b182df1eca149c53c87c885e7149c232846709d2120443882f285bf3d8c17a8f6081770f6c05d82df07450bd617a8f6487f70ddc17043df9ebe364c01682e085eb0bd409882f5000a0f4e52d89290d9e1d7217ac19d05ea3dd470e8f0d06fb0ddc01882e085eb3d7c17a8e0105f30ffc24142f586ee0b840188e1085e70ae41dc42e1862a0c1c8248866859b00bc6bb42cb8a0e166a15dc0350e4d09d60178ce8827b00cc09e42678a0e099a000c0011356135a09ec3fb0279099e1e38b1483ef17742ed90048037004400d4045808a07dc35641d78406288a0e6c02f1b290646502828a82fb00bc6d0412d92ca36b206ec4571f5902861388f62811320bc7eb40838316056200dc01500360374249835f03ae045200dc0dd03ae380c00b81d701ba3b1c00d8089010603742498123025a3cac2728f1501423ca206ec0150926048c04184790aca0374018801b07be3ba206ec017001603742e682451aa1037600d8493039a0be47c84089802a124c0be81231c7205f4717817d04ce075c0c88ded0926022471f80dd1c49099e133817d03ae380a133c26704e90a16016808684eb05f4717426782fa099c24981231c71099e0be819104ce0a7c2ec82751bfa0b846f54275853e032c1be80dd1c59099e0be801b1c7d06460be815f032105f613a817d002a099a13ac01702fa006c00a849302463b5477184891dd1099e0eb8ec682fb05f4041c4c50926006c88384630a261474041912507a507de18f870882fb075c0be8f290036005c0be8fb50062124c09181090f263e74221892d203505f624981230036005c0eb817d1e2a3cac2038f2482fb005c0eb801b0926048c01881090f2607dc7c7817d189107de121846104ce3e7a0ebc49319aa075c249409780563642044c4c516c100de0158d9480371c2c00d40278056021a00dc01b039a127400d81cd006e006c0e681f70036009c0d080890951009e00d8065004e07dc00a81a104ea3bcc50b809684eb06847ea84071fb507de00d82f3039b0f640fb401b803615920c8c0171c49006e24981910036073429391071ed5073624981910596006c7b5910700da144c7b58f051ebe131404183cf0575006e1af801b0926048c09681910596073413a806d0cf2139414080a18bb202820e6c19109260b2c0368f6c825b04b444d85810a4e40b409740a1848a02740af81bd0de641b435f878f092e21b4233846309fa1b0c1488209050a07344e980a114d10b2e00d84930322005c7a982cd1eb6048c7ac84ef0596109c781852705ea1de423244278322006c24982cd002e3d6c09182551eb10ade0058d2684cf3cac2e68fe883af12d415b41918036124c25d84bf04ce109c0c88527220e1f242eb81d68323048c22a84c5220e002c289808303221f541e78d2e88ab3f9c2e78f28884f099c25f80170976124c2138527220e3e72213cf9d1e2a131488383cf0a261f54041819084cf006c24984bb002e12fc13384bb002e12fc213847f0036124c09181790c42176422a44e5949a24e43814267813a19e413382f8864f))))) (q (q (q (ReplayFast.packedGroup 6 0x2ee05980a701820334004825703e201dc19b8031092e0b52053c0c10166033404e819902360ab400d852707f21cec074886b0176029a0ccc11b04ae0ab405182870416002417182b306420bec0cc8432819b03340e9c0091aa103360f880b309560b141c983f7107e1f743b080cd095607842b640cd8036074c255809d018207f485880cd00ee1e64089877b153a2a5c11c867d040e27f454d42c583e212ac05982c505ae0d5c25580c103fa01dc01882e485af07c405982ad036612ac16b87231e4a00c44e282f9801217ca16bc4ab1e560f7c7f442c581ae07c405982ad036612ac16282d705f23efa16bcf3d07be4012162c01b08510aee12b820b05c6046c3228a2109a613b4520429385ae41ba0f8c0b30036139a0c8c01b1f8d03a6233846509d20fe408d82570146199c24a40cf8cce08da059c0cf1c6e064406780b301d208cc7e94191872e033e13b80e903e20aec067803307aa02cc0608191002600241498a4505890a4e009908d1dc506460f882bb019e064414943579fb61c8c7ea41f186ae064405980c103e20d6c01980170a190d6e84684d086af02cc00b8fc6832306442518401057702cc06b41918166064415d83568323004c24680c10166005c1ad90e7055608e47e3803303210d6e009867901d2005c1ad42bb813a19e400b82ba83e307c4059c0b30012352a1cbc0171f9102ce05983618026002469340b386c202cc2f4845901d10d86059812309cd0d6e7e78f1f1dba00c425386610eb102ce0598277801233f2059c0b309d600246a680090026349c252827707fe1c8c8208a711b5902ce27580c1001233f400480131a4e002405984a5082e00c416a4357802e1412074c0e9001235121a9cfbf0bb23f1218cc0311e3903a60048d4b001203a2162c41b1a9103a603280e88543291476f420184023f62074c2a101d20f4c1a982c50182004c71c8e351bda0fd41b08a6500ee1b2c71f42c587a603041a9825700260d7c16280770d96046c05182970b7e0d6a162c031063220e41624353997211e216ac1e91a9903a6150813105aa38f47f380e91fb10b5616a8cfc85cb10040f48fd485ab128c2008d488597292476f42c583d210046af42bd85aa3522150c2a1002e38ca150c017054201947dc42bb9fa23f3c7e382cb1db90a8615d801705423f247e88fcb0a663f1a15dc01702623ee20f8c01709de3f1a0a1c143046a07c2150ccb9002e3ee214dc37709c50a6630e83f309c109b63ea87e10c9d030600480c0825f17a42938aff048e105420883d710d604bc18e810e8183030469d425d9b4a176c6d440c3818638e20fdc0331f7507de0438a471f59072e15d81ee833f180c70140c1801203020a6c3950eba24a41ec81f109e60d5c3aa40c19a8633f40a684eb033e072c06041db87ee0e5a0e5c1cb01c22ac40198339206a0c5482483f70802125c23384fd087a0efc0fb41cb87ee00cc1e540c1829a067c06084eb0396076c1ff81fb15623f520edcab10676076c7ea81fb8c8a35320edc5d90e46125c2338527090635620e5cd53055a35220cfc4eb029a067c1c9833303b6072c01980870bae0c140a8833e83b7192c0fd8033010e00cc19c90350caa0e842008305092e076c8178fc304ba3b6a0edc5d702a20dba0cfcd49029a13ac0ed826d033d0a4e0098ee684db17a40a887471a89067e6a581db1a9a0ffc0cf80131a4d076e2eb8af0837f36b42ec8da8829b053467e414f8ce63a2a0a6c4eb029a0304065835f1a9200cc19987ab1a9e084c20d8ba117fa0f1410e85dd0a860b940ed82bd04da0a843da8bf10f79053606084eb026205340a78cfc83671794193414f8a4e35145548ce90056000c2f2873e829b33f46a781bf026213ac0d982930072352c1af85431aa62fc40a6850f0749053610987890f5a053c0a68ba117fa076c15e829b04da042a149c1311a8906ce6a28ce9036600ac1a941bf826203046a789d50bd606ce6a28d4b19d210141d2417182e605c2060cd4319fa13ac2508077036603040df83b30fc230dc5588d4c837f0ecc3f580e1037e0b1419d8fc4818306cc27584a10181072e51288b0818301dc1d987eb03960a4c06082c5060a3f8a149c0770396192c149830503f50a4e03b80c19fa603040098ede83970ecc3f5803101c206fc1628fe307563f120dfcfdb03963aba0d9c4eb094201dc0d98031037e023c6a441bf88f61eac0188d4f04262ff410e823902e606fc7dd8171002606d42fa8eda837f00c46a484f700ca11ec3d58bfd0062084c10e826d078a076c5d0829305320d7c2a1815f19321ef43d181bf0bea108e0098ee28367128403b81b3076620046a78d4b0b5635220d9c4eb094201dc23d87ab0062108c0d98eb504262e8409c852f1fb60eac7f141b3839606ca211c6af0366351423d87ab00623ad41098bfd043a08e4009817302e206d446683ab1a9106ce018828b0eae11ec3d5878707662004108876709ae07fc0b982390522004c0b881b5119a06cc23a842307563f5a250cd2f09d612842888d450766144c6a685e90e7d144e2888d4507661f8461b451188f61eac0e88d4f17420ab431944a19a5e04c46a580130a21108e0188edb1f8a128425288a91f8607a427e84231f7d144669380c11a89143e2eb825e87570fdc2f887eb1102142423483ab0c6a0602162c3f70589) (ReplayFast.packedGroup 6 0x15c002817f06e20004339847906820b2a000c0cb000a05fc1b880071dbe04e40bf831310aa20042ee82c902a2097423c80d111923acc0a28001014a3f920a8c17f0bae426c0a88a250362022475c812d0002029610a88ad08ea196c11e8171014903be1348189027205fc18980ef04da19cc24840ef831205fc13480ef02733f1c2ed86731f9503be189828b0672215407782a109223aac7de81f9051e25047e08215027103be18982e51d5e03bc7e942e58faa1f841df428f81c20a82134c057000e07bc2208d85095a00146f641c589be07c20c4c00500ad04e6147865a81df0ddc0e240ad800a05fa02bcd4301de015c2e38d4480af03bc0568d4500ae006c6a382811a9209d4164909b1a99015e02b8bc71a91015e674805704ea062202bcd472136353417d8d4900ae0b92056c0ef1a8a02b409c8275027e352209cc01b1a8e34546a983710626042469387e10fd61e4c3d5837f067635446a782bf042a04e46978673001a149c2f98cfd04d23522056cce901de351405683050056004467e430581de351467480ad03130dc40c440ad9a9634546a38305005633f400680ad1a4d0c166a58d471aa60dc4693800d19fa0e6c1748d4885f700bc16441f7a13607da172c3d912521d741ae848f0b460e3a164c3f50592153a0bec17d1f750b261e08600846b141c45640e987b224a43ae835d071e08d416440ad847e129405680e903350b562f48996858b00bc7d6813f8bca0f6409f42a5854a11e2077c5c10e1603ba0c4c0151a4d03be0778d470036352c68a8ce908e6062409185e50be607bc42884ad082633f20c4cd53057a06246a442c184ca021a0e7cead02463aca0daceb102f63a0a0abc0151d0503be67480ef178e0f0c6a440ef81de0af40ab890b19d9055e15e89091a91049675c85dd1d5d03be67481251a862a2c043802b005a33f46978527001a349c11f8487065e0cf4148820d02e603bc23281cf02ad04966a582c11a862a2c68a8473058a33a40bd8d27024a06d4697412599d20f24013812519f90b4607384de8583352c68a847305820af416a82d0858333a468a84730582103c6a441c588e60712171c75720c90b5e0068e8285ab175c27084190be50b4668a8d4b08e6175c4b685f906250b161ce8d48858317943a342bb86520b443bf42b583b638c20e4c5270392160431c42a1867e3eea14dca4500d63b7a14bc4c915720a5c34c421d82fe021a095c5990aea04aa0ccc1991f5507ae1e381ea8313141c0c4406b843a2e5403588d08533111c7184287806a13da138cded00623b1a132c01102fd098e5188dec84ab36840158e30846f11c41bb8298843b09945ca88d111fa2aa20fec9e10f9907e67e186e31f7907d67e48fb902f63b720f8cda3095a38ca020c5c707da06bc14e8b89215a01040cb41d983ea065a0e3c4411db9070e01a8f62836b00b426f41a982862df419486ee827b3f1c7e5813d1c65039e3cf80e71e4105fe267817f1c69067e0f6824b20ea40d429a419b8f261eac53e41999f5a048c7d8412f869604ba0c4c02f1179061e0c381c282e30b0420e4097812e067a081c01b0311035e2f28262819f07347ca40978062025a010c1490041033600780b28087006c0fc80428183384406086e681270f6c04985b90fb242041b684692182334a02ec123011a0cc402e814306521db2049c3db038e024c1de40c1818202cc06b82b5019a040c06783051ebd040e1d380d781823d940598f5101ae040c0cd40e98ffe14d206bc35f018202cc7b280d70726010a06bcf6307ee00cc2068f6c8183110c06080cf80ca03da060c01b1ec202cc06084551ebe3d8c01983fa81833d7c06b80b301ee19cc05080cf0f52030478240d78aa23d7a067c01b04e2010a066c0b31ea103061d9826c817717740ed40b3804226e2053c50701f50086010827680f3006c7194021818202cc03c82570236008424b8463052e1a5a010c1f1018202cc01080790576100406b4079818202cc010801303e201e40fe8645014e0a840ed8ede814f008403c80b30c8a07c405380bb09563f6401983f700ca0a6c7e140bb814e008403c80b30c8a07c42b680d6814f03040108079016619140fe8009057901e61b08079004207c405980a700ee02ec24b84ab08ce13f47ec82010cfd02ee018840100ca0fec7dd40a780f200840f880c10166288405384970956118c2338f291fde11a427e83cf035211ec42a8291041208343368feb0cb61ae40f740a7818201e420b8031014d01e6059802103e20ab403b836100620ab403c84ab1fb201940478fc280f3100415680d68043004c03c8ee300f207c405980c1017607f40668a17019e125c23384fd1dbe00cc01040cd8a4e119c0098ee3092e06e43ef8456817702cc0f880790176033403b40cf83b206e2066c4230062004c27b8ede817701e40098ee300f202cc00982ad1d8e095477440a7883e08e4103820b030a0834159821d05f605c203cc09d03e2030405980cd0012029c03c849701760d14067807703fa03a423c84fd10fe3522067c079092e046c1068009006208740f48173086606d42fa8d5e8177033405380cf017501e612b820b08ce01e452040cf818202cc08d825703fa028c14382e303e208dc01980cf03323efa067c0c10236095c0fe80a3050e0b8c0678448846f3eec0ccc33b046d)) (q (ReplayFast.packedGroup 6 0xd7c002825502a102d63628862816317cc6a280ad8bca01fa053c0071dc9029601480a50107170400e806b11a20a740d785e50022020a052c019011628a47ef8eb1005202947e4805d0bca3ef434e83c117c638dc2728086814b00640458a29005204fc28f8fbd06ee0e0a04bcd15000e3a0a045c2d5005102162e3812301d1020e1c68a4e80ff00fc26a843e80a7171c1ec814306ba1ebc086404b8bca265a014c01f0052014c0b4805300fe012c0148fd71d5e00647e980830bae170414e8273035e05cc2ad864112020ddc0fe408388e61094252827880ff00a4029816900a600a400c8fd300963abc0568473062a41245b340539a9200a600f804b00a60064014851f0739014e00c804b144a3f7c0298da71d623f7c0d78d4b0d3a07bc1e08333170e38da029c01900fe3ac2025c0291f8a007c00c8fbd0a3e15c47dd4029803e0d4402580291f8e09940eb80868097014c005835100a6012c2e382650896354a029c04b005229ac7568fd1014e3f32025c351003200a47e48a25058100a61a8801f0052171c6a4800502fe137c33984788053171c014800502fe137c33981e0805300a40258eb9024a10ec16b839b1ba9012e0258089097e36aa025c5c70052012c01782c9051641d411a86731fd1012e09680a71b5900a66a58019803200a402582ab0a5202c2025c0290366006c025805314d63ee47e380190192368a026c5c10099012e01480490032171c1d78b8b0096149c179846701da03ac26580b505f9012e2e38665044a00a40248019075e2e2c240804b012d014e01480530b8e0ebc24080830a4e21c4233835902760ee2041c0530b8e19941128029009200641d78b8b09020294025c395009602140458082814b014c04bc01f0052025c2e383af040611e4332820d08d2353c28a8d50812f171c3328225075e12040c481ab021a0f8c17a812681170a9c0264085801a171c3328225075e11f4240845d098603b409082a707c606ac086408380360bdc0584053805206cc00c820308f21544029407f878e1a72029cfbf1f7605f427b4049844e41ba014c04900363c7c02480290b8e199410683af08d2006400d8da300a63ab2024c083003200a403f828101ce012479084f71e49020e01485c700fe012430b80a480ff00a409f80491e420e7c00c82d080eb04ac39d4049805232e4024405593923752024c029027e00a42e38665041a0ebc2348019009236b40298eb880930064073805500923aba02ac01901ce00a42e38665041a0ebc234805312ca021a029c2e3084d01262ee84de8053006400d802900923c7c0298f1c80930064014801f003601246d18ead1f723f3402a89d90eae13e4038c0051c650126024801900a600a202ac5c10979014e0028377012e0b82024c0190052368409c8eab084e00143ab8e310092125c0f482031f7d013608f81ab0105012607a846308ce11a427e809b043213c2014c01f00321704332820d1a8a00a4697802d19d100a614587571a2a34bc6a789d919d100660af80490032171c1d783eb0cca11f41138225008206c444d82a701e2148414480fd0241006600f8049009a006c00c80070052040c29385c1053a09cc0b9818d044e014c0d882a7041608e419e829b14d602242168200809b0aac89185292216178c0e0826f07d10066024801f0036057c00c800d0526013429380bd0b820a7413981af011605cc86283c10c8e04f423c855105ce064a026c46708be02d408380ea8033012400d815f003201ac14e817300aa01345358edd07123f3a026c01b00d60af4026405584e6089c14e827d035e006c03585c1031219cc0cd8185020a047c290822f07ce01fc835842100e101362a88d448093012400d80550092057c020c04106a10126024801b00d5012602480070092007c026870b0389014e7dc8fc31db601d47e0404d84e6089c14e818d0316047c00f8cad01c501260248bb7053a06bc13e8053009a047c0f983ee80a7006c0af8019053a06bc1398049176e07240af906b2189013612882a904150126024801f022e071426184b904e606bc19182270392014a024c04d02be012400d8bb7153232b4042404d80922a6400d815f009a082c10482530189013654c815f009a0c840cb829c818b089c042c1f1003101361598227057500a600f8007000a0edc22f801b153203140c481a5009a082411381b1023e054c0428051025200a2026c2a30aa6047c042804c8313094c0c4412982520e1a0e4cba5055d0716081801b04b6045a081c46504de040a082c05300a2041403f811e830b082c0c285530649066e006801f08ca117c1378a390ab2040c184805281c7045c00d831f01c6096c129819b096e0712071c31f08ca09bc27481c9020501c6071807083e3069424e811e8393094c0cd81c58d5a028a09ac253098204d20d8c11f034a020a0cdc2530e022de20c4c2a7041505c623b865a800317040004151838a07ba000c001028b002c02b40ef9b460a1478f40d18a161552000ca8b0002015c06880ef09bd04e640e8da081df001404b40d180ae00140f881ee814b426c7924001800204fc05240cb89ca38da052c0570002001c13485d7014a0ab42938247000a07241ee82d3063a043c28040a5800e175c0fa8005014a0c4c084819b1db63a0c4af8ee0814b0954131827f02f61392000c0ef04d2) (ReplayFast.packedGroup 6 0x3e4c0028e2500ca3e442eb80d30782091c1be8f1481a7048c7c980651f22034c37a8b9481a7048c7c980051c4a01947c880370935023e0648f95011e3e5c21580651f2203441ce408f9f2a10ac06480651f22006c7c9838b14021c2c04780c0819334f47cc8a2d0bb63e540648f9102320a040a640c99f32176c7ca8a2d01920ab47cb40d188e203847cd40c988a60d147cc8a2d12820014712800b1f260ffc31140c78002068406086af002202c2062c001058d030e0d0805a817b0a5410781fe817309147e740b180023d840d08fd0806700cc7ca40ad877a23bc1dd40a589060e64304408d818e0174187822d0119022e0bc81e28053016c040802880a30ed46a2402980a2016c0d08001011600a47e38fc90c8a0b742018239070900a603280a50bd200a43a38fbc805319140178447005102960328fd3005e3eea045c05101163f1c7e4864501dd022e028805b00ca022c05285e90e8d02960178fd281173eec7de86450272021a044c0051c7d014602d80510103235c82d801c80a3016c040806500a202247e44051800a022c719817900660142045c02f056902060328d4b02f202043108fb8810300bc6a24069800a030202dc00100af067406040518b4e1722017c17912ba09b200ec17906020e12000c001079a007200cc29f01a100060008eaf00a200bc000801901b2055a028c01d0b8a19cc000805102be007401780e1008211e47568eab06ee120c34383f71bc1014600c815f005e0a7413981af000a003486281f300a20f0402b80190002057c00e802f01c2010423c80d91d0a18247434057800200742e2861701b2053a00cc00100323aa2000c06900ae016c00080d905d501a6052805b80320004005835f00d200cc02b80151a86036402d40698002005400e8057053a03840b98069072206ea034c01901b9015e000800b0115000602b8fc700020074034805702be0384020864b1f763f4c1bb8473054a0e0a034c001035e02b403480571fb202b400081af04e6057c00e85c50ce6020405884c9057e2ae40698239052e02e42bc830b0e1102c600080ad00ae036476f40ad80ae029600c8fac80af00740708056810317142f186e904e60a740d780810c1a08ac0ec40818b8a178c374829d035e1b4c306818b0c9101f60028e2e80af01f402b8a6b03de0ccc719407d80fa015c535800d003a17140e3405780fa00040408057015a150c05285dd0112102c28385dd003a17147188c7d099a0fdc1f886110762127c24c829d035e11a423787e30fce05cc069903520521b0411e823b0e5e058c14a8379036e1f1a056c057010202942ee840b017638c2052ce3f04663f12040c005010102262058fbc810301f400080810112036413d40899aa633f41cd8d4a810301f404082bd03b633f2040c00d003a171415e84411a4d01f6044807d00321224205407d80323ea402bc00102be0102000c0570112006400080191f5a0064000801d01c201f400c8d9f078e1224304407d80fa020400c80011f59020600c80010102022600c8faa810300742e2808105f6022400c80011f610226558801c810300640008d9e80d300742e2806880af0064000401d803a020c00c8145003a006402b80811d51015e00e801900ae0206041800080af0074041801d087200641018fb3003a121402b8faf010211d40568fa880af00646cf805701ae3ea423b803f03de17941e084b3048e3c6a040cd9f1f5e3eac16282e880fb00647d44027a10211f41a5833507b60ae466980810ff50076017827300320a74141823105b200747eb8eaf014a3eec23b85c11516022200ec0a500fa147c00e8eab073a3ac200ec0a500fa147c00c802f00721704139829d035e0834141823105b6009c2eb85dd0c260f04058801d073a3f7a00ec34f0faa1d6c04d87d11042196c00e8100816300bc139829d050606bc2e08027014a02c41b782a101a601a411c84511f85009e01780a500fa0064139829d050608c416c851f004e02260d780c2804f00bc052807d003209cc14e828304620b641678fbd1f8203ec2cf802680fb02c4017807d0b820a7406c81731d0600346ea81470ce63aca03ec5c100fa006c052802f00720064139829d035e0834141823105b602f42eb85dd0c260f0406280c90e160222064c477069e1f543e8875b1042026c0b88101006a172c1898e32818b0dbc84d82a0817b01f400d80bd1c76076c7e640bd805e09cc00c829d050608c416c81af00fa029405e847701870cb401f40bd80360ad47dc407d805e00640af8273053a06bc884828304620b6403e90c48163029400c8ea91f663ea423b80b1073a3eba058c0191f663aa40528fa908ee006c7d580b11c5e0fdc31140b1803200bc139829d035e0a0c11882d900fa350a052c15f005e01060208025853a06bc1f6802503b901060d78585008100be052801900023eb46cf802f0b8207da052c01900023eb46cf802f00ae113c00584df1f55022e00c805680d7368c0168f1e80331c2c00c40299e3a102471840279f823aac4a88f1c803b00d40ef4019803e00a400c801d003200a403588d1053a2e540088a50803300a400c808b014a04fc28f85e5016202f401380b58016299a013c07f1b423ee405a80271c6102f605280290032022c09f851f0bca02c405e8353037e0014061802b062625b205ec5e500fe))) (q (q (ReplayFast.packedGroup 6 0x60e1b380fa82ff06840a38fda829f053c03b4027804e15da099c0011f29011602286a4823f04cc08f4107892e140c08341739a9e0cec6a240cb853e04aa001c0fb0196000a0b7c625014500b60168d94822f00047c940fd842203f2069c211023d031e2398116818b003c13b40a5814a0314052835f02dd029606980a5018e3e4a052c0d31972030c7c880c301a61d2405241719c4a00de01b806e814b3e540b8816f014a02d20b8ccb91f2105be26e80d31f2505960b28f9482d329d403741598356060c0ac4167894a045207fc4ab01fd05960a88e2482c7006c7d5416184c23eb207ec0fd03fd055e07d8589055a3e52074c28101d103d600880f4807b11cc04d401d807a0072040c03d0101029601e80a4803300f400c407f807a01fa0aac03d0aad054e01e8924812700f40494151807a0f920a7c03d0395053601e8354828f00f40ed4145807a11820a1c03d0b21050601e8492827f00f422d4063807a018a09ec03d070904ee01e8382804700f40114139807a145209bc03d09e903fe01e80fe826300f42b9412f807a235a01fc03d007d04b601e858a825700f42434129807a1a9a093c03d0811049601e861e824700f43a2411f807a0cba08cc03d07f9045e01e843e822b00f42124113807a092a084c03d0409041e01e862a80bb00f41a14059807a13fa027c5e503a201740e885e507b20cd409b830f00b204840d4804e804f16fc013813081d3035c0e885bf003603a2082c01b1f25040e01e83a2820300f40cf40fd807a0c6a07dc03d04bd03d6712802b00dd00b6016806e810f00f4067808681df00f426f40ed807a0cf2075c03d0325039e4998e2e81c700f40b340db807a271206cc03d0d8d035601e841a805300f401440a1844e08a432b80a1041503268618187049e0d2205ac03d0e3d02ce01e821c816300940bf40a7807a07b2051c03d0441022e01e84b080f300f40f7402f807a1d1a00fc03d005e389400080c1003e37540458e3a805f00bc03c80b30b1e007c2e38665044e02c4053865704ae028c38081828163002401e80b3005e171c33283af08d2083400f8e3b044220645e78d0a805f00bc712801f1c7602c400480b506ee00f41c1847719e902d60178e2500123402058c02f1c4a006c0048d02805f006c0178e32803f006c719833b003e02cc712802f800203040178e30815b007c059405d80ba0f6452d8059088a02b2050c15505fe060c219409f807a0e0203dc03d0df501e603d8078811f00f42af407b813e38e404780b30162028401e83f50b8e07bc1a387df0fd2125c1b2910b06e60d641e0807b075902c604f80b1007a02841fa8347092e442c24182871c0902c60488e54814f046c219801f02aa195a050c2ad1c69027e048808f0166426c2e38e30811f00f4043808f055a28047134091807a1542047c00103420302037c03d010d01b60588f9280633cac0188e3e80cf0524066404f87b211f406a40478956079a021c00100d900f604780c3011e000402780670036010c23c80a1007a29aa021c0670036013c04780010bae010c1938091008e03047b08f05098e036c1364047809e010c2eb8067011e02442dd8617064e006c000803d022a2ac44d8806f0e4204246d18031098e011a037c39302f21e1c3c9872b02ca08341098239040e066201ec1790bae0ddc13681e50f121cd441a814b00de174c592803c8123175c071801b14ce000416f802f090a1e7410980910975010e033801b009e023c00085d700860b7c53384b506ee05e457884a90606084c01784848087185c033801b009e02ac0478001008634ec0538d468087019c02780ab011e00040218007013e185c1c9801b016a3b740cc879d079a3f3205ac617014f0ddc0bc85d70e7e1ce43c48735106a1cac0a5806f02ca17442e9826b007a0b0c0ea82ed0862429a04fc01b01823d847b58ecf178612ac26240438726019c027808f0002057c2eb83270086029c003809e814f00040af83930086006c01786171f9e04540bc816100d600c42638e32813f006c0178edc80cf013c0478067144a3f8c75885d90b5e00047b28345079a3f7c28f821f0ac5019e027808f0002019c04f82df0182032474f409f80ce013c04f80b5014e03642eb847310a20fcc2fe80e702462ac47e640a781ce2ac405340e78bae038e57884a881b33ad455880d8816b17cc5588d4e813f019c027808f013e17cc0918d47016a013a04fc09f016b175c11b409f813e02d206cceb30bb23ae204fc123068a175c1d2800703ea0d9c7d54067809e023c15e8067001629aa033c0010142019c757847302f20ddc2b1834d042224842444073894620f2033c4370249013e027806708f1013e027808f02823f141a98fbd00023d7c7558ab11f82147c0bc821f0dc205bc35b8586809f013c23c85f301ae0d4a027c04f00cf0194150404f8036023c06c804f1a8a16fc0e880e8809f035c0d98eab1e3a027c2638b9507c22aa4003804f1c620fcc76d80730632044c0338338813f00047af8f1d1b4204e42139053089a027c7d440e1800e001409740d99aa6035c7e2408f811e033404780e105f2170451080d881c317045e380d981b2023a06ec2030199036600482bd01a71c2c06640c98bae21ba047c0c91a7a023c0698f9702463e4c0028e250bae001c76a884f000618b401b40d38246) (ReplayFast.packedGroup 6 0xf44018401f8bca0114024401980263e5c0138019006a3c5400f8d9501be3a9a00fc4fb08d23a9c108848a8033007c7c780271f223c54285811302523e6c2de8018804f3e7c013802b1f2a17ac7c880d100fd009e0158f951e2a009c0164035803e3e3a015c1490726053a00fc149003e3e5401a8043005601da021c035003e3e540248f91014a014c7534035803e3e54024806f039a00d478a84fb014a11a4027401f8bca007c024804d1d4d007e00f80490062008e08980a720ea40d40ca401f803e03d40248d951d4e1794013804c803f007c0248f950086008c07a8049051641d46ca8ea109f5007e7ca80491f22007c02180c680a711cc027c5711f3d013601f8f9080873e540a485090a0e010c03b404980263e5a022c03f1d4d010e0528f9e804b003c012403f822641d42398999007d00c66a38031008601c40af8fab00023d840bc806d044604f47e580071dba00a405c40438002010c7b0403180123e4a015c0d91f21008e0088a008043007c000801b1d3e068475c8d150a0e001418881551ba9007e755801b00423a9c066801f0bf6008c75c82671aee06bc2e0818f1a29008e00f8eb50d9621a475b820d027100860098021005603342e38eaf1d62008c749402b8056023c757402b9e2a000403b40219d5e3aac06c8e9280373ac4009c0130122006a00fc00f0159006e00f801b1f22002400f801b004200ac06e8f908057024400940218042007c6a24021802600ac01080450062017c0898d531a9a354442e86f306ee04ec88a86828063006c69e80cd005601140648d4e803f004c02f833b003e00c403280f7009e0d440248009009a3fb47f28fd7023a3c9a026c02b0b7e00c4022801f0026019407b83af08d2199410681391aa100c600d8d3d005616fc00d801f1ea20ebc23e848108d21994113820d01ca0cec7cd804d072a048409c81351f39007e033801f0043006c69e401f81ae001400d80130056008405d801e803700ac051905b003a016a009c02b0036004c6a38005003e049c78f81b301aa3f1a009c01b00a6004c0d98fc680270414066803100560414022805f0192020c1a8801280a70414018802b008a017c1c98061019213641a880530027004c02e4061819a0412018c01b02d200c202ec05f0389014e15390ae809300ac02485c10492003c00983f9021e222c0ac404584ae046c05080cc806300c40d981908063006c035806e8057006c0158031022e00ac018816300363e4c7b0801b008705e41d4816e80630214015c02b00860112015c0450056014c0c2803102660034000808a80a701840608001010601840b8404b800e350a015c02b008b01140488fa88057011402f803100560244025852f02322ac47e0404b83663eec0a3800d1c610116025804501ae16fc03d8fad029a01f2025c04500f6058a022c0450036351a022cd43009601141a2805f19fa05446a485e507b2091c044404b80c2350a022c087001e021c05480cd0b7e017402983af090211f419d807502420f8c0d183730ce6017c08681ad034e09340228497009602c4183405d8012021a029c05f0676021c05480cd0b7e02bc029805d001e053413b40af8026021a054c087010b010c0b14053810a014a043c0e900b6061402f8351010d017602e8d5480bf178c4cb80a9014a0ab402f8076815303340d080a502ae0ab403b405f838601ba015c031001a02a400080f7005600c402f80071a99017e0558031013a114c02f81bd07fe01e407d810901c603ac0a287df0f5a216c120823d047605d438a81b906ca054c1ba856b095e20343fa8b91110e02f4178405f80be00c2054c043114e00c2015c061005502260b98d2f0c660462015c07b19fa01ec0448d4501de0544093802b1a9234bc1a58ce88113010c070804302c901ee003803080c300340184043802600c60188043019a02240078277004a020c030818101223eea030c03100860334044800f04ee0094041837703f601ea02ec0a90062010c0668089016e090c255806102860834195815b02da05ac07d814100ba1d943788291015e044418640b783a600c2030c0310086002400780a91aa203342e284ab048601bc05390350ebe0bbc057806101fe38ea022c0450d2d022604480b7006200ac06240b792d200c2044c07b0087006c2738031815202dc11f80310086006c06140438002110a018c0b701de02dc04480a90062149c11f812b02260a443b080f113ae119a018c0b7011202a4018804301a6001406540d38002036c7b640cb808608fc0698eb9019634ba018c0b70112010c054823f0002030401880cb023d036e00080cb1e0902de04480b71b2a03ec12c81b31e2902de69e80050112036c05b40e181d23e4205bc0c1055a3a9c07e842f016e3c5206dc0830113022400d8f93003600047b087250151030e0698eac8113022469e80051c4a02ee0a38f94811302a4000805b0186061c044805b047e034c05d40899aa605fc04440bb81760152054cd2700363b7407c81891dbe3b8c0c585e91d9e038476d80db0152001413840e181c20014138806e81f3006c76e818b019a3b540618ee90212216c1468ded0a5a03e4158872302a63b9c11c84970a05062e00080091da9062606a828d1bd9061e7b18edf019a11ac7ca418580b63d42054c0a7206a2bfc123852707e60f041b480a9007d)) (q (ReplayFast.packedGroup 5 0xa400180050b8e015a002c005002a002c000800d1c49002e005803102020d82002c0150002002c018800f0009005600180568017000c35a800b002e00043b1400b802e000404a800a801b010401b400b806601ba002c00d02023b52001c01b005a000c00a8005001605240668019034233a46a481eb1aa5005600d8003003e005401885e5005d00560088015000a002c674805919f90056002801b1a89001603780050036000c00e801f000a00740018015004e3aa200ec01b0006002c0be802102c1001600d8003001601bc002817d01f61d6c16684370422369404f803b00790016002806f00060524066801b0032002c12a817b000e098a00dc01d000a01bc00d8d49001609d200ec01b001602ca00dc01b0292033400c81a10119006e01880230007004c0058003002618ea005c01300160dec009800b0292033400c801b01f61e24015801d1f5d002e0a480cd003205e4005812f02de416c40b821b042e052c0a480cd003203ac0ea80ed05da00e405585d10215002e00580310292033400c81a11d7205e402a839b04463abc7598063012d002e0a480cd003206841af801100163ae46ea817900f2088c0e783331d5d002e00580110292033400c8015022605e483a813700de024c0734015829203340c18018801700b400a803f01f61d6c01a800b08e6048c1e080430096084404f80f30135010e0a480cd0032044c83a8cc108e6048c29d8103086a04542b084db01f61d6c0558c3f1db21f1409b82110e9605dc05f8098807f00540a480cd0102006201ac097001700d40058149019a006401f81830292033400c809d00263abc0da8ea8807f002c00a8125062100d6755800b801600b600a8029803e01bc7dd84470999002e00a847302ce00c40a480cd003200ac00581831a85005600a80130292033400c81a11fc6042442d8d4b000a002c0038e3700623b84758802b1f5e00a47ee82b106d61c8c1ff8239020d00ae0a480cd101e006200ac0130292033400c80151fc2352c00980050016001c71b8031008e3b8200ac149019a00640d080151f8a3fbc0a480cd0032044c83a81a11d7211cc039911d08fe00c200ac02b002a3adc2398d510016001c01881671dcd00560899075005a11cc039911d0062005415b402d8292033400c80fb1a2a00140038dd508da3a0a015cd450532007c7dd839b001600c2010c345005611cc010802d1dbe059c0ae402d802a11cc096803080430d1421b80208057008475740278bca00fa00fc3170bca04fc028401980de01240899075003202947cf801f1f2a033c283857108d23a9c27d8cc11f21007e02480790032029400f8f91011a) (q (ReplayFast.packedGroup 2 0x1c0988ed4801b005c002800d00020044712800f006602d2007c00d0002003c0418d94801f003400080f4801b000c35a400b8026352c00980031eca00043b84005802600140068da700f2002c0188013000a000c7b280011f2e101c0078e36801b004c00280031eca00047cb80251f79002e0098363000b) (ReplayFast.packedGroup 1 0xc000800b000a040c68a4003801a00c41bb80048003000c0348001001a00c400580050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31123 : (runProg 6 (evenMask 217) (s31123,get4 s31123 0) p31123).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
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
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 54] [63] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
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
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h4 h9 h21 h50 h51 h52 h57 h67 h74 h85 h115 h118 h121
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s31123 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3706,Z7753,(R u1 Z13 1)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5070,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z1997,(R Z6024 u4 4),Z1997,Z1997⟩,⟨(R u118 Z2776 118),Z7068,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z383,Z3881,Z383,Z383⟩,⟨(R u96 Z1446 96),Z5260,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2167,(R (R Z6457 u21 21) u85 85),Z2167,Z2167⟩,⟨Z3018,(R Z7173 u74 74),Z3018,Z3018⟩⟩,⟨⟨Z695,Z4457,Z695,Z695⟩,⟨(R u96 Z1603 96),Z5547,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2304,(R Z6738 u4 4),Z2304,Z2304⟩,⟨Z3255,Z7397,Z3255,Z3255⟩⟩,⟨⟨(R u52 Z1004 52),Z4799,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨Z1848,Z5751,Z1848,Z1848⟩,⟨(R u112 Z2434 112),(R Z6914 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3488,Z7543,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3764,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨Z1330,Z5120,Z1330,Z1330⟩,⟨Z2024,Z6139,Z2024,Z2024⟩,⟨Z2797,Z7093,Z2797,Z2797⟩⟩,⟨⟨Z519,Z4093,Z519,Z519⟩,⟨(R Z1490 u21 21),Z5298,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2202,(R (R Z6484 u21 21) u85 85),Z2202,Z2202⟩,⟨(R u52 Z3067 52),(R Z7205 u74 74),(R u52 Z3067 52),(R u52 Z3067 52)⟩⟩,⟨⟨Z742,Z4577,Z742,Z742⟩,⟨(R u96 Z1645 96),Z5590,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2334,(R (R Z6761 u4 4) u74 74),Z2334,Z2334⟩,⟨Z3318,(R (R Z7426 u21 21) u85 85),Z3318,Z3318⟩⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z4870,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z1885,Z5788,Z1885,Z1885⟩,⟨(R u112 Z2477 112),(R (R Z6972 u21 21) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3534,Z7578,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z262,Z3825,Z262,Z262⟩,⟨Z1375,Z5167,Z1375,Z1375⟩,⟨(R u112 Z2058 112),(R (R Z6248 u21 21) u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2840,Z7118,Z2840,Z2840⟩⟩,⟨⟨(R Z591 u4 4),Z4221,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u32 Z1523 32),Z5357,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2227,Z6576,Z2227,Z2227⟩,⟨(R Z3130 u57 57),(R Z7265 u74 74),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4717,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5635,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2359 48),(R Z6815 u4 4),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3361,Z7460,Z3361,Z3361⟩⟩,⟨⟨(R Z1172 u21 21),Z4924,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1924,Z5859,Z1924,Z1924⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7007,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3616,(R (R Z7649 u21 21) u85 85),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z315,Z3857,Z315,Z315⟩,⟨Z1408,Z5224,Z1408,Z1408⟩,⟨(R (R Z2131 u73 73) u97 97),Z6400,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2985,Z7141,Z2985,Z2985⟩⟩,⟨⟨(R Z644 u9 9),Z4339,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1561 96),Z5405,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2254 48),(R (R Z6714 u4 4) u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3180 u54 54),(R (R Z7336 u21 21) u85 85),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z941,Z4756,Z941,Z941⟩,⟨Z1770,Z5707,Z1770,Z1770⟩,⟨(R u48 Z2402 48),(R Z6860 u4 4),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3427,(R (R Z7503 u21 21) u85 85),Z3427,Z3427⟩⟩,⟨⟨(R u32 Z1218 32),Z5007,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u118 Z1960 118),(R Z5960 u4 4),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z7049 u74 74),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,⟨Z3651,(R (R Z7671 u21 21) u85 85),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3719,Z7773,(R u67 (R u65 Z117 65) 67)⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5083,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨Z2007,(R (R Z6054 u21 21) u85 85),Z2007,Z2007⟩,⟨(R u118 Z2780 118),Z7074,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z404,Z3886,Z404,Z404⟩,⟨(R u96 Z1456 96),Z5265,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2179,(R (R Z6461 u21 21) u85 85),Z2179,Z2179⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7181 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z718 u74 74),Z4489,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1607 96),Z5558,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2313,(R Z6745 u4 4),Z2313,Z2313⟩,⟨Z3261,Z7403,Z3261,Z3261⟩⟩,⟨⟨Z1023,Z4807,Z1023,Z1023⟩,⟨Z1866,Z5768,Z1866,Z1866⟩,⟨(R u48 Z2457 48),Z6923,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3496,Z7563,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3771,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1342,Z5138,Z1342,Z1342⟩,⟨Z2028,(R Z6176 u74 74),Z2028,Z2028⟩,⟨(R Z2810 u51 51),Z7103,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4123,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1505,Z5306,Z1505,Z1505⟩,⟨Z2208,(R (R Z6491 u21 21) u85 85),Z2208,Z2208⟩,⟨Z3101,(R (R (R Z7227 u21 21) u74 74) u85 85),Z3101,Z3101⟩⟩,⟨⟨Z772,Z4633,Z772,Z772⟩,⟨(R u96 Z1649 96),Z5599,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2340,(R Z6769 u4 4),Z2340,Z2340⟩,⟨Z3322,(R (R Z7432 u21 21) u85 85),Z3322,Z3322⟩⟩,⟨⟨(R u118 Z1137 118),Z4880,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1892,Z5815,Z1892,Z1892⟩,⟨(R u112 Z2481 112),(R (R Z6978 u21 21) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3559,(R (R Z7633 u21 21) u85 85),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z288,Z3831,Z288,Z288⟩,⟨Z1388,Z5184,Z1388,Z1388⟩,⟨(R u112 Z2067 112),Z6288,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2891 u116 116),Z7125,(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨(R Z617 u74 74),Z4235,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1533 32),Z5372,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2231,Z6602,Z2231,Z2231⟩,⟨Z3145,Z7297,Z3145,Z3145⟩⟩,⟨⟨Z883,Z4733,Z883,Z883⟩,⟨(R Z1734 u2 2),Z5644,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u48 Z2363 48),(R (R (R Z6821 u4 4) u21 21) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3393,Z7485,Z3393,Z3393⟩⟩,⟨⟨(R Z1195 u85 85),Z4939,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1937,Z5867,Z1937,Z1937⟩,⟨(R u52 Z2645 52),Z7020,(R u52 Z2645 52),(R u52 Z2645 52)⟩,⟨Z3620,(R (R Z7653 u21 21) u85 85),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3866,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1412,Z5234,Z1412,Z1412⟩,⟨Z2136,(R (R Z6404 u21 21) u85 85),Z2136,Z2136⟩,⟨Z2989,Z7145,Z2989,Z2989⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4381,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1575 32),Z5414,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2269 112),(R (R (R Z6719 u4 4) u21 21) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u118 Z3189 118),(R (R Z7342 u21 21) u85 85),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z967,Z4761,Z967,Z967⟩,⟨(R (R Z1791 u3 3) u51 51),Z5720,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u48 Z2406 48),Z6891,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3433,(R (R Z7509 u21 21) u85 85),Z3433,Z3433⟩⟩,⟨⟨(R u96 Z1235 96),Z5058,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u118 Z1967 118),(R Z5976 u4 4),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u113 Z2719 113),Z7054,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3668,(R (R Z7684 u21 21) u85 85),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3735,Z7801,(R u67 (R u65 Z127 65) 67)⟩,⟨Z1315,Z5097,Z1315,Z1315⟩,⟨Z2015,Z6098,Z2015,Z2015⟩,⟨(R u118 Z2784 118),(R (R Z7083 u21 21) u85 85),(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨Z475,Z3995,Z475,Z475⟩,⟨Z1466,Z5277,Z1466,Z1466⟩,⟨(R Z2186 u74 74),(R (R Z6465 u21 21) u85 85),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3044,(R Z7188 u74 74),Z3044,Z3044⟩⟩,⟨⟨Z724,Z4523,Z724,Z724⟩,⟨(R u32 Z1628 32),Z5563,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2319,(R (R Z6750 u4 4) u74 74),Z2319,Z2319⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7409,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z1037 u116 116),Z4818,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z1870 u116 116),Z5774,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u48 Z2466 48),(R (R Z6934 u21 21) u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3503,(R (R Z7568 u21 21) u85 85),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3794,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R Z1356 u74 74),Z5143,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u48 Z2038 48),(R Z6198 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2823,(R (R Z7108 u21 21) u85 85),Z2823,Z2823⟩⟩,⟨⟨Z548,Z4197,Z548,Z548⟩,⟨Z1515,Z5330,Z1515,Z1515⟩,⟨Z2214,Z6524,Z2214,Z2214⟩,⟨Z3107,(R (R (R Z7231 u21 21) u74 74) u85 85),Z3107,Z3107⟩⟩,⟨⟨Z777,Z4657,Z777,Z777⟩,⟨(R u96 Z1653 96),Z5603,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2344,(R Z6782 u4 4),Z2344,Z2344⟩,⟨Z3326,Z7437,Z3326,Z3326⟩⟩,⟨⟨(R u118 Z1141 118),Z4910,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1897,Z5832,Z1897,Z1897⟩,⟨(R u112 Z2485 112),Z6984,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3566,(R (R Z7639 u21 21) u85 85),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3847,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1398,Z5195,Z1398,Z1398⟩,⟨(R u112 Z2076 112),(R (R Z6304 u21 21) u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2962,Z7129,Z2962,Z2962⟩⟩,⟨⟨Z628,Z4245,Z628,Z628⟩,⟨(R u96 Z1547 96),Z5379,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2239,Z6622,Z2239,Z2239⟩,⟨(R Z3152 u121 121),Z7312,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z920,Z4742,Z920,Z920⟩,⟨Z1749,Z5658,Z1749,Z1749⟩,⟨(R u112 Z2377 112),(R (R (R Z6827 u4 4) u21 21) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3399,(R (R Z7489 u21 21) u85 85),Z3399,Z3399⟩⟩,⟨⟨Z1199,Z4971,Z1199,Z1199⟩,⟨Z1951,Z5879,Z1951,Z1951⟩,⟨(R u52 (R (R Z2650 u50 50) u51 51) 52),(R Z7039 u74 74),(R u52 (R (R Z2650 u50 50) u51 51) 52),(R u52 (R (R Z2650 u50 50) u51 51) 52)⟩,⟨Z3637,(R (R Z7659 u21 21) u85 85),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z3873,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1424 32),Z5239,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2144,(R (R Z6449 u21 21) u85 85),Z2144,Z2144⟩,⟨(R Z2994 u121 121),Z7151,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4391,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1579 32),Z5453,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2279 112),(R Z6728 u4 4),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3211,Z7362,Z3211,Z3211⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4767,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1812 u97 97) u115 115),Z5733,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u48 Z2410 48),(R Z6901 u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3441,Z7521,Z3441,Z3441⟩⟩,⟨⟨(R u96 Z1242 96),Z5062,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1972,(R (R (R Z5983 u4 4) u21 21) u85 85),Z1972,Z1972⟩,⟨(R u118 Z2768 118),Z7058,(R u118 Z2768 118),(R u118 Z2768 118)⟩,⟨Z3677,Z7693,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z3760,Z7850,(R u67 Z139 67)⟩,⟨Z1322,Z5106,Z1322,Z1322⟩,⟨Z2019,(R (R Z6124 u21 21) u85 85),Z2019,Z2019⟩,⟨Z2789,Z7087,Z2789,Z2789⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4027,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1478,Z5287,Z1478,Z1478⟩,⟨Z2191,(R (R Z6479 u21 21) u85 85),Z2191,Z2191⟩,⟨(R Z3050 u115 115),(R Z7193 u74 74),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z738,Z4551,Z738,Z738⟩,⟨(R u32 Z1638 32),Z5581,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2329,(R (R Z6755 u4 4) u74 74),Z2329,Z2329⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7421,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z1041 u116 116),Z4831,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1875,Z5782,Z1875,Z1875⟩,⟨(R u112 Z2473 112),Z6963,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3528,(R (R Z7574 u21 21) u85 85),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z247,Z3806,Z247,Z247⟩,⟨Z1360,Z5147,Z1360,Z1360⟩,⟨(R u48 Z2045 48),(R Z6230 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2835 u115 115),(R (R Z7114 u21 21) u85 85),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R Z561 u73 73),Z4207,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1519,Z5337,Z1519,Z1519⟩,⟨Z2219,Z6568,Z2219,Z2219⟩,⟨Z3114,(R (R (R Z7237 u21 21) u74 74) u85 85),Z3114,Z3114⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4689,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1657 96),Z5624,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2349 48),(R Z6793 u4 4),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3333,Z7445,Z3333,Z3333⟩⟩,⟨⟨Z1155,Z4919,Z1155,Z1155⟩,⟨(R (R Z1919 u69 69) u97 97),Z5840,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2507 113),Z6994,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3596,(R (R Z7643 u21 21) u85 85),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z308,Z3852,Z308,Z308⟩,⟨Z1402,Z5203,Z1402,Z1402⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z6353 u21 21) u85 85),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7135,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z638,Z4299,Z638,Z638⟩,⟨(R u96 Z1557 96),Z5393,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2243 48),Z6652,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3157 u121 121),(R (R Z7332 u21 21) u85 85),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4752,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R Z1761 u66 66) u97 97),Z5690,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2387 112),(R Z6840 u4 4),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3418,Z7497,Z3418,Z3418⟩⟩,⟨⟨(R u32 Z1209 32),Z4981,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u118 Z1956 118),(R Z5954 u4 4),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u49 Z2692 49),(R Z7043 u74 74),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3644,(R (R Z7665 u21 21) u85 85),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z378 u4 4),Z3877,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u32 Z1432 32),Z5244,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2159,(R (R Z6453 u21 21) u85 85),Z2159,Z2159⟩,⟨Z2999,Z7168,Z2999,Z2999⟩⟩,⟨⟨Z678,Z4411,Z678,Z678⟩,⟨(R u96 Z1599 96),Z5524,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2286 112),(R Z6733 u4 4),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3235,Z7376,Z3235,Z3235⟩⟩,⟨⟨(R u52 Z993 52),Z4778,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R u52 Z1824 52),Z5746,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u112 Z2430 112),(R Z6908 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3452,Z7531,Z3452,Z3452⟩⟩,⟨⟨Z1254,Z5066,Z1254,Z1254⟩,⟨Z1992,(R Z5996 u4 4),Z1992,Z1992⟩,⟨(R u118 Z2772 118),Z7064,(R u118 Z2772 118),(R u118 Z2772 118)⟩,⟨Z3699,Z7732,Z3699,Z3699⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3710,Z7763,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z1281,Z5071,Z1281,Z1281⟩,⟨Z2003,Z6049,Z2003,Z2003⟩,⟨(R u118 Z2777 118),(R (R Z7070 u21 21) u85 85),(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z386,Z3883,Z386,Z386⟩,⟨(R u96 Z1450 96),Z5261,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2168,(R (R Z6458 u21 21) u85 85),Z2168,Z2168⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R (R Z7176 u21 21) u74 74) u85 85),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z697,Z4459,Z697,Z697⟩,⟨(R u96 Z1604 96),Z5548,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2305,(R Z6739 u4 4),Z2305,Z2305⟩,⟨Z3258,Z7398,Z3258,Z3258⟩⟩,⟨⟨Z1016,Z4801,Z1016,Z1016⟩,⟨Z1857,Z5764,Z1857,Z1857⟩,⟨(R u112 Z2435 112),Z6919,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3489,Z7545,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z185,Z3765,Z185,Z185⟩,⟨Z1333,Z5122,Z1333,Z1333⟩,⟨Z2025,Z6140,Z2025,Z2025⟩,⟨Z2801,Z7094,Z2801,Z2801⟩⟩,⟨⟨Z522,Z4097,Z522,Z522⟩,⟨Z1498,Z5303,Z1498,Z1498⟩,⟨Z2203,(R (R Z6488 u21 21) u85 85),Z2203,Z2203⟩,⟨Z3075,(R Z7208 u74 74),Z3075,Z3075⟩⟩,⟨⟨Z749,Z4579,Z749,Z749⟩,⟨(R u96 Z1646 96),Z5592,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2335,(R (R Z6762 u4 4) u74 74),Z2335,Z2335⟩,⟨Z3319,(R (R Z7427 u21 21) u85 85),Z3319,Z3319⟩⟩,⟨⟨(R Z1121 u54 54),Z4873,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1886,Z5795,Z1886,Z1886⟩,⟨(R u112 Z2478 112),(R (R Z6973 u21 21) u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3536,Z7597,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z263,Z3827,Z263,Z263⟩,⟨Z1376,Z5173,Z1376,Z1376⟩,⟨(R u112 Z2061 112),Z6260,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2864 u54 54),Z7119,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R Z613 u74 74),Z4223,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1530 32),Z5362,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2228,Z6586,Z2228,Z2228⟩,⟨(R Z3131 u57 57),(R Z7268 u74 74),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4721,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5640,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2360 48),(R (R (R Z6818 u4 4) u21 21) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3384,Z7467,Z3384,Z3384⟩⟩,⟨⟨Z1181,Z4926,Z1181,Z1181⟩,⟨Z1925,Z5864,Z1925,Z1925⟩,⟨(R u113 Z2556 113),Z7009,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3617,(R (R Z7650 u21 21) u85 85),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z316,Z3859,Z316,Z316⟩,⟨Z1409,Z5227,Z1409,Z1409⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R Z6401 u21 21) u85 85),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z2986,Z7142,Z2986,Z2986⟩⟩,⟨⟨Z648,Z4371,Z648,Z648⟩,⟨Z1570,Z5410,Z1570,Z1570⟩,⟨(R u48 Z2255 48),(R Z6715 u4 4),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3181,(R (R Z7339 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4757,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R Z1787 u3 3),Z5712,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u48 Z2403 48),(R Z6861 u4 4),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3428,(R (R Z7504 u21 21) u85 85),Z3428,Z3428⟩⟩,⟨⟨(R u32 Z1221 32),Z5023,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u118 Z1962 118),(R (R Z5962 u4 4) u74 74),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z7050 u74 74),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,⟨Z3663,(R (R Z7672 u21 21) u85 85),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3722,Z7774,(R u67 (R u65 Z118 65) 67)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5091,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨Z2009,(R (R Z6056 u21 21) u85 85),Z2009,Z2009⟩,⟨(R u118 Z2781 118),Z7078,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨Z405,Z3981,Z405,Z405⟩,⟨(R u96 Z1457 96),Z5266,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2183,(R (R Z6462 u21 21) u85 85),Z2183,Z2183⟩,⟨Z3031,(R Z7184 u74 74),Z3031,Z3031⟩⟩,⟨⟨(R Z720 u74 74),Z4501,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1608 96),Z5560,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2314,(R Z6746 u4 4),Z2314,Z2314⟩,⟨Z3262,Z7404,Z3262,Z3262⟩⟩,⟨⟨Z1027,Z4810,Z1027,Z1027⟩,⟨(R Z1867 u116 116),Z5770,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u48 Z2458 48),Z6925,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3498,Z7565,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3773,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1348,Z5139,Z1348,Z1348⟩,⟨Z2029,(R (R (R Z6185 u21 21) u74 74) u85 85),Z2029,Z2029⟩,⟨(R Z2813 u51 51),Z7104,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨(R Z535 u9 9),Z4159,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨Z1511,Z5309,Z1511,Z1511⟩,⟨Z2209,(R (R Z6492 u21 21) u85 85),Z2209,Z2209⟩,⟨(R Z3103 u116 116),(R (R (R Z7228 u21 21) u74 74) u85 85),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z773,Z4639,Z773,Z773⟩,⟨(R u96 Z1650 96),Z5600,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2341,(R Z6777 u4 4),Z2341,Z2341⟩,⟨Z3323,(R (R Z7433 u21 21) u85 85),Z3323,Z3323⟩⟩,⟨⟨Z1138,Z4900,Z1138,Z1138⟩,⟨Z1893,Z5816,Z1893,Z1893⟩,⟨(R u112 Z2482 112),(R (R Z6979 u21 21) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3560,(R (R Z7634 u21 21) u85 85),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z289,Z3832,Z289,Z289⟩,⟨Z1390,Z5185,Z1390,Z1390⟩,⟨(R u112 Z2071 112),Z6290,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2946,Z7126,Z2946,Z2946⟩⟩,⟨⟨Z618,Z4239,Z618,Z618⟩,⟨(R u32 Z1534 32),Z5374,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2236,Z6614,Z2236,Z2236⟩,⟨Z3146,Z7300,Z3146,Z3146⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4734,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R (R Z1735 u2 2) u50 50),Z5645,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u48 Z2364 48),(R (R (R Z6822 u4 4) u21 21) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3394,Z7486,Z3394,Z3394⟩⟩,⟨⟨(R Z1196 u85 85),Z4940,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1942,Z5870,Z1942,Z1942⟩,⟨(R u52 Z2646 52),Z7032,(R u52 Z2646 52),(R u52 Z2646 52)⟩,⟨Z3632,(R (R Z7656 u21 21) u85 85),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u67 Z333 67),Z3868,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u32 Z1414 32),Z5235,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2138,Z6418,Z2138,Z2138⟩,⟨Z2991,Z7148,Z2991,Z2991⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4383,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1576 32),Z5416,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2273 112),(R Z6720 u4 4),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u118 Z3192 118),Z7345,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R u67 Z968 67),Z4762,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z1796,Z5724,Z1796,Z1796⟩,⟨(R u48 Z2407 48),Z6892,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3434,(R (R Z7510 u21 21) u85 85),Z3434,Z3434⟩⟩,⟨⟨(R u96 Z1236 96),Z5059,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1968,(R Z5980 u4 4),Z1968,Z1968⟩,⟨(R u113 Z2724 113),Z7055,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3670,(R (R Z7685 u21 21) u85 85),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3756,Z7812,(R u67 (R u65 Z128 65) 67)⟩,⟨Z1316,Z5100,Z1316,Z1316⟩,⟨Z2016,(R (R Z6121 u21 21) u85 85),Z2016,Z2016⟩,⟨(R u118 Z2785 118),Z7084,(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨Z478,Z4007,Z478,Z478⟩,⟨Z1472,Z5279,Z1472,Z1472⟩,⟨(R Z2187 u74 74),(R (R Z6466 u21 21) u85 85),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R (R Z7190 u21 21) u74 74) u85 85),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z735,Z4531,Z735,Z735⟩,⟨(R u32 Z1629 32),Z5565,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2326,(R (R Z6751 u4 4) u74 74),Z2326,Z2326⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7410,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z1038 u116 116),Z4821,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1871,Z5777,Z1871,Z1871⟩,⟨(R u48 Z2468 48),(R (R Z6947 u21 21) u85 85),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3505,(R (R Z7569 u21 21) u85 85),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3797,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1357 u74 74),Z5144,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u48 Z2039 48),(R Z6201 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2827,(R (R Z7109 u21 21) u85 85),Z2827,Z2827⟩⟩,⟨⟨(R u67 Z555 67),Z4199,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R Z1516 u85 85),Z5332,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2215,Z6532,Z2215,Z2215⟩,⟨Z3108,(R (R (R Z7234 u21 21) u74 74) u85 85),Z3108,Z3108⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4661,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1654 96),Z5609,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2345,(R Z6783 u4 4),Z2345,Z2345⟩,⟨Z3327,Z7441,Z3327,Z3327⟩⟩,⟨⟨(R Z1142 u85 85),Z4912,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1899,Z5833,Z1899,Z1899⟩,⟨(R u112 Z2487 112),Z6985,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3575,(R (R Z7640 u21 21) u85 85),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3848,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1399,Z5196,Z1399,Z1399⟩,⟨Z2083,Z6314,Z2083,Z2083⟩,⟨Z2965,Z7130,Z2965,Z2965⟩⟩,⟨⟨Z632,Z4259,Z632,Z632⟩,⟨(R u96 Z1548 96),Z5380,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2240,Z6624,Z2240,Z2240⟩,⟨(R Z3153 u121 121),Z7319,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z924,Z4743,Z924,Z924⟩,⟨Z1752,Z5665,Z1752,Z1752⟩,⟨(R u112 Z2378 112),(R (R (R Z6828 u4 4) u21 21) u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3412,Z7491,Z3412,Z3412⟩⟩,⟨⟨(R Z1200 u85 85),Z4978,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u118 Z1953 118),Z5923,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u52 (R (R Z2651 u50 50) u51 51) 52),(R Z7040 u74 74),(R u52 (R (R Z2651 u50 50) u51 51) 52),(R u52 (R (R Z2651 u50 50) u51 51) 52)⟩,⟨Z3639,(R (R Z7660 u21 21) u85 85),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z353,Z3874,Z353,Z353⟩,⟨(R u32 Z1425 32),Z5240,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2145,(R (R Z6450 u21 21) u85 85),Z2145,Z2145⟩,⟨(R Z2995 u121 121),Z7154,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z671,Z4399,Z671,Z671⟩,⟨(R u32 Z1580 32),Z5459,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2280 112),(R Z6729 u4 4),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3222,Z7373,Z3222,Z3222⟩⟩,⟨⟨Z989,Z4769,Z989,Z989⟩,⟨Z1818,Z5743,Z1818,Z1818⟩,⟨(R u48 Z2411 48),(R Z6902 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3445,Z7524,Z3445,Z3445⟩⟩,⟨⟨(R u96 Z1244 96),Z5063,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1977,(R (R (R Z5984 u4 4) u21 21) u85 85),Z1977,Z1977⟩,⟨(R u118 Z2769 118),Z7059,(R u118 Z2769 118),(R u118 Z2769 118)⟩,⟨Z3679,Z7697,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z3761,Z7851,(R u67 Z172 67)⟩,⟨Z1324,Z5107,Z1324,Z1324⟩,⟨Z2020,Z6134,Z2020,Z2020⟩,⟨Z2790,Z7088,Z2790,Z2790⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4053,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1479,Z5289,Z1479,Z1479⟩,⟨Z2193,(R (R Z6480 u21 21) u85 85),Z2193,Z2193⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z7200 u74 74),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z739,Z4559,Z739,Z739⟩,⟨(R u32 Z1642 32),Z5583,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2330,(R (R Z6756 u4 4) u74 74),Z2330,Z2330⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7423 u21 21) u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1095,Z4840,Z1095,Z1095⟩,⟨Z1879,Z5785,Z1879,Z1879⟩,⟨(R u112 Z2474 112),Z6964,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3530,(R (R Z7575 u21 21) u85 85),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z255,Z3820,Z255,Z255⟩,⟨Z1362,Z5157,Z1362,Z1362⟩,⟨(R u48 Z2047 48),(R (R Z6245 u21 21) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2836 u115 115),(R (R Z7115 u21 21) u85 85),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z565,Z4211,Z565,Z565⟩,⟨(R u32 Z1520 32),Z5339,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2223,Z6570,Z2223,Z2223⟩,⟨Z3115,(R Z7240 u74 74),Z3115,Z3115⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4697,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1658 96),Z5625,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2350 48),(R (R (R Z6794 u4 4) u21 21) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3335,Z7446,Z3335,Z3335⟩⟩,⟨⟨Z1165,Z4920,Z1165,Z1165⟩,⟨(R (R Z1920 u69 69) u97 97),Z5847,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),Z7001,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121)⟩,⟨Z3613,(R (R Z7644 u21 21) u85 85),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z309,Z3854,Z309,Z309⟩,⟨Z1404,Z5211,Z1404,Z1404⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z6355 u21 21) u85 85),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7136,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z639 u9 9),Z4301,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1558 96),Z5394,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2247 48),Z6692,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3158,(R (R Z7333 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4753,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R (R Z1762 u66 66) u97 97),Z5692,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2388 112),(R Z6841 u4 4),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3420,Z7500,Z3420,Z3420⟩⟩,⟨⟨(R u32 Z1212 32),Z4983,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1957,(R Z5955 u4 4),Z1957,Z1957⟩,⟨(R u49 Z2693 49),(R Z7044 u74 74),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3645,(R (R Z7666 u21 21) u85 85),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z379 u4 4),Z3878,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u96 Z1440 96),Z5247,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2162,(R (R Z6454 u21 21) u85 85),Z2162,Z2162⟩,⟨Z3005,Z7169,Z3005,Z3005⟩⟩,⟨⟨Z679,Z4415,Z679,Z679⟩,⟨(R u96 Z1600 96),Z5531,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2287 112),(R Z6734 u4 4),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3236,Z7380,Z3236,Z3236⟩⟩,⟨⟨(R u52 Z996 52),Z4779,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨(R u52 Z1830 52),Z5748,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u112 Z2431 112),(R Z6909 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3455,Z7538,Z3455,Z3455⟩⟩,⟨⟨Z1255,Z5067,Z1255,Z1255⟩,⟨Z1993,(R Z6002 u4 4),Z1993,Z1993⟩,⟨(R u118 Z2773 118),Z7065,(R u118 Z2773 118),(R u118 Z2773 118)⟩,⟨Z3701,Z7733,Z3701,Z3701⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3715,Z7765,(R u67 (R u65 Z115 65) 67)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5072,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2004,Z6051,Z2004,Z2004⟩,⟨(R u118 Z2778 118),Z7072,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z391,Z3884,Z391,Z391⟩,⟨(R u96 Z1451 96),Z5263,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2170,(R (R Z6459 u21 21) u85 85),Z2170,Z2170⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7178 u74 74),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z705,Z4471,Z705,Z705⟩,⟨(R u96 Z1605 96),Z5550,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2308,(R Z6740 u4 4),Z2308,Z2308⟩,⟨Z3259,(R (R Z7399 u21 21) u85 85),Z3259,Z3259⟩⟩,⟨⟨Z1017,Z4804,Z1017,Z1017⟩,⟨Z1859,Z5765,Z1859,Z1859⟩,⟨(R u112 Z2437 112),(R (R Z6920 u21 21) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3493,Z7549,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z186,Z3767,Z186,Z186⟩,⟨Z1335,Z5127,Z1335,Z1335⟩,⟨Z2026,Z6142,Z2026,Z2026⟩,⟨Z2802,(R (R Z7095 u21 21) u85 85),Z2802,Z2802⟩⟩,⟨⟨Z531,Z4109,Z531,Z531⟩,⟨Z1499,Z5304,Z1499,Z1499⟩,⟨Z2204,(R (R Z6489 u21 21) u85 85),Z2204,Z2204⟩,⟨(R Z3099 u116 116),(R Z7212 u74 74),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z761,Z4585,Z761,Z761⟩,⟨(R u96 Z1647 96),Z5597,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2338,(R Z6764 u4 4),Z2338,Z2338⟩,⟨Z3320,(R (R Z7430 u21 21) u85 85),Z3320,Z3320⟩⟩,⟨⟨Z1133,Z4875,Z1133,Z1133⟩,⟨Z1887,Z5810,Z1887,Z1887⟩,⟨(R u112 Z2479 112),(R (R Z6974 u21 21) u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3553,Z7608,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z267,Z3829,Z267,Z267⟩,⟨Z1380,Z5178,Z1380,Z1380⟩,⟨(R u112 Z2064 112),Z6262,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u118 Z2869 118),Z7120,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R Z614 u74 74),Z4229,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1531 32),Z5368,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2229,Z6596,Z2229,Z2229⟩,⟨Z3135,(R Z7269 u74 74),Z3135,Z3135⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4725,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1712,Z5641,Z1712,Z1712⟩,⟨(R u48 Z2361 48),(R (R (R Z6819 u4 4) u21 21) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3385,Z7472,Z3385,Z3385⟩⟩,⟨⟨Z1192,Z4929,Z1192,Z1192⟩,⟨Z1929,Z5865,Z1929,Z1929⟩,⟨(R u113 Z2557 113),Z7015,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3618,(R (R Z7651 u21 21) u85 85),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z320,Z3860,Z320,Z320⟩,⟨Z1410,Z5230,Z1410,Z1410⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R Z6402 u21 21) u85 85),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z2987,Z7143,Z2987,Z2987⟩⟩,⟨⟨Z654,Z4375,Z654,Z654⟩,⟨(R u32 Z1573 32),Z5411,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2260 48),(R Z6716 u4 4),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3182 u54 54),(R (R Z7340 u21 21) u85 85),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4759,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5715,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2404 48),(R Z6884 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3430,(R (R Z7505 u21 21) u85 85),Z3430,Z3430⟩⟩,⟨⟨(R u96 Z1229 96),Z5053,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1963,(R (R Z5964 u4 4) u74 74),Z1963,Z1963⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z7051 u74 74),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,⟨Z3665,(R (R Z7682 u21 21) u85 85),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3724,Z7779,(R u67 (R u65 Z125 65) 67)⟩,⟨Z1307,Z5094,Z1307,Z1307⟩,⟨Z2010,Z6089,Z2010,Z2010⟩,⟨(R u118 Z2782 118),Z7079,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨Z471,Z3983,Z471,Z471⟩,⟨(R u96 Z1458 96),Z5267,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2184 u74 74),(R (R Z6463 u21 21) u85 85),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3032,(R Z7185 u74 74),Z3032,Z3032⟩⟩,⟨⟨Z721,Z4503,Z721,Z721⟩,⟨Z1624,Z5561,Z1624,Z1624⟩,⟨Z2315,(R Z6747 u4 4),Z2315,Z2315⟩,⟨Z3264,Z7407,Z3264,Z3264⟩⟩,⟨⟨Z1029,Z4812,Z1029,Z1029⟩,⟨(R Z1868 u116 116),Z5771,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u48 Z2461 48),Z6929,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3500,Z7566,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3774,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1354 u74 74),Z5140,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u48 Z2032 48),(R (R (R Z6186 u21 21) u74 74) u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2821,Z7105,Z2821,Z2821⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4171,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R Z1513 u85 85),Z5311,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2211,Z6504,Z2211,Z2211⟩,⟨(R Z3104 u116 116),(R (R (R Z7229 u21 21) u74 74) u85 85),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z774,Z4645,Z774,Z774⟩,⟨(R u96 Z1651 96),Z5601,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2342,(R Z6780 u4 4),Z2342,Z2342⟩,⟨Z3324,Z7434,Z3324,Z3324⟩⟩,⟨⟨(R u118 Z1139 118),Z4904,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1894,Z5824,Z1894,Z1894⟩,⟨(R u112 Z2483 112),(R (R Z6981 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3561,(R (R Z7635 u21 21) u85 85),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3842,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1395,Z5186,Z1395,Z1395⟩,⟨(R u112 Z2073 112),(R (R Z6301 u21 21) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2958,Z7127,Z2958,Z2958⟩⟩,⟨⟨Z621,Z4241,Z621,Z621⟩,⟨(R u32 Z1535 32),Z5375,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2237,Z6616,Z2237,Z2237⟩,⟨Z3147,Z7305,Z3147,Z3147⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4736,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R (R Z1736 u2 2) u50 50),Z5646,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2375 112),(R (R (R Z6825 u4 4) u21 21) u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3395,Z7487,Z3395,Z3395⟩⟩,⟨⟨(R Z1197 u85 85),Z4946,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z1948 u54 54),Z5871,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u52 Z2647 52),(R Z7037 u74 74),(R u52 Z2647 52),(R u52 Z2647 52)⟩,⟨Z3633,(R (R Z7657 u21 21) u85 85),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u67 Z344 67),Z3869,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u32 Z1418 32),Z5236,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2141,Z6420,Z2141,Z2141⟩,⟨Z2992,Z7149,Z2992,Z2992⟩⟩,⟨⟨(R Z668 u69 69),Z4387,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1577 32),Z5417,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2274 112),(R Z6723 u4 4),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u118 Z3193 118),Z7352,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R u67 Z970 67),Z4763,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R u67 Z1798 67),Z5727,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u48 Z2408 48),Z6893,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3437,(R (R Z7511 u21 21) u85 85),Z3437,Z3437⟩⟩,⟨⟨(R u96 Z1238 96),Z5060,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u118 Z1969 118),(R (R (R Z5981 u4 4) u21 21) u85 85),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 Z2763 118),(R (R Z7056 u21 21) u85 85),(R u118 Z2763 118),(R u118 Z2763 118)⟩,⟨Z3672,(R (R Z7686 u21 21) u85 85),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3758,Z7813,(R u67 (R u65 Z129 65) 67)⟩,⟨Z1317,Z5101,Z1317,Z1317⟩,⟨Z2017,(R (R Z6122 u21 21) u85 85),Z2017,Z2017⟩,⟨(R u118 Z2786 118),Z7085,(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4017,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1473,Z5280,Z1473,Z1473⟩,⟨(R Z2188 u74 74),(R (R Z6468 u21 21) u85 85),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7191 u74 74),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z736,Z4541,Z736,Z736⟩,⟨(R u32 Z1632 32),Z5569,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2327,(R (R (R (R Z6752 u4 4) u21 21) u74 74) u85 85),Z2327,Z2327⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7411 u21 21) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z1039 u116 116),Z4822,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1873,Z5778,Z1873,Z1873⟩,⟨(R u48 Z2471 48),(R (R Z6959 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3506,(R (R Z7570 u21 21) u85 85),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3799,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1358 u74 74),Z5145,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u48 Z2041 48),(R Z6202 u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2833,(R (R Z7110 u21 21) u85 85),Z2833,Z2833⟩⟩,⟨⟨(R u67 Z556 67),Z4201,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R Z1517 u85 85),Z5333,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2217,Z6536,Z2217,Z2217⟩,⟨Z3109,(R (R (R Z7235 u21 21) u74 74) u85 85),Z3109,Z3109⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4681,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1655 96),Z5610,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2346,(R Z6786 u4 4),Z2346,Z2346⟩,⟨Z3328,Z7443,Z3328,Z3328⟩⟩,⟨⟨Z1148,Z4915,Z1148,Z1148⟩,⟨Z1911,Z5834,Z1911,Z1911⟩,⟨(R u49 Z2501 49),Z6989,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3589,(R (R Z7641 u21 21) u85 85),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3849,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1400,Z5197,Z1400,Z1400⟩,⟨Z2084,Z6318,Z2084,Z2084⟩,⟨(R (R Z2967 u50 50) u57 57),Z7133,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z633,Z4275,Z633,Z633⟩,⟨(R u96 Z1549 96),Z5381,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2241,Z6628,Z2241,Z2241⟩,⟨(R Z3154 u121 121),(R (R Z7320 u21 21) u85 85),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4745,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R Z1759 u97 97),Z5671,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2385 112),(R Z6831 u4 4),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3413,Z7492,Z3413,Z3413⟩⟩,⟨⟨(R u32 Z1203 32),Z4979,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1954,Z5951,Z1954,Z1954⟩,⟨(R u52 (R (R Z2652 u50 50) u51 51) 52),(R (R (R Z7041 u21 21) u74 74) u85 85),(R u52 (R (R Z2652 u50 50) u51 51) 52),(R u52 (R (R Z2652 u50 50) u51 51) 52)⟩,⟨Z3641,(R (R Z7663 u21 21) u85 85),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z374 u4 4),Z3875,(R Z374 u4 4),(R Z374 u4 4)⟩,⟨(R u32 Z1430 32),Z5241,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2146,(R (R Z6451 u21 21) u85 85),Z2146,Z2146⟩,⟨(R Z2996 u121 121),Z7155,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z676,Z4405,Z676,Z676⟩,⟨(R u32 Z1581 32),Z5473,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2281 112),(R (R Z6731 u4 4) u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3232,Z7374,Z3232,Z3232⟩⟩,⟨⟨Z990,Z4773,Z990,Z990⟩,⟨Z1820,Z5744,Z1820,Z1820⟩,⟨(R u112 Z2428 112),(R Z6904 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3446,Z7527,Z3446,Z3446⟩⟩,⟨⟨(R u96 Z1245 96),Z5064,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1989,(R Z5992 u4 4),Z1989,Z1989⟩,⟨(R u118 Z2770 118),Z7060,(R u118 Z2770 118),(R u118 Z2770 118)⟩,⟨Z3686,Z7709,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),Z3762,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨Z1325,Z5110,Z1325,Z1325⟩,⟨Z2021,Z6136,Z2021,Z2021⟩,⟨Z2795,Z7091,Z2795,Z2795⟩⟩,⟨⟨Z512,Z4067,Z512,Z512⟩,⟨Z1482,Z5291,Z1482,Z1482⟩,⟨Z2199,(R (R Z6481 u21 21) u85 85),Z2199,Z2199⟩,⟨Z3052,(R Z7201 u74 74),Z3052,Z3052⟩⟩,⟨⟨Z740,Z4565,Z740,Z740⟩,⟨(R u96 Z1643 96),Z5584,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2332,(R (R Z6757 u4 4) u74 74),Z2332,Z2332⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7424 u21 21) u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1112,Z4854,Z1112,Z1112⟩,⟨Z1880,Z5786,Z1880,Z1880⟩,⟨(R u112 Z2475 112),Z6969,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3531,(R (R Z7576 u21 21) u85 85),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z257,Z3821,Z257,Z257⟩,⟨Z1371,Z5160,Z1371,Z1371⟩,⟨(R u48 Z2048 48),(R (R Z6246 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2838 u115 115),(R (R Z7116 u21 21) u85 85),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z588,Z4213,Z588,Z588⟩,⟨(R u32 Z1521 32),Z5342,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2225,Z6572,Z2225,Z2225⟩,⟨Z3120,(R Z7257 u74 74),Z3120,Z3120⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4709,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5626,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2351 48),(R (R (R Z6806 u4 4) u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3337,Z7452,Z3337,Z3337⟩⟩,⟨⟨Z1167,Z4921,Z1167,Z1167⟩,⟨(R (R Z1922 u69 69) u97 97),Z5849,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u118 (R u113 Z2553 113) 118),Z7002,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3614,(R (R Z7645 u21 21) u85 85),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z310,Z3855,Z310,Z310⟩,⟨Z1406,Z5213,Z1406,Z1406⟩,⟨Z2110,(R (R Z6356 u21 21) u85 85),Z2110,Z2110⟩,⟨Z2983,Z7137,Z2983,Z2983⟩⟩,⟨⟨(R Z640 u9 9),Z4303,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1559 96),Z5400,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2249 48),Z6700,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3164,(R (R Z7334 u21 21) u85 85),Z3164,Z3164⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4754,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5704,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2389 112),(R Z6848 u4 4),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3422,(R (R Z7501 u21 21) u85 85),Z3422,Z3422⟩⟩,⟨⟨(R u32 Z1215 32),Z4985,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u118 Z1958 118),(R Z5956 u4 4),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u49 Z2698 49),(R Z7045 u74 74),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3647,(R (R Z7669 u21 21) u85 85),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z380,Z3879,Z380,Z380⟩,⟨(R u96 Z1444 96),Z5253,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2164,(R (R Z6455 u21 21) u85 85),Z2164,Z2164⟩,⟨Z3006,Z7170,Z3006,Z3006⟩⟩,⟨⟨Z680,Z4417,Z680,Z680⟩,⟨(R u96 Z1601 96),Z5537,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2295,(R (R (R Z6736 u4 4) u21 21) u85 85),Z2295,Z2295⟩,⟨Z3248,Z7394,Z3248,Z3248⟩⟩,⟨⟨(R u52 Z998 52),Z4789,(R u52 Z998 52),(R u52 Z998 52)⟩,⟨Z1845,Z5749,Z1845,Z1845⟩,⟨(R u112 Z2432 112),(R Z6910 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3456,Z7539,Z3456,Z3456⟩⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z5068,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z1994,(R Z6004 u4 4),Z1994,Z1994⟩,⟨(R u118 Z2774 118),Z7066,(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3703,Z7741,Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3716,Z7769,(R u67 (R u65 Z116 65) 67)⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5077,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨Z2006,(R (R Z6053 u21 21) u85 85),Z2006,Z2006⟩,⟨(R u118 Z2779 118),Z7073,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z403,Z3885,Z403,Z403⟩,⟨(R u96 Z1452 96),Z5264,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2176,(R (R Z6460 u21 21) u85 85),Z2176,Z2176⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7179 u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z706,Z4485,Z706,Z706⟩,⟨(R u96 Z1606 96),Z5551,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2312,(R Z6741 u4 4),Z2312,Z2312⟩,⟨Z3260,Z7401,Z3260,Z3260⟩⟩,⟨⟨Z1018,Z4805,Z1018,Z1018⟩,⟨(R Z1865 u116 116),Z5767,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u48 Z2456 48),Z6922,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3495,Z7551,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z187,Z3769,Z187,Z187⟩,⟨Z1338,Z5133,Z1338,Z1338⟩,⟨Z2027,Z6156,Z2027,Z2027⟩,⟨Z2807,Z7099,Z2807,Z2807⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4121,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1504,Z5305,Z1504,Z1504⟩,⟨Z2205,(R (R Z6490 u21 21) u85 85),Z2205,Z2205⟩,⟨(R Z3100 u116 116),(R (R (R Z7215 u21 21) u74 74) u85 85),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z771,Z4627,Z771,Z771⟩,⟨(R u96 Z1648 96),Z5598,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2339,(R (R (R Z6767 u4 4) u21 21) u85 85),Z2339,Z2339⟩,⟨Z3321,(R (R Z7431 u21 21) u85 85),Z3321,Z3321⟩⟩,⟨⟨(R u118 Z1134 118),Z4878,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1891,Z5813,Z1891,Z1891⟩,⟨(R u112 Z2480 112),(R (R Z6975 u21 21) u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3555,Z7611,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z287,Z3830,Z287,Z287⟩,⟨Z1385,Z5183,Z1385,Z1385⟩,⟨(R u112 Z2065 112),Z6268,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u118 Z2870 118),Z7124,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z616,Z4231,Z616,Z616⟩,⟨(R u32 Z1532 32),Z5371,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2230,Z6600,Z2230,Z2230⟩,⟨Z3141,(R (R Z7295 u21 21) u85 85),Z3141,Z3141⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4727,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1723,Z5642,Z1723,Z1723⟩,⟨(R u48 Z2362 48),(R (R (R Z6820 u4 4) u21 21) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3392,Z7473,Z3392,Z3392⟩⟩,⟨⟨Z1193,Z4932,Z1193,Z1193⟩,⟨Z1931,Z5866,Z1931,Z1931⟩,⟨(R u113 Z2558 113),Z7019,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3619,(R (R Z7652 u21 21) u85 85),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z3861,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1411,Z5231,Z1411,Z1411⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R Z6403 u21 21) u85 85),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z2988,Z7144,Z2988,Z2988⟩⟩,⟨⟨Z660,Z4379,Z660,Z660⟩,⟨(R u32 Z1574 32),Z5412,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2261 48),(R Z6718 u4 4),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3184 u54 54),(R (R Z7341 u21 21) u85 85),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4760,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5716,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u48 Z2405 48),(R (R Z6889 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3432,(R (R Z7508 u21 21) u85 85),Z3432,Z3432⟩⟩,⟨⟨(R u96 Z1232 96),Z5057,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u118 Z1966 118),(R Z5970 u4 4),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u113 Z2718 113),(R Z7052 u74 74),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3666,(R (R Z7683 u21 21) u85 85),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3733,Z7800,(R u67 (R u65 Z126 65) 67)⟩,⟨Z1312,Z5095,Z1312,Z1312⟩,⟨Z2014,Z6090,Z2014,Z2014⟩,⟨(R u118 Z2783 118),Z7082,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z472,Z3993,Z472,Z472⟩,⟨Z1463,Z5272,Z1463,Z1463⟩,⟨(R Z2185 u74 74),(R (R Z6464 u21 21) u85 85),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3035,(R Z7186 u74 74),Z3035,Z3035⟩⟩,⟨⟨(R Z723 u74 74),Z4509,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1627 32),Z5562,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2316,(R (R Z6748 u4 4) u74 74),Z2316,Z2316⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7408,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1036,Z4817,Z1036,Z1036⟩,⟨(R Z1869 u116 116),Z5773,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u48 Z2462 48),Z6930,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3501,(R (R Z7567 u21 21) u85 85),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3793,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1355,Z5141,Z1355,Z1355⟩,⟨(R u48 Z2035 48),(R (R (R Z6188 u21 21) u74 74) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2822,(R (R Z7107 u21 21) u85 85),Z2822,Z2822⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4177,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1514 u85 85),Z5328,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2212,Z6508,Z2212,Z2212⟩,⟨Z3105,(R (R (R Z7230 u21 21) u74 74) u85 85),Z3105,Z3105⟩⟩,⟨⟨Z775,Z4649,Z775,Z775⟩,⟨(R u96 Z1652 96),Z5602,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2343,(R (R (R Z6781 u4 4) u21 21) u85 85),Z2343,Z2343⟩,⟨Z3325,Z7435,Z3325,Z3325⟩⟩,⟨⟨(R u118 Z1140 118),Z4906,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1896,Z5827,Z1896,Z1896⟩,⟨(R u112 Z2484 112),Z6983,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3564,(R (R Z7636 u21 21) u85 85),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3843,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1397,Z5189,Z1397,Z1397⟩,⟨(R u112 Z2074 112),(R (R Z6302 u21 21) u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2959,Z7128,Z2959,Z2959⟩⟩,⟨⟨Z622,Z4243,Z622,Z622⟩,⟨(R u96 Z1546 96),Z5378,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2238,Z6618,Z2238,Z2238⟩,⟨Z3151,(R (R Z7308 u21 21) u85 85),Z3151,Z3151⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4737,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R (R Z1737 u2 2) u50 50),Z5649,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2376 112),(R (R (R Z6826 u4 4) u21 21) u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3397,Z7488,Z3397,Z3397⟩⟩,⟨⟨(R Z1198 u85 85),Z4957,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z1950 u54 54),Z5872,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u52 Z2648 52),(R Z7038 u74 74),(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3635,(R (R Z7658 u21 21) u85 85),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u67 Z345 67),Z3870,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R u32 Z1419 32),Z5237,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2143,Z6448,Z2143,Z2143⟩,⟨(R Z2993 u121 121),Z7150,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4389,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1578 32),Z5422,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2275 112),(R Z6724 u4 4),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3207,Z7359,Z3207,Z3207⟩⟩,⟨⟨(R u67 Z979 67),Z4765,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R u67 Z1809 67),Z5728,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u48 Z2409 48),Z6898,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3439,Z7514,Z3439,Z3439⟩⟩,⟨⟨(R u96 Z1241 96),Z5061,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u118 Z1970 118),(R (R (R Z5982 u4 4) u21 21) u85 85),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 Z2764 118),Z7057,(R u118 Z2764 118),(R u118 Z2764 118)⟩,⟨Z3675,(R (R Z7687 u21 21) u85 85),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3759,Z7814,(R u67 (R u65 Z130 65) 67)⟩,⟨Z1321,Z5104,Z1321,Z1321⟩,⟨Z2018,(R (R Z6123 u21 21) u85 85),Z2018,Z2018⟩,⟨Z2787,Z7086,Z2787,Z2787⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4019,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1476,Z5286,Z1476,Z1476⟩,⟨Z2189,(R (R Z6478 u21 21) u85 85),Z2189,Z2189⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7192 u74 74),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z737,Z4543,Z737,Z737⟩,⟨(R u32 Z1633 32),Z5579,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2328,(R (R Z6754 u4 4) u74 74),Z2328,Z2328⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7412,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z1040 u116 116),Z4825,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1874,Z5781,Z1874,Z1874⟩,⟨(R u112 Z2472 112),Z6962,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3527,(R (R Z7571 u21 21) u85 85),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z218 u21 21),Z3800,(R Z218 u21 21),(R Z218 u21 21)⟩,⟨(R Z1359 u74 74),Z5146,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2044 48),(R Z6224 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2834 u115 115),(R (R Z7111 u21 21) u85 85),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z557,Z4205,Z557,Z557⟩,⟨(R Z1518 u85 85),Z5336,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2218,Z6538,Z2218,Z2218⟩,⟨Z3113,(R (R (R Z7236 u21 21) u74 74) u85 85),Z3113,Z3113⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4683,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1656 96),Z5611,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2347,(R Z6792 u4 4),Z2347,Z2347⟩,⟨Z3331,Z7444,Z3331,Z3331⟩⟩,⟨⟨Z1154,Z4916,Z1154,Z1154⟩,⟨(R Z1918 u97 97),Z5836,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z6990,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3594,(R (R Z7642 u21 21) u85 85),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z300,Z3850,Z300,Z300⟩,⟨Z1401,Z5202,Z1401,Z1401⟩,⟨(R (R Z2107 u9 9) u57 57),Z6348,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7134,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z634,Z4285,Z634,Z634⟩,⟨(R u96 Z1556 96),Z5389,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2242,Z6648,Z2242,Z2242⟩,⟨(R Z3156 u121 121),Z7322,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R Z931 u81 81),Z4751,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5686,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2386 112),(R Z6839 u4 4),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3417,Z7494,Z3417,Z3417⟩⟩,⟨⟨(R u32 Z1206 32),Z4980,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1955,(R Z5953 u4 4),Z1955,Z1955⟩,⟨Z2681,(R Z7042 u74 74),Z2681,Z2681⟩,⟨Z3642,(R (R Z7664 u21 21) u85 85),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z377,Z3876,Z377,Z377⟩,⟨(R u32 Z1431 32),Z5242,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2156,(R (R Z6452 u21 21) u85 85),Z2156,Z2156⟩,⟨(R Z2997 u121 121),Z7167,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z677,Z4407,Z677,Z677⟩,⟨(R u32 Z1582 32),Z5505,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2285 112),(R Z6732 u4 4),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3234,Z7375,Z3234,Z3234⟩⟩,⟨⟨Z991,Z4775,Z991,Z991⟩,⟨(R u52 Z1821 52),Z5745,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u112 Z2429 112),(R (R (R Z6905 u21 21) u74 74) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3447,Z7528,Z3447,Z3447⟩⟩,⟨⟨(R u96 Z1247 96),Z5065,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1990,(R Z5994 u4 4),Z1990,Z1990⟩,⟨(R u118 Z2771 118),Z7061,(R u118 Z2771 118),(R u118 Z2771 118)⟩,⟨Z3697,Z7729,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 Z174 67),Z3763,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨Z1327,Z5116,Z1327,Z1327⟩,⟨Z2022,Z6137,Z2022,Z2022⟩,⟨Z2796,Z7092,Z2796,Z2796⟩⟩,⟨⟨Z518,Z4091,Z518,Z518⟩,⟨Z1485,Z5293,Z1485,Z1485⟩,⟨Z2200,(R (R Z6482 u21 21) u85 85),Z2200,Z2200⟩,⟨(R u52 Z3054 52),(R (R (R Z7203 u21 21) u74 74) u85 85),(R u52 Z3054 52),(R u52 Z3054 52)⟩⟩,⟨⟨Z741,Z4575,Z741,Z741⟩,⟨(R u96 Z1644 96),Z5585,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2333,(R (R Z6760 u4 4) u74 74),Z2333,Z2333⟩,⟨Z3317,(R (R Z7425 u21 21) u85 85),Z3317,Z3317⟩⟩,⟨⟨(R Z1116 u21 21),Z4868,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1881,Z5787,Z1881,Z1881⟩,⟨(R u112 Z2476 112),(R (R Z6971 u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3533,(R (R Z7577 u21 21) u85 85),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z261,Z3823,Z261,Z261⟩,⟨Z1374,Z5164,Z1374,Z1374⟩,⟨(R u48 Z2050 48),(R (R Z6247 u21 21) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2839 u115 115),(R (R Z7117 u21 21) u85 85),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R Z590 u4 4),Z4215,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u32 Z1522 32),Z5346,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2226,Z6574,Z2226,Z2226⟩,⟨Z3121,(R Z7258 u74 74),Z3121,Z3121⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4711,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5634,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2352 48),(R Z6807 u4 4),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3339,Z7458,Z3339,Z3339⟩⟩,⟨⟨(R Z1170 u21 21),Z4923,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R Z1923 u69 69) u97 97),Z5851,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z7006,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3615,(R (R Z7648 u21 21) u85 85),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z314,Z3856,Z314,Z314⟩,⟨Z1407,Z5217,Z1407,Z1407⟩,⟨(R (R Z2130 u97 97) u121 121),Z6392,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z2984,Z7138,Z2984,Z2984⟩⟩,⟨⟨(R Z643 u9 9),Z4309,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1560 96),Z5402,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2253 48),Z6708,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3179 u54 54),(R (R Z7335 u21 21) u85 85),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z936,Z4755,Z936,Z936⟩,⟨Z1765,Z5706,Z1765,Z1765⟩,⟨(R u112 Z2390 112),(R Z6859 u4 4),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3424,(R (R Z7502 u21 21) u85 85),Z3424,Z3424⟩⟩,⟨⟨(R u32 Z1216 32),Z4988,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1959,(R Z5958 u4 4),Z1959,Z1959⟩,⟨(R (R Z2705 u21 21) u54 54),(R Z7046 u74 74),(R (R Z2705 u21 21) u54 54),(R (R Z2705 u21 21) u54 54)⟩,⟨Z3649,(R (R Z7670 u21 21) u85 85),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z382,Z3880,Z382,Z382⟩,⟨(R u96 Z1445 96),Z5259,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2165,(R (R Z6456 u21 21) u85 85),Z2165,Z2165⟩,⟨Z3009,Z7171,Z3009,Z3009⟩⟩,⟨⟨Z694,Z4419,Z694,Z694⟩,⟨(R u96 Z1602 96),Z5543,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2302,(R Z6737 u4 4),Z2302,Z2302⟩,⟨Z3252,Z7396,Z3252,Z3252⟩⟩,⟨⟨(R u52 Z1002 52),Z4790,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1846,Z5750,Z1846,Z1846⟩,⟨(R u112 Z2433 112),(R Z6913 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3465,Z7542,Z3465,Z3465⟩⟩,⟨⟨(R (R Z1279 u9 9) u57 57),Z5069,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z1996,(R Z6020 u4 4),Z1996,Z1996⟩,⟨(R u118 Z2775 118),Z7067,(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3704,Z7747,Z3704,Z3704⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31123 ok31123)
