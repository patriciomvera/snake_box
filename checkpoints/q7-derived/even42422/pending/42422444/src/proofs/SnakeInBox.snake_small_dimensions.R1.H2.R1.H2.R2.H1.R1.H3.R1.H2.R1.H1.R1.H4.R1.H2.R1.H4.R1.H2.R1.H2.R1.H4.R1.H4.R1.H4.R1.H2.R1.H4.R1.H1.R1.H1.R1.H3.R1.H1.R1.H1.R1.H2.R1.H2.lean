import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s20782 : Store4 := (node (node (node (node (node (node (lf 1335443) (lf 6124958620587021942796) (lf 1335443) (lf 1335443)) (node (lf 1499191) (lf 1107970178648211482) (lf 1499191) (lf 1499191)) (lf 958533) (lf 918841536568459288)) (node (node (lf 96766755176584) (lf 9002920912068589207564) (lf 96766755176584) (lf 96766755176584)) (node (lf 8523341871) (lf 882796790993469478) (lf 8523341871) (lf 8523341871)) (lf 69827109511255) (lf 1135001675037114412)) (node (node (lf 105014032031887) (lf 7305793436785970806798) (lf 105014032031887) (lf 105014032031887)) (node (lf 1053955576194228418) (lf 130849266565162) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 3293449) (lf 963886879429279828)) (node (node (lf 846773498580074636) (lf 6125057707475405668378) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 65426781003847) (lf 1098989367538319434) (lf 65426781003847) (lf 65426781003847)) (lf 3293523) (lf 8855355991966666555450))) (node (node (node (lf 109962438312073) (lf 693631311784656908) (lf 109962438312073) (lf 109962438312073)) (node (lf 12416639145) (lf 882795691481841700) (lf 12416639145) (lf 12416639145)) (lf 68727060930637) (lf 981891931620196380)) (node (node (lf 14429708441) (lf 6051225688587089690638) (lf 14429708441) (lf 14429708441)) (node (lf 96718788214909369626001440) (lf 8781532975879558823974) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 136905708437688) (lf 837768497676632116)) (node (node (lf 1315079681447624741) (lf 8781596013080202592270) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 61028197523471) (lf 909835981346619442) (lf 61028197523471) (lf 61028197523471)) (lf 3440927) (lf 1144046257687216240)) (node (node (lf 131403384938639) (lf 747682207786909722) (lf 131403384938639) (lf 131403384938639)) (lf 1794139) (lf 3441009) (lf 84665214181402))) (node (node (node (lf 9887797121271134814221) (lf 9002749775282748817420) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 94905178124558541550600218) (lf 1107975676205875236) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 132507191861423) (lf 954852741804097566)) (node (node (lf 32437673631771) (lf 7748371179367729233934) (lf 32437673631771) (lf 32437673631771)) (node (lf 117111747322053) (lf 115454224252970) (lf 117111747322053) (lf 117111747322053)) (lf 114852675792886373586534460) (lf 981884785264377910)) (node (node (lf 26940786663461) (lf 90167201529876) (lf 26940786663461) (lf 26940786663461)) (node (lf 7583965263) (lf 1108016358136594482) (lf 7583965263) (lf 7583965263)) (lf 3227955) (lf 7379400274593406222360)) (node (node (lf 7583703057) (lf 891797393312727066) (lf 7583703057) (lf 7583703057)) (lf 138003407790235) (lf 3506557) (lf 135247849472033))) (node (node (node (lf 113810124972175) (lf 1098955282677383180) (lf 113810124972175) (lf 113810124972175)) (node (lf 12685107373) (lf 8781559996377811468324) (lf 12685107373) (lf 12685107373)) (lf 16846348531) (lf 954870334661230632)) (node (node (lf 85835946946058649289785356) (lf 882783596853936142) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 44535120453701) (lf 108858899480618) (lf 44535120453701) (lf 44535120453701)) (lf 17114783983) (lf 954873083104755784)) (node (node (lf 11342749833) (lf 135247849406484) (lf 11342749833) (lf 11342749833)) (node (lf 8929206034056095482002) (lf 1107993268392394820) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3211591) (lf 9298077833243826683932)) (node (node (lf 31339638579237) (lf 8781541976481743814682) (lf 31339638579237) (lf 31339638579237)) (lf 1761439) (lf 819744752043212816) (lf 7453223270889304653832)))) (node (node (node (node (lf 22541666230281) (lf 7453124193896525578252) (lf 22541666230281) (lf 22541666230281)) (node (lf 12416639143) (lf 9076897047244492931098) (lf 12416639143) (lf 12416639143)) (lf 16712081577) (lf 1144003925751349272)) (node (node (lf 29139004497941) (lf 9002956940865608237068) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819325087) (lf 91266713206822) (lf 12819325087) (lf 12819325087)) (lf 1684415537855774774) (lf 837765199141748782)) (node (node (lf 1302671) (lf 8781532962685419290638) (lf 1302671) (lf 1302671)) (node (lf 59928551710733) (lf 1108016358136594474) (lf 59928551710733) (lf 59928551710733)) (lf 3178773) (lf 1135023665269669972)) (node (node (lf 103365704188044) (lf 7305649328194964455450) (lf 103365704188044) (lf 103365704188044)) (node (lf 1761491) (lf 9224480033421971603530) (lf 1761491) (lf 1761491)) (lf 3424599) (lf 909801896485855240))) (node (node (node (lf 614413) (lf 693631315676971020) (lf 614413) (lf 614413)) (node (lf 12416622745) (lf 90167201579044) (lf 12416622745) (lf 12416622745)) (lf 8389500973) (lf 756694358199435294)) (node (node (lf 14429905055) (lf 7453178238191565750286) (lf 14429905055) (lf 14429905055)) (node (lf 1548473) (lf 7748542329347709157414) (lf 1548473) (lf 1548473)) (lf 68727731871803) (lf 954862087988478004)) (node (node (lf 98967322140834) (lf 1107963581578444814) (lf 98967322140834) (lf 98967322140834)) (node (lf 131405532717255) (lf 1126008766681628722) (lf 131405532717255) (lf 131405532717255)) (lf 3178789) (lf 5756068777307456864272)) (node (node (lf 1071953480082833550) (lf 9224119719063502241818) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 67626072694811) (lf 3211639) (lf 90167201529889))) (node (node (node (lf 112711552966797) (lf 76969169731596) (lf 112711552966797) (lf 112711552966797)) (node (lf 137451705696443) (lf 7748515306650433257508) (lf 137451705696443) (lf 137451705696443)) (lf 1080995317913600174) (lf 981891931754414110)) (node (node (lf 50031738740763) (lf 9076536752677232869390) (lf 50031738740763) (lf 50031738740763)) (node (lf 116561924366530) (lf 135247849472042) (lf 116561924366530) (lf 116561924366530)) (lf 16980590780) (lf 900822190994817082)) (node (node (lf 31338833174537) (lf 909818389160312852) (lf 31338833174537) (lf 31338833174537)) (node (lf 5436416017) (lf 9002902928456405270596) (lf 5436416017) (lf 5436416017)) (lf 3424565) (lf 6198817661073102192664)) (node (node (lf 16174686383) (lf 1071941381091901466) (lf 16174686383) (lf 16174686383)) (lf 6241820749) (lf 3441023) (lf 111057922768929))) (node (node (node (lf 113260302041231) (lf 7748515293456293724172) (lf 113260302041231) (lf 113260302041231)) (node (lf 12685058205) (lf 945846088949710884) (lf 12685058205) (lf 12685058205)) (lf 68727597867093) (lf 1116985077504344104)) (node (node (lf 10537353356) (lf 78072573673486) (lf 10537353356) (lf 10537353356)) (node (lf 12101460473106039078920) (lf 1126008766681628714) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 1056893) (lf 1135017068199903304)) (node (node (lf 32438747504683) (lf 909834881834975252) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327135158341) (lf 9076897070334237114436) (lf 64327135158341) (lf 64327135158341)) (lf 3342663) (lf 7379454321087469649950)) (node (node (lf 29140480991253) (lf 7748542322750639390746) (lf 29140480991253) (lf 29140480991253)) (lf 1144034166482518174) (lf 927831143100301328) (lf 74774038790152)))) (node (node (node (node (lf 9740205152083657228297) (lf 9002650696090946486284) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 135802505322663) (lf 7231871364596804927524) (lf 135802505322663) (lf 135802505322663)) (lf 16644964520) (lf 774708756574732316)) (node (node (lf 1243039678521868309) (lf 1107962482066817036) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12819226783) (lf 891803990382493734) (lf 12819226783) (lf 12819226783)) (lf 1117028513516011702) (lf 954858789453594670)) (node (node (lf 270361) (lf 891790798793261070) (lf 270361) (lf 270361)) (node (lf 13758972100) (lf 891820483057057842) (lf 13758972100) (lf 13758972100)) (lf 3293461) (lf 981902379597906006)) (node (node (lf 25841409253391) (lf 9002749782979330211866) (lf 25841409253391) (lf 25841409253391)) (node (lf 2023639) (lf 1108019656671527020) (lf 2023639) (lf 2023639)) (lf 3375457) (lf 738668412871671822))) (node (node (node (lf 352283) (lf 6125057699778824273932) (lf 352283) (lf 352283)) (node (lf 1531963) (lf 1125990074983727140) (lf 1531963) (lf 1531963)) (lf 69826572574767) (lf 878297595452440606)) (node (node (lf 117659959279768) (lf 9076491716680959082510) (lf 117659959279768) (lf 117659959279768)) (node (lf 1614019) (lf 8781596026274342125606) (lf 1614019) (lf 1614019)) (lf 1702429936633724986) (lf 1116991674574110772)) (node (node (lf 161631296618535) (lf 738675003700232212) (lf 161631296618535) (lf 161631296618535)) (node (lf 131405532717199) (lf 1098989367538040882) (lf 131405532717199) (lf 131405532717199)) (lf 3260711) (lf 6862873421732043227152)) (node (node (lf 3288719405) (lf 909811792090578970) (lf 3288719405) (lf 3288719405)) (lf 16846119123) (lf 3424633) (lf 3355787297))) (node (node (node (lf 112161730035853) (lf 945832893065019404) (lf 112161730035853) (lf 112161730035853)) (node (lf 4094124085) (lf 9076680879959936892964) (lf 4094124085) (lf 4094124085)) (lf 111225898279995991998988336) (lf 1144003926154002462)) (node (node (lf 102815008792731) (lf 7305658328797149446158) (lf 102815008792731) (lf 102815008792731)) (node (lf 179226167279687) (lf 945863679390810154) (lf 179226167279687) (lf 179226167279687)) (lf 115457138711704186634747966) (lf 981891933633462330)) (node (node (lf 11342766245) (lf 3355787284) (lf 11342766245) (lf 11342766245)) (node (lf 1522266157846528083) (lf 9076707919149887209540) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 3350935) (lf 6862900447727854010392)) (node (node (lf 11879653521) (lf 7748515301152875118618) (lf 11879653521) (lf 11879653521)) (lf 6241755165) (lf 734170311808974864) (lf 630578721870413832))) (node (node (node (lf 82209907429036952849072140) (lf 9076680866765797359628) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16980091037) (lf 1071946878650515492) (lf 16980091037) (lf 16980091037)) (lf 139104933028053) (lf 837764099630121004)) (node (node (lf 1302559) (lf 882783596854001678) (lf 1302559) (lf 1302559)) (node (lf 110514207752328) (lf 1098989367538040874) (lf 110514207752328) (lf 110514207752328)) (lf 3350935) (lf 1135019267223158860)) (node (node (lf 1342104577880981547) (lf 909835981346619412) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 102762974726248130400518164) (lf 9224281872839343685702) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3359055) (lf 6862972508620426952734)) (node (node (lf 93091568025198314593222676) (lf 9076707896060143026202) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1925315) (lf 734173610880778264) (lf 882780301003620360)))) (node (node (node (node (lf 110512261243017) (lf 76973061865484) (lf 110512261243017) (lf 110512261243017)) (node (lf 3825639465) (lf 747687705345048612) (lf 3825639465) (lf 3825639465)) (lf 16040943819) (lf 900809546141335580)) (node (node (lf 10671562899) (lf 9224470992137856385036) (lf 10671562899) (lf 10671562899)) (node (lf 516129) (lf 7305793449980110340134) (lf 516129) (lf 516129)) (lf 13872528070710259515448) (lf 1080959579020197934)) (node (node (lf 1351717) (lf 7748542316153569624078) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 1071964470836232242) (lf 1695823) (lf 1695823)) (lf 3391773) (lf 1080983768276009050)) (node (node (lf 97318524477583) (lf 7231871359099246788634) (lf 97318524477583) (lf 97318524477583)) (lf 8120901719) (lf 3211631) (lf 107756703195156))) (node (node (node (lf 24740957921293) (lf 7453223273088327909388) (lf 24740957921293) (lf 24740957921293)) (node (lf 67623924949019) (lf 945846087204618276) (lf 67623924949019) (lf 67623924949019)) (lf 1648386740299874350) (lf 878304192522305566)) (node (node (lf 10330573028833030774792) (lf 738668407570071566) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1613893) (lf 9224443984833743274022) (lf 1613893) (lf 1613893)) (lf 9372076526007534436538) (lf 900819991971561526)) (node (node (lf 95668787273890) (lf 882795691481792532) (lf 95668787273890) (lf 95668787273890)) (node (lf 16040714383) (lf 130849266565170) (lf 16040714383) (lf 16040714383)) (lf 3195179) (lf 6346391609265000529936)) (node (node (lf 3288702993) (lf 1098962979258712090) (lf 3288702993) (lf 3288702993)) (lf 16846119067) (lf 3244411) (lf 115454224187425))) (node (node (node (lf 43433863553039) (lf 1107962482066276364) (lf 43433863553039) (lf 43433863553039)) (node (lf 8389107765) (lf 891802893421166628) (lf 8389107765) (lf 8389107765)) (lf 16175186096) (lf 837761900606865448)) (node (node (lf 981871590655615122) (lf 8781397854696597929998) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 113263121064130) (lf 1107993268392067114) (lf 113263121064130) (lf 113263121064130)) (lf 140204578889967) (lf 1144016570873266234)) (node (node (lf 97318121808009) (lf 115454224187412) (lf 97318121808009) (lf 97318121808009)) (node (lf 120410819158163) (lf 9002956971651933814852) (lf 120410819158163) (lf 120410819158163)) (lf 3522881) (lf 6641539521041959993372)) (node (node (lf 168228903354419) (lf 9224254827052323602458) (lf 168228903354419) (lf 168228903354419)) (lf 2089179) (lf 878288798419763216) (lf 693629112224530440))) (node (node (node (lf 97316511015053) (lf 891789699281633292) (lf 97316511015053) (lf 97316511015053)) (node (lf 4228341791) (lf 9003083054849314373668) (lf 4228341791) (lf 4228341791)) (lf 1135043461982863540) (lf 963864889196724268)) (node (node (lf 1288063580436160526) (lf 78072573739022) (lf 1288063580436160526) (lf 1288063580436160526)) (node (lf 6107553867) (lf 1071972167417741354) (lf 6107553867) (lf 6107553867)) (lf 3178761) (lf 1080977171206242382)) (node (node (lf 59926403964941) (lf 111057922768916) (lf 59926403964941) (lf 59926403964941)) (node (lf 16376307922) (lf 9224480031222948347974) (lf 16376307922) (lf 16376307922)) (lf 3162451) (lf 7896017198347805163550)) (node (node (lf 1098981675520925860) (lf 9002956948562189631514) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 133056612024482) (lf 783715955561054232) (lf 1098953083654602760))))) (node (node (node (node (node (lf 1597587) (lf 639588115719241740) (lf 1597587) (lf 1597587)) (node (lf 31339772796967) (lf 1125984577426128922) (lf 31339772796967) (lf 31339772796967)) (lf 958501) (lf 927848735823216664)) (node (node (lf 1269907) (lf 9076707888363561631756) (lf 1269907) (lf 1269907)) (node (lf 8523341855) (lf 891803990382428198) (lf 8523341855) (lf 8523341855)) (lf 69827109511223) (lf 1144008874291871788)) (node (node (lf 10671579279) (lf 7453367389375915655182) (lf 10671579279) (lf 10671579279)) (node (lf 1053962173263995074) (lf 134148204101674) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 3244301) (lf 981901277938794580)) (node (node (lf 103365905588388) (lf 738675004102967322) (lf 103365905588388) (lf 103365905588388)) (node (lf 1540295949653041234) (lf 1107996566927278154) (lf 1540295949653041234) (lf 1540295949653041234)) (lf 3342675) (lf 8043735281518988918842))) (node (node (node (lf 122893) (lf 7231817308207136849932) (lf 122893) (lf 122893)) (node (lf 12416639129) (lf 891802890870800420) (lf 12416639129) (lf 12416639129)) (lf 68727060930605) (lf 1116982328255512604)) (node (node (lf 14429905049) (lf 6125012664882062114830) (lf 14429905049) (lf 14429905049)) (node (lf 1564861) (lf 9002893904764476096550) (lf 1564861) (lf 1564861)) (lf 2056315) (lf 900818892459933748)) (node (node (lf 99517413531813) (lf 9224317870850037137422) (lf 99517413531813) (lf 99517413531813)) (node (lf 12322920481182758551566) (lf 945864778902454322) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 3473695) (lf 1135043456478969976)) (node (node (lf 131404458745999) (lf 8781397861293667696666) (lf 131404458745999) (lf 131404458745999)) (lf 51133398278219) (lf 3457393) (lf 90162772344865))) (node (node (node (lf 95118293082253) (lf 9224110704167666089996) (lf 95118293082253) (lf 95118293082253)) (node (lf 138001394393243) (lf 1125990074983792676) (lf 138001394393243) (lf 138001394393243)) (lf 140203773485231) (lf 954870333990141982)) (node (node (lf 50029859676187) (lf 738668411462385678) (lf 50029859676187) (lf 50029859676187)) (node (lf 954875284611965122) (lf 7248166954) (lf 954875284611965122) (lf 954875284611965122)) (lf 139105067245757) (lf 981891933365026870)) (node (node (lf 31338833174565) (lf 1098968476816801812) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436465169) (lf 7453376426261984362564) (lf 5436465169) (lf 5436465169)) (lf 3277107) (lf 7600761203478323494936)) (node (node (lf 11879702701) (lf 909811792090644506) (lf 11879702701) (lf 11879702701)) (lf 1126020317460381850) (lf 3359103) (lf 945863679390810145))) (node (node (node (lf 113811198713999) (lf 1125976880844259340) (lf 113811198713999) (lf 113811198713999)) (node (lf 12685107357) (lf 9002920925262728740900) (lf 12685107357) (lf 12685107357)) (lf 16577880275) (lf 963862690173468712)) (node (node (lf 85837127663781805736280076) (lf 891790796242894862) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 48933166964805) (lf 1071965570347876394) (lf 48933166964805) (lf 48933166964805)) (lf 140204310388927) (lf 963880282359513160)) (node (node (lf 11879653513) (lf 137447141097492) (lf 11879653513) (lf 11879653513)) (node (lf 1744981) (lf 1126007667170312260) (lf 1744981) (lf 1744981)) (lf 3227975) (lf 9298113862040845713436)) (node (node (lf 31339638579221) (lf 9002902905366661087258) (lf 31339638579221) (lf 31339638579221)) (lf 2089167) (lf 837759150552727568) (lf 882780298319052808)))) (node (node (node (node (lf 1188972293469110281) (lf 7748272099076415275020) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 135802102669479) (lf 9224480007033692536858) (lf 135802102669479) (lf 135802102669479)) (lf 16174882985) (lf 1144021517937393688)) (node (node (lf 46732801155093) (lf 9224317869750525509644) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819292335) (lf 1098969576328478758) (lf 12819292335) (lf 12819292335)) (lf 140204444672183) (lf 900815593925050414)) (node (node (lf 12819095695) (lf 9002893891570336563214) (lf 12819095695) (lf 12819095695)) (node (lf 59929625468997) (lf 1126030756914511914) (lf 59929625468997) (lf 59929625468997)) (lf 3195157) (lf 1144030864524427348)) (node (node (lf 1433647) (lf 7453223280784909303834) (lf 1433647) (lf 1433647)) (node (lf 16577650899) (lf 1098993765584830546) (lf 16577650899) (lf 16577650899)) (lf 3473751) (lf 738667307118895116))) (node (node (node (lf 221199) (lf 8781343810401557757964) (lf 221199) (lf 221199)) (node (lf 16711622837) (lf 1071946878649974820) (lf 16711622837) (lf 16711622837)) (lf 68726792233005) (lf 774708756708950046)) (node (node (lf 100066162573458) (lf 7748326143371455447054) (lf 100066162573458) (lf 100066162573458)) (node (lf 1548465) (lf 909818391442309158) (lf 1548465) (lf 1548465)) (lf 69827243499579) (lf 954870335466537012)) (node (node (lf 98967590576290) (lf 9003083042754686468110) (lf 98967590576290) (lf 98967590576290)) (node (lf 113813078204559) (lf 945866977925742642) (lf 113813078204559) (lf 113813078204559)) (lf 3162407) (lf 5829855753602429288464)) (node (node (lf 1071961176731410574) (lf 84665751126042) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 67626072629275) (lf 3252619) (lf 1107975676205760545))) (node (node (node (lf 94568470151309) (lf 882782497342308364) (lf 94568470151309) (lf 94568470151309)) (node (lf 137451571470490) (lf 882795694166409252) (lf 137451571470490) (lf 137451571470490)) (lf 1144046262788145326) (lf 1080953531370700830)) (node (node (lf 6107389979) (lf 747675606287958030) (lf 6107389979) (lf 6107389979)) (node (lf 1630279) (lf 137447141163050) (lf 1630279) (lf 1630279)) (lf 16980541628) (lf 927843788759089210)) (node (node (lf 89462576903014139050622984) (lf 945847186716147732) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 7583965201) (lf 7748542345840383574084) (lf 7583965201) (lf 7583965201)) (lf 3359035) (lf 6346391613663047041048)) (node (node (lf 11879686313) (lf 1107970178647736346) (lf 11879686313) (lf 11879686313)) (lf 8389369941) (lf 3473791) (lf 1098993765584617505))) (node (node (node (lf 113261375783055) (lf 882782500026875916) (lf 113261375783055) (lf 113261375783055)) (node (lf 16980091061) (lf 8781596025174830497828) (lf 16980091061) (lf 16980091061)) (lf 68727597867061) (lf 1144006675268616232)) (node (node (lf 12617752730) (lf 1071934784022069262) (lf 12617752730) (lf 12617752730)) (node (lf 13490512069) (lf 945866977925742634) (lf 13490512069) (lf 13490512069)) (lf 1056889) (lf 1144024267454660680)) (node (node (lf 3154485291) (lf 107759387836436) (lf 3154485291) (lf 3154485291)) (node (lf 46734814781461) (lf 9224471022924181962820) (lf 46734814781461) (lf 46734814781461)) (lf 3424585) (lf 7600815249972386922526)) (node (node (lf 64324987412517) (lf 909811794372542490) (lf 64324987412517) (lf 64324987412517)) (lf 663585) (lf 954852740864573456) (lf 1071931485487185928)))) (node (node (node (node (lf 92919001391241) (lf 9076437672385918910476) (lf 92919001391241) (lf 92919001391241)) (node (lf 16577454263) (lf 7305658340891777351716) (lf 16577454263) (lf 16577454263)) (lf 16107765928) (lf 783715955829489692)) (node (node (lf 10182981059645553180693) (lf 1125976880844734476) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 17114325167) (lf 909818389160411174) (lf 17114325167) (lf 17114325167)) (lf 1144050661371592886) (lf 954870335063883822)) (node (node (lf 270353) (lf 8781541969884674048014) (lf 270353) (lf 270353)) (node (lf 112713499443340) (lf 909834881834975282) (lf 112713499443340) (lf 112713499443340)) (lf 3326229) (lf 1080981569252753494)) (node (node (lf 61026049810471) (lf 9076536759274302636058) (lf 61026049810471) (lf 61026049810471)) (node (lf 16577650887) (lf 1126034055449444460) (lf 16577650887) (lf 16577650887)) (lf 3473761) (lf 78068144414734))) (node (node (node (lf 614427) (lf 738667307521572876) (lf 614427) (lf 614427)) (node (lf 34638576115755) (lf 882795691481907236) (lf 34638576115755) (lf 34638576115755)) (lf 62129856700463) (lf 810737553727979550)) (node (node (lf 117659959279762) (lf 9224065669270903930894) (lf 117659959279762) (lf 117659959279762)) (node (lf 1630403) (lf 9002956955159259398182) (lf 1630403) (lf 1630403)) (lf 139105067032763) (lf 1135006073083625524)) (node (node (lf 161631833489447) (lf 84669643309076) (lf 161631833489447) (lf 161631833489447)) (node (lf 16040714439) (lf 1126010965704917042) (lf 16040714439) (lf 16040714439)) (lf 3309863) (lf 5829873768000938803216)) (node (node (lf 3288719401) (lf 945840589646413850) (lf 3288719401) (lf 3288719401)) (lf 14698569883) (lf 3449251) (lf 107756703268897))) (node (node (node (lf 1171471) (lf 76973062045708) (lf 1171471) (lf 1171471)) (node (lf 4094124077) (lf 9224254832549881741348) (lf 4094124077) (lf 4094124077)) (lf 13577380161132323012656) (lf 783718705078321192)) (node (node (lf 120409073885339) (lf 7453232281387094294542) (lf 120409073885339) (lf 120409073885339)) (node (lf 179226167328839) (lf 107759387836458) (lf 179226167328839) (lf 179226167328839)) (lf 14093889002893577470014) (lf 1080966176089964602)) (node (node (lf 11879653543) (lf 107756703268884) (lf 11879653543) (lf 11879653543)) (node (lf 185823237144659) (lf 9224281871739832057924) (lf 185823237144659) (lf 185823237144659)) (lf 3375425) (lf 8855148807692109463576)) (node (node (lf 16174686377) (lf 882790196608270362) (lf 16174686377) (lf 16174686377)) (lf 8389369885) (lf 878285499884830736) (lf 639585921125171208))) (node (node (node (lf 82209907429036952849072136) (lf 9224254819355742208012) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9298010295745849426076) (lf 1098968476817391652) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 139104933028021) (lf 900814494413422636)) (node (node (lf 1288047087694594062) (lf 891790796242960398) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 1663051) (lf 1107996566926999594) (lf 1663051) (lf 1663051)) (lf 3449251) (lf 1144026466477916236)) (node (node (lf 1417261) (lf 108858899480596) (lf 1417261) (lf 1417261)) (node (lf 134704470319301) (lf 9224317901636362715206) (lf 134704470319301) (lf 134704470319301)) (lf 3408207) (lf 6862999530218191224862)) (node (node (lf 134702591025317) (lf 9224281848650087874586) (lf 134702591025317) (lf 134702591025317)) (lf 1925283) (lf 878288798956634136) (lf 8781532959386884407304)))) (node (node (node (node (lf 92369178460297) (lf 6051225687487578062860) (lf 92369178460297) (lf 92369178460297)) (node (lf 8120639541) (lf 8781397866791225835556) (lf 8120639541) (lf 8120639541)) (lf 16846250187) (lf 918823944650850332)) (node (node (lf 12282175635) (lf 78068681179150) (lf 12282175635) (lf 12282175635)) (node (lf 1056831) (lf 7453367402570055188518) (lf 1056831) (lf 1056831)) (lf 113643749955258445950812216) (lf 1116988376039227438)) (node (node (lf 29140078370853) (lf 909805197302775822) (lf 29140078370853) (lf 29140078370853)) (node (lf 61028197556295) (lf 1098986069003108402) (lf 61028197556295) (lf 61028197556295)) (lf 3490077) (lf 1135026963804553306)) (node (node (lf 131403519221903) (lf 7305658335394219212826) (lf 131403519221903) (lf 131403519221903)) (lf 5973385289) (lf 3244399) (lf 115454224113684))) (node (node (node (lf 42333143965709) (lf 7748371178268217606156) (lf 42333143965709) (lf 42333143965709)) (node (lf 67623924883483) (lf 90167201644580) (lf 67623924883483) (lf 67623924883483)) (lf 140203907735787) (lf 900809546275553310)) (node (node (lf 12416393353) (lf 7231862345302922264590) (lf 12416393353) (lf 12416393353)) (node (lf 46734412161093) (lf 107756703334442) (lf 46734412161093) (lf 46734412161093)) (lf 2072701) (lf 927841589735833654)) (node (node (lf 100066833784994) (lf 891802890870751252) (lf 100066833784994) (lf 100066833784994)) (node (lf 1071970524325265550) (lf 134148204101682) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3244331) (lf 6420178585559972954128)) (node (node (lf 7583703085) (lf 1107970178647670810) (lf 7583703085) (lf 7583703085)) (lf 138003407855819) (lf 3391869) (lf 7248101409))) (node (node (node (lf 3154370575) (lf 1125976880844193804) (lf 3154370575) (lf 3154370575)) (node (lf 8389107757) (lf 9002902910864219226148) (lf 8389107757) (lf 8389107757)) (lf 16577896691) (lf 900812295390167080)) (node (node (lf 981886983818403986) (lf 9002758783581515202574) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 117661167575234) (lf 1126007667169984554) (lf 117661167575234) (lf 117661167575234)) (lf 17114816759) (lf 918844286085726280)) (node (node (lf 11879653541) (lf 7248101396) (lf 11879653541) (lf 11879653541)) (node (lf 8929206034056162730178) (lf 9224317900536851087428) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 3547567) (lf 6862999529118679597084)) (node (node (lf 168229171789875) (lf 7453376403172240179226) (lf 168229171789875) (lf 168229171789875)) (lf 1794207) (lf 756694357259911184) (lf 7453178234893030866952))) (node (node (node (lf 97316510998665) (lf 9002902897670079692812) (lf 97316510998665) (lf 97316510998665)) (node (lf 8523341883) (lf 9076870031144286797860) (lf 8523341883) (lf 8523341883)) (lf 1117027414004367540) (lf 981879287706239020)) (node (node (lf 10671579279) (lf 1071934784022134798) (lf 10671579279) (lf 10671579279)) (node (lf 129207314784459) (lf 1098993765584617514) (lf 129207314784459) (lf 129207314784459)) (lf 3211529) (lf 1117005968225271886)) (node (node (lf 59926403915789) (lf 1107996566926999572) (lf 59926403915789) (lf 59926403915789)) (node (lf 134154714497220) (lf 945866979670638666) (lf 134154714497220) (lf 134154714497220)) (lf 3195219) (lf 8043591150937750011934)) (node (node (lf 134153036562613) (lf 9224317877447106904090) (lf 134153036562613) (lf 134153036562613)) (lf 958573) (lf 878297595049787416) (lf 1125974681821478920))))) (node (node (node (node (node (lf 13020446866) (lf 7231763265011608305676) (lf 13020446866) (lf 13020446866)) (node (lf 34638307680295) (lf 9076870025646728658970) (lf 34638307680295) (lf 34638307680295)) (lf 565285) (lf 981891931351760920)) (node (node (lf 1728659) (lf 9224281840953506480140) (lf 1728659) (lf 1728659)) (node (lf 12819325111) (lf 909818389160345638) (lf 12819325111) (lf 12819325111)) (lf 69826975031351) (lf 810743601377476654)) (node (node (lf 12819095707) (lf 7748515294555805351950) (lf 12819095707) (lf 12819095707)) (node (lf 1053962173398212802) (lf 135247849947178) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 3457297) (lf 1080980469741125716)) (node (node (lf 96768634421388) (lf 738675004639838234) (lf 96768634421388) (lf 96768634421388)) (node (lf 1540295949653041222) (lf 1126010965705195594) (lf 1540295949653041222) (lf 1540295949653041222)) (lf 3391829) (lf 9298113888429124780108))) (node (node (node (lf 221197) (lf 7305604284502109274124) (lf 221197) (lf 221197)) (node (lf 16711622839) (lf 909817289648717860) (lf 16711622839) (lf 16711622839)) (lf 62129722466349) (lf 1134996726765027356)) (node (node (lf 12282224787) (lf 693632410759413774) (lf 12282224787) (lf 12282224787)) (node (lf 1564857) (lf 891803992932794406) (lf 1564857) (lf 1564857)) (lf 69827377979483) (lf 918833290969448500)) (node (node (lf 810742502202319010) (lf 1071934784022609934) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 12322920481182758518798) (lf 108858899480626) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 3490079) (lf 1144050655733727352)) (node (node (lf 855780697969049742) (lf 9002758790178584969242) (lf 855780697969049742) (lf 855780697969049742)) (lf 67626072694859) (lf 3482023) (lf 90163309215777))) (node (node (node (lf 112710479126669) (lf 747674506776330252) (lf 112710479126669) (lf 112710479126669)) (node (lf 138001528610971) (lf 7305793448880598712356) (lf 138001528610971) (lf 138001528610971)) (lf 1144046262788374734) (lf 963859941058854942)) (node (node (lf 50031738724379) (lf 8781388847497343172622) (lf 50031738724379) (lf 50031738724379)) (node (lf 112163609419970) (lf 130849266090026) (lf 112163609419970) (lf 112163609419970)) (lf 16980590836) (lf 1080963977066709046)) (node (node (lf 22542605918217) (lf 91262283989012) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436448841) (lf 891820485607211076) (lf 5436448841) (lf 5436448841)) (lf 3309875) (lf 7895909108658213191704)) (node (node (lf 11879702697) (lf 945840589646479386) (lf 11879702697) (lf 11879702697)) (lf 6241869909) (lf 3383707) (lf 1098986069003108385))) (node (node (node (lf 113811198828687) (lf 7305793435686459179020) (lf 113811198828687) (lf 113811198828687)) (node (lf 16980091067) (lf 9076707901557701165092) (lf 16980091067) (lf 16980091067)) (lf 16846315731) (lf 981877088682983464)) (node (node (lf 85837127663781805736230924) (lf 909805195020812302) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 40136939708425) (lf 1098987168514752554) (lf 40136939708425) (lf 40136939708425)) (lf 17114783935) (lf 981894680869027912)) (node (node (lf 12416524425) (lf 111055640870932) (lf 12416524425) (lf 12416524425)) (node (lf 48933972369477) (lf 9003083072441500418116) (lf 48933972369477) (lf 48933972369477)) (lf 3260743) (lf 6420223629252828135454)) (node (node (lf 33538661834789) (lf 9076689881661633511450) (lf 33538661834789) (lf 33538661834789)) (lf 1695903) (lf 900809545336029200) (lf 909801896485928968)))) (node (node (node (node (lf 1188989885655154697) (lf 639588120148426764) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 16577405111) (lf 747687700915863588) (lf 16577405111) (lf 16577405111)) (lf 16711753897) (lf 734173611149213724)) (node (node (lf 46732801187861) (lf 1071933684510982156) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819292319) (lf 1107976775717437478) (lf 12819292319) (lf 12819292319)) (lf 1144050661371822294) (lf 927837191689322542)) (node (node (lf 270367) (lf 9076680867865308987406) (lf 270367) (lf 270367)) (node (lf 100344827939109294114897932) (lf 1108019656671526954) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 3227925) (lf 1144030866671910996)) (node (node (lf 26941189349415) (lf 7748371185964799000602) (lf 26941189349415) (lf 26941189349415)) (node (lf 16577650887) (lf 9224480037820018114642) (lf 16577650887) (lf 16577650887)) (lf 3391835) (lf 76968632786956))) (node (node (node (lf 352271) (lf 9076491715581447454732) (lf 352271) (lf 352271)) (node (lf 12416524441) (lf 1098968476816850980) (lf 12416524441) (lf 12416524441)) (lf 1957999) (lf 878296495940796446)) (node (node (lf 117658348617874) (lf 693632415188598798) (lf 117658348617874) (lf 117658348617874)) (node (lf 1515697) (lf 8781559997477323096102) (lf 1515697) (lf 1515697)) (lf 1702429936701104186) (lf 963869287243235380)) (node (node (lf 1368103) (lf 9076870019049658892302) (lf 1368103) (lf 1368103)) (node (lf 16040714443) (lf 111057922768946) (lf 16040714443) (lf 16040714443)) (lf 3211559) (lf 6346364587667236257808)) (node (node (lf 1071961176664227982) (lf 882790193923702810) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 12765696388745191309338) (lf 3277175) (lf 91262283989025))) (node (node (node (lf 112160656195725) (lf 891789696731267084) (lf 112160656195725) (lf 112160656195725)) (node (lf 137451705688218) (lf 8781532974780047196196) (lf 137451705688218) (lf 137451705688218)) (lf 1144045712696787118) (lf 1116982328389730334)) (node (node (lf 10404369013426501156891) (lf 747675606824828942) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 47834058006599) (lf 891820483057057834) (lf 47834058006599) (lf 47834058006599)) (lf 2089087) (lf 963872585778118714)) (node (node (lf 10920724719606218145800) (lf 1071947978161569812) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1728595) (lf 909834884116725828) (lf 1728595) (lf 1728595)) (lf 3391803) (lf 6420178589958019465240)) (node (node (lf 11879686289) (lf 7305793443383040573466) (lf 11879686289) (lf 11879686289)) (lf 6241820701) (lf 3506559) (lf 130849266565153))) (node (node (node (lf 113261375897743) (lf 8781532961585907662860) (lf 113261375897743) (lf 113261375897743)) (node (lf 12684992669) (lf 9002956954059747770404) (lf 12684992669) (lf 12684992669)) (lf 66528305913909) (lf 783720904101576748)) (node (node (lf 103364630364300) (lf 1107963581577904142) (lf 103364630364300) (lf 103364630364300)) (node (lf 13490512009) (lf 111057922768938) (lf 13490512009) (lf 13490512009)) (lf 1056881) (lf 954875282128011340)) (node (node (lf 3959791659) (lf 1098986069003108372) (lf 3959791659) (lf 3959791659)) (node (lf 64327135158293) (lf 7748542346939895201862) (lf 64327135158293) (lf 64327135158293)) (lf 3457353) (lf 7895963155152276619294)) (node (node (lf 64324987412501) (lf 8781559990880253329434) (lf 64324987412501) (lf 64324987412501)) (lf 12987084339227268874272) (lf 734172511369134104) (lf 1107960283043020808)))) (node (node (node (node (lf 110511187435657) (lf 9224011624975863758860) (lf 110511187435657) (lf 110511187435657)) (node (lf 16577388711) (lf 7453232293481722200100) (lf 16577388711) (lf 16577388711)) (lf 16644636840) (lf 810737553593761820)) (node (node (lf 1243039680132481045) (lf 9003083041655174840332) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 17114325151) (lf 1071947978161668134) (lf 17114325151) (lf 17114325151)) (lf 1144050111280234678) (lf 963865988708352046)) (node (node (lf 1351843) (lf 9076689875064563744782) (lf 1351843) (lf 1351843)) (node (lf 13758972044) (lf 945863679390810162) (lf 13758972044) (lf 13758972044)) (lf 3424537) (lf 1135024764781297750)) (node (node (lf 61026049810447) (lf 9224110711864247484442) (lf 61026049810447) (lf 61026049810447)) (node (lf 5973401685) (lf 1126035154961088620) (lf 5973401685) (lf 5973401685)) (lf 3514795) (lf 1071934784021995534))) (node (node (node (lf 614443) (lf 738667308058443788) (lf 614443) (lf 614443)) (node (lf 32439015923739) (lf 891802890870865956) (lf 32439015923739) (lf 32439015923739)) (lf 69826438094895) (lf 819744752982736926)) (node (node (lf 1253401) (lf 6125057700878335901710) (lf 1253401) (lf 1253401)) (node (lf 1663171) (lf 9224317884044176670758) (lf 1663171) (lf 1663171)) (lf 9372081034555501134042) (lf 1144013272338382900)) (node (node (lf 161631833538599) (lf 1098962979258581012) (lf 161631833538599) (lf 161631833538599)) (node (lf 13893165199) (lf 115455969345586) (lf 13893165199) (lf 13893165199)) (lf 3326247) (lf 7379400270195359711248)) (node (node (lf 7583703087) (lf 84669643440154) (lf 7583703087) (lf 7583703087)) (lf 16846119115) (lf 3187075) (lf 108856349114401))) (node (node (node (lf 25840603766799) (lf 1071933684510441484) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094124061) (lf 7453376408669798318116) (lf 4094124061) (lf 4094124061)) (lf 13577380161132188794928) (lf 810740302842593320)) (node (node (lf 120407194820755) (lf 7748380186566983991310) (lf 120407194820755) (lf 120407194820755)) (node (lf 118211393167559) (lf 1071964470836232234) (lf 118211393167559) (lf 118211393167559)) (lf 14093889002893577404478) (lf 1116994973108994106)) (node (node (lf 12416524455) (lf 108856349114388) (lf 12416524455) (lf 12416524455)) (node (lf 185823505580115) (lf 945863681135755332) (lf 185823505580115) (lf 185823505580115)) (lf 3440961) (lf 9297870665461944008728)) (node (node (lf 16174686353) (lf 8781532969282489057306) (lf 16174686353) (lf 16174686353)) (lf 1794263) (lf 734172510832263184) (lf 6051225685288554807304))) (node (node (node (lf 82209907429036952849055752) (lf 7453376395475658784780) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1564735) (lf 1107975676206350372) (lf 1564735) (lf 1564735)) (lf 139104664330421) (lf 918828892922937388)) (node (node (lf 1288063580436160538) (lf 909805195020877838) (lf 1288063580436160538) (lf 1288063580436160538)) (node (lf 50033081294923) (lf 1126010965704917034) (lf 50033081294923) (lf 50033081294923)) (lf 3482023) (lf 963883580894396494)) (node (node (lf 24741897609229) (lf 1098987168514752532) (lf 24741897609229) (lf 24741897609229)) (node (lf 134154714497220) (lf 1098987168515063878) (lf 134154714497220) (lf 134154714497220)) (lf 3440975) (lf 7379508364282998194206)) (node (node (lf 134702859460773) (lf 945840591391571994) (lf 134702859460773) (lf 134702859460773)) (lf 1990851) (lf 774708756306296856) (lf 7748542312855034740744)))) (node (node (node (node (lf 109961364504713) (lf 6125012663782550487052) (lf 109961364504713) (lf 109961364504713)) (node (lf 8120639513) (lf 9076545771971115532324) (lf 8120639513) (lf 8120639513)) (lf 137454927306954) (lf 927831143905607708)) (node (node (lf 14429659283) (lf 78072573493262) (lf 14429659283) (lf 14429659283)) (node (lf 466977) (lf 7748515307749944885286) (lf 466977) (lf 466977)) (lf 16712130805) (lf 1135002774548742190)) (node (node (lf 3557105701) (lf 8781559984283183562766) (lf 3557105701) (lf 3557105701)) (node (lf 43435743043599) (lf 1107993268392067122) (lf 43435743043599) (lf 43435743043599)) (lf 3359007) (lf 1144034163059310682)) (node (node (lf 105015105872015) (lf 7453232287984164061210) (lf 105015105872015) (lf 105015105872015)) (lf 8120901717) (lf 3285391) (lf 134148203487252))) (node (node (node (lf 42334217707533) (lf 738667311950757900) (lf 42334217707533) (lf 42334217707533)) (node (lf 94905178124558541550665770) (lf 1071946878650040356) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 132507192090799) (lf 918823944785068062)) (node (node (lf 12349284488) (lf 7305649321597894688782) (lf 12349284488) (lf 12349284488)) (node (lf 5704851525) (lf 108856349179946) (lf 5704851525) (lf 5704851525)) (lf 114852675792889672658288700) (lf 963870386754863158)) (node (node (lf 100067236438178) (lf 909817289648668692) (lf 100067236438178) (lf 100067236438178)) (node (lf 5436465229) (lf 135247849947186) (lf 5436465229) (lf 5436465229)) (lf 3162419) (lf 6862900443329807499280)) (node (node (lf 3288670225) (lf 1125984577425588250) (lf 3288670225) (lf 3288670225)) (lf 120410684874907) (lf 3416479) (lf 134148203560993))) (node (node (node (lf 43433863667727) (lf 882782497342373900) (lf 43433863667727) (lf 43433863667727)) (node (lf 8389107741) (lf 7748542328248197529636) (lf 8389107741) (lf 8389107741)) (lf 16846332147) (lf 918826693899681832)) (node (node (lf 981886983952621714) (lf 9076545759876487626766) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 117661570228418) (lf 909835981346619434) (lf 117661570228418) (lf 117661570228418)) (lf 140204578889919) (lf 918844288233209928)) (node (node (lf 101716168319113) (lf 130849266024468) (lf 101716168319113) (lf 101716168319113)) (node (lf 8929188018558074372242) (lf 1071964470836559940) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3178821) (lf 8043591149838238384156)) (node (node (lf 168229171806259) (lf 7748524308352129875994) (lf 168229171806259) (lf 168229171806259)) (lf 1761487) (lf 774708755769425936) (lf 693629116653715464))) (node (node (node (lf 96766755192972) (lf 909804097791148044) (lf 96766755192972) (lf 96766755192972)) (node (lf 4228309023) (lf 9224480012531250675748) (lf 4228309023) (lf 4228309023)) (lf 1135041812513849524) (lf 1080958479508570156)) (node (node (lf 12819095707) (lf 1098956382189010958) (lf 12819095707) (lf 12819095707)) (node (lf 129207314800843) (lf 1108000964973576234) (lf 129207314800843) (lf 129207314800843)) (lf 3227913) (lf 1135020366734786638)) (node (node (lf 97318390243469) (lf 134148204101652) (lf 97318390243469) (lf 97318390243469)) (node (lf 16376307908) (lf 8781596046065551425610) (lf 16376307908) (lf 16376307908)) (lf 3227987) (lf 7527109346167288709164)) (node (node (lf 134152768102564) (lf 1071941381092376602) (lf 134152768102564) (lf 134152768102564)) (lf 892997) (lf 837759151089598488) (lf 5682236762817187397644))))) (node (node (node (node (node (lf 1122313) (lf 7305550241306580729868) (lf 1122313) (lf 1122313)) (node (lf 65424633258023) (lf 9224443978236673507354) (lf 65424633258023) (lf 65424633258023)) (lf 16712081609) (lf 1135014318682636312)) (node (node (lf 14161240211) (lf 945832894810177548) (lf 14161240211) (lf 14161240211)) (node (lf 12819325103) (lf 945847186716180518) (lf 12819325103) (lf 12819325103)) (lf 1684412239320891446) (lf 819750800632234030)) (node (node (lf 12819095695) (lf 882783599538503694) (lf 12819095695) (lf 12819095695)) (node (lf 1679437) (lf 137447141638186) (lf 1679437) (lf 1679437)) (lf 3490065) (lf 1117009266760155220)) (node (node (lf 103365905588364) (lf 7231862351899992031258) (lf 103365905588364) (lf 103365905588364)) (node (lf 14430134471) (lf 9076870052035007725642) (lf 14430134471) (lf 14430134471)) (lf 3359063) (lf 74769609531400))) (node (node (node (lf 352269) (lf 7748326142271943819276) (lf 352269) (lf 352269)) (node (lf 12416622761) (lf 945846087204552740) (lf 12416622761) (lf 12416622761)) (lf 8389501005) (lf 1144003926019784732)) (node (node (lf 14429708435) (lf 7305604285601620901902) (lf 14429708435) (lf 14429708435)) (node (lf 1564849) (lf 8781541983078813581350) (lf 1564849) (lf 1564849)) (lf 69827377979451) (lf 927840490224205876)) (node (node (lf 94569275629730) (lf 1098956382189486094) (lf 94569275629730) (lf 94569275629730)) (node (lf 13893198023) (lf 1071965570347876402) (lf 13893198023) (lf 13893198023)) (lf 3522847) (lf 1144052854756982908)) (node (node (lf 1071961176731410598) (lf 9076545766473557393434) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 50033349713947) (lf 3506545) (lf 891802890870751265))) (node (node (node (lf 112711552868493) (lf 8781397853597086302220) (lf 112711552868493) (lf 112711552868493)) (node (lf 104466222637210) (lf 7453367401470543560740) (lf 104466222637210) (lf 104466222637210)) (lf 1144046262788374702) (lf 981874339568369694)) (node (node (lf 3959676955) (lf 9002749776382260445198) (lf 3959676955) (lf 3959676955)) (node (lf 116561655931074) (lf 134148203626538) (lf 116561655931074) (lf 116561655931074)) (lf 139105000128700) (lf 1144014371850010678)) (node (node (lf 26940786663433) (lf 882796790993436692) (lf 26940786663433) (lf 26940786663433)) (node (lf 7583965257) (lf 8781541999571487998020) (lf 7583965257) (lf 7583965257)) (lf 3326259) (lf 8043483061248158040088)) (node (node (lf 11879702673) (lf 84669643505690) (lf 11879702673) (lf 11879702673)) (lf 6241869901) (lf 3408255) (lf 1071965570347876385))) (node (node (node (lf 95668115996815) (lf 7453367388276404027404) (lf 95668115996815) (lf 95668115996815)) (node (lf 12685058221) (lf 9224281854147646013476) (lf 12685058221) (lf 12685058221)) (lf 2007157) (lf 1080956280485314600)) (node (node (lf 103914386186381) (lf 945833992576647182) (lf 103914386186381) (lf 103914386186381)) (node (lf 12101460473106039095304) (lf 1107994367903711274) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 1056895) (lf 1080973872671359048)) (node (node (lf 6789194545579406164104) (lf 7248166932) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 51132995625029) (lf 9224444001326417690692) (lf 51132995625029) (lf 51132995625029)) (lf 3293511) (lf 6862945487022662680606)) (node (node (lf 33538661834773) (lf 9224263834251578359834) (lf 33538661834773) (lf 33538661834773)) (lf 2089119) (lf 918823943845543952) (lf 945830694041763848)))) (node (node (node (node (lf 1188989886728896521) (lf 8781289767206029213708) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 12819292327) (lf 747687701452734500) (lf 12819292327) (lf 12819292327)) (lf 16644964552) (lf 878288799225069596)) (node (node (lf 1243022086335823893) (lf 1098955282677858316) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 17114325175) (lf 1125991174495354918) (lf 17114325175) (lf 17114325175)) (lf 1144050661371822262) (lf 927848737299611694)) (node (node (lf 270365) (lf 9224254820455253835790) (lf 270365) (lf 270365)) (node (lf 112713566560397) (lf 1126035154961088554) (lf 112713566560397) (lf 112713566560397)) (lf 3277077) (lf 981902377450422358)) (node (node (lf 61026184060967) (lf 738675008532152346) (lf 61026184060967) (lf 61026184060967)) (node (lf 1761479) (lf 1099009158747635820) (lf 1761479) (lf 1761479)) (lf 3318163) (lf 891789696731193356))) (node (node (node (lf 614415) (lf 9224065668171392303116) (lf 614415) (lf 614415)) (node (lf 16711622809) (lf 1107975676205809700) (lf 16711622809) (lf 16711622809)) (lf 69826572574799) (lf 783715955963707422)) (node (node (lf 117659959230610) (lf 8781343811501069385742) (lf 117659959230610) (lf 117659959230610)) (node (lf 104466222612656) (lf 9224281855247157641254) (lf 104466222612656) (lf 104466222612656)) (lf 1702428837122097210) (lf 981883685752750132)) (node (node (lf 30239724216359) (lf 9224443971639603740686) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893197967) (lf 1071967769371164722) (lf 13893197967) (lf 13893197967)) (lf 3227943) (lf 6420151563962208682000)) (node (node (lf 1450033) (lf 891797393312661530) (lf 1450033) (lf 1450033)) (lf 14698569931) (lf 3342711) (lf 1071947978161569825))) (node (node (node (lf 112161729937549) (lf 909804095509184524) (lf 112161729937549) (lf 112161729937549)) (node (lf 1548349) (lf 9002893903664964468772) (lf 1548349) (lf 1548349)) (lf 1974385) (lf 1134996726899245086)) (node (node (lf 87421711769747) (lf 7231871352502177021966) (lf 87421711769747) (lf 87421711769747)) (node (lf 179225630408775) (lf 909834881834975274) (lf 179225630408775) (lf 179225630408775)) (lf 69827243729007) (lf 981886984287633466)) (node (node (lf 92919941079177) (lf 1098969576328445972) (lf 92919941079177) (lf 92919941079177)) (node (lf 50033618231379) (lf 9002920942854914785348) (lf 50033618231379) (lf 50033618231379)) (lf 3506491) (lf 6641539518842936737816)) (node (node (lf 16174686381) (lf 7453367395972985421850) (lf 16174686381) (lf 16174686381)) (lf 8389369933) (lf 3539327) (lf 7453115184498247565320))) (node (node (node (lf 1187857) (lf 9002893890470824935436) (lf 1187857) (lf 1187857)) (node (lf 16980091053) (lf 9224317882944665042980) (lf 16980091053) (lf 16980091053)) (lf 68727329169461) (lf 810742501865848876)) (node (node (lf 12617752716) (lf 1125977980355821582) (lf 12617752716) (lf 12617752716)) (node (lf 13490495625) (lf 1071967769371164714) (lf 13490495625) (lf 13490495625)) (lf 3219847) (lf 1080976071694614604)) (node (node (lf 3959808043) (lf 1126007667169984532) (lf 3959808043) (lf 3959808043)) (node (lf 64327135043605) (lf 909835983628353606) (lf 64327135043605) (lf 64327135043605)) (lf 3457357) (lf 6641611579735509680158)) (node (node (lf 64324987297813) (lf 9002920919765170602010) (lf 64324987297813) (lf 64324987297813)) (lf 1990891) (lf 878287699444989976) (lf 1125974681820938248)))) (node (node (node (node (lf 110512261177481) (lf 909804095509004300) (lf 110512261177481) (lf 110512261177481)) (node (lf 1107989974287311014) (lf 7748380198661611896868) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 16846282987) (lf 837759151358033948)) (node (node (lf 1243039680132513813) (lf 9076897039547911536652) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 9371806279240076607646) (lf 1107976775717503014) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 2039929) (lf 981880387217866798)) (node (node (lf 1368227) (lf 9224263827654508593166) (lf 1368227) (lf 1368227)) (node (lf 13758922892) (lf 107759387836466) (lf 13758922892) (lf 13758922892)) (lf 3244315) (lf 1144031964036055126)) (node (node (lf 61026049777679) (lf 747682203357724698) (lf 61026049777679) (lf 61026049777679)) (node (lf 5973401673) (lf 9224480053213180903534) (lf 5973401673) (lf 5973401673)) (lf 3539297) (lf 2818842644))) (node (node (node (lf 1155085) (lf 7305649320498383061004) (lf 1155085) (lf 1155085)) (node (lf 67623924949035) (lf 909817289648783396) (lf 67623924949035) (lf 67623924949035)) (lf 1648379043718479918) (lf 837759151492251678)) (node (node (lf 10330573028833030774804) (lf 738668407033200654) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1728707) (lf 1071947978162143270) (lf 1728707) (lf 1728707)) (lf 9372081034555501134010) (lf 837769597188259894)) (node (node (lf 100617059377319) (lf 90162772344852) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405532684431) (lf 1126015363751493682) (lf 131405532684431) (lf 131405532684431)) (lf 3424553) (lf 7600761199080276983824)) (node (node (lf 3288703017) (lf 1071941381091835930) (lf 3288703017) (lf 3288703017)) (lf 14698504347) (lf 3219847) (lf 111055640805409))) (node (node (node (lf 43432789811215) (lf 1098955282677317644) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094074925) (lf 7748524313849688014884) (lf 4094074925) (lf 4094074925)) (lf 16175194289) (lf 819747502097350696)) (node (node (lf 837756402579759250) (lf 747675610717143054) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 963883583378350274) (lf 1098986069003108394) (lf 963883583378350274) (lf 963883583378350274)) (lf 14093889002893308969022) (lf 1135009371618508858)) (node (node (lf 11342766217) (lf 111055640805396) (lf 11342766217) (lf 11342766217)) (node (lf 185823505596499) (lf 8781596042767016542276) (lf 185823505596499) (lf 185823505596499)) (lf 3506497) (lf 9371657641756916432920)) (node (node (lf 32439284441139) (lf 9076680874462378754074) (lf 32439284441139) (lf 32439284441139)) (lf 1794255) (lf 734173610343907344) (lf 6125012661583527231496))) (node (node (node (lf 79724190736521) (lf 7748524300655548481548) (lf 79724190736521) (lf 79724190736521)) (node (lf 4228341807) (lf 1125990074984267812) (lf 4228341807) (lf 4228341807)) (lf 1135043461982863572) (lf 927836092177694764)) (node (node (lf 10551816850933027127310) (lf 945833992576712718) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 5302231115) (lf 115455969345578) (lf 5302231115) (lf 5302231115)) (lf 3547567) (lf 981897979403911246)) (node (node (lf 59926403964965) (lf 945866977925742612) (lf 59926403964965) (lf 59926403964965)) (node (lf 14295908548) (lf 1126008766681940038) (lf 14295908548) (lf 14295908548)) (lf 3457359) (lf 7600869293167915466782)) (node (node (lf 103366442524836) (lf 8781596019677272358938) (lf 103366442524836) (lf 103366442524836)) (lf 1990819) (lf 878296495538143256) (lf 945830695786921992)))) (node (node (node (node (lf 109962438246537) (lf 693631311247785996) (lf 109962438246537) (lf 109962438246537)) (node (lf 12416639157) (lf 90163309264932) (lf 12416639157) (lf 12416639157)) (lf 8389533805) (lf 963859940924637212)) (node (node (lf 12282224793) (lf 1098956382188765198) (lf 12282224793) (lf 12282224793)) (node (lf 401441) (lf 882796793678037030) (lf 401441) (lf 401441)) (lf 16712130745) (lf 1144009973803499566)) (node (node (lf 3557138469) (lf 945833994321805326) (lf 3557138469) (lf 3557138469)) (node (lf 61028197556239) (lf 1126007667169984562) (lf 61028197556239) (lf 61028197556239)) (lf 3408159) (lf 1135039058432458864)) (node (node (lf 131404458746023) (lf 7748380193164053757978) (lf 131404458746023) (lf 131404458746023)) (lf 8120901657) (lf 3375473) (lf 738675003700289562))) (node (node (node (lf 42334217805837) (lf 8781388846397831544844) (lf 42334217805837) (lf 42334217805837)) (node (lf 94905178124558541550665754) (lf 1098968476816916516) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 140203907735727) (lf 927831144039825438)) (node (node (lf 1269787) (lf 7453223274187839537166) (lf 1269787) (lf 1269787)) (node (lf 1459212463857270853) (lf 111055640870954) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 114852675792889672121417788) (lf 963877534855512118)) (node (node (lf 1384489) (lf 945846087204503572) (lf 1384489) (lf 1384489)) (node (lf 5436465225) (lf 137447141638194) (lf 5436465225) (lf 5436465225)) (lf 3195187) (lf 5829873772398985314328)) (node (node (lf 7583703081) (lf 882790193923768346) (lf 7583703081) (lf 7583703081)) (lf 138003407855771) (lf 3441021) (lf 135247849406497))) (node (node (node (lf 96217938927759) (lf 76973062111244) (lf 96217938927759) (lf 96217938927759)) (node (lf 12685107381) (lf 909817291930681380) (lf 12685107381) (lf 12685107381)) (lf 16443662547) (lf 927833893154439208)) (node (node (lf 1286173) (lf 78068681359374) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 945864778902454314) (lf 1646665) (lf 1646665)) (lf 17114816751) (lf 927851485340483656)) (node (node (lf 12416524453) (lf 134148203560980) (lf 12416524453) (lf 12416524453)) (node (lf 8929206032956583854226) (lf 1098986069003436100) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 3162439) (lf 7822338307344378200092)) (node (node (lf 1482805) (lf 891797395863027738) (lf 1482805) (lf 1482805)) (lf 2089175) (lf 783715955024183312) (lf 9224065665972369047560))) (node (node (node (lf 96766755192968) (lf 8781559983183671934988) (lf 96766755192968) (lf 96766755192968)) (node (lf 4228243487) (lf 91262820892710) (lf 4228243487) (lf 4228243487)) (lf 2023543) (lf 1116987276527599660)) (node (node (lf 1302683) (lf 1107963581577969678) (lf 1302683) (lf 1302683)) (node (lf 981897982156300482) (lf 1126015363751493674) (lf 981897982156300482) (lf 981897982156300482)) (lf 3260681) (lf 1144027565989544014)) (node (node (lf 103915460010125) (lf 137447141638164) (lf 103915460010125) (lf 103915460010125)) (node (lf 1761367) (lf 9076743951245441122378) (lf 1761367) (lf 1761367)) (lf 3277139) (lf 8043618184630142189620)) (node (node (lf 134153036538020) (lf 1098962979259252762) (lf 134153036538020) (lf 134153036538020)) (lf 892965) (lf 878304192119652376) (lf 6051171644292049518604))))))
set_option maxRecDepth 524288 in
private def p20782 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32a6654845299830c3c2cb4bef85062fba65fc28309a932f62e184d4997701dc00e4cb986fe169e10085a6996f133c6104cb5877a0c0a659c30f060132c607780d6995f081c60a4cad829e049a643c13f190d32ae34f842f0d3132a62d185ca994f072422c4ca58032328e11680bc994311941df808706bd327e16f8412993b0a2c64dc223042d32660368069038e020264bc497090d30b661681d8992b02f40554c93840204ea648c41707f1323e1df808718d1310e0b98c4297f30adc5fc4c8d84ce070c1574c8b840e07624a7c369129d32260e78458990f077c0944c31973e30c2642c38105a12d661fd8b589907054409c4bdb97b61352640c44903aa01aa0afc15f18ff07cc0944c7d86fe0d4a63dc2ef058d31e625c84b518ef09942654c7587fa2922639c35b06fe30c41634c7185d215b41f64c6f80020fe2636ca9d03222412635c373059131a6232836098cf055409c4c6582aa082409d4c6381ce035a630cb9f1735231e1fd88c698bf105c619415382a604e262ec3fd1499316e0e381a698b30bac16c4c578a4a0a8262ac3fd1175314e292854e98a315dc1f64c4f85d60b6a508c3fd1421313610b8c4b844602b2624c353188f0b7c1b182c6988b01dc00f4c43827e049a620c14f024930fe16282c905be0d8c61ec2d117fb15841a94bf586c60d4a122c0fb00cd090e1218244811707640458352848b091415745bd834204e22dbc26f099516ce1b681ed180916ae15981151811169608a8be88b3b0acc6044595874e0d5a2c9c31d05a5164622885a307d9163e00a807e8aa312241ab84cd074212e2072c10f01c90c361e4830c893313ac24c40e3821e038a070c10f01c1134e27384d289ab139c26a44d189ce134224dc4eb093501d6089807480e3044c038445589da115205cc111017112f627484bc898313a426044bf89d212fa228c4ed08a114962ca85248a8f15442a345138aa2144a288c58f0a2114062c785008aef16942bb456f8b4a15ba2c4c5b30b1115ae2d9856a8b1b16f42c6454d8b7a1532287c59d0a1d140e2d5850289f716dc27d43ed8b260fb22abc59107d90a862ab82a097bb0ac400240f3821a03ca07ac10d01e903de08680f680e7044c03940f9821a03e22e0c2590b81089e1138bf4858b0ac41624301856a0c021aec2b706b90d6e15b835a85870ac416142db85660b6a16cc2b305b10d7e15b835e86c30adc1b04305856a0c1209cc11702710bfe15a82fe86070ad4181413b822e04ea09ec1170279049e08a8126824b0454092412b822a04aa2cbc2b117f915561368bdc829b053415085550a6f16cc29b455985420fb42cb855898770ffc5bd45538aa60a822adc2a10ab6156261cc0fb00d130de03b804e835b0e041d28bba835306a415381ac986b117c1fc4c3385622fa2618c2df05a130be23283f8985b2e7c29f4c2b84020dfc60a4c2987520d5a2c5c5770b4a162a2d6c2d3090e15942ce85ac886f0b4c21b859b0ac52efe5df81348b3716ac2cd4c27874e2ef2612c4cf184716ac2cd8438984312c42dc8356983f020c07d80b2983b020c07d80dc8b03163c2c083569837005c0344c19899e10e260bc0fb00d916662db8598982b2f1409a4c13839a01f2608c207046e04d429cc53902e1303e13884c888a713b42294c0d839a061a605c4070812007a186c2bb068a0c32282c3ed0a0a03e22e0c4e9079611bc26045a78a6a04ca283c5a70b2a141a072c3d301ca130428dc5c10b2a146a293c45b07f113de15983f8816f13dc29340898436043c1cf8089016d302604180048a2b16cc28a45c5814a0012072c25d01c9141628e859089eb13d4282451d8b8a14722d4c5b70b51301e0a78128980b0d4c601cba903b130060b0812897ff0e945e14129822a04a25fec2ef0589168e27a85a28adb16942b64bfb810a00122aec55d0abd16ee2de85ba978708dc5d545b5801e14ae29584f98b6a13e229ac53517860b425fcc08700092fde1d2835497eb072c091816685bb0acc16e4bf384d203aa5f7c3ed17de134a5f8c3ed09ae2fbe2e1859097db098c5f5c285055d2e6615682a517312fa622e83f897cf070c0c34be585820bc2163c2b1058d2f6e5ed82a097c7045408b816685930ac41644be1856600125efc461091916c611b81dc8b2f13dc2cb44f389e616c25eec04901d916162de858497b7154c2e1c5c50b852f6653783a714cd145e2d5851697af08e455d45498b6615225eac46107f12f4e15182a703052f4656183fb158d2f3e1428246979b0ac41fc4bcb87f6217a2a5c5c50a952f2624e849085af0acc16b44d789ce135a28cc5bd0a3116e62be859f8b5616e22c3c5c50b0d15c62cf85c50ae12efe5df82ce8acf163c2b34bc78a5214aa278c4f10a692f1629a82d3178713c42b444ef89de04d25e0c207174a2ee25dfc5670b1e14ca5dec38117770b4c1ab85618ac216dc2bd4bb9840e07725dbc2b5061e0b225dac55d0af114262da85089767081c1c08baa9763076c5d48354975f163c2c0457f8b3a15fa5d6c13f02652eae1ab81dd175316042c78544974f065c09a452d826613be29684ef0a7e07725d2c135173a14fa5d1c1d90a7e13bc29681328a5316d429445438b3a150a5d0c07700d515762da855c973f16dc2b0453b8b5614ea29cc539173b16dc2964b9b86360b4a5ccc1170349) (ReplayFast.packedGroup 6 0x37222d2c41b0b4937be676832b08360b741bf83530b06151c5dc82371bdb020c5014deb9ba637a61fe803112b50b5616a83fd160a00c46f04de7965e0ff45448083006226826f2c3a9196d378e04189b49bc3020c5004ddf810627aa555c3fd155502764da819313f9008669a8161013a00826d4c45b1b51297e1fe8a5e9013009c40445138a260d4a6b1cd6303b137761fe8a889bb7101452e4dd984722c1a6eac3fd1bb12fd61bf8bf49ba70ff449945878b0e0e126e8c1e906d634ca6afc083134122762008b8a85ab0b5412683fd113a0cac57b802d123d22761fe82d51ad200cc5bd437b80622bda16ac3fd0006000416a83f908c2116c1bd8ced113a00ac48dc401124d2276041878387fa37421bdc08307fa357c6e8837b1a66375401981ed17010dee2008b9285ab093404183fd0572000c0008dd31236106419582fd03fe372444e836b1bb608e41d4878305aa0dea6edc031160d22764ad802d113937264da802d1159246e6e9824d010637241fe891a9bb310044be491b883a0cdc0198aed005a246a6ebc03512b5375601989789ba7000c0008dab1b9f373c6e54dd1880227fa6e7c3fd1b2937360198aec9b97020c6e4c3fd1b392abe1d38aae9b8f07b46994dc5865609326e1c547191536a61bb8da885ab149c1f78dbf093a0b546e0c3e3091936fe24e8d1d1b7b10546ddc1d308b115661b383650ab136e620d83049b6f020c4cb4db5806a00bc4654db38106260a6d8c45b1b5136be26b8dad81f202de05b85ce9b57106c5ea4da9893a11ea643c133190e07626d3c49d0919369624e812b199a11e2641c23713512cbe641815102522cbc0934da3806a00bc473444b866e06842254d8f8836363a194c4190651368611a8239146130be20d8c2e94b707b452d4d9f83da07626cecd9313d5366e1b789589b3300cc0188abe9b2f00cc0188af09b2b00cc0188aec9b2700cc01a89b49b230f041814d8f876a36320a6c2190299363619383049b170a2c0d24d8984722ba26c3c19309dd33b61958cec9b0b020c4e14d83810626fa6c0c085010626326bfc085149135f604189909af7020c4c34d798106262a4fcc08513f135de0428ad09aeb055c2de4d73899612da6b8c10f0222023a6b7c08515ed35a60428d689adb2bdc04389b49ad7009c018882093f3020c4fc4d69810627d26b3c1ef1675359604189c69ac7142429e4d6180fa006a4afc36b12bd357e1b5836912f9257e1b4895e9abb0f041824d5b95b6276411a8b1e9ab301dc00d4d5780ee012a6aac0831261354e2b485831885354604189849267020c4994d4f85ca0b3a649c157192502560f680949a9b060c6a44d4b838e0aba6a4c0eb0095351e01a8033114935160e781d5009d0bb603f804a80430bb40104d4384be07e25d4c37f09211dfe5d483528ef70a4c247475d85ca0b423adc15702751d66669804e818b1d6c3ae8759018a1dea3aec0c90eb91d6e3ad877f01861dca6a0c26301d534fe1ee830499c30824670813a9a7b0a1c09e48fd851e113244fc8fb03d624aa44dc89b113e07a447e489b83d607bc44d4d3b82ae0082194c32919db33b41824d398326239a621c2d318860d5a69bc3bb18d20c1269ac2ed05b51f4e0a287d2975708e41d48baa9a6708e41d48bb09a630f541824d27839206922c8c1130b212fbe0868bee81cb097407241b5836a349a688c1151a2134be20b8bd48a37096c28d44518696114225ec3d30979342620b8d088497106c1254cd788c2335a68bc26d1a2d34b619081971829166e2cd852e9a57070c0d24d29845207ea229c1b508a5349e21984529a4b0714145813703491d76060875c9a470e0461f4d21866216e2228c1c108a116460e0834b0b21122626784889823064c6084d1f82c2049a68ec49d081d346e24e841097fb2ff41694caf870232ba68cc18b00cd33be65484d492870c3c6778cb2927324e44a1836b149d24e61b4836d12711f0611480bc8f571f040f587aa9a2f01240774d15839a0202689c21519d134460c286749a1f0fbc1b04d0d861e0bfa63cc41b18f131a61ee8c689a170dac1aa45b988320c12257c3550b7212ba1a8c2d30ac20d42684c4d90889341e16f813f082934160f481da9a07127423c4d01850603da25ec25d097933fe07d80831961062617682d8830b0614155818899fb07140e4841099f707041a5845299f3015413f80f899ef0fd40fa847904de04aa0bfc17d02fe0aba225c2dd07be112a180c41906620c0267ac20f027932360a78c83025232b4597c13b0516087c64648f591ea2cbc18f832116412cbe597831d164d23d647d88f3063623d2679c1c700c601f2678c30119df0f5c1814ced87aa0b72675c15d025133a60d0813c99cf049c133812899cb0e941ab4ce3802602f2670c22d0155337e1eb83dd06c133761dd8c688273055c09c4cdb83aa116266cc3e507ce1132289c5130b05335e26c848c99ab01dc61b804d19a709b40754cd1888a018c2234ccf8846333a231c41717d10e2e042838b08c60d7228dc3d3007e10ac071851b097d333e0dd8450999b09bc2644ccb845e02f2664c0bd0b2e0df2126c39305b9092e1dd83028417014402681cd00fd05560aa820b027507fe12582a3049907f60ff82a903f9331e023801e998b0ad40024c4387420c641824171988605c2661c1170009)) (q (ReplayFast.packedGroup 6 0x17441074aaf8222043c089810d0e7e1cac0228d17002e2abc093874b0e921d3c08d87a297b304440878113021a027404180a501361ecc39f872b05920114074414f8222043c086814f17b2020c052809b01d21cfa5ecc2010f62358c088810f04021ec460381df03b22f643cb4c0795661ee43d88115190e1efc6038e4f0f59053e0a787b0841f044408985d30009053e1008dc70412083c0a78d638f46358c3cb414f829e39460bf81269b8f2acc3dc8c870f7e08043d68dc701361e5c6b187a3022a393e21c8be10f69371e64387bf0f5a2acc3dc8111021e04341008dc70f2e358c3d18115087237b43da80430566171439f4dc78222044c086872b00360a346fa4c87840208543d887ad190e1e5a55cc26d055e072c55c4c879ac61e8c0ce850b0a222e742a28c869ac707a46b1819c99eb03445f5c263179d2f662a2851101252ae60e6801a95672acc3d882b7010a1e5c0f48dd30f452ad63dd83fd0f652ace3d882010f2e04440878d63011d2abe13480ee9547087c5f54923832604c248cc36d1b8d067e0cf8cf48277085409d48ab915624641d58922953b2a7455183a707522d4a551cb5b07562d2a54ec9d913a20e944e749a3934626544c683a51315268e5ec83ab075229724a7cab913460eac556494b92962ad44cf83ab1551252e4a583a9074a26724a5caaf1351251e4a58a9d15460db44a3494b9566253c4a54ab386de0dac5594e4d84a2392e10c85529c93117c1af4e47851607241574e4588be0dcc1ae4e419c8211da601c2011805390e3788d1108461bba720c26b03ed38fe146821695130ffc5444e3d87c60c1271dc1171512045c08a83ff141938e61ef84b89c6f0f541af4e3584722a3a719c6a30d4e0b343564e3187ca02ca717c0d707b6036a716c30f058938ae56a819715012ac60c88195156138a634c866d08461a726cdc3691b35389e0c8819715891f7e11b87de9c4b0ff443c4e2387fa1fa270fc3fd0fa1386e195877e9c1f008c419459189da16425f7c4e717dd30be15a8c2e9b3b36546ce4d37883634da072c4e901c9351e0178d46836b0d040da4e0b917a37ee0168a229be30edc1824ded825637ec0934dab856a36aa6f5c261048d37a6018802b1195377e1fe8b749ba704540024dcb856a045c20d8be89b230e9c5c44d5f80622bd2504c1171989278619582dc82a3020c504409d813a36446e5409d813a36440a8409d9bbe2cbc4f08ddf1ba60dac6c883fd013a10e46af409d8002000c04e841b1b220ff45ea8de093c336444f04ddf813a106c6c88003000210145f48df09ba7374c6c8c3fd006236426e7c033157d36466c88ac2958f100c5634dcd880a28d26c8c3fd006237341fe8deb165e00c4707809d083637ac6f4836b000600045ea8a8908722c126b2c381145d35760188a2299270ff452c4bad857a32124f2c31917f9278e2b285690a86229e2788539991614e45dc45618ac20b423ebc41b1b211dfe20d8d5c83c70ff4570409d83c602741fe8dec88730e0421c83530af6160c5ce85470a72322a2a5c54b048102760f1809d02a30ff46b2409d83c6054470f8237080a0ff404e8599806a377a29dc19302e1027620c8dcf165e357c0b8808301390676087819c8a73077c0eb8bac833b04440484151833a387c11b8e1b06d6078c20283fd0802020c29d8539000600042cc85270efe0e041a9857b0b062e7c2a3875d03b6077c094816102a21f5a3bfcb2f134d166659789a48a7314e44c0838106a615ec2c18b9f0a8e1d7464981dc8a7708dc21c8003000227fc2938a008a73000c0008d7d0a4e264a21cc3810efe2ee20b8c43903be076c29f8541173a14ec0b88130887304a4095813f02e614e4098419d9c3e078c705819d006a38720cece0b03c6386c70f8237080a388400180010802020c4f18527165e27944cd802d1772229c29f85450b322ebc68583a1060a0c64198819d099e064c21c4e218106262270fc1e307fa378a649cc930fa9278670589e09c3b020c4ed49e187fa020c4ef4211810626ba0cec08313c104f6108819d0279386e0f18dd28aeb139c27484ac8983123c1ef8490896304fc20941e38062078c1fe8b0683c700c40f143518832149a0f1c1e31bfd079e1fe8a3a83c700c411c8e0f07520d3415c8e1308ce385c1b58d0b1a6612bc2bd857d0af2077c0f181e7173e167c284802b09620ff470d8381099e1d74019835105a20cfc17183230ae615d42dd8515098202e41e980909c3712ec582845b06ee11f270cc381196d340e22d8d029c2f0ff44ad4e158a3a03e2709c40107fa2c0a708c45b093a11da707c3fd1c1600c45704e0d874e2bd25b8c3a916e1382e1a68d6e9c13101451b4e0587fa3812703c401080a28fa702c4011675380e0e8807e9c0300d46ffc3fd158535be16a83fd1586020c01889c685ab0b546ff83fd1add37fe16a83fd006235a26fec031150d37ee0ef813f174537e604189ba9bef08dc5e04df58442085a6f9c3fd118529de1fe8a769be310046be4def800600042314a7587fa29d216ac2d51bcb37946f5c3fd080a00c45144de7810626026f2c3fd080a373e041898e974f081c5d34dc9883633b216acdcf1bce0b546f58dc907fa00c41948b01005623a4676832b08360b74583837f047237926e4c36b1b912eb65d681289b930ff46f18def0106) (q (ReplayFast.packedGroup 6 0x137c1ef8b0f06c20e9457e420583161dc437b842d159238ec1f984450dfe07243b9837f07c2305431f820509ae17341c4852515fa0e9c07a4773822e0fa4148810903491dc61f983d907aa0f6c3b7c72308991db60e281a48ed70b1c56c47698002045c1f980ad01661c8c111806d042e23f449647238002045c0568c9d016517c61fb80010be10e1e1fb8001070e180c16e46b38e461c2423686b28ecf0fdc08a81fd045239023b2c6d9086a1a223aac1150ea91d5e0f68a3a8eab08243a9436f92722924536836f127d1d4e08a8a431b422652184c17b061234423a8c3ab04761b3a3a7c40515750db66cd8ad106da254a3a6c95f15ad1d2e1378115039e060a0e6c1cd03d2359a0e6c96703d625f2026c11504c21cb402681cd03050c8e19e82f506451d260f7823b0d411ce639c8a288e8f284450c47459c1a2bfa39fc9b1074a26ca39ec73b10c608d4417473b847608dc410473987fa2882398c1150e8917d62fa89b2803300645f1472f87fa20a201dc039007619d2396c11503090b9e08b82e68e5710145a646dd90d6101441e41c1838201ca321c2ab055a07ea31cc3d705b9171605685c5016518de07d80ac8c6303641318248811714fc2bd808a8b430e0429f8545173e2ebc2d0462d976e32cc1b189e48c1f31641ee8c4e8c0f09c40754605880a0ffc4e9460387ae0d82300c45f06e617c22ffc9eb07fe262a2fdc5f3130517e61fe8a688bef101456845f593f608dc4e245f3880a26b22f8ce3706b917be5e281308bdb1b6c36e83f881371d6c04d8d3a8bb3011c68a45d3820632622e8c0fb183e02b42e2c223017916fe232835a86b30d6416445b5832219b22d0cc491909163616f82c68a93051429ac5b5026510ee29a813487d7036412343ad828a04c2173c441034d0a7e100837f18090a7621d840e853304545f0408183a20202104c23b029f08dc4c2414b8296276c5b88b6c8297052c5b983ab13b9052e1d383a513cd033e2c683ac80bf033c04f805e824b0b3417340ed859a0c9202fc10d021e017c067860d0c1e0a72068c3eb053e0a642178cee819f043c088805f0bda043439f85ef0b89017e092814b00be033c074405f84120494088811301da045c02f85d30b89017e0a780d104c6017a0a7c0d104c60aac2d08209029e04442a48d250b7d1526104814b1ac103b60a581250a92174407d80ec8ba3152410481110226098c02f85d30ba2001202fc5a10412049402f814e8a931684104814f0222034415582631b1616fa068c1250bb21684104814b051a053c08880d1055e0b5c2a481c7038a006a2ecc5a10412052c092814f055a0aa41108d610bb2034606880ec8bb3176402fc05f022216fe16b85498a9216fc00245d98222044c396816d0e611686104814b024a0a341368ab9055a1e640c04209813e04920a5c125013e04940888113029601dc2e985d10b89052e092828d029e04440a5804300f6011467a8209055e09c405283db07ca0b5c17f85d90b8a330c2fa8d8b0b41176608886010c0a17dc303860308560bd43e44209824a052c67a804300f6053c08880a50412362c16b85490b8a16fe2fa85a182d217e22a4c5f702d217ea16bc5fd0bfe00120a5c125051a053c08881130f52006c3968d250e5e05a467a8730824b043408881250be617c4604814a841f0a2c6a541258a92049408680ef013609b42d041f1839a0602092c20f0026088c0b9812504d2049c0fb412582e6083c00a80130a92028c0a7810d024a176413181f10eea1de43b981690ede33cc3bb82d70b7d17662a480ee83e3098c0b9812503e204342ec879d0ecd17660b9812503e205a43ce810d0ed21d943b68cf305ae1dac2dfc2cd0f1e05d43d3420f82960434089820e8a93052c089810d041e052c11185490b7e039c0a7810d00f62fb4157828b0bb218e40b486308bb304340a7809b181214dc0b4862e8b7f0434315862d181115260a58113021a010c107c5d70bb230220a5c14b0222044c08680e900ee1cac04d8113021a175c10742c38c86190400241f182ee05e43c541ab8b7e15240f8414b8296334c0a782c303551686315862d000914de31b863900090b0e0b5810d058506ae0a58cd3021a03ac13481ab058718ac316829d813600120d5c29d01d2052c03d80eb04e20a8c1118bed008a00540a7810d035605b43b841ab834a045c0d5809b000a0b1415b83768357043416185370b421d1c32181aa8b430adc0d545378136330c1fa847c853b03a4089810d19a61ce42ec814b029e35246a082a305561cf40b4873b034a06ae04d8cc282970444089810d0e56052c136804301d9052e089810d02221cac0a783eb053e0a7414c80070e962fac3a881690e9a349414581c7035606943a4842d025a1e94157827104d21d543a7811b029614dc620879f0b92168411d84d5199e1d5c21f87528f4b0434088874b029e087c656874f02361e7c11a87a48f87010c60947a98036088455c479d82361ea23cdc04506291e6610f8cea8e8f1d1c3e1879b06de1f2a3a3c7470f320db43e2474786d20dac3ce474584d207da107c5d90009053e089810d15661ee40a7836317b2083c04f879706d61ecc15882c7002a175c002420f95661ee40a7836317b20444087879706d61ecc16382c9155e02a41078745069e0f6c3a3420f8222044c07f80e9008a) (ReplayFast.packedGroup 6 0x44c00584ff0a1e00446b8400d80821e8c0068b8f0f6a0e043df837f033a1ecc1588111021e017c3cb8011011e144428485450af21ec40ed82c706c60d541d080cb0f42020c60f80050f260fcc1fb802f092a38f43db4041801a2e3c3da837f033a1ecc088810f02260b1c162836300921e5c68f8d17008204a403082cd0e6a004c3a0406180be345c088810f0226043403087290e661cdc04c8e3080c3017c68b8111021e004c02380b10e860184609404182e60c1c088810f0226077c0918093003e1434023850300821e32024c00d171e1ed43d6837f01220124093812b0f8202c4066826901fe03aa066c111021e044c394874103a20b3403f80610e8501260ce87b3058a2e3c3da837f021e044c08685d900921ccc39a82cd07ca1cda024c5550092307c3c680230f2502460ce87b3022a2e3c3da83810f7e0ac41008213041a1ec46f6817f0f1a302401287a0801b1eb416f800d0402017c0488786801b06743d982ef001900460f487b0801b1e1c16f87ad0222044c048801109fa0032048c1130a921e8c066813f0121033608881130a5604ca008c51705be1eb40088787027e05143d180918252077c3cb8111022635c400684fb0a15004616f81110f0e044c0088b8f0f6a0e043df87bb06fe2e3c3da83810f7e1ec427f850f0222043c08684910f2e332c0488d71015e0d3c0eb8083019a1e825c7c19d0c1e1eca295c52b00212dce0ce8bdd0f65144e088810f0a2602422afc32b18b106760888113171e1e1c3cb836b033a142c28484fb0af2157c5b987b48abf1e1c0888113001a0b7c63e82da89f3003427c855e971f1e5c1b5819d0a1215e463e8b8f0f6a1e5c1b5819d0a1215e45d187bf00be10043dec7bd1793116c5e44ba387020d4a5c7c797033a14242bc879706d60d4c1bf8d34833b0dac0ce4b7385ca00323ddc45b0b5b1ef41fd87ba88db0e042d682d317fa11b46164b71882e342422681c91b151fe61fe84010ff12db61038d2c9613119415b8c9095fb0ea41d58aea957310045c74ab3806a240a558c7c905b92a8e0e1818280f303ec0418079055e090c6314079833601e403342a1836e095c15045c184be2a8a0d5c46f0b8202340d544799bc636540428379000611e422e841b18dd11e60428af7013a2b4c561895b1bc60d8c5838d3303be07a45148025025204ac4298ccd061e38b467883ef081a11e2181c41b05820ed4181409b85620bbc04d8cc2955f0a8c15581a4950f037406c826301dd29b65c4823715e5157e2af82d094b3074c11082ae9433136420b844681db0cfc0764a1189ce09442558bda8ae3017421a8dae88870a4c22181a6864b0d0421981b50ae20c924fdc27d01f120be0f481ed13211cee40f873b105d277e4c483ff13bd27961ff89fe93bb0ffc4144507828a081c3b9414f829e260a0e0ccfb0a0e07024b3c00307ca0f74056495f86ee0b042cb493f84f203da3b5c48109a5128623884a0873b0e743b54939817a088c47ec3dd01650d2e162801f1c5a1e6a117c22f094107061a581c0913f23f444f8ae102f6213247eca59106e05e4511489f82ee05d443c486391aa2ac45434821832e064c47747cb84be0a1c15747c987aa34323e2c41912851ea6112822f0ee11e9e0df81b70cf91e9634686f908621bfa12cc25104b21b5a3cfc5cd0a4a34023b8c0010ee202ba2edc6670bb6197c08b83f3022a19ac222842f034e194c0358059113e23123b8c0010ee11e76183811502e6046c01e842b009e20f23ccc239046a1fba3c7c65f0cb60b34331478b87be12d23bcc653023619b23bbc6190c3e0b3430e477187c202aa119c2330ee11dd608b8df48ee308d411b80b781ea02dc26944ed89da06fc2a9476b88da086c24d4769822a07da29ac285193512c600081ff050e18c221bcd2708890af601a8205822e38ec3b4843715b2313c573876b057a23b418e8205161206a40cb868c857b10dc56c82bd09620bbc3f644b18ed61da415e82df096204545178e3b028a040c3b8806900de14d23b5c769086e2b646278ae715920af416f800106320f5c1f282cf0aca150c01989bb01ba00bc11888ed0ee207723b4c37f0ed62bf415e82df0ed216542bd8b9f05a21dda3b4c76900020f841ea89bb01ba08c415e83dd06fe0b7c5648115145e38ec036818b0eea1dde1c78ae68eeb0b442b285690a8613c40ed811d02611dae1c483f700020d841d984b1806626ea15ec2bd06322b2408a8a2f1c762584258876b15ce00a4017803310b223b44dd8077188a04fc3b9877106fe03ec68c85ee8ee707a45d147718402307a3b5c2bd005e0cd447644b189621da601788ec89630af401989bb00020f742e8444f8002045c1f980ad0e4602cc2268223051e085a21bc115080a28ba15ec2d915ce0fcc21b831b063a2c2447682bd0316336403642bd886e0b64573831b063a23b415e81090ed10af621b82d915ce0c744768e3b022a28bc179837f07122bf415e8131027e05143f68c45160a216418a8308857b14cc2b38baf05a20d4c15e83630ed510de16c8ae7040a2c2421b83d507b61c8c71d868d00da065c4764437961238ec21b868d032e23b403683e107ce1dc221bcb0905b22b9c08b818b035210dc1bf877107ce1c8a21bce3b086e17bc22784b08ee304241f4420587e61dc437b8773040a11323b9c3f70002)))) (q (q (ReplayFast.packedGroup 6 0x11fc00084a30a6e1944306863f0c6609ec13884d3055e170c065862914b2072c0e281d11a1218ac03680e50c5e175c02c80d182d223aa065c1af09ce09ec726811301a2175c0ea864a80e700041fb849517be02b404684b308fe128c06980cb01c201cc23f811709460a0c06680c10b9a1b2c292836d01f21a240298b7103510386251847f01a600040568bdf07ee125405b80738a6e09ec26985cb09ea18fc08b8ccb194a001c00a86290bae01a41a181bd16e206a403980590c5d032e04684b30002037c06b865109661b6406082790946095407a851f0a9a08fc120851901961bcc1e8802701c5032e1fb80cb1b4e132a065c4b30db2095408a84c304d6032c35a8037105e0382069c0d30e2e194436c86ff0dd609e406082cd072e03d41c285890a41034e0d580d30d92043c31d41ab8c8a1b34087c0c1016d034e000839701a614dc31f827b059a0f2c26940d3872e02dc06680c10b921b2c2c482cd070902365ef83f7092a11fc1f984a3096e12d4142808d07ae06ac069825b03a6043c37487150c9e1bf41cb82cd079603320e9c60d0c3e1ddc30c80cd072e0f2a069c0d305c5043e5ef83f307ee12dc25a8495050a00043d480ad011a0f5c06f825b07a6097408781ab09ce11fc08b84a303a602dc14180cd0b8e17342dd8525097e03e40298b71017e091c6f582ab00a6045c08a8d8b08b238a4209836d00aa059c00985e883a7191431f81d30c75096e1eb83b9076a091c6f582ab022e101c68481a7062a0c4403682c118f60bb20d5c3f307ee12d45ef8001092a1ea425b8285015a02341eb847f0e2e194439386ff021a13a41dc82471bd60aac127825f04c61a0c35a862707a6074c3758019076219ac10c811b04b606ac38582c11b4e0dd212dc423080e1c820e9c397059a0cfc2c38556811b0fdc24a83f3096e0a1425a847f094612f404682ab048e02fc06981d3057602dc34186270a361c9a0e9c63d0de602de14180b6811b023421683f307ee12dc25a8495050a045c0d3845907ae03920e6c42508561c7a0b1c115039a25043ab8a7281cb1e94655843508661c82046cbdf0f520004056808d071613e4664408d89462f7c1f983f7096e125414284b5097a058c12d81d31b4e1ea41f983f7096e12d425e8379058a0ba42b784070dc219cc37486a307ae098c30c808d007e10ac23780e4858b04546a141d383a60b2427c837883a70fdc6d384a317be0fcc1fb84b7092a0a1425a84bd02c6096c00080ad08fe045c1ba834505d20aac127825f04c6069c66582c5082600541eb81d308e618ac32786290f3a175a162c7a9081a338c18641d3821a332c1ba847f0946104c0e9801505060f5c23985db04321e9c1b4425b8f520fdc1f981150bda18f433a86f104b61144233840d1a860f320b1c3f71b4e058a15dc62b0c9e146c306416385be0b141be8bdf00020fdc24a87a907e612dc14280ad05b60b7c16284b508fe128c1a284130a12058c5f68be30792004c18582bb0dde0d1c1ca430b822a29342018b6485770aec185870b05021a420b1c16319950d1622c82ab05d30ee412342db85be0b141f98bdf0f520fdc25b84b5092a0a1425e847f09460ba424e8517055e2fb42e0856f049e014420482db079a0ec41a282bb079e0dd43208bef0e150ba616f82c517be1ea41f983f7096e12d424a8285097a000405684a309f2145c15785c1049e15bc20483cd07620dd42b88bed06ea0d141e78ccb000e017c174856d03a6139c1f641d3822a19ac385868303a61ad22b8c39b072e1c022b7c3d71a11145e22b8413038a286227cc3f71b4d12f66f580d30099114637986f1050632fc2e385cd0b76149425e80f50c3602fc171c263048d0b6e16f82db022a0b8c1cb889f0cf10f3e1e783d10c490f3631e86f30cba1a9433a810d050608640db8368872b1bb431e85170de50c2e1a282bb0e0217ac32087050e160e5c08980cd09f2172c18585a308a10c3636d86730dc2179430c86e30dce0f341ca84250b21039608780e50e121ba437e86f1061a1c9a192c2cd0649155614282168a57017407c451787362fba289c6270c260db430e44d19b5a1342287c06d00d2071c3e5450d87b602ca22ac1bb068e1152285c7ff02f2230a284c1c5051604dc0d34503876e343227fce111b6209ac26444fd87fa217a1e5c5c90b120e121e4c3c909fa0f2c1e6876089fb0f243af83d30f090f261e483cf07a21d8a27dc2851a7913e62738bf0822309ac08844738d6a1a9c319836d0d090dbe3bc811b0c561a0c33b836d84fe15c2186c33f09ce0c321b4c4e717b50c361e4839b07da15bc1864303944e28b41b48a2084570db43a68afa83a7046c1b7419d89ce09ec65e8e4c822308ac23981f8819b0a0c26940cb876a0c52049ce230fc502467168303176d023e1eb83db00d9018624e8d1d082a074c0b3404986e63922020c45b00231274260400d956a003463d800b00221ee2006c78700161ee4006801186e616b2006c00b0f720214006837f1c8a16b2006c58d0222044c27c400b80162e3c3da819d0f661ec400681150f461e5c088810f03d2144c04783630a1630c4163400d971e1ed4005819d0f662dcc0418c3f0f4200cc3db830f004a1e32005cb8f0f6a0dfc1c087bf0016085400687a308061ef2006cb2f00171e5c08887ad001a1e1c02087a3028a) (ReplayFast.packedGroup 6 0x304075861481a738ec06981e50ce2063405f80c101d61842069c1e109ce043412b81b101a6154c0cb8e14835704545118381144d050636c86830d6a095c0c680bf018203ac31340cd8c7205e40a08769019a09440c680bf01d5067634f84810d35063607a8c53048105060bc800101ae050406086270902188a0bcc6d909021b520a0c9af070226ca063c11700e6043c00080ad0446085c15382a304ea0fcc1fb80e3096e1c8c03a80b7011a043408a84a3191e0d74250814109d6120436c869f018e11d4066818301d6094410d86830c4e06c4060854b0aa5031e0398117021e0004063414180e600041fb835d021e045c056822307e6038c25b84a1042e0a8c03a808d0daa132c0008c8f022a39140758623018217ea068c405130501d602d80b7011a01cc1fb8001022e0fcc08a84a30e4602cc056822301c6085c25b827505460a9c0c180d1028205e408880750d4105e60a0810d03be01d434486710362095c0bc8cbf06d2173410c85250cb233e45f180130bc505e6344842d0862038622c86d280eb139c086823501ea148c28e852509ea168c2e684d5031a03843368be30032004c20480070d16177c34c845503720d240bc8074831b10b40b4843108b219f20a0c6d90d3e05a434140d181a2050424086d902d21a7a0a0c6d502d21a6a089c11303d207ac4ba411394b624ea066c6b509021ac2063c0ad0446085c15183f307ee038c6b9405b80e602dc02d80c7000202b4059822301c6045c10b82a3054e03341f983f709720e0408a818301a2044c092ca1f023b0ffc561411382260ec459a4113822a05dc1d88a3881a31a0c240867e819b0fcc1fb84b70702000408a84a106ba2cd41ff8a38818f01cc1fb8001022e0fcc08a8723016602b411180e3042e12e415182a70c722af451a80c7164a060c0bb866c818f045c5488abd07e6064c0c88b2711e6113419880351641016e03983f70002045c1f9805b0e4602cc05686950446038c25b84b90d9a18e455e8a9102d2064c33c8113164d016e0468717050602dc03983f70002045c1f981150946016c66e8723016602b434a822301c6085c25c86cd05460a9c1d080c7030619e2063c25302d208f4560854f177a1494295405b80e61c8c0638717011a128c34a805b0506045c46f88cd032636b465f40c780e63664391808d0e2e0a0c25180531a0214942e684d5085a019c34a843119b61c4a05bc0730002034403980b7018e2e0c08a83ff14c9031e01a80c6816f031c018802d07e60fdc25c83c100e6045c4d380c7011a128c45880b7127e14942e680cd0e4601b434f83310326281205bc0b70db1031e1f983f7097200040468073022e128c1028af3078226ec05980ad0446085c06382750db203342e68525005603e2063c20515e60f0406389ba81a707840f28368811b0234320865109ce191403983f70002045c1f984a30e4602cc056862f0402088c14080e3096e12e429b84a10742193424083990ed617242e784f30b120e0c0698a971592064c0b48b410c56044e3a5844681a7045c08a83550b06151c0ec821b04a2126c3d581eb0ab628740c68a2e811b01cc1fb800107e6034c04680d10971043e00080b281a701cc1fb83f301a612da071c1170aa9034e00080d1822e032c29a80b281970004056408d8002191432884a3096614dc13d808d0c9a12043b585c909e60e7431980ad06c61d9a046c651000212cc29b83f706c60d743228073022e04543d481110c6602342428635042e1c8c05682a3054e18bc0c1862b02d2332c0658ac1144e07a44ac40cb87020d8c69a8c7b159a0dac4aa408d800202cc2518651000212cc29b827b09a6172c2d18115022218cc3d48073022e085c39182a3054e18bc1eb8183089e18fc31580d1086a05a4314836f145501ce039808d07ee0fcc065826507ae12e2065cbdf01a60232039c3e905ba04545ef808d02220fdc24a847f0002045c1f984a3096601cc13a82a70516113403680cb0a6e194431f86330c5e134c21a85cb0b46034431481b3033a1f1c006879503221eba068c409036a192a065c3f3089a1ea40658be3000e103420480e501c603342e485cb0b9a15ac2d1852501a21a3436f86f9068e114a068c0d10d2a1a2c1cb833f0249034606881b50da5038e38b86ff0d3e1bac390805d0649032e08683f3089a045408880cb0db21bfc35a866b0d3e06cc02e80e31c9a147449f80bf0182181c31340e3822a04743c840cb821a045c08a84e7019a17342e185250196038402e843501a2231446c88fb0d4219640f2814103c2154a070c6850ca6038c0df81b70d321d2c33640d180ba10d449f88eb046a23ea065c6cb0d4e197c34681b31c9901ce04684b3022a2f7c08887a907ee125423f8117094601cc065810d01a203842738283019a17342e1852501f2014c5b881a90a2611cc13882af035e038c1b686cb1c9a197a071c6891c9a194a070c47f022a1b6437f86b50c4e19ac13c825104e20864070874b1c8e1a0c34f806d06de01740b488b681c31bfc08681171a121c84276851d01f2014c02e81a90d3d0346065808d17be1ea41fb84950946038436c86ff0c4e09c41578a590396071468480e50d061a7c036805d01a103861fb849508fe0a0c06685cd0a4a03e40298d250a2609c4069c49d0995032e08a8bdf011a04443d483f7092a)) (q (ReplayFast.packedGroup 6 0xa862fc8a48853729d4528428980622882140c41b186509f64c18035131509be01880271049096e187830084af228c01988d284ab095459b83ab165509561d383a91665094e04189d284a3020c4eb4247813a35a20cacdbd081d02de0ca80b7119d06567158191032a2a82120c3d9023508fe22b841082cf1cf439d88490472216a09bc1c5026e059a11ec1c3038e352210dc2150165074e24e82f10829074619d823e83730a0c26841af84320a820bdc0830ba105d61b182ba82cb0ad41a8412f850603e208dc45b1b4d03de0e482e681df020c31b40cf800631ba038c33705b1002e00587b8801b00343da405b893a116c23b826b1b61005e00b8e0280b30ffc23c4057806a22da022c3ff120d00fe0188ace807b00c4540403b85220a2c05540378076095c01b80530372016c1f98251007a011c129403d822e015a01dc257006e014c01d8045007a06e402d811707e6128c1ef82890352194c317868d0d32039434f87a7068232a465f403780b60f7401d803d0372016c067803707be094401f806d050e023201fc117022a06a433680e5118a24940bb88ea806f033c01d803d0372016c1f9811507aa0f7c128826f1a7e329c22c866d0c5e01b4346869f054e06bc0ea8283048e177c05f834301ee148c27a8071006e0c5401f8058819f06e402d811707e6033c07783d507be094414080471a7e0a1c3cd81c903ca0692077c05b07e60a22067c05b07e60a240dc80cf00da068c0e9842d00b6128c21f83d504a209bc12382af017e1ea413e40cf80b6045c1f982510512011c02bc2871a4d00fe285817502ee203201dc05b07e6062c02381b90316095c036803b008a00f402d83f300ea0f541ef805704de34fc06780ef01ca247449288eb02ee19dc01f867481df09bc22c82a71a8a03bc12d40cf848206e40c5806d07ee0454188811b0582033c0728459055a101c0fb847a82370b1c238841480b3045445b88e511d20c24401403b8316016c1f9803b008f0f741ef844c8077073402d811707e600ec0c883d51a7e00d4556403b808a38ec0b281cd031600f40dc805b07ba094411e812f028a011c3f5803b0c56017433b403b80aa014c0bd803b0236013403d85c0808b00f40dc805b07e6011402c818b07ba0f541ef806d1a7e36ec07280cf00aa074403f801705b2086c0178aee8437059408b8191156e2ab45538177063a19da0ddc3ff11d105960e68117022a0952067c07501030ffc492405983720164317803d0cda011402d84a307ba0f7c346869f050636ec34c80e503760d046774059808a045c0e281a7050e0942022c05b07ba086c21681b900b60fcc251844d088a071420483d504a209bc140829b050e091c157805303ca02fc0b280590102011406742bb85761acc23486b08537045c143876c8503016c1f983dd04de0a0412d427d80b2033e31e86f30f3e32fa02cc0cf00b203dc29185250aee173426a86ff06461c72067c63f0c8e0f1c19182f5019e15ca02cc10d05360a0c13e86ff0e4a1c74363833d00b2088c1cf8608857711bc359428987ba0f7c222425b8372016c00083d504b50a06143844c84df015c132825084bb1a9c21a868484b70fac128425787ba016a12aca2b0322286a0bdc17b02ea2c0205bc0b7121101d608b811500ea2312129ccdb00a90906120825180b60fdc1f983d51c71090663b8056809b1a14353805d0c65011e31a86bb00ba1a1a01ec72d007a011c021805b07ee0fcc1ea83df009a12e211fc8f500e61a3211ec65f00ba18a20e5c3dd00d902de0c988e0807b045402b874b04de00f455183f308920f8c2234075916e064c45a407380e601d201ec05b07ba015c137874b0372045c08a80690352015410d80e5118a236447d803d030616dc15681cb1a36085c49682070bc21b1405b865684370f7c02d41e5867201a202bc05b07ee0fcc1ea878a80ab015c31f85e900aa1a3201dc115030a045c4078855007616d442341e1822e0a440d341d387e6066c64041cd832e065471d41c1822e38fa02dc05b03730fdc1f983db07ce06e425a828904ca03fc12341bf88b203920dec3310efd06e61fb83f307b60f9c25c41b58f5210520d8c0350f9d063662e8a70807b04545e9403b822a20fc42a8177111900e601c8675007200ec3084039807a00e40c6403d8baa00f430d41ab855603aa0c6c03b0bcd031e0e680c6828305143e8403f85ea19ea01dc03b007e1772069c117022a07440098166819b045c0e481a6818f19f42108680816f05140e0405986460f1c628405780ae18bc02c85d680af017402b85de80b7000402d80b2811b045c0d381a9038e01a202dc0011896016c147811709b6085a039c08d022e01cc466408d822e06440ca8a9480eb38ec71388de80e7064c47d405b816e023403a87170506016c03983f700020fcc2518723016602b434a822301c612dc366823502d203d433c85250e961734389843109a902de04680750e2e0a0c05b805b00e6000408b84a31c76081c35e80ad0446038c10b86cd0546031c3568251031a02fc06080eb0c3d031e08b8223042e0a8c3b44075816e016c046807307ee000408b83f3022a128c03a810f0e4602b411180e3042e12dc25c827505460a9c31c80c7019a04440c181410356034c344868504a2063405f80c101d6184a069c0d30d4219bc129818d017e) (q (ReplayFast.packedGroup 6 0xdc1ec83d5078600040ff81110a6e1b2c1f98689089a1d9402e8075080610144958e451211030e1e683df006e07fc3678001022214dc08b86d9070e0a0c0d48b99078e10b435b80f50b9a149406140f5806e07fc367807307ee000408b84d509ae129423f820709061b5c4a586d509420d7a061c117155e0a0c01b81ff01ea030c1a043cd800200dc0ff81110a6e02cc1e683c7070d0f361e68001022202cc08b848b07a606a46c58d25047d0f4e1e6803703fe00041fb83610d9e08940b18689032613841f643cd8076000408880b3044600dc0ff8537022e1c8c10b828f070d044601b81ff07b61b3c01d80f1044a0f9c36c86cb07ee028404f82dd0d9a125435b814b090a0f340888d9117190f36458831d13e104463a883a916fd03c61fb800101420d8201dc03703fe000408b83f3022203c41e9803b089a0f3436585370d121d941ed86cf129e0fb45858aef075626da1f6c03703fe0644457891d0ea224ba01dc001022e0fcc0d4803b086d0f361e9811107e60f34226823a87a700041f383cf87be02b21e6c073006e0f3c71d83d304722bd44778821079903c6088807300020fcc07880ad01560f541ef83c7089a0e1c11d83cf07a208e41e9c9b1114a07341e643d19c7600dc4de882101921a5a1e7c073006e045c11a823713e626a44598193079b0c7c346423b80e600dc11d8235046e281a1e3c11707e606a45578b991c8e11121c3c03703fe1b2c1f98689089a1d9402e88af123a24bc3a888ea868303ac30b42558472229211dc073006e26dc11c8b0a844b00dc0ce873f1379067657e80370e8905e60398037046a08dc01688b282c700dc1e1807303fe045c4a58e3b0d9e08d4641411180020fcc1828d3107b602b2039c3f302c604440c5817900e608ec1ec844c82f304440c5808f02c504460b183d502c60f5c01b81ff0222089436c817907e61b2c0ce84070da6111421789c900622b120cec111006e07fc36586cd02c618e436482cd138200c455e417982c60f6401b81ff02221b341fb848d02f2272c0188ac88223058c1fb822504aa08ec1ed8111033a1234391419d878e00dc08b87a9070e101c1a084c509921274151821703390d0616e803703fe0d0401b837d0796129c1e8871487971c5c16686ea870f058c1f983db088a0234145810e833b058c08fc0010a19044601b8225079a0f1c08a869f033a129c34e8ccd022219b408f868484770f5c0b1419d84aa1a5411283c707ee12340ce89cb04762b2212ac3d502c508961ec816282ef1a3434a82cd0d15058e0b183c7006e07fc1128387079609540bb86cf0e1e0f341e7823b15820e0456483d307d700dc1fb81150e3a1234253871b199a044433d811f0d5d0f4e0b183f31c790f3e01b81ff02ee1b3c1e6816307e60f1c4d583d30cf6333438d84a71c7a1c720bbc03703fe0f1c0b1822507e60c1408a83cf07d60f8c36c84a50dae33343388031130a05dc4e343eb82c608941e783f3078e0f3425584a907a638f401b8727199a1a0a1e9c03702ee0ed21e7c3c713560ea456043cb87e636321c3c3f31a7e058a12ac163044a0f1c01b81ff13820df459183a90d9d08961fb800107e634fc1b041ef8d3e1a5c255868882c7058c1fb800119be00dc0ff83c3078e09540f786cf07960ffc1da4163806e058c11283c3079d095601b83c303fe270c1c382550d9d0f3e20283ca870f0f1c4e1823b157d089611283cb080a058a112c163022a0f641ed83d5070e17c47048163006e07fc11286cd080a0f32112c3cf04490f4601b81ff0dae1ba4166837c879f058c08a811b1c0d0d0636586ff094e1bf2112c3c7006e07fc15e83410d961bfc253848509021bf435d86fb044a12821a0c163022a37341f98115063610143b78a3c82c7058c1e3803703fe0fdc1f98341137e2c4c55d86cb0ea20f0c1ec83d5070e1b34588831b059a2c643648445080e05e424682bc879b00dc08a8755143d07be1d283ab1389058e0b183cd03de366401a89aa83df0f1c01b81ff000204544e18abf04761b3c12a804912ca07f40f78b30879b058c1e3803703fe000408a83c307aa39140fe83cd13862afc4b28749166107be0f786a0879b00d45634163806e07fc0008115143e1d541e583c307aa39140fe8a3f0d420fec0b143cb878e00dc0ff8115130a287c3a88a3687930fcc22681d0878f00dc59f8037022a0ffc52143b5876a0ee46ec89b4877308dc11a8a02876b2b0c59f823b138d0e9e60b8c5b18710e760438d0f19690e662168863032e34e21cac03716110e2e1d885be84d73334264826b02550df61be8abd1b1226ba1bec38b06fa08ec594438b938208dc4f343838c86099e133818686fb08e411a8ae884e7339c0c281fd04e50dd601b8be886df2c7c2678b18869308ec1a4436987fa263a1aec3ff13690d461aa8bb5057d0d261d48c20868f0ff45c9434587fa22721a1cd5b06830d0411d8237137d0d065eb89ac867b0ff41fd83ff149d0cde568832787fa2bda192c02d00622282191c38f05b908760fa82ae8173087405c430d86620424036430b8702164a184c02b10010c060438d3685fb0e046a942f5828a248a174c0371a5d04de110813685cf0c3c173832705fd0b9e4a182fd15610b8e1c08c3c85b700940188832858b0cbc65942c1804a20ea15dc09d0bf10a260438289130d) (ReplayFast.packedGroup 6 0x2c03180090076014c039811505460a940d1828b02160a4c11d86570c5201740eb8207040627ec32a8521080e07e4279866908ce1262076c00900e600dc08a8da1029e1d4a047c00900e600dc3cc87df0fb10176333866b085e197a005c03b01ea03b4005805d0076023c19782250d2d03b6005800900ba034401d8073006e02241ee83e3066a18bc34a869f06fa0e04119400b80760ce4004800b00c608ec218819300ba00ec04783e3065e089438e400b821e0174087800b0d3200ec07680f0821f00ec07ac08900d903c6047832f044a1c62076c16f001102e6004803706bd028612e86b480c700240398e3b046a0672005c00b00760fdc000808900da019c0e58dc1021e044415280ad01a6105400a89388017022400480630476102401d805300e600dc1fb800100da019c18c81d5080e0f8c0e5832f066a180c047816306fa0344087820101420d8c5fe8381068209dc0c9818f0016089438e86470cca0d54273812f0b0614742a38e4d03b102861fb803b00da0cbc00080370396180c1f18009066a0df408780d102c6023c11d87a9022e0b1c1a180a1042e09d405c87010d221c0c1c080f0817300241fb803b00da000430180d102c6014c1b28367017208941a781930d2902e638e86470dca139c08682e10a0902860048037058e0d0c0b180d10f52045423f849d0682084c13b8193031e0abc0058225049e1c7437287030cca139c170830302861562031c03b00c60fcc66c4009806e07fc05c86d90012138405040e1859a03b42c583848173028401d803703fe002423f842d00a600040848537050636ba004c0090113042401d4009806e07fc00486d901120f7c39140898142018c01d4009814200ec0048063867201b2004c001006e07fc29b803b00a6045c07080630d6e04bc29085150a4a0a0c273810d0142045414587230336085c3ba80a305521ea410f865905ae1b54350839f017206bc04480090ce2185c2f180430301018e000803703fe14dc14180a1085a00ec0298485090604bc36686d50a4a1ea42e681cb03ca018c1ea85b901e90386000803703fe14dc14180a1085a00ec0298dae814300ec08480a101c2043c01d81090151038607080a1000238c2070c3e5040200dc0ff80a10076014c03983f7000214dc07083e30db20a0c09785250b9a044423f84d7065e0f5c30181630d9e361c11241118002045c62640e1806e07fc05086cd000214dc01d805307ee09d415182a5051e0a2c07c86d90d12147429285cd01c20f5c1b086cf007600dc197833502c608940a580f103260e0426a89f707562df2070c6d909ce043401b83f7022a11fc6e084d708621b4c204811b0cb207e426381b30d42096472540a980da0a2c04640a1806e07fc1ef86d907c20f740508689011a0a9c36580a9085e0382054c03703fe028434483dd07c2023414586b7054a0f7c36c80010a6e0a0c1ea83f31a7e00ec02980f50b9a149409740a18076062c05080a9039502860c5803b006e07fc08885fd0142072a088c0b50ee103c601b80f1040a064c5cb83ab140903c65798193170d034603980370bea08d411c8afe81872f14099403b80760f94061803b01a2044407888a5006e26f471d81ff07e60f5c71e832d136e065c0f7411181a200ec08b832d035103c6068802d018600ec039803703fe045c45988a3046e1a240c9832d115d0346061803b006e07fc1eb80d10d9e03c445488b3074a017445540f1822203c401b81ff01a21a2401d819100ba058a088c03703fe00ec1eb80d10d9e017411240d181e2030c0ce803b07ae00dc02e80d106fa0ccc11d8179114a08940cb869681a300dc01d83dd021e080408882df06da0d0c068835f880a1d52068c11501a104460ce803b063201cc01b8bbf06be04421b6c19d00e600dc01d805d0bea0f8c1ee83d706320454163836317fa0e041a0835f1362260c4de822507d608121afc237032222ca1a0c0730d2e18bc34f8233044903c6061803b063200dc08b818b03521104078833306fa06741ee810f0402349464f8bbe833b01cc01b8117190638ea078c03703fe00ec1eb86cf018601741128035005a22a2061c03100e600ec01b81ff018603c41eb819d0d9e08e412ac03315e903c6039803b07ae03c411c803711de00ec08b83e5065a06a411d81cd07a218ba078c03b01860f5c71d803703fe045c367832d03521a2407883a910422c2a078c11707322be2061c03b00bb0fdc0008cde807701cc01b811500ba030c0788da1046a08e401d83db0c7e030430e8bf30d4e07a44b140c380ba00dc191837d018601cc12a8341046e22cc18e89f28683229418e89b084ab00dc11a823915ea0c7447740f1818603c4088cd47136103c60bc805c80771bdc061805d007601cc11a80c9044a03c431f40c381860fcc182805d00e600dc08b83af07b20f6c1ea86ff0c7e0b7437a837d021e0f1c226868d04760e640e683810466095447740c387e60c1402e803b006e0fdc08b83d505ba0f641ed837d021e088c1e3844d047603940618407091a085c153845881870f2c21a817680bb00dc0ff86cb01860fcc18281110d120f5436682dd00020ebc1ec83db0db211343b2853700ba244c490838106d904461f980c3060a0f641ea800107e6030c18283db06bd030e000811101860f541ec834106bf0f1c05943418186))))) (q (q (q (ReplayFast.packedGroup 6 0x8842604043809627c44ce803b0bfe270c044804313b502264f18439188e3212040c321032e17ba03ec1e906d6301203ac00109ed019600083f880bb016c0fb8db080ab27bc1fd89ea809b2e7c5ce82d11a0e04ca025c00113d20adc5fd403b8076273a021c03b0c1e273a01dc3fd13d500e610a875a806f0004662401588ca0c5c18a8373083638f463c400b846e14b2004c3ff1601000600480010016005400cc0ff0165005601d83f3015202341e3844d002a0a9c0df80010196027c0048015050a035c1118115054607dc01d808d01520f1c00582dd01720f241f9844d009a015402180d30191005601d808d01520f1c00582dd00fa032c05c83c90012027c1f483b307e61134111808f07ee000408b8115042e123400c80d7006e012c398847d18f600540448039022601540bb80d3039a0322026c08d00760fcc05483c7089a02e447580351239012e00080cb013e002400c80d700160fdc05481170446085c246803b011a0f1c16e807d01720fcc22687c300aa302c02e8074806f032c04f800900160fdc05481170446085c246803b07d20ecc025401980160fdc05481170196088c10b848d0076002404f83e9076600dc0328bed0b8209241308019009712741bc401980160fdc054848d007602341e382dd00fa032c05c83c9013e0fcc2268223011e045423e8c7b002a00640698039009a032408981cd02ed00e605c803b07e602a404683c7089a002c16e8075113638cc0508912803301f405c808f1816012c18980390031005601d808d01520f1c03e80cb013e0fcc2268115080e0054072805501022312054c0cb04460024000809f07b2037406c806517d901f60058001001203fc2e2400b811a00ec05482d907e60f7c1ea83e1006e000400480dd0962113405c800b00aa01d4032845900bb0394040400b819602e404683d507c200dc000800901ba12c401d83f307be113405482d903a2002c06c82630ed2019408a807f00fa010c069834b07220e2422c837701ca032402e88c48153032c1ea83e1006e000400480dd09620194046803b0152163c02a40a981960f541f080010012037400580bd011a0e3c01d83f307be0f541f080370002002406e84b1089a02e403a83890722257c02ec0010012032c1f083d501ba002c06c82630ed200ec1f983df006e12c4226808d011e0fdc23e822f11360174050892a811b00ec0048037000202341f083d500da12c406e408d81960024000808d020602b400a85c4811b032c047803b0012000404680cd0f52034408180ad01ba01b406983d90e4600ec036804300a60fdc23f84950152083c216824f04d203a427480f101e6038431d86eb0d92129c0dc40cd811a00241fb80cd091a0f6460e40cd8076002407180cd01db040403640cd81c60a2c06640e38196033411181c10221033660f8008811b038c066808c81c700ec60b8008811b019401d828703c20232066c0cd001600ec065800907ee03ec60b872318721234069843f08250336032800b00a6023c01d8009017e00dc0668103081201b414384b1011a10fc3e58249085a093c130811f01c611fc07484e901e203cc07086a30c761bac32d80ed0ce503ce01d8009017e1bfc31f86a70cbe03b433b40f1801202fc32287170d5a19e433180ed821a03cc1418219036e315a074c03b0dfa1ba438a80e1872e0382032c03700c9033601d8009006e0fcc081806900da0a1c258808d07b2334203ac03b022a231403a88bf117a0c6c34640cb819a032a021c11504da010c0f840cb801200dc00080cb01b203741318249050a02aa065c3d50195034600480011c5d033607f8008819300ec08b804d019207a43bc895d03222532064c115018f298401a8a2a817300ec00483f31be1023e01b808f099102b601d8c390011023e004800104e20994717403b87ba00ec04782630159006608a818500321b72056c009000203fc1eb80d8811f002401b800101fe00ec0598285049101760ba805d0d51022635486a10d0a19bc0b4822a80e718c406e4065854e0aac1244063854e092202ec1750d6611ac383403b801200041eb83e501b900660638e42801700dc15282a904910026005803b0032019418c818b00c6002401b800100ba0b7c1ee80b304022efc19a837c80bb00ec00c800b00ca000419c83dd01660a2c28480f708250066005811700320174145807307221dd40da821680e7002c01d810900d2071c02e80a90516002401b801905b20df4076806303fe000405687230446138406982af0f1e0514047811b00ee1314074827280bb002401b801901da002c0c580630076014c039800107e60424059837f07220f7c1c483d501a234c402e8089040e04d431a86c70d8214cc298827901f212ac11280c9175e150c28f80b913e60d4c0ec858507460e6c0f581e906e102260048073006e0af4536405d80c6002403980370c761bac37286b9095603241038a0a803303b40318009006e00640a2808f05de0d0c20280ec8033002c01d811500ba006409b81091835006602e800b038a1dc4116801880bb018c004803b00a601cc00080f100ba10b4044862904f20334100820713f6149405985cd07be135c33540cd80760224034806f05be03b4005818b00c6002401b800106460df421d854906fe023c00a80ac80bb002c004823b011a03341f3805c81e3) (ReplayFast.packedGroup 6 0xe8e200840514590e7e018816582ca1ce21cece1306250886011822083f704a4673849f03f50e661cc840107fa2e021cccb4d07f62d3a1cbcb5107fa2e0a1c9caab15350e3e0188a1e83df00b40f7438d8062261a1c4c03113a90e1e016802b13590e160f4894886fb297c5234371805a28921b6c19102e10d9e0c8823702e10d961038dec86c30d8448383fb12150d861fe891a86bf0ff44064271805e09c21adc80d07f6204214dce0505350d564b583fb12d90d3e5b483fb16c10d2e5b283fb16b90d061fe8ab885372c6c1fd8b1680af00bc02b41b983720a6a19ec33d005a1ce219ec40507fe00b4569433595b20cce1fe8b04865b0ff45c8408d832e02345d34143867a0cb40a18a4a865b10042028a72864700a4017803510050a66017803511c1095e179802f04ad00860108298862f0ff446742ab89b22dc213dc27b1421094e22d8da4847b0aac11e4247848e094a08bc033022d0c561de839c80030adc000418f8232063a0c0c02f03010c4e56b83fb15a50c161fe88d6860710141ff8a9e85f329dc52942eb98aa230a170c87d07fa219a16ec10101b909f613e8ace85b7020c0504223965a0ff4589418f831e020c111413182622f1c09042d99912346a0c7c0cb031d0a0e01a8aba831f0a0c2028035031d088e05680a1006600c411142d780660282166c3ff16dd0b1e050803300622baa01fc033007d0af60188025109d013626c849d00990a0e056828187fe1caa03ac45d00e909f61fe8aec818704cc061853305f2160213cc373194109de15880d084e70ffc139427587fa2aea139c403167509c601a88e907fa2382136c3ff08062c0a132c3ff12e5098e2d08c8a84c30ff4474425d9bfe2aea12cc49d023630ac247424d882e03a2125c405169508961ff8b2c809b335c247837f0099088e1ff8aec83c30ffc2018b8a83ab0ffc201892683031014022414388062d7a067c3fd110d02b605680cf1a6e02b200ac4650776106c1258305002a0f741ad40cf88ca106c06740ad828602b40c081d5015a050c013883a83ab050c0568a26830329a420d894318e9050e0c0877f065e050a0c0c143083606041dd832f060906060c080ad0151050e0c0814303aa34dc1258087061e18120eac0ad0302050c0ea87d7061e071a0eac4050836250c4e84143815a07843bf83c103aa050c05681e1005a0f043bf81d5035d07860c0822303c200b4111c181114a0604011881e83ab021c63440ad815a066e15a80d082cb10140c740ad82ca106c4a180ad033503861b58930815b075420d822301c202b2111c1d50c0906de4e6832913a9059615a80d103aa05940db81bd804e206a0dbc2b501a206da077c37f01dd06de0b281d5130506d601388368337075420d82b5130e10041ba899082cb06d411282230efe06f40b281b70632106c01381eb03360ffc448888d032632ba0dbc165044a106c0f583ff15862c140db895a82cb06d46e4824d004e0592126c1b51b9208ee1ff8ae0844707541118233804e2772112c1b5044a0f0407d8083150d08be07d8a86844b0754112802703aa17ca112c4051045088e0ea835c836b088c0da802d0309088e013802303750886016881e8433086401680271009087e016890084332384011884a841f00b447841e1804e1ff20eac20f03aa078420d82c4841f00c40c08738840b324c5224203918e230a0fcc461083603a20f8c8bd065223120f7ca23065228aa0f5c46101d107965d785670702310a0f0c18105b5075e012883283ab06040e8c02b006222da0e6ca1f0397009c41a41c7880a07161ff8b54838310140dfc3ff162d06de0f48dc305f906ae10581ab00fd06060db841b037e0b140c081b6837f1014018818e837310141ff8b60836f00c401281b587fe214a0d7c3ff15ed06761ff88f883370ffc42f419981ea21c200ac3bb0029063e1ff8ad2830b0ffc40641818836250c202802b008905e601280310056200a0bbc02d11e505d620183ff16e905a6012816587fe21e20a7c405029d058e1ff8b2482a70ffc488414f87fe2d120a1c3ff123d04de0f18acc825f0214065411f832e306208bc029006a207a08ac19902a501c6038844b081616f2089cb9f1a9d044615880d2821f0dcc27f410d893a116c12683931b81040e0f481d88003000461a40ff80020a0207cc00118bd03de000816481eb00045ea40f3800230ba078c0011b5503a60008bcc81cb000423140e380022fe2070c0011865035e000859c81a7000429340d180023022066c00117c1032e0008bdc800b0004002404d84020132064c31b035902e61fd898e814309f4050800e815b100c4f240a987fe27d2050c3ff1b2501be2d4806e811f0ffc4d0408d984a14ba037cc97009901ae1b48986801f17fc597800e80c30e34627405587021d72007c055001e17fc0b0808c8087138c01dc213091d003e3ed80a1001e27ac0478061133a010c2ff845b093a369411389c31bda0804260400f93d6018400080430bfe00ec15889b1133a34bc4f689230a6614042b3802d11522f540468dbf02b60b7c175800f13b601bc16882cf06fe0c6403584430235028609f808f93d60184046c043007617fc09481df19ce049c22d8c7f1a3612744e181cf082a0abc16f82eb1912138c4ed811b091e0dfc1008c2d05a101861fd89ee8097116c24e8061082a)) (q (ReplayFast.packedGroup 6 0x1f411781030a8a2ebc6728d0b07022b62117cac501922b2203ecb0f159601f456d413995e6255c55f8acf00fb0e0403e40398072068409c81b8807300e450481ad006a032c12540e781f6039a10dc0fb0722086a0dcc0fb064a039e60e822f01b2039c1c74039837200e415d81b9941206b408a80fb18ca06e4065875b04020df41d0840507da0be45898b1d01922c6217ccbc3070200d45a841b981f6325407d832506f906b65048241009228240dc8a31144a06846898a2f035a0c6460b41b9809228246898359034204e46748201019606e41c082f90b622ffc29f87e1148e2e7c02a440f90a600944da4233806208ca1d1c3ff0062280a1bdc3ff06f627d21cfc027111d01761b1805c871f13ec124437d81ba2fb406c4379865e3262192c3d502f50b2601a840e80c310b4030420588360b1400a406180c20c9402b41d186f20b22030c1d1040a01846c7837c864b0744030820502ca372401a837c840b183c0e8c1d10092382a0e8c0491446018402481d104090aee07d821519c232520e8c04907ee106c16281b480c3018415e804903a229140308049057a324a0e8c06100d6012415e83a280d7021c065406180c20aec0e883251305018615d8061071e2612030c06105760e7c0354061874e0184208855f14b9018615d8421074e157c4d180a10472313c019837f196e01845324421874e28c401a8a670656316417c441f94460fde01a8a54874f012415d83a39aba26221b4c03514450aee15d8083019a012410242bb817e0124065860f1c410a2615b8085000908360698142841300cc52e41cd875208e470c418d80662892024c0af0092063414481650062021c1b4418d815e0aec02480af027600c40248d7b015d01760aa805c8277288404e8a26823f2e9c2cd811e815f02bc070c2b7000902be09d80af144e00dc0e640af815e01240c68a21063624dc1b580e117fa28bc1bf83a308b61274248820d06ee0172070c38101c1063601a80ae81c30d4c630857a815f038405780370791055e1bf8c3c815f06340578037146e055c532802d004e22fc41c80fb01a201dc1fa806900ce0c640c58039142a0fdc24e825919fa0a4c0d34157870200b401388bf107203ec03b842100d2019c16f8319031631146578157142906360248037148d02be057813b80920632057c0af01c301240b240af806a0e9c02483c908820e3405780310fa902be070837f070202bc0188981130a264c0568193132a082420084ef132208045e440af81c20e041bf80311326085409d8ca3015d038617282d10aca00c42bf80e106a50e9e0cd802d117e01240cd8a470fc20b9452e83a70fc20b9421043a781f60dfc1c0841f183e299450a82010426064c5df8319074d108616885650afe0d4c1b5893c883f0dfc1c0821b14c9104e016842e86b300d451b424188262972024c24100922894019827713050bfe15880d1079109060248035019600c46bc41cd806a297205cc03514cd01260248a2b14e202e42108373176e10ca05cc421004e20fc1208a6a80930d640e680490172090401688c1086e1102120c30f056230fc1bf838105fe116c24e82411b82343217fc0d1084902e605c81cd004e026c01687ff05fe1142024c37300922edc2184359839a0d6420f8027107a109e1bc8bb6883f07341fd8037006235f21acc1cd0172107c01688c3004e0d6441e441f839a02e404d841f061e0d641d7820b1a1a0f7418a81ab0eb1107e1fd802710810d661878a0906b20cbc68641cd94520734158842b061e0fec516809118d62edc5188a2706c603444c181ff04720ea4257841f084e10a43c08c890ef910ae05c809b1066008c45b842b05ff0cbc2e941cd943e28ec05c81cd061e0fec51f8dcb18d6290c51c844b032f085402040b9887602e40cb8433061e38b45db8c6b05be0d8c53582e3187a00b453d837f05fe23120cbc0b90876065c0138831061e31ac50b8c3f005a0dfc1c088b5143a0cbc1208d0c832f02e421d8197015a009c421830f1c5a2edc63582df06c629bc21a8c3f006229f41bf899508b612746e08502832f10ec05c8197046e064c13b8431061e38b45db8c6b05be0d8c22184ef04020102228c0311035065e0cb80311309065e0248a39004e20d47168bb705be0d8c1718a41086e065c45c40b98876114413b80b888a309dc0188990817300c405c443b94520fec5168451144e09dc4c1843b004a20cc015830f116e30fc1bf82ff865e090417f419788b60c840cb82cf04b2158c2668c2288a30dcc5db88330856012604383bd0091113e51483fb1459112e5208381099e0d246a88036888711041718424888300c44c6443b941a260c5178a27015a0e045188c290af62e7c0128c8510660b7c7164437865e140a21ac2e314dd10ce013883e823f0c8408f4431806206f2217c0270ffd10ae0128982884b00c44c9442386323432210c3fb14f110562c18ce488230af420980350821104e01a8a2688230af40d7440f804e20e2204c2b3057a0b540024407805220ca1fcc547114d0fde200840514c50af604280cc83f710340fd4117822e0af400743f38766219c0138ace876700d41d943ed806a2d4a1f5c3fb11210f4e1ff87fa87a300d412e43cd880a283a1e5c0e3001d05660ac8126879300d41e3c031001d0f0656783b38052212a1d5c74f143d) (q (ReplayFast.packedGroup 6 0xc7c5a34045808a033214bc4e5052d0b1e04e8036858b08ec48642bb88020d1a155cabb15aa23845b68ad884c32d2c1948b56830b00bc1304175830a05d202ac3f90ad201543fc42738346041c03341cd882e04b426c81cd0236062c023422f845e377a12cc22f1691092e200832c848300b41b0423b87f20bf2119cb5916a908be20083fb1689089606889ae82f3183c0bc8ae0844302244d9421b925a0224490421595d60224579421191ce0224476420385a20b3c1bf831907d106361e4818c83e3009c01a887c82eb0c8c0ba88e483df08dc29d41d5961e2ba40448afe82f30fec572402b805605e20d0c1d5040506160168184805700ac1104045857a35ba01cc0390089047615e82d480130024022406588b6096202bc1a1116e068402b88c103de117c15e88bd00920adc01a8065117d015e0d082eb0342047445e8049116e07bc02b88bf083203dc46483810c5a10ba0f7c1a1040504760d088b7059601840f8811c8373106c03a41a1834237ec0dc81a1005e01840f78a6083730ca40dc41e1840e2e9464541a1805e06820e6c45d09b2127412c848f06320aaa0d0c33d06e2068402441bb840e11b20d0c7c5034105e60bc88a480d70ffc201897c808b06ec03581cd037601ac6f981bb00d622ec0228049116e10644a1841283770cf40dd81e100d606e20f0c04500d61f1402441bb80d606860168e0e832f021c01b406b80d606841ff840504ee241a035c02d032e06841ff840500d62b4a0cbc02d005e0ffc57b816507fe065c57684191286008c429419783760ffc0228aed160207841c08197160907861908bfd00460d8c5db885283770754016826c835706ac3ac820a834307840d081e1006206ea032c41900c90786015802d06b906861ff88ac808b01140d081b9039b047445b41b9805e0dc20d0c045034201840f741a180c207c2022c0450342054a0d6c373176d068602283ff005a2b820cfc30f077a0c541ee8d0c808b067c0d080450c1e10145594185806a2022022c19f0342061420282e7008906160138184834300b40cfc60f02c905d6011884e823b00d445f40e187fe10143f840c797360b443f582e515a902e61fe889280e300d4203403980120214070800980e2101405c8039001237240638ad3006a2d32063c3ff00e102e6307803880f3018451e4071801200e46e4807100c2031a01cc079007202e408e80091bde078208ec1ad048102e601c813d035e047405c403980f2002401c81751bde067c5638a1e833f37bc0d6827306b105d603c80090072067c0d68def02ea29540198e20833f00246748201033e37bc00182e904da28b451783810b6624da0cfc1ad022b020c1e44039807201e40cf81a104760ffc136847916022bb408a831b160a309c6f141a1807200240cf8dcb04d9067e0248a22807300e403c83a700620ffc2cc403980120e9c01c841b058a372c1ff8403073d0556019813a829f00d44aa41438476288a03cca0900f204ec1b4823b141201e401a813b859a295203cc0790196059203cc035141201e4065828080f301e40248009145203e61fd8a2d01f2059203cca0907920024504804905920684633819f00f104760048dcb03c1040e1c085508073372c0a140098072002408e8103038e28e416a8a48823b183c081c00904360b1c10d8009007206b41bd813c817300d461d407d80c2293202ec36f1639002601c821b0012027402e807d02c9017604e838d027500263078008807f00fc0504059829e2912004c009007201640dc8add0066084202cc05d00b2002401c81b905b6373c01c82db19d2080405c8bab070200cc6898af2817333a457a821502062c3a02ec0b900b200240dc811d1b9e01740198154837300c408e4139806a089208ec00905b600e2064c3ff126502e602c822f0012016401a813880b3002420f803900120e9c674820101720b6c02c8a1f019235945d54059817e0f24004c11d02ca047400481b9007201645db411d837200e408e8083013a01f208ec11d001206e401c81ad039a10dc1198031138108ce1ff89c7076a2ce41d48e19167a100c10a80411675073601c8009023a06e4018823707fe2edc1b1893303d20cbc5d883a11a19047601c81b901060e8a004c1b9046604740dc8233047606e401c81ad046608bc10d8009007206e4119824a801300241ff89b5039a2c12119c21b046606e212ac0311051092e20183ff08f20454581422f87fe2c1a10dc083007106e601c83a7035b06846748331014a01b205cc0b91461055656e8aef039a2bca09ec04914ad045609e811502aa016c157413987fe2e12073c03501cd00e6066803881cf009c40b407d87fe00c44e9403980fa00e4511840501962b3204dc3ff16ed01f6504803907ee00d420280cb168500e650480390142026c03e803315d5026e01c8a090136028403e80c900bb095401983a912ae2afc11c81e912322ec402e8af08193344c024409b813601f40d78a26813700e4504807d019202840738033080a026c56740e7941200e403e80a10066039a081c3810b2a160c2a3820102062eac08e410392c6040c56540e795e62bd400787e5070230a42bd8b9f0196015456740c980fa282401c818d130501f650483c90073086c01c81b9035a28246ba80cb01ce0e841ea8c1f040217dc09c807d12ba258c064896080fb) (ReplayFast.packedGroup 6 0xa414d40b5856e03ca031c063073a018c15880d10169045e06b89d881ff05846008ce71a523562031c2ff00c503ce0428dd281e30d1411940ef86d60ff43f48b0505ca0b8a071c2bb0599036e6ea835481ab0bec0e840cf805a241205cc3a9001d02d66ce83fb1b2e26e2031c035073100ae157817f02b1008600a801f00ea00ac010828900c502ae0b082d91a3d018e0318037013a0ba203ac02b022d018e0f9884a8057066c00a81611a3e339c5f38c0d048a05d2010c0210053005400fc1611a3e0bbc6738c0d003d008600a80210052018c00a8c0103be00ac013886d0326078443880f105a900ae00a802900c600ac07282b505a9018e0138029002a018c03a80f301b501d6018816119ce01d415a8037013a03444134075806a21fc08b81750a7608c467f4063802a05846738c011a3e105c1338be7039e137c2234029804e018c01380290172005411b853b00620ff403a80e3105501d6015800103e100a6013802900c721cc11b853b06da05c4436880503160b5401880371a420cc441180d500d900a60138063006a00a444582c7110900a600a8c0103be00d411b853b03b614fc5cf83fd110e027404a80750052223204acbad087101d601b888280c721dc04e8037006a21d2014c0290057347c1c18c008053058468f849d19ce08fc0c34015802a00a45e880ef002b00ac00a802900c601d418982cb02f101d630780ff019d00ae00a80630056183c1e0402b8c1e0b5200ac029002a02d45e84015805202ac031809500ea00ac00a841b037607e40f2802302cd06ee0fc802d004e07d4403402b80c600a4055809500ea081420d802b03d6079401281ba83cb2134428808910b106ee10282b1044a06c60688221137506665728b0d01122bea015c20508360ac401380f503320fac103802b1b3e0fec2a2887903ca221a0ccc87b1112022444b407580c600a40558075012b0fcc10c8199109607cc0418094833306c420d82b506021dfc18c822b004e219443481bb033108ae013886e83db034449a40ab805202ac5e880ab01df00a405ac02717962182055c02904be0b8405582b501a20fec20740ab857e215a04acad712a607b4071822b15a202ac2a28511175e02541a980b501dd02ae07d81d903b6080411880ab19fe0aa405e42e184be018c03a83c0857f0ad406880251371097e014802704be0afc11b82e0857f05c40c9889507f6223212fc02704be0afc170c89907f6224a15fc027005a0d6c11b817104df062c186425f804e00d444083fb03e100ae1fd8818805300ac014806304be183c4258219076600945678e1b1359097e30780ff8062009c10c82d51c36208a014c02b00c600a407f860f157503fe031802b00520acc07f402984be183c4258025135a00a456782190656174a12fc60f05aa033e194802710e621b411b802d03262f044028dc510e100ae01580cf0562097c424802504d703444d5425f8056033c15880ff81a235aa015c0cf005603fc03a416785f2238a073ca0101ee27f2015c16701ce033c13b802b02120de212ac26b17ca11da124c1df04a5059e0678075856201d2073c0cf01ce03f6042860081cf033c17f82b1005a00c401380e701fa03440b3853b105503f607b81f51a4203f41d08167104e2ecc41641f59026022440540fd876e3482073c0d104dd033e067806301fa039a0f9c0251359039e07383c08363009c018882281fb0b54073c2b50b49033e03180cf01bf21740138aba819f018c06780df1096009407189ac8003106400040df8062009c0718822819f018c067884b00520094567819b1359033e03180cf004e21cc434823705aa037c29d886d083203dc0f2887081bf08dc2a281db1772077c6d48870819f009c432409781a2282a03ac0d1022d018e04b80cf00c6037c0138401005a106c67680751021018e03180271c49033e031809701ce13f471280cf036203f418d41b1865208dc01680fd101e064c5e088130802043440840fd86560ff42e9825481cf009c04bc2eb012e00941fe82b501a226d206dc0e3022d033e15c803505c1025e1fe80fc80c7025c03180cf01c6036a067c027012f0bac03183fd004a038c4da406380c6025c04e80ce812f018c04e832680c7018c12480e680c7039c067806301ce025c06fc3fd03e1025e0f9836b012e037a073c32700c6388c17583fd01ce03f60148aec81cf0b9415a841b12b60dac20082e3012e009407e409785ca1dfc3eb8319060e353c2ae82be80c7018c067809680c7018c06f809680c7025c031819b01ce009c0d840e785ca039c1b58401187a009c17182b9005a00d40fa8da9110109260138e1e83eb0dfc0bd8812812f025c19340fd81fa26e204bc3fd00c61fa470b836b05ca0b8c15c8e131b522c12031c063012e037e01380db80621cba04bc063012e033e01380ce812f018c04b80d9804e13f204bc1f306d6009c18a8097046208dc2008cff03ea226204bc1df03b62ec42a283a10a22025c06f80db01b2097c0808248863700b440a4315805a0d7a0f9c02707fa2062031c06303e50ba64288025136507ce1fe840e81fb034c4dd406385d2384c0fa81f319fe018c15780fd1962170464a42f991ce237c11d88ec85d30ba4175c3fd10a50ba61fe802311d10b6e1de8d2085ab00d4013886685a30a2c05842cd96d60fec5b142c9863a)))) (q (q (ReplayFast.packedGroup 6 0x3dc06980930836094c0918015001e0034107802f861e38b400b804e802b00a400680f7001e024c15a80d30836094c091804d05460084068801480430c3c028832f0a0603aa00fc029001a003c0d68197002b00c44df40118836116c18083bb1b720f741c583e3097212d42618471179e124a007c021002a007c06f8dff002a007c06c80de801b003c006897900aa183c006800f12f20154158802900ea0134006800f12e225940088977011225ec069802f00861072017c49d08b60ac402680e509c6094c27f811b091e077c1b1829e8023003c006806312ad003e0068dd7001e003401a83fd12a5003e3078011001e0034017814f00520134158803b0112022c0728043006a2582021c029008604fc049408b811200a401a896102ae258a01dc03512b100be07e802880230084007c00d006a2542006c00d0022003c13e85ab078d0046008800d0812183c01a803301ae26b2008c3d1001f183c006c00d001e2dbc008800d001e2b74018803a80230ff45a1400f805201d4026815f001a0044017808b012a028c1038031001e00b406180c71696240c1fc84390202160c2d78363070215a41ab84870106034416983a1092e0fd418c80dd0a1e11ea063c0a3005e022c00683fd01c5030e0068011005e022c04a803104ee003a051c00d0022022c017809505fe0e5a04ac00d15d62bcc10a843906d62b3a045c00d0052022c57683fd01fa2b3a045c00d00620f2a031c0290c02021c1e3402f801a2cb455f83fd16260ac400680311b0a374a008c00d00222b74006801116de00c400783fd04ee2d0a008c02900ea01340178093027e0044021c04300510046006802f005201d404980630446116c026849d01160a9c1298123002237b4100848f052a0a5a045c28b0ef5010e24e804305be0652008c45b0b820042031c02900ea00bc049813f009a116c0748dbf05be1074021c49d08b613740518cb9091d00ee70e80ca805f00a422d8075009a1274021400d806a00ec09b807500c600a4006804d006a00ec06180f3005e30040ef80b5066a081c0ec853f173e2e7409a818b01160254193408b80660a6404589ac805f01d40318029001a013401a803b0186057c079802f006603d419b80ef15b20e041fc8569018d03d61a682b701ea0ff46b68dd281eb0a9c47089ad077e021c12182dc818700a422e849d01561374051848f06fe0804049813f026614cc2b380c7026d024e16c8126807700a403a8063006a013407982b10076024c15880c3006606c2061c02908ba0dcc13c83b118e615942b4854309e200cc29c89ba8077117424e84dd0075028e26e811a811701dc122404d82be05fc728812b02b60872006c02900c611741268035026e00a403a8063006a1174126839502be03cc00680ff039a061456888e115b2278c185400d805201d40318035001a1174126839501e60cdc02683fd06d61fa421c82e501ea2c12026c02908ba093420b815f0fc600cc4d6804d15b2081c1fc83650b0616bc0be82430205013601480e5085a117424e84d9009a046c247853f0af60dfc10080a303ba030c1ab81d9011605240a3827b0c15041e0bf8159034d03d624e845d09b2335c0e9848f06fe04fc2d3404d80521174026406381ea018c01a813681eb018c1588035012700cc112406380c609c404980f500e9018e01480750126018c03b8d1f02c205fc622810700ce0bbc034828707ae0c4460e8cd4812703cc05a809302a200d40ba81791b4600bc470836b022505d601a817502f300bc47741758052368c01781570421054607980b5012600d40a882b907fa0cdc1b58b0702270b941d28bf706a215ec17b811282a300d40a88adb00660ac406889bc82a302d40798035005205445688033135a05e40ba8ad882f30e041fc841482eb03441fa849d04a633dc0ef81750b06151c0ed81d90462080460e83d9091d05d65fb8363099238420a8c0f3016a00d401482b10066054404481571bf2032a0abc45b093a094c27f81df06c62fdc60184c082a303444d94093806a1f9c04987ef00520ac404487ed04a613fc06881df06c634cc3ec40f39c0203cc14140ff9a3e05fc03b827281eb165c68f816105de331a079c2b11b3200d413540f180ee0ce461c40e396f603561b5843880c7057463f405587fa25a2014c05500c600a401080d505ce0e7206ac055073a038c0318029004201541878bb71c5a33c41b182df07de0354686803708f20fec0cc8afb15ca055c0cf40e380aa0e74031802901e6008202ac02901c6015415c8409045d015603181510836038c15c802900420ad4016836101ea03fc1258055006203c4180878282a3038c014806302a20b1c1a24151805a0ae415d8361046e14ec018834105b61e0a071c0290042018c0a880e30122106c1208ced04b1038e144815100520084031842701c60ca412c415180c600a401082b50512054420d809101e208ec07a834e82a30a24014802100c605d40a880e381c608dc29d834a82a30c3c716817919e215942b483ef01aa150c27880311a1a14e401b8187187e0dfc0cf815107f637820cfc1fb1b81061e4fc83fb1ad105e61878e2d19e20b7c06a8423059d05d6014802100c61f14071823706da05c4137836080530a6c0148063061e0744014829b00c603ce187819f01e6059e2cb81aa81e70cbc1d78d0c8053) (ReplayFast.packedGroup 6 0xadc15a8ddb011a0ad4050809312f62e246e88a6481270ad415b83c30566081c35f86c30702052a046c2b705620acc15a8a4716862d2c5a8818f07020f0c54e8710811703ec15a82d68113000c47e8068810301dc04040878046085a040c10912ce01a203fc05705620ad40c0828080bb09a46ab402385160a34033401780fe023418288cf0102022c02e88d707fe015c011808711ba116c24e80f7012636fc129801704aa089c465804f0111021e0468305119e234404388d51a460c3c04a408d860a183c467405d811a2004048805c804709dc12b80231982234a04ac801011b009c465408b8342000459788da810f022c0438de91145022e6da803711a50226013880081030fec46b407f9b6a234a03cc23504722bd203ac2351c6901c65548001031e2972037c027132d01b6114822d0251019600080ac80c3018450d4063991a002202ec31711ad01466da8a85005a234a025c009141900be000805100ba28bc0178a27145205941fd810f145900be000805d145e0144518804900ae04b41d2816500ca2eec031831905be01b40888d1d009600bc21e8ba080db0004227406580920bcc1bf8065089e044424e829d0235019649b8a3100ae0194516891905de05ec050406589c2046a031c56119c901760008165000201740978a2680bb081c028800114620e941c0835700de15ea028c001031e28a402880f9145501460008060808b01dc022804d0212019a026c04d0386069c1518183009b0c4461b404580ee0ad401b80d1008a019c0538099014a356465d840d07ce124a022c23d034e0a8c6a6404387fe2a92011c0431146008c40e4043804a0c2201dc00102c900be000807080530cac194818918b21fca00ac029080a00a40df860f002900a60008079000200541948358804300046494015802a101400a800103cd00560168001002a067402b401f805a00040a98056802b005400f80210381007e09c8015800228cc51a8049003e0052010c3ff004e00c442f8437138d007e12d81ca802b00041ac401181e20f0a007c3a5017100360578a44800300040068011003e00340078001002a008417388e10b560e1a010c015002200a4006800103720434194860f008a278456c8ad515b60dfc103848907f216ba00ac0110002003400a801f823a00da00ac029001a003c000801505ce00440dc8329025a02dc00f401580220034000860f008a372400a8021032600c46fb8117000100860108011002a081c000800d13c20dfc007860f00523724022832906560b2c0268b67046e2eac0b881b7031603b2010c0010c1e00340088dc9008a0af4179826103de2d6a00ac001019a01143078029021a00c41284011801a003c000801115860b9c13a40118002183c02280cd0062360a000c0150042078c00080150022008403f805100ba0086008801500520034007800100420134151815f005e01b4048830f1c5a1f1466081d5041602f407582df0a060f8c18c83dd00762b9c571808d11c500ee00683b70052003c0268105017e0a9c0af82030aca15a42a184f10a7237e41be80b0805f004400a8029001a003c01082b508b603dc069849d0126106c09f8253024600bc6f68acd11c22b541008ba90101004600a800100422b0c55e8ac104ea00a4006800f11be0c3c5db8e2d0f8a0d8c16f8ac51c4e059c17183210a060f8c0328ac8800300a400682b500860084031801503c600a400680150042018c01d800100220ff44748b07023e2c02008c02100c600a4006800f00220172031c029001a003c008803b000206b41a68015159a2b6415588e115aa047c1bf8d7719ba2b6a008c001009a0a9c15180ab012600440cb8253024603ac176403b8052003400781ad002a0972010c0150052003400782b5016a018c010805500da01d401d8ade80eb018c03a80b5004200a4006800f00aa01b400a807f87fa2bdc06a895a80eb02d4031802100520034007805500ba01b6006801515a22b3456c820704760e041fc841b083216bc56d848915a9018e00a8029001a003c561805504e9017600a8332807702746e94015801a00540188037013a0ff46b44015802a003405a805100760174031841b043e0034036823b019d01b6016890c80c7014400a80b50076017410f800d025a007c05b819118da1064162405d8052003c02682a7001a024418787c5198201fc027817300ba018c01689131822245a031cb7906ce245202ec00f005200341878167009a02fc28183e3076e041471682df01221f1415a82030aca15a42a184f1005a086c29d8539046e025a01dc029001a0ad40218029001a003c02a8015009a00ec00682b501a20d0c29d838880ab057c0268cc1017a0cbc08587c905a201b2028c0b50052003407b800f01260ad4069841b04a6048c055804d054e008401782ed181e0ddc70840218052003407b800f01260ad4069841b04a6048c02680ab054600841788dbe8087106c1ba401f82e208dc016890e802b007c00a804302ee083c007800d176e38b41b182df005a23fc17188f680870054007800d00862c4401884371381010e007800d00860244018819b137d010e00682b50086014458a8b1f163a01741c083491b06374a028c00f001a2edc716836305be10dc02882e300622712028c0311395010e007800d0052013401dc1a306190056014800d056a)) (q (ReplayFast.packedGroup 6 0x2ecc1068a50805f0ca403e402b8036297c012c035003d008614481c6803f007c0108b2f003d00860008ddd0042005c00c8a8100022882010c119003f00640b2401180320c0a006c021006a007c144800d00220024021401f801a007c09d400d80020064597800c8043078c00c8acc80230a24008401f8002009400f802b004229141d3825b036900ae1ff840500322d12012c0010285008e1c08567175e32141698ba306ae0e6c19f83c518e1007602b8d210091003e0018872801b003c54c4005800a003200dc005006d000e00280028033001406540118012284a003c001002a0492002c0190002001c0028085002207146bf4011803200046f24007800a006c0418085002200740038085000a020c054401d800e00c40028085035d001e0008085000e183c0028d81027a015c12d82c0800f00140418085000e0064000820901410066002801b01060214008cdfd133d001e0418119014200cc002808518750016002860f013a020c0038001007e02740038001000a0ca403e801d000e00c401d4007803602740418999013a00f2002c0050056006400d8a88800b00ac00d8007008e0012003c02f00560064042804b0056008c00c801b000e009442240078022006c01580190046251404e8a8101222edc1878a8f00ea0d8c69183a912322ec45468249000d00be0158019003629fa015c023003201146e7801900220114017818f004602740238acf00f200ac01c40478066008a017c001144a00bc50f4045802200040118019013a011451080570092096c0eb404580ca00440118019013a020c022804707fe2b0c1da802a808f2aec56d834307522eca022c01900ca00e61ff826d08f213fc58240238032020c011800106ba36ca011c019003636da00cc0110036020c01180190062023a00cc0110046006c08a80190062379a00cc0110046027400d8083006226644d08019061e0fec4d2805502cd006600d808300220064011c031004500ae2d08bb88047000401180c91aa9008e0118001010600ac05080570092096c0de402b80460054041818f03d20ffc2018263077200540f48083004e076c1e488290a7e2e744ff8cc101ce0bd43ee4023800202740418031130e00761ff824680230044018801b01060072008c01b0106004400ec99b0002277a008c09d0036004454c809d00020162008c01b0022000454140118036288c0218a2302c6004400e806501350076008826503d234cc1b18bb702d100460aa801b0002004200dc085165e002200cc06f1039005e5978038800f2a2c0038013806a0012003ca8b0336001a008c0330009001e01889a4800b2a141e482770725000e00282b5056e018c0038001000605740368d5900a1003e1fe8aa48007003c03b800304e6001c0bf802b00ba04aa001c00f00e20184007807100ee000c1f28011004623f2008c007056e018c083400f856a0adc031800700020142003c2b700c60fd41f88045000e004400780530026113422281c91b160e4424a4013808a1384008400f8022001c022800f056e018c00b807700d230e40098045000e01dc03483f1088a006404f801a80330fc40228007088a01dc00883f51816123a009c2b501420adc15884d903fe0f6c0094011800e004403b810900d100460088007008a0adc031800307e2007415382ad08ae085c224823d07be006200ec011000e011415b806307e200742248293034900760088045000610fc00e80bb07be011c14a828f0165011e15b83df00c6000c1f8821719b202ca00ec045002210fc1f88cd900060f3c008401b803a102c00d4011801e0adc0318007008a0fc42268445155e07246c581a505220a1c15b806300060fd41f882b501660f5406e84b9014203ac4a5804e800f011400782b700c6000c1f882b5009a011c0508073000e016c02b83dd19b20f5c059821705460a1407581f7018a00cc008405b86720112009c94b0da20d0c03a83cc800f01cc0268045001e0adc031800305620fd41f88007072233641f189670166111c246805f04260ddc605807b00260abc127805b128e07f434982c30d561c34330827f09ce06cc0a6404f8da219240608620808f013402283f1009e01ec1f2804707ae019c039c0bb12cd019e0018066809f0134022804f054a0a9c00183f119b2011c1eb806786fa02ca027c073055a0aa40c18067009d01ce026804500060ac41f882b519b20f5c1f1831100e603742238d450485019e15882b5062101361f282b700c6003c0228003056a019c03d8077034a0a1c1eb804d01ba0282033c045056e018c00182b1056a019c19c83d701ba0a1c6958311009d019e02282b5001e0284026c2b700c60ce46f4404585660ad4022833b00c20ac415b80630099018615982b5067601dc1f28066808b003c15b806300c20114038c2b700c601dc5d080690522069c61c823c808b10140d482b3056a0cec00b82b1153602dc164868e80230e14549400f801e005415883aa801f01fc15b8063056201c4022808100fe0adc15a801101e202840ff8087006601e4368800f1abd021e03f80f1056a02840438405056e0ac415a80331695021e15882b705410206040818f00fe0acc07883a681030ad4050818f031901c603f8077056e018c15982b5010202ec043808901f60f84045808d031e01c452a8a650702081c35f408d811a) (q (ReplayFast.packedGroup 4 0xbf401184190f990046000801f000e0a240028009046e003c5dc85410b3e15d42a282070016051400183ff006a1fd43c4801100460032007c01f002600d4007801916a1003e000801f0026003c1ff803116c210dc500400f8002007c009800307fe009c4488007003e0004002800907fe009c10381410015000e000801f07fe009c00c800310d5002600083ff001225fc000800900260ffc202800f002a2e52007c01f0012009c00c800e802b001c00080050012141c1e940138032000401080250026000c0008405003e009c00d801910cd004e003801f000a000420280170026051400e81e90ee6080400a81db02de05b4098401d801200644b74017803e001c0008005002605140058201046e100c01880151a0a005c158804103d9005e00f8007000208dc0ed81df1a0a036c00f800708b608dc24e8d03002e123c25d857d099a167c2564015800a007c0008013028a14fc29e8b9d0a520eb40b580150241005e22d849d1b622fd424840158082001c00081e900d5002e003801f00160012009c01901c20002008c60f000200140a287f0801300140c78000800f001c002c0170022000600c8005165e007c00280010036004a002c289000a00243a3400585120a8400f802b002a0094523806514a608dc15a802f001a001400e84190742) (ReplayFast.packedGroup 2 0x84050002007c0028007002600241ff802d001a000c00582071251000e00f8001000a003400183ff005a1f4a006c00700020014144800300120ffc0078207001605143fb8007003e00040028009046e003c5e08193040e002c0a28011005200345dc85410b3e15d42a3854507fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20782 : (runProg 6 (evenMask 217) (s20782,get4 s20782 0) p20782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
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
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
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
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h66 h67 h74 h75 h85 h89 h110 h111 h115 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s20782 := ⟨⟨⟨⟨⟨⟨(R u65 Z31 65),Z6888,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1360,(R Z7481 u118 118),Z1360,Z1360⟩,(R u50 (R u49 Z2530 49) 50),Z4088⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z7013,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u32 Z1581 32),(R Z7568 u85 85),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z3005,Z4362⟩,⟨⟨Z764,Z7128,Z764,Z764⟩,⟨(R Z1920 u69 69),(R (R Z7678 u85 85) u118 118),(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z3357,Z4650⟩,⟨⟨(R Z1142 u85 85),Z7398,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2203,(R Z7809 u118 118),Z2203,Z2203⟩,Z3704,Z5721⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z6935 u89 89),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1444 96),(R Z7502 u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2748,Z4172⟩,⟨⟨(R u75 Z545 75),Z7068,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1642 32),Z7593,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R Z3101 u108 108) u128 128),Z4426⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z7154,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1996,(R Z7697 u89 89),Z1996,Z1996⟩,Z3463,Z4718⟩,⟨⟨Z1193,(R Z7418 u118 118),Z1193,Z1193⟩,Z2295,Z3828,(R Z6301 u85 85)⟩⟩,⟨⟨⟨(R Z273 u2 2),Z6956,(R Z273 u2 2),(R Z273 u2 2)⟩,⟨Z1490,(R Z7520 u89 89),Z1490,Z1490⟩,Z2823,Z4226⟩,⟨⟨Z621,Z7088,Z621,Z621⟩,⟨Z1749,(R (R Z7636 u85 85) u89 89),Z1749,Z1749⟩,Z3184,Z4494⟩,⟨⟨Z990,(R (R Z7210 u74 74) u118 118),Z990,Z990⟩,⟨(R u48 Z2038 48),(R Z7728 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3557,Z4911⟩,⟨⟨(R u32 Z1221 32),(R Z7435 u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2341,Z3878,(R Z6525 u89 89)⟩⟩,⟨⟨⟨Z335,(R Z6989 u89 89),Z335,Z335⟩,⟨(R u96 Z1547 96),Z7542,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u113 Z2930 113),Z4288⟩,⟨⟨Z692,(R Z7108 u85 85),Z692,Z692⟩,⟨Z1819,(R (R Z7655 u85 85) u118 118),Z1819,Z1819⟩,(R u111 Z3254 111),Z4562⟩,⟨⟨(R u116 Z1031 116),(R (R Z7236 u74 74) u85 85),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2135,(R Z7761 u118 118),Z2135,Z2135⟩,Z3644,Z5163⟩,⟨⟨Z1309,Z7457,Z1309,Z1309⟩,(R u112 (R u111 Z2434 111) 112),Z4002,Z6798⟩⟩⟩,⟨⟨⟨⟨Z158,Z6893,Z158,Z158⟩,⟨(R u75 Z1394 75),Z7486,(R u75 Z1394 75),(R u75 Z1394 75)⟩,(R u116 Z2672 116),Z4118⟩,⟨⟨Z471,Z7019,Z471,Z471⟩,⟨(R u96 Z1601 96),(R (R Z7573 u85 85) u118 118),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R (R Z3025 u51 51) u57 57),Z4378⟩,⟨⟨(R u111 (R u75 Z768 75) 111),Z7133,(R u111 (R u75 Z768 75) 111),(R u111 (R u75 Z768 75) 111)⟩,⟨Z1934,(R Z7683 u85 85),Z1934,Z1934⟩,Z3412,Z4666⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z7402,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u111 (R u75 Z2228 75) 111),Z7817,(R u111 (R u75 Z2228 75) 111),(R u111 (R u75 Z2228 75) 111)⟩,Z3719,Z5997⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),(R Z6941 u118 118),(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨(R u96 Z1451 96),(R (R Z7507 u85 85) u118 118),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u50 Z2752 50),Z4190⟩,⟨⟨(R u75 Z557 75),Z7074,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1648 96),Z7605,(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z3115,Z4442⟩,⟨⟨(R (R Z933 u66 66) u114 114),(R Z7165 u118 118),(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z2015,(R Z7704 u89 89),Z2015,Z2015⟩,Z3488,Z4733⟩,⟨⟨(R Z1197 u85 85),Z7422,(R Z1197 u85 85),(R Z1197 u85 85)⟩,Z2314,Z3852,(R Z6381 u118 118)⟩⟩,⟨⟨⟨Z293,(R (R Z6971 u85 85) u89 89),Z293,Z293⟩,⟨(R (R Z1514 u85 85) u89 89),Z7524,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R Z2836 u115 115),Z4236⟩,⟨⟨Z634,Z7093,Z634,Z634⟩,⟨(R (R Z1763 u66 66) u114 114),(R (R Z7641 u85 85) u89 89),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,(R (R (R Z3208 u110 110) u118 118) u128 128),Z4514⟩,⟨⟨Z997,(R Z7219 u74 74),Z997,Z997⟩,⟨(R u48 Z2048 48),Z7738,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3566,Z4921⟩,⟨⟨(R u96 Z1236 96),(R Z7440 u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2359 48),Z3883,(R Z6609 u118 118)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z6994,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1557 96),(R Z7547 u118 118),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2958,Z4302⟩,⟨⟨(R (R (R Z719 u74 74) u80 80) u110 110),(R (R Z7113 u85 85) u118 118),(R (R (R Z719 u74 74) u80 80) u110 110),(R (R (R Z719 u74 74) u80 80) u110 110)⟩,⟨(R Z1844 u52 52),(R Z7659 u85 85),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u48 (R u32 Z3280 32) 48),Z4582⟩,⟨⟨Z1044,(R Z7249 u74 74),Z1044,Z1044⟩,⟨Z2144,Z7766,Z2144,Z2144⟩,Z3651,Z5198⟩,⟨⟨Z1315,Z7461,Z1315,Z1315⟩,(R u111 Z2453 111),Z4018,(R (R Z6824 u85 85) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R Z166 u3 3),Z6898,(R Z166 u3 3),(R Z166 u3 3)⟩,⟨Z1404,Z7491,Z1404,Z1404⟩,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z4130⟩,⟨⟨(R (R Z481 u2 2) u9 9),(R Z7029 u118 118),(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1606 96),(R Z7579 u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R Z3049 u115 115),Z4394⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7140 u118 118),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),(R Z7688 u89 89),(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,Z3418,Z4676⟩,⟨⟨Z1160,Z7408,Z1160,Z1160⟩,⟨(R u111 (R u75 Z2234 75) 111),(R Z7846 u118 118),(R u111 (R u75 Z2234 75) 111),(R u111 (R u75 Z2234 75) 111)⟩,Z3758,Z6115⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z6946,(R u5 (R u1 Z211 1) 5),(R u5 (R u1 Z211 1) 5)⟩,⟨Z1466,(R Z7511 u85 85),Z1466,Z1466⟩,Z2796,Z4200⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z7080,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7614,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R Z3131 u53 53) u57 57),Z4458⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z7188 u74 74),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z2019,(R Z7709 u89 89),Z2019,Z2019⟩,Z3503,Z4740⟩,⟨⟨(R u32 Z1203 32),(R Z7426 u85 85),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u111 Z2333 111),Z3860,(R (R Z6449 u85 85) u89 89)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z6975 u85 85),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1520 32),Z7529,(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2864,Z4250⟩,⟨⟨Z647,Z7098,Z647,Z647⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7645 u85 85),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z3233,Z4536⟩,⟨⟨(R u116 Z1019 116),(R (R (R Z7227 u74 74) u85 85) u89 89),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R Z2105 u9 9) u33 33),Z7746,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3613,Z4926⟩,⟨⟨(R u96 Z1244 96),Z7446,(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2363 48),Z3974,(R Z6726 u118 118)⟩⟩,⟨⟨⟨Z377,Z6999,Z377,Z377⟩,⟨(R u96 Z1561 96),(R Z7557 u118 118),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2984,Z4326⟩,⟨⟨Z724,(R Z7118 u89 89),Z724,Z724⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z7664 u85 85),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z3328,Z4614⟩,⟨⟨(R (R Z1064 u17 17) u53 53),(R Z7257 u74 74),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z2162,Z7775,Z2162,Z2162⟩,Z3680,Z5224⟩,⟨⟨Z1333,Z7466,Z1333,Z1333⟩,(R u113 Z2516 113),Z4054,(R Z6843 u118 118)⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R Z6912 u74 74) u118 118),Z187,Z187⟩,⟨(R u32 Z1424 32),(R Z7496 u118 118),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u113 Z2719 113),Z4150⟩,⟨⟨(R u75 Z539 75),Z7035,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨(R u32 Z1630 32),Z7588,(R u32 Z1630 32),(R u32 Z1630 32)⟩,(R Z3074 u52 52),Z4406⟩,⟨⟨Z883,Z7145,Z883,Z883⟩,⟨Z1977,(R Z7693 u89 89),Z1977,Z1977⟩,Z3452,Z4694⟩,⟨⟨Z1180,Z7413,Z1180,Z1180⟩,(R u48 Z2248 48),Z3820,(R Z6193 u74 74)⟩⟩,⟨⟨⟨Z261,Z6951,Z261,Z261⟩,⟨Z1485,(R Z7515 u89 89),Z1485,Z1485⟩,(R (R Z2813 u51 51) u53 53),Z4212⟩,⟨⟨(R Z590 u11 11),(R Z7084 u89 89),(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1712,Z7629,Z1712,Z1712⟩,Z3157,Z4474⟩,⟨⟨(R (R Z985 u67 67) u115 115),(R Z7205 u74 74),(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R u111 Z2023 111),(R (R Z7723 u89 89) u118 118),(R u111 Z2023 111),(R u111 Z2023 111)⟩,Z3519,Z4769⟩,⟨⟨(R u32 Z1215 32),(R Z7431 u85 85),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u111 Z2337 111),Z3869,(R Z6465 u85 85)⟩⟩,⟨⟨⟨Z310,(R Z6980 u85 85),Z310,Z310⟩,⟨(R u32 Z1532 32),(R Z7534 u118 118),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R (R (R Z2890 u104 104) u118 118) u128 128),Z4270⟩,⟨⟨(R Z666 u69 69),Z7103,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z7650 u85 85),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,Z3248,Z4550⟩,⟨⟨Z1027,(R (R Z7231 u74 74) u85 85),Z1027,Z1027⟩,⟨Z2116,Z7751,Z2116,Z2116⟩,Z3619,Z5060⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z7452,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u112 (R u111 Z2430 111) 112),Z3984,(R Z6781 u85 85)⟩⟩,⟨⟨⟨Z382,(R Z7004 u118 118),Z382,Z382⟩,⟨(R u32 Z1575 32),Z7561,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R Z2994 u114 114),Z4346⟩,⟨⟨(R (R Z749 u11 11) u47 47),(R (R Z7123 u89 89) u118 118),(R (R Z749 u11 11) u47 47),(R (R Z749 u11 11) u47 47)⟩,⟨(R u5 Z1886 5),(R Z7669 u85 85),(R u5 Z1886 5),(R u5 Z1886 5)⟩,Z3351,Z4634⟩,⟨⟨Z1105,(R (R Z7267 u74 74) u118 118),Z1105,Z1105⟩,⟨(R (R (R Z2185 u74 74) u108 108) u110 110),Z7796,(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R (R Z2185 u74 74) u108 108) u110 110)⟩,Z3697,Z5241⟩,⟨⟨(R Z1355 u89 89),Z7471,(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R (R (R u113 Z2521 113) u114 114) u115 115),Z4066,(R Z6875 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R Z6889 u85 85),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1362,(R Z7482 u118 118),Z1362,Z1362⟩,(R u50 (R u49 Z2531 49) 50),Z4092⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z7014,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨(R u32 Z1582 32),(R Z7569 u85 85),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z3006,Z4366⟩,⟨⟨(R u111 Z765 111),Z7129,(R u111 Z765 111),(R u111 Z765 111)⟩,⟨(R Z1922 u69 69),(R (R Z7679 u85 85) u118 118),(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z3375,Z4654⟩,⟨⟨(R (R Z1143 u85 85) u118 118),(R Z7399 u85 85),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R (R Z2212 u11 11) u47 47),(R Z7810 u118 118),(R (R Z2212 u11 11) u47 47),(R (R Z2212 u11 11) u47 47)⟩,Z3706,Z5733⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z6936,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨(R u96 Z1445 96),(R Z7503 u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2749,Z4178⟩,⟨⟨(R u75 Z548 75),Z7069,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1643 96),Z7594,(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z3105,Z4430⟩,⟨⟨Z920,Z7157,Z920,Z920⟩,⟨(R Z2001 u47 47),(R Z7698 u89 89),(R Z2001 u47 47),(R Z2001 u47 47)⟩,Z3464,Z4722⟩,⟨⟨Z1194,Z7419,Z1194,Z1194⟩,Z2300,Z3829,(R Z6353 u85 85)⟩⟩,⟨⟨⟨Z287,Z6958,Z287,Z287⟩,⟨Z1502,(R Z7521 u89 89),Z1502,Z1502⟩,Z2828,Z4228⟩,⟨⟨Z622,(R Z7090 u118 118),Z622,Z622⟩,⟨(R Z1759 u114 114),(R (R (R Z7638 u85 85) u89 89) u118 118),(R Z1759 u114 114),(R Z1759 u114 114)⟩,Z3191,Z4496⟩,⟨⟨Z991,(R Z7212 u74 74),Z991,Z991⟩,⟨(R u48 Z2039 48),Z7733,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3559,Z4913⟩,⟨⟨(R u96 Z1229 96),(R Z7436 u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R Z2346 u110 110),Z3880,Z6541⟩⟩,⟨⟨⟨Z336,(R Z6991 u89 89),Z336,Z336⟩,⟨(R u96 Z1548 96),Z7543,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u113 Z2933 113),Z4290⟩,⟨⟨Z695,(R Z7109 u85 85),Z695,Z695⟩,⟨Z1820,(R Z7656 u85 85),Z1820,Z1820⟩,Z3255,Z4566⟩,⟨⟨(R u116 Z1034 116),(R (R Z7237 u74 74) u85 85),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z2136,(R Z7762 u118 118),Z2136,Z2136⟩,Z3645,Z5176⟩,⟨⟨Z1310,Z7458,Z1310,Z1310⟩,(R u112 (R u111 Z2435 111) 112),Z4006,(R Z6819 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z6894,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1395,Z7488,Z1395,Z1395⟩,(R u116 Z2673 116),Z4120⟩,⟨⟨Z475,Z7021,Z475,Z475⟩,⟨(R u96 Z1603 96),(R Z7575 u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z3032,Z4382⟩,⟨⟨(R u111 Z770 111),Z7134,(R u111 Z770 111),(R u111 Z770 111)⟩,⟨Z1941,(R Z7684 u85 85),Z1941,Z1941⟩,Z3413,Z4670⟩,⟨⟨Z1148,Z7403,Z1148,Z1148⟩,⟨(R u75 Z2231 75),(R Z7824 u118 118),(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3721,Z6045⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z6942,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨(R u96 Z1452 96),(R Z7508 u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2754,Z4194⟩,⟨⟨(R u75 (R Z559 u67 67) 75),Z7075,(R u75 (R Z559 u67 67) 75),(R u75 (R Z559 u67 67) 75)⟩,⟨(R u96 Z1649 96),(R Z7607 u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z3121,Z4444⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z7167,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z2016,(R Z7705 u89 89),Z2016,Z2016⟩,Z3498,Z4734⟩,⟨⟨(R Z1198 u85 85),(R (R Z7423 u85 85) u89 89),(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2315,Z3854,Z6393⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z6972 u85 85),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z7526 u118 118),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R Z2838 u115 115),Z4238⟩,⟨⟨(R u5 Z638 5),(R Z7095 u85 85),(R u5 Z638 5),(R u5 Z638 5)⟩,⟨Z1765,(R (R Z7642 u85 85) u89 89),Z1765,Z1765⟩,(R (R (R Z3210 u110 110) u118 118) u128 128),Z4522⟩,⟨⟨Z1010,(R Z7220 u74 74),Z1010,Z1010⟩,⟨(R u48 Z2050 48),Z7741,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3589,Z4922⟩,⟨⟨(R u96 Z1238 96),(R Z7442 u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2360 48),Z3884,Z6641⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R Z6996 u118 118),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1558 96),Z7548,(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2959,Z4310⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u110 110),(R Z7114 u85 85),(R (R (R Z720 u74 74) u80 80) u110 110),(R (R (R Z720 u74 74) u80 80) u110 110)⟩,⟨(R u116 Z1847 116),(R Z7660 u85 85),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u48 (R u32 Z3283 32) 48),Z4586⟩,⟨⟨(R u5 Z1045 5),(R (R Z7252 u74 74) u118 118),(R u5 Z1045 5),(R u5 Z1045 5)⟩,⟨Z2145,Z7767,Z2145,Z2145⟩,Z3654,Z5200⟩,⟨⟨Z1316,(R Z7463 u118 118),Z1316,Z1316⟩,(R u48 Z2469 48),Z4022,(R Z6825 u85 85)⟩⟩⟩,⟨⟨⟨⟨Z184,Z6899,Z184,Z184⟩,⟨(R u75 Z1405 75),Z7492,(R u75 Z1405 75),(R u75 Z1405 75)⟩,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z4134⟩,⟨⟨(R Z482 u9 9),(R Z7030 u118 118),(R Z482 u9 9),(R Z482 u9 9)⟩,⟨(R u96 Z1607 96),(R Z7580 u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R Z3050 u115 115),Z4396⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7141,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z7689 u89 89),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,Z3420,Z4678⟩,⟨⟨Z1161,Z7409,Z1161,Z1161⟩,⟨(R u75 Z2235 75),(R Z7847 u118 118),(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3761,(R Z6121 u85 85)⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),(R Z6947 u85 85),(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨Z1477,(R Z7512 u89 89),Z1477,Z1477⟩,Z2797,Z4202⟩,⟨⟨(R u75 (R Z564 u67 67) 75),Z7081,(R u75 (R Z564 u67 67) 75),(R u75 (R Z564 u67 67) 75)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7615,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z3141,Z4462⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z7197 u74 74) u118 118),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u111 Z2020 111),(R Z7711 u89 89),(R u111 Z2020 111),(R u111 Z2020 111)⟩,Z3505,Z4751⟩,⟨⟨(R u32 Z1206 32),(R Z7427 u85 85),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u111 Z2334 111),Z3861,(R Z6453 u85 85)⟩⟩,⟨⟨⟨Z300,(R (R Z6977 u85 85) u118 118),Z300,Z300⟩,⟨(R u32 Z1521 32),Z7530,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R Z2865 u52 52),Z4258⟩,⟨⟨Z654,Z7099,Z654,Z654⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7647 u85 85) u118 118),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R Z3234 u47 47),Z4538⟩,⟨⟨(R u116 Z1022 116),(R (R Z7228 u74 74) u85 85),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7747,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3614,Z4933⟩,⟨⟨(R u96 Z1245 96),(R Z7448 u118 118),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2364 48),Z3976,(R Z6743 u118 118)⟩⟩,⟨⟨⟨Z378,Z7000,Z378,Z378⟩,⟨Z1570,(R Z7558 u118 118),Z1570,Z1570⟩,Z2985,Z4330⟩,⟨⟨(R (R Z746 u11 11) u47 47),(R Z7119 u89 89),(R (R Z746 u11 11) u47 47),(R (R Z746 u11 11) u47 47)⟩,⟨Z1871,(R Z7665 u85 85),Z1871,Z1871⟩,Z3333,Z4618⟩,⟨⟨Z1095,(R (R Z7260 u74 74) u118 118),Z1095,Z1095⟩,⟨Z2170,Z7781,Z2170,Z2170⟩,Z3682,Z5236⟩,⟨⟨Z1348,Z7467,Z1348,Z1348⟩,(R u113 Z2517 113),Z4056,Z6844⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z6932,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1426 32),Z7497,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u113 Z2724 113),Z4154⟩,⟨⟨(R u75 Z541 75),(R (R Z7042 u74 74) u89 89),(R u75 Z541 75),(R u75 Z541 75)⟩,⟨(R u32 Z1631 32),Z7589,(R u32 Z1631 32),(R u32 Z1631 32)⟩,Z3075,Z4410⟩,⟨⟨Z894,(R Z7147 u118 118),Z894,Z894⟩,⟨Z1989,(R Z7694 u89 89),Z1989,Z1989⟩,Z3456,Z4702⟩,⟨⟨Z1184,Z7414,Z1184,Z1184⟩,(R u48 Z2253 48),Z3821,(R Z6205 u74 74)⟩⟩,⟨⟨⟨Z262,Z6952,Z262,Z262⟩,⟨Z1486,(R (R Z7517 u89 89) u118 118),Z1486,Z1486⟩,Z2815,Z4214⟩,⟨⟨(R u75 Z599 75),Z7085,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨Z1723,(R (R Z7633 u85 85) u89 89),Z1723,Z1723⟩,Z3158,Z4482⟩,⟨⟨(R (R Z986 u67 67) u115 115),(R Z7206 u74 74),(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R Z2026 u104 104),(R (R Z7724 u89 89) u118 118),(R Z2026 u104 104),(R Z2026 u104 104)⟩,Z3521,Z4770⟩,⟨⟨(R u32 Z1216 32),(R Z7432 u85 85),(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2338,Z3874,(R (R Z6473 u85 85) u118 118)⟩⟩,⟨⟨⟨(R u5 Z314 5),(R Z6981 u85 85),(R u5 Z314 5),(R u5 Z314 5)⟩,⟨(R u32 Z1534 32),Z7536,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u113 Z2921 113),Z4274⟩,⟨⟨(R Z669 u69 69),Z7104,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z7651 u85 85),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R u111 Z3249 111),Z4554⟩,⟨⟨(R u116 Z1028 116),(R (R (R Z7233 u74 74) u85 85) u118 118),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z2130,Z7753,Z2130,Z2130⟩,Z3620,Z5116⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z7453,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u112 (R u111 Z2431 111) 112),Z3986,Z6785⟩⟩,⟨⟨⟨Z391,Z7006,Z391,Z391⟩,⟨(R u32 Z1576 32),Z7562,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R Z2996 u114 114),Z4350⟩,⟨⟨(R u75 Z761 75),(R Z7124 u89 89),(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1905,(R Z7670 u85 85),Z1905,Z1905⟩,Z3352,Z4638⟩,⟨⟨Z1114,(R Z7270 u74 74),Z1114,Z1114⟩,⟨(R (R Z2186 u74 74) u108 108),(R Z7798 u118 118),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,Z3699,Z5242⟩,⟨⟨(R (R Z1356 u74 74) u89 89),Z7473,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R u50 (R u49 Z2527 49) 50),Z4068,(R Z6877 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z6891,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1371,Z7484,Z1371,Z1371⟩,(R u50 (R u49 Z2532 49) 50),Z4104⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z7015,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u96 Z1599 96),(R Z7570 u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z3018,Z4370⟩,⟨⟨(R u111 Z766 111),Z7130,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨(R Z1923 u69 69),(R (R Z7680 u85 85) u118 118),(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z3395,Z4658⟩,⟨⟨(R (R Z1144 u85 85) u118 118),(R Z7400 u89 89),(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R (R Z2214 u11 11) u47 47),(R Z7811 u118 118),(R (R Z2214 u11 11) u47 47),(R (R Z2214 u11 11) u47 47)⟩,Z3708,Z5800⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z6937,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨(R u96 Z1446 96),(R Z7504 u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2750,Z4182⟩,⟨⟨(R u75 Z550 75),(R Z7070 u85 85),(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R u96 Z1644 96),(R Z7600 u118 118),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z3108,Z4434⟩,⟨⟨(R Z931 u114 114),(R Z7163 u118 118),(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R Z2002 u47 47),(R (R Z7700 u89 89) u118 118),(R Z2002 u47 47),(R Z2002 u47 47)⟩,Z3465,Z4726⟩,⟨⟨(R Z1195 u85 85),Z7420,(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2312,Z3830,(R Z6357 u89 89)⟩⟩,⟨⟨⟨Z288,(R Z6959 u85 85),Z288,Z288⟩,⟨Z1508,Z7522,Z1508,Z1508⟩,(R Z2834 u115 115),Z4230⟩,⟨⟨Z628,Z7091,Z628,Z628⟩,⟨(R (R Z1761 u66 66) u114 114),(R (R Z7639 u85 85) u89 89),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,(R (R (R Z3205 u110 110) u118 118) u128 128),Z4498⟩,⟨⟨Z992,(R (R Z7215 u74 74) u85 85),Z992,Z992⟩,⟨(R u48 Z2041 48),(R Z7736 u118 118),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3560,Z4915⟩,⟨⟨(R u96 Z1232 96),(R Z7437 u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u48 Z2349 48),Z3881,Z6557⟩⟩,⟨⟨⟨Z346,Z6992,Z346,Z346⟩,⟨(R u96 Z1549 96),Z7544,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u113 Z2936 113),Z4294⟩,⟨⟨Z697,(R Z7110 u85 85),Z697,Z697⟩,⟨Z1822,(R Z7657 u85 85),Z1822,Z1822⟩,(R u111 Z3256 111),Z4570⟩,⟨⟨(R u116 Z1035 116),(R (R Z7240 u74 74) u89 89),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z2138,Z7763,Z2138,Z2138⟩,Z3647,Z5194⟩,⟨⟨Z1312,Z7459,Z1312,Z1312⟩,(R u112 (R u111 Z2436 111) 112),Z4010,(R Z6821 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),(R Z6896 u118 118),(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u75 Z1396 75),(R Z7489 u85 85),(R u75 Z1396 75),(R u75 Z1396 75)⟩,(R u116 Z2674 116),Z4122⟩,⟨⟨Z478,(R Z7027 u118 118),Z478,Z478⟩,⟨(R u96 Z1604 96),(R Z7576 u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R Z3046 u115 115),Z4390⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7135,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1950,(R Z7685 u85 85),Z1950,Z1950⟩,Z3415,Z4672⟩,⟨⟨Z1149,Z7404,Z1149,Z1149⟩,⟨(R u111 Z2232 111),Z7832,(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3735,(R Z6053 u85 85)⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z6944,(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,⟨(R u96 Z1456 96),(R Z7509 u85 85),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2787,Z4196⟩,⟨⟨(R u75 (R Z560 u67 67) 75),(R Z7077 u118 118),(R u75 (R Z560 u67 67) 75),(R u75 (R Z560 u67 67) 75)⟩,⟨(R u96 Z1652 96),Z7608,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R (R Z3127 u53 53) u57 57),Z4446⟩,⟨⟨Z936,Z7168,Z936,Z936⟩,⟨(R u111 Z2017 111),(R (R Z7707 u89 89) u118 118),(R u111 Z2017 111),(R u111 Z2017 111)⟩,Z3500,Z4736⟩,⟨⟨(R Z1200 u85 85),(R Z7424 u85 85),(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R Z2319 u47 47),Z3855,(R Z6401 u85 85)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z6973 u85 85),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R Z1518 u85 85) u89 89),Z7527,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R Z2839 u115 115),Z4242⟩,⟨⟨(R Z641 u9 9),(R Z7096 u89 89),(R Z641 u9 9),(R Z641 u9 9)⟩,⟨Z1770,(R Z7643 u85 85),Z1770,Z1770⟩,Z3211,Z4530⟩,⟨⟨(R Z1014 u52 52),(R Z7223 u74 74),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z2083,(R Z7743 u118 118),Z2083,Z2083⟩,Z3591,Z4923⟩,⟨⟨(R u96 Z1241 96),Z7444,(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2361 48),Z3885,(R Z6673 u118 118)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z6997,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1559 96),Z7549,(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2962,Z4314⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R Z7116 u85 85),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u116 Z1854 116),(R (R Z7662 u85 85) u118 118),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u48 (R u32 Z3284 32) 48),Z4594⟩,⟨⟨(R u5 Z1050 5),(R Z7254 u74 74),(R u5 Z1050 5),(R u5 Z1050 5)⟩,⟨Z2146,Z7769,Z2146,Z2146⟩,Z3656,Z5202⟩,⟨⟨Z1317,Z7464,Z1317,Z1317⟩,(R u48 (R Z2471 u47 47) 48),Z4050,(R Z6827 u85 85)⟩⟩⟩,⟨⟨⟨⟨Z185,Z6900,Z185,Z185⟩,⟨(R u75 Z1406 75),Z7493,(R u75 Z1406 75),(R u75 Z1406 75)⟩,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z4138⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z7031,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1608 96),(R Z7584 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R Z3051 u115 115),Z4398⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7143,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),(R Z7690 u89 89),(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,Z3434,Z4686⟩,⟨⟨Z1164,Z7410,Z1164,Z1164⟩,⟨(R u48 Z2243 48),(R Z7848 u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3763,Z6153⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),(R Z6948 u89 89),(R u5 (R u1 Z213 1) 5),(R u5 (R u1 Z213 1) 5)⟩,⟨Z1483,(R Z7513 u89 89),Z1483,Z1483⟩,Z2807,Z4206⟩,⟨⟨Z565,Z7082,Z565,Z565⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7617,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z3152,Z4466⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z7199 u74 74),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u111 Z2021 111),(R (R Z7713 u89 89) u118 118),(R u111 Z2021 111),(R u111 Z2021 111)⟩,Z3506,Z4758⟩,⟨⟨(R u32 Z1210 32),(R (R Z7429 u85 85) u118 118),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u111 Z2335 111),Z3866,(R Z6457 u85 85)⟩⟩,⟨⟨⟨Z308,(R Z6978 u85 85),Z308,Z308⟩,⟨(R u32 Z1522 32),Z7531,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R Z2866 u52 52),Z4262⟩,⟨⟨Z657,Z7100,Z657,Z657⟩,⟨Z1796,(R Z7648 u85 85),Z1796,Z1796⟩,(R Z3235 u47 47),Z4542⟩,⟨⟨(R u116 Z1024 116),(R (R Z7229 u74 74) u85 85),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7749 u118 118),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3616,Z4935⟩,⟨⟨(R u96 Z1247 96),Z7449,(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 (R u111 Z2428 111) 112),Z3978,Z6779⟩⟩,⟨⟨⟨Z379,Z7001,Z379,Z379⟩,⟨Z1572,(R Z7559 u118 118),Z1572,Z1572⟩,Z2991,Z4334⟩,⟨⟨(R (R Z747 u11 11) u47 47),(R Z7120 u89 89),(R (R Z747 u11 11) u47 47),(R (R Z747 u11 11) u47 47)⟩,⟨Z1873,(R Z7666 u85 85),Z1873,Z1873⟩,Z3335,Z4626⟩,⟨⟨Z1101,(R Z7262 u74 74),Z1101,Z1101⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z7788 u118 118),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3683,Z5237⟩,⟨⟨Z1351,(R Z7469 u118 118),Z1351,Z1351⟩,(R u113 Z2518 113),Z4062,Z6856⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z6933,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1432 32),Z7499,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R (R Z2731 u85 85) u118 118),Z4158⟩,⟨⟨(R u75 Z542 75),(R (R Z7048 u74 74) u118 118),(R u75 Z542 75),(R u75 Z542 75)⟩,⟨(R u32 Z1637 32),Z7590,(R u32 Z1637 32),(R u32 Z1637 32)⟩,(R u116 Z3080 116),Z4414⟩,⟨⟨(R u50 Z898 50),Z7148,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1990,(R Z7695 u89 89),Z1990,Z1990⟩,Z3460,Z4706⟩,⟨⟨Z1191,Z7415,Z1191,Z1191⟩,(R u48 Z2254 48),Z3823,(R Z6221 u74 74)⟩⟩,⟨⟨⟨Z263,(R Z6954 u118 118),Z263,Z263⟩,⟨Z1488,(R Z7518 u89 89),Z1488,Z1488⟩,Z2817,Z4218⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z7086,(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R u50 Z1726 50),(R (R Z7634 u85 85) u89 89),(R u50 Z1726 50),(R u50 Z1726 50)⟩,Z3181,Z4490⟩,⟨⟨(R (R Z988 u67 67) u115 115),(R Z7207 u74 74),(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R u48 Z2032 48),(R (R Z7725 u89 89) u118 118),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3553,Z4773⟩,⟨⟨(R u32 Z1218 32),(R Z7433 u85 85),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2339,Z3875,(R Z6481 u85 85)⟩⟩,⟨⟨⟨Z320,(R Z6982 u89 89),Z320,Z320⟩,⟨(R u32 Z1535 32),Z7539,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u113 Z2924 113),Z4278⟩,⟨⟨(R Z670 u69 69),Z7105,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z7652 u85 85),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,Z3250,Z4556⟩,⟨⟨Z1029,(R (R Z7234 u74 74) u85 85),Z1029,Z1029⟩,⟨Z2133,(R Z7759 u118 118),Z2133,Z2133⟩,Z3632,Z5122⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z7454,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u112 (R u111 Z2432 111) 112),Z3990,(R Z6788 u118 118)⟩⟩,⟨⟨⟨(R (R Z403 u80 80) u104 104),(R Z7011 u118 118),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u32 Z1578 32),Z7566,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R Z2997 u114 114),Z4354⟩,⟨⟨(R u75 Z762 75),(R Z7125 u89 89),(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1911,(R Z7671 u85 85),Z1911,Z1911⟩,Z3353,Z4642⟩,⟨⟨Z1133,(R (R Z7284 u74 74) u118 118),Z1133,Z1133⟩,⟨(R (R (R Z2188 u74 74) u108 108) u110 110),Z7799,(R (R (R Z2188 u74 74) u108 108) u110 110),(R (R (R Z2188 u74 74) u108 108) u110 110)⟩,Z3701,Z5455⟩,⟨⟨(R (R Z1357 u74 74) u89 89),(R Z7479 u118 118),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,(R u50 (R u49 Z2528 49) 50),Z4078,Z6886⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z6892,Z141,Z141⟩,⟨Z1375,Z7485,Z1375,Z1375⟩,(R u116 Z2671 116),Z4116⟩,⟨⟨(R u65 Z450 65),(R Z7017 u118 118),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1600 96),(R Z7571 u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R (R Z3023 u51 51) u57 57),Z4374⟩,⟨⟨(R u75 Z767 75),(R Z7132 u118 118),(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1924,(R (R Z7681 u85 85) u118 118),Z1924,Z1924⟩,Z3397,Z4662⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z7401,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u111 Z2226 111),Z7813,(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3716,(R Z5981 u85 85)⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z6939,(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,⟨(R u96 Z1450 96),(R Z7505 u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u50 Z2751 50),Z4186⟩,⟨⟨(R u75 Z551 75),Z7073,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨(R u96 Z1645 96),Z7601,(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z3109,Z4438⟩,⟨⟨(R (R Z932 u66 66) u114 114),(R Z7164 u118 118),(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R u111 Z2014 111),(R Z7701 u89 89),(R u111 Z2014 111),(R u111 Z2014 111)⟩,Z3467,Z4730⟩,⟨⟨(R Z1196 u85 85),Z7421,(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2313,Z3831,Z6365⟩⟩,⟨⟨⟨Z289,Z6967,Z289,Z289⟩,⟨(R (R Z1513 u85 85) u89 89),Z7523,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R Z2835 u115 115),Z4234⟩,⟨⟨(R u5 Z632 5),Z7092,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R (R Z1762 u66 66) u114 114),(R (R Z7640 u85 85) u89 89),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,(R (R Z3206 u118 118) u128 128),Z4510⟩,⟨⟨Z995,(R Z7217 u74 74),Z995,Z995⟩,⟨(R u48 Z2047 48),Z7737,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3561,Z4916⟩,⟨⟨(R u96 Z1235 96),(R (R Z7439 u89 89) u118 118),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u48 Z2350 48),Z3882,Z6585⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z6993,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1556 96),Z7545,(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2946,Z4298⟩,⟨⟨Z705,(R Z7111 u85 85),Z705,Z705⟩,⟨(R Z1843 u52 52),(R Z7658 u85 85),(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R u48 (R u32 Z3274 32) 48),Z4574⟩,⟨⟨Z1036,(R (R (R Z7243 u74 74) u89 89) u118 118),Z1036,Z1036⟩,⟨Z2141,Z7765,Z2141,Z2141⟩,Z3649,Z5197⟩,⟨⟨Z1313,Z7460,Z1313,Z1313⟩,(R u112 (R u111 Z2437 111) 112),Z4014,(R Z6822 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z6897,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u75 Z1403 75),(R Z7490 u89 89),(R u75 Z1403 75),(R u75 Z1403 75)⟩,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z4124⟩,⟨⟨(R (R Z480 u2 2) u9 9),(R Z7028 u118 118),(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1605 96),(R Z7577 u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R Z3047 u115 115),Z4392⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7136,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1957,(R Z7687 u85 85),Z1957,Z1957⟩,Z3417,Z4674⟩,⟨⟨Z1155,(R Z7406 u118 118),Z1155,Z1155⟩,⟨(R u111 (R u75 Z2233 75) 111),(R Z7843 u118 118),(R u111 (R u75 Z2233 75) 111),(R u111 (R u75 Z2233 75) 111)⟩,Z3756,Z6065⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z6945,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨(R u96 Z1458 96),(R Z7510 u85 85),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2795,Z4198⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z7078,(R u75 (R Z562 u67 67) 75),(R u75 (R Z562 u67 67) 75)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z7611,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,(R (R Z3130 u53 53) u57 57),Z4450⟩,⟨⟨Z941,Z7169,Z941,Z941⟩,⟨(R u111 Z2018 111),(R Z7708 u89 89),(R u111 Z2018 111),(R u111 Z2018 111)⟩,Z3501,Z4737⟩,⟨⟨Z1201,(R Z7425 u85 85),Z1201,Z1201⟩,(R u111 Z2332 111),Z3857,Z6433⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z6974 u85 85),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1519,Z7528,Z1519,Z1519⟩,Z2840,Z4246⟩,⟨⟨Z645,Z7097,Z645,Z645⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7644 u85 85),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z3222,Z4534⟩,⟨⟨Z1018,(R Z7224 u74 74),Z1018,Z1018⟩,⟨Z2084,Z7745,Z2084,Z2084⟩,Z3595,Z4924⟩,⟨⟨(R u96 Z1242 96),Z7445,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2362 48),Z3886,Z6723⟩⟩,⟨⟨⟨Z353,Z6998,Z353,Z353⟩,⟨(R u96 Z1560 96),Z7551,(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2965,Z4318⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u110 110),(R Z7117 u85 85),(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z723 u74 74) u80 80) u110 110)⟩,⟨(R u116 Z1860 116),(R Z7663 u85 85),(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z3320,Z4606⟩,⟨⟨(R u5 Z1056 5),(R Z7256 u74 74),(R u5 Z1056 5),(R u5 Z1056 5)⟩,⟨Z2156,(R Z7771 u118 118),Z2156,Z2156⟩,Z3675,Z5222⟩,⟨⟨Z1327,Z7465,Z1327,Z1327⟩,(R u113 Z2515 113),Z4052,(R Z6828 u85 85)⟩⟩⟩,⟨⟨⟨⟨Z186,(R Z6909 u74 74),Z186,Z186⟩,⟨(R Z1408 u89 89),Z7494,(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R u113 Z2718 113),Z4146⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z7034,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1624,(R Z7586 u89 89),Z1624,Z1624⟩,Z3052,Z4402⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7144,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R Z7692 u89 89) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,Z3445,Z4690⟩,⟨⟨Z1167,(R Z7411 u85 85),Z1167,Z1167⟩,⟨(R u48 Z2247 48),Z7851,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3764,(R (R Z6185 u74 74) u85 85)⟩⟩,⟨⟨⟨Z247,Z6950,Z247,Z247⟩,⟨Z1484,(R Z7514 u89 89),Z1484,Z1484⟩,(R (R Z2810 u51 51) u53 53),Z4210⟩,⟨⟨(R Z588 u11 11),(R Z7083 u85 85),(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7623 u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3153,Z4470⟩,⟨⟨Z967,(R (R Z7203 u74 74) u85 85),Z967,Z967⟩,⟨Z2022,(R Z7717 u89 89),Z2022,Z2022⟩,Z3510,Z4760⟩,⟨⟨(R u32 Z1212 32),(R Z7430 u85 85),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u111 Z2336 111),Z3868,(R Z6461 u85 85)⟩⟩,⟨⟨⟨Z309,(R Z6979 u85 85),Z309,Z309⟩,⟨(R u32 Z1530 32),Z7532,(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u116 Z2873 116),Z4266⟩,⟨⟨(R Z665 u69 69),(R Z7102 u118 118),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1812 u115 115),(R Z7649 u85 85),(R Z1812 u115 115),(R Z1812 u115 115)⟩,(R Z3236 u47 47),Z4546⟩,⟨⟨(R u116 Z1025 116),(R (R Z7230 u74 74) u85 85),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7750,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3618,Z4936⟩,⟨⟨Z1255,Z7451,Z1255,Z1255⟩,(R u112 (R u111 Z2429 111) 112),Z3982,Z6780⟩⟩,⟨⟨⟨Z380,Z7002,Z380,Z380⟩,⟨(R u32 Z1574 32),(R Z7560 u118 118),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R Z2993 u114 114),Z4338⟩,⟨⟨(R Z748 u47 47),(R Z7121 u89 89),(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R u5 Z1875 5),(R (R Z7668 u85 85) u118 118),(R u5 Z1875 5),(R u5 Z1875 5)⟩,Z3339,Z4630⟩,⟨⟨Z1102,(R Z7265 u74 74),Z1102,Z1102⟩,⟨(R (R (R Z2184 u74 74) u108 108) u110 110),(R Z7790 u118 118),(R (R (R Z2184 u74 74) u108 108) u110 110),(R (R (R Z2184 u74 74) u108 108) u110 110)⟩,Z3684,Z5239⟩,⟨⟨(R (R Z1354 u74 74) u89 89),Z7470,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,(R u113 Z2519 113),Z4064,(R Z6864 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z6934 u85 85),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1440 96),(R (R Z7501 u85 85) u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u50 Z2745 50),Z4166⟩,⟨⟨(R u75 Z544 75),(R Z7050 u74 74),(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1639 32),(R Z7592 u118 118),(R u32 Z1639 32),(R u32 Z1639 32)⟩,(R u116 Z3087 116),Z4418⟩,⟨⟨(R u50 Z901 50),(R Z7153 u118 118),(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z1993,(R Z7696 u89 89),Z1993,Z1993⟩,Z3462,Z4714⟩,⟨⟨Z1192,Z7416,Z1192,Z1192⟩,(R u48 Z2261 48),Z3826,Z6293⟩⟩,⟨⟨⟨Z267,Z6955,Z267,Z267⟩,⟨Z1489,(R Z7519 u89 89),Z1489,Z1489⟩,Z2822,Z4222⟩,⟨⟨Z618,Z7087,Z618,Z618⟩,⟨(R (R Z1734 u2 2) u33 33),(R (R Z7635 u85 85) u89 89),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,Z3182,Z4492⟩,⟨⟨Z989,(R Z7208 u74 74),Z989,Z989⟩,⟨(R u48 Z2035 48),(R (R Z7726 u89 89) u118 118),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3555,Z4904⟩,⟨⟨(R u32 Z1219 32),(R Z7434 u89 89),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2340,Z3876,(R Z6485 u85 85)⟩⟩,⟨⟨⟨Z334,(R (R Z6987 u89 89) u118 118),Z334,Z334⟩,⟨(R u96 Z1546 96),(R Z7541 u118 118),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u113 Z2927 113),Z4282⟩,⟨⟨Z671,(R (R Z7107 u85 85) u89 89),Z671,Z671⟩,⟨Z1818,(R Z7653 u85 85),Z1818,Z1818⟩,(R u111 Z3251 111),Z4558⟩,⟨⟨(R u116 Z1030 116),(R (R Z7235 u74 74) u85 85),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z2134,(R Z7760 u118 118),Z2134,Z2134⟩,Z3642,Z5158⟩,⟨⟨Z1307,(R Z7456 u118 118),Z1307,Z1307⟩,(R u112 (R u111 Z2433 111) 112),Z3994,Z6792⟩⟩,⟨⟨⟨(R (R Z404 u80 80) u104 104),Z7012,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u32 Z1580 32),(R (R Z7567 u85 85) u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2999,Z4358⟩,⟨⟨(R u111 (R u75 Z763 75) 111),(R Z7126 u89 89),(R u111 (R u75 Z763 75) 111),(R u111 (R u75 Z763 75) 111)⟩,⟨(R Z1919 u69 69),(R Z7672 u85 85),(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z3355,Z4646⟩,⟨⟨Z1138,(R (R Z7286 u74 74) u118 118),Z1138,Z1138⟩,⟨Z2189,Z7801,Z2189,Z2189⟩,Z3703,Z5603⟩,⟨⟨(R (R Z1358 u74 74) u89 89),(R Z7480 u118 118),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,(R u50 (R u49 Z2529 49) 50),Z4080,Z6887⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20782 ok20782)
