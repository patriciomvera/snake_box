import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def s13670 : Store4 := (node (node (node (node (node (lf 1597575) (lf 113263389532354) (lf 113643749955258445950812216) (lf 9372080988917983051816)) (node (lf 8191210140627843104910) (lf 12618104422856315822162) (lf 3391773) (lf 11007172748)) (node (lf 168229171806259) (lf 14967070935) (lf 3178869) (lf 1108000967859552338)) (node (lf 4228243487) (lf 16175128751) (lf 9150566931048665137180) (lf 4228243487))) (node (node (lf 112161729937549) (lf 44535523139599) (lf 69827243499579) (lf 9372026953419035902006)) (node (lf 161631296618535) (lf 16711885015) (lf 3309875) (lf 1157559254183215118)) (node (lf 12416639155) (lf 1810649) (lf 3359103) (lf 945846091231412238)) (node (lf 1564833) (lf 16846332147) (lf 9150422816960100646942) (lf 1564833))) (node (node (lf 116560313417880) (lf 14027448525) (lf 139105067245789) (lf 9298140900131284402234)) (node (lf 1523884) (lf 122610245066907) (lf 3195211) (lf 137449960644730)) (node (lf 16711622825) (lf 2007269) (lf 7379481334988652527632) (lf 1125991177314582566)) (node (lf 125907840344261) (lf 139104664576213) (lf 8043564134837543878696) (lf 125907840344261))) (node (node (lf 50031738740763) (lf 1089990970954113218) (lf 2105593) (lf 9372062992111659581512)) (node (lf 1433743) (lf 6241820701) (lf 3490145) (lf 1157562555134066738)) (node (lf 8389107771) (lf 197919609782312) (lf 6862900449926877265948) (lf 1126008769500627014)) (node (lf 1646665) (lf 1684415537855774774) (lf 8043681228427855724584) (lf 1646665)))) (node (node (node (lf 13355835527) (lf 182525104881741) (lf 9445854497302812229816) (lf 8855337970971087274030)) (node (lf 270361) (lf 14430134471) (lf 3490079) (lf 134151224262772)) (node (lf 133053122248883) (lf 17114587351) (lf 3309943) (lf 90169484083214)) (node (lf 12819325103) (lf 17114652879) (lf 6862945487022662680606) (lf 12819325103))) (node (node (lf 25840603766799) (lf 114912858300615) (lf 139105067032763) (lf 8855337977568157040698)) (node (lf 1035923583082487942) (lf 14564368537) (lf 3408193) (lf 1157533966220705818)) (node (lf 16577388711) (lf 2105561) (lf 878288799225069596) (lf 891802896508174362)) (node (lf 1515697) (lf 16577880275) (lf 7896107270340352737310) (lf 1515697))) (node (node (lf 14429905031) (lf 14027432081) (lf 14093889002893577273406) (lf 9372062984415078187066)) (node (lf 1450157) (lf 138003407790235) (lf 3457359) (lf 141300398866470)) (node (lf 67623924949019) (lf 15369543845) (lf 9150485859658302554128) (lf 945853789289201714)) (node (lf 1026932878649893058) (lf 139104664461525) (lf 9371729708147047514152) (lf 1026932878649893058))) (node (node (lf 119857371906203) (lf 121510330785989) (lf 3285391) (lf 9150666042126304673878)) (node (lf 3288670225) (lf 14832853197) (lf 3228003) (lf 135253084872822)) (node (lf 12685107381) (lf 16980517037) (lf 8855148809891132719132) (lf 1126010968523882570)) (node (lf 972891882211819716) (lf 140204444672183) (lf 8855364989270316662824) (lf 972891882211819716)))) (node (node (node (lf 204817) (lf 13758980293) (lf 69827377979499) (lf 9371846808334429126708)) (node (lf 1319065) (lf 5973401685) (lf 3309863) (lf 1157509776159227918)) (node (lf 12416622771) (lf 778321) (lf 3187075) (lf 108862658150470)) (node (lf 17114325151) (lf 139654084739246) (lf 6862963501421172195358) (lf 17114325151))) (node (node (lf 783713206245908614) (lf 14966972615) (lf 1135045111048782010) (lf 9150512904345811009594)) (node (lf 828759099802173604) (lf 1794139) (lf 3522881) (lf 13154680961)) (node (lf 3825541145) (lf 9445732885817342951584) (lf 1144046259834699888) (lf 1107975678622351386)) (node (lf 2105521) (lf 16309182643) (lf 8043708244528061857822) (lf 2105521))) (node (node (lf 117659959230598) (lf 185823237144659) (lf 9445881521099733975230) (lf 9150512912042392404040)) (node (lf 1417357) (lf 9224371956933029609626) (lf 3342675) (lf 1098969579348983846)) (node (lf 16845889723) (lf 16577781959) (lf 8043483061248158040088) (lf 111063829086282)) (node (lf 47834058006599) (lf 9298262528114529304756) (lf 9371765736944066543656) (lf 47834058006599))) (node (node (lf 1279055281669775386) (lf 16443416787) (lf 3482023) (lf 9298276025712291807322)) (node (lf 11879702697) (lf 6376087639) (lf 3178857) (lf 945864784204152902)) (node (lf 12685058221) (lf 15369609389) (lf 6862945485923151052828) (lf 1126034058268065908)) (node (lf 1663051) (lf 135805189939383) (lf 9150548923247225389096) (lf 1663051)))) (node (node (node (lf 112711552868493) (lf 14832738501) (lf 68727732002875) (lf 9150485880549023481910)) (node (lf 125355869667493) (lf 5973385241) (lf 3457327) (lf 141300398669838)) (node (lf 9002857885867424759972) (lf 106390194915959185433296928) (lf 3416479) (lf 135250937217142)) (node (lf 466993) (lf 1974385) (lf 8043591150937750011934) (lf 466993))) (node (node (lf 936845490254913676) (lf 5436465169) (lf 114852675792889672658288700) (lf 9298122885732774887482)) (node (lf 101166882300070) (lf 67626072694811) (lf 3227975) (lf 115459727441953)) (node (lf 12416639129) (lf 1876163) (lf 6862900443329807499280) (lf 909818395200405542)) (node (lf 1630403) (lf 66528305913909) (lf 9150566932148176764958) (lf 1630403))) (node (node (lf 1269787) (lf 133605361377491) (lf 1056889) (lf 8855419050058031251528)) (node (lf 1450159) (lf 6241869901) (lf 3375457) (lf 1157533967831318578)) (node (lf 16845856923) (lf 7583899689) (lf 8043618169236979400728) (lf 137452108152954)) (node (lf 179226167328839) (lf 69827109511223) (lf 8855274917277769089064) (lf 179226167328839))) (node (node (lf 10551960982613844549658) (lf 9003002018649834406084) (lf 3457297) (lf 9372081032898448162936)) (node (lf 1466419) (lf 8523604055) (lf 3285391) (lf 1157562556476244038)) (node (lf 4228341807) (lf 131956697825452) (lf 9371783744745506291740) (lf 4228341807)) (node (lf 1486246157188956235) (lf 9150697582724241866934) (lf 9298239969427482083368) (lf 1486246157188956235))))) (node (node (node (node (lf 1589382) (lf 119860459299010) (lf 136905775554745) (lf 8043618180232095678508)) (node (lf 1318945) (lf 119311441748167) (lf 3473693) (lf 97867340546098)) (node (lf 102816619602099) (lf 14967070927) (lf 3211639) (lf 1157560358258262098)) (node (lf 8523341871) (lf 17114734799) (lf 9298140883638609985564) (lf 8523341871))) (node (node (lf 918828892453732493) (lf 43435743043599) (lf 67627146502203) (lf 9298276005921082507318)) (node (lf 161631833489447) (lf 14564384921) (lf 3326259) (lf 1157560353694859278)) (node (lf 16577405111) (lf 1810641) (lf 3383707) (lf 747687708432056346)) (node (lf 2105535) (lf 16443662547) (lf 9297996769550045495326) (lf 2105535))) (node (node (lf 14228553880) (lf 14027448521) (lf 9445872513900345000124) (lf 9371927876426256826426)) (node (lf 1523886) (lf 138003407855819) (lf 3244363) (lf 141304022728826)) (node (lf 16711622809) (lf 1876165) (lf 8043618164838932889616) (lf 107764086243378)) (node (lf 125908377247941) (lf 139104933028053) (lf 8855220874082240544808) (lf 125908377247941))) (node (node (lf 120407194837147) (lf 1744981) (lf 2105585) (lf 9150666037728258162766)) (node (lf 11745419407) (lf 6241755165) (lf 3514795) (lf 108864805806150)) (node (lf 4094074909) (lf 197920146653224) (lf 7526983236581629083676) (lf 945866983428735050)) (node (lf 5436416071) (lf 136905775538359) (lf 9150485872852442087464) (lf 5436416071)))) (node (node (node (lf 1368199) (lf 114912724082885) (lf 1153058410315055288) (lf 9150485876150976970798)) (node (lf 270353) (lf 16577650899) (lf 3162407) (lf 141303619879028)) (node (lf 133053390684339) (lf 17114587295) (lf 3342711) (lf 91270472106022)) (node (lf 12819292335) (lf 17114652847) (lf 7379454321087469649950) (lf 12819292335))) (node (node (lf 43432789811215) (lf 14027448523) (lf 1144052860663513306) (lf 9150485882748046737466)) (node (lf 1035927981531652230) (lf 16711885001) (lf 3440961) (lf 1157560354500165658)) (node (lf 9076653869361651925158) (lf 1777825) (lf 878304192388087836) (lf 909817295017689114)) (node (lf 1515681) (lf 16577880243) (lf 8043681222930297585694) (lf 1515681))) (node (node (lf 100066162573446) (lf 14027399313) (lf 14093889002893308837950) (lf 9372080998813587701818)) (node (lf 1417381) (lf 9224371956933029675210) (lf 3195219) (lf 1157533967026012198)) (node (lf 12685107379) (lf 2023655) (lf 9372062961325334003728) (lf 1107983375874834482)) (node (lf 1026937276696404162) (lf 9298276040563618513108) (lf 7379517376979811090472) (lf 1026937276696404162))) (node (node (lf 981886983952629915) (lf 14832804051) (lf 3318163) (lf 9298276023513268551766)) (node (lf 7583703081) (lf 16980353243) (lf 3260771) (lf 141303754555510)) (node (lf 12685107373) (lf 16174915757) (lf 9150296715071022415900) (lf 1098993768806121554)) (node (lf 972891882211819716) (lf 136905775440055) (lf 9150512894450206359592) (lf 972891882211819716)))) (node (node (node (lf 2751668241) (lf 112713566560397) (lf 69827377979483) (lf 8043618185729653817398)) (node (lf 1319057) (lf 5973401673) (lf 3326247) (lf 1157516373229092878)) (node (lf 12148170917) (lf 761945) (lf 3219847) (lf 111061681406026)) (node (lf 516157) (lf 131956832059566) (lf 8043555122140730982430) (lf 516157))) (node (node (lf 10035389090458612408334) (lf 13893165199) (lf 1144052310303523002) (lf 8043735281518988918842)) (node (lf 828759099802173604) (lf 67626206978131) (lf 3547567) (lf 17248583844)) (node (lf 8120639513) (lf 2900074) (lf 5829873768000938803216) (lf 1125990077131866138)) (node (lf 2105505) (lf 2007157) (lf 8043735266125826129950) (lf 2105505))) (node (node (lf 117659959279750) (lf 185823505580115) (lf 2105473) (lf 9298086864632337252424)) (node (lf 11611185293) (lf 9224362949183415074970) (lf 3424599) (lf 1157559255793827878)) (node (lf 12550824091) (lf 15503777959) (lf 6862900447727854010392) (lf 115461875597394)) (node (lf 1468220762757857351) (lf 9298276040562678857908) (lf 7379535391378320605224) (lf 1468220762757857351))) (node (node (lf 1279072875734892573) (lf 14564368581) (lf 3514795) (lf 9372081016405773746266)) (node (lf 11879702673) (lf 6376087631) (lf 3211625) (lf 1157540566243360838)) (node (lf 12685058205) (lf 16980222125) (lf 6863008536317934354460) (lf 1126035157779693686)) (node (lf 58829979639883) (lf 9372063017957968363734) (lf 8855419032465845207080) (lf 58829979639883)))) (node (node (node (lf 112711552966797) (lf 13758931085) (lf 68727731871803) (lf 9371846809433940754486)) (node (lf 125356406571173) (lf 8120901657) (lf 3195187) (lf 1157533965415399438)) (node (lf 1499191) (lf 1827037) (lf 3473789) (lf 137449960472698)) (node (lf 1056825) (lf 1657395039200477232) (lf 6863008537417445982238) (lf 1056825))) (node (node (lf 14295670937) (lf 5436448841) (lf 14020102025499227422780) (lf 9371909862027747311674)) (node (lf 101166882300068) (lf 67626072629275) (lf 3260743) (lf 115459727827026)) (node (lf 16711622839) (lf 1990887) (lf 7379409277394614468624) (lf 945847192219435046)) (node (lf 1663171) (lf 68727329169461) (lf 9298140884738121613342) (lf 1663171))) (node (node (lf 32437673631771) (lf 981902380739748034) (lf 1056881) (lf 9298239987019668127816)) (node (lf 11745419407) (lf 8389369947) (lf 3408225) (lf 1157536166854606898)) (node (lf 9224227824150620029082) (lf 8120770601) (lf 6198817663272125448220) (lf 909835987386449990)) (node (lf 8486430125394151096454) (lf 69826975031351) (lf 9150422822457658785832) (lf 8486430125394151096454))) (node (node (lf 86441664369572614550798350) (lf 1761367) (lf 3408153) (lf 10805674113)) (node (lf 1378133375436881971) (lf 8523604047) (lf 3457393) (lf 1157560357721391178)) (node (lf 8523341883) (lf 138554572898476) (lf 7896107269240841109532) (lf 8523341883)) (node (lf 1486246157188972619) (lf 9372063017957162926262) (lf 9372026945722454507560) (lf 1486246157188972619))))) (node (node (node (node (lf 1171591) (lf 119860593516738) (lf 1153058410315284696) (lf 8043618181331607306286)) (node (lf 270367) (lf 14564384979) (lf 3490077) (lf 108862456823878)) (node (lf 133603213631667) (lf 14967070879) (lf 3252619) (lf 1157562557281550418)) (node (lf 8523341855) (lf 17114734767) (lf 9371927859933582409756) (lf 8523341855))) (node (node (lf 112161730035853) (lf 52232104534031) (lf 140204713140467) (lf 9372062982216054931510)) (node (lf 161631833538599) (lf 14564368585) (lf 3350935) (lf 1157562552718147598)) (node (lf 16577388723) (lf 2105565) (lf 3506559) (lf 801730903960600602)) (node (lf 1548449) (lf 16443662515) (lf 9371783745845017919518) (lf 1548449))) (node (node (lf 12282175623) (lf 14027432137) (lf 2089087) (lf 9150666026733141884986)) (node (lf 164930771091501) (lf 120410684874907) (lf 3293515) (lf 1157522971909570598)) (node (lf 1531963) (lf 1876133) (lf 7600959357463881646096) (lf 891810593760657458)) (node (lf 8412670172896167502018) (lf 139104933028021) (lf 9150368779262130241576) (lf 8412670172896167502018))) (node (node (lf 120409073901723) (lf 119311307530437) (lf 3219847) (lf 9298140915524447191126)) (node (lf 3288719377) (lf 8389369885) (lf 3539297) (lf 141300533329990)) (node (lf 4094009373) (lf 8255266891) (lf 7600770212876601507868) (lf 1098989370759610442)) (node (lf 598087) (lf 140204444672231) (lf 9298059825442386935848) (lf 598087)))) (node (node (node (lf 1630343) (lf 14027432139) (lf 1153058410180837560) (lf 9150666020136072118318)) (node (lf 1319071) (lf 16577650887) (lf 3211559) (lf 137449759146106)) (node (lf 133053390700723) (lf 778333) (lf 3449251) (lf 97867541872690)) (node (lf 12819292319) (lf 15503843503) (lf 8043537107742221467678) (lf 12819292319))) (node (node (lf 43433863553039) (lf 122609439695047) (lf 1144052860663513274) (lf 8043699252721969889338)) (node (lf 1384489) (lf 14564270233) (lf 3473729) (lf 141298385584166)) (node (lf 3825655833) (lf 2105553) (lf 878304192522305566) (lf 945846092036718618)) (node (lf 2105529) (lf 16846315731) (lf 9150485867354883948574) (lf 2105529))) (node (node (lf 117658348617862) (lf 16174948497) (lf 17114816759) (lf 7896134315027861192776)) (node (lf 12684992653) (lf 8191345281055680184474) (lf 3277139) (lf 1157536166049300518)) (node (lf 12685107355) (lf 1892551) (lf 5829873772398985314328) (lf 1125997774384349234)) (node (lf 1026937276964839618) (lf 9298276040563618513076) (lf 8855256902879259574312) (lf 1026937276964839618))) (node (node (lf 119859250954395) (lf 134704470319301) (lf 3350935) (lf 9150666044325327929434)) (node (lf 7583703057) (lf 14832804045) (lf 3309923) (lf 141304022990970)) (node (lf 12685107357) (lf 16980418765) (lf 9297870667660967264284) (lf 1108000968060878930)) (node (lf 118761216090310) (lf 136905775308983) (lf 9298086847040151207976) (lf 118761216090310)))) (node (node (node (lf 4899151889) (lf 13758980237) (lf 69827377979451) (lf 9150422830154240180278)) (node (lf 99517413531813) (lf 8120901719) (lf 3391789) (lf 1157522970298957838)) (node (lf 16443154611) (lf 761937) (lf 3375485) (lf 115459727917138)) (node (lf 516153) (lf 139654084542638) (lf 7379481342685233922078) (lf 516153))) (node (node (lf 7674638256168252850316) (lf 8191291231262545068174) (lf 14020102025499227619420) (lf 8043744288718243676218)) (node (lf 96768366002340) (lf 67626072694859) (lf 3162439) (lf 108862658322502)) (node (lf 12416639157) (lf 1892581) (lf 6862891436130552741904) (lf 107763280936998)) (node (lf 9445588753034933305504) (lf 68727597867093) (lf 8043744273325080887326) (lf 9445588753034933305504))) (node (node (lf 1261056277933719577) (lf 185823505596499) (lf 1056895) (lf 8855401035659521736776)) (node (lf 1433647) (lf 9224371956382669815962) (lf 3473751) (lf 1157560355305472038)) (node (lf 16845856947) (lf 8121098313) (lf 8043492068447412797464) (lf 134153573269620)) (node (lf 179225630408775) (lf 2023543) (lf 7600896320263237877800) (lf 179225630408775))) (node (node (lf 8117414157133615939724) (lf 14832804037) (lf 3547567) (lf 9298276037806919712880)) (node (lf 11879686313) (lf 8523604059) (lf 3309929) (lf 1157559257941311558)) (node (lf 16980091053) (lf 138554573095116) (lf 9150422815860589019164) (lf 16980091053)) (node (lf 1486237360290627659) (lf 9372063017957968363702) (lf 9150566937645734903848) (lf 1486237360290627659)))) (node (node (node (lf 94568470151309) (lf 8117504253868195217548) (lf 69827243630683) (lf 9298122883533751631926)) (node (lf 1368103) (lf 14564384981) (lf 3227955) (lf 1157536164438687758)) (node (lf 31339772796967) (lf 2105567) (lf 3506557) (lf 738675010813771790)) (node (lf 96718788214909369626001440) (lf 1974449) (lf 8043600158137004769310) (lf 96718788214909369626001440))) (node (node (lf 12080873624) (lf 5436448785) (lf 14020102025498824769596) (lf 8855419042361449857082)) (node (lf 12550791341) (lf 121510733439179) (lf 3293511) (lf 141301338374226)) (node (lf 12416622761) (lf 1892547) (lf 8043492064049366286352) (lf 1098969579550310438)) (node (lf 1728707) (lf 1675407238955171892) (lf 9371927861033094037534) (lf 1728707))) (node (node (lf 50029859676187) (lf 1089988771796639938) (lf 2105599) (lf 9372026963314640552008)) (node (lf 1433767) (lf 6241869853) (lf 3440993) (lf 1157540564901183538)) (node (lf 4094124077) (lf 197920146980936) (lf 6346391615862070296604) (lf 945864784405479494)) (node (lf 8486466154191170060422) (lf 1684415537923153974) (lf 7600959370658021179432) (lf 8486466154191170060422))) (node (node (lf 10551960982613844549646) (lf 65426781003847) (lf 3424537) (lf 141303753916449)) (node (lf 168228903354419) (lf 6375989279) (lf 3482023) (lf 1157562556744679498)) (node (lf 4228309023) (lf 138553767592108) (lf 8043699236229295472668) (lf 4228309023)) (node (lf 120410416455883) (lf 9372058511608756486326) (lf 9298275998224501112872) (lf 120410416455883))))) (node (node (node (node (lf 11208351879) (lf 1679437) (lf 1153058410315284664) (lf 7600959373956556062766)) (node (lf 270365) (lf 135804116164807) (lf 3359007) (lf 141300532871238)) (node (lf 102266796671155) (lf 14967038159) (lf 3277175) (lf 1157562559697469558)) (node (lf 12819325111) (lf 16174932143) (lf 6420223629252828135454) (lf 12819325111))) (node (node (lf 1171471) (lf 12322848423588720623686) (lf 139105067229371) (lf 8043681238323460374586)) (node (lf 100617059377319) (lf 16711885013) (lf 3375425) (lf 1157516374034399258)) (node (lf 16577454263) (lf 1810593) (lf 3539327) (lf 107763146637338)) (node (lf 2105533) (lf 16846348531) (lf 7600959365160463040542) (lf 2105533))) (node (node (lf 14429905055) (lf 16174948557) (lf 115457138711704186634616894) (lf 9298276008120105762874)) (node (lf 11879686285) (lf 138003407855771) (lf 3391821) (lf 107763280912422)) (node (lf 67624059232307) (lf 16443547845) (lf 7896107262643771342864) (lf 909824992270172210)) (node (lf 954875284611965122) (lf 136905641074869) (lf 9297942731852075089960) (lf 954875284611965122))) (node (node (lf 102265185861787) (lf 14564368595) (lf 3252619) (lf 9371927891819419615318)) (node (lf 3288702993) (lf 14832853205) (lf 3195235) (lf 141301338636370)) (node (lf 8389107741) (lf 16980517069) (lf 7822131141761518780444) (lf 1107996570014367818)) (node (lf 119310502125765) (lf 140204444672215) (lf 9371846801737359360040) (lf 119310502125765)))) (node (node (node (lf 13356032135) (lf 121509793849541) (lf 2056315) (lf 8043618184630142189620)) (node (lf 1319069) (lf 9076798002144061571270) (lf 3260711) (lf 141304022532218)) (node (lf 1482805) (lf 778329) (lf 3506553) (lf 13154680972)) (node (lf 17114325167) (lf 139654084739278) (lf 9150341752166807830558) (lf 17114325167))) (node (node (lf 43433863667727) (lf 13893198023) (lf 1144052860663316666) (lf 8043708259921224646714)) (node (lf 335911) (lf 16711884953) (lf 3506497) (lf 13154680865)) (node (lf 3825639449) (lf 1712289) (lf 981891933633462330) (lf 1098968479367594010)) (node (lf 1450145) (lf 16846315699) (lf 8043699237328807100446) (lf 1450145))) (node (node (lf 117659959279768) (lf 1728595) (lf 17114816735) (lf 8855365006862502707272)) (node (lf 1548461) (lf 9224371956933029675162) (lf 3293523) (lf 1157540564095877158)) (node (lf 16845873339) (lf 1892519) (lf 6862891440528599253016) (lf 108864805830726)) (node (lf 1630279) (lf 9298276040563618382004) (lf 9150404808059149271080) (lf 1630279))) (node (node (lf 119859250970779) (lf 14295916741) (lf 3416479) (lf 9298239996915272777818)) (node (lf 11879702701) (lf 14832803997) (lf 3342691) (lf 1157536168196784198)) (node (lf 16980091067) (lf 16980418733) (lf 9371657643955939688476) (lf 1126015366570393682)) (node (lf 118761216090308) (lf 140204310192311) (lf 8855401018067335692328) (lf 118761216090308)))) (node (node (node (lf 4899282961) (lf 14027432133) (lf 68727732002907) (lf 8855337975369133785142)) (node (lf 125906229502117) (lf 5973401625) (lf 3522861) (lf 107762945212430)) (node (lf 16443154597) (lf 1056857) (lf 3391869) (lf 134151425589364)) (node (lf 516145) (lf 139653413453998) (lf 8043564129339985739806) (lf 516145))) (node (node (lf 936845490254913678) (lf 5436465225) (lf 14020102025499227619388) (lf 9150548933142830039098)) (node (lf 101166412513444) (lf 50033349713947) (lf 3211591) (lf 141300533067846)) (node (lf 12416639145) (lf 1990885) (lf 8043483056850111528976) (lf 891803996690890790)) (node (lf 1614019) (lf 68727597867061) (lf 8855419026968287068190) (lf 1614019))) (node (node (lf 1777817) (lf 120410953392339) (lf 1056893) (lf 9150548940839411433544)) (node (lf 11142112670088899641358) (lf 6241869909) (lf 3318163) (lf 1157562554328760358)) (node (lf 138001260109979) (lf 8121098281) (lf 7379454317788934766616) (lf 135253084897398)) (node (lf 179226167279687) (lf 69827109511255) (lf 8043618178033072422952) (lf 179226167279687))) (node (node (lf 52231030431771) (lf 16443416773) (lf 3375377) (lf 9372081028500401651824)) (node (lf 16174686353) (lf 6376087583) (lf 3342697) (lf 1157560357452955718)) (node (lf 4228341815) (lf 138554573095084) (lf 9297996768450533867548) (lf 4228341815)) (node (lf 1486246156383649867) (lf 9372063017957968232630) (lf 9150666016837537234984) (lf 1486246156383649867)))) (node (node (node (lf 112160656195725) (lf 1695823) (lf 69827243630651) (lf 9150666024534118629430)) (node (lf 30239724216359) (lf 14564384969) (lf 3277107) (lf 1157540562485264398)) (node (lf 65424633258023) (lf 1826977) (lf 3539325) (lf 107763146539022)) (node (lf 1564861) (lf 16577896691) (lf 8043618172535514284062) (lf 1564861))) (node (node (lf 14228357272) (lf 7583965201) (lf 16980599029) (lf 9150566947541339553850)) (node (lf 1425580) (lf 122610245066955) (lf 3342663) (lf 141303754293366)) (node (lf 16711622837) (lf 133056343867586) (lf 9150341744470226436112) (lf 1107976778805067814)) (node (lf 117111747322053) (lf 136905641320629) (lf 7379481348182792060968) (lf 117111747322053))) (node (node (lf 50031738724379) (lf 1089990970819895490) (lf 2105597) (lf 9298276015816687157320)) (node (lf 1564847) (lf 6241820749) (lf 3473761) (lf 1157560356110778418)) (node (lf 4094124061) (lf 197920146980904) (lf 6420178592157042720796) (lf 1107994370991112262)) (node (lf 8486466157489704943750) (lf 1684412239320891446) (lf 7896107275837910876200) (lf 8486466157489704943750))) (node (node (lf 10671579279) (lf 12617996333166656897094) (lf 3490073) (lf 88521021947930)) (node (lf 168229171789875) (lf 8523603999) (lf 3539313) (lf 1098993768604794962)) (node (lf 8523341879) (lf 16175128783) (lf 8855419025868775440412) (lf 8523341879)) (node (lf 981897982156300482) (lf 8121147509) (lf 9372062974519473537064) (lf 981897982156300482))))))
set_option maxRecDepth 524288 in
private def p13670 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x120c03d819300e115be17287d30cb9152e144804c84db0d1c136448589c61212298c46308be0cd41bb450f868e0cfa255c341067d11f623e85850af201842b7447d88fa169402e864288ff06e41d1877888fb017c02d85bc802f117423185310c42118c22e845f002e19da239c3450f3d0ede0438072808b0114001426d88c2117c13683a3079507ae286847c839712ac0ce40d38112143c239847f00a900e6375827d0dcd005e00b81cb0652117419681eb0d161184330846308be06c40d6851901760d141bb87dd01a60edc308401788c211741968329036606c40d681b7068607b40e4821b0072179c330854b002e17fc30d80b88bcf0d0c0db832d065207b40e48211063a06c40d687d5046a179c231845d069e038c1c847d5865a06c419481ed08c611740d6838f069e179a32ec16700e5072e1968329068219740db827703da072a32ec46108ba0cb419481eb0d1619841a081b1035a1f54194832d03d614622f3c0b90a33118c22e851906aa179a28cc46308ba146432e47dd836206b43e447db88fa143426e447188e211e23ecc32d065207b2312c1b70c491a2e0f286e48c4b0d0c0e645038a26140a2fdc1490f0912060db84808bcf0d6c2fd451986ae179a240c2770c490ede1db868a88f7120428c847a89f711c427d43d388c6117c1bb43cf87a60cdc1e747d7836206b405c4625868e0732310c00d0005186e00580028a2f146428b45d188ba118c31084610c4a0d5c2e881b1035a186c3eac79f0175186e22e84630c42118431283550c360cb4194834303dd1f4e24284730a3a10f23e8c1a7034611940ad42c7875a0b1a0abc3af02ae04323e7c34d03bd131e3ce80a4858f117c22e842b058e1192233c49308ce075a058c28903bd025604a80b0852b116414a82f10631077e0dc81de88df068c18e808084130c6426d846f098e0822303c60705990fee0df81ea83fb06dc12183030f9e0fec19881fd054a07323e7c2e705d207323e6c1fd046912a6254819c87f7090c1fd83308c0f096c12e83ad05a1169e1a181ca8b2b169c016802b0b29169e2d380290c0d1f2e0db81ca8f8f1f1c0ce47c9812a02ea1fdc1e704690fde1fb833b07f511d623a84e4892b146424a44e188e6138418c47c7894e1f1629185208f871dbc15b87688f73003c3dc46c3830e030a360c6c10d8606d23e0c3a7067d1ef61d0833e8f7706fc0f74673836e19ca3dcc35301551ec6089803c8f5f0d2c19f4799837608123c9c11302111e46226834b07f91e3e0aa80c28f131464240467384de097a2ecc0d10039108e2738332806b0ae43db4019865a06cc0d880190069105e22f845d082e106420f84230ce5174e23184610bb6174c1aa85d88c970ea43c9441788be11743c48643082e192a3c4c41d08221902232c45f08ba1eb423246fb88d2075236ec4d7097919a623184610cd111b623684928987124c24fc1d908cf11b425f446588c6118422f845d064a0c7423383a7069610ac2168793071e0fcc1fa82b1028a0b3410f827b023608bc24f81010f2e126c3798465096e076224fc6dd0f6a1b62233c09d08c6117c22e8325063a06cc0d681a30256119c19a8337071e0e44215842d01aa05140708081098611ac3dc849f0599130e3cc8466898302bc050449f865a0c74161823505120034029446788c6117c22e84670f7912763c880a488cf118c22f845d08ce1eba235c11f0f1e1e32234c4bd09ae1242233c21f0f6202740d181ad02560ac423381bb058608bc0fe846908d61c0c3e084cb04a6098c0e686ea88d7118c22f845d023e1eec232849b02020514216833b07220354052849108d612f40ec81d504fa07840e486e688d31bcc37b811f093a117c22e8145085a0e8406186f501aa127c0528469091d127608f878d0936119424687a688cf0ac410f87b1013a068c0d6812b08c6117c22e8325063a0b340de83ad085a051419f834d09821bdc377878d093a119c261878889830ac4231845f0f861bec0f281d5096e119426087888f871e3408f849b08ca1eee24684b70146075430fc46308c20d641ad861e8f73087c15882c3045e1ee436e466986b20d6c33447b188c6117c22e87b10dba06f41d6842b085a0ac4161833f069a1eec3d083948f771b6436d821f0f7613043e0c465096e1efe0f281d48f77118c22f87898f1207d23d8c6df0f7e1ec41278325063a0ac43dd82cc8f7f118c22f845d0f7b0e3c1ca833b0f4210b23ddc21f045e1ee636c87b784fa1ed60ec82550f6712dc28984ca8f63118c22f845d0f5f10bc215833b0f420e42282c50509851eb61d787ab82aa10b23d4c46308be1e6a3cfc46308be1e7a3d3c0af01450ed61db83b501fe1e5412947a589ae133a275c4eb06651e8e199825309d713ac266c4f909991e8605e83768f3f032c1bb462383ca075a24fc46108be127c26680fd0c46094a3cec333091a144c273479b84220dd23ccc6bf06921baa3cbc25502021e5626784d709411e16199878502011e4e230845d05160fca311c3b90776188a3c8c48d08ca126c080478f814a1ddc24d478d823e04023c5c4eb06651e2610383748f0f118c22f83748f0b13ac3c1c4f9093d1e0627481fa898b135c262477f83f213a627484c28efb0014001477b8a2612da274c46709d20cca3bcc28904c11dde289848c8eeb118c22e80dd0721) (ReplayFast.packedGroup 6 0x30400c839503a208dc149822704fe132427e84d4872b16b401585488167118c059839506b60d5c327439588c6118433183590ca10ace15985ce840b09ec08d83f6813f027c1a5814788e61afa075c2c50409027e04f865b01d5027e1a680c3015a009c231845d065a0c741ca8235028e027c19680ad004e0c74231845d072a08d402c80c3034e068c225815b058a016419e833b04be09bc364444b80b20cec22f845d058610aa04fc3d5034606b40958059058e1f4416287d90a32118c230845f0b96027c08f83d90bfa17dc2f084130dc1051e0a3844a894f07641ef84bb08a713e4283444b88e61ab20a3c1b3015a009c061815308de0164231845d072a0cf419d8335063a051c13d8261059318043c342b387b6172a0a3c33d028e196c15980498092000a159c519015a009c23081b3065a06c42e5809f07b2163c01480370a7d051e32d85ce823b0b242324059869a0d3c1a5805881d711842df40b388c611842ee40598166068c0d6812b0676117c22e8453056601e402c80c3085a0e340c187d90fae14642e585ef07b60be40bf867d0dee1b7c225811d0a42148c25384d903a214c40a38415033a03ac2f2453188c217342e944d98bde118422f85ed082a17541ab863083071be42f8870680b30acc03c80b300b205643e840798c121b5202cc2b3030602cc0d181ad02560cd4231845f08a6069c0ad80590fb21f5c28c85cb07b60be40bf867d0e0e112c29284e3091201e43d084610b8614c42e380650b0d0ace194831d051e1f6431441e381a203020c1c0b3034606b409580ad004e118c22e832d063a069c06a83950186087c11a861702b6182c30687d70a32172c0c183db0da9060e17c818300b2114c2e5809f07b619f437b870308961c1c29085250a46138c26c848900f2078c14a806503ca162a14ac4610ba1078e230845f08260acc2f285fd03c60a5230bc0b30676117c22e842b02b20ac43e886cb0c3a1b52305c329063a0a3c30686288b8b0cb419487a903d102ce1a580b28b7f170c2e385c506aa16fa059c0b307f61c1c36a846108be196c3eb85190c16035430b811b014a124c25284ef0c6a17bc19980bb0822174c1ab86468c6b0fec383870308c20c9418e8153059e1aac05786348c2f185c35f4635857217462f085d08c170fec3838703015a009c19e846308c211740d9832d064a0c7405f80c3072a054c11a82cf08de1aac10182b9003217442f0835706b2182a2f0c5f506aa1782314c7d70b9d187e0a9810c8c131b2c13e86ce8b9f11842e786088c3b1edc36740b388e602ca30bc33b0f250fee19d845f08ba1eaa059c329063a0a3c32d83fb0c2e02ca30cc4150bf902ce0d881ad0166173a1fdc1b1035a02cc1fd86178d7a09f435b43fb88c611841fd86548be309f438245cf88c2173c33485f08c1716b430580290a91183619683290c1a07a2056c34f0159183619a87a88c13173c1fdc65706ae177a056c34d0159005e231845f002e19bc20a863c815b0cec22f845d015a10b40ac846507f61a4a2ffc7a90d9117b62f683590ca514c62308530815b0fec05645fb88be1e822e0c0bb066514c62e085c70b85130e26180a488cf1bec052410388be117408185450c76104c31c43cd8d9e00d435342fd817a14c2136c365066502b61a5869b015a1a7c351827d08ce1a4a081c45f08ba190c31a40ad815a17ec349869b06760cd4230845f036609b40a9846f0bfe046c08180af03ca0f3405182fd0926129427b83628bff0cec19e825d021200ec027426d8d461a4c230826d0bd6196c05781e50bfe0f5c2f145fb8d461a6c349827b08cf118432d80af03ca119c2f5851907b2178a136c33b0186043406a811b04da02922f9c6d90df217ec35444eb8de61be435482b909d5174623184610cb219b41ad85f28b87118c23085c2893f127c25145cd86ae18aa263c11f02921272056c0ad07f70cf43be40ad86961a9434a869b0d26117c194831d035a068c09586a3023e174430480ad051e1a7c13e861d082a10443c240ad88c61174196831d015a08d434e839506ca035426340ad867a0cec19683290b9a0b1413d820304be09b405180ad07f6172a136c493094a142c35183df04da0bf2304c6a50d2a069c0d1815b0d22030c0a485f981aa12722e7c4630b9d17be28c846308c217bc20a85d30c8a0d6c31445ef88c6118422f85f88b9f17bc33486548a33118422e80170a3217fc1ac86608b93144c26582548b8f0d5c1ac860a8b83117c22e85c90b8e104c2e045c38c1a170c1ad86088b9b0cf419d841f858a098205dc419083e02ea275c4eb04a9172e23184610b96187c30b83570c3109b613686988b97118c23085cd0b9e0d542e5465b869a1f622f5c34f0fad17a63ce80a28bbb17a42f583550bb917fe230845d0a3217fa2f8c3550be1190e33284150ccd184627783328bf319d42fc835b0cb51516210841b017500b6015802d0b2d0f262ca854487830f041e4833e849b0c2414740f7849a03dc01b460184821f322f3c24505d20cc22c2c45f027e0f14204457982ce10ea243c29f060e090c198407381160b8c0394479810e0594039447782660a6c18c87db00a9119e23380a28177117c22e84610cf2005c1ab860108e606c40d680ba85fb1a841ff86a280f7084c00f4071811600ac17e803308ee11e429184fd090e)) (q (ReplayFast.packedGroup 6 0x5c01a80270376035410f809f066e0eac01d85130936132c02487050dc20164060801b056218041298263039a1bb200dc1bb040601b400d868e80b306c40d681a70346051405e80ff021e026c360404988ba0064231838f043e0e4406a802701c200ec28984e7013e0cdc024805880f30ccc00c845d08c60e44070838f063a0b2420b405988c6117c18e83750666180420b40498032009c22e8463071e087c1c880d5013e0cdc2fd403b88c2117425b848d03b20814052402780321174231839101c21dd401386cb002e0cb41c7831d046a087c22f803b0d8a0164162807900921b5c1d6842a80f306ec0ec827b04c21b2419b87a8809312dc28984e700920f4c05e81c080b31b54365845f08ba0ca418e828f0d9e01e40ec84b70a26126c265825504a20ac402c80ff028a151421786d680b3098c230845f021e0f3c36983ff077619aa01dc01908ba118c1c880e10eea009c00b832d071e0c7411a81bb043e02b40a986d700760ec4162810d04c2011c037403b8d960ca418e828f0d9e01e40ec8103007312dc15885c8804f0cb422e801908c60e3c18e839101c208d400b8035004e035402c86f70df21b6408f80a509261234252851309de126c2e0878c806b117c22e8159023a10ba013c32d08ba0064231838f063a0e440708235002e054c06080ad01aa087c3ba846108be009c19b83a5076200d437b86f90dea0ffc01c811b014a124c25284ef0a160ccc1ee80bb0822191a01cc6f706520c7414781b1035a041c2e28095016500d618e801908ba118c1c7821f0722035419680e1046a005c05681530182009c19b803b0dda117400c8463071e0e44070832d063a08d400b81530182087c06a8027066e0ec401d8039006900ee196831d0f5208d201ac329063a006422e8463071e087c1c880d5065a038411a801702a6030401383b1051e0cdc22e801908c60e3c18e839101c2005c0a982c90205009e0dd8019067e042c04b86b7021a046c0dd84c304f6107c1a18038802f00ec196845d0032118c1c7831d0722038411a877508c2117c01a864b01d61b143678017074e0fd41f9842b085a046c13d82b1028a1e5a00bc0190c961b1436786a70376118422f832d06520c9418e81a70346056c36b82cf02920ae410180170c7e19041aa83b50c4e1b4c0f48027037e0e7c1e540eb8076006401a864b08c21174192831d08ca1f4416780eb0df2105c27582050be503ae00c845d08c60e440708035065a0e3c18e823501aa087c04f83370f5211cc359409f8032118422e83f507e6046c13d84c2806b00ec196845d0032118c1c7831d0722038411a821f0eea117c0d681a30256027c36586d501d60cdc01a83ad0d9e1edc15887a1085d00d635386c508c2117c22e81a70346056c36b8149006a1b3c1d186d307fe192430a864707b6104c31b82590c7d03ae0dd801900920cfa04fc03b00321174231839101aa119402c86f70df21b6426386a880b3006422e8463071e087c3df801908ba118c1c880d5097a135c24884c080770064196845d08c60e3c18e839101c208d40dd805907620cfc3ba803b00930d0c364403b865a117400c8463071e0c741c880e1046a06ec06a805907620cfc0248203036611bc10f845f01d6095c082809f0076013c345837b01a2046c2338686813f006422e846307220384196838f063a08d40dd805907620cfc024809f0215041602c826f01d7006422e846307220384196838f063a08d40dd805907620cfc024821f04ba09ec07581050dc9027e231845f013d041606a846308be130c08d809f021903ae196832903da071a024c3b1065a0c7411a81bb0c02098412f81c301d6012408440eb82261aca04fc0bd06f5016600c846108ba01641d5812507e9016600c877508ba118c1c7821f07220384056832d063a08d40dd8325059e080c02c87030e0e1aac15c86d5065a0ca40d881ad017207b4057829480b30ca418e828f01d6016404f86ca80b3046c18e8325059e035400c81b1035a0294248849309ae129425e84cf09de01640c18105067e02e40a34105820a070620b8332828f118422f802706661464208841d07ae19c2075c32d065206c40d680b903da02ce1598518815b117c22e87ac813f0f3436b405983b21bcc37c86a905720952013c32d065207040f440198bd60d3c02c80ad067a069c0d1809f071a0d340a386cb00321b1432d80b304461b3422580eb0dae056c35381d10bdd00660568027013e051c1a686cb071a016419e846108be06cc1fd865b0dae146405982230d9a0804075846f05fa03042f7801904da0d641aa822684db17bc28c846108be09b20e8c1490ba60d642984147869607440a3426d872a14c41ab84150bc9074605680270346027c1a581ad03a204ac02c82c7069a0e3419e846108be06cc0d3865b0a3202cc2e583d9023e1b8436c82230db60804075815b08de03042f78019072a0d64113c6190bb5074602c809f069a0e3406a833d0676089c0a980eb021a046c05287d9092602cc25284ef03a201242e741d18a32016416380ad07ae074437c826d0ddd0746230845f0446074437e862b082a197a113c33d0676089c13f8049021909fe17e809e846f0ffc1ef4227815a009c04f838d00b20b1c32d851901660bec0d9846f049e0cf419d8461064a0c742e7826107ae0b440f8820105fa) (q (ReplayFast.packedGroup 6 0x23c0e444a5811a023c2bf805b0b6d128e24a849f873e1eba1f2c31f034201e41f2846e890f01ac243863e87ef01ac046808f07ed121e046808f090d1276035808d011e184c2cd805d0ae501ae046808f00d6078c33f436d80160132194c36d06511266226846488370d2c237441581da07fa0d8c0ed047e06c21efc21501650f1e1d2811502150226044841b082a16f2044c3df0b3d0156076805480ef03b414d813302ce022403b805481130b9411f8088844f02342cf808f030a05f423e82810c2504c6195808d026204bc2c68599078e050204fc32b03560234293851f04b60f5404f83b30786089a24bc32b03560f9c0504495865606ac0504281865606ac1f480a0844f089c2dd41c9878a0f0c02041ad835a07241404493811a023c030805f083615b2246c08d011e168402e8574880f023404784068913023404780910a9e01742a944878b02016c2dc447b80b60b942dd41db811a023c048855500b6154203ec12d03b601f223bc08d011e108420a83f6882702340478413080f101c2d1431985d20c620c4c473031111d610880b288e703dc12181de88df0e7c2554465874e10ca120c0b304821e62231c3a1087e10c204dc345013511861ec83030165117e0e8845088bb09ec3da43fb835602340d08091001a012c1fd804c88a30294080840981aa1022227c04b009e0034147444b811a024400581290095112604680910a950f8e00081eb86960ea419f41cb811e024c2ec405580aa07ac0e542ab874a042209bc435076d03c610a837b085202ca053c13701e2029c05c42a5854a0a7407b424b849600da0c4c1ef01ed02660658098827b062c36140e386020f8a04dc0c1017e026404d80e302d2062407881b481c7026c09e809881570aac0564007800e0d3c07180aa888f0a34028444181ba02aa1b1c3ff08820d8a0b5c0c302d602fa20bc34f072d0f8e14f8416827704ec1dd80ad07c612aa0a7c0cf01eb053c06040a986a6003c05481370186061c06180bf01ea05ac0da4031800e00c206dc08f01221ec2018c0db0061110e0478091007d110636e84f4887b0c1c19843f3869611341f941fb86ca0aec0fd443b827602b21c8c3ed072110e614583a9022505060a080ac886f125406243d984220522051c0af06c60f64051443588f60152217c2af0159107e1d387ae81df086c0c14017802e03ba20bc0170bcd104600b848683fb005c0fe4331802e0cc20dac0170369103606480be8817005c05f80a90156032409b81b48813051406143f787ee16ea203c05d0aed10162be85af00b618b2200c55d0b26017c2c843fb851a04aa1fbc64100b6160a1efc4130b490f6e1098148802f0a5400b43d988da13da199c33303b10d661ac879887af1b740ea43d381a202fa0d3c517034d0e561ca8362879f0ad412a43cd842a05221ddc13b014105ce03a817300850d7e1ff835e806b00d407e40ef82e203bc0da40eb869a03aa1dac27d03ad0e6e3e38258872b078413d80f6872704ac02543918276027a159c22305660752135c26b01790e3e1d68026871b088c36e81d883ef13a40fb41db83b606721bac45304c10d6e08f80a486b30ac412a435783c2098c3e5435587be0d6c05142c98592096219ec183023a078413181d706671ecc128432d855e010a194c425067d0c96227838e863b09443ca80fc86330e84220843085fb03541cc839285f706dc1d0850e85a313ec0ff42c989c21492163c399071d0ace0fb81e1040e060a14ac1b90c4109fe15b825484db088c0ec41b183fe13ec0d8426187c2095422282b10865097e0db85a680e308e40384089811211da043c0870add097622b857884b71154223425988aa1122119c4590801022e22b84368067022c019405581120152113c4570871081622b843c8407115c21a420188ae10ea0ffc45b07350776259849683b7138c24441d1894a128a0e6c4fd0931072628684d2838f144c27941c58a2214020e1c51109e1070627683328367139418c41b189be0c620d6c4dd0631069e26d8318833b12bc0ce4085895a067203ec08500f9068e1818600816300340584037812600da0c1c1b7039101d60478074829306ec1004147836e071a08ec1b70399044e0de825c820b06f412d4103836e071207bc1b903b903ae0dc81da817b06f412f40bb837607fa059c1bb040502b6230840c81431184205409f88c2102204bc461080d0256230840481030234040407988ba1142037c45f088501b604980f680b3067418c8475096101260ce84b3096100261a682330012077a01cc27d0071011e1d1833e8077054c0614039856a1ed2013c1bd04c1006e0dd833e803305640614017804e005c00c864a802f006c00c87750d96117423183910d9e00ec3628017004e0e3c10f84610092016419b83f507e609ec02381d9007201ba02cc32d08ba0064231838f063a0e4407082350eea17fa024c01908c211740a280bd07a60cdc1fa83f3023609ec24f8100806b1dec24d401b802e0064013803b065a1174231838f063a0e44070823501aa118401a801b0df21b6402480af0142124c24684a50a2613bc02c833707ea0ccc08d80bb0939016627380788093117400c84630722009c06a846108be051405e849d02360fd419b83768077009c00b815307560494086401b865a117400c8463071e0c741c880e1046a) (ReplayFast.packedGroup 6 0xb6c16c856d0ac60d9c0ff85688047147c0468083011e06cc10080230ad900b60478093011a14cc041802d036608f411f856306d615a2016c08d011e0122015c01300d60054008805f011a024404780610a9a04cc049853308b2020c01684010056012616d82d90ada0dcc2b1402b80d6023c046801500220184041801308b2017c049853301221534099802d08020a6c015856d00670da40d88568805b057407380488057004c03580150022017c0468091011e01842a681330536024c29984590106058410080490a3a03b407384e10ad2100411e836b0ac500a6009806b002a004402f808d0122023c030854d02660a6c049853308b2020c21082f502f600a42b682db02c2080428e851f09c2012411e823f01ce158c2b4836b080100a6008817b002a0bd4210801300d6017c0468091011e01842a68133012614cc22c808300520b642b1836706e615a420080ed02ba0e6a014c06b002a004402f8061004605ec17a842100260234048808f0a9a0a6c22c80830591008e0478093011a14cc11e823f0ac60d9c2b44011802a01ac011805d0912023404980110a71008e03580150912024c04780110a69004e00a806b06560234011805d00be16840098141002a01ac011805d011a017c2d0852d05ba023c1d9834108c60724255847d080e0bd42098167040a14543e28029032e0962014c3b3004601ac00a805f00ba02342d084ab080e059c16e82050a2a1f14047834108c614b40e4847d08260bd419581ab0052065425740298766008c035801500be017404685a10956101c0b382dd040a147c047834108c614b40e4847d08aa020c024802902fe1272014c08d0a5a0cac0d580a107d604ea009c01500d6008c02e808d00be02442a980930a72004c2c44023802a01ac01180290912024c04784b30a6900a600a806b01260234047809100c214cc256854c804701ac00a80230656022c0a04023811a023c24680610ad5005600a8091011e154404980110a6d0056035802903b6016c0158023002a02340bc859702ee1674049853d0026029c2c6402381260234035802900b6023c22d8457094a16ec1b38369004619ea015c093011a01ac014805b0a7a03940768597094a0e14049808d00d600a402d853d01da129404780e708020dac2d7836908f60fdc0af808904ba14742428072802b0234035802900b6057c0ed8083011e06941938015061e0c4c14b8299053616d42d98487092e04c423e8049013e103c23b83c300dd0056046806b0052016c0ed808f002a04b4099812f0b3a121c2cc828108fa00ac1fb847b08ee097428a87c5005a0be42da83ed092900b612d83d5092900ae19581a5064e16141e2846500dd0056049808d00d600a402d853d02be076c1958083011e0cbc0428049095213ec28f8789002a16ac0158033005a016417182e1080a1eec2d9402d80d600a402d808d012614f40af830d03fe129402a83f7040202241c18385005a16c202ac08d00d600a402d808f06d211e42004033810600a40af84a9005602142388093011a01ac02d80330a7900ae049808d00d600a402d853d02be023c11e823f080a12941b58437080100a603581ab01260234041808f03420244297859f0ab2150c0b180870332121c22c829b00ee0d0423181c908fa061417f80550c7a00ac317838706fe1814237833f01ca00a41d2808500fa073424e80d7013a04aa015c08300d602342cf80930a8602442ac8199090e116414d808702c6023c03b83410a5e118c0e4847d030a015431e82ff026e08e4015816501ce180c1b483f705ca138428e820482cb0214238803280ef02442ac8199090e0a6c22c808702c6024c2a1808d0b3e020c03b863d00aa06040be8605093a004c05385d680ef02342cf806b011e01dc0c2818108fa0e1430240778332121c22c8087026e058c0498083011e059402480770a3e1a24011836707ee0b941024165812215640cc84870536116409b81630126150c046859f00d6020c04780e701ca180c302816506d60e141fb862d08fa0b94102823d05fe069a0ccc32b035602b41a0852f0945021e09b8163012215640cd8133025e121c3078199078a021c1fb4199812215640998487025a1274195843a826f02442ac832b076604dc0968133093a10ec24341378126150c09b860301ce058c048855900d6020c0cc831706260a6c23c8487090a089c0ce41998126150c048855900d60cac046808f065e0054313819905c60b8420287bb0c6506660488559026e180c21a8478826f0ecc0b180910ab20cac0d5816507ee0b9403b8199015a121c14d813680ef05941fb80930a8602342cf80770c7a0dac316823d040611c40198029005618141c3862e8407024c2a1816507ee01dc31e836b0c5a058c241807280ef115c049854301221564046859f00d60cac0d5808300ee02b4243416582c60da41b9863d0c5a0b8c0b28483076d05960498543047e03b4168416382ca058c301860f0126150c0488559035606bc00987c90bad072618f81a1093e01e2045c06b0116118c1d9808d011e024429583e508fa0724046808f0ac2061417b832b0356101c20982db0962080a259c0130ae1022e23183b300d60cac0d5808d011e017c030852907ca11f421082f502f612ac2b68161011612c628a87c5095f096c1ea80a0895b004c2ad44ab8122)))) (q (q (ReplayFast.packedGroup 6 0x814008401b803e003c07c81ab0062002c0d0812b0872098c1ea811b00ba017c101801105860cbc19581e90292087c0ea84b509761dec0e28783084609c406b801b021e0ef407d84190d1900c60078011011a023c04881da805f04ac0e6804e8023069400880f9034207cc007815b071e0a2c13d814500be0174101802f0f32087c0e984bb0f0600c4374878d0d8d00c60058002805f003c0de861b001e06840d280f9002207cc0ad838f051600c402e831f065e08d402f820304f6075c25f846d005e0354374835b0d8d00c607c81ab012602340d08091000a00c41c9402f84060cbc19581e9005e1a5a02fc00f0097023c048826f007d00a61378438801f03e40d581a5001e019c22580d7005204640d581af01720262014c1ab034a035c11f83490231006e368832b035606bc04880ad0172079405785570bc60a6c09980d30465003e00781cf01f20cac18f808d012200a400d83410002127a00dc05f073e0234048804b009a0fc41a0801b0391019e07c800f039e0cac18f808d012200a202fc0f9001e073c195831f011a024402f80298052113a02fc0f90136017c0008341083d017e1a0808d012203e404d804b009a0fc40c2808d012203e404d804b009a0fbc1d0831f064e0b340bf402986560c7c0d5808d03420244147836d0255003e014800f01f20cac046832f0122017c00683fb0096013408d827b0886098c13b825109a207440808145044e07bc075405f8052045c35a4029801e03e40d5808d011e06940d08091047e06dc01f80d704c6043c08c83490052002c006805f04f6013c08d812b01fa12843d282530562107c034809a80bf0c7c049808d011e0c9c12884d103a203fc0a2801100ce0b3403d868480530234048804b009a046c13d831c801f023404886f10472003c08d819a801f08e4007823d047e03e418f81a1005201e404d81c9045e017a11fc32b064e09e4221423d8472003c380800d011a023c04880d7009a00fc087827b04ee03f437f849b0a0608da04dc31f013508e607c83fa844f0c7c046808f064e004403382cc840b023c04881cc801f003c0468091051a0132101c1e50dc5028e1ff80a2840308dc0ffc4530f1507ce046808f00d1077611181d483b701340e6c257007d072618f808d011e0c9c034806702b20b2a0d9c10f01ad045e08b80d6805f024c046802e81d7003c075402f8b2a06cc2a0802f0a7506ce049808d079106c61398275066106a60068446834f0a9c196418d854e044a07bc2a30552044a07ac2a101e903c60c6805081df04d407740df826a03dc078878e80eb140c3bb877b04fa047c1aa83b4807b00f402182ef00e9036606f80d8833b0674399872d056a1caa0cec7c305760ae43b1419b8016012a05ec3b10179039606580e4824304941fe410782420444083419987561eba0cbc34d04620c92072c29d01c906560ca87ca81c7038c10784110f31065608e80e30179064e1098182830b06ec3e04181869e1102054c3510151000e0dd800281b303640da402987420d04014417f887e10aa0bec3410f7903ae11780ea82f70d0439e4179823e05e209bc43f06f9031613e811f026e03120bcc137097d053613e8250819f033c0a680c082c30584060417783c60f4c0a280d508d50286050878c82df034410a837882d710fc1e84167884e0df20b2c76306ca1dba04dc1a1064e06940ad809a82c70cdc19a828d07f1057e1e9815f03c5058605f815f828a17e20aec1510185050e1a183450ea105060f9825482630d14098413788da117a098c3430e4d04be24884a108a1031625f84d1018904b61a1875281ef055406040e181c202fa07ac13f015903c60c5801681df061c0da40ed866e0cd407640e78852039a076c283054a044a073c16f00dd03963cc82410879035e048808f0079033606e816a810b037404240cb85ce0bb405940c7850a099c08940c583b2087c1ac402d82aa00b205bc2e7066102d60a9810a81530a34053c00d01ed029615a83650f45028620480a4813f078c1e683d301a20e1c078409d819a03d204dc2cf0021022e0aa81e28113031c06c80be810f0844230408581521ee2041c34704ee1f2a03ec3b1004d01de05b81a9016901ce065809a80d70e9c3c84061874e0fca02fc0dd082d0176006844880b3050c217405585420e42024c34301dd00ce1d8810c805b0ec4085402b856209ec013402983720d4c19f402385aa0c6c169401587560494084401385d601ba008c08d011e01ac00a801100be0184014847d0056004c186831105e61594011856d02c2080428d84fb011e024c0468533070610542b44023811a023c035802908fa0054008806100be00ac00982f30aca0e242948023084a0cfc1b780c080470694193802280570234047805f00c214a40d28327081e124c011c06f06820722009c08d011e01ac014847d00260054008805f012201842a6829b012614cc22c80830056064c0bc855f005a008c2b682010a3a138411f83850ad1008e009845900d60054008805f00c20234048808f0a9a0a6c0158193005211f40bc855f005a008c0ee8197012614cc04180c500661002016c08d011e14a40d2832705b60b6416b856d0ac6159c1c58329078201ba015c08d011e01ac00980150022017c04880610a9a0a6c049853308b200ac27f802d080205740738023062a) (ReplayFast.packedGroup 6 0x84c02e8192800f0464003808d00f21ccc1b280950e5a00441a58730812b0d34394407980f20234003872d0e4a0d2c1a7834d0e621c8c394827d00ea047c24d878d028a025425d8622812b0cec266837480f301e4003408d800e042c39340798676035a03bc22301f9019e1c681c0800f001c005c00b00cd011e15a836500f6081c0238624803f06dc1a3849e800f007c08c800701461c9a003c0070e51016e10d862480b30a34054805900c2048c0554015802a0494077807880ab0e9c1458054803f1c8c00f8730808f098c3d14023817606dc14481130161007e046872702321ccc1b2801f049e008c0238725023e02bc2f4404780861cbc15a83ff036e0d0c19f8077015e17d404a8097034d007e046873302320d9439381b70e5a007c392811f008e1cbc1ff82010846032413d81c7088a016c074811303c20b1c1ae40478e5a06dc1a38046814706dc310408d8e4e0464398812b0e5a0234394827d00620e841d7872f0e4a047c03a8035022e132c0a0408d836e0d0c0be80310e5e0ebc392811f015e1e9c051848b03c2070c0c1825f06be085c0468399032d04ae1d6803081b30a2406c412981a2059c0f1400184ee0002008c1e50021048610d833c823301a439540f584fa07941b18622803f06f41d8801e81b30e8c00680d908fd009e144800d004d001e00383650e661c9c09881b7083d001e08c8423038e1ddc3bd81e503aa087c111871d0696001c07a87228233108c3bb811b02521e9c391411784fa0802088c21f01e90416144810481cb08c43e74081870e0dea01bc0810099004e1a1803708ea0de40ba801281770a2402dc26f01ca0472019c05b006502e615e80b881670524059822b0185016e13281e7028d00ce01980bb018608b402d402d822209140df81e7005a0412074c26f01d1044e086826f05d20c0c303411185d20bb4082410f868603b2086c26f0209042e19a81098676003a05dc033018602ea079c20f01e5016e05c805a82070d0c07540f589820bf407a40c3857e030a07ac0af06c1025e09f83bf0756025a078c27d04d903be07a83f481cf0d9430840cd881a013a02cc1a900b2058a021c115008500e6111803881930ffc0ff83dc8143047c05040c3857a016a05fc34d037205f204dc3ff072a08da03dc365013501e61d58120808709dc0214067819a019a032c1bb093d014e1628044806f0d0c3cd402f85d6039a00ec34d014d005e1838309072d0016064804e800303c400083a1068210fc1e5813f02e203240278151085a030c0c7801680030e841a0843f079600bc1bb824700f606ec0dc81b7037a02fc0008053061601942188319043a016c16682af000a018c00e839d006d0196000802f00f606ec0de805303220d0421f837707420f2c078813f02d20e740274053887e0e8421680ef05d20c1403282cc80030e841a0843f079600bc1bb824700f606e40de80bf000203c421f83a100a601341578103085a0e7403c410387d20eea05fc2a1017e03bc1f3824c817f0ba4180805a80f705f41a0843f06ee0e0405f402d8582016a00dc01b00f600b2080c00d08e503fe1a1821107b2021c08e81830486023207ec1e507ae070207dc1bd03d503de057873481e7082c02d40f187420d040b54055837a018420d87af00aa01aa077c3a102fd00ce114803280ab0ce419b833500aa063409d40ed8762003a075c3ad001d03a63e580e5866e044a048c3650121038e1b28223012101b608a82aa806b09f425381d906660ee401a403780da00dc124837881bf1b7426282b281bb0ebc06b40db86a20a1c013c02701b3044c0ef847306060b9c152805a80f305a403c40d782aa01fe085807f021901ce1e9816f070e0f32022c26f0ce60cdc05987cb037e01cc0824043874a06dc0218045021101fe09a807f0185034e09a812b033e046205ec11f0f4d015e02b81ee8147047c051404b8512012a01fc173007d012e19b8027001a012a02fc3030346051c08e8243066e08d408982bd00bd021603e8085017902d61d7815700f602d2060c0f3049502e6134811d066e09aa05bc1ed020502b614f805a81370ad43bf406781ba030c1a78181030e019a02ec14900ba02ca008c0110769026613282ad01ee0cdc3e5408181e20202007c26f001d024e30f80b502a600ec088807f8182062c00b4005800a01fc0264091856a1e02007c113001e0652047c00f01b1023600781b0810b003c072407b801e037a03cc00f01dd01ce00780e280e3003c0424069801e01ca033c00f0815005e007801680bf003c208405d801e07f202dc00f0661013e00781b48097003c19a81df060611cc08980ed016d00ce1058148806306dc00f402f868204da00fc343067d006e0aa8032801f072c00780db0d01000e0068002801f003c0e5868280231dec211400f8022003c02e804b0dc5004602f803100160234048801104f6013c08d801b093606cc07e401b8eee1e9c3634011865e0cac02f800f00ba07a400d831f0062001411a800b035606bc05c820301260234047809103ae12ec3c180110516013c2ef85470c9a15ec2d4811b01d201c402d8100802300c4005800f002203e40d5808d011e0684048802e8037003c0d081a501f2004416182c502b606ac04680910062002c060801f009e04ac1f183710122023400f804f0126023c00d401f801e)) (q (ReplayFast.packedGroup 6 0x1cd411183a105f6007c39f80190f6d0046003800b0e820034005800700721cfc002801f0e6900360058007000a003439f8739012e01fa006c739076600340324007800a00240038011002a088c00080170f6e1d5a00cc1f105620adc03c81590192006200bc1f105620adc03c815908c500560048005000e004411181f100621174030840300d6049c0a7803e80230054008822303e2005c01c87b70e9a01140ce40158022013400b4011803e07c40144007800a001c04f802d013e00443b3811f074201d424d84cb0f1a051402080508023027c389844d06960e84044809d009e100c09183f4800f002c0038011039e004c00a87690ece09f408f80c109a2142c12a83e1083a10843c24015818a1d5a008c0070ea20d2c02e8004800f002c0e78013000a007c1a380070ece030401b4007800a0d1c00880c50e310016004800b000e009c00d800b0e6a001c00d802b000a00543a18757011600ba00ac44d069600543a14005803600ac11180050eaa00d43ab40058056088c003809f00621ed413d806b029e0012018c2b1056e035c24c402b800e006c015402d81ba1d1a015c09f0ea1006e003801b0012002c013c73b004b027c02c87628037006c003800b01521cfc13e834302421c2a00dc007004a002c00d8027005600b4017c007013e09f407884bb099a09fc03c80b50e1900b600380dd0e9500ae0548006804f073c009401b800e006c012c3430061006e0038025044602a400d4025813e1c4a00dc717006a1c62003c007005e1c3c07f80078012001c0148752800f001c007c343001d001e3898343000e003e10d81e301a20474012837d05de05b40374007800e088c048871a800f002c0048007001e0f5435d86b90ec6059411181f700ce07043c082d905e21b740ee823b052606b2007c0270036003c02f834300561d9c08f804900ad00ae1118365006a1dca007c1c108461b74007873900ea1d9a007c22301e2003a013c76302ca01da00dc77101c61d92003c1cf001600ac0058009000e006c01380298eb2038c3a84027839e1d241d5809300561d8c0b2819d04461e0200dc1cf036e0d0c0cc87490026038c3a640078016073c015800700121d4c00d80070ea200e43ac401b8ece005e0718772800f002c0e7802b0012001c3a487470e9a00e43a540078016073c00480130446001c3b6800f81221dca003c03d02ca03c413e84bb099a09fc019800680130024081801a8013002400780170035003e00d8029001e00243b0875b00161cdc00d875f0012043c013400f801e01c400d401780a600b2007c01b068603ac00d800f04de016c389400f80360d0c07d804b0016015402f83650ee6047c111834304de003c01d825f0676081c10b821903c2077423384b901aa14140fa82b1021a005c0564055807a006a025c01b00160d0c075834300e6012c1b280ed0e99012e11180670f0209ec158807d00d9006e004801b0e9d00ae0f88012804f012c3a2401b804e0154005801b0e6a1d5c08f815f0e1d006e013801b0e85009e01581bd0836009c3ac83650ea200bc387405f8e820d9439c4027801600ac1a5873508461dec3bb81c7004d00ae015875906ca1d4402f870e80571d5c03f802b0e86047c00580f70bd100ae005800901f200ac00983650eb100ae07c800b001200ac009407f80161cd2039c009002501c6029807080570ec40154071801200b2036c74d06ca01da02bc0570ec500de25f80368057088c033802b0f01018e11181fa80bf01cc1a0802e80af1d9c3b2827d046d014613e8260800b046c0918127000a0582026c17901e1012604a8508808b0e94049402184360124068802107a50106060850a807b0d0c058403b84de1892009c01300471d6c07f874e8027004c3a880130e8e008c3b181b70e72050c0cc876700861d9405780f48027004c01d8742805f00bc0f1403b868601cc386403789a20232009c013068201cc1d2809300da04541e3813d029600fc09c803c8027004c01b833700fe00bc387403780e61c3a019c1530076033c083808e802700cc04f834300260f6401b8387007500fe04780cc806f084423a8087059e0c8419180cb016d009e0f28026805f0f3410a83d307be03440178080805b09bc022802d00be0afc1ed8149007e026407940338762021406380c3041a02ca013c11103a9008e0a180ec803b028c0048752801b0d140bd4009801a0a24004400d80d2003400e8023001900761088032801b009c0388289001a039400e8041006d00761a68289003a040402b4041801a0d3404d80d90512040400e80570312013402882a501a60414031804080970304073402380960424011401587560052009c2110025026e1d480da805b083c05c40238512029c0168022804f0ec4013402d851200b405d405980b21db405580dd0e920d3405f876b023e02bc05e848b091e070c229800d0135016605581b9083e02fc02c40ab8ea603743a481b70eba03a43b6811f0efa1c840f280ab0f4d03a60db812d083d035e0ac807881930e2c219403184360f4c068812900620e041bc4027869a009a060c46d03a20282058c0df038102ae23481dc81530e9c054404f811e057402740218182008201ac11f0069027e04f80ff0e1d02a61a58030812f11d41ec82b1043e1eda04ac6dd0f4a02360a68357076901760dd846e8023) (q (ReplayFast.packedGroup 3 0x1414a87368003001414a8003000e00043a740078ec2001c3a28023056a1d3c1b28481003e081c3af81f9023e1314097400780861d3a001c005052a1d3c0028295000603743a280a90ebe05dc38840038006001c3ac836503821e9403d80910442089405283cf05be0a4435886af0411001e0518003000a011c3b04003800e1d4400280030e9d001e07f800f0e250016004800b000a001c39d80250e76073c0068013001a1d243b78365074a024c39684e900c500363a981b7068e00343b1816501be1244250849f01421db2006c34700ca1db408f812f0dba020c0f081d5043e0f6c38a40078016001c0028011001a) (ReplayFast.packedGroup 1 0x601a400080e101a201a4387400380d206dc3be800180021c7c0108709000300240028001003a1d72000c00b0002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13670 : (runProg 5 (evenMask 217) (s13670,get4 s13670 0) p13670).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h4 h9 h50 h51 h52 h57 h68 h69 h74 h75 h85 h117 h118 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u6 := (R u4 (R u2 (R u1 Z36 1) 2) 4)
  have u10 := (R u4 (R u2 (R u1 Z37 1) 2) 4)
  have u18 := (R u4 (R u2 (R u1 Z38 1) 2) 4)
  have u34 := (R u4 (R u2 (R u1 Z39 1) 2) 4)
  have u73 := (R u75 (R u74 (R u65 Z434 65) 74) 75)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s13670 := ⟨⟨⟨⟨⟨(R u65 Z27 65),(R (R Z1920 u69 69) u117 117),Z3075,Z5417⟩,⟨Z774,(R Z2212 u11 11),Z3452,(R (R Z6046 u6 6) u18 18)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R u112 Z2428 112),Z3842,Z6646⟩,⟨(R u32 Z1580 32),(R u119 Z2820 119),Z5184,(R u32 Z1580 32)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1981,Z3121,Z5704⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u112 Z2274 112),Z3560,Z6160⟩,⟨(R u75 Z1389 75),(R u112 Z2477 112),Z3880,(R Z7088 u18 18)⟩,⟨(R u96 Z1646 96),(R u113 Z2924 113),Z5265,(R u96 Z1646 96)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),(R u112 Z2058 112),Z3190,Z5745⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z2334,Z3663,(R Z6398 u18 18)⟩,⟨(R u96 Z1457 96),(R u118 (R u113 Z2553 113) 118),Z4816,(R Z7500 u18 18)⟩,⟨Z1750,Z2978,Z5335,Z1750⟩⟩,⟨⟨Z634,(R Z2135 u73 73),(R u112 (R u96 Z3309 96) 112),Z5787⟩,⟨(R u119 (R u85 Z1190 85) 119),(R u48 Z2361 48),Z3762,Z6532⟩,⟨(R u32 Z1523 32),(R u52 (R (R Z2651 u50 50) u51 51) 52),Z5062,(R Z7538 u18 18)⟩,⟨Z1818,(R (R Z3025 u51 51) u57 57),Z5377,Z1818⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z1950 u6 6) u34 34) u54 54),Z3101,Z5547⟩,⟨(R u48 (R u32 Z796 32) 48),(R u75 Z2230 75),Z3465,(R Z6090 u6 6)⟩,⟨(R (R Z1304 u73 73) u81 81),(R u112 Z2433 112),Z3856,(R (R Z6887 u6 6) u18 18)⟩,⟨(R u96 Z1600 96),(R u119 Z2830 119),Z5197,(R u96 Z1600 96)⟩⟩,⟨⟨Z308,Z2004,Z3141,Z5713⟩,⟨(R Z985 u81 81),(R u112 Z2281 112),Z3615,Z6316⟩,⟨(R u75 Z1406 75),(R u112 Z2482 112),Z4124,(R Z7402 u18 18)⟩,⟨(R u96 Z1652 96),(R u113 Z2933 113),Z5271,(R u96 Z1652 96)⟩⟩,⟨⟨(R u75 Z558 75),(R u112 Z2071 112),(R Z3235 u55 55),Z5751⟩,⟨(R u118 (R u85 Z1125 85) 118),Z2341,Z3684,(R Z6412 u34 34)⟩,⟨Z1485,(R u113 Z2558 113),Z4865,(R Z7515 u18 18)⟩,⟨(R Z1761 u66 66),Z2989,Z5339,(R Z1761 u66 66)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z2167,Z3324,Z5857⟩,⟨(R u32 Z1218 32),(R u112 Z2376 112),Z3769,(R Z6562 u34 34)⟩,⟨(R u96 Z1546 96),(R u118 Z2775 118),Z5069,(R Z7545 u18 18)⟩,⟨(R Z1865 u116 116),Z3032,Z5393,(R Z1865 u116 116)⟩⟩⟩,⟨⟨⟨(R u4 (R u2 Z152 2) 4),(R u118 Z1956 118),Z3107,Z5616⟩,⟨(R u112 (R u96 Z822 96) 112),(R u48 Z2243 48),Z3505,Z6112⟩,⟨(R u74 Z1336 74),(R u48 Z2458 48),Z3866,(R (R Z6950 u6 6) u18 18)⟩,⟨(R u96 Z1608 96),(R u119 (R Z2835 u117 117) 119),Z5211,(R u96 Z1608 96)⟩⟩,⟨⟨(R Z347 u69 69),(R u119 Z2020 119),(R Z3156 u117 117),Z5729⟩,⟨(R Z1036 u68 68),Z2295,Z3619,(R (R Z6363 u18 18) u34 34)⟩,⟨(R u32 Z1430 32),(R u112 Z2487 112),Z4720,(R Z7409 u18 18)⟩,⟨(R u96 Z1656 96),(R u113 Z2939 113),Z5287,(R u96 Z1656 96)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),(R (R (R Z2107 u9 9) u33 33) u57 57),Z3260,Z5765⟩,⟨(R u118 (R u85 Z1131 85) 118),Z2345,Z3706,Z6438⟩,⟨(R u85 Z1507 85),(R u113 Z2615 113),Z4916,(R (R Z7523 u18 18) u34 34)⟩,⟨Z1770,Z2997,Z5362,Z1770⟩⟩,⟨⟨(R (R Z692 u6 6) u10 10),(R u74 Z2172 74),Z3335,Z5866⟩,⟨(R u96 Z1232 96),(R u48 Z2402 48),Z3793,Z6574⟩,⟨(R u96 Z1556 96),(R u118 Z2779 118),Z5077,(R Z7565 u18 18)⟩,⟨Z1871,Z3045,Z5405,Z1871⟩⟩⟩,⟨⟨⟨Z289,(R u118 Z1967 118),Z3114,Z5669⟩,⟨(R (R Z932 u66 66) u81 81),(R u48 Z2255 48),Z3540,(R Z6132 u34 34)⟩,⟨Z1355,(R u48 Z2471 48),Z3875,(R (R Z6957 u6 6) u18 18)⟩,⟨(R u32 Z1636 32),Z2840,Z5242,(R u32 Z1636 32)⟩⟩,⟨⟨(R Z405 u68 68),(R u48 Z2039 48),Z3181,Z5741⟩,⟨(R (R Z1040 u68 68) u116 116),Z2314,Z3645,(R Z6373 u18 18)⟩,⟨(R u96 Z1445 96),(R u113 Z2509 113),Z4773,(R Z7493 u18 18)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z2962,Z5304,(R u113 (R u65 Z1701 65) 113)⟩⟩,⟨⟨Z618,Z2121,(R u48 (R u32 Z3283 32) 48),Z5779⟩,⟨(R u119 (R u85 Z1178 85) 119),(R u48 Z2350 48),Z3758,Z6500⟩,⟨(R u85 Z1512 85),(R u52 Z2647 52),Z5007,(R (R Z7530 u18 18) u34 34)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z3006,Z5369,(R (R (R Z1791 u3 3) u33 33) u51 51)⟩⟩,⟨⟨(R Z747 u11 11),Z2183,Z3395,Z5872⟩,⟨Z1254,(R u48 Z2407 48),Z3823,Z6600⟩,⟨(R u32 Z1574 32),(R u118 (R Z2783 u117 117) 118),Z5147,(R u32 Z1574 32)⟩,⟨(R (R Z1896 u5 5) u33 33),Z3049,Z5413,(R (R Z1896 u5 5) u33 33)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R Z1922 u69 69) u117 117),Z3082,Z5459⟩,⟨Z777,Z2217,Z3455,(R Z6058 u6 6)⟩,⟨Z1281,(R u112 Z2429 112),Z3852,Z6648⟩,⟨(R u32 Z1581 32),(R u119 Z2821 119),Z5185,(R u32 Z1581 32)⟩⟩,⟨⟨(R Z297 u69 69),Z1990,Z3125,Z5705⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u112 Z2275 112),Z3561,Z6164⟩,⟨(R u75 Z1396 75),(R u112 Z2478 112),Z3881,(R Z7398 u18 18)⟩,⟨(R u96 Z1647 96),(R u113 Z2927 113),Z5266,(R u96 Z1647 96)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R u112 Z2061 112),Z3207,Z5746⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z2338,Z3665,(R Z6400 u18 18)⟩,⟨(R u96 Z1458 96),(R u118 (R u113 Z2554 113) 118),Z4854,(R (R Z7512 u18 18) u34 34)⟩,⟨Z1755,Z2984,Z5336,Z1755⟩⟩,⟨⟨Z648,Z2136,(R u112 (R u96 Z3310 96) 112),Z5832⟩,⟨(R u119 Z1193 119),(R u48 Z2363 48),Z3763,(R Z6534 u34 34)⟩,⟨(R u32 Z1531 32),(R u52 (R (R Z2652 u50 50) u51 51) 52),Z5064,(R Z7539 u18 18)⟩,⟨(R u52 Z1824 52),Z3029,Z5379,(R u52 Z1824 52)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z1951,(R Z3103 u116 116),Z5548⟩,⟨(R u48 (R u32 Z797 32) 48),(R u75 Z2231 75),Z3498,(R Z6092 u6 6)⟩,⟨(R (R Z1305 u73 73) u81 81),(R u112 Z2437 112),Z3857,(R (R Z6946 u6 6) u18 18)⟩,⟨(R u96 Z1603 96),(R u119 Z2831 119),Z5198,(R u96 Z1603 96)⟩⟩,⟨⟨Z309,(R u119 Z2006 119),(R Z3152 u117 117),Z5714⟩,⟨(R Z988 u81 81),(R u112 Z2285 112),Z3616,Z6344⟩,⟨Z1408,(R u112 Z2483 112),Z4148,(R Z7403 u18 18)⟩,⟨(R u96 Z1653 96),(R u113 Z2934 113),Z5272,(R u96 Z1653 96)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),(R u112 Z2074 112),(R Z3236 u55 55),Z5752⟩,⟨(R u118 (R u85 Z1128 85) 118),Z2342,Z3699,Z6416⟩,⟨(R u85 Z1497 85),(R u119 (R u113 Z2612 113) 119),Z4902,(R Z7520 u18 18)⟩,⟨(R Z1762 u66 66),Z2993,Z5353,(R Z1762 u66 66)⟩⟩,⟨⟨(R Z668 u69 69),(R u74 Z2169 74),Z3326,Z5860⟩,⟨(R u32 Z1219 32),(R u112 Z2377 112),Z3771,(R Z6564 u34 34)⟩,⟨(R u96 Z1547 96),(R u118 Z2776 118),Z5070,(R Z7549 u18 18)⟩,⟨(R Z1866 u68 68),Z3034,Z5394,(R Z1866 u68 68)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z1957,Z3108,Z5658⟩,⟨(R u112 (R u96 Z823 96) 112),(R u48 Z2247 48),Z3506,Z6120⟩,⟨(R u74 Z1341 74),(R u48 Z2461 48),Z3868,(R (R Z6951 u6 6) u18 18)⟩,⟨(R u32 Z1627 32),(R u119 (R Z2836 u117 117) 119),Z5217,(R u32 Z1627 32)⟩⟩,⟨⟨(R Z377 u6 6),(R u119 Z2022 119),(R Z3157 u117 117),Z5733⟩,⟨(R Z1037 u116 116),Z2301,Z3620,(R (R Z6364 u18 18) u34 34)⟩,⟨(R u32 Z1432 32),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z4751,(R Z7410 u18 18)⟩,⟨(R u96 Z1657 96),Z2946,Z5293,(R u96 Z1657 96)⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),(R (R (R Z2108 u9 9) u33 33) u57 57),Z3264,Z5766⟩,⟨(R u118 Z1140 118),Z2346,Z3719,Z6440⟩,⟨(R u85 Z1509 85),(R u113 Z2617 113),Z4926,(R (R Z7524 u18 18) u34 34)⟩,⟨(R (R Z1787 u3 3) u33 33),Z2998,Z5363,(R (R Z1787 u3 3) u33 33)⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),(R u74 Z2177 74),Z3337,Z5868⟩,⟨(R u96 Z1235 96),(R u48 Z2403 48),Z3794,Z6576⟩,⟨(R u96 Z1557 96),(R u118 Z2780 118),Z5127,(R Z7566 u18 18)⟩,⟨Z1885,Z3046,Z5408,Z1885⟩⟩⟩,⟨⟨⟨Z293,(R u118 Z1969 118),Z3115,Z5671⟩,⟨(R (R Z934 u66 66) u81 81),(R u48 Z2261 48),Z3555,Z6136⟩,⟨Z1360,(R u112 Z2472 112),Z3877,(R (R Z6958 u6 6) u18 18)⟩,⟨(R u32 Z1638 32),(R (R Z2864 u54 54) u55 55),Z5247,(R u32 Z1638 32)⟩⟩,⟨⟨(R u74 Z501 74),(R u48 Z2041 48),(R Z3182 u54 54),Z5742⟩,⟨(R (R Z1041 u68 68) u116 116),Z2315,Z3647,(R Z6375 u18 18)⟩,⟨(R u96 Z1446 96),(R u113 Z2512 113),Z4774,(R Z7494 u18 18)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z2965,Z5305,(R u113 (R u65 Z1704 65) 113)⟩⟩,⟨⟨Z621,(R Z2131 u73 73),(R u48 (R u32 Z3284 32) 48),Z5784⟩,⟨(R u85 Z1186 85),(R u48 Z2351 48),Z3759,Z6504⟩,⟨Z1515,(R u52 Z2648 52),Z5057,(R Z7531 u18 18)⟩,⟨Z1814,Z3018,Z5370,Z1814⟩⟩,⟨⟨Z748,Z2189,Z3433,(R Z5879 u6 6)⟩,⟨(R (R Z1275 u9 9) u17 17),(R u48 Z2409 48),Z3829,Z6624⟩,⟨(R u32 Z1576 32),(R u118 (R Z2784 u117 117) 118),Z5151,(R u32 Z1576 32)⟩,⟨(R (R Z1897 u5 5) u33 33),Z3050,Z5414,(R (R Z1897 u5 5) u33 33)⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),(R (R Z1923 u69 69) u117 117),(R Z3099 u116 116),Z5537⟩,⟨(R u48 (R u32 Z787 32) 48),(R u75 Z2219 75),Z3456,(R Z6066 u6 6)⟩,⟨Z1293,(R u112 Z2431 112),Z3854,Z6652⟩,⟨(R u32 Z1582 32),(R u119 Z2822 119),Z5186,(R u32 Z1582 32)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1992,Z3132,Z5706⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u112 Z2279 112),Z3613,Z6168⟩,⟨(R u75 Z1402 75),(R u112 Z2479 112),Z3885,(R Z7400 u18 18)⟩,⟨(R u96 Z1650 96),(R u113 Z2928 113),Z5267,(R u96 Z1650 96)⟩⟩,⟨⟨(R u75 Z546 75),(R u112 Z2067 112),Z3211,Z5747⟩,⟨(R (R (R Z1119 u6 6) u21 21) u54 54),Z2339,Z3668,Z6408⟩,⟨Z1466,(R u118 (R u113 Z2555 113) 118),Z4860,(R Z7513 u18 18)⟩,⟨Z1759,Z2985,Z5337,Z1759⟩⟩,⟨⟨Z660,Z2164,Z3320,Z5855⟩,⟨(R u32 Z1209 32),(R u48 Z2364 48),Z3764,(R Z6536 u34 34)⟩,⟨(R u32 Z1533 32),(R u49 Z2698 49),Z5065,(R Z7543 u18 18)⟩,⟨(R u52 (R u4 Z1828 4) 52),Z3030,Z5380,(R u52 (R u4 Z1828 4) 52)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),(R u118 Z1953 118),(R Z3104 u116 116),Z5581⟩,⟨(R u112 (R u96 Z813 96) 112),(R u75 Z2235 75),Z3500,(R Z6098 u6 6)⟩,⟨(R (R Z1306 u73 73) u81 81),(R u48 Z2456 48),Z3861,(R (R Z6948 u6 6) u18 18)⟩,⟨(R u96 Z1604 96),(R u119 Z2832 119),Z5203,(R u96 Z1604 96)⟩⟩,⟨⟨Z310,Z2014,(R Z3153 u117 117),Z5720⟩,⟨Z989,(R u112 Z2286 112),Z3617,(R Z6352 u18 18)⟩,⟨(R u32 Z1419 32),(R u112 Z2484 112),Z4212,(R Z7404 u18 18)⟩,⟨(R u96 Z1654 96),(R u113 Z2936 113),Z5274,(R u96 Z1654 96)⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),(R u112 Z2076 112),(R u119 Z3248 119),Z5762⟩,⟨(R u85 Z1129 85),Z2343,Z3703,Z6420⟩,⟨(R u85 Z1500 85),(R u119 (R u113 Z2613 113) 119),Z4904,(R Z7521 u18 18)⟩,⟨(R Z1763 u66 66),Z2994,Z5359,(R Z1763 u66 66)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z2170,Z3328,Z5863⟩,⟨(R u32 Z1221 32),(R u112 Z2385 112),Z3773,(R Z6568 u34 34)⟩,⟨(R u96 Z1548 96),(R u118 Z2777 118),Z5071,(R Z7550 u18 18)⟩,⟨(R (R Z1869 u68 68) u116 116),Z3035,Z5395,(R (R Z1869 u68 68) u116 116)⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),(R u118 Z1960 118),Z3109,Z5660⟩,⟨Z920,(R u48 Z2248 48),Z3528,Z6128⟩,⟨(R u74 Z1343 74),(R u48 Z2462 48),Z3873,(R (R Z6952 u6 6) u18 18)⟩,⟨(R u32 Z1628 32),(R u119 (R Z2837 u117 117) 119),Z5225,(R u32 Z1628 32)⟩⟩,⟨⟨Z403,Z2025,(R Z3179 u54 54),Z5738⟩,⟨(R (R Z1038 u68 68) u116 116),Z2312,Z3642,(R Z6366 u18 18)⟩,⟨(R u96 Z1440 96),(R u113 Z2506 113),Z4757,(R (R Z7491 u18 18) u34 34)⟩,⟨(R u96 Z1658 96),Z2958,Z5298,(R u96 Z1658 96)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),(R (R (R Z2109 u9 9) u33 33) u57 57),(R u48 (R u32 Z3274 32) 48),Z5775⟩,⟨Z1148,Z2347,Z3721,Z6444⟩,⟨(R u85 Z1510 85),(R u52 Z2645 52),Z4932,(R (R Z7528 u18 18) u34 34)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z2999,Z5365,(R (R (R Z1788 u3 3) u33 33) u51 51)⟩⟩,⟨⟨Z721,(R u74 Z2180 74),Z3339,Z5869⟩,⟨(R u96 Z1238 96),(R u48 Z2404 48),Z3799,Z6592⟩,⟨(R u96 Z1560 96),(R u118 (R Z2781 u117 117) 118),Z5145,(R u96 Z1560 96)⟩,⟨(R (R Z1893 u5 5) u33 33),Z3047,Z5409,(R (R Z1893 u5 5) u33 33)⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z1972,Z3119,Z5696⟩,⟨Z936,(R u112 Z2269 112),Z3557,Z6140⟩,⟨Z1362,(R u112 Z2475 112),Z3878,(R Z7068 u18 18)⟩,⟨(R u32 Z1642 32),(R u119 (R u118 Z2870 118) 119),Z5253,(R u32 Z1642 32)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R u48 Z2045 48),(R Z3184 u54 54),Z5743⟩,⟨(R u85 Z1070 85),Z2326,Z3649,(R Z6376 u18 18)⟩,⟨(R u96 Z1450 96),(R u113 Z2513 113),Z4779,(R Z7498 u18 18)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z2971 u50 50) u57 57),Z5306,(R u113 (R u65 Z1705 65) 113)⟩⟩,⟨⟨Z622,(R Z2133 u73 73),(R u112 (R u96 Z3300 96) 112),Z5785⟩,⟨(R u119 (R u85 Z1187 85) 119),(R u48 Z2352 48),Z3760,Z6508⟩,⟨(R u32 Z1521 32),(R u52 (R (R Z2649 u50 50) u51 51) 52),Z5058,(R Z7532 u18 18)⟩,⟨Z1815,(R (R Z3021 u51 51) u57 57),Z5374,Z1815⟩⟩,⟨⟨(R Z749 u11 11),Z2203,Z3434,Z5946⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R u48 Z2410 48),Z3830,Z6628⟩,⟨(R u32 Z1578 32),(R u118 (R Z2785 u117 117) 118),Z5160,(R u32 Z1578 32)⟩,⟨Z1899,Z3051,Z5415,Z1899⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z1924,(R Z3100 u116 116),Z5543⟩,⟨(R u48 (R u32 Z793 32) 48),Z2229,Z3460,(R Z6068 u6 6)⟩,⟨(R (R Z1301 u73 73) u81 81),(R u112 Z2432 112),Z3855,Z6712⟩,⟨(R u96 Z1599 96),(R u119 Z2823 119),Z5194,(R u96 Z1599 96)⟩⟩,⟨⟨Z300,(R Z1998 u55 55),Z3138,Z5712⟩,⟨Z967,(R u112 Z2280 112),Z3614,Z6300⟩,⟨(R u75 Z1405 75),(R u112 Z2480 112),Z3886,(R (R Z7401 u18 18) u34 34)⟩,⟨(R u96 Z1651 96),(R u113 Z2930 113),Z5269,(R u96 Z1651 96)⟩⟩,⟨⟨(R u75 Z557 75),(R u112 Z2070 112),Z3234,Z5750⟩,⟨(R u85 Z1124 85),Z2340,Z3672,(R Z6410 u34 34)⟩,⟨Z1473,(R u113 Z2556 113),Z4862,(R Z7514 u18 18)⟩,⟨(R Z1760 u66 66),Z2988,Z5338,(R Z1760 u66 66)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R u74 Z2166 74),Z3322,Z5856⟩,⟨(R u32 Z1215 32),(R u112 Z2375 112),Z3767,(R Z6544 u34 34)⟩,⟨(R u32 Z1535 32),(R u118 Z2774 118),Z5066,(R Z7544 u18 18)⟩,⟨Z1846,Z3031,Z5381,Z1846⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1955,Z3105,Z5603⟩,⟨(R u112 (R u96 Z819 96) 112),Z2236,Z3503,(R Z6100 u6 6)⟩,⟨Z1307,(R u48 Z2457 48),Z3863,(R (R (R Z6949 u6 6) u18 18) u34 34)⟩,⟨(R u96 Z1607 96),(R u119 (R Z2834 u117 117) 119),Z5205,(R u96 Z1607 96)⟩⟩,⟨⟨Z320,(R u119 Z2015 119),(R Z3155 u117 117),Z5727⟩,⟨(R u52 (R u4 Z999 4) 52),(R u112 Z2287 112),Z3618,(R (R Z6361 u18 18) u34 34)⟩,⟨(R u32 Z1425 32),(R u112 Z2485 112),Z4536,(R Z7408 u18 18)⟩,⟨(R u96 Z1655 96),(R u113 Z2937 113),Z5280,(R u96 Z1655 96)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z2083,(R u119 Z3251 119),Z5764⟩,⟨(R u118 (R u85 Z1130 85) 118),Z2344,Z3704,Z6424⟩,⟨(R u85 Z1501 85),(R u119 (R u113 Z2614 113) 119),Z4910,(R (R Z7522 u18 18) u34 34)⟩,⟨Z1765,Z2995,Z5360,Z1765⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R u74 Z2171 74),Z3331,Z5864⟩,⟨(R u96 Z1229 96),(R u112 Z2387 112),Z3774,Z6572⟩,⟨(R u96 Z1549 96),(R u118 Z2778 118),Z5072,(R Z7551 u18 18)⟩,⟨(R (R Z1870 u68 68) u116 116),Z3044,Z5404,(R (R Z1870 u68 68) u116 116)⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),(R u118 Z1962 118),Z3113,Z5668⟩,⟨Z927,(R u48 Z2249 48),Z3534,(R Z6130 u34 34)⟩,⟨(R u74 Z1353 74),(R u48 Z2466 48),Z3874,(R (R Z6956 u6 6) u18 18)⟩,⟨(R u32 Z1629 32),(R u119 (R Z2839 u117 117) 119),Z5230,(R u32 Z1629 32)⟩⟩,⟨⟨(R Z404 u68 68),(R u48 Z2035 48),(R Z3180 u54 54),Z5740⟩,⟨(R (R Z1039 u68 68) u116 116),Z2313,Z3644,(R Z6368 u18 18)⟩,⟨(R u96 Z1444 96),(R u113 Z2508 113),Z4763,(R Z7492 u18 18)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z2959,Z5303,(R u113 (R u65 Z1695 65) 113)⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z2110,(R u48 (R u32 Z3280 32) 48),Z5776⟩,⟨(R Z1173 u55 55),(R u48 Z2349 48),Z3756,Z6448⟩,⟨Z1511,(R u52 Z2646 52),Z4942,(R (R Z7529 u18 18) u34 34)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z3005,Z5368,(R (R (R Z1789 u3 3) u33 33) u51 51)⟩⟩,⟨⟨Z740,(R u74 Z2182 74),Z3392,Z5871⟩,⟨(R u96 Z1247 96),(R u48 Z2405 48),Z3800,Z6596⟩,⟨(R u32 Z1573 32),(R u118 (R Z2782 u117 117) 118),Z5146,(R u32 Z1573 32)⟩,⟨(R (R Z1894 u5 5) u33 33),Z3048,Z5412,(R (R Z1894 u5 5) u33 33)⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z1977,Z3120,Z5702⟩,⟨Z941,(R u112 Z2273 112),Z3559,Z6144⟩,⟨Z1375,(R u112 Z2476 112),Z3879,(R (R Z7085 u18 18) u34 34)⟩,⟨(R u96 Z1643 96),(R u113 Z2921 113),Z5263,(R u96 Z1643 96)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R u48 Z2050 48),(R u118 Z3189 118),Z5744⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z2332,Z3651,(R Z6396 u18 18)⟩,⟨(R u96 Z1452 96),(R (R u113 (R Z2521 u81 81) 113) u117 117),Z4796,(R Z7499 u18 18)⟩,⟨Z1749,Z2976,Z5330,Z1749⟩⟩,⟨⟨Z628,(R Z2134 u73 73),(R u112 (R u96 Z3306 96) 112),Z5786⟩,⟨(R u119 (R u85 Z1189 85) 119),(R u48 Z2359 48),Z3761,Z6528⟩,⟨(R u32 Z1522 32),(R u52 (R (R Z2650 u50 50) u51 51) 52),Z5059,(R Z7537 u18 18)⟩,⟨Z1817,(R (R Z3023 u51 51) u57 57),Z5376,Z1817⟩⟩,⟨⟨(R u75 Z761 75),(R Z2211 u11 11),Z3437,(R Z6042 u6 6)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R u48 Z2411 48),Z3832,Z6642⟩,⟨(R u32 Z1579 32),(R u119 Z2819 119),Z5183,(R u32 Z1579 32)⟩,⟨(R Z1919 u69 69),(R u52 Z3054 52),Z5416,(R Z1919 u69 69)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13670 ok13670)
