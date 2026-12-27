import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s21323 : Store4 := (node (node (node (node (node (node (lf 1122313) (lf 8855401018067335692328) (lf 1122313) (lf 1122313)) (node (lf 65424633258023) (lf 91264968343564) (lf 65424633258023) (lf 65424633258023)) (lf 67626072629275) (lf 3375389)) (node (node (lf 12282224793) (lf 9372080996614564446262) (lf 12282224793) (lf 12282224793)) (node (lf 12819325103) (lf 1125977980356149262) (lf 12819325103) (lf 12819325103)) (lf 2105565) (lf 3162443)) (node (node (lf 160531650773029) (lf 1157533965415399438) (lf 160531650773029) (lf 160531650773029)) (node (lf 128107668906181) (lf 882796790993535014) (lf 128107668906181) (lf 128107668906181)) (lf 7852679251) (lf 3416479)) (node (node (lf 1062952877965025444) (lf 74772293713928) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 16174948557) (lf 8560199086184591867974) (lf 16174948557) (lf 16174948557)) (lf 1144052860663316666) (lf 7896161312436369653788))) (node (node (node (lf 1663119) (lf 9297996777246626889772) (lf 1663119) (lf 1663119)) (node (lf 12416622745) (lf 111056177938444) (lf 12416622745) (lf 12416622745)) (lf 6241820749) (lf 3162407)) (node (node (lf 2080612379) (lf 9372026965513663807564) (lf 2080612379) (lf 2080612379)) (node (lf 1564849) (lf 9076545766473557393434) (lf 1564849) (lf 1564849)) (lf 62129453998121) (lf 3375457)) (node (node (lf 1384489) (lf 1157554856941944858) (lf 1384489) (lf 1384489)) (node (lf 119860593524939) (lf 1098969576328806438) (lf 119860593524939) (lf 119860593524939)) (lf 136905641074869) (lf 9371720687753653223440)) (node (node (lf 105015105872015) (lf 7305649318299359805448) (lf 105015105872015) (lf 105015105872015)) (node (lf 12544308438262711230546) (lf 9076861044835752968266) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 8523833463) (lf 8855220868584682405918))) (node (node (node (lf 1215997190170869775) (lf 9371783754641110941742) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 137451571470490) (lf 7305649321597894688782) (lf 137451571470490) (lf 137451571470490)) (lf 6376087631) (lf 3424565)) (node (node (lf 120409073901723) (lf 9372081014206750490710) (lf 120409073901723) (lf 120409073901723)) (node (lf 178126521466949) (lf 1062934181703204890) (lf 178126521466949) (lf 178126521466949)) (lf 62129722466349) (lf 3178861)) (node (node (lf 128104447402149) (lf 1157562554328760358) (lf 128104447402149) (lf 128104447402149)) (node (lf 130306960629957) (lf 1107994367903711282) (lf 130306960629957) (lf 130306960629957)) (lf 13798732086116386258998) (lf 9371765728147973521432)) (node (node (lf 16174686381) (lf 882780299258789896) (lf 16174686381) (lf 16174686381)) (lf 14967038151) (lf 2105593) (lf 9371909846634584522782))) (node (node (node (lf 114908697059465) (lf 9372080992216517935150) (lf 114908697059465) (lf 114908697059465)) (node (lf 12684992669) (lf 1125977980355887118) (lf 12684992669) (lf 12684992669)) (lf 14966972575) (lf 3547567)) (node (node (lf 14966579355) (lf 1157559253780561928) (lf 14966579355) (lf 14966579355)) (node (lf 40136939708425) (lf 1062939679261081636) (lf 40136939708425) (lf 40136939708425)) (lf 8523472943) (lf 3277173)) (node (node (lf 19998916652) (lf 1157552661139882058) (lf 19998916652) (lf 19998916652)) (node (lf 8191291231262545068174) (lf 1126027458379579442) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 136905641238745) (lf 7600842270470639566876)) (node (node (lf 64324987412517) (lf 1098956382188716044) (lf 64324987412517) (lf 64324987412517)) (lf 14564384921) (lf 3178765) (lf 9371765736944066543656)))) (node (node (node (node (lf 1188989886728896521) (lf 9372026945722454507560) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 16577388711) (lf 111055640870924) (lf 16577388711) (lf 16577388711)) (lf 138003676356763) (lf 3490077)) (node (node (lf 14362591384) (lf 9372062984415078187066) (lf 14362591384) (lf 14362591384)) (node (lf 17114325175) (lf 9224434964440348983310) (lf 17114325175) (lf 17114325175)) (lf 2105553) (lf 3342667)) (node (node (lf 99517413531813) (lf 1157554856136638478) (lf 99517413531813) (lf 99517413531813)) (node (lf 8560262142083443769540) (lf 1044926379994791974) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7986896947) (lf 3359103)) (node (node (lf 1062952877965025444) (lf 6124958618387998687240) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 16174948497) (lf 1062958370959016006) (lf 16174948497) (lf 16174948497)) (lf 68727732084845) (lf 9371927859933582409756))) (node (node (node (lf 42333143965709) (lf 9371864818334892130348) (lf 42333143965709) (lf 42333143965709)) (node (lf 16711622809) (lf 134148203888652) (lf 16711622809) (lf 16711622809)) (lf 8389369885) (lf 3326247)) (node (node (lf 50031738724379) (lf 9371909873022863589454) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548465) (lf 84667898675226) (lf 1548465) (lf 1548465)) (lf 1621357445551554600) (lf 3490145)) (node (node (lf 26940786663433) (lf 891802890870751265) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928551710789) (lf 909834881834975282) (lf 59928551710789) (lf 59928551710789)) (lf 136355885252788) (lf 9297942718657935556624)) (node (node (lf 855780697969049742) (lf 747672310437429256) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16443449557) (lf 1099005860212703314) (lf 16443449557) (lf 16443449557)) (lf 140204578889919) (lf 9297978755151535980574))) (node (node (node (lf 10671497359) (lf 8855364992568851546158) (lf 10671497359) (lf 10671497359)) (node (lf 8389107771) (lf 7231871352502177021966) (lf 8389107771) (lf 8389107771)) (lf 6376054815) (lf 3522871)) (node (node (lf 51129237069837) (lf 9372063014101892137072) (lf 51129237069837) (lf 51129237069837)) (node (lf 14228750533) (lf 9224434971037418749978) (lf 14228750533) (lf 14228750533)) (lf 1639371844329504812) (lf 3285391)) (node (node (lf 101716168319113) (lf 17247649842) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695823) (lf 1062960569982206002) (lf 1695823) (lf 1695823)) (lf 16577650871) (lf 9372080980121890029592)) (node (node (lf 32439284441139) (lf 1062924286098554888) (lf 32439284441139) (lf 32439284441139)) (lf 5973401685) (lf 3252619) (lf 9372062969021915398174))) (node (node (node (lf 936845490254913672) (lf 9372062981116543303732) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 1564735) (lf 9076680867865308987406) (lf 1564735) (lf 1564735)) (lf 778329) (lf 3293509)) (node (node (lf 14966841503) (lf 8657453068) (lf 14966841503) (lf 14966841503)) (node (lf 57729259970569) (lf 7305793448880598712356) (lf 57729259970569) (lf 57729259970569)) (lf 201219084238894) (lf 3277175)) (node (node (lf 3288702989) (lf 1157562556744679498) (lf 3288702989) (lf 3288702989)) (node (lf 999912930287337614) (lf 1108019656671526962) (lf 999912930287337614) (lf 999912930287337614)) (lf 2056315) (lf 9297942725255005323292)) (node (node (lf 93091568025198314593337380) (lf 891797393312530444) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 16711884953) (lf 3162383) (lf 9298059825442386935848)))) (node (node (node (node (lf 110512261243017) (lf 7600842279266732589100) (lf 110512261243017) (lf 110512261243017)) (node (lf 8120639543) (lf 134148203626508) (lf 8120639543) (lf 8120639543)) (lf 1126021967399051418) (lf 3440927)) (node (node (lf 1253401) (lf 9298122893429356281928) (lf 1253401) (lf 1253401)) (node (lf 516153) (lf 7305649328194964455450) (lf 516153) (lf 516153)) (lf 1908935) (lf 3424597)) (node (node (lf 1368103) (lf 1157516374034399258) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 1125991174495420454) (lf 1663051) (lf 1663051)) (lf 2007157) (lf 3506559)) (node (node (lf 4228243495) (lf 7453124191697502322696) (lf 4228243495) (lf 4228243495)) (node (lf 63228026216531) (lf 9224434995226674561094) (lf 63228026216531) (lf 63228026216531)) (lf 114852675792886373586534460) (lf 6420223629252828135454))) (node (node (node (lf 1207006483456327693) (lf 9372026947921477763116) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 3959840795) (lf 1126029657402867724) (lf 3959840795) (lf 3959840795)) (lf 14832853149) (lf 3162411)) (node (node (lf 6107389979) (lf 9372081009808703979598) (lf 6107389979) (lf 6107389979)) (node (lf 2105529) (lf 1107970178647736346) (lf 2105529) (lf 2105529)) (lf 16712016073) (lf 3195235)) (node (node (lf 57727112224777) (lf 1157554857613033508) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551710733) (lf 1098986069003108402) (lf 59928551710733) (lf 59928551710733)) (lf 69827109511223) (lf 9298086833846011674640)) (node (node (lf 3288702993) (lf 909801896485994504) (lf 3288702993) (lf 3288702993)) (node (lf 1098999269854716100) (lf 1108015258624950354) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 1153061708849987774) (lf 7896134291938117009438))) (node (node (node (lf 927837191354318991) (lf 9298113871936450363438) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8389107757) (lf 882783596854001678) (lf 8389107757) (lf 8389107757)) (lf 14967070935) (lf 3473723)) (node (node (lf 12684861595) (lf 141303082745889) (lf 12684861595) (lf 12684861595)) (node (lf 179225630408775) (lf 7305658340891777351716) (lf 179225630408775) (lf 179225630408775)) (lf 138554573168844) (lf 3408241)) (node (node (lf 8560118009301034123428) (lf 107760797237316) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 52232104534087) (lf 127550328815666) (lf 52232104534087) (lf 52232104534087)) (lf 66528440295513) (lf 9371657643955939688476)) (node (node (lf 7717953587) (lf 9224434961141814099976) (lf 7717953587) (lf 7717953587)) (lf 8120901717) (lf 3449251) (lf 7379481348182792060968))) (node (node (node (lf 12147990681) (lf 7822347328837284118582) (lf 12147990681) (lf 12147990681)) (node (lf 8523341883) (lf 9076689875064563744782) (lf 8523341883) (lf 8523341883)) (lf 729121) (lf 3227975)) (node (node (lf 270361) (lf 141302814277644) (lf 270361) (lf 270361)) (node (lf 99135754527527676485861384) (lf 8560181053094384680996) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 111225898279994892218925104) (lf 3473785)) (node (node (lf 7315234853) (lf 1157554862176436328) (lf 7315234853) (lf 7315234853)) (node (lf 7583965263) (lf 891820483862380612) (lf 7583965263) (lf 7583965263)) (lf 69827243696219) (lf 8855256896282189807644)) (node (node (lf 134702591025317) (lf 1125984577425457164) (lf 134702591025317) (lf 134702591025317)) (lf 52232909905995) (lf 3326223) (lf 7896134297435675148328)))) (node (node (node (node (lf 109962438312073) (lf 9371729710346070769708) (lf 109962438312073) (lf 109962438312073)) (node (lf 8120639513) (lf 909835981346619404) (lf 8120639513) (lf 8120639513)) (lf 6241869909) (lf 3195173)) (node (node (lf 1253513) (lf 9372081006510169096264) (lf 1253513) (lf 1253513)) (node (lf 466993) (lf 7231871359099246788634) (lf 466993) (lf 466993)) (lf 1630375) (lf 3424599)) (node (node (lf 161631833489447) (lf 1157533966220705818) (lf 161631833489447) (lf 161631833489447)) (node (lf 181425459019851) (lf 909818389697478694) (lf 181425459019851) (lf 181425459019851)) (lf 68727329169461) (lf 6198817656675055681552)) (node (node (lf 516143) (lf 6125012661583527231496) (lf 516143) (lf 516143)) (node (lf 12470512453668972429395) (lf 1098989367538106442) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 9445872513900345000124) (lf 8855193846986918133790))) (node (node (node (lf 25840603766799) (lf 7600896323561772761134) (lf 25840603766799) (lf 25840603766799)) (node (lf 138001394393243) (lf 8559982882616152113166) (lf 138001394393243) (lf 138001394393243)) (lf 16980353229) (lf 3326251)) (node (node (lf 14698127515) (lf 9372081013107238862932) (lf 14698127515) (lf 14698127515)) (node (lf 1613893) (lf 891797394118197274) (lf 1613893) (lf 1613893)) (lf 1117024664621220008) (lf 3342691)) (node (node (lf 89464347826477860678565896) (lf 91268122820646) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 121509793849541) (lf 108857154650162) (lf 121509793849541) (lf 121509793849541)) (lf 69826975031351) (lf 9372080975723843518480)) (node (node (lf 7583703057) (lf 1098953083654127624) (lf 7583703057) (lf 7583703057)) (node (lf 52232641470535) (lf 1126035154961088594) (lf 52232641470535) (lf 52232641470535)) (lf 1056889) (lf 7896161313535881281566))) (node (node (node (lf 44531361898509) (lf 8855419035764380090414) (lf 44531361898509) (lf 44531361898509)) (node (lf 16980091067) (lf 1044913185855258638) (lf 16980091067) (lf 16980091067)) (lf 14967038159) (lf 3408193)) (node (node (lf 10551960982613844549658) (lf 74772293885960) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1646665) (lf 891802890870865956) (lf 1646665) (lf 1646665)) (lf 1135039063399170220) (lf 3506545)) (node (node (lf 8560118009301034107016) (lf 1157554859894734918) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5302214671) (lf 137447141425202) (lf 5302214671) (lf 5302214671)) (lf 113643749955258445950812216) (lf 9297915703657241051164)) (node (node (lf 7718002739) (lf 909805195020582924) (lf 7718002739) (lf 7718002739)) (lf 8120901657) (lf 3383707) (lf 7379517376979811090472))) (node (node (node (lf 12080873624) (lf 9371900852629469298742) (lf 12080873624) (lf 12080873624)) (node (lf 4228243487) (lf 1044913185855520782) (lf 4228243487) (lf 4228243487)) (lf 1827025) (lf 3424585)) (node (node (lf 1319065) (lf 1157509776159227918) (lf 1319065) (lf 1319065)) (node (lf 110514274869385) (lf 1098968476817178660) (lf 110514274869385) (lf 110514274869385)) (lf 1153054011597586608) (lf 3244411)) (node (node (lf 59926403915789) (lf 1157560360539963508) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436416017) (lf 1098986069003223108) (lf 5436416017) (lf 5436416017)) (lf 13946306040905085960250) (lf 9371864809538799108124)) (node (node (lf 16443154597) (lf 1062939679260966924) (lf 16443154597) (lf 16443154597)) (lf 67626341195803) (lf 3408153) (lf 7896161319033439420456))))) (node (node (node (node (node (lf 40133852274697) (lf 9298122875837170237480) (lf 40133852274697) (lf 40133852274697)) (node (lf 65425170161703) (lf 1062940778772611084) (lf 65425170161703) (lf 65425170161703)) (lf 104576584825608357357961242) (lf 3391773)) (node (node (lf 14429708441) (lf 9371873833230728282170) (lf 14429708441) (lf 14429708441)) (node (lf 12819325087) (lf 8707908115977032499214) (lf 12819325087) (lf 12819325087)) (lf 1777873) (lf 3195211)) (node (node (lf 160532187643941) (lf 1157536164438687758) (lf 160532187643941) (lf 160532187643941)) (node (lf 119310502109321) (lf 891803990382493734) (lf 119310502109321) (lf 119310502109321)) (lf 7852679219) (lf 3441021)) (node (node (lf 129754184655012) (lf 1044909887320064008) (lf 129754184655012) (lf 129754184655012)) (node (lf 14027432081) (lf 9002920943954426413126) (lf 14027432081) (lf 14027432081)) (lf 138555311210682) (lf 9371900838335818137628))) (node (node (node (lf 1663131) (lf 9371783753541599313964) (lf 1663131) (lf 1663131)) (node (lf 16711622837) (lf 1044946171204288524) (lf 16711622837) (lf 16711622837)) (lf 8389369941) (lf 3211559)) (node (node (lf 32437673631771) (lf 9372062994310682837068) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564833) (lf 882790193923768346) (lf 1564833) (lf 1564833)) (lf 66527500509225) (lf 3408225)) (node (node (lf 26940786663461) (lf 1157562553523453978) (lf 26940786663461) (lf 26940786663461)) (node (lf 1679437) (lf 1107976775717765158) (lf 1679437) (lf 1679437)) (lf 139104664330421) (lf 6862972500923845558288)) (node (node (lf 104465417232550) (lf 738665111182671880) (lf 104465417232550) (lf 104465417232550)) (node (lf 12544308438262711230532) (lf 9224434997425697816650) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 8523800639) (lf 9371729702649489375262))) (node (node (node (lf 1216014782356914191) (lf 9298059828740921819182) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 137451705688218) (lf 738668409717555214) (lf 137451705688218) (lf 137451705688218)) (lf 6376087583) (lf 3506485)) (node (node (lf 14698373275) (lf 9372026973210245202010) (lf 14698373275) (lf 14698373275)) (node (lf 117111747322053) (lf 1098962979259039770) (lf 117111747322053) (lf 117111747322053)) (lf 68726792233005) (lf 3244397)) (node (node (lf 128104447402121) (lf 107762944606258) (lf 128104447402121) (lf 128104447402121)) (node (lf 990906280989769924) (lf 1126008766681628722) (lf 990906280989769924) (lf 990906280989769924)) (lf 17114800375) (lf 9371864807339775852568)) (node (node (lf 11879653521) (lf 891787498513547272) (lf 11879653521) (lf 11879653521)) (lf 16577716439) (lf 2105585) (lf 9371927861033094037534))) (node (node (node (lf 936836693155233928) (lf 9371765743541136310324) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 16980091053) (lf 7305793436785970806798) (lf 16980091053) (lf 16980091053)) (lf 17114587295) (lf 3178821)) (node (node (lf 122608365592731) (lf 1157560353292206088) (lf 122608365592731) (lf 122608365592731)) (node (lf 57729259986953) (lf 1098968476816916516) (lf 57729259986953) (lf 57729259986953)) (lf 201219084517454) (lf 3342709)) (node (node (lf 19998916654) (lf 1157554860163170378) (lf 19998916654) (lf 19998916654)) (node (lf 936862535504150670) (lf 1099008059235991602) (lf 936862535504150670) (lf 936862535504150670)) (lf 9445854497302812229816) (lf 7822203199355556839452)) (node (node (lf 64325255864357) (lf 1125977980355592204) (lf 64325255864357) (lf 64325255864357)) (lf 14564368585) (lf 3244301) (lf 7600959370658021179432)))) (node (node (node (node (lf 1188989886728962057) (lf 9372080988917983051816) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1107989974287311014) (lf 5503336460) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 138003407790235) (lf 3522845)) (node (node (lf 117659959279768) (lf 9372080998813587701818) (lf 117659959279768) (lf 117659959279768)) (node (lf 17114325167) (lf 9224470993237368012814) (lf 17114325167) (lf 17114325167)) (lf 9445732885817342951584) (lf 3277139)) (node (node (lf 11544101029) (lf 1157559254183215118) (lf 11544101029) (lf 11544101029)) (node (lf 7969930299079227113608) (lf 1062940778772709414) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 8255332435) (lf 3383707)) (node (node (lf 1433647) (lf 639585917232857096) (lf 1433647) (lf 1433647)) (node (lf 50033618231379) (lf 1098987168514850886) (lf 50033618231379) (lf 50033618231379)) (lf 114852675792889672658419804) (lf 9372026939125384740892))) (node (node (node (lf 42334217707533) (lf 8855364991469339918380) (lf 42334217707533) (lf 42334217707533)) (node (lf 1531963) (lf 135247849734156) (lf 1531963) (lf 1531963)) (lf 14832853205) (lf 3457321)) (node (node (lf 3959676955) (lf 9298239990318203011150) (lf 3959676955) (lf 3959676955)) (node (lf 2105533) (lf 1044919782925025306) (lf 2105533) (lf 2105533)) (lf 1621361843598065704) (lf 3514795)) (node (node (lf 31338833174537) (lf 891802894830452772) (lf 31338833174537) (lf 31338833174537)) (node (lf 42336231399437) (lf 107757643006002) (lf 42336231399437) (lf 42336231399437)) (lf 138554908508340) (lf 9371729694952907980816)) (node (node (lf 104465350049934) (lf 8560036922513145774088) (lf 104465350049934) (lf 104465350049934)) (node (lf 134705007206597) (lf 1108013059601662034) (lf 134705007206597) (lf 134705007206597)) (lf 140204578693311) (lf 9371783745845017919518))) (node (node (node (lf 13892722831) (lf 9150512897748741242926) (lf 13892722831) (lf 13892722831)) (node (lf 4094074925) (lf 747675608972312590) (lf 4094074925) (lf 4094074925)) (lf 8523604047) (lf 3359035)) (node (node (lf 10478164998020239958042) (lf 9372081028500401651824) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1630279) (lf 9076897047244492931098) (lf 1630279) (lf 1630279)) (lf 1639378441399271468) (lf 3309935)) (node (node (lf 128105521160357) (lf 141302814277682) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535523139655) (lf 1098989367538040882) (lf 44535523139655) (lf 44535523139655)) (lf 1144050661371592886) (lf 6715326497336932417564)) (node (node (lf 3691421747) (lf 1098953083654389768) (lf 3691421747) (lf 3691421747)) (lf 5973401673) (lf 3318163) (lf 9372080983420424912926))) (node (node (node (lf 417819) (lf 9372080995515052818484) (lf 417819) (lf 417819)) (node (lf 4228341815) (lf 891790797048430606) (lf 4228341815) (lf 4228341815)) (lf 778321) (lf 3342661)) (node (node (lf 8191210140627843104910) (lf 108856349040652) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 99135754527527676485877828) (lf 882795692421578788) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1974385) (lf 3408249)) (node (node (lf 7315267629) (lf 141303082745938) (lf 7315267629) (lf 7315267629)) (node (lf 1712209) (lf 1126034055449444402) (lf 1712209) (lf 1712209)) (lf 69827377979483) (lf 9371729701549977747484)) (node (node (lf 11363716799950966136882) (lf 84667898478604) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 1794139) (lf 3211535) (lf 9371846801737359360040)))) (node (node (node (node (lf 92369178460297) (lf 8043564137036567134252) (lf 92369178460297) (lf 92369178460297)) (node (lf 3825639465) (lf 135247849472012) (lf 3825639465) (lf 3825639465)) (lf 9224371956933029609626) (lf 3490079)) (node (node (lf 1261056277933719577) (lf 9298239987019668127816) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 516145) (lf 738675006787321882) (lf 516145) (lf 516145)) (lf 1908903) (lf 3490133)) (node (node (lf 30239724216359) (lf 84671052791834) (lf 30239724216359) (lf 30239724216359)) (node (lf 50033081294923) (lf 882796791933206566) (lf 50033081294923) (lf 50033081294923)) (lf 68727597867093) (lf 3539327)) (node (node (lf 3154436111) (lf 639585919380340744) (lf 3154436111) (lf 3154436111)) (node (lf 6107619411) (lf 9076897071433748742214) (lf 6107619411) (lf 6107619411)) (lf 139105067245805) (lf 7379454321087469649950))) (node (node (node (lf 1207006484530069517) (lf 9372080991117006307372) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 8254873651) (lf 6051225688587089690638) (lf 8254873651) (lf 8254873651)) (lf 14832804045) (lf 3195179)) (node (node (lf 10671595675) (lf 9298122900026426048596) (lf 10671595675) (lf 10671595675)) (node (lf 2105521) (lf 1125984577425653786) (lf 2105521) (lf 2105521)) (lf 15638012073) (lf 3228003)) (node (node (lf 57728185999369) (lf 91268122558502) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928551661581) (lf 1107993268392067122) (lf 59928551661581) (lf 59928551661581)) (lf 66528440148023) (lf 9298239956233342550032)) (node (node (lf 7583703085) (lf 74772294025224) (lf 7583703085) (lf 7583703085)) (node (lf 1761367) (lf 1126029657402867794) (lf 1761367) (lf 1761367)) (lf 2105473) (lf 8855364983772758523934))) (node (node (node (lf 1187857) (lf 9371900848231422787630) (lf 1187857) (lf 1187857)) (node (lf 8389107741) (lf 891790796242960398) (lf 8389107741) (lf 8389107741)) (lf 14967070927) (lf 3506491)) (node (node (lf 990895282853224602) (lf 141296371073032) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 179226167279687) (lf 747687703600218148) (lf 179226167279687) (lf 179226167279687)) (lf 138554573168812) (lf 3441009)) (node (node (lf 8560081976655523119240) (lf 1157554859760517188) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5302214727) (lf 129749620506674) (lf 5302214727) (lf 5302214727)) (lf 66528440295481) (lf 6715371533333206204444)) (node (node (lf 3959873587) (lf 747675606019325964) (lf 3959873587) (lf 3959873587)) (lf 5973385241) (lf 3482023) (lf 7822203205952626606120))) (node (node (node (lf 14295474329) (lf 9298086854736732602422) (lf 14295474329) (lf 14295474329)) (node (lf 4228309039) (lf 909805195557945358) (lf 4228309039) (lf 4228309039)) (lf 106390194915959185433296928) (lf 3260743)) (node (node (lf 270353) (lf 141303082745868) (lf 270353) (lf 270353)) (node (lf 114912455614661) (lf 909817290185850916) (lf 114912455614661) (lf 114912455614661)) (lf 132507057856721) (lf 3506553)) (node (node (lf 4094009357) (lf 1157559260223012968) (lf 4094009357) (lf 4094009357)) (node (lf 5436448841) (lf 909834882371895364) (lf 5436448841) (lf 5436448841)) (lf 69827243696187) (lf 9371765730346996776988)) (node (node (lf 12685058213) (lf 90163309215756) (lf 12685058213) (lf 12685058213)) (lf 67626341195859) (lf 3440913) (lf 8855364989270316662824)))) (node (node (node (node (lf 900812294652559497) (lf 9371765739143089799212) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12416639157) (lf 108857154650124) (lf 12416639157) (lf 12416639157)) (lf 6241869901) (lf 3227941)) (node (node (lf 1515673) (lf 8855365009061525962828) (lf 1515673) (lf 1515673)) (node (lf 96718788214909369626001440) (lf 7305658335394219212826) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1908841) (lf 3359067)) (node (node (lf 161631833538599) (lf 1157536165243994138) (lf 161631833538599) (lf 161631833538599)) (node (lf 13893214411) (lf 9076707902657212792870) (lf 13893214411) (lf 13893214411)) (lf 13724936103172250681428) (lf 7379454313390888255504)) (node (node (lf 385039) (lf 693629112761401352) (lf 385039) (lf 385039)) (node (lf 1744981) (lf 1107996566927065162) (lf 1744981) (lf 1744981)) (lf 9445872513899808129212) (lf 9297915704756752678942))) (node (node (node (lf 43432789811215) (lf 8043618181331607306286) (lf 43432789811215) (lf 43432789811215)) (node (lf 138001528610971) (lf 9076491716680959082510) (lf 138001528610971) (lf 138001528610971)) (lf 14832738461) (lf 3195187)) (node (node (lf 120409073885339) (lf 9298239994716249522262) (lf 120409073885339) (lf 120409073885339)) (node (lf 46734412161093) (lf 9076689881661633511450) (lf 46734412161093) (lf 46734412161093)) (lf 1941613) (lf 3178857)) (node (node (lf 97318121824421) (lf 1044926379994693665) (lf 97318121824421) (lf 97318121824421)) (node (lf 130305886871749) (lf 1044943972181000242) (lf 130305886871749) (lf 130305886871749)) (lf 13798732086666477846614) (lf 8043492068447412797464)) (node (node (lf 11879702701) (lf 1107960283043086344) (lf 11879702701) (lf 11879702701)) (node (lf 65427317907539) (lf 9224435013918372233320) (lf 65427317907539) (lf 65427317907539)) (lf 1056881) (lf 9298113863140357341214))) (node (node (node (lf 26939175854089) (lf 9371927869829187059758) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685058221) (lf 1062927584633176078) (lf 12685058221) (lf 12685058221)) (lf 17114587351) (lf 3440961)) (node (node (lf 10551960982613844549646) (lf 74775448403976) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 44535120453701) (lf 909817289648783396) (lf 44535120453701) (lf 44535120453701)) (lf 8523751503) (lf 3539313)) (node (node (lf 3959808045) (lf 1157559257941311558) (lf 3959808045) (lf 3959808045)) (node (lf 5302181903) (lf 1062977062656868402) (lf 5302181903) (lf 5302181903)) (lf 113643749955257345633878072) (lf 9371702679952213475356)) (node (node (lf 11289920815357227335731) (lf 78070828613644) (lf 11289920815357227335731) (lf 11289920815357227335731)) (lf 14564384981) (lf 3178761) (lf 7822239234749645635624))) (node (node (node (lf 14228357272) (lf 9371927874227233570870) (lf 14228357272) (lf 14228357272)) (node (lf 8523341871) (lf 1062927584633438222) (lf 8523341871) (lf 8523341871)) (lf 2105567) (lf 3457353)) (node (node (lf 1319057) (lf 1157516373229092878) (lf 1319057) (lf 1319057)) (node (lf 128106595147913) (lf 1107975676206137380) (lf 128106595147913) (lf 128106595147913)) (lf 1153054011328954544) (lf 3309947)) (node (node (lf 130304007577765) (lf 1157562559563251828) (lf 130304007577765) (lf 130304007577765)) (node (lf 7583965201) (lf 1107993268392181828) (lf 7583965201) (lf 7583965201)) (lf 140204578660539) (lf 7896134290838605381660)) (node (node (lf 1098981675520925860) (lf 91262820859916) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 67626072694859) (lf 3424537) (lf 8855392010868080934952))))) (node (node (node (node (node (lf 40134926016521) (lf 9371909852132142661672) (lf 40134926016521) (lf 40134926016521)) (node (lf 11437512784544570728486) (lf 107756703334412) (lf 11437512784544570728486) (lf 11437512784544570728486)) (lf 138003542139035) (lf 3440925)) (node (node (lf 14429905049) (lf 9371927876426256826426) (lf 14429905049) (lf 14429905049)) (node (lf 17114325179) (lf 9076842997451894620174) (lf 17114325179) (lf 17114325179)) (lf 2105561) (lf 3244363)) (node (node (lf 160532187676709) (lf 141296774299662) (lf 160532187676709) (lf 160532187676709)) (node (lf 128106595131529) (lf 909818389160411174) (lf 128106595131529) (lf 128106595131529)) (lf 8255365235) (lf 3473789)) (node (node (lf 129754989985965) (lf 1062924286097981448) (lf 129754989985965) (lf 129754989985965)) (node (lf 16174948553) (lf 9076707920249398837318) (lf 16174948553) (lf 16174948553)) (lf 139654822838458) (lf 8855401011470265925660))) (node (node (node (lf 13557252238) (lf 7600977387255553949740) (lf 13557252238) (lf 13557252238)) (node (lf 12416524441) (lf 127550328815628) (lf 12416524441) (lf 12416524441)) (lf 6241820701) (lf 3227943)) (node (node (lf 50029859676187) (lf 9372081008709192351820) (lf 50029859676187) (lf 50029859676187)) (node (lf 2105535) (lf 891797393312727066) (lf 2105535) (lf 2105535)) (lf 1621361844068098120) (lf 3440993)) (node (node (lf 22542605918217) (lf 882795691481792545) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162635) (lf 1125991174495682598) (lf 59928820162635) (lf 59928820162635)) (lf 138555110105300) (lf 7600842263873569800208)) (node (node (lf 96768768655502) (lf 747672308289945608) (lf 96768768655502) (lf 96768768655502)) (node (lf 134704738771141) (lf 9076897073632771997770) (lf 134704738771141) (lf 134704738771141)) (lf 115457138711704186634616894) (lf 7379517371482252951582))) (node (node (node (lf 1216014783430656015) (lf 9371864819434403758126) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 4094124085) (lf 8560027918612425900046) (lf 4094124085) (lf 4094124085)) (lf 6376054863) (lf 3359031)) (node (node (lf 981886983952629915) (lf 9372063002007264231514) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 13691846853) (lf 1107970178647998490) (lf 13691846853) (lf 13691846853)) (lf 1639378441600868428) (lf 3211631)) (node (node (lf 97318121808009) (lf 5503336481) (lf 97318121808009) (lf 97318121808009)) (node (lf 1062970472298815690) (lf 111056177938482) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 16712130775) (lf 9372026936926361485336)) (node (node (lf 16174686377) (lf 909801897023062024) (lf 16174686377) (lf 16174686377)) (lf 16577650887) (lf 3187075) (lf 9298239963929923944478))) (node (node (node (lf 936845490254913678) (lf 9371864822732938641460) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 16980091037) (lf 882783597793673230) (lf 16980091037) (lf 16980091037)) (lf 9371950412022486253726) (lf 3195205)) (node (node (lf 12819095695) (lf 141296773742604) (lf 12819095695) (lf 12819095695)) (node (lf 57729796874309) (lf 1107975676205875236) (lf 57729796874309) (lf 57729796874309)) (lf 201219084517422) (lf 3211639)) (node (node (lf 1417261) (lf 1157559258209747018) (lf 1417261) (lf 1417261)) (node (lf 999913480378728590) (lf 1108015258624950322) (lf 999913480378728590) (lf 999913480378728590)) (lf 9445854497302006923448) (lf 7895990175650529263644)) (node (node (lf 64325524299813) (lf 747682203089190924) (lf 64325524299813) (lf 64325524299813)) (lf 16711885013) (lf 3293453) (lf 7896107275837910876200)))) (node (node (node (node (lf 110511187435657) (lf 6862972516317008347180) (lf 110511187435657) (lf 110511187435657)) (node (lf 3825655849) (lf 127550328553484) (lf 3825655849) (lf 3825655849)) (lf 1126021967399051466) (lf 3359007)) (node (node (lf 14362787992) (lf 9371864833728054919240) (lf 14362787992) (lf 14362787992)) (node (lf 17114325151) (lf 6125057707475405668378) (lf 17114325151) (lf 17114325151)) (lf 2900082) (lf 3293523)) (node (node (lf 12080971941) (lf 1157560353694859278) (lf 12080971941) (lf 12080971941)) (node (lf 8560262142083443769480) (lf 1098969576328544294) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 8255332403) (lf 3408255)) (node (node (lf 3288719375) (lf 7231763262812585050120) (lf 3288719375) (lf 3288719375)) (node (lf 6107603027) (lf 1107994367903809606) (lf 6107603027) (lf 6107603027)) (lf 114852675792889672658288700) (lf 9372062967922403770396))) (node (node (node (lf 42334217805837) (lf 9371873825534146887724) (lf 42334217805837) (lf 42334217805837)) (node (lf 4094124083) (lf 137447141425164) (lf 4094124083) (lf 4094124083)) (lf 14832853197) (lf 3506473)) (node (node (lf 6107160603) (lf 9372026966613175435342) (lf 6107160603) (lf 6107160603)) (node (lf 1515697) (lf 1062934181702942746) (lf 1515697) (lf 1515697)) (lf 16712081641) (lf 3539297)) (node (node (lf 57727112241161) (lf 1044925280483049505) (lf 57727112241161) (lf 57727112241161)) (node (lf 59929625469003) (lf 1044942872669356082) (lf 59929625469003) (lf 59929625469003)) (lf 1135043461982617780) (lf 9371765723749927010320)) (node (node (lf 1450033) (lf 882780298319118344) (lf 1450033) (lf 1450033)) (node (lf 14832804037) (lf 1126027458379579474) (lf 14832804037) (lf 14832804037)) (lf 1153061709118619870) (lf 7896107270340352737310))) (node (node (node (lf 11745353871) (lf 9298086850338686091310) (lf 11745353871) (lf 11745353871)) (node (lf 4094074909) (lf 8560036925811680657422) (lf 4094074909) (lf 4094074909)) (lf 6375989279) (lf 3391803)) (node (node (lf 85837127663781805736280076) (lf 9372081032898448162936) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 47834058006599) (lf 747687701452734500) (lf 47834058006599) (lf 47834058006599)) (lf 132507057627309) (lf 3342703)) (node (node (lf 128104447385737) (lf 141303082745906) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436465227) (lf 1107996566926999602) (lf 5436465227) (lf 5436465227)) (lf 2039929) (lf 7822131141761518780444)) (node (node (lf 63225610018867) (lf 1107960283043348488) (lf 63225610018867) (lf 63225610018867)) (lf 8120901719) (lf 3350935) (lf 7822194198753371848744))) (node (node (node (lf 679963) (lf 9371846809433940754486) (lf 679963) (lf 679963)) (node (lf 4228341807) (lf 8560181040999756775438) (lf 4228341807) (lf 4228341807)) (lf 761945) (lf 3162439)) (node (node (lf 270367) (lf 141300800765964) (lf 270367) (lf 270367)) (node (lf 99135164195684672269221896) (lf 8560172045895129923620) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7584194665) (lf 3424633)) (node (node (lf 4094009381) (lf 141303619682386) (lf 4094009381) (lf 4094009381)) (node (lf 5436465229) (lf 1126035154961088562) (lf 5436465229) (lf 5436465229)) (lf 69827377979451) (lf 7600878299267658596380)) (node (node (lf 11363716799950966136868) (lf 1044919782924828684) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 51133398278219) (lf 3244303) (lf 9371864816135868874792)))) (node (node (node (node (lf 109961364504713) (lf 8855220876281263800364) (lf 109961364504713) (lf 109961364504713)) (node (lf 8120639541) (lf 137447141163020) (lf 8120639541) (lf 8120639541)) (lf 1126020867820175514) (lf 3522847)) (node (node (lf 10330573028833030774792) (lf 9372026963314640552008) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 499745) (lf 8560027925209495666714) (lf 499745) (lf 499745)) (lf 2023623) (lf 3539285)) (node (node (lf 1324087980348211239) (lf 141297579343898) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 181424653697099) (lf 7453376409769309945894) (lf 181424653697099) (lf 181424653697099)) (lf 68727597867061) (lf 7600761199080276983824)) (node (node (lf 385063) (lf 8559928836122088685576) (lf 385063) (lf 385063)) (node (lf 7718232147) (lf 1044946171204354122) (lf 7718232147) (lf 7718232147)) (lf 139105067245757) (lf 7600815249972386922526))) (node (node (node (lf 1207006484530167821) (lf 7822239238048180518958) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 8254873627) (lf 693632411296284686) (lf 8254873627) (lf 8254873627)) (lf 16980353237) (lf 3244331)) (node (node (lf 102815008792731) (lf 9298239993616737894484) (lf 102815008792731) (lf 102815008792731)) (node (lf 2105505) (lf 7305793443383040573466) (lf 2105505) (lf 2105505)) (lf 132506789159081) (lf 3260771)) (node (node (lf 89462576903014139050622984) (lf 1157536166049300518) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 114912724082885) (lf 1126007667169984562) (lf 114912724082885) (lf 114912724082885)) (lf 69826975260727) (lf 9372026932528314974224)) (node (node (lf 3288670225) (lf 1044909887320375304) (lf 3288670225) (lf 3288670225)) (node (lf 65426915254355) (lf 1108019656671526994) (lf 65426915254355) (lf 65426915254355)) (lf 1056895) (lf 9298086841542593069086))) (node (node (node (lf 9346855575561) (lf 9298122879135705120814) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685107381) (lf 909805195020877838) (lf 12685107381) (lf 12685107381)) (lf 17114587355) (lf 3350935)) (node (node (lf 1302559) (lf 1157509775756574728) (lf 1302559) (lf 1302559)) (node (lf 179226167328839) (lf 9076545771971115532324) (lf 179226167328839) (lf 179226167328839)) (lf 131957301805228) (lf 3457393)) (node (node (lf 8560118005452542083208) (lf 1157559257807093828) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 43435743043599) (lf 134148203888690) (lf 43435743043599) (lf 43435743043599)) (lf 66528306077785) (lf 7600815248872875294748)) (node (node (lf 63225878470707) (lf 78068681129996) (lf 63225878470707) (lf 63225878470707)) (lf 8120901705) (lf 3514795) (lf 9297942731852075089960))) (node (node (node (lf 14295670937) (lf 9371873831031705026614) (lf 14295670937) (lf 14295670937)) (node (lf 4228309023) (lf 8560199055398266290190) (lf 4228309023) (lf 4228309023)) (lf 1827037) (lf 3293511)) (node (node (lf 1319071) (lf 141303619682316) (lf 1319071) (lf 1319071)) (node (lf 119310502125765) (lf 1044925280483426340) (lf 119310502125765) (lf 119310502125765)) (lf 132507057856689) (lf 3187075)) (node (node (lf 7315365933) (lf 1157559260491448428) (lf 7315365933) (lf 7315365933)) (node (lf 7583965261) (lf 1044942872669470788) (lf 7583965261) (lf 7583965261)) (lf 69827243499579) (lf 8043618171436002656284)) (node (node (lf 134702859460773) (lf 891802890870751244) (lf 134702859460773) (lf 134702859460773)) (lf 67626341195851) (lf 3457297) (lf 9298086847040151207976)))) (node (node (node (node (lf 900812294652559497) (lf 7600896322462261133356) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12416639145) (lf 1044943972181000204) (lf 12416639145) (lf 12416639145)) (lf 8389369947) (lf 3309861)) (node (node (lf 1777817) (lf 9298086866831360507980) (lf 1777817) (lf 1777817)) (node (lf 1564861) (lf 747682206042079258) (lf 1564861) (lf 1564861)) (lf 66528037642313) (lf 3539291)) (node (node (lf 12282306727) (lf 141297579606042) (lf 12282306727) (lf 12282306727)) (node (lf 14698520779) (lf 1044926379995054118) (lf 14698520779) (lf 14698520779)) (lf 13724936103172250681396) (lf 7600815242275805528080)) (node (node (lf 3154436111) (lf 693629114908885000) (lf 3154436111) (lf 3154436111)) (node (lf 64327135158341) (lf 1126010965704982602) (lf 64327135158341) (lf 64327135158341)) (lf 9445872510601273245884) (lf 6420241643651337650206))) (node (node (node (lf 43433863553039) (lf 8855274920576303972398) (lf 43433863553039) (lf 43433863553039)) (node (lf 104466222637210) (lf 6125057700878335901710) (lf 104466222637210) (lf 104466222637210)) (lf 1826911) (lf 3326259)) (node (node (lf 12550660251) (lf 9372026971011221946454) (lf 12550660251) (lf 12550660251)) (node (lf 178125984563269) (lf 909811792627712026) (lf 178125984563269) (lf 178125984563269)) (lf 68727060930637) (lf 3211625)) (node (node (lf 101716168335525) (lf 1157552658723962918) (lf 101716168335525) (lf 101716168335525)) (node (lf 130306960629963) (lf 1062958370958917682) (lf 130306960629963) (lf 130306960629963)) (lf 13798732086666477846582) (lf 8855193843688383250456)) (node (node (lf 11879686313) (lf 1125974681821003784) (lf 11879686313) (lf 11879686313)) (lf 65426781003847) (lf 2105599) (lf 8855401012569777553438))) (node (node (node (lf 44531361898505) (lf 9298239972726016966702) (lf 44531361898505) (lf 44531361898505)) (node (lf 12685058205) (lf 1098956382189010958) (lf 12685058205) (lf 12685058205)) (lf 14967038111) (lf 3506497)) (node (node (lf 10671579279) (lf 1157552656710696968) (lf 10671579279) (lf 10671579279)) (node (lf 48933166964805) (lf 90165456814116) (lf 48933166964805) (lf 48933166964805)) (lf 8523751471) (lf 3178869)) (node (node (lf 163831125229612) (lf 1157562556476244038) (lf 163831125229612) (lf 163831125229612)) (node (lf 122609439695047) (lf 1099005860212703282) (lf 122609439695047) (lf 122609439695047)) (lf 136905775554793) (lf 9371720694350722990108)) (node (node (lf 1482805) (lf 1044913185854963724) (lf 1482805) (lf 1482805)) (lf 14564384969) (lf 3211529) (lf 8855256902879259574312))) (node (node (node (lf 14228553880) (lf 9372026953419035902006) (lf 14228553880) (lf 14228553880)) (node (lf 8523341855) (lf 1098956382189273102) (lf 8523341855) (lf 8523341855)) (lf 1826977) (lf 3490121)) (node (node (lf 1351717) (lf 141296774037518) (lf 1351717) (lf 1351717)) (node (lf 128107132035269) (lf 1125990074984054820) (lf 128107132035269) (lf 128107132035269)) (lf 7986913395) (lf 3375485)) (node (node (lf 130304812884133) (lf 639585914816921608) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027448525) (lf 1126007667170099268) (lf 14027448525) (lf 14027448525)) (lf 139654890217690) (lf 8855364982673246896156)) (node (node (lf 1499191) (lf 882796790993436684) (lf 1499191) (lf 1499191)) (lf 50033349713947) (lf 3473689) (lf 9298113868637915480104))))) (node (node (node (node (node (lf 40134926082057) (lf 9298239969427482083368) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819292327) (lf 108856349179916) (lf 12819292327) (lf 12819292327)) (lf 138003676356811) (lf 3473693)) (node (node (lf 12215107736) (lf 9372026955618059157562) (lf 12215107736) (lf 12215107736)) (node (lf 12819292319) (lf 9224416950041839468558) (lf 12819292319) (lf 12819292319)) (lf 1777825) (lf 3293515)) (node (node (lf 1315079681447624741) (lf 1157552657113350158) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 128107668906121) (lf 91264968441894) (lf 128107668906121) (lf 128107668906121)) (lf 7986896979) (lf 3506557)) (node (node (lf 129754989961380) (lf 1125974681820692488) (lf 129754989961380) (lf 129754989961380)) (node (lf 14027399313) (lf 1044943972181098566) (lf 14027399313) (lf 14027399313)) (lf 2072701) (lf 9298122869240100470812))) (node (node (node (lf 24740957921293) (lf 8855355984270085161004) (lf 24740957921293) (lf 24740957921293)) (node (lf 16711622825) (lf 129749620506636) (lf 16711622825) (lf 16711622825)) (lf 8389369933) (lf 3309863)) (node (node (lf 3959660571) (lf 9298122896727891165262) (lf 3959660571) (lf 3959660571)) (node (lf 1548473) (lf 909811792090644506) (lf 1548473) (lf 1548473)) (lf 1621361844068098088) (lf 3473761)) (node (node (lf 57727112241189) (lf 882795695575695396) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388921869) (lf 891820483057057842) (lf 44535388921869) (lf 44535388921869)) (lf 138555110105268) (lf 8855220860888101011472)) (node (node (lf 104465417232526) (lf 7305658325498614562824) (lf 104465417232526) (lf 104465417232526)) (node (lf 14564368581) (lf 1062977062656868434) (lf 14564368581) (lf 14564368581)) (lf 140204578889951) (lf 7600878300367170224158))) (node (node (node (lf 1216014783430770703) (lf 8043708253324154880046) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 4094124077) (lf 747675606824828942) (lf 4094124077) (lf 4094124077)) (lf 8523604055) (lf 3424567)) (node (node (lf 1286173) (lf 9372081016405773746266) (lf 1286173) (lf 1286173)) (node (lf 14228717765) (lf 1125984577425915930) (lf 14228717765) (lf 14228717765)) (lf 1639378441600868396) (lf 3244399)) (node (node (lf 128104984289445) (lf 8657715250) (lf 128104984289445) (lf 128104984289445)) (node (lf 1062970472298815684) (lf 1044946171204288562) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 16712130743) (lf 9372062965723380514840)) (node (node (lf 16174686353) (lf 1044909887320637448) (lf 16174686353) (lf 16174686353)) (lf 1108007568621101254) (lf 3219847) (lf 9372026940224896368670))) (node (node (node (lf 7674638256168252850312) (lf 9372026952319524274228) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 9298010295745849426076) (lf 8560172033800502018062) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 778333) (lf 3227973)) (node (node (lf 14966579343) (lf 3355713548) (lf 14966579343) (lf 14966579343)) (node (lf 57730333745221) (lf 1125990074983792676) (lf 57730333745221) (lf 57730333745221)) (lf 201218144714798) (lf 3252619)) (node (node (lf 3288703013) (lf 1157560357721391178) (lf 3288703013) (lf 3288703013)) (node (lf 999913480378695822) (lf 1126029657402867762) (lf 999913480378695822) (lf 999913480378695822)) (lf 9445854496202495295672) (lf 8855220867485170778140)) (node (node (lf 11363464596172608782372) (lf 84665750994956) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 16711885001) (lf 3326221) (lf 8855337967672552390696)))) (node (node (node (node (lf 110512261177481) (lf 7527055302971760164908) (lf 110512261177481) (lf 110512261177481)) (node (lf 3825655833) (lf 129749620244492) (lf 3825655833) (lf 3825655833)) (lf 999920078253801626) (lf 3408159)) (node (node (lf 14362787998) (lf 9298086864632337252424) (lf 14362787998) (lf 14362787998)) (node (lf 9371806279240076607646) (lf 738675004639838234) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 2023657) (lf 3391829)) (node (node (lf 12081004709) (lf 1157562552718147598) (lf 12081004709) (lf 12081004709)) (node (lf 8560262142083443753096) (lf 1107976775717503014) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7718199347) (lf 3441023)) (node (node (lf 401455) (lf 7305550239107557474312) (lf 401455) (lf 401455)) (node (lf 7718215763) (lf 1126008766681727046) (lf 7718215763) (lf 7718215763)) (lf 114852675792889672121417788) (lf 9372080982320913285148))) (node (node (node (lf 1206988891270283277) (lf 9298140892434703007788) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 4228341811) (lf 1062977062656868364) (lf 4228341811) (lf 4228341811)) (lf 16980353243) (lf 3522857)) (node (node (lf 50031738740763) (lf 9372062995410194464846) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515681) (lf 1098962979258777626) (lf 1515681) (lf 1515681)) (lf 16175145161) (lf 3162467)) (node (node (lf 31338833158153) (lf 1157552658589745188) (lf 31338833158153) (lf 31338833158153)) (node (lf 51132458688525) (lf 1062957271447273522) (lf 51132458688525) (lf 51132458688525)) (lf 2023543) (lf 9371864802941729341456)) (node (node (lf 7583703087) (lf 891787497708077064) (lf 7583703087) (lf 7583703087)) (node (lf 16443416773) (lf 1099008059235991634) (lf 16443416773) (lf 16443416773)) (lf 9445881521099733975230) (lf 9298059819944828796958))) (node (node (node (lf 13892837519) (lf 9371873826633658515502) (lf 13892837519) (lf 13892837519)) (node (lf 8389107765) (lf 9076545759876487626766) (lf 8389107765) (lf 8389107765)) (lf 8523603999) (lf 3440955)) (node (node (lf 10478164998020239958028) (lf 141302814277665) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1468220762757857351) (lf 7231871364596804927524) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 139104127393965) (lf 3375473)) (node (node (lf 6789194545579406164104) (lf 141304022384690) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 44535523106831) (lf 1126010965704917042) (lf 44535523106831) (lf 44535523106831)) (lf 66528440393833) (lf 7895918118056491204636)) (node (node (lf 3959857203) (lf 1125974681821265928) (lf 3959857203) (lf 3959857203)) (lf 5973385289) (lf 3416479) (lf 6715398561528040243240))) (node (node (node (lf 679987) (lf 9371864823832450269238) (lf 679987) (lf 679987)) (node (lf 4228341791) (lf 8707754993589701623822) (lf 4228341791) (lf 4228341791)) (lf 729169) (lf 3211591)) (node (node (lf 270365) (lf 5503197196) (lf 270365) (lf 270365)) (node (lf 99135754527527676485877768) (lf 891802891676336164) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7584194641) (lf 3449251)) (node (node (lf 3020201997) (lf 135248588226642) (lf 3020201997) (lf 3020201997)) (node (lf 5436465225) (lf 7453376426261984362564) (lf 5436465225) (lf 5436465225)) (lf 68727731871803) (lf 7822239228152575868956)) (node (node (lf 12416622757) (lf 1062934181702746124) (lf 12416622757) (lf 12416622757)) (lf 67626206978123) (lf 3293455) (lf 7822347321140702724136)))) (node (node (node (node (lf 109962438246537) (lf 9297942734051098345516) (lf 109962438246537) (lf 109962438246537)) (node (lf 8120639529) (lf 107757643005964) (lf 8120639529) (lf 8120639529)) (lf 1126021967331803290) (lf 3178789)) (node (node (lf 10330573028833030774792) (lf 9372062992111659581512) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1056829) (lf 747682203894595610) (lf 1056829) (lf 1056829)) (lf 2023591) (lf 3359063)) (node (node (lf 161631296618535) (lf 1157532866709061658) (lf 161631296618535) (lf 161631296618535)) (node (lf 181425459003467) (lf 891803991187963942) (lf 181425459003467) (lf 181425459003467)) (lf 66528305913909) (lf 9371648630159615164432)) (node (node (lf 4228243471) (lf 9076437670186895654920) (lf 4228243471) (lf 4228243471)) (node (lf 7718264915) (lf 1062960569982271562) (lf 7718264915) (lf 7718264915)) (lf 139105067180221) (lf 7895963155152276619294))) (node (node (node (lf 1171471) (lf 9297978763947629002798) (lf 1171471) (lf 1171471)) (node (lf 94905178124558541550665754) (lf 693632413443768334) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14832803997) (lf 3309867)) (node (node (lf 12550643867) (lf 9372026969911710318676) (lf 12550643867) (lf 12550643867)) (node (lf 9445588753034933305504) (lf 882790194863439898) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 136904835670185) (lf 3309923)) (node (node (lf 89464347826477860678582280) (lf 91264968343585) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 130306155323595) (lf 909835981346619442) (lf 130306155323595) (lf 130306155323595)) (lf 65428660084791) (lf 9372062961325334003728)) (node (node (lf 7583703081) (lf 1062924286098292744) (lf 7583703081) (lf 7583703081)) (node (lf 65426915254343) (lf 1126034055449444434) (lf 65426915254343) (lf 65426915254343)) (lf 1056893) (lf 9371873817837565493278))) (node (node (node (lf 26939175854093) (lf 9371909855430677545006) (lf 26939175854093) (lf 26939175854093)) (node (lf 12685107373) (lf 78070828908558) (lf 12685107373) (lf 12685107373)) (lf 14967070879) (lf 3375425)) (node (node (lf 10551960966121102983182) (lf 747672307484598280) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 117661570236615) (lf 882795691481907236) (lf 117661570236615) (lf 117661570236615)) (lf 138554371571884) (lf 3482023)) (node (node (lf 8560118009301034123400) (lf 1157536168196784198) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 6375989323) (lf 135247849734194) (lf 6375989323) (lf 6375989323)) (lf 66528306077753) (lf 7822176177757792567324)) (node (node (lf 7717969971) (lf 891790796242665484) (lf 7717969971) (lf 7717969971)) (lf 5973286937) (lf 3547567) (lf 9371729708147047514152))) (node (node (node (lf 14295670941) (lf 9298113876334496874550) (lf 14295670941) (lf 14295670941)) (node (lf 8523341879) (lf 9076707889463073259534) (lf 8523341879) (lf 8523341879)) (lf 1827033) (lf 3342663)) (node (node (lf 1319069) (lf 141304022384652) (lf 1319069) (lf 1319069)) (node (lf 128106595147973) (lf 1062939679261343780) (lf 128106595147973) (lf 128106595147973)) (lf 1153054011597586640) (lf 3219847)) (node (node (lf 7315234829) (lf 1157562559026380908) (lf 7315234829) (lf 7315234829)) (node (lf 7583965257) (lf 1062957271447388228) (lf 7583965257) (lf 7583965257)) (lf 67627683373115) (lf 9371783744745506291740)) (node (node (lf 16443220149) (lf 90165456699404) (lf 16443220149) (lf 16443220149)) (lf 52232909840411) (lf 3522833) (lf 9371873823335123632168)))) (node (node (node (node (lf 1269903) (lf 8043618180232095678508) (lf 1269903) (lf 1269903)) (node (lf 12416622761) (lf 1126008766681628684) (lf 12416622761) (lf 12416622761)) (lf 6241869853) (lf 3326245)) (node (node (lf 1269787) (lf 9371900864724097204300) (lf 1269787) (lf 1269787)) (node (lf 1564857) (lf 8560036932408750424090) (lf 1564857) (lf 1564857)) (lf 66528037642281) (lf 3318163)) (node (node (lf 100067236446375) (lf 1157552657918656538) (lf 100067236446375) (lf 100067236446375)) (node (lf 14698537163) (lf 1062940778772971558) (lf 14698537163) (lf 14698537163)) (lf 13724918087124272185396) (lf 8855193839290336739344)) (node (node (lf 97318524477583) (lf 738665109035188232) (lf 97318524477583) (lf 97318524477583)) (node (lf 12544200349672429731908) (lf 8707908148962381332554) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 2089087) (lf 7600842271570151194654))) (node (node (node (lf 43433863667727) (lf 9297996778346138517550) (lf 43433863667727) (lf 43433863667727)) (node (lf 1126004373065261210) (lf 738668407570071566) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 6376087639) (lf 3391797)) (node (node (lf 14698143899) (lf 9372062999808240975958) (lf 14698143899) (lf 14698143899)) (node (lf 178126521434181) (lf 1044919782925287450) (lf 178126521434181) (lf 178126521434181)) (lf 68727060930605) (lf 3228009)) (node (node (lf 92919941079177) (lf 1157559255793827878) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306155323589) (lf 1098987168514752562) (lf 130306155323589) (lf 130306155323589)) (lf 13798705064518622036022) (lf 9297915701458217795608)) (node (node (lf 11879686289) (lf 7453367386077380771848) (lf 11879686289) (lf 11879686289)) (lf 12618104422856315822150) (lf 2105597) (lf 9298122870339612098590))) (node (node (node (lf 82209907429036952849072136) (lf 9372026949020989390894) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16980091061) (lf 1107963581577969678) (lf 16980091061) (lf 16980091061)) (lf 17114587343) (lf 3522881)) (node (node (lf 12819095707) (lf 1157554855733985288) (lf 12819095707) (lf 12819095707)) (node (lf 57729259987013) (lf 1044925280483164196) (lf 57729259987013) (lf 57729259987013)) (lf 7583948847) (lf 3195253)) (node (node (lf 19998818348) (lf 141300800831562) (lf 19998818348) (lf 19998818348)) (node (lf 999913480378728646) (lf 1108013059601662002) (lf 999913480378728646) (lf 999913480378728646)) (lf 136905775554777) (lf 6862972507520915324956)) (node (node (lf 33538661834789) (lf 1062927584632881164) (lf 33538661834789) (lf 33538661834789)) (lf 16711885015) (lf 3293449) (lf 9297978760649094119464))) (node (node (node (lf 14228553884) (lf 9372062982216054931510) (lf 14228553884) (lf 14228553884)) (node (lf 12819325111) (lf 1107963581578231822) (lf 12819325111) (lf 12819325111)) (lf 1810649) (lf 3539273)) (node (node (lf 29140078370853) (lf 1157532865903755278) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912455598217) (lf 9076897052742051069988) (lf 114912455598217) (lf 114912455598217)) (lf 8255348851) (lf 3391869)) (node (node (lf 103365905588388) (lf 74770146230280) (lf 103365905588388) (lf 103365905588388)) (node (lf 14027432137) (lf 909835981883523142) (lf 14027432137) (lf 14027432137)) (lf 139654890217658) (lf 9298086840443081441308)) (node (node (lf 65424767508519) (lf 891803990382395404) (lf 65424767508519) (lf 65424767508519)) (lf 67626072694811) (lf 3490073) (lf 9371900844932887904296))))))
set_option maxRecDepth 524288 in
private def p21323 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdd400084bf10360acc1588159021214b4276897286eb11b42de85c110fe170c43e85bf1102122424282b305620dd424d849f0fc21bb446f830f02b212fc25e881b10de042416188630a5a145447046ed8b7a170c43e85c110fe0dd424f87e1001e1cb4376886f0b7a170c43e85bf110212f423682b3055623cc015818510351bb62de85c310fa170443f8375093e1f84007872d08da122424082b505560d1c1a282c30dda312c40d80270ee6256601180d28ddb16fc2de88810b8221fc43c851308da170c43e82b3055623cc47a84bf0a5a1bcc40d45ff8be617442fd809486eb11b42de85c310fa16fc440848909020dd425e886f11a21bb42ff834691a316f42e1887d0b7e220425f881b08da170443f82b30556085c10a87e110c61bce08481888ddb16f42e0887f10f216fc44085130dda149447046ed8b7a170443f887907a216fc44085130b66156c37885d30c56170c43e8375097a21bc25f881b08da122424082b305561bcc1a38189060a03f44b981390a5a04243f0437588da16f42e0887f0b8621f42df88810b66237c4b883050de60dd436985d10dda257c46888790a260f442ad48d18b7a170443f846d11be257c4b882fb060a254c4ac82d9073623441e68c5b85a6315615f8c2d97ba19b24afc21704321f84008874091a311b446f8971060a16f42e1887d0de60dd436985d10dda17ec46885c110fe16fc44085b30ab61454431809518a90dd623685bd0b8621f42d98489090213c41ba887b868e21ba379c1b703721f84007872c8bff11b42de85c310fa16fc44082c310de12f446f830512e111b661684bb0b7a170443f85c310fa16fc44085b3090a120426885ff08da11bc1e883d507b221e4436874105860ec428880730ee6094c2c886ff0132173c62986d10e5a06e427845ff8b8616fc26884bb0b7a170443f88810b661214240847b0bfe1444289851510f2218c1d8807500ee0cec3a0877301e210a412986f30b9e180c37f80cb0b1e027c207887b07fe10044af46f38b7a170443f821901e217e404945ff985a12ec2de85c110fe170c43e85bf110216cc24482b5056617fc3b9842904a6316c2c88299042e086437f87e10e82173c36884f106ee0dec436872d002201a22ffc5c3185a12ec2de85c110fe21f42d98c5d0ab61bac37686f30b9e17442ea86ff0da617fc62f874101e2025c0008c530e5a31860dc837b09e1317e2df85bd110216cc039807110f2218c211824f0b21317610c82150e8201c44314c5b84a610a42ad85910dd6316638086fe98af2f2c0b04c5580ea1d02629c489056a0acc0344c5198220462627c69f0cd1312e2de85c110fe170c43e849d10da127c3f08011186601f2616cc4b0b7a170c43e85c110fe1274436849f0fc212ec2df88810b660ac426984d1185a218c28a824f189e0ae4161887907a2108c2c887030ba21a441d14c4f8b7a170443f85c310fa1274436849f0fc2126c244848509020ec4187801100f9312e2de85c310fa170443f849d10da127c3f0849b0b7e122424284d318960c242e085bf05660ac42938499189b04240a84c4b8b8616fc26885bd10fa170443f849d10da0b0c2924c49815215bc491496b857a198e24686630dea1aba498c8f302de24c24aec35312b925364b5806f12992fbe1958bee8bb71bd42ed44318b7a117c24540b9886202e406940bd850602f40754c4186fe3102623c2a508f603aa622c4730b4a1c243504c438c7e07b2620c2c3061530fe215842d05912f262468bc902bd30f627684e6987704240ac47cf8bae1ab213dc7e104f61f3a1c5c419087e0e2a61cc0f70876034a1c5c3c9071611cc1cf86a30e021a3a354c5d50d5211ca384c70b0e1130de1e883a2986b12dc2b34c33837a096c084817e9863033c0f68605185f1bbc3204c2d8212096c0fd4c2b85860c3a614c4390b39309e13f823c984b07bc611c13d021917ae2f586f70d051bee34f86fa8c47123431181169843011c2f68670983f011c31285ed8dce17b2325c70b0c9530762db85bb098d1a5e3858696983718c4360c6f50d812fae5f5831690bf07e408748458b8616fc2de886110be12f44224c1989120ad41598064982f301c16846758d3e19d231ac3b3011d17262e48634982b064c0b14c13820630465fb86208c73026403d45cd8b9a18e2335c639057a17343354c0f86322fac0b14c0d97c60b42314c5cd0c51302e37b85ea98130d545f84c078cea1a7c3134bf197e21232342c6e70d09187e2e6861e980b08f42bf4c03820a2ef65fb863092932ef44a4806d12291a3634f868c8d171b243454c01832a057a5ffc48d0c47188c37b86b097fb0cec2684bbd80de2ef25fdc19d02352fe616f82d08c772f0c31d4bf78dea185a5fac6f50bc1172e2e5831697e72f1c3424bf18d6e2f665f48318902f170c2df8bd9102d2fbe18b8bed97be0af25f5c63717d31a7c34345cb8d0e12342e586b68b8f06542e38bc097cf0d4c5f2c31905aa2f8e5ea868297c30c5c1608bdf8d022f7637a866297b7048408b4bd98b8616fc26084c310b9205e40b84bd1029171e31985c70c46045a5ebc6b117ab1bdc33746358c6a05825e9c48d1792058a5e8c6e70c692f3e2e486b38d6612325e6cbc1179712345e4c635178f1b9c3594bc58c662f0e37b8622978306540b14bbf86a60c625dec06b1239) (ReplayFast.packedGroup 6 0x2fc3c6809904a10e2e011834286c3174c2fa4251868617042de848509120c2c44b802304a2245c48c82e111a90a562eb869c84a3027c2e085bd056a0c7401088c5188e02943e440bf8912120415a82ab12b20d0a025c39b0b8216f424482b505660b1c128804b01e203cc3a38737001a01a2025c5c10b7a09441cd82c7009611a423783c907a622fc3a38295013e16f42e085c3119216cc2448485056a0acc04c8085010601a418681810f921cdc24d8275017d0a562de82510b82012c1e488bf07a61d1c237846907360b1c376833b090211ec15a82ab01a61e3420785c10b7a23142de85c10b8623242d98489090a0ad41598099010a020c034830d03021f2439b849b04ea029405fc1b909e2036405ac6cf009f1c2c306404b8b8216f412885c311921bb419d82b9084616cc244847b052a02d4027804b08e5013e37682b90676094424082b5055611ac02780d30715013e2e085bd091211ec02788c5017e1f24226835f115d013e2e085bd091211ec2208443115e1f240278360871717042de848108f60e2c20788c487170e6c2e085bd0b660e2c22188bf0f92020c03d404b86e20dec457873700960d8205ac4230b8216f42d9848108f61a8435186a50bb2173c2e8860d0c061a3c37f85fb07460e7c2c785190ad221a420688c50ade0ffc1fd83f31112032c48d878d016a01c43e4874701b20a4404942958b8216f4155825304921e3444480b7187109461cd86ed06760ae419184230b8216fc2d9851307a20e8c34786910b9e174435187030b220a5412982510a4a16cc4ad896511ea219418a86810b8a178401a486586960d44239481b8c2e1714357c6af09191b9637b86e48da70264046437583d21b4c1ba894d0fc3170c2df85bd0fc2206c46544a389462022369c5c30b7e0acc15584d90da6218e0fc817e9053127c3f540738b8216fc03980710a59206e26088328fdb218426f88b08fc3170c2de87e0800f170c2e084b90b7a23243a28809112a128c00388dc8fc312f426188308ef30acc1588493029d1d0e1d782c88a9708242a54741860a0b12397c5d70bed07a615981e90b7a1bb42df88a50b8622841558189105212fc498472d97ae1232127c0ef186107a607e85c10b7a228c2e188a103d2127424f888d0fda1cb4397874101e61de408488650b8216f445182150b7e229412785c31142127c3f6849d111a1bb40f6863f0b9e17e43f0800100221d0c1ec80968fc3126c2448485061e0b241d784ed12e91de63a085bd0b86228437685bf114a20a425f885f12e91d062de85c11146170c45081e9093a223424f87ed0e5a1cbc37685bf114a14542898865113e042441482f100ee1de2396c489056a0acc007806883d31bb42e085bd114616fc45285c3114207a443287410fc2042439688290ef212fc4ba80770a26227a3f0c6ed05660aac0c2810a8e8316f40f481f910c91cb62de81e910ca1cb437685bf114a170c4508489056a0acc084814d105201a4178872e83d317042df81dd0a4e16f42df88a50b82228c10a824f0a2a077439680fd0b661d040f4863f0b9e1bac2ad83d5111a12cc08647418e5a17042de88a30b7e229428a82b1054a124c247893f12f2082c10081808e5b0aac37682b30b7a170c45085bf114a25c425f818510511bc62468bf306291bb62df85c309a11b5602a801f121511b62df85c308da1362369c5c10b7e149a33dc5d30da911b615982ab02fd0dd615982ab03090bc625f802711e506ce36b867a830316f42e1887d06ea21b41bb85c110fe12742df88810302206c25f85b3036613c436985d10bf61bb43a0821901e20f5404941818b7a170c43e85c110fe0dd4436849d08da16fc44082b305561bc428a886305e221bc25e897103021bce2e185c1021212e2178c72d0b7a170443f85bf11021bc428a88630dda1d0410c85c310fa0dd4436849d07aa0ddc236848909020acc155834703120ae407e810905e21f8433f81b7027218be2eb862e8de316f42e0887f0dda1d0410c86f30b8621f41ba886d093a0f541bb846d0b7e22042d98489090225d42ad84bd0de221bc2e9867b0e5a2344178472d8b7a1bb43a0837510da00040018c530e591bb637685bd0b8621f42e0887f06ea21b424e83d508da16fc44085b305660aac46f887b00ea218c12782150ab61bac0c485cf01fa310a43dc6ed0b7a170443f85bf10f6220246fc6f30dda16f42e1887d0b8221fc23685bf1102206c25f897510f7145403a88628de71bb42de85c310fa170443f837510da12741bb85bf110216cc28885270de6206c0d984bf04a213c436885cf0dfe164421480770ee51bce43d85c10b7e170c1ba8527097211b415982ab0de521ee2de85c310fa170443f837510da127423685bf110212242408971097a21bc1a383af0ddb0dd416385bd10f21204244846d0b7a16fc44085c310fa0dd4436887b097a0aec4a9437588da16f42e1887d0b7e22041ba886f097a25321bac46d0912120437685bd0b8621f42e0887f06ea1f8424f821708da16fc44085b30912120443c851307a2108c2ad86eb0b9e1a3c1d188d185720d1a1bac37508da2532376c2c3068d0dd6236848909020d1c2de85bf110223442e0887f0b660ae416188790a260f4421183750936156c37585cf0d1e0e8a1bac5bf0b7a220416188790b8221fc28985c310fa)) (q (ReplayFast.packedGroup 6 0x12e244848106ea0d0c1d7846e800f170c2de848909020ad415982ab000e1e2c069805900ba01cc1ba804b003e0e2c032805b85f20052025c2ab09020ad42de85c3000e1e2c02e837501a616fc465848900b6008c1c58345075e012c45b405d8556120415a85bd0b86001c3c5805d01a616fc46580b70172221c461856f0b0225ea02cc05d00b2021447a405980b216fc2e080bf0a5a0ebc1c540bf8b7a170c003878b00ee11ba042c5bd0b86122415982b500d21cd402e88e100aa242c2de85c3056a120415580070f16020600f80d280b316f42e1848905660ad4034873500ba120415580070f16034c1ba805880bb16f42e180070f1616fc46585c11192144c28a85d280b3238436a88f480af13643f088f2800f16f42e182b30556001c02b817f1061015e2df85bd0b86232c21480ef00ae173c30180bf00ba122415a82b302ca009c39a805900c9017600385c30b7a0acc15581e900ba062441887e1005a23ca02ec46d000f16fc2e1805d09a2170c2de85bf11961704464825300ae173c37f84290b66017425d85910a2622dc00382c30715017600380570b9e1a3c2df85bd0b86232c21485c111921224240805d068e0ae416188b70a2630da02ec5bd0b8616fc46580570b9e07a4301842901de0acc15580bf005a0614418400780ae173c37f868f0b7e16f42e188cb04a610a42e088c90b661224240889507aa001c45b85130b2212ec163834703d20aec1d1405b8976122424082b30556008c0c283450fc207a202cc5bf0b861224240802109a60d12003c00701fa015c2e7863f0c0616fc2de85c31196094c21480ef0b82232424482b505660aac15280bf0196027c02d886700b21cd40328049047a17d43e340598b8616f4029802700b220c202dc515042a07b202cc109003b01d400e400780ae173c30185bf0b7a170c465842901de17044648489056a0acc034873500b622dc02e851510ce02fc01388310212016403a800680b316f42e1848905660ad403487350b7e232c21480ef00ae173c30180bf005207a402d88b7090a0164615405d8b8616f402b85cf00b622dc37f86030b7e232c12984290b6616342c884bb0ad216f42e1848905660ad403487350b7e232c129842901de120423d80bf019600a404f81e9068e0ebc208896d07fe230a02dc5bd0b86122415982b500d21cd437f868f0c0616fc4658253085203bc2e088c90b66120428983d10b2212ec05f83a300520ae41a381e880b316f42e1848905660ad4034873500ae173c30185bf1196094c21480ef00b20b0c0f48029019a027c4a4405989121214248830a80af16f42e180ef0b8223242fc80570e8a0f6410c809280af16f42e18489056a0acc02b8735013201a202bc5bd0b82170c4648085117a0f34351860f0b7e232c21480ef0b66015c14882110302020404c87c7089211cc06d805d00b2234a02bc6eb0b7a170c02b88670b82232404288bd079a016c35186590c1e16fc4658253085203bc2d982ab054a0a6c28c80990ab214cc0c080810f8e11241378473110e08f404f824f01ae0174469405b8b8616f414c81b50362202441885bd0b82170c46485b30a32026402d855a810b16f42e1805710ce1bac32c85bf1196094c07785c1119216cc24482b50566020c04287c70302084413a829b0a32026403a8069116e1cd41e881b50362156c404883100b7126c1e940578cb2183c2fc85bf0b7a170c465825301de170446485b309120ad415982150bfa1d140ac8469079a22f404180850f8e060413a829b01b600dc032873500b6170c2de829300ae036c04187c680b716f42e185c1119205641ea8895079a22f423485f90bfa1d1410a86590c1e16fc465825301de16cc04180850f8e060413a829b01b606d402d88090022234a127c6a30c1e16fc2de85c3119610a407785c1119216cc24482b5056614cc0c080810f8e112423980d7006e0164032873482b316f42e085c3119208542df88cb0a2a16cc375855b0bf217f43a286a3049e126c2de85c10b86232410a85bf119614540ee8253085203bc06385b30912120423d82b505660ac404c80690e6a00a40f4830f112a11ac1bc815908e603f40f686410ba2181438180cb0b1a027c1fc85d4861f1224242830f058601fa127c49b0b7a17042e188c9042a16fc465851504a610a415982b1049e026407e88d302b204c440445fd842a03bc1ec80928beb028c44345e18bfa1b5c31545d98dde17ea2ebc65b053517562b484111185174e45b807710cd17162ea86928a3316fc2de85c31196170446485130a2a22dc03a88668947175c324439f8e1619121c5c5c30b7a122424082b505660aac1a1831d0042008c18d88c300ca034c62388ad0e6a1e2c3e3803b014a23e2067c1af09e102fe12980ce809717042df839b0dda012c05f8513073e149424284890616170c2de82b3056223844aa895b05c222541c584a30fd61de40ac44a38b861704090849f097225ca1c5c5c30b7e0e2c26981090de611ac4b9439f80961bb41cd839e8717122424082ab00fe0e2c61c439f8912120404c839e88df17042df852488d7170c2de846b093a128a235c5c30b7a20a444a43d385660ac461d40bf809602fc1e943f3809e1a821e9c6ed07361224240839f8686120415a82ab12b201ea128c5fb0dde1a9205fc5c10b7a012c37684890902) (q (ReplayFast.packedGroup 6 0xdc62385bf0b7a066c1ac830b109e213442380a38ada035a003c35f000e00a42e185bf0b7a0ad4244848105660aac152890300460c6c18f806511ca034c47c84d10afa0614484890f047e00ac0bb8085846a07a42b5882080530c441af8158800f0214014801f0b7e16f415582a5180a008400f891b09020aac15a80d30b7a11ec15982a5047e104c4b48007034601341a34007923625a411a848108f6104c2df80070b42259c24b8935032a20ec2b5883e800f16f4003807309be220a014c0850b8616fc2de82b50912120415982ab054a069c481802300ca239406980a309a624240bb802906ea15f418e802b0562209a1bac8f90b7a0aac152890f047e08d4406882309c22072014c5c30b7a00a440b84e109ba20aa051c02311f20ad462384810556034c2e185bf0b7a0acc1528165030a134419d8323063a23fc2be890f047e08d405181610b4218dc486869f091e1254334890712020db616f82bc810b02141afc01f129107a640f856d105d021604282b3054a069c2e185bf09a624241888489090207a41a288e5032a05dc198880e810b05942e185bf0b7a0acc155818509a20c8c1af80850afe15f411583eb06cb2fac0b04085803e170c2df82b305560614268832302ca0a941b2818b0346057c24c86370d3e1a1c18b8315010a10044ae43658902007c15582a5047e0ad406985c30b7e0acc0c284d1064605941b686870d3e18dc1b2436d8622120423d8413062e0c5402ec05d09c2137c003405d8b8601cc26d883d0ece15d402e436580b205821afc311004a0bac487835f062e0fec482435f8d0e1a7c31b8161046623f20f4c4890902170c2df84d3068a11ec472890311f6242424c833106ca24041a981e8868f028c24b85a112cd0c3e47b85c30b7e122424084d3068a25dc19881e88617170c2de87b70f6613743cf42eb8b7e16f42bf80c30af90aee2468bd705a107a60f485c30b7e226c158c4db104a12fc44e42998b7606dc25084f0852b06fc032429389ce0c54148cbe90d95094622a85b08433116c1e3415d978a057210bc37f085a122a10ac38700c907b629184350b3106c60df81848353094c2c7418988c60a3424785b0827303b41b6803f019b11cc1f980da8127036420182950c29020626782c880af08641ec800f88e60944049400d8902122400780cd001a16fc2de82b509020acc15588a50dda06144198057005a02043c740c989a2061204bc0210685012e244848105660aac0c283450055003e00385bd0b7e1224159800d001e0084248847b054a124c0d1835f0fd9003e04b800d006e16fc2de85c1119a001c15a8489090a1204155801f01a61e3c077804b093a127c44c880b061a003c00081ed00221ce43a4837b04320f642ff805e812f0ae400685bf0b7a170446680070b660ad4240847b05560b2c04b889906ee12741ea82eb119e19e437786a511e2007c010891f01a625843c780c908e60fdc20788c6812f16fc2de85c1119a001c15982b105f2012c24f880b00cf12640ab404b929600342df85bd05560a9400f823d123e08c4445400d831212442df85bd0b822334003804b093e202c00682b30562062424c8150809700340258973125e16fc2de82b1055607ec4a581e110d500360c48491027216fc2de809709120acc15a800d00ce1ce42e088cd000e0ac40ab880b093e241c02a88f0827312640c44097801a0624248804b11c216fc2de85c1119a001c15982b111ba127c2a7880b11c6055c1e2854a801b03f42df85bd0b8223340038001052607b40d4800f001a202c3a4849f042e04e407883d90bc2025a0d4c04b0b7e16f42e088cd000e0acc1528291093e202c09f81a9127e06c448541a98b7a16fc14985c1119a001c148849f101600443a4813f0e7203cc10a81ed00020acc15285570aaa025c2fd86ef0be6017c0d4819b10c104e610b81388523062414982fb052204fc04c80128523241c2df85bd05660a941484293831216fc2de85c1119a001c15982a51132127424889071832005c09f8291927a06c60ce81b083130acc152848908f60d9c0d38188849f17dc330867e842b16fc2de8007056a1224159837b00ca1ce20f6c0070b7e16f40db81b91016003c39c41b1835221820c4c5bf0b7a22c400384df10c10256078809483030ebc16340cd868616fc2de82b5090211ec15582a500420c74011823d01d6034c4458581019a1e3a0acc48908f60d9202bc5c30b7e015c0f4410985f20b1205fc42904a616440658707014b1aac30440a381461e243bb80af0ea1028e05187ab014a221202cc0bf046a08c44a7404b80b2008402540d7815e248a066c5bd014602fe49182331229021648e83fb1245016624082ab056a016406985c30b7e122415982a500ca0214012802b0636069c06684d3017d033624082ab056a034c00385bf0b7a03343c784bf0eb9033615a84890566019400385bf0b7a033425f873910c222c4013803d11c9033600385bd105a137c40c40bf85660a940d38489056a01942de88f31212066c395876b004e2062015c5c30b7e07a426c87e10055028e05480a30f8502162df85c1010a149a039c5bd00e61daa05bc23502c1021615982ab10c501ce2df85bd10c2216c624884080bb02a449140598046012a015c5bd05660aac4798185005300a438b802d0e4100a6014802b0eb9) (ReplayFast.packedGroup 6 0x15a4191832d064a19a429f893b16120414080822d0ca919a660e89ab11ae13b41bb82c5098e316416c82490b1a153c252420382e2293410184ed02120c8c26443ed953e14fc4cc4203949a14fc4c441ff87da07fc08d4191978a057a095c32d064a07fc08d8119032204ac23d41ff840607fc23d4661956a007c531465f803e2a3232ec3290de1196e03789fa8cb301bc580465783c2041232ac21308f5193604c80188c932f7c18a464785b20e6c16346458d66064c5e8815e8c830b041c683168c7f05dc198848189020fac18b463d8326057a315c2e305a512060b084cb0456120230bc1650c2e048408546178646130416282d9095112f619182c9058a0e6c16c84bc8c2b01b455a46138a9e147a306c2390c1907c60f88c228c1b08ec15b460b86622872304c3e900f918160f9810e8a8301b4555453f82e2175a24fc5410a7e167c2bf81010b0e127c263460380de2b5a2ffc06f15b1175e0988100835f06bc2eb45fd8b6218da2fdc2630a9517e60af85f7977a04022fac3290be72fb418a45f18a9e009c372853e8bdf01bc2f3c06d152d179612b8184827309e409c45e382ee0cc426544bd8a9e146c25e84a48bc30c542efc2d906460b122eec06f1611175619883148ba70d5416a45bd8cf6156a049c0ed0125015e0788056831316f40c440bf81de02fa0d4c5b70351033e2dd80ce8b83170461a40cb81de032a2d2c5b50b4913c62dd84f08b1b16dc2c645918b6e16422c5c5b70b151746330860a8b9f1aac33e45c38d56184a2dfc6550c7916ce32a85e68b631a7c2f245af8d3e177a2d6c6ef0d31167637786468b371c0432645998e161a6a2c7c6c90dc115e637386c28adb1b9c2f1456b8dee1af22b3c6f70bb9159637a86dc8ac71bd435d448d8d6e1232239c6ad08e5156e353847286ef1a8c239429b8d4211ca14cc65d0535036607680d880bf03cc02f40db81da036a14ac377053109462de825083db16fc0f640fb81f60a5210ac0fb042915662dd8c608aaf0f8c62040f78b7e30a2034c0fb00d1018e07d806280cb03ec03240d381ee034a27dc5c309f513e62e184f889ef170c27b454b8b7e1672299c5c10acd148e2de85b08a3317042b245158b82158a075c0f501d5144e2de85ae89bb16f42d644bf8b7e166a244c5bf0b3112161308c388903161c2c1447b853611cc3e7865e88df01bc566446d824e05c41f9446b8cae0a6a234c01f1521118e0e781048827049c08c436986d2104c5b6850f1771104e285850d16ad10461de83fb17c90da628385090a0a2d621b1c48d178e1b1a0d5c36908f20d8a0d2c1a5054206aa206c32905790fe61688bd50c310fce40d810087b315e437d868687ab30b416943d397c60c621e6cc5505a10e2e61682bc86eb0154022436785be0d7e1ce82be868f19542f8431d983e046a18dc69f0bdd0c3e2a7853e861704b408c42f18d921ba2175c1210c450ad65e58c1485670b54155cbd50c650a960b88160847f206c08241a385aa139c0ad8670810b0214338415b8dce1b1a0acc6f50c2e0402083c5050b4202f206bcbc30cc9032633182c08187100418c40bd8af22f3c37c40a3824e041a042c6e70d8e13a2039c67505a9017635a848c80b32ffc08c404b8b4213a201dc6f70d8900ae5ff811a80531ae424640278d621232006c323062d001e00382eb1291001e1598007006e0a940d380290b8616fc2448481004e008c476815903360034269834512c621140bb80c2801b00a40138023000e066c4b4803702b20acc15a848900ca0a940d385bd08f605940af86330dee19bc015804b12ce1684427872b001a00ec05e87a28097001c014819b006e056415982a5034e170c2e0848f092a25844ab835b05a2212424e884a801b16f4006885b0ade2102015c023090211ec20640278566001c01b82a5034e170c2df82b50912120423d82ab047e028c26980d700ca034c013836706360c7c24c802b0096066c02c8084804f120415582b501a600dc159848900ca0a9411f81a70b8616fc064831d0336017403980c30e4a1d8441c815b004e23da064c48105560ad406980370566122403282a5188e069c2e185bf0056066c06180c91092213439282f10ec1032626d872700761e82061c81509b62042051c007006e170c2df82b30556028c0ac831b0191028e06182ab054a08fc15a8007006e311c15981a70b7e120406981a300e60174185884d108e028c41c405d80e6170c02e84db10b1068e0cd800681af001c01b80248187170c2df848108f60acc1558413063a0322042c83d0ebe20fc178872280970ad401b8c470096064c40788130f3a203440b80af1241012e2df8941010a2442014c007006e16fc2de82b3054a0c4401481a701ae0bac02580c306ea066c187884f109a15ac42340c3800e170c2df82b3055605940c284d106460dd405cc3470629012e003803705660ad424480d700ca0bac1528311034e00a42e185bf055602e4061835f09a6012c1ba838b061e068c0adc15b0ada21321c5c5c310561374408437586b2001a1afc3eb000e170c2df82b3055605940c284d106460c5c1a3c6870d3e18dc158c19b02bd035e00380290b7e16f406b857f0afa08ac1f5835906321a1c34f863703d3066c0b140d7856600dc15281a7055608fc06b83590347066c41c40d78622120423d8413056a)))) (q (q (ReplayFast.packedGroup 6 0x92618c83eb0b0a167c27184ed003e299a0f3c027178604a407e8569049201bc2f781950236079c036812b1555079e3598bd1032a057c0ad8329098213bc0f3424980de05ac124819505d604a2124c6b30d6a09240bb834c84931acc2bc868517a2057c3258654845b0d4c18a416b82d604a4124822d02ca05dc085812102820bdc2a98a0085ef01b42a989e4845b092435986b5091a19d42bc868517a205840af81950caa124c19182c505b20bdc305822d00da19a454d42498d661ad42bc868517a2007c124816502ee042c090814113a6154e0ca86228493057c0ca865509260cc44e9416b82d61acc35a824902ee0d340ba4551946a12f60368a56869b007c4ea424982d61acc2bc868517a2057c32a8331097a05d64f3806d141505ae35b81290d6601ac35a80270ad6056c2bc868502ca05ac0bb81750216048435c84ed0c2e129c1248315062e131403785b90aa615441ab834d083a23bc23d46b993ba007c4f646b78d662f4403585790d0a057c32a8331097a01bc4f544bd8d6615e43428bd102be195435a86af0aca009c2b5833109791ad60ad868517a20d640cd846988d2057a358c19305d51ab610081188d5706f40c246a784b606ec15b411584020452352c15f02ca2f6c08542eb85d6042c0b28bc88d471acc24686850cea168a350c32903651a7e52882e113151a6e32e831907fa2ad234cc06f14a51a4e0358a0a8d2301ac52b468f86aa0c52346c09900291a1e0378a508cff0ef4169467d80d62ada206c2e9081912f619182c9075e007c4f084bd13b919be1c180fa8cbf007c54c465380de2c32325c331065227f2263c177006511ae235868888d30c5426084e6825311a409484c70c962bba327c5cd0d99192e1a9865d15d61906359848d0d0a19d42ad44c788d204a4263863f89322b4a263c469025206545e5815f02ee27da234c6b30d0a05c42bc8bd102be1954194819b02c204a42348a65003e2cac1188ab688d31acc34281710af22f440af86550662066c0ca8161045604a4234860b14360d4c18c83eb0926160c2c384c709da2892305ca4b160e08c4272c01f153911a6359868502e215e45e8815f0caa0ca419181950d5e2fdc094849909ca04242344603860a0b1a2a5c5830afe0a2412842598b0a15f412c854a8bc3097c2a545c980d62b722d1c3550ab516362e4861a8ab71784168451b8b0e146a057c0af008d14c60358a928127110c049451d8d821aba272cb13093f0bdc1624469963a14fc4d443b59626064c532412982520ed40d9c6b3091a1a146278640825304a40d943bb891a0d5403943b582520ca40d9c1b30c0504ce1a986f0825304a424981b3093e04cc3598bd10d0a15e418a863f06a627d2099c33103660ae424f8133091a19d433c89f482670ef41da83bb15e224a4495813308d1127e24c8128864b01bc51f41b38252124c0b8848d17d21acc2bc8bd102be19540b0818f033230740d986af17ee126408081050242084c1228325091a05c45f486b30af22f440af865502c208ac0c586af17ee009c3728bd5023e07f424f86790c150c96192832d06620ef41da88eb08f5130e27684a8890301bc5024471863618da189c06d04db01bc55241ff80de281a094c12903fe09b40ca812b091a130c5f48317062a0ff41ac8312825307fc2b4812904da0ca40f38329124a249c1de83b507762ba4099849115d909b60b8842703ff04a40ff8acf065212345f4826c8407132426281750b1907fe0948171091a1acc5f48bd10af2057c32a83290cb104a62b48203090207fc0948471098712345f4831506a611a2238c2b903cd04a60ff83bd025211a62468be9062a0c5c1ac83fd08d22902095c4ed004e1234359803b17d22f442bc84e5062e058c262859f07d608ac2c3858082530ef4495892907760ed40ca82b9064604cc57887411342009c359862317862f44094815f02ea04aa099c0270d6615ac01d8bd10af204ca235c5cd02bd0e8e17c82c683ff07fc0ca82b90ad2009c24686b300762fa45e8857900da058c11581e7062a0c5c1ac83eb074613b4189c49106250e8e26284e50b0e167c2c04313952a007c52241e7832a1acc5e8815f02ea05ac0b1848d0d1a01b43578565004e00ec5e1832d0982130c273824909ca0c4c2da839900de188c08d8237041a14c4329864f0c961714617846b03ce11c428e83a289df14e427241ff832a009c24686b3178600ec5f48bd102be05ac0ba849107760ed42ad85bb09da13bc260892d03fe0c5a2adc4e50a72046a240c171084f1acc5e88c0087e3049408043ed8e5a19e2176c19b1791080e101846e83670fc41ab8318826713b40d9824902d605d4099426d862a0c5c1ac83fd0cbe28f2099c32d026509260cc85a309c906ce276816102be131c264826d031e109c1248133864a11ec2ad855303661294253813305d908b60af83bd13fe0cc432a4203845a12343598be917a215e4240866f02e21acc5e8815f0af212345f48481064601b43578bf7092204241f6819b003e080a337c3230cde0e6c164467986a60b52337c48d0d1a009c5ea806f07320c4c16a8b028cd30d4c1674655862a137c264422d877a12343598be917a215e431f848113fe0c8c0b886b317a2057c0b0826d0d5e2fdc2bc80270ad6063c084822c890305c4240422d892205c460e83bb076a) (q (ReplayFast.packedGroup 6 0x1d742bf860d05420942146c28d0a4522360b284d490d3164c434875c9117164c295488984022fea443c32b1405221609081188283050408548838646135217dc2fb133921fe284850f1645203e407810090f708d41b2486f846a30523d1c1e10f4512060fc885f021a059409084808d4b0654352486d8a122bea435ca6109fe2972434c57d050a148a433c35906290f7e11183de90cb2d5c27e8b5490b7141c5a6485998361322424c17102bd1d263a484c28d2b174434a48478a162d0a300c127032a1802422c171105d13de27c84f7107b071c0e2801687a70d541e985d28ed705dc0b04417824e1daa09bc417026d180630086c48db720f435742158026085400c462f826e18bc36d484186660db241fcc2105a120f65ee836c9077140c2868bb69073140c583483396a214345d641a383360d6c0d148318a1e14045ae482f84620582416cadf025a2b32414c50f0a0e2cca413c2e105a1203e40784c8904b295c411c50d15012086285850f14c1207e280850f15c52076280850f14b9206609381311351205e0938125132920560fd825d00f518b6331862c8fdb0b7c3f648138262040c00585af0c3920461a98bf0901f15e430d480d84fe090a3f6c2e11329050e0a180188fd7065436247e1846a2f023e7c2e1057d0c961928a428d9b1b3452547c980da28ea3e1ca3300d628fa3d9c06f14b51eae0368a388f4708cc15247a184660582152c17118060a923cfc06d14691d1e0378a5c8d9b01bc523437b8b760dea309c0ed0d9916e627e861280af16e402b4155843a1d1a05fc5b7017d054e0aa82ad02a51e760bb815e835310a40d4453387ca14ca2e0c3e70b81144e1428512899f10e4267462d85d20afa20bc5cf0c59105620b847508291e3621784888b7b29b41a98a748b2310a42c8437b86f616f42ac478982de08fa3bcc64f09d11dde28486b28533053408540b986b202e2052c299014a032a3b5c16f02011d9e0cd84e68a67088c29085328ebf06fc03443ab874a0eac15b475d8b26160a3a4c56b0c3117a602a80450bd200ba35ac1250d6a0fc2300cc11020116262c484ff0995061e30080ca81f7004c00c838701f5060e0c182a9030d1d1e10d810c84f30d6c5fc4039807209e406d474582fa05ec12141ed84be07b22edc0810a5900262ed80088e7301142f686bc8e6b1cd439bc35906b62cda39aca5306a62952289c4550af6144a395c32b05791c9e19586498c920b022f4cbf50bd105260a4810c8e470ba415e4721870a13ea38bc25f0c191c2e09f87008e0f2cec1708b2c886710cc15b47018216096c08643c5878a023237fc35906311a9e0de825704850ec642f83b08c1b135c26985fd870213ea27bc38509ed0f7e1ef85188b83089c2e044cf84c6133c25f44c782ee131c2fe815e800f001c353448b800e183210bc007042d0ade003848a8487001c15b424184820a7412142ab85560b4237dc61f02050d8e1b184e88b1b163408246f989da1322366c44f04fa3112303c6cd004d0d861b086068def0fec2e546f5825a045a379c23502c51bbe1198bd2856b08cc28682b48ddb100411a8c0e8dd71b0434046e982ee11aa373c81b02051b8619586f08a3b05c462b44cb8a3a132a36ecbff17f51b5e18d861c8dab058c23880468d9f01d404446cd8ad6130a262c35509891b2e19184c48d9300ec27346018c02013c06c45658aca1aba363c23302c51b1609381168d8704fc08546bd8ce20b4235dc4fd09191ae61ce86168d6f049c08086b59822045a235c46b06291a8616f82ba8a77153c29d469b82de057a187c4fd061d19860ce81168cbf065408b45f78bee058232acc5906ed185e33182be8c2b2f6431b460b85e201722f7cc51020114f6013856b095513be1a984c5981a0c52253c3230de10fce0b783f28903064408b438b85be0e2c168446980ca018c0e18018883b034c12e807c881b09840c242f585ea0b1a1abc4ed0a3a1322175c35902d7066c0f3412b8256124c0b541e78d662f44342815b08d105ae094812b03ce05ac32e83530492124458b416b83ce04a40b58b130493065417541e78d42079c0b586b317a2057c0bb848083cf1acc35a816b032a2924036865e826b0ef416a412b83ce092409a83290cba0d4c095865d06a60ca435985790d0a19540bb8499143504d609a816b03ce2adc101c06b165504d612481e7025203f42b4809f09de0ca432e8353026a04ae09585ee826b19741ab83530d661a1419483170222009c372856b091a313c2bc818f09be1384262841d08061a742cc862f0dfa080c2f7840d0a9e14f4253820d026917be24c8b8689df05ac0f386b30d6a130600f8a64849305ac0f386b30af21a145e8824906521304095815f02ee2892260c329032a19540bb8a0084932dd4589819502560cc450b41e782d6079c12486b30d0a01bc2608177093213bc18a831706a60ff44f444ef891a19d435986850bde0ca427745ef85ee1a6a260c6b30d0a15e45e8815f0caa0ca424c84c109df0d4c30a44c186320ff4551424982d6079c037849904921acc0ad86850252130418a83530d661ad4271c01f14a5130619484c106a62c9a260c4c10652059418c84e307d6167c003810f0216161410f813b1286183217bc3bd0cf1092604f86b30d6a056c2bc868517a2057c0b0865504560ca412483530cc1) (ReplayFast.packedGroup 6 0x40c17d894283ef01ac037862f156e255455c82c705ea0e8c16c82f3133a07dc561850311ea10ec15b83c104ba2a4c0f088130122023403e821b10290976242843b04ba043a47ac07b012219562b386550015159e096894283ef01bc035862f156e255455c83a3133a0b1c16c81f700fe01ec0ee81f90122204c54941f780d601bc21d848510be2a4c2b381f701a5159e037806b0c5e2adc4aa8ab90746267409882c705b201f4048800b0ace23d24aac06b00de066c51b895500422af24aac06b00de066c51b894f0a122b1424b81951539253e4a782ba92a711fc04e878c80c30264044801501ce01842e2494f80d601bc3178ab705b20b8c0c082c7133a2b0c04c8503002a01842e280e7010e02240fe83b3078617c4562494d804e2f54151494b85762af249ec19b0ddd097612e80d28c5f01bc035893d0c5e252a496c5090d5d18be037806b12822ae4317894d00de01ac49e832313d60ccc5608021146e253c0eb85090a062b145618497113a24b454e494f80de01ac49e832313d60ccc5608021146e250455c888d0d652536037806b12822ae449e8ac70a1a1a841ad894b804228da47ac61911e9252624a8ac48ddf1434377494180d601bc4a0494389322a7249ec06b00de2af449e8ab912831254562850909322a7449fc201005524f6037806b124e0cac4f5493b86a60b42442c1fd110924d6284850315950bee0938125126a0bec55f493582420494326899c8397072c0814815902a01f2498c5650b7124be0b787a0925b0594464492b98a2040a494c16f18ad07ee15482ad03f5249e1a9838a924b11a400a492386b229aa490c66310810aee1a982ba923f0cac433491d8a06123248ac2df1229246e57781e1171524663968826922f21044c0491585d2270a488c19b17a51b9e09886e6921f01bc575490d86620d5a485c5650a3d05e60bc823e87ab0b7c1ea836c8f1b107403d46558ace009a317c35b0715162657b816f144d14ae2868bb28943199c342822c881b0cc42c44265888e14aa075c321004603aa102c78d081a099403f40f1841a044c102400f81e2109400743d78c5e156214ac295000a1284317409584ea113406d40038006083c1eb80948b83142c2878ab28b23140428789b8896b094c2c8430181de10a432a81a8838b071425a8720854f0c0416340eb88ae03aa0a7c2a7029d033622680cc8a5714e42d241af8b7606ba0c3c449030d098e29585c0829f0aa412f8263021e053a484c19b1495241e12a82810485203e195838a8def142c37b46d58a161b5235fc179066213b440744c980de01b455344c389da130c26485790d7d2416037874980da2aba2f1c1770bc615be2b781608a7f04c43a4853e92070d4c0ca8c0e8323141c396867e8237064408d482d905a04940988b08920326b416f89ae8e0f1c1c4d689af05be26d2383c70711ff0b8c1748b2691fb11741e346598cb22c4a47dc45d010d23e60b8846a91ef18845e18bf711eb040c0e8802691e701bc5bf48f195ba01b454742578a0203220bfc257047a0a840bf48ef82de280a32bc1610c622fdc32b46538ca62c82476c12500de26da475cb2f06562d22472c8e5142a08c44f848e5846a08cc4f348e382de05c44f74261813201e4130843691c305bc08248bf86b222fc18c40898132022231dc201023618ec0ed48df85fa0b1246ec2a7043e10da36ac3fb17e10f6e0c986d481eb03d41ed45c581ea1712406c0f51019122607a8488875703d41d5474581ea1d12003c0f5000d122e07a848a842f03d410b443181ea10c215bc0f5056d090e07a8242828702640a1452185e60cd4162451586760b22266c1c10e410f96085810d058a0b1c26684b9091e0f9429082230a29235e0bd81c5021522360ad8bd106b6066c3b3815f09d6223246ac3530185234e1fd831691a32fa411640a1814200ba467c39b0799233602a8724918f1f543fa803f0f351ba60b884ca8a93164c293448782de163223ec8c718290abe19d82c485470d6c16840f98662064c37440f581ea125c15140f581f203d404482a3090e11f424c83c685470abc07a82a301f2021c04485490415232631e88c7978a2fea1b2c22b06c9185630a815e918b064c35b46a7832a0d4c2354643813a0ea403d45c5874e0eb415b4227844e08460de8156828b0514108801a8a2f0cac5f04489821a1a9c08743e187c2023a210c2c9061101a60e18068881b097c24443d1859a0bba1c4c0b301d5071e1c481c6849706f42064211837e042a0f5c12705be0e2c16883cd0cda19dc5ea842117ee158c314810309560464125821107a2145c0e581eb0c8617141d088c3871e009a406c21b101910ae2c9875d0afe1154215840e90b321640af40fb813203ea21bc07900fa10dc069460d8926183245fc683009700ec02546518cf61942389c221010d128e2518712838f071c03248bd8a5614941f382230a3122be26a84d104c622b621a84888c13182429448a586560c5a219c38509a10f6e16382c507b610ca015c1950055228e0fc810c8273113409c437b81e60dea309c5b50c2514ee27e853a9077143c41d48a184ae08f22bec5930af917be09385ee913f0534086489d8b26135a44dc18b023d22662c984d282bb0434087812102ca057408b488389d6220a2aec55d0a49225e2c984d089bb116c26e48958b26))) (q (ReplayFast.packedGroup 6 0x22dc12980f10b3a03bc0d741a98e1a1c3c62c859d01e21d8c0d4885084cb21e441a84e110e1025613282970b4a1c343888c590b86108c3ef879b118e02543fa4297900a202c3fb88090eb60f242db827786e20c02132c7ff0fa613843f741d5866e0cf415b84070377169c2be40c180f60a842c985250abe13440608341067e0adc2d3857f0afa102445040c18b26149406085430afd061e1e48376818303040c3807b0376164c292855f0a5e134425d85110ad2150c24a85450afa0754269840501760c3c04f834306d609944598891118219cc1e7861284cb02fc3bd878509be1d92060c1870b2614942af84d1097615a42a184950a8a15f40ea84d3080a030405d830f06861ef43d8874f0f821eb43df87b906d616ec2258217879e0c020c3c5930a4a134c2a1807b0b26149404f81bd0376157c29784d1097614442b4857d0612101420480bb056e0c3c10b836b0a8e13ec1e4818704ca03b4224837710e620dc270888084cb1af43a54187830e0a5c13b8265088e0f24386870f18b216b41df84230f5e0b343da44238846162a14bc7cb017e1d420c3c3c901da112413a837701b213d40278425030e0a5c14d44fb89f61124289827501b218442e1859d0e2209943ff80f110a5144e3b780bf10ed13ee3a680bf0f750dde2db842306ed134e03d84ad85422282219c47f09060d0a1f3c1c109f507560ea837f08650e0622883c686ef0ddc62c858a852b11d4216886885170a2c0034113841a044c14a43098b2615fc2be842d08ae03042074255885a114415b41d587ce0c2203dc59309a61494256889d03aa15f4216807b0b26134c1c082b7111610242bf82550ca913d63bf878f09c21da203dc5930a4a22740ea857d0afe134c1c083e9085a01ec3c641d5913a164c26983810a4a222c0ea842d08aa0adc2b0855f0a25075644e859309a60e04111875d04aa0a1412184f503aa150c43441d588ee075203dc40901760adc1f4807a8daf090c1ae828301151af63d387a50f5211141b785b7060119ce21284230f0d144e28988948cab13ec150823c803b0c14301889f029a00721f1c33b055e0f8c16440af86b202bc37f404b83d2066c02586328c9f053418283e48c5f19845e282b08c43197c5e28c0089cf0d6c330819d0c4a056c273460b86b60abc19d82d9111a1af2266c593058a227426684d0879b0b441e68bd5118517ce0cd82b10c9e30f22dcc76f0f0214e43c141d58b4e075428c427b888a111c3fb422987d208a428c427384f609dc13987d6855b243c56b41d5855a13ea0e6c1cd03aa16322cdc68317aa19e22b3c127125514a628586ae844f07e442f88a3044e14a22b2c4fd126101ce246835b00e514f6090810c894f0d5436a4453932601bc4c5416b86aa05aa0a3c147021510ee1aa84a705910fe606a863487bb166c11b43c384861d1438b810e86bb0954406430f88a60df415b42d787820d7416b42fb86aa0b42155c2b106b60aaa0fbc4fd03ed097628485031769072e112815682f30b8c1fc85d681eb039c36281d11825039e09380270d5e2f0c5fb81cb0231019e19884c680c30cac2f94015802a254c037806b093618bc55b8061002a0b1c164837f05b2019c21d807f00f607e404880991586267418685030ca9019e037806b093618bc55b8061002a0b1c164837f05b21e340488099133a0c342b3825d001601fc2d781f9123a2b0a00ac0e7002a01ac037862f156e267455c82e3075e2b0c281894b01ce0054035806f0c5e2adc4ce8ab9075e2b0c2818067004228dc4f5805506b6123418d804481cf01bc0358015133a18bc55b83af1586140c033856705f50056030806b00de18bc55b801515722054084401580d601bc3178ab7075e2b0c28180670596005417f85c501ce28dc1ad82d9059620fc16880d50ce60224178817881cf039c044860b02f10056035806f00c218bc55b8099058a00540a2838300ca00844a78abc80c3019c035806f0c5e2adc54980f5061e06041638ac30a060784373899d013201840448019002a28dc06a812100a6040c36b8040861f03d4037806b12822ae4033849b05b20c3c23c8477061a022406a80e7146e0d6c41f430f80d601bc3178ab71526250418783c301ea019c1ee8ac50a7a0e6c1d785c515860bfc2dc899d0dc604c437d453d859201ec22ec43b08390f0e035806f07850c3e16c806b00de18bc55b849b0122027404c830d133a0dfc40982c903c20c3a1eec06b00de2a4c3178ab7011a082454e81270d8a18845fb8103078707740f0807d061f0ebc56140f580de01ac54989411572019c3178ab7076603d416c83dd05a619cc33b82f10c521b1454e8179092e0f1a0bcc3dd0766126c23a847907860c34562809911f607f41878ac3075e1e3207ac3b300de01ac4a08ab90c5e2adc1628181058e2b0c1cd850303c205e407a83c308ba2b142dc86df17aa1b94169830f05c607f44ce851f8132021a0bcc33f13d605e456042fb8c46250a033c06b00de255455c894900d601bc3178ab712aa2ae40338109133a159c16483af1586140c16282d903ef153c29e406780d601bc3178ab712aa2ae424d81f707360ebc24a8ac3158a24d42a782fb1526097440a85650a3e0774086810f00f206f404d8066902b0b0c04c805b028a0e0c03285c50782018217dc06b00de07842dc86e30c3e) (q (ReplayFast.packedGroup 6 0xabc27c425f899e12fc12f810e861329ec2768a7880cb16240bb8064860306f42f242ff82e218ba166c2ff056d0a5e228845906410a5619f82ff05890a362cd822c848f064c08d8bfb08fa0c74123862704de2fa418c83150886106c06c80930c1e01bc1ee428b85f206020eac50f03a90a26583828180d62a7213fc33304fd035e06b872284ff19ac3ce4147828e090a13dc06d04ef01bc547427384ca09a6595806d15450996037867c84bb01b4558413d827604f4121425b8c6e18c42d88c4f17ee00cc15e8005020109562ca852684a70ef42e9421f824e01260c98622803302643468019038601240a8829f043e0e2403c425186b60acc0f4424f840208cc23e4223832a1bba10cc19502350286170835e808305bc02a83f10326186430e8c0b0b620284020421795122e441aa8ba280c70e0c031420f82ee216203ec3af00f904b6096865e840b11c402241ed83da2d642008b4483db0ff41ff8b4e83ab14042858b6a8383140c5d741bf8a0614245c941b782e217ca0d7c3590be506b65e881e88207078408141a981de109414d41038262040a0c4c42f0409061e284863a822710ac00140f187521822076c4fd0be1036e16f83cc819f23fc48040c18182043a066c50f04b9030608582c9058a07b40e284d8817f008449240bb870e018a04ac19b032a025204bc8c903ae109a04ac06f1495022e03789ba8107049c038407b824a01c60b7862080cb05c44fb403f824a266a01cc409056d003e5ff8412800f01c4043400380f6000c44581c1000d000e2c9888b007e157400185830afe0944150807b000f096c4314003807e164c2ae8003000e15f422d8868800f000c2c98525007e15842ae84910701000e2c985251116088c03d84d1007e157414a800700ca124c045849b097614442b4803901060dac23c833710d215ec05d8003001e16e421187050cf6103c24581ad09e21e2c3b885390f09003e2c984d1007e157414a807b00ca020c19b847910d200e425d8511017d000e2c984d10a4a00fc2b0855d052a003c445822300f60194060805110d2124c04584911866000c19181650976144404b8095017f02fc04f840e812f2c6c05c8a4e812b014404a8a71170a06741ac8760812b014404a8a7706a613bc38a877d0eda044c3b04095833a0d6c3b040838b261344292803f0ac2157414a888b04460adc04184930116023a041c18908ae15f2032c383037e1d7c0328603012d00e644585930a4a088c03d8007007e1574249808b096213442b08295001e30cc00184bb0072223c439884d0e62044c4554039807e164c29284b109a215842ae8295001e222c03d8c330006126c01c88930e6622ec45a885d079e0dbc00281b5007a0f44127805e8073164c4458525007e157425884d10ac20a54007807b1866000c24d84bb0072137c3944039836e00e436c85cf06e2137c428885510860f2400283d0809f160c22a857e80730dc4278400f86fa0c3c218857c8007164c292803f0ac2157424d84d1111601ec12d8223097614442b480950922124c258808b043215fc2be8007017609541b583830072020c1418243035a000c02787fd10161fa43ef87590e7e16d41e7820f0fea112c007404f884612d43ab40038e061c142ec867b09e21f9c39e871f00061f7201cc03908ce013c3688c590b161fd4226879a809f013c226871d0ab21fca027c799019e1e4201cc0390eaa1f8c38e87f30fde1fd421483cf06f500e60278039035d013e06d87d28073033421183770dfa0f3c02787930fa200e438d4095807e164c29284b10b26149401f85610aba134444582230926022c14a8095066e0adc203857d0312023a04ac5931116149411184d100f612ec2888569018203c41b58383012a0a2c06680ed0fe21e5c3f287f9100611340d440ed81da1114224879481db03b40c387f5035f201c26f87d481db1f4c3f780db89be1fea066c0ed01e61c6204ac0f106d6033401f80c10b26222c29282230aba124c04584d100f612ec28885690afe001c05d8273035e09ec04a80db0b6e075429c87530fb2085c3ed41d5852e1ffa0d7c7f1100a136c40041a9879e0dda078c03f0302164c268855d052a0d0a06dc80b0a721f7a066c03f0b2613442ae829510d211e40c08342818300fc2c984d103120c22045c54b04fe082a003c281000d00fe2c9888b0a4a088c01f851904520f7c23b80c1051a148c144808a8183222c2c98525044601ec268803f07be14642bf88bd018208a412d84ad0dad03062be840b030210ca05dc0bb090900fe2c984d1111601ec12d85250446157c0ea80c1048616a42bf857d047610b4207888b0b261494111807b092e13442af81d50182313412d82430b5215fc11d84850afa10b41878283120e0d74134852f097614442b4843d08a202540d481af04a60f2427a80ef084a03c406d87cb10c2232c01f85bb06e2033206dc5b50b4a1c3c38885ad0b861aa41df834f06e2036c3e240f190e622c442685a5094603c2129c3c908461bf4384804f073e1a5c2d2825304ca03b406d8377077e03c41a7884e84cb16dc3a887c704ee1eda129c5b710ea1dcc13b887c835f096c111824304d214440d784230dfa1c2402785a511521f0442b803f01b506be42a88c109c2229a089c1b9022506a612d8223048609a4132820d035216943c188531172) (ReplayFast.packedGroup 6 0x1c45ba411b8326046c51180f5824e03d208dc36300de2e5207cc067002e02ac2b480f90236077c10cc355048e064c0eb81d317a5077e03380f900de124450d411b80de288207cc21900cd021632688850da501c60b7832b114a041401a82c1057a10640f081df01960f3c34a83a080cf01c4042806714b60ffc52c4067810a019c07f88c480cf01c40428017168e2d6c0c9845102e218c45fb810107e204844da8099002628340298066810b01c400b808501f2295c52c81270c0206540b2811b046e09c440e855284e3227444c832309d60a4a11bc4950e69046e23f855281f301c4224808501f2049c0ce86230d8a09c431340f9810a01c41ac80f91062115450640f980060e6c1d78b2d0c920cac506408580e2005c52a8b4706c62822038c08500e2005c05580f905961cd408d8a5b032a05c447c86b506460ca44c5874114a1046e2b4819d046e2d4c228817111f218cc08d8615065a302c13a8046846f123c11b83c916c903e607c849114a503e60388085002e124459e873501f2281a138c39717d21bfa042c071015602142488a53091e295c1e48a5e810b09c41e2848f16ae06741aa8569048e021401543c5891e0f141e48b690a02115450943c580060e6c1aa83c9075e2ccc3938a1284e309c42488b3884e3123c2488270856713ac3b34271889a115450341e986b2091a038c01714aa01c400b80ab168a064c165873503d208de0c9804110920e5415941e9893615a42478b4d026a19c42f68bd102b60d6c0f482b10ece0114274827102da1564328823680e3005c52a8017168a005c59b8a0902de01c432288c9024a141c0fe89b1169a02641e243e9980e209a0a8c151042907ee15481fb086d04a63388bd1056102c6283850116d102be2808b3e815b141c09440ab80da1a4400b806d015e120c1aa81930162302c02380ab015a303a058c6330d0602c460a40af815e0fa2058c0b1063102be00b806d0916120c0c9806b16a21b14313862506362fa45e880af1829122e248839e890b1404508431d8222049418e448380d62d1223fc5070a1e297a238c06f136111560b7864484ef01b41cf401784ee005c22a846780462a4a00bc021002d025e0b88096802f008c00b421982de025a00bc277002e2aa44f58a3706c62afc2478ac50402086222ec1270aa6116e0ec85c6884f01bc4d7433d83260cf213bc02308aa09dc0108023084e01bc22a89e6817f0c1404c8741066a02fa213c02302de01bc22a8a3506c62aac22a848f084d0026004866c88af05bc092862e884f10bc213445580d611521edc35b04a20fe41ed4455802e01b456e444b8a0629f2207c5011661005e010801687d301b4348430780da080a020c1710c89005e00b806d0d220c1c035804114150c1e03589b2838f276c1998a7a802f005c036844a802f123c036840f00d6282c165821900e207f409086d30a3e23f41838483017e005c1f481c70971103e036840e88a3064c424444d8a0e143c5a0440f873e1244207444b80d611265a8844794160d8c52b440f80d62d441e8c08314150efe2188a0a873f01ac59c436382de231217bc2f704da0f441b185070a1e111a1b1c2f7070a09b41df83d1073e143c1a982cb081e2aac1b1837f15450efe17b83bf0a1e10bc24a8aa4877f2ae424a82f7077e2b12223ca97092e2ac2211c3af00050bde1c2848d0cea108c223826d08262aa454b8aa5092e0bdc5584447893209b42118413152d108e1cf8423088b09b42098aaa873f2a3c136841286c707ac55242bb85c60aea18bc331062d00ae0ca8353005612341b186750a7219e2136c48f073e0e14249848f04da11141df848d0cea0bdc49f8aa8877f10bc1df426d8922123c1c28abb04da2ae2222caa107922a72042c5370a6a021221ec50904021b72219c32b02de1a9a13ac275012510c60b7842688231704208441d86aa0dfa209c06f0825094e396825286ff0ebc0c082c905b21b2a0f3c35303cd02760c083af043a0b241bf830d08fe027420e8642885f141c2878ab0885b0d4c413442b86aa209a1ecc3d9063110a61a986d4884b0784281823e8847009c5e187ea8207206c0814413802a2afa208cac70a1a2aa215fc38f057d103e280850f155d07ae1a9819503d61ada205c3050c990f7e2468be907be0c5a202c35308210ffe09381950cbe2f1442443df82e215bc26543dd824a154a148c06f1565058e0ca835303b6058c2b9857709d20a4418c416386a6065448181630ae21de20edc19517a62fc42ba836280b301640ed43d1957e0054554439f873e2b121e6c1210c990f261de850707d909b6283826d077a0fb21e0c06f15550efe2848aa8873f01bc5584381824a0e021c4c39b00050e1e0fc885f075e176a008c1f90302004403e421d81320ebc164845d0c71070e08488150745006617c868d0c9a00640e1821d02a10066369851f07820062005c12100150e162648abc87032ffc3564303827e228a0a4c1ef0291021633c8353010903b61de80ec859b0c0c166437d8b7a0d6c1ac8b8086f701bc535437786a61b8210cc16f04310dc60378b2281ff05c40b78a0e80b303fc02c436b8bce2c1a1aec3fb08022aa21a7c1210c5d0d0e0368ab2867b0b8c60b86f484630cf4119823115910cf65b3823515590cde1ce890a863b26a44e3812713450c561c282ae861f))))) (q (q (q (ReplayFast.packedGroup 6 0x93c00c84991609006604181c305ce0064041c08305ce093c05483b1076a105c00f841903660d3424a847e883327543588507092a284a20bc24f0152279c0d98495085d0ed6551801f14a2144c35843b195522cac00f8a0b14ae0d3619583b0810702a412782f705ce12441da8417069a020c0d98507092a2b920d9c32b0365020e195802b01061bdc5b0434d93e628340158a150a16087c1a64417965a2b5c502841700562fdc2948b34876b2b74505808309222d42173c24f01520b9c24c8a9705f212645838495161e141c1628323003e033452342e785ce093c05483b50832007c24c89fb148e0cac0668507092a2c3a20cc499152d0ed624c8b00860f0cac05c42e7849e1342172c16f0171093e03780a9022a0e1400f824f14e6125421e8b9a849f01bc08a84991631045608a81c3049d006624881110031093e1278111022a124400c424f80de045417c80a9128612641628495003e0c8c183411580de04520d4c1f900fd04561da8483015212fc24881a905ce045455f8bad003e29e412782e4822b0454286841102d2007c540411584960452173c9eb145a007c15a89da8353124428b81a9157e007c53c843d05cb12545d541a98ad204542848949003e05a424a8a7e82d307640eb847c822b0cac0008bcb00521abc2e586f10b6618a45ee8441092a0af416086b105ca0b9c20c84030d3a16643978195180205940b4810b00be0484018811512de06a228bc9eb003e276c21e8495145512fe1da8483015201ec25f82230a2e124457a451780e213e624a83688447020c1118afc897f088c51640e78a1a039a1dac48309f212fc0378b7d0222007c1da86ee898314342878b7c897f13e424184bf0982144e24a84ca898301bc35884c0897f044403784be89f302a40378ab68907126424184f9092a01bc500832b003e0c1a27dc491163913e624c80a909eb01bc54e44f182de0bb2241c49908ef01bc589416182de0582083c3fb117d02a604f80a90992120c054c06d0152070c08343b190ce2fa4108410780d6125424c8b57160e041c03d8b58860f292c10a80cd86b21bc2054c06d00d60c1c24c8b07032a12445a88a0b0656083c5a980a9114a145c2e58689073617343f08b59092a000c06640a980d613c42488b51060e1264583819514160cac1078b53013e0fac0f680a9092a03344348113000615f423a8477050a22841d8420f89da083a054c32b032a12345e985b1189e02a4395803105b2014c34644f180da12440358add16a201ac22a860109a1137e281883b164200ac57c44d98e4e282a269c21f16a1085643f8b0683f72d4c2848bb082a307ec0a884390429134624c8b06816302c406644cb90522dec2848b2a897f2c4c0158aea8617192c44340d781ae0c2a25cc32b12d512d60bb890c817b100405e411b82362d32258c06b070912b628484fd169511a63598bd10fc1092e1198bcc8423189c31b86a482130434108810e80b70be4084805b070611a203fc24b00fd128e0ee853c84970434125810e891707bc086446b8a1a140c545445b8736146a1ebc233125108be1178093008d06e60dc83d6863b03f418e43378a020cda22bc33b115d10e611288dc861f1c84187425f8872097a058c50f0161004600888a281df0cec26b402b81fa00aa052c0ef0149041e2008235020d11460cd88be882708cc48843db86b2012a123c23302de195a0f4c50115fd01ee0158add00f62bec100856900d6091c0f48a42848f00ac56e801703a701ac1ff407b892a00ac5778add06a600ac00b856900d60bdc00f8a43048e07f40e983da8057005c03d806b05ee007c01543d180d6104a1b2c32306c901ee03d845107a111560b78a0a80f701ec2288b50857f199415f802688a300ac00b844980da0ffe00f82f687d3049c1f943c586a60dfa1d0c35303d501ee015801f00f50e4e092832d91ee197a149c3230c9108de195897e84070cac04b41eb804e2fc45ea839305a9025e0d9838f072e2f8203dc203012e005c17b81eb00d6282c0b7823700f626ca11bcb450e820c8c3534085845a13bc146868305b20ecc5e1808484330d4c1f4865e8407025c00b82f70406005c17b809703d6120c04b801705ee01ac1a98218819b033443241eb802e0bdc035849103d508665058195065605bc23541eb812e2ce208dc503174902ae089817f1131025e00b806780da0bda015c067012e046c04b806700de0cb404b806700de02ac2848017005629ca055c09700ce02ac08dc06f052503d640b83f312f902ae04b806700de08da04bc0f500ce005c055856902360864037809707422e5204bc06f012e2e5c0f589c508ae28820f5c30501320a54492411b80ce046c0f5806f078a12545d5836314550f160c98509111218945e8869b043e28921d0c363144107ae0378b87024e116c10f411b892201bc21e848f171903d603380f503be046c00b806701ea03e41d083c500de07ac53c43c58a1201bc19643a180de039c53c802b065b123c53f427582de07640e8858c8237046c03380f504ea0a4e14981d703b207442b3848713b90a4e0738a7884eb046c07a8237892229aa038c029091a16cc30f8c4f17d201c20efc06f14c9046e037806681f301bc53940f580ce005c05580f90236077c0c9806f01ea28920efc19306c61a6c03786370c6216c46278be917ee) (ReplayFast.packedGroup 6 0x27c11782a583a2076424382a5144d08be0cd83550de200a44088911068e106c11743c1897a0f041eb444b8a1a1234209867516fa112c4e743d780de008c5ce850d07ae28821e0c06f035e02ac25e85730abe008c1e08b730aba27122b9c4230abf01bc0118b97000a27121e0c0030736008c5b987cf13890e362878509173502ae25e80ab073e01bc53e81e10f12093a055c1af078201bc2af838d0a0602ac1bb848d0cea112c4c040ab892602aa1c6c1af0abe0d541e0806f071a2de40308a288abf0f04037856f035e2dcc5cc89c50a060ec21e0c1af0ade01bc2af83c10a061a8a2b8c4971455024e0228043032e024a2afc06f1396157c514456f804612f22b3c06f132502761658181013a0b642478191156112f621e84bd146a06bc4cd855f13cd15861aa82e10be905665a58b4501422ca2002c17105620aac1028631000a056225ec43d097a10f40d7806d1366282c2afc05502de08161ad819b040a0ac22aec66517aa112a228c06d1365112e1ad8826887b124c1e8442f8a1e140c4e5439f8a1e112a1c6c9cb05c22de219ec50f0a1229fa0d7c38d035e0e7c56c41af871a06bc2178ae7147e2b7419e8adb07f612542288ae4867b0e3419e842f871a06bc21e842e8a97031c062438d8932152c52981af1672146c1c6454b893206bc03784d9971e136450d442582de109226cc50d07ad08fe2788a0881ff03fc17641af835e08fc24c8ad888ab125c22641af892606ba1c6c2ed02de281a0d7c499047e2ce424c823f071a294c0d78b3d092e11343598bd10d0a056c59b87370562219c3b38165110506be24c823f071a2cdc59d81af14a50e3624c823f16720c9e0118312860f0ccc10742b382e20bb20d7c171035d00361cd838d001a0b22138c0290b9a115415840b986b2066c1388165056202e4319832300760acc44b423f89320e7c24c837b093201bc50d8499047e01bc26c8b7f02de0c1c5b8420f8336083a11fc06f0932286c249806f09b2126411f8b7f04ea0c9a11fc16f00de126429b891b047d14de2818b8a89b301bc24c806b07ff008c55c43f7852a164c07743c183c2140c1ff43b786560ca44fc425b82de096c15840ab8a0602aa1cfc06f15dd0c9e0668323066213345c4429380de286a0f4c06b1571050e16c814283cb0cac4934065893201920f1c6630e45066603683c0831f141c0f441798006164c02783aa80cb125c0324103800622741cd829281572dd408189c080cf1be4375822c80cb019c2928021073e019429b8b39168a0d4c0c780b100060e6c05584d9165502ae0c780b1168a0d4c1cf8493003e282c5a880ab02de05e44d9418f968a063c59583771415063e5a2835316ae251c4a2839f141605bc2a28b550d761acc40886f10f1219d45e8841b06460c9c0f281e3003e0b140af82f705b206640c783f70cd20edc23d454791b2236c14d45458d662f442c9816107e61a6c11581210316152c08f45378042074a1ffc7891441019603385250042019459c8b4516a60d4c50581710662175434086c10df207ee2498b5080cb019c2928021073e01945bf8b8d17121424095406580ca0ffc00f82f7105e18dc5e88be90d6614240fd8a2b06a617521ffcb9b172e142429b83fe8a8714e41d0453f89262d1a29ec497016114e61ca839717cd0f9e0b78a2e81df03bc1f38bfc8a6f00a42e68844873f12641cf452f973a04c45ac439f8a6a007c033802105ee14bc1cf8693046a058431b8be900d623545a24535803e019c01085c905ed14c6563852f80d62d62148c06d0521019e00f802100cd14a65c78b9d139e0b8403044bf897e2b7228fc51f175914960428aee8a471b24013451f939e14fc5d9451b8a1e211a28bc83b16b213fc5aa451396a22cac5a98841141513563a284d489a3081c0d0828e820f066c08344bf82622bca241c2e1065613ba200c07b15e50f661a986ec87930cac36d43b58b42141420083d880970d6c02543b185c22532128c3b304a102161e48add0a620ec41e48aeb076a008c579848315a6021419589f689070f240118af315ba125c1e4835308820ec457584930d422bd21e4c3b1076a09ec1e482ad00de2b34042832b13e50f2624b827b079201bc572427b84f601bc0118ada876b0ed413d847d8b922a4a22ec06f15b50ed61d882ad003e1174037899f13e60ed451f445d934627dc52183b585c201541ad819b0e710ec61d883b515ba0d4c1bf881f03d50f6611a83d887630ec41da8ada815702ac00142c38bda302c33886830b4502ae26680ab058620f42fe43b587620ed40378af315f20d4c2818640876b0ec403783c515e50ec61d8845d0769119e00f809c88bb01ac03784668883143c436443d8a1a143c57e442f80de2bf42098a42883305dc158441789da0e121dacae113e605dc20b818105b20aac1da441795ba207c17683b5804228fa1d8c0230042182c3e1439386b604d21c2c35b0ecd0d3660a8bc50cc10cf601188f085cf0d6c19e422380de04c62488131022a27dc57a807b044504c631f81158622045424c813108ba0e4c24889c6826326a4500816f09222c7409885f703b20fca127c01f13b502a62f58044810700641278b450106141c24a8b4c8107020c127801901520e1400f8a5509321ac458240838106093c00c8adb1412093c00c8b4500562d3c28584308107)) (q (ReplayFast.packedGroup 6 0xa420e5c06d05ee06f600f804880fb217c451807d037a072a12fc06f169d00763a082990cde007211fc3af0302228c3a181f9096e097c296422f832612040ea86b08447088c2488b8e844701bc2488b42840b043c0868165069d07ee15c830a83d713041dd41e181ca13420efc50f09bd046e256811a83b7052c24441d988d621aa0dcc0fd044501f60fc807c834701945694019862200620a5c14b0915063e07e800480cb01940024049864a012423e8049031e008c579418f810a01245778311097d02e61ac81da8093068c04285ff03b201240dc801708ba005c04180b9031d06e613d84230e860c8c43386890b9a01bc0dc41d984f60c44041806f15ce267c0ce83fb06b207644f9418f80de0ab44cf89f315c20edc02a81de809302142ff8017092201bc0028495031e020c4cf882d0091077e0c984c683b3015405441d186820eb416440a981520c620dcc9f315c206743ce41b78a2a115c248830f01d60aa445641af83261b1a0d1c00508dd056619a83390207171415382b681ff126424b8b8c816b066c1ad848d00e600a4291831b0772173402280471092156413780b481b3066c0d18045008e13a42ac844f04fa02d605a80d881df01b413640eb97fa0c540774005835e001404240db941614041bf8a10813b143c2868a2c8127143c2818a2880c310a452a4005800a036c04e8093035e0b2c0118a550e6a01842498a5880c30b7c03089d481b702740498005035e008c0378a73057e0d4c37089da813b001421e85508127001404e81df14a1001604980eb097606bc04e8005000204440ac8103036e03fc1658735072e0e5406d83d30a7d040e04981af0596056439a809d020606e435081fa83730b2c39a86a1074214fa081c1af05961cd40818b2a836f2ca429c8b2a82b3008c0ac41ad87262d320acc09301d612ec0d7809d000a0004088826901fe01b40ac89e681ff05645054093835e024c075809d000a03fc0dc81d109260764286806f0a7a06dc13c81ad0ce1074626080b902d506e60d78005013a03ac049806b01fe01bc209822e81ff01bc25d800102222dcc1ad8493033603fc5ca86a10dde05941c58503173a0c8c44e8b98836f02e45d6416b8a1e140c5bc415982de03fe1588205055618cc31882df00762fdc1c281050202084c0dc40eb81d606bc04e80ff02b2124c0db41598286141c1ca838f18b60b7c24b849316bd050e24b84ca81ff03ac07f410383d62ca2075c0eb0a1e0a92075c1af013a0014049806f01d6040c1aa86a1004e19745ea8ba702860bea081c16b16ed03ae5cb851d092e05c45cd892d17ee118a04ec0eb0206027452b849708fd03ae081809d14ae06bc081809d01d62954165873503d503ae011879e813b040c0d780eb013a056401181d10a7a0b2c39a837e83a314f4211840282b302740758103035e0b2c01187350046124c0db853902b102760d78005013a03ac08182cb03c2074417b41e18926125c05883f706d1074639a806d168a0dfc29e409d835e124c08180eb036e02742808904836f2d445a9807106b617ca075c10301d6008c0d786a3047d05665a381b716910276036809c81d706bc3518103000a124c0d781d102b20a5416582af07c60cec0778421086a0b3414b80890da60a1c23080ea83a3040c138806d11c60bb20acc4c91689040e00281af0206056403781d103c20afe24b833c83c31acc5e889db0f1224bc24b81e11502151453e41d186a60c4416581ab092629ec27b830902e2060c4154159835e040c03786a30a1207440ec84870ae1040e0818347087904d62868b9c820710f4081802300de288449e84f1173a14242818423092e2ed2081c1af092601bc0498b95172e0d6c0db4093804610f2038c1710b110016038800514ae024c03881af06220b2c39a83ca812701c4002856f14a900160d78071012600140818355026a0b8403082e1104e2f5415f8a0a826b0d5420e41038a8626ca002c005012601c425e81af02060f5c170813502b2125c1b483b087af008c59441598596000c1ba88ce826b0b2c1ba88270cda2f740118158820706bc4d98135092e040a09ac35b091a19d409a84971375001604981af00e200141aa83d7085a0f2c5a9442d86aa158420ec3cb1655100e5a2850b169d0eee59a850b1655001603884bd035e0eec00281ae87770b2c1ba89b7092606dc4da41d583aa145a049c1af0776107404943d793660f2e29c81ea878326cc28589bc800b008c0028b488777024c03884bd035e0b2c24b818105b20dd41688bd5004e008c1b9437580461cda1b9c85b1689040e4d985071375024e0d78093092e02c435140f386aa07aa049c071097a06bc0118b4b13622d142808092815705bc504409385961cdc246819b06360dd4504407186e6024c05584bd035e0eec08180f3013e01bc532807113b5040e2b383c10a1e2994170835309de040c1948a7a8783123433a842d03bd0eee1b980ab078a06ba1b9c093097a0d1e037829b804629ca079c50f1045024e0d783c100de0d5418882cb012603cc2258b7d0a5228b2079c1af015610741e04093835e12f405583c100de0d5404f8569083a03cc049810383a20764243858d02ca040c50b40f38ad20f5a049c3550de200a424683bb17e20d1c33a843f08360bec201809307960dcc2cc80f30a8e0a6c413895087af) (q (ReplayFast.packedGroup 6 0x16c410850b0a1e097c1728a1480b7018c05a86a300b5028e02b82a703aa00a431487eb0145018e0378b4707d2282202bc2a700e2018c02b849104f5015e15380710922018c21880568147028c21889dc816b02d41f489d90dee278a05aca750dee2a1a051c64500b605bc3518a2280b7087c0c986450c4605bc0928a1d00b6260a031c063060a0f342a94063893603bc01485cd0aa604942188195179a261c4be86f30169015e50f8a190172275a007c23f001d0106020802304390106010802301320542007c00f008204e42958b5280830a9c031800f01d2015c01080c0801f018c02b82a702e202fc00781d5106606040698742801f0104007802114f1003e014861f008205c400780a30a3a07240108a56817f0a9c02b806302e202fc0ea850f0a1606043a18b6101a70b641918127098502fe01080290b9a187c0208171017e0fa400780a30a3a07244ea40bf81ea05844ee406380c602fc02b406380c601c402b82a701a60f744e440d381a600843d940d3805218a4476866080c7015c15380bf00c501c6247836880c7123c010807080af018c02b82a702a6034c3a1832301d204e42468be902ba0fa451880e711a62d220aecb9f11a62eea069c2a700ae018c0a981d501a603a20a9c17102a605741d781810e860b6419181831066049c17f81870a1a2d1452b801f08220d7443d418788ce2a020c1c1710d5e00a43748bf70ac617342c38183175a0f7c5ca415d82e207543578bf702ba0fa400780a30a3a0724505415d975a2d443d18ba882a705740c0874305b20c8c0a9851b0a1e100c26284671041054e3a1832303020b641d781710d5e1ba45fb85630b0e054c0c1c127014612ac0ee854d0a5905760ea846d02a7010428e80f5003e066207aca8704662962074cba716a6039c5d9406380c60c143a08603075a060c1a2408b967a01bc5c44063854e015c031848f03020b643a1832306d2022c0748bb116a60e044e440e9854e015c031848f03020b643a1832301d2022c1b480290b9a054a045c369005217343578bf702e20fc404589cf07be2712045c3690d5e2fdc0b883f1084e064404540e986d200a401385cd17aa01c40c382d1042e03a453d81af16a503a60138bd501ea19fc5d0407186d21abc5fb817100820fc4229406380ae0a9c0ea806301de01c43578bf707e205744e4406383aa03a40318187038612345f4802717aa168c3d94187967a29bc15a8b9083070e0c346415d9302272c4e7840d1389054e0ae898513a205bc0a9415d8d5e2fdc1f8806d003e238a0a9c0b7003e09b2077c01f01dd03d62468be911a6085c37840e980c62e5c53d86a31711018e3578bf702e201041f88195131e079c4c8405780c6008424882a701d2060414582d901ea01c418e851f00ae18bc2868a5681eb015c088850f078204e4410882d05fd03a60ea82a70922018c290802100ae0be41d182d70b89018e0418491054e018c2978071063a03a408085f70c3a186c1198be917a215e45a28a0b0bc60c5a031c491054e03d403181398a16143c5b340638106018a07ac183022212440418153054e05c403181d50a1e0f041d7882d071e1f32074cb97022a2d4a069c0c1003e08c45e640c18182087c3d940c196b62a0c15a8bba80b7026402d40638892015e02b8063102e0fcc4ef40638c8a087c1f340578d5e2fdc0b8804107e203d2006c063001a088c016c33b055e0b2406088af02f61c82006c22300c605740c3801f0482003401684b1168900b600f81d1022203a40f980d304460f4420a81d516b2282c55481ed0d6608d42e5877517a200b405b400d844605740c3801f0992018c111815d030e007c20a81d500de007c08880e9044615043a481ef03ba007c3598bd10d0a0d0c03683fb0daa1bdc4f3891306960d44191832f001a0b24060890b00ea05943a2855500ae057c07281390e75061e11181d5030e08bc358822303aa092c52b4187844607540c3806f0d6229520c3c06f044607540b182a882bb057400f831303d22ce20aec1d502ba1ac4535415d80de1ac452940e9821e007c130827c81770cfc46f406381d202ec0e28063003e14c41318233032a057403581dd030e123c5624263968a2aa40ca83d880c7193c08881a500c608bc11982110b8e19d4090810b07ca059416c82d105560d4c539422f845e2a020e2c0e90176193c0e28263003e08445f484c907f62efa131c111034a01bc031c1ab0e6a0654108867517d20b4416c82c50646018c116872514aa282402a89b0838b09bc037822f14c103a60a5822306760abc0ac82c9018222bc14b8745038a03a4367810c84470ebc42f818111461d0c0fc8387099e098a05dc64f0222088c5c78b7f13862ce450d8233032a01ac2e38ab90242007c1f28a6b0356248c0d280bb1199088e111806f166e08441fd806d17d21bfc2718aa482b3056416282c905fa17120e1c06f169104b624881c305220ab400f811100fa075409681d507a211a4554412d80de06640138bc300da04b44cd42ad822201f40ea824b004e1ac45e1898b025a2962148c2ad003e0a4429842ad822212440e1807d03aa0ab43588a80855b01bc154c6b114c10a9e29a8048854b1d1c53e427d84fa043211fc111047e0754124428784661daa11fc011047e01f213ec439021109ee00f831284e30534205426f803e) (ReplayFast.packedGroup 6 0x39e0378b1081a701bc5824009935220640044059806600a410082330b9a16fc02c87a0816f141c2878b0e8157008c051c36b00d613d2029c5650c8e07da01fc131163100de287850d164900ce01b80ab07ba02dc01f8037015600a42e6802b0066014c051897e807f008401f40b7806e02ac218403f806e00fc05580b7005600cc1ee8083137a26c411b86f6816f00dc1df80ab806e00ac27c8032807f00340198037005607ac50283e909222cb201bc01b0092008400d800d15ae00cc4f98adb0106267c00d8add01a6124456f4033807e00dc0198431140d029e0b785f8806f00cc01b802b0a362ce201fc033006f006c56c403381ce017c01f8033006e1acc5e8802b015601b40118053014e28d2055ca0b14ae029e0b7863c806f0084019c0370066191405380aa8067295401989d480e311444cd4037806e007c038816f02e901c63578bf7020201c4093826d155501c63598bd10056315c05b88e500662d3a01fc05f0056039c031803f01ea0d8c03880ee81eb2084412403f804200ac01f843300c503be41980e98a162d82050ca11141602844bf40a7804e2f0c3598bd1091a2fa418d8675032619141aa8c0905f61a3c60a8bfb0cc21a6c0b68167008e106c22182dd05b609ac10688e911ce11ea02fc01b010900ce3578bf70d662f442468be90b6205bc1f986e1065600cc01a88a502c20fc408281230696017c053841f049a0d8406540e7801a039c011826881cf006c073802b001a2b5a073c00d16522c9c0b18b3481bb143c41940db8afa0a143ae40d794b20d5c52d40d385d206cc1cb8bee8183123c05840bf86621abc35985cb0d822f442f140b9846a13fc62b40af85a60b541be82df0c5626341ac89be812b2a0400f8ac680c728542858a0a80af1cac5a54053942a275443789e68027042c38081b1002501165be806f1669006e00d809500ae092400680b1015e014c24780b5008a19dc13c8062812b006c124805702d2018e010801c80af006c05c8249001a018c057808300ae02fc04a8211189e02ec19584910e4602d205fc50f0a0605a4035801d003e2b0a02bc0570a1e140c5cc40bb890a282a05cc01b0172092400680af01820034057850f0a06024c5cc8ba9065605a40eb83d107aa007406b80dd0766022421740b9801a092405c848f017e02ec1b940bf801a02fc24788a3029a048412480b90a12143c5cd8219139902fe0068249017202fc060c05701770d4c10880bb0cea2fa419582d506320e4450540bf8492003405c850f0a06024c5cc832b0177234410840b9891e132a057c16b081e2caa051c023010501f626d84a480370654240400d801a00ac00d801708020034015801b00f9014e05180b08037044400880530162006c051c49500c7018c0578b3880c7143c29b405380a60924006806300f60034015807d802e072a031c00d0056005c56d40538492003400b802b03a60122020c3a705e9006e006802b010a014c08880110036018c020802100ad01d65b1850116a5018e2878503008200845cc4053849200340158084808b173431486a480830d4c108867517d2156a00dc00d00560444024801100c6006c00ec39f0145006e00682cb0082044401580490022018c011805306ea067402b80db0586011402a8095001a00ac02480630222004400e80b50162069400d4057969614045a24053805601242878503042219d45f485a300462e62008c0570021013e07d810a80230ebc00882268083018c020800d00560124088807d002202c40d2804f016a028c00dc00d00560124108831b0cea06540a482cb040a0d6c0f982d1008a0b6402982c70a6601d400d81450242090c1a684e70b5208ac24e884b0b0a0c7c0d540b590622d4203ec063008200340158049022201f4027805b012a0b9c051c81d14ad02562c889b280c70034015824900910026171800880b706645a8404f82d20e7a020c025001a00ac024814b02220564203804f05b2016c19d832105920a5c1a4845f08c20b4433b862900c61b3c020407f8e8a051a020c10f021a1d14090804080c7018c613808e80c70a740f981da80b70444006802b0092013c0ac840708ea015c00e82cb00b6043c086807f0bf60c042ab858108be0c8202dc111001a00ac024804f05b2015c0ac840708ea07cc2f0805b054216ac0c28585021608ac141812100c619c433b8bd10c52045c04a819d13aa1dac52d409582220252031c2d305a20ecc1a48464809f015c0ac801d055e0b1402780f7080e11d402d85ab04b1016e11e8582809f0a740f98701029e076c0274057830212cc45140418232045c0fe818b051d00fe201850f0269003e05d81028013015400482fa801b003c01f812d001900fe007811100ae0cec1f182af05921d0c45781b7062a00fc020830c807f015c007833b0e86075401182a70e8200fc02d824b00c500fe037855300da00fa02bc2a700ae028c05a80d301720da424a8466817302fc06080e9022a039c1e28b86816b034c0c0874305b20c8c05c80b51066143422340b5849602d2074cb9507d22882069c1d5017e03040738ba9048e2892060ca0b07d22d4205fcbad07d228b205cc52f173a2e3c2628a80816b134c52b40a380ae0a9c03884910146092c02d40a3968a2d640b18b3880c70f744d9405b886228b202bc44900ae0a9c05187430646)))) (q (q (ReplayFast.packedGroup 6 0x1fc59681b3168d01fe16580cf06ce19fc599407996562d141e48b5080ef019436184970222001c004849900872cec59f8a0716822c9c59b80cf09fa12e201cc17b026900d603b803901a6007c366803501aa00241aa800708ee0cac347838b0d06302c021806f00aa2c744d480df029603d201ac0d3003e1b3403b803900f200240378355000e2c4c195868f07161a0458e8bf5029600d407b854a80f3034c00f86cd00120d541f583190d062f54003806f16260b5421583b3011226a201ac0350062059402a8299135100e601c807780de280201cc0d300de068c00384250ca62c4c001839b00120cac25082c08013002424a80090932001c01180d310fe007c3668477091a2fa4037891f1401002608c8065001201dc06d823b0072050424b810f03ba001c0118b6f17062e045c28b7f0a9e0cda03bc0db047600e424b81bf00ee007c002407782ca0bb201ccc2501b6000c2c981f90752124c01c400980ca002402ec0030b26124c06d8c2503f20ea411d80398a4e15fc2d485188013125c0df800905260cac00f86f106b20012004c00700de2dc2003c023000e019401c800d01a6017403b805d000e0194011800d007200245818b07010602dc4d2807909222c2203cc0290c3e175c0b789fa80ef06e408c405d800e06f201cc00d000e019401c84230ca501060bc833f017100e60038065004601040694009800e01940118495003e051436680d30246002458385390d4500260038065092a123c00f81450d9a008c069812300122c7428780f28013001c0328495003e051436680490046034c09186a30a1e077c01c8009140100e600183a5052a0eac01c81ba800f006c011805d01a6108c32980070083003c3518114801f140441c400780ba006c09181d10082053415b80e100ee006c02e80230846125400f80d3000e08e4007824311ae135419186cd01620332007c1d1029a010415b81550136021a003c079029a010401c80c500ee017424a80230106003c084820b000d01de0e8814d00820adc01c80230106003c02e829f054208ec2d580ef0212055c2c080770102042a007c4910036017400f86cd0846030401180d3001e10ec091400f80ba052c07b80b300fe074400785ab01c6102400f8023035611941d9801b0d9a021413880ef018e126c069809f097601dc087816501b227fc4d3819b0bd1036616185d30ce2056c06c40f7847208ec03f40d1899a12bc44b408781c2021a030c6a301ed017624b84930932036c11d80d10162007c02e8061004e1acc01d868506b21bfc1f585850b3e066c2744061803e125c24980db0476034405884990046017401485cd05620594087810b03ba048408e8061170a2e0c0298b8080c301cc1d98060829b0bcc19f82c48237046c35940e980662c0a06ec83301ba03a20a4c06f16e502960a38652807330fc01c402f80aa06340cb80a5005d02a61ac819b0151051e1ce8256822b007c36640f982e223ba069c0d3163102e644b84f302f100b60168b18810b0d6c1ac8b1480fb0214568402d86522c7a002c499000a294c24c837b000b125c05c806f000a00b4152807d0596017405c80f900d6008c51b40f9844601bc4ed899314ca120c53940b9859601745308a5714be10140368a55004628d203ec02d054a0c0c0024061811e037c06d400b8016047a016c07d0596017408a80050172124c28881d9005a018407c806f13260aec53c406194c2018452b4115809e001205cc005009e01f405c8a65022a01bc34f41158a2201f4165805d03b2123403e8a650cea19fc24b8a688173144403e82cb00ba07642468c4f022a264c54089db05c22464395896b0c2e0d24539832307360c840118189146e135c0b280b8822b0d7c24987ec80fb126403e40ef81c6031206dcc250e8a045202ec05d00fb1a64535405d892e036c077805d00fa0b7c2498a8480fb051c23f861680bb051c03e83bd0a0e017401386af0d162f545ee839905820b541f5832306920c84249837c828f0e6c1ce814680fb0ef428382df00fa316c1c482a481df29fc52b849314f20b7c284892d0eee158c5e880ef024207dc25482a509d61b6c191889681df001408581650206226c0af40db8292299453f849301b60a9427e8a790a9e01742c780ef14e60cec075845b059103be15284fd000a0aec027899281b7001407785930542036c24980eb0c1a0fac26680d1029e29ca0a4c005029229a40a682a501de164c15080db092603ac30683eb099a034453b814f82ca0d920a6c0050a02124c542814d132e013e09f804e829b0aec53b80230f91052624986870292108c1524149877a141c0a4807d05b201bc15783ed14a905261de814905b20abc1628a7506460a320a4c14914ea008c3d541498a0e0ef4396866880fb1aec2a7805d004e19d4178856b059e01f429d414780060a920a2c01b00560122050c0a1140904ee58c801b00562bca08ac115021504e61f08086826b04ec08540d1899a0cfc0bc40b38b2e05f40f980d104cd026e1108225021901e60aa81ef013601e40598086825b086c38941258036005a091cb03023301bc58b411780de270a081c1550205045609e87450c09040e10387448203124c361817b02920f0c07dc13f009e026410380e5010d03de23889c481eb1d1414c40ef83e21d14085810f03ea04f202fc02b00bd) (q (ReplayFast.packedGroup 6 0x2ca40118272805f2dcc595802304c900b600382a704e6036c07d801f000a000c0168045005e2cac4d68055140900be119806f092a0f6c5bd402d803e00140008003008a00b42538b2a805b0004119820701be09440474007800e0214153801b000e11da00cc01b0139001e153802f000e0064037802d00620172016c06d0031001e153801b005e010c016801b000d00b6153802f0032006c0fd802d028e03240608652805b006c287820313f5006600d80430072006c06980190656280200cc01b005a2c1c43f80d3006e199c01f801913521c8c01e403f8002006c069802d160e21fc01b866706da00f62478b1c806f1a1424a822d000100b600d80d3006e00f4583802d03c613ea016c01b005a000c140403d803626a40698083006f006c0008377140100be1538037005e017401cc02300360a2201bc2a7005e0174037806d0063006c05c402f803600bc018850d160d00c600d802f127224dc359848d0d0a313c01b8a010656229439580c90de20fbc1fa83cf06de11cc2e8803104662c1a018c01b14021bc404f86b30ada2f4c62b8173019600c401e8114806f1acc3428bd1005e006c54e8235017a1bcc27080c2805f1bdc195801b0cb500ae0108048804b026c08f4009808201bc02080a300122c2c00180430a1602ac012802b01062694499809d0d9a034c04f80290b9627ec2d9861f0b9a0cbc0b783f311c2058434d812f048a00ba015c0d301fa0ff41fd803905ed002601580090cb100ae0348001007e1254015803701a500ae0158069000203f40dc8b0f015a010c05f89fa807f00dc069802b007e2c7425a8a00807f01a42488000806f008436682b3005700dc03f80fd0a16010c01580d30a1e01a400080b70032123c4d28b09105a1afc4fd4037806e003c329403780d2000407e8b07007e00ac01b406985960092004c06900de00244fd40699402002607e84bb004a01a406980090976009403480d30666025a034c0f9059601a401080b280d30ccc0cd82b1060e096c05384c704fe18dc31881b506f2313c5fb82c1020a0f3c109813705dd00ae092802b00ca01a4010849500921b3407c807710fe0bb2034c12500ca01a403e4077824a2c1c0128021092a02cc05b82ec80d30494012c0250156034a015c33b004600ac0bf889c804b0094020cb07008209d45004041960e022450040398006010a012c001004a028c00f80f30165009629c8001800201940128122805701dc2c9804101d500960008025006601bc019802b09b1009601c8aee800300040ff8a1a800301e40748079014a02540458b3900d2000424b8067004a2d045298003020e2d0a04ac079014a2cda03cc06f00362c5c045807900d21b0c0b28c5700d60bb41198ab900060252034c06901762ce418980a5166e2ce40458003003e2d0c529805587f6015405440bb811601bc0f48003003e2e3c49e8004811702ec04540c1873606a205dc0a5017623cc05d80c1018a29ac00f81e8818b01e417540c180de02ee00d8b030176281c0528b37096a01e600d80790a1e11545814079803601e459c40a5864e09dc1ff40798a1e142407f8b1680cf008403c844900cd01e60198079013b007c05140798182019c0108079135e2cdc503844d096a027459e40798182019c01080c51362282403c80c71652248404e80a4818f04fc085816500be2d3408d8b4b17a203b40af81fd1135031603380c1018a01b400f899a818b007c12e801f0a0e01b44f384b5013a2ab2060c02100ce007c036844480cf00cc01089b3160e2d5c59c8b451416019409f849316a2007c1a98aa9076a2d644078b2b021a0774033832306620b141648b53073603442b28b5480cf019409f8b4509262d44085816500ce02745a940bb89262cea05cc023152d017e1d7805f035101a608b89ae80a301a402840b3831e1b32052c2b911d6249c5a440a181b6081c00f80a101ca023a04ec13f0139028612084dd03c102760858701021a040c08f809b009a04b204dc19f0342090a049c49301b602bc06f82070c69022601480878c3e173447081cf02c102160198b0081030dc458740598a0a016203fc5010ca5018e04e806280f7024c05d4079871a0dca03bc0030225017e211822280bb006c069404381ce2c9201ac1f504a900260988b06800f028c001c03500de00242498023000e005c58089fb006a034c19580a500060e6c00b89fb000e2c04069832b008600d429c80c88087005c02180090922048a021c493001100d601a80170012124c58340358012124c01a8017803600ac00b8039097e149201cc06f0065002601c8009008601bc019800980ba008c04182cb0072001c0048b0716022c2402f89a50c5a0e6c1ce80031619017e5838495016d017601c805d0246006c01585ff0085017602f8039000e01745808b090046034c0f289fa80bb00e402f8035804600d2021c01b002e01ec09d40398046019402e849900ca040424b80b10e5a01dc24b811100ca010c01c806502fa001c00f8103015e0ecc04780df027a069c08f4043800e0024021407780f201dc03286c3092e02c403f82cb00de007c002802717aa0ec44e289c7122a0bea03fc49700ca1b0c03b80b100f2001c0378b7313820aec5ba4079892e01dc058807916aa0e845a54079892e01dc3578bdd000e019436180a100f21abc5ee802717aa) (ReplayFast.packedGroup 5 0xc0218b070466007c02586cc802b006c00280a28027006c00280a300de006c002801f0d9a2c3c002825300460172006c00d000d002e00380050016110401981a30a0e2b52005c005003602dc002801b0429001600a802f00ca30942498031000a007c0128499000201c4005853d0919002e02d85af0cea0b8c31583b3011a023c048804d0015001601884930932000400280130c662f4401d86b3016a00b400e4013800a1264000803100ca124c017802705b20b141918035006e2d6c1718013136d00de01b80b5041e01ea01bc6b302b6106420b8a0c806b00744ea8a5b02ee035a013c027003a275452c8a5b0c0e1e74090889a804f000401a867117aa056c01380b5005b105c016403585460002002c499000200c4002853d0d46123433a84970c1606b45a24031806a14f4018848d0cea124c1e8806f006e007c14d402580ca04fc3858024806f04cc2ef893a8063123418d802f03360d6c03983f9008d00be104806500be00d4058802f0926007c01081fd059600c403380370576016a018c02f003e10f2017c49900ca013c018800103fa0194104849300be00bc1528a5714be03b452c402f81621a8c01b802300b600bc4dc89bb01da26ca017c0b1005d00de5a58b47168a03b45a6403180020054249806f00ca0f441048207004602c406d80130d662f4401b86a300622e5201bc06f14f6093c53f8a73050e04ac540403181620184017c2e31299005602f8064800f0054153802f000d00b603a850f005900be0178101092e00bc01b8039000a217c0b280db040e124c01880df0046023c1d98499000204a40574031805e00dc01c800503f2036c249829d086e08a42a48369006100e60fc849301b60a7400f8497086e08a42a480a0806f00bc06d8207092e00dc0d080e50932047c0478139078e11e422c8050806f00bc01c8003006d00e624b802f0a7a028401c8023004e2f5424c8093000100e60178497014200de00284930a7a00c624c802717aa00041e88707054500be018806f092600c401b8023092e00bc00984990e0e185c35c839b0352241201bc497092600c4017801309321abc3838bdd0c2e1ae41cd81a900ae284201ac499000100c62498497002600bc3578bdd09320004289803107a20b8415e801f0762071a018c9c9122e271a009c13f0132004a017c0b106d2228c42f81f903e203c43558519006900b60e08b52802b001c016802f00de050c5bb80150926285c25a8b74802b124c017803100de00545ba4031829200ba00ac023002900be2498b2d165e125c27684cb0d66009c0ad8bd509322ccc5958001077a0e14315806714a100b6016802f00de))) (q (ReplayFast.packedGroup 3 0x3c351806b09ca1b32006c4950005002e0118007002a0a9a001c00d0016000c015400b8006012422481a28007000c000800b000e001400d80130042017c3298491003a2c740368023153d007600d80050d9a0bb40b2810f0216077409080530101004e00380050022001c00280030002006c3298013058a0b2424f82d90736007c2ee801b000a194c16282d905920e6c00e801b000a020200fc01b000a2c8c58e801d8aca128c0fb4013800e0c8c005801b000a004c366801f0029004e00280cd00b9000e0058007054e006c0028013002a28040018b1f0d662f443ce801b000a007c484400380260054002801b1646) (q (ReplayFast.packedGroup 2 0xc0028007001200a4031816f039a17bc24780dc8013001400080030012021c1968127091e2892004c06f0009001e00b8002800b00cc001c00300120002001c06501fa000600682a7000e0014005805d0036000c00c86cd002201fc351849500010036153801b000e00140068001001601740088653160e) (ReplayFast.packedGroup 1 0x2c002800100060024014806f010e001c02c8a2a800f001c516400b8012001c1b440098002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21323 : (runProg 6 (evenMask 217) (s21323,get4 s21323 0) p21323).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h55 h66 h67 h70 h74 h75 h85 h89 h105 h114 h115 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have good : Claims4 f s21323 := ⟨⟨⟨⟨⟨⟨Z141,Z5404,Z141,Z141⟩,⟨Z1375,(R (R Z6964 u70 70) u105 105),Z1375,Z1375⟩,Z2315,Z3451⟩,⟨⟨(R u75 Z544 75),Z5707,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1600 96),(R Z7157 u105 105),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2479 112),Z3661⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6136,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1858,(R Z7578 u89 89),Z1858,Z1858⟩,(R u49 Z2901 49),Z3875⟩,⟨⟨(R Z1143 u85 85),(R (R Z6724 u70 70) u105 105),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u112 Z2070 112),Z7770,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z3155 u117 117),Z5172⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z5462,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,⟨(R u96 Z1451 96),(R (R Z7009 u70 70) u105 105),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2359 48),Z3498⟩,⟨⟨(R u9 Z619 9),Z5813,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1645 96),Z7421,(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2647,Z3758⟩,⟨⟨Z989,Z6332,Z989,Z989⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z7615 u105 105),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,Z2988,Z4812⟩,⟨⟨Z1191,Z6797,Z1191,Z1191⟩,⟨(R Z2159 u10 10),Z7810,(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R u55 Z3222 55),Z5231⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5541,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R (R Z1517 u85 85) u89 89),Z7086,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R u48 Z2403 48),Z3566⟩,⟨⟨Z660,Z5862,Z660,Z660⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7469 u105 105),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,Z2750,Z3810⟩,⟨⟨Z1019,Z6448,Z1019,Z1019⟩,⟨Z1967,(R Z7703 u89 89),Z1967,Z1967⟩,(R Z3025 u51 51),Z5001⟩,⟨⟨(R u96 Z1242 96),(R Z6841 u105 105),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u75 Z2233 75),(R u112 (R u96 Z3309 96) 112),Z5302⟩⟩,⟨⟨⟨Z386,Z5586,Z386,Z386⟩,⟨(R u96 Z1559 96),(R Z7127 u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2436 112),Z3620⟩,⟨⟨(R u75 Z763 75),Z6020,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z1822,(R Z7517 u89 89),Z1822,Z1822⟩,(R u55 Z2807 55),Z3847⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z6608,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z2025,(R Z7722 u89 89),Z2025,Z2025⟩,Z3092,Z5107⟩,⟨⟨Z1316,(R Z6898 u70 70),Z1316,Z1316⟩,(R u112 Z2275 112),Z3372,Z5362⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5414,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u75 Z1406 75),(R (R Z6984 u70 70) u89 89),(R u75 Z1406 75),(R u75 Z1406 75)⟩,Z2337,Z3456⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5751,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1605 96),Z7166,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2484 112),Z3670⟩,⟨⟨Z920,Z6152,Z920,Z920⟩,⟨Z1865,(R Z7582 u89 89),Z1865,Z1865⟩,(R u49 Z2908 49),Z3880⟩,⟨⟨(R Z1147 u70 70),Z6735,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u112 Z2076 112),(R Z7777 u105 105),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3163,Z5186⟩⟩,⟨⟨⟨Z262,Z5480,Z262,Z262⟩,⟨(R u96 Z1458 96),(R (R Z7019 u70 70) u105 105),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2364 48),Z3506⟩,⟨⟨Z628,Z5827,Z628,Z628⟩,⟨(R u96 Z1649 96),(R (R Z7437 u89 89) u105 105),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R Z2651 u50 50) u51 51),Z3762⟩,⟨⟨Z995,Z6365,Z995,Z995⟩,⟨Z1930,(R Z7689 u89 89),Z1930,Z1930⟩,(R (R Z2996 u114 114) u121 121),Z4824⟩,⟨⟨(R Z1199 u119 119),(R Z6811 u105 105),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u74 Z2178 74),(R Z7820 u105 105),(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3250,Z5256⟩⟩,⟨⟨⟨(R u69 Z328 69),Z5562,(R u69 Z328 69),(R u69 Z328 69)⟩,⟨(R u32 Z1523 32),Z7097,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u48 Z2408 48),Z3579⟩,⟨⟨Z680,Z5870,Z680,Z680⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z7482,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,(R (R Z2757 u50 50) u53 53),Z3823⟩,⟨⟨Z1029,(R (R Z6508 u89 89) u105 105),Z1029,Z1029⟩,⟨Z1977,(R Z7707 u89 89),Z1977,Z1977⟩,(R u115 Z3045 115),Z5056⟩,⟨⟨Z1255,(R Z6864 u105 105),Z1255,Z1255⟩,(R u48 Z2243 48),Z3322,Z5311⟩⟩,⟨⟨⟨(R Z405 u70 70),Z5651,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨Z1572,Z7135,Z1572,Z1572⟩,(R u48 Z2457 48),Z3639⟩,⟨⟨(R u75 Z769 75),(R (R Z6059 u70 70) u89 89),(R u75 Z769 75),(R u75 Z769 75)⟩,⟨Z1834,Z7522,Z1834,Z1834⟩,(R u55 (R (R Z2813 u51 51) u53 53) 55),Z3855⟩,⟨⟨(R u21 Z1098 21),Z6628,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R Z2029 u119 119),(R Z7730 u89 89),(R Z2029 u119 119),(R Z2029 u119 119)⟩,Z3105,Z5113⟩,⟨⟨Z1329,(R Z6937 u70 70),Z1329,Z1329⟩,(R u112 Z2287 112),Z3382,Z5380⟩⟩⟩,⟨⟨⟨⟨Z187,Z5423,Z187,Z187⟩,⟨(R u32 Z1420 32),(R (R Z6989 u70 70) u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R Z2344 u105 105),Z3463⟩,⟨⟨Z565,Z5777,Z565,Z565⟩,⟨(R u32 Z1628 32),Z7402,(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u115 (R u113 Z2604 113) 115),Z3710⟩,⟨⟨Z936,Z6300,Z936,Z936⟩,⟨Z1871,(R Z7587 u89 89),Z1871,Z1871⟩,Z2946,Z3885⟩,⟨⟨(R u21 Z1159 21),Z6740,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2095,Z7790,Z2095,Z2095⟩,Z3184,Z5194⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5505,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u21 Z1483 21),(R Z7030 u70 70),(R u21 Z1483 21),(R u21 Z1483 21)⟩,(R u112 Z2378 112),Z3517⟩,⟨⟨(R u9 Z637 9),Z5837,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1654 96),(R Z7442 u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u115 Z2662 115),Z3767⟩,⟨⟨Z1005,Z6384,Z1005,Z1005⟩,⟨Z1934,(R Z7694 u89 89),Z1934,Z1934⟩,Z3006,Z4881⟩,⟨⟨(R u32 Z1215 32),(R Z6831 u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2183 u105 105),(R Z7825 u105 105),(R Z2183 u105 105),(R Z2183 u105 105)⟩,(R Z3262 u119 119),Z5286⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5570,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1534 32),(R Z7118 u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2428 112),Z3594⟩,⟨⟨(R u74 Z703 74),Z5934,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z7492,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R (R Z2781 u114 114) u117 117),Z3827⟩,⟨⟨Z1037,(R Z6543 u105 105),Z1037,Z1037⟩,⟨Z1988,(R (R Z7712 u89 89) u105 105),Z1988,Z1988⟩,Z3060,Z5072⟩,⟨⟨(R u9 Z1264 9),Z6877,(R u9 Z1264 9),(R u9 Z1264 9)⟩,(R u48 Z2254 48),Z3333,Z5330⟩⟩,⟨⟨⟨(R u74 Z497 74),Z5680,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1576 32),Z7143,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u48 Z2467 48),Z3645⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6080 u70 70),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1844,Z7533,Z1844,Z1844⟩,Z2866,Z3862⟩,⟨⟨(R u21 Z1102 21),Z6656,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u48 Z2038 48),(R Z7734 u105 105),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3117,Z5134⟩,⟨⟨Z1348,(R Z6945 u70 70),Z1348,Z1348⟩,Z2306,Z3390,Z5391⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5430,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1432 32),(R Z7001 u70 70),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2349 48),Z3489⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z5788,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u32 Z1636 32),Z7413,(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u115 (R u113 Z2617 113) 115),Z3719⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6316,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z7605 u105 105),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z2965,Z4768⟩,⟨⟨(R u55 (R u21 Z1163 21) 55),Z6780,(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨(R Z2104 u33 33),(R Z7800 u105 105),(R Z2104 u33 33),(R Z2104 u33 33)⟩,Z3207,Z5204⟩⟩,⟨⟨⟨Z308,Z5534,Z308,Z308⟩,⟨Z1502,Z7076,Z1502,Z1502⟩,(R u112 Z2388 112),Z3525⟩,⟨⟨(R u69 Z653 69),Z5852,(R u69 Z653 69),(R u69 Z653 69)⟩,⟨Z1712,(R Z7454 u105 105),Z1712,Z1712⟩,(R Z2680 u114 114),Z3774⟩,⟨⟨Z1015,(R Z6423 u105 105),Z1015,Z1015⟩,⟨Z1955,(R (R Z7698 u89 89) u105 105),Z1955,Z1955⟩,Z3018,Z4903⟩,⟨⟨(R u32 Z1221 32),(R Z6836 u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2200,(R Z7832 u105 105),Z2200,Z2200⟩,(R u48 (R u32 Z3283 32) 48),Z5292⟩⟩,⟨⟨⟨Z357,Z5577,Z357,Z357⟩,⟨(R u96 Z1549 96),(R Z7122 u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2432 112),Z3615⟩,⟨⟨(R Z747 u11 11),(R Z6001 u105 105),(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1818,(R Z7513 u89 89),Z1818,Z1818⟩,(R Z2786 u114 114),Z3831⟩,⟨⟨Z1041,Z6584,Z1041,Z1041⟩,⟨(R u55 Z1993 55),(R (R Z7717 u89 89) u105 105),(R u55 Z1993 55),(R u55 Z1993 55)⟩,Z3075,Z5086⟩,⟨⟨(R u9 Z1273 9),(R Z6893 u70 70),(R u9 Z1273 9),(R u9 Z1273 9)⟩,(R u48 Z2261 48),Z3341,Z5353⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5692,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1580 32),(R Z7152 u105 105),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2474 112),Z3654⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6112,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1848,(R Z7549 u105 105),Z1848,Z1848⟩,(R Z2888 u119 119),Z3869⟩,⟨⟨Z1114,Z6704,Z1114,Z1114⟩,⟨(R u48 Z2048 48),(R Z7751 u105 105),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z3131 u53 53),Z5164⟩,⟨⟨(R u74 Z1353 74),(R Z6954 u70 70),(R u74 Z1353 74),(R u74 Z1353 74)⟩,Z2311,Z3433,Z5397⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z5406,Z159,Z159⟩,⟨Z1378,(R Z6966 u70 70),Z1378,Z1378⟩,Z2318,Z3452⟩,⟨⟨(R u75 Z545 75),Z5731,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1601 96),Z7158,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2481 112),Z3663⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6140,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1859,(R Z7579 u89 89),Z1859,Z1859⟩,(R u49 Z2902 49),Z3876⟩,⟨⟨(R (R Z1144 u70 70) u85 85),(R Z6725 u70 70),(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u112 Z2071 112),Z7773,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R (R Z3156 u117 117) u121 121),Z5177⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z5463,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,⟨(R u96 Z1452 96),(R Z7010 u70 70),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2360 48),Z3500⟩,⟨⟨Z621,Z5815,Z621,Z621⟩,⟨(R u96 Z1646 96),(R Z7434 u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2648,Z3759⟩,⟨⟨Z990,Z6348,Z990,Z990⟩,⟨Z1924,(R Z7616 u105 105),Z1924,Z1924⟩,Z2991,Z4815⟩,⟨⟨(R (R Z1196 u85 85) u119 119),(R Z6799 u105 105),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R Z2162 u10 10),Z7811,(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R u55 Z3229 55),Z5234⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z5549,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z7088 u105 105),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R u48 Z2405 48),Z3569⟩,⟨⟨(R u69 Z664 69),Z5865,(R u69 Z664 69),(R u69 Z664 69)⟩,⟨Z1749,(R Z7471 u105 105),Z1749,Z1749⟩,Z2754,Z3813⟩,⟨⟨Z1025,(R Z6494 u89 89),Z1025,Z1025⟩,⟨(R Z1972 u70 70),(R Z7704 u89 89),(R Z1972 u70 70),(R Z1972 u70 70)⟩,(R u115 Z3030 115),Z5028⟩,⟨⟨(R u96 Z1244 96),(R Z6849 u105 105),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u75 Z2234 75),(R u112 (R u96 Z3310 96) 112),Z5306⟩⟩,⟨⟨⟨(R Z401 u70 70),Z5597,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u96 Z1560 96),Z7128,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2437 112),Z3632⟩,⟨⟨Z766,Z6024,Z766,Z766⟩,⟨Z1828,(R Z7519 u89 89),Z1828,Z1828⟩,(R u55 (R (R Z2808 u51 51) u53 53) 55),Z3849⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z6612,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z2026 u119 119),(R Z7724 u89 89),(R Z2026 u119 119),(R Z2026 u119 119)⟩,Z3101,Z5108⟩,⟨⟨Z1322,(R Z6900 u70 70),Z1322,Z1322⟩,(R u112 Z2279 112),Z3375,Z5374⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5417,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1408 u89 89),(R (R (R Z6985 u70 70) u89 89) u105 105),(R Z1408 u89 89),(R Z1408 u89 89)⟩,Z2341,Z3458⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5752,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1607 96),Z7171,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2487 112),Z3703⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z6160,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1866,(R Z7583 u89 89),Z1866,Z1866⟩,(R u49 Z2910 49),Z3881⟩,⟨⟨Z1148,(R Z6737 u89 89),Z1148,Z1148⟩,⟨Z2084,(R Z7779 u105 105),Z2084,Z2084⟩,Z3179,Z5189⟩⟩,⟨⟨⟨Z263,Z5484,Z263,Z263⟩,⟨Z1466,(R (R Z7020 u70 70) u105 105),Z1466,Z1466⟩,(R u112 Z2375 112),Z3512⟩,⟨⟨(R u9 Z630 9),Z5833,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1651 96),(R Z7438 u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R (R Z2652 u50 50) u51 51),Z3763⟩,⟨⟨Z997,Z6367,Z997,Z997⟩,⟨Z1931,(R (R Z7690 u89 89) u105 105),Z1931,Z1931⟩,(R (R Z2997 u114 114) u121 121),Z4825⟩,⟨⟨(R (R Z1200 u85 85) u119 119),Z6812,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2179,(R Z7821 u105 105),Z2179,Z2179⟩,Z3253,Z5267⟩⟩,⟨⟨⟨(R u69 Z330 69),Z5563,(R u69 Z330 69),(R u69 Z330 69)⟩,⟨(R u32 Z1530 32),(R Z7100 u105 105),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u48 Z2409 48),Z3589⟩,⟨⟨(R Z694 u10 10),Z5871,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1765,Z7486,Z1765,Z1765⟩,(R (R Z2759 u50 50) u53 53),Z3824⟩,⟨⟨Z1030,(R Z6512 u89 89),Z1030,Z1030⟩,⟨Z1978,(R Z7709 u89 89),Z1978,Z1978⟩,(R Z3048 u121 121),Z5061⟩,⟨⟨(R u9 Z1257 9),(R Z6866 u105 105),(R u9 Z1257 9),(R u9 Z1257 9)⟩,(R u48 Z2247 48),Z3326,Z5312⟩⟩,⟨⟨⟨(R u9 (R u1 Z423 1) 9),Z5652,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u32 Z1573 32),(R Z7138 u105 105),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u48 Z2458 48),Z3641⟩,⟨⟨Z774,(R Z6065 u70 70),Z774,Z774⟩,⟨Z1839,(R Z7524 u105 105),Z1839,Z1839⟩,Z2840,Z3859⟩,⟨⟨(R u21 Z1099 21),(R Z6636 u105 105),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2030,(R Z7731 u89 89),Z2030,Z2030⟩,Z3108,Z5114⟩,⟨⟨(R Z1330 u10 10),(R (R Z6939 u70 70) u105 105),(R Z1330 u10 10),(R Z1330 u10 10)⟩,Z2295,Z3384,Z5381⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5426,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1424 32),(R (R Z6990 u70 70) u89 89),(R u32 Z1424 32),(R u32 Z1424 32)⟩,Z2345,Z3465⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z5784,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u32 Z1629 32),(R Z7404 u105 105),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u115 (R u113 Z2605 113) 115),Z3713⟩,⟨⟨Z941,(R Z6307 u89 89),Z941,Z941⟩,⟨Z1873,(R Z7590 u105 105),Z1873,Z1873⟩,Z2958,Z3886⟩,⟨⟨(R u21 Z1160 21),(R Z6741 u105 105),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u9 Z2096 9),Z7794,(R u9 Z2096 9),(R u9 Z2096 9)⟩,Z3189,Z5198⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5508,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u21 Z1484 21),Z7068,(R u21 Z1484 21),(R u21 Z1484 21)⟩,(R u112 Z2385 112),Z3519⟩,⟨⟨(R u69 Z646 69),Z5841,(R u69 Z646 69),(R u69 Z646 69)⟩,⟨(R u96 Z1656 96),(R Z7443 u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u115 Z2664 115),Z3769⟩,⟨⟨Z1009,(R Z6407 u89 89),Z1009,Z1009⟩,⟨Z1943,(R Z7695 u89 89),Z1943,Z1943⟩,Z3009,Z4899⟩,⟨⟨(R u32 Z1216 32),(R (R Z6832 u89 89) u105 105),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2189,(R Z7826 u105 105),Z2189,Z2189⟩,Z3264,Z5288⟩⟩,⟨⟨⟨Z353,Z5571,Z353,Z353⟩,⟨(R u32 Z1535 32),(R Z7119 u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2429 112),Z3595⟩,⟨⟨(R Z721 u70 70),(R Z5956 u70 70),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7494 u105 105),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R (R Z2782 u114 114) u117 117),Z3828⟩,⟨⟨Z1038,Z6552,Z1038,Z1038⟩,⟨(R u55 Z1989 55),(R (R Z7713 u89 89) u105 105),(R u55 Z1989 55),(R u55 Z1989 55)⟩,Z3061,Z5076⟩,⟨⟨(R u9 Z1266 9),(R Z6888 u70 70),(R u9 Z1266 9),(R u9 Z1266 9)⟩,(R u48 Z2255 48),Z3335,Z5333⟩⟩,⟨⟨⟨(R u74 Z498 74),Z5685,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1577 32),(R Z7145 u105 105),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u48 Z2471 48),Z3647⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6084 u70 70),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1845,(R Z7539 u105 105),Z1845,Z1845⟩,Z2878,Z3863⟩,⟨⟨(R u21 Z1103 21),Z6664,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u48 Z2041 48),(R Z7741 u105 105),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3118,Z5137⟩,⟨⟨(R u74 Z1350 74),(R (R Z6948 u70 70) u89 89),(R u74 Z1350 74),(R u74 Z1350 74)⟩,Z2307,Z3394,Z5393⟩⟩⟩,⟨⟨⟨⟨(R Z192 u67 67),Z5453,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1440 96),(R (R Z7002 u70 70) u105 105),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2350 48),Z3491⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z5792,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u32 Z1642 32),Z7414,(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2628,Z3733⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6320,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u69 Z1901 69),Z7610,(R u69 Z1901 69),(R u69 Z1901 69)⟩,(R Z2967 u50 50),Z4789⟩,⟨⟨(R u55 (R u21 Z1164 21) 55),(R Z6782 u89 89),(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨Z2136,(R Z7801 u105 105),Z2136,Z2136⟩,Z3208,Z5206⟩⟩,⟨⟨⟨Z309,Z5537,Z309,Z309⟩,⟨Z1508,Z7080,Z1508,Z1508⟩,(R u112 Z2389 112),Z3555⟩,⟨⟨Z654,Z5858,Z654,Z654⟩,⟨Z1723,Z7459,Z1723,Z1723⟩,Z2734,Z3793⟩,⟨⟨Z1016,Z6425,Z1016,Z1016⟩,⟨Z1956,(R Z7699 u89 89),Z1956,Z1956⟩,(R Z3020 u51 51),Z4932⟩,⟨⟨(R u96 Z1229 96),(R Z6837 u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2201,Z7836,Z2201,Z2201⟩,(R u48 (R u32 Z3284 32) 48),Z5296⟩⟩,⟨⟨⟨Z359,Z5580,Z359,Z359⟩,⟨(R u96 Z1556 96),(R Z7123 u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2433 112),Z3616⟩,⟨⟨(R Z749 u11 11),(R Z6003 u105 105),(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1819,(R Z7514 u89 89),Z1819,Z1819⟩,(R u55 Z2795 55),Z3832⟩,⟨⟨(R u21 Z1044 21),Z6592,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u55 Z1996 55),(R Z7718 u89 89),(R u55 Z1996 55),(R u55 Z1996 55)⟩,Z3078,Z5087⟩,⟨⟨(R Z1276 u17 17),(R (R Z6894 u70 70) u105 105),(R Z1276 u17 17),(R Z1276 u17 17)⟩,(R u112 Z2269 112),Z3351,Z5356⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5701,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1581 32),(R Z7153 u105 105),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2475 112),Z3656⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6120,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1854,(R Z7550 u105 105),Z1854,Z1854⟩,(R Z2891 u119 119),Z3871⟩,⟨⟨Z1134,Z6708,Z1134,Z1134⟩,⟨(R u48 Z2050 48),(R Z7752 u105 105),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3147,Z5166⟩,⟨⟨(R Z1355 u89 89),(R (R Z6960 u70 70) u89 89),(R Z1355 u89 89),(R Z1355 u89 89)⟩,Z2312,Z3434,Z5399⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z5407,Z160,Z160⟩,⟨(R Z1385 u11 11),(R (R Z6982 u70 70) u89 89),(R Z1385 u11 11),(R Z1385 u11 11)⟩,Z2331,Z3454⟩,⟨⟨(R u75 Z548 75),Z5746,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1602 96),Z7161,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2482 112),Z3665⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z6144 u105 105),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1860,(R Z7580 u89 89),Z1860,Z1860⟩,(R u49 Z2904 49),Z3877⟩,⟨⟨(R (R Z1145 u70 70) u85 85),(R Z6726 u70 70),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u112 Z2073 112),Z7774,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R (R Z3157 u117 117) u121 121),Z5179⟩⟩,⟨⟨⟨(R (R (R u69 Z244 69) u70 70) u85 85),Z5473,(R (R (R u69 Z244 69) u70 70) u85 85),(R (R (R u69 Z244 69) u70 70) u85 85)⟩,⟨(R u96 Z1456 96),(R (R Z7016 u70 70) u105 105),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2361 48),Z3501⟩,⟨⟨Z622,Z5816,Z622,Z622⟩,⟨(R u96 Z1647 96),(R Z7435 u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R (R Z2649 u50 50) u51 51),Z3760⟩,⟨⟨Z992,Z6361,Z992,Z992⟩,⟨Z1927,(R Z7617 u105 105),Z1927,Z1927⟩,(R (R Z2993 u114 114) u121 121),Z4818⟩,⟨⟨(R (R Z1197 u85 85) u119 119),(R Z6807 u89 89),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2176,Z7815,Z2176,Z2176⟩,Z3234,Z5248⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5558,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1520 32),Z7089,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u48 Z2406 48),Z3572⟩,⟨⟨(R Z667 u73 73),Z5867,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z7472 u105 105),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,(R (R Z2755 u50 50) u53 53),Z3820⟩,⟨⟨Z1027,(R (R Z6505 u89 89) u105 105),Z1027,Z1027⟩,⟨(R Z1974 u70 70),(R (R Z7705 u89 89) u105 105),(R Z1974 u70 70),(R Z1974 u70 70)⟩,(R u115 Z3033 115),Z5053⟩,⟨⟨(R u96 Z1245 96),(R Z6856 u105 105),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u75 Z2235 75),Z3318,Z5308⟩⟩,⟨⟨⟨(R Z403 u70 70),Z5624,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u96 Z1561 96),(R Z7130 u105 105),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2453,Z3633⟩,⟨⟨(R u75 Z767 75),(R Z6032 u70 70),(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1830,(R Z7520 u89 89),Z1830,Z1830⟩,(R u55 (R (R Z2809 u51 51) u53 53) 55),Z3852⟩,⟨⟨Z1095,Z6620,Z1095,Z1095⟩,⟨(R Z2027 u119 119),(R Z7725 u89 89),(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z3103,Z5109⟩,⟨⟨Z1325,(R Z6933 u70 70),Z1325,Z1325⟩,(R u112 Z2280 112),Z3378,Z5376⟩⟩⟩,⟨⟨⟨⟨Z185,Z5420,Z185,Z185⟩,⟨(R u32 Z1418 32),(R (R Z6986 u70 70) u89 89),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R Z2342 u105 105),Z3460⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5760,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1608 96),Z7398,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z3704⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z6164,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1869,(R Z7585 u89 89),Z1869,Z1869⟩,(R u49 Z2911 49),Z3882⟩,⟨⟨(R u21 Z1151 21),Z6738,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u9 Z2090 9),(R Z7780 u105 105),(R u9 Z2090 9),(R u9 Z2090 9)⟩,Z3181,Z5191⟩⟩,⟨⟨⟨Z267,Z5487,Z267,Z267⟩,⟨(R u21 Z1471 21),(R (R Z7021 u70 70) u105 105),(R u21 Z1471 21),(R u21 Z1471 21)⟩,(R u112 Z2376 112),Z3514⟩,⟨⟨(R u9 Z631 9),Z5834,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1652 96),(R Z7439 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u115 Z2659 115),Z3764⟩,⟨⟨Z999,Z6377,Z999,Z999⟩,⟨Z1932,(R Z7691 u89 89),Z1932,Z1932⟩,(R Z2998 u114 114),Z4848⟩,⟨⟨Z1201,(R Z6829 u89 89),Z1201,Z1201⟩,⟨(R u74 Z2180 74),(R Z7822 u105 105),(R u74 Z2180 74),(R u74 Z2180 74)⟩,(R Z3258 u119 119),Z5271⟩⟩,⟨⟨⟨(R u69 Z340 69),Z5564,(R u69 Z340 69),(R u69 Z340 69)⟩,⟨(R u32 Z1531 32),Z7101,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u48 Z2410 48),Z3591⟩,⟨⟨Z695,Z5872,Z695,Z695⟩,⟨Z1770,(R Z7490 u89 89),Z1770,Z1770⟩,Z2776,Z3825⟩,⟨⟨Z1031,(R Z6516 u89 89),Z1031,Z1031⟩,⟨(R u55 Z1980 55),(R Z7710 u89 89),(R u55 Z1980 55),(R u55 Z1980 55)⟩,Z3052,Z5066⟩,⟨⟨Z1258,(R Z6867 u105 105),Z1258,Z1258⟩,(R u48 Z2248 48),Z3328,Z5320⟩⟩,⟨⟨⟨(R u9 (R u1 Z424 1) 9),Z5671,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u32 Z1574 32),Z7139,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u48 Z2461 48),Z3642⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6072 u70 70),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1840,Z7525,Z1840,Z1840⟩,(R u55 Z2841 55),Z3860⟩,⟨⟨(R u21 Z1100 21),(R Z6644 u105 105),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u48 Z2032 48),(R Z7732 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3109,Z5130⟩,⟨⟨(R Z1333 u10 10),(R Z6940 u70 70),(R Z1333 u10 10),(R Z1333 u10 10)⟩,Z2300,Z3385,Z5389⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5427,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1426 32),(R (R Z6991 u70 70) u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R Z2346 u105 105),Z3467⟩,⟨⟨(R Z590 u11 11),Z5785,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1634 32),Z7405,(R u32 Z1634 32),(R u32 Z1634 32)⟩,(R u115 (R u113 Z2615 113) 115),Z3715⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z6308 u89 89),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z7597,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z2959,Z4760⟩,⟨⟨(R u55 (R u21 Z1161 21) 55),Z6742,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨(R u9 Z2099 9),(R Z7797 u105 105),(R u9 Z2099 9),(R u9 Z2099 9)⟩,Z3191,Z5200⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5525,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u21 Z1486 21),(R Z7071 u89 89),(R u21 Z1486 21),(R u21 Z1486 21)⟩,(R u112 Z2386 112),Z3521⟩,⟨⟨Z647,Z5848,Z647,Z647⟩,⟨(R u96 Z1657 96),Z7444,(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2673,Z3771⟩,⟨⟨Z1010,Z6420,Z1010,Z1010⟩,⟨Z1951,(R Z7696 u89 89),Z1951,Z1951⟩,Z3012,Z4900⟩,⟨⟨(R u32 Z1218 32),(R Z6833 u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2192,(R Z7830 u105 105),Z2192,Z2192⟩,(R u48 (R u32 Z3274 32) 48),Z5290⟩⟩,⟨⟨⟨Z354,Z5575,Z354,Z354⟩,⟨(R u96 Z1546 96),(R Z7120 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2430 112),Z3613⟩,⟨⟨Z724,Z5972,Z724,Z724⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z7499,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R (R Z2783 u114 114) u117 117),Z3829⟩,⟨⟨Z1039,Z6560,Z1039,Z1039⟩,⟨Z1990,(R (R Z7715 u89 89) u105 105),Z1990,Z1990⟩,Z3066,Z5080⟩,⟨⟨Z1267,(R (R Z6890 u70 70) u89 89),Z1267,Z1267⟩,(R u48 Z2259 48),Z3337,Z5338⟩⟩,⟨⟨⟨(R u74 Z501 74),Z5686,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1578 32),Z7146,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2472 112),Z3649⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6092 u70 70),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1846,(R Z7546 u105 105),Z1846,Z1846⟩,Z2879,Z3866⟩,⟨⟨(R u21 Z1104 21),Z6680,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u48 Z2044 48),(R Z7748 u105 105),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3121,Z5143⟩,⟨⟨Z1351,(R Z6950 u70 70),Z1351,Z1351⟩,Z2309,Z3395,Z5395⟩⟩⟩,⟨⟨⟨⟨(R Z193 u66 66),Z5456,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1444 96),(R Z7003 u70 70),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2351 48),Z3495⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z5794,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u96 Z1643 96),(R Z7416 u105 105),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2645,Z3741⟩,⟨⟨(R u115 Z971 115),(R Z6324 u105 105),(R u115 Z971 115),(R u115 Z971 115)⟩,⟨(R u69 Z1906 69),(R Z7612 u105 105),(R u69 Z1906 69),(R u69 Z1906 69)⟩,(R Z2968 u50 50),Z4791⟩,⟨⟨(R u55 Z1167 55),(R Z6786 u105 105),(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2144,(R Z7802 u105 105),Z2144,Z2144⟩,Z3210,Z5208⟩⟩,⟨⟨⟨Z310,Z5538,Z310,Z310⟩,⟨(R (R Z1513 u85 85) u89 89),Z7082,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,Z2401,Z3561⟩,⟨⟨(R u69 Z658 69),Z5859,(R u69 Z658 69),(R u69 Z658 69)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7461 u105 105),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,Z2748,Z3794⟩,⟨⟨Z1017,Z6428,Z1017,Z1017⟩,⟨Z1958,(R Z7700 u89 89),Z1958,Z1958⟩,(R Z3021 u51 51),Z4948⟩,⟨⟨(R u96 Z1238 96),(R Z6838 u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2203,(R u112 (R u96 Z3300 96) 112),Z5299⟩⟩,⟨⟨⟨Z360,Z5582,Z360,Z360⟩,⟨(R u96 Z1557 96),(R Z7125 u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2434 112),Z3618⟩,⟨⟨(R u75 Z761 75),Z6008,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1820,(R (R Z7515 u89 89) u105 105),Z1820,Z1820⟩,(R u55 Z2796 55),Z3842⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z6600,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z2014,(R Z7720 u89 89),Z2014,Z2014⟩,Z3080,Z5101⟩,⟨⟨Z1307,(R Z6895 u70 70),Z1307,Z1307⟩,(R u112 Z2273 112),Z3352,Z5359⟩⟩,⟨⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5704,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1582 32),(R Z7155 u105 105),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2476 112),Z3658⟩,⟨⟨Z883,(R Z6128 u89 89),Z883,Z883⟩,⟨Z1856,(R Z7551 u105 105),Z1856,Z1856⟩,(R u49 Z2895 49),Z3873⟩,⟨⟨Z1139,(R Z6713 u70 70),Z1139,Z1139⟩,⟨(R u112 Z2058 112),(R Z7753 u105 105),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R Z3152 u117 117) u121 121),Z5168⟩,⟨⟨Z1360,(R Z6961 u70 70),Z1360,Z1360⟩,Z2313,Z3436,Z5401⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z5413,Z161,Z161⟩,⟨(R u75 Z1403 75),(R (R Z6983 u70 70) u89 89),(R u75 Z1403 75),(R u75 Z1403 75)⟩,Z2335,Z3455⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5749,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1604 96),Z7162,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2483 112),Z3668⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z6148,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨Z1864,(R (R Z7581 u89 89) u105 105),Z1864,Z1864⟩,(R u49 Z2907 49),Z3878⟩,⟨⟨(R (R Z1146 u70 70) u85 85),(R Z6730 u70 70),(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u112 Z2074 112),(R Z7776 u105 105),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3158,Z5181⟩⟩,⟨⟨⟨Z261,Z5477,Z261,Z261⟩,⟨(R u96 Z1457 96),(R (R Z7017 u70 70) u105 105),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2362 48),Z3505⟩,⟨⟨(R u9 Z624 9),Z5826,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1648 96),(R Z7436 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R (R Z2650 u50 50) u51 51),Z3761⟩,⟨⟨Z993,Z6363,Z993,Z993⟩,⟨Z1928,(R Z7688 u89 89),Z1928,Z1928⟩,(R (R Z2994 u114 114) u121 121),Z4822⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z6809,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u74 Z2177 74),(R Z7818 u105 105),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3249,Z5250⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5561,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1521 32),(R Z7096 u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u48 Z2407 48),Z3575⟩,⟨⟨Z671,Z5868,Z671,Z671⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R Z7473 u105 105),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,(R (R Z2756 u50 50) u53 53),Z3821⟩,⟨⟨Z1028,(R (R Z6507 u89 89) u105 105),Z1028,Z1028⟩,⟨(R Z1976 u70 70),(R Z7706 u89 89),(R Z1976 u70 70),(R Z1976 u70 70)⟩,(R u115 Z3034 115),Z5055⟩,⟨⟨(R u96 Z1247 96),(R Z6863 u105 105),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R Z2236 u105 105),Z3320,Z5309⟩⟩,⟨⟨⟨Z404,Z5649,Z404,Z404⟩,⟨Z1570,Z7131,Z1570,Z1570⟩,(R u48 Z2456 48),Z3635⟩,⟨⟨(R u75 Z768 75),(R (R Z6057 u70 70) u89 89),(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1832,(R Z7521 u89 89),Z1832,Z1832⟩,(R u55 (R (R Z2810 u51 51) u53 53) 55),Z3854⟩,⟨⟨(R u21 Z1096 21),Z6624,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R Z2028 u119 119),(R Z7726 u89 89),(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3104,Z5111⟩,⟨⟨(R Z1328 u10 10),(R (R Z6935 u70 70) u89 89),(R Z1328 u10 10),(R Z1328 u10 10)⟩,(R u112 Z2285 112),Z3380,Z5378⟩⟩⟩,⟨⟨⟨⟨Z186,Z5422,Z186,Z186⟩,⟨(R u32 Z1419 32),(R (R Z6987 u70 70) u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R Z2343 u105 105),Z3462⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5766,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨Z1624,(R Z7400 u89 89),Z1624,Z1624⟩,(R u115 (R u113 Z2603 113) 115),Z3708⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z6168,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1870,(R Z7586 u89 89),Z1870,Z1870⟩,(R u49 Z2913 49),Z3883⟩,⟨⟨(R u55 (R u21 Z1152 21) 55),Z6739,(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨(R u9 Z2093 9),(R Z7781 u105 105),(R u9 Z2093 9),(R u9 Z2093 9)⟩,Z3182,Z5192⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5501,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u21 Z1477 21),(R Z7022 u70 70),(R u21 Z1477 21),(R u21 Z1477 21)⟩,(R u112 Z2377 112),Z3515⟩,⟨⟨Z634,Z5836,Z634,Z634⟩,⟨(R u96 Z1653 96),(R Z7441 u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u115 Z2660 115),Z3765⟩,⟨⟨Z1003,Z6380,Z1003,Z1003⟩,⟨Z1933,(R Z7692 u89 89),Z1933,Z1933⟩,Z2999,Z4875⟩,⟨⟨(R u32 Z1210 32),(R Z6830 u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u74 Z2182 74),(R Z7824 u105 105),(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3260,Z5275⟩⟩,⟨⟨⟨(R u69 Z341 69),Z5565,(R u69 Z341 69),(R u69 Z341 69)⟩,⟨(R u32 Z1532 32),Z7105,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2411 48),Z3593⟩,⟨⟨(R Z697 u10 10),Z5930,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R Z1786 u33 33) u51 51),Z7491,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,Z2780,Z3826⟩,⟨⟨Z1036,(R Z6532 u89 89),Z1036,Z1036⟩,⟨Z1984,(R Z7711 u89 89),Z1984,Z1984⟩,Z3054,Z5067⟩,⟨⟨(R u9 Z1260 9),(R Z6868 u105 105),(R u9 Z1260 9),(R u9 Z1260 9)⟩,(R u48 Z2253 48),Z3331,Z5328⟩⟩,⟨⟨⟨(R u9 (R u1 Z426 1) 9),Z5679,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u32 Z1575 32),Z7140,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u48 Z2465 48),Z3644⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6073 u70 70) u105 105),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1843,(R Z7532 u105 105),Z1843,Z1843⟩,(R u55 Z2843 55),Z3861⟩,⟨⟨(R u21 Z1101 21),(R Z6647 u105 105),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u48 Z2035 48),Z7733,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3115,Z5131⟩,⟨⟨(R u74 Z1347 74),(R Z6941 u70 70),(R u74 Z1347 74),(R u74 Z1347 74)⟩,Z2303,Z3388,Z5390⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5429,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1431 32),(R (R Z6994 u70 70) u105 105),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R Z2347 u105 105),Z3488⟩,⟨⟨(R Z591 u10 10),Z5787,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1635 32),(R Z7412 u89 89),(R u32 Z1635 32),(R u32 Z1635 32)⟩,(R u115 (R u113 Z2616 113) 115),Z3716⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6312,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z7598 u105 105),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z2962,Z4767⟩,⟨⟨(R u21 Z1162 21),Z6746,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u9 Z2102 9),(R Z7798 u105 105),(R u9 Z2102 9),(R u9 Z2102 9)⟩,Z3193,Z5202⟩⟩,⟨⟨⟨Z300,Z5530,Z300,Z300⟩,⟨Z1489,(R Z7075 u105 105),Z1489,Z1489⟩,(R u112 Z2387 112),Z3524⟩,⟨⟨(R u69 Z652 69),Z5849,(R u69 Z652 69),(R u69 Z652 69)⟩,⟨(R u96 Z1658 96),(R Z7446 u105 105),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2674,Z3773⟩,⟨⟨Z1014,(R Z6421 u105 105),Z1014,Z1014⟩,⟨Z1953,(R Z7697 u89 89),Z1953,Z1953⟩,Z3015,Z4902⟩,⟨⟨(R u32 Z1219 32),(R Z6834 u89 89),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2197,(R Z7831 u105 105),Z2197,Z2197⟩,(R u48 (R u32 Z3280 32) 48),Z5291⟩⟩,⟨⟨⟨Z356,Z5576,Z356,Z356⟩,⟨(R u96 Z1547 96),(R (R Z7121 u89 89) u105 105),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2431 112),Z3614⟩,⟨⟨(R Z746 u11 11),Z5977,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z7512 u89 89),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,(R (R Z2785 u114 114) u117 117),Z3830⟩,⟨⟨Z1040,Z6572,Z1040,Z1040⟩,⟨(R u55 Z1991 55),(R (R Z7716 u89 89) u105 105),(R u55 Z1991 55),(R u55 Z1991 55)⟩,Z3067,Z5081⟩,⟨⟨(R u9 Z1270 9),(R Z6892 u70 70),(R u9 Z1270 9),(R u9 Z1270 9)⟩,(R u48 Z2260 48),Z3339,Z5339⟩⟩,⟨⟨⟨(R u74 Z504 74),Z5691,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1579 32),Z7150,(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u112 Z2473 112),Z3651⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6100 u70 70),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1847,(R Z7547 u105 105),Z1847,Z1847⟩,(R Z2887 u119 119),Z3868⟩,⟨⟨(R u21 Z1105 21),Z6688,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u48 Z2047 48),(R Z7749 u105 105),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3124,Z5147⟩,⟨⟨(R u74 Z1352 74),(R (R Z6952 u70 70) u105 105),(R u74 Z1352 74),(R u74 Z1352 74)⟩,Z2310,Z3399,Z5396⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z5459,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,⟨(R u96 Z1450 96),(R Z7008 u70 70),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2352 48),Z3496⟩,⟨⟨Z618,Z5801,Z618,Z618⟩,⟨(R u96 Z1644 96),Z7417,(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2646,Z3756⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z6328,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u69 Z1912 69),(R Z7613 u105 105),(R u69 Z1912 69),(R u69 Z1912 69)⟩,(R Z2970 u50 50),Z4795⟩,⟨⟨Z1180,(R Z6795 u89 89),Z1180,Z1180⟩,⟨(R Z2158 u10 10),Z7803,(R Z2158 u10 10),(R Z2158 u10 10)⟩,Z3211,Z5227⟩⟩,⟨⟨⟨Z320,Z5540,Z320,Z320⟩,⟨(R Z1516 u85 85),(R Z7084 u89 89),(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R u48 Z2402 48),Z3564⟩,⟨⟨(R u69 Z659 69),Z5861,(R u69 Z659 69),(R u69 Z659 69)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z7468 u105 105),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,Z2749,Z3795⟩,⟨⟨Z1018,Z6440,Z1018,Z1018⟩,⟨Z1962,(R Z7702 u89 89),Z1962,Z1962⟩,(R Z3023 u51 51),Z4950⟩,⟨⟨(R u96 Z1241 96),Z6840,(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R Z2214 u11 11),(R u112 (R u96 Z3306 96) 112),Z5301⟩⟩,⟨⟨⟨Z378,Z5583,Z378,Z378⟩,⟨(R u96 Z1558 96),(R Z7126 u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2435 112),Z3619⟩,⟨⟨(R u75 Z762 75),Z6012,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1821,(R Z7516 u89 89),Z1821,Z1821⟩,(R u55 Z2797 55),Z3843⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R Z6604 u105 105),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z2024 u119 119),(R Z7721 u89 89),(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z3081,Z5104⟩,⟨⟨Z1312,(R Z6896 u70 70),Z1312,Z1312⟩,(R u112 Z2274 112),Z3357,Z5361⟩⟩,⟨⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5706,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1599 96),(R Z7156 u105 105),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2477 112),Z3660⟩,⟨⟨Z894,Z6132,Z894,Z894⟩,⟨Z1857,Z7564,Z1857,Z1857⟩,(R u49 Z2898 49),Z3874⟩,⟨⟨(R (R Z1142 u70 70) u85 85),(R (R Z6720 u70 70) u89 89),(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u112 Z2067 112),(R Z7769 u105 105),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R Z3153 u117 117) u121 121),Z5170⟩,⟨⟨Z1369,(R Z6962 u70 70),Z1369,Z1369⟩,Z2314,Z3437,Z5402⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21323 ok21323)
