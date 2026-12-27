import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1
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
private def s34934 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3342663) (lf 9224471005331995918372) (lf 1138823)) (node (lf 15906250925) (lf 6420178592157042720796) (lf 15906250925) (lf 15906250925)) (node (lf 52232104534087) (lf 9372026966613175435342) (lf 52232104534087) (lf 52232104534087)) (node (lf 68727060930605) (lf 108856348934152) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1187857) (lf 3342709) (lf 1187857) (lf 1187857)) (node (lf 65425170161703) (lf 7895981169550786134046) (lf 65425170161703) (lf 65425170161703)) (node (lf 47834326425623) (lf 1157507577135939598) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104933028021) (lf 1107996566926999560) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 981871590655615114) (lf 7895990169053459496976) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4094009373) (lf 9297996775047603634216) (lf 4094009373) (lf 4094009373)) (node (lf 138003676356811) (lf 1044923634303172630) (lf 138003676356811) (lf 138003676356811)) (node (lf 1144052309766652090) (lf 909811792090447892) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 100616656707719) (lf 6420241640352802766872) (lf 100616656707719) (lf 100616656707719)) (node (lf 14228750536) (lf 9372026952319524274228) (lf 14228750536) (lf 14228750536)) (node (lf 1827025) (lf 1157540564364312618) (lf 1827025) (lf 1827025)) (node (lf 3277079) (lf 7305658333195195957270) (lf 3277079) (lf 3277079)))) (node (node (node (lf 22541666230281) (lf 3457359) (lf 9076743931454231822374) (lf 22541666230281)) (node (lf 96218744414351) (lf 8043537106642709839900) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436465225) (lf 9372026973210245202010) (lf 5436465225) (lf 5436465225)) (node (lf 132507057627309) (lf 1098960780235292680) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3556974613) (lf 3277179) (lf 3556974613) (lf 3556974613)) (node (lf 9076653869361651826838) (lf 9371765731446508404766) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164759) (lf 945844441963970574) (lf 135804116164759) (lf 135804116164759)) (node (lf 1684415537855774774) (lf 1044913185855012878) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 34636696870935) (lf 7896134284241535614992) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228341791) (lf 8855419032465845207080) (lf 4228341791) (lf 4228341791)) (node (lf 6241820749) (lf 891797393312587802) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513900345131196) (lf 1125990074983677972) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 57727649128485) (lf 6715425574329711493144) (lf 57727649128485) (lf 57727649128485)) (node (lf 118211393151111) (lf 9371909859828724056118) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257863) (lf 1157554859894734918) (lf 15638257863) (lf 15638257863)) (node (lf 3359007) (lf 8560027925209495666714) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13758603403) (lf 3318163) (lf 7748542331546732412970) (lf 13758603403)) (node (lf 11879702701) (lf 7896044218846057807900) (lf 11879702701) (lf 11879702701)) (node (lf 16174948497) (lf 141296773742600) (lf 16174948497) (lf 16174948497)) (node (lf 17114685647) (lf 1044925280483049480) (lf 17114685647) (lf 17114685647))) (node (node (lf 118209782210711) (lf 6346364587667236257808) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711622837) (lf 8043708244528061857822) (lf 16711622837) (lf 16711622837)) (node (lf 5973286937) (lf 141297579147284) (lf 5973286937) (lf 5973286937)) (node (lf 66528440295513) (lf 9002749776382260445198) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 8191210140627843104918) (lf 8043483061248158040088) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325167) (lf 8855364991469339918380) (lf 17114325167) (lf 17114325167)) (node (lf 1826911) (lf 1125988427864424474) (lf 1826911) (lf 1826911)) (node (lf 2105473) (lf 1107978974740693012) (lf 2105473) (lf 2105473))) (node (node (lf 1044936280432255142) (lf 7896044216647034552344) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1663051) (lf 9150566947541339553850) (lf 1663051) (lf 1663051)) (node (lf 1621361843598065704) (lf 1157554860700041298) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3244331) (lf 9002758795676143108132) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1216014783430656015) (lf 3309929) (lf 9224281872839343685702) (lf 1216014783430656015)) (node (lf 33538661720085) (lf 9371927859933582409756) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544308438262509879316) (lf 141300532297736) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 111225898279994892218925104) (lf 945849385739436040) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 118759605141657) (lf 8043483056850111528976) (lf 118759605141657) (lf 118759605141657)) (node (lf 12819325099) (lf 7895990182247599030312) (lf 12819325099) (lf 12819325099)) (node (lf 67626206978075) (lf 141302814277652) (lf 67626206978075) (lf 67626206978075)) (node (lf 68727731871803) (lf 8707908115977032499214) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 99517413531813) (lf 9371657641756916432920) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564857) (lf 9371783754641110941742) (lf 1564857) (lf 1564857)) (node (lf 17114587351) (lf 1157518573862993958) (lf 17114587351) (lf 17114587351)) (node (lf 3449251) (lf 1126015363751493652) (lf 3449251) (lf 3449251))) (node (node (lf 1417261) (lf 8043708241229526974488) (lf 1417261) (lf 1417261)) (node (lf 59929625469003) (lf 9298122893429356281928) (lf 59929625469003) (lf 59929625469003)) (node (lf 8255266891) (lf 78066667864072) (lf 8255266891) (lf 8255266891)) (node (lf 3391803) (lf 9076689887159191650340) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 303125) (lf 3162443) (lf 8560054953404329705510) (lf 303125)) (node (lf 15906349229) (lf 7379409283991684235292) (lf 15906349229) (lf 15906349229)) (node (lf 12322848423588720590862) (lf 9372026969911710318676) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 13429788193594314407980) (lf 129749619998728) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10035244966473436872712) (lf 3342711) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 11437512784544570728470) (lf 7527055295275178770462) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 65426780905495) (lf 1157509776159227918) (lf 65426780905495) (lf 65426780905495)) (node (lf 138555110105268) (lf 1098993765584617480) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 1286173) (lf 9150404794865009737744) (lf 1286173) (lf 1286173)) (node (lf 12685107373) (lf 7896107275837910876200) (lf 12685107373) (lf 12685107373)) (node (lf 138003407790235) (lf 1098966829831716886) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727732019293) (lf 1098962979258581012) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 127005338427527) (lf 6641611576436974796824) (lf 127005338427527) (lf 127005338427527)) (node (lf 1630279) (lf 9150485880549023481910) (lf 1630279) (lf 1630279)) (node (lf 2105565) (lf 1157554858015686698) (lf 2105565) (lf 2105565)) (node (lf 3424537) (lf 7453250300183650320406) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1171595) (lf 3277139) (lf 9003074048749571244070) (lf 1171595)) (node (lf 12819226791) (lf 6715398554930970476572) (lf 12819226791) (lf 12819226791)) (node (lf 5436448785) (lf 9298276037806919712880) (lf 5436448785) (lf 5436448785)) (node (lf 1080994218401956012) (lf 765696601867108360) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1237015) (lf 3441021) (lf 1237015) (lf 1237015)) (node (lf 8120639543) (lf 7822257243650597011486) (lf 8120639543) (lf 8120639543)) (node (lf 9076770979996205891734) (lf 1044923633766301710) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775440055) (lf 6051207674188580175886) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 52231030431771) (lf 9298113855443775946768) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523341879) (lf 9298239969427482083368) (lf 8523341879) (lf 8523341879)) (node (lf 6241755165) (lf 909815645750247450) (lf 6241755165) (lf 6241755165)) (node (lf 2089087) (lf 945847186716147732) (lf 2089087) (lf 2089087))) (node (node (lf 89464347826477860678565896) (lf 6863008534118911098904) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1035945575865442438) (lf 9372080996614564446262) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1892519) (lf 1126008769299300422) (lf 1892519) (lf 1892519)) (node (lf 3195173) (lf 8560036932408750424090) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13758734481) (lf 3473761) (lf 9076707904856236048426) (lf 13758734481)) (node (lf 11879686289) (lf 9297996768450533867548) (lf 11879686289) (lf 11879686289)) (node (lf 185823237144659) (lf 141297310679048) (lf 185823237144659) (lf 185823237144659)) (node (lf 17114652847) (lf 1125990074983677960) (lf 17114652847) (lf 17114652847))) (node (node (lf 963870386419859607) (lf 7895891089861657165840) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1531963) (lf 8043744273325080887326) (lf 1531963) (lf 1531963)) (node (lf 16711885015) (lf 91262015512596) (lf 16711885015) (lf 16711885015)) (node (lf 113643749955257345633878072) (lf 8707610878401625505806) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 270367) (lf 6641539518842936737816) (lf 270367) (lf 270367)) (node (lf 516153) (lf 9150548925446248644652) (lf 516153) (lf 516153)) (node (lf 6376087583) (lf 765702107411333156) (lf 6376087583) (lf 6376087583)) (node (lf 1056881) (lf 1062958370958917652) (lf 1056881) (lf 1056881))) (node (node (lf 1342104577880981547) (lf 7600959361861928157208) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1486237360290627659) (lf 9298239979323086733370) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 136905372803241) (lf 1157554862176436328) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375405) (lf 7453250307880231714852) (lf 3375405) (lf 3375405)))) (node (node (node (lf 96217938927759) (lf 3309933) (lf 96217938927759) (lf 96217938927759)) (node (lf 11363716799950966136852) (lf 9372080982320913285148) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 16443416787) (lf 141302814277640) (lf 16443416787) (lf 16443416787)) (node (lf 16175145137) (lf 1107978974740693000) (lf 16175145137) (lf 16175145137))) (node (node (lf 50031738724379) (lf 7895918111459421437968) (lf 50031738724379) (lf 50031738724379)) (node (lf 16845856939) (lf 7379508369780556333096) (lf 16845856939) (lf 16845856939)) (node (lf 67626341195803) (lf 141303753916436) (lf 67626341195803) (lf 67626341195803)) (node (lf 13946306041455445885018) (lf 738672804676943892) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 12080971941) (lf 6715371531134182948888) (lf 12080971941) (lf 12080971941)) (node (lf 1548473) (lf 9150548926545760272430) (lf 1548473) (lf 1548473)) (node (lf 17114587295) (lf 1157536166049300518) (lf 17114587295) (lf 17114587295)) (node (lf 3383707) (lf 1108019656671526932) (lf 3383707) (lf 3383707))) (node (node (lf 11068532865974057410602) (lf 7896161310237346398232) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 14027432139) (lf 9298239987019668127816) (lf 14027432139) (lf 14027432139)) (node (lf 16846266603) (lf 765690004797243400) (lf 16846266603) (lf 16846266603)) (node (lf 3375425) (lf 8707773020082839044132) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 11208417415) (lf 3293515) (lf 8560181054193896308774) (lf 11208417415)) (node (lf 34637770743847) (lf 7895918118056491204636) (lf 34637770743847) (lf 34637770743847)) (node (lf 13893198023) (lf 9298140915524447191126) (lf 13893198023) (lf 13893198023)) (node (lf 13429788193594314162220) (lf 738672804676943880) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 10035389090458612408328) (lf 3449251) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 135802102669479) (lf 6862999530218191224862) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748167) (lf 1157516373229092878) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 1126029657402867720) (lf 2023543) (lf 2023543))) (node (node (lf 10478164982626875818004) (lf 8043618164838932889616) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12685058205) (lf 9371846801737359360040) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956933029609626) (lf 1157562553255018518) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366077) (lf 765702099425329172) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1035923583082487942) (lf 7527055291976643887128) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 179225630408775) (lf 8855364996966898057270) (lf 179225630408775) (lf 179225630408775)) (node (lf 2105553) (lf 1157560355573907498) (lf 2105553) (lf 2105553)) (node (lf 3195163) (lf 9076563778673043652630) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10403045515) (lf 3424597) (lf 9224471006431507546150) (lf 10403045515)) (node (lf 3288719401) (lf 8043591149838238384156) (lf 3288719401) (lf 3288719401)) (node (lf 14027448525) (lf 88520216551438) (lf 14027448525) (lf 14027448525)) (node (lf 16175161551) (lf 1098962979258581000) (lf 16175161551) (lf 16175161551))) (node (node (lf 47832447049751) (lf 3359103) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120639529) (lf 9150422816960100646942) (lf 8120639529) (lf 8120639529)) (node (lf 5973401685) (lf 1157559254183215118) (lf 5973401685) (lf 5973401685)) (node (lf 1144050661371723990) (lf 6051225688587089690638) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 86441664234464075638292494) (lf 9298275985030361579536) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12819325111) (lf 9372080988917983051816) (lf 12819325111) (lf 12819325111)) (node (lf 16980353243) (lf 1044923634571608090) (lf 16980353243) (lf 16980353243)) (node (lf 14093889002893308837950) (lf 1107976775717404692) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 128104984289447) (lf 7822239225953552613400) (lf 128104984289447) (lf 128104984289447)) (node (lf 12101532535098593320968) (lf 9150485882748046737466) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1908841) (lf 1157552661139882058) (lf 1908841) (lf 1908841)) (node (lf 3260711) (lf 8560054946807259938842) (lf 3260711) (lf 3260711)))) (node (node (node (lf 112161729937546) (lf 3162467) (lf 9002956957358282653738) (lf 112161729937546)) (node (lf 16174686353) (lf 9371864809538799108124) (lf 16174686353) (lf 16174686353)) (node (lf 119861130461395) (lf 91262015512584) (lf 119861130461395) (lf 119861130461395)) (node (lf 1144046262452797614) (lf 945847186716147720) (lf 1144046262452797614) (lf 1144046262452797614))) (node (node (lf 48929945346057) (lf 6346382602065745772560) (lf 48929945346057) (lf 48929945346057)) (node (lf 67624193450027) (lf 9371927861033094037534) (lf 67624193450027) (lf 67624193450027)) (node (lf 14564368537) (lf 93469293232148) (lf 14564368537) (lf 14564368537)) (node (lf 9445854497302812229816) (lf 9002776797980024717326) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1319071) (lf 7526983234382605828120) (lf 1319071) (lf 1319071)) (node (lf 499761) (lf 9372026947921477763116) (lf 499761) (lf 499761)) (node (lf 8523604047) (lf 1157536165915082788) (lf 8523604047) (lf 8523604047)) (node (lf 2105585) (lf 1044946171204288532) (lf 2105585) (lf 2105585))) (node (node (lf 1342130966965370923) (lf 8855337958876459368472) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 120410416455883) (lf 9372080998813587701818) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117024664621465768) (lf 1157562558757945448) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3506477) (lf 9002776810074652622884) (lf 3506477) (lf 3506477)))) (node (node (node (lf 113810124955783) (lf 3408241) (lf 113810124955783) (lf 113810124955783)) (node (lf 12685058213) (lf 6715371534432717832222) (lf 12685058213) (lf 12685058213)) (node (lf 1761367) (lf 141303619682312) (lf 1761367) (lf 1761367)) (node (lf 68727597867061) (lf 1044943972181000200) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 87421711769739) (lf 6346436645261274316816) (lf 87421711769739) (lf 87421711769739)) (node (lf 1548349) (lf 8855256902879259574312) (lf 1548349) (lf 1548349)) (node (lf 67626072629275) (lf 1157509776696098838) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204713140459) (lf 945838390622994452) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1324087980348211239) (lf 7600815246673852039192) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1515697) (lf 9298239972726016966702) (lf 1515697) (lf 1515697)) (node (lf 1056863) (lf 1157554857747251238) (lf 1056863) (lf 1056863)) (node (lf 3375377) (lf 6272631657866327261206) (lf 3375377) (lf 3375377))) (node (node (lf 130304007577771) (lf 9298140881439586730008) (lf 130304007577771) (lf 130304007577771)) (node (lf 14832738507) (lf 9372081006510169096264) (lf 14832738507) (lf 14832738507)) (node (lf 1925323) (lf 1098956382188716040) (lf 1925323) (lf 1925323)) (node (lf 3506497) (lf 8560235096289913225252) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1677860873) (lf 3457357) (lf 9224263840848648126502) (lf 1677860873)) (node (lf 11142112670088899641358) (lf 9297870667660967264284) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 122609439662223) (lf 9372062999808240975958) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104127639757) (lf 909809593067159560) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 936845490254913678) (lf 3187075) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12282290327) (lf 7896026205547059920926) (lf 12282290327) (lf 12282290327)) (node (lf 135804653068499) (lf 1157533965415399438) (lf 135804653068499) (lf 135804653068499)) (node (lf 69826975031351) (lf 747675606019375118) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14832345243) (lf 9150485859658302554128) (lf 14832345243) (lf 14832345243)) (node (lf 16980091037) (lf 9150512894450206359592) (lf 16980091037) (lf 16980091037)) (node (lf 6241869909) (lf 747686059164614682) (lf 6241869909) (lf 6241869909)) (node (lf 114852675792889672121417788) (lf 1044925280483049492) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 22542605918217) (lf 8043564126041450856472) (lf 22542605918217) (lf 22542605918217)) (node (lf 127007486189767) (lf 8043744286519220420662) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925351) (lf 945864784204152902) (lf 1925351) (lf 1925351)) (node (lf 3391773) (lf 6125057707475405668378) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13624369291) (lf 3539287) (lf 8707755008982864412714) (lf 13624369291)) (node (lf 7583703085) (lf 7379535384781250838556) (lf 7583703085) (lf 7583703085)) (node (lf 16174948557) (lf 141303082745889) (lf 16174948557) (lf 16174948557)) (node (lf 16175128751) (lf 765702099425329160) (lf 16175128751) (lf 16175128751))) (node (node (lf 1252047979033116695) (lf 3473791) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416639129) (lf 8043681222930297585694) (lf 12416639129) (lf 12416639129)) (node (lf 5973385289) (lf 1157562552718147598) (lf 5973385289) (lf 5973385289)) (node (lf 1144050110474928310) (lf 6125057700878335901710) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 87421577519247) (lf 6420169582758764707864) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819292335) (lf 7896026213243641315372) (lf 12819292335) (lf 12819292335)) (node (lf 14832803997) (lf 1098966830100152346) (lf 14832803997) (lf 14832803997)) (node (lf 17114816703) (lf 945849385739436052) (lf 17114816703) (lf 17114816703))) (node (node (lf 828759099802173604) (lf 9297978751853001097240) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 128107668906183) (lf 8043744288718243676218) (lf 128107668906183) (lf 128107668906183)) (node (lf 66527500509225) (lf 1157560357721391178) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506473) (lf 7453232293481722200100) (lf 3506473) (lf 3506473)))) (node (node (node (lf 25840603766799) (lf 3309923) (lf 9224434979833511772202) (lf 25840603766799)) (node (lf 1491124) (lf 8043744272225569259548) (lf 1491124) (lf 1491124)) (node (lf 14631485651) (lf 93469293232136) (lf 14631485651) (lf 14631485651)) (node (lf 1144042963649282222) (lf 1107976775717404680) (lf 1144042963649282222) (lf 1144042963649282222))) (node (node (lf 84628054252200188107194376) (lf 7526974222785304559632) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11585104751533025091610) (lf 9298275992726942973982) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1794139) (lf 111061479538708) (lf 1794139) (lf 1794139)) (node (lf 69827377979499) (lf 9002902898769591320590) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1351717) (lf 8043492068447412797464) (lf 1351717) (lf 1351717)) (node (lf 1056825) (lf 7896026214343152943150) (lf 1056825) (lf 1056825)) (node (lf 14967070927) (lf 1157560355171254308) (lf 14967070927) (lf 14967070927)) (node (lf 3285391) (lf 1044950569250865172) (lf 3285391) (lf 3285391))) (node (node (lf 1053944579064430763) (lf 7600977376260437671960) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1053962173263995018) (lf 9150512912042392404040) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 1925227) (lf 1157562559026380908) (lf 1925227) (lf 1925227)) (node (lf 3424565) (lf 7748524313849688014884) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7600842263877932630150) (lf 3506545) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1499191) (lf 7895963155152276619294) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 141304022384648) (lf 48934106488855) (lf 48934106488855)) (node (lf 1675407239156768820) (lf 1126008766681628680) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 120409073885339) (lf 7895981161854204739600) (lf 120409073885339) (lf 120409073885339)) (node (lf 8389107771) (lf 7527109343968265453608) (lf 8389107771) (lf 8389107771)) (node (lf 138003542139091) (lf 1157533965952270358) (lf 138003542139091) (lf 138003542139091)) (node (lf 1144052860663447770) (lf 738675003700232212) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 161631833538599) (lf 8855193843688383250456) (lf 161631833538599) (lf 161631833538599)) (node (lf 2105521) (lf 9371765743541136310324) (lf 2105521) (lf 2105521)) (node (lf 1056857) (lf 891806195512819754) (lf 1056857) (lf 1056857)) (node (lf 3490065) (lf 8560027923010472411158) (lf 3490065) (lf 3490065))) (node (node (lf 12684992683) (lf 9372062965723380514840) (lf 12684992683) (lf 12684992683)) (node (lf 1810637) (lf 9150548944137946316878) (lf 1810637) (lf 1810637)) (node (lf 15772246187) (lf 84664140333064) (lf 15772246187) (lf 15772246187)) (node (lf 3211591) (lf 9224317882944665042980) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 1130630) (lf 3424585) (lf 9224480012531250675748) (lf 1130630)) (node (lf 12684992677) (lf 6641539521041959993372) (lf 12684992677) (lf 12684992677)) (node (lf 43435743043599) (lf 9298276019115222040654) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129722466349) (lf 111055640625160) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 26939175854089) (lf 3211639) (lf 26939175854089) (lf 26939175854089)) (node (lf 65425170161687) (lf 8043555122140730982430) (lf 65425170161687) (lf 65425170161687)) (node (lf 65426781003799) (lf 693632410155433998) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905641074869) (lf 1126010965704917000) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 981886983952629915) (lf 6862999522521609830416) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8389107757) (lf 9371783751342576058408) (lf 8389107757) (lf 8389107757)) (node (lf 138003407855819) (lf 1157552657650221078) (lf 138003407855819) (lf 138003407855819)) (node (lf 2072701) (lf 945840589646282772) (lf 2072701) (lf 2072701))) (node (node (lf 127005875314855) (lf 7379472332187444281368) (lf 127005875314855) (lf 127005875314855)) (node (lf 1671368) (lf 9372080995515052818484) (lf 1671368) (lf 1671368)) (node (lf 2105567) (lf 1044928582843695146) (lf 2105567) (lf 2105567)) (node (lf 3293463) (lf 8560036930209727168534) (lf 3293463) (lf 3293463)))) (node (node (node (lf 40133852274697) (lf 3162451) (lf 9224317884044176670758) (lf 40133852274697)) (node (lf 11745452199) (lf 6862963500321660567580) (lf 11745452199) (lf 11745452199)) (node (lf 7583965263) (lf 9298276025712291807322) (lf 7583965263) (lf 7583965263)) (node (lf 139104127393965) (lf 1107967979624251400) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5704458261) (lf 3375485) (lf 5704458261) (lf 5704458261)) (node (lf 1515577) (lf 7379535385880762466334) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571270) (lf 945833995731091470) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204444672231) (lf 1098956382188765198) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 52228882915351) (lf 8043708236831480463376) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523341883) (lf 9150566937645734903848) (lf 8523341883) (lf 8523341883)) (node (lf 8389369941) (lf 891801247240732698) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513900345000124) (lf 765703198936973332) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 57728185999397) (lf 7379508360984463310872) (lf 57728185999397) (lf 57728185999397)) (node (lf 1035945575865450695) (lf 9150666024534118629430) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 15638257831) (lf 1157559257941311558) (lf 15638257831) (lf 15638257831)) (node (lf 3408159) (lf 9076536759274302636058) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13758734475) (lf 3375457) (lf 8560199070791429079082) (lf 13758734475)) (node (lf 11879702697) (lf 8043618171436002656284) (lf 11879702697) (lf 11879702697)) (node (lf 1728595) (lf 10804690952) (lf 1728595) (lf 1728595)) (node (lf 17114685615) (lf 1062939679260966920) (lf 17114685615) (lf 17114685615))) (node (node (lf 118209782145159) (lf 6420151563962208682000) (lf 118209782145159) (lf 118209782145159)) (node (lf 12416524441) (lf 8855364983772758523934) (lf 12416524441) (lf 12416524441)) (node (lf 8120901657) (lf 90170758299668) (lf 8120901657) (lf 8120901657)) (node (lf 66528440295481) (lf 9076536752677232869390) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 8191210140627843104910) (lf 6198817661073102192664) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325151) (lf 9298086849239174463532) (lf 17114325151) (lf 17114325151)) (node (lf 6376087639) (lf 1157562553523453978) (lf 6376087639) (lf 6376087639)) (node (lf 1056895) (lf 1125993373518610452) (lf 1056895) (lf 1056895))) (node (node (lf 1044936280432255140) (lf 8043618169236979400728) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 50033081294923) (lf 9298140900131284402234) (lf 50033081294923) (lf 50033081294923)) (node (lf 132506789404873) (lf 1108000967859552338) (lf 132506789404873) (lf 132506789404873)) (node (lf 3260715) (lf 9076545771971115532324) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1216014783430770703) (lf 3342697) (lf 8707809069770579001418) (lf 1216014783430770703)) (node (lf 64324987297813) (lf 9150666010240467468316) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308438262711230484) (lf 111061479538696) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 16175177961) (lf 1044928579017981960) (lf 16175177961) (lf 16175177961))) (node (node (lf 1269787) (lf 9297861653864642740240) (lf 1269787) (lf 1269787)) (node (lf 12819325083) (lf 8855220874082240544808) (lf 12819325083) (lf 12819325083)) (node (lf 52232909905995) (lf 141303082745876) (lf 52232909905995) (lf 52232909905995)) (node (lf 69827243630683) (lf 9003056021156922195982) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 98967590600869) (lf 6346436649659320827928) (lf 98967590600869) (lf 98967590600869)) (node (lf 1564849) (lf 8855337970971087274030) (lf 1564849) (lf 1564849)) (node (lf 14967038111) (lf 891803996489564198) (lf 14967038111) (lf 14967038111)) (node (lf 3482023) (lf 1126027458379579412) (lf 3482023) (lf 3482023))) (node (node (lf 59926403964965) (lf 9150512885654113337368) (lf 59926403964965) (lf 59926403964965)) (node (lf 1495245659191222346) (lf 9371909869724328706120) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 8255266859) (lf 675618010907656200) (lf 8255266859) (lf 8255266859)) (node (lf 3440955) (lf 9224263839749136498724) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 10134610055) (lf 3195211) (lf 9076563787469136674854) (lf 10134610055)) (node (lf 8707709976289488486564) (lf 7526983236581629083676) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448519) (lf 9372081013107238862932) (lf 14027448519) (lf 14027448519)) (node (lf 13429734148749316948012) (lf 134148203380744) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 10035389081661512728584) (lf 3375481) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 12416639143) (lf 8043564129339985739806) (lf 12416639143) (lf 12416639143)) (node (lf 103367511432038939215151174) (lf 738678859104550926) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136355885252788) (lf 1108000964973576200) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 33537051025429) (lf 9371765723749927010320) (lf 33537051025429) (lf 33537051025429)) (node (lf 12685107357) (lf 8043681228427855724584) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956933029675210) (lf 1157559254720086038) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732019261) (lf 1107970178647539732) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 127005875298439) (lf 6715398552731947221016) (lf 127005875298439) (lf 127005875298439)) (node (lf 47834058006599) (lf 9371846809433940754486) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810593) (lf 1098971778372239402) (lf 1810593) (lf 1810593)) (node (lf 3473689) (lf 8560054944608236683286) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1269899) (lf 3293523) (lf 9076861025044543668262) (lf 1269899)) (node (lf 11745419407) (lf 6862972507520915324956) (lf 11745419407) (lf 11745419407)) (node (lf 7583965257) (lf 9372063014101892137072) (lf 7583965257) (lf 7583965257)) (node (lf 1135037413930401964) (lf 891797393312530440) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 30238650343447) (lf 3473789) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825639449) (lf 7896044219945569435678) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061472918) (lf 1157552657113350158) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775308983) (lf 6272568603073497448462) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 34636696838159) (lf 9298140877041540218896) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228243487) (lf 9372026945722454507560) (lf 4228243487) (lf 4228243487)) (node (lf 8389369885) (lf 1157536165243994138) (lf 8389369885) (lf 8389369885)) (node (lf 14093889002893577470014) (lf 1044926379994693652) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 97318121824421) (lf 7379517368183718068248) (lf 97318121824421) (lf 97318121824421)) (node (lf 1646665) (lf 7896107285733515526202) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 1157562556476244038) (lf 16577781959) (lf 16577781959)) (node (lf 3162407) (lf 8707610884998695272474) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13758734493) (lf 3490145) (lf 9224281857446180896810) (lf 13758734493)) (node (lf 16174686381) (lf 9371783744745506291740) (lf 16174686381) (lf 16174686381)) (node (lf 185823505580115) (lf 88521021014024) (lf 185823505580115) (lf 185823505580115)) (node (lf 15503843503) (lf 765703198936973320) (lf 15503843503) (lf 15503843503))) (node (node (lf 963870386017198214) (lf 8043465042451602014224) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 67624059232299) (lf 8855419026968287068190) (lf 67624059232299) (lf 67624059232299)) (node (lf 14564384921) (lf 91270269943828) (lf 14564384921) (lf 14564384921)) (node (lf 136905775554793) (lf 9002758783581515202574) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 270365) (lf 6715326495137909162008) (lf 270365) (lf 270365)) (node (lf 516145) (lf 9298122878036193493036) (lf 516145) (lf 516145)) (node (lf 6376054863) (lf 1157518573728776228) (lf 6376054863) (lf 6376054863)) (node (lf 2105599) (lf 1098987168514752532) (lf 2105599) (lf 2105599))) (node (node (lf 10994736881380318609451) (lf 7822320290746845429784) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 1486246156383649867) (lf 9372026955618059157562) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 132506789159081) (lf 1157559260223012968) (lf 132506789159081) (lf 132506789159081)) (node (lf 3391789) (lf 7748398213060121411620) (lf 3391789) (lf 3391789)))) (node (node (node (lf 113811198713999) (lf 3342701) (lf 113811198713999) (lf 113811198713999)) (node (lf 11363716799950764670996) (lf 6346436652957855711262) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 16443449557) (lf 141303082745864) (lf 16443449557) (lf 16443449557)) (node (lf 9445818463007429755056) (lf 1125993373518610440) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 50031738740763) (lf 8043492064049366286352) (lf 50031738740763) (lf 50031738740763)) (node (lf 16845856923) (lf 7379517376979811090472) (lf 16845856923) (lf 16845856923)) (node (lf 67626072694859) (lf 137449758998548) (lf 67626072694859) (lf 67626072694859)) (node (lf 13946306041455445884986) (lf 747680004065902612) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 12081004709) (lf 6862945483724127797272) (lf 12081004709) (lf 12081004709)) (node (lf 1548465) (lf 9371909855430677545006) (lf 1548465) (lf 1548465)) (node (lf 778333) (lf 945847192018108454) (lf 778333) (lf 778333)) (node (lf 3211535) (lf 1126035154961088532) (lf 3211535) (lf 3211535))) (node (node (lf 11068532865974057410596) (lf 8043744270026546003992) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 14027432139) (lf 9372026963314640552008) (lf 14027432139) (lf 14027432139)) (node (lf 15906726091) (lf 909805195020582920) (lf 15906726091) (lf 15906726091)) (node (lf 3408193) (lf 9002920925262728740900) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 13355901063) (lf 3342667) (lf 8707755006783841157158) (lf 13355901063)) (node (lf 25841409253391) (lf 8043492070646436053020) (lf 25841409253391) (lf 25841409253391)) (node (lf 122609439694991) (lf 9371927891819419615318) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104396091627) (lf 747680004065902600) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11879456911) (lf 3473785) (lf 11879456911) (lf 11879456911)) (node (lf 12819292327) (lf 8043591150937750011934) (lf 12819292327) (lf 12819292327)) (node (lf 135804250415315) (lf 765700456868823054) (lf 135804250415315) (lf 135804250415315)) (node (lf 69827109511255) (lf 1108019656671526920) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10478164998020239958042) (lf 9297996761853464100880) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 16980091061) (lf 9371864816135868874792) (lf 16980091061) (lf 16980091061)) (node (lf 9224362949183415074970) (lf 738678859909857306) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 114852675792889672658419804) (lf 891802890870751252) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1035927981128999046) (lf 7600842268271616311320) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 179226167279687) (lf 9150512902146787754038) (lf 179226167279687) (lf 179226167279687)) (node (lf 1712289) (lf 1125993376136511530) (lf 1712289) (lf 1712289)) (node (lf 3244315) (lf 9224137731262988501014) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11476787339) (lf 3359063) (lf 7453376411968333201450) (lf 11476787339)) (node (lf 3288719377) (lf 6863008536317934354460) (lf 3288719377) (lf 3288719377)) (node (lf 14027448521) (lf 10805583892) (lf 14027448521) (lf 14027448521)) (node (lf 16175161519) (lf 1107970178647539720) (lf 16175161519) (lf 16175161519))) (node (node (lf 1252030385236410391) (lf 3383707) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8120639513) (lf 9297996769550045495326) (lf 8120639513) (lf 8120639513)) (node (lf 5973401673) (lf 1107974028549603342) (lf 5973401673) (lf 5973401673)) (node (lf 1144050661371723958) (lf 7305604285601620901902) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 86441664369572614550798358) (lf 9372080975723843518480) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819325103) (lf 8855220876281263800364) (lf 12819325103) (lf 12819325103)) (node (lf 14832853149) (lf 1157552657918656538) (lf 14832853149) (lf 14832853149)) (node (lf 17114816759) (lf 1125991174495322132) (lf 17114816759) (lf 17114816759))) (node (node (lf 128105521160359) (lf 7896026202248525037592) (lf 128105521160359) (lf 128105521160359)) (node (lf 14027399367) (lf 8043699252721969889338) (lf 14027399367) (lf 14027399367)) (node (lf 66528037642313) (lf 1157554860163170378) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309863) (lf 9224263834251578359834) (lf 3309863) (lf 3309863)))) (node (node (node (lf 112161730035850) (lf 3195235) (lf 9076743933653255077930) (lf 112161730035850)) (node (lf 12550856885) (lf 7896134290838605381660) (lf 12550856885) (lf 12550856885)) (node (lf 119861130461395) (lf 91270269943816) (lf 119861130461395) (lf 119861130461395)) (node (lf 1080992568866095278) (lf 1044926379994693640) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 84626873552489231146975240) (lf 6420169578360718196752) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 67624193450011) (lf 9150666011339979096094) (lf 67624193450011) (lf 67624193450011)) (node (lf 16711885001) (lf 141298653020180) (lf 16711885001) (lf 16711885001)) (node (lf 9445854497302006923448) (lf 9224137726864941989902) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1319069) (lf 7600770210677578252312) (lf 1319069) (lf 1319069)) (node (lf 499745) (lf 9298276000423524368428) (lf 499745) (lf 499745)) (node (lf 6375989279) (lf 1157540563961659428) (lf 6375989279) (lf 6375989279)) (node (lf 3187075) (lf 1062960569982205972) (lf 3187075) (lf 3187075))) (node (node (lf 102816082665643) (lf 9150485864056349065240) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410416439435) (lf 9371864833728054919240) (lf 120410416439435) (lf 120410416439435)) (node (lf 1080992019110232232) (lf 1157559260491448428) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3522861) (lf 9076563786369625047076) (lf 3522861) (lf 3522861)))) (node (node (node (lf 113811198697607) (lf 3441009) (lf 113811198697607) (lf 113811198697607)) (node (lf 16443154597) (lf 6862945487022662680606) (lf 16443154597) (lf 16443154597)) (node (lf 65426915254355) (lf 135250735710216) (lf 65426915254355) (lf 65426915254355)) (node (lf 66528305913909) (lf 1062958370958917640) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 102815008792731) (lf 7895963147455695224848) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094124085) (lf 9150404808059149271080) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825608357357961290) (lf 1157516373765963798) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140204713140443) (lf 1062931982679457812) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1324087980348211239) (lf 7822176175558769311768) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1515681) (lf 9372026949020989390894) (lf 1515681) (lf 1515681)) (node (lf 761945) (lf 1157559255793827878) (lf 761945) (lf 761945)) (node (lf 3408145) (lf 7305649325995941199894) (lf 3408145) (lf 3408145))) (node (node (lf 103915460059301) (lf 9371927857734559154200) (lf 103915460059301) (lf 103915460059301)) (node (lf 15906480331) (lf 9372026965513663807564) (lf 15906480331) (lf 15906480331)) (node (lf 1925291) (lf 1107963581577674760) (lf 1925291) (lf 1925291)) (node (lf 3522881) (lf 8707809048879858073636) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 2751602697) (lf 3490125) (lf 8707773021182350671910) (lf 2751602697)) (node (lf 97318524510375) (lf 9371657643955939688476) (lf 97318524510375) (lf 97318524510375)) (node (lf 13893165199) (lf 9372081014206750490710) (lf 13893165199) (lf 13893165199)) (node (lf 139104127639725) (lf 945838390622994440) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1946361877) (lf 3195259) (lf 1946361877) (lf 1946361877)) (node (lf 16577388711) (lf 8043600158137004769310) (lf 16577388711) (lf 16577388711)) (node (lf 122609976631447) (lf 909815644944941070) (lf 122609976631447) (lf 122609976631447)) (node (lf 1684415537923154006) (lf 765690004797292558) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 990895282853224602) (lf 8043699229632225706000) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1564735) (lf 8855401018067335692328) (lf 1564735) (lf 1564735)) (node (lf 6241869901) (lf 1157516374034399258) (lf 6241869901) (lf 6241869901)) (node (lf 114852675792886373586534460) (lf 1062939679260966932) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 57727112241189) (lf 9150368770466037219352) (lf 57727112241189) (lf 57727112241189)) (node (lf 113812943986823) (lf 8855401025763917086774) (lf 113812943986823) (lf 113812943986823)) (node (lf 1917158) (lf 1157540566243360838) (lf 1917158) (lf 1917158)) (node (lf 3440925) (lf 7305649328194964455450) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13624500363) (lf 3359067) (lf 9002902914162754109482) (lf 13624500363)) (node (lf 3288670225) (lf 7527109337371195686940) (lf 3288670225) (lf 3288670225)) (node (lf 14027432081) (lf 134151224172660) (lf 14027432081) (lf 14027432081)) (node (lf 17114734799) (lf 891802890870751240) (lf 17114734799) (lf 17114734799))) (node (node (lf 100615582834823) (lf 3506559) (lf 100615582834823) (lf 100615582834823)) (node (lf 16711622839) (lf 9150485867354883948574) (lf 16711622839) (lf 16711622839)) (node (lf 8120901717) (lf 88520752545812) (lf 8120901717) (lf 8120901717)) (node (lf 2039929) (lf 7305649321597894688782) (lf 2039929) (lf 2039929))) (node (node (lf 122606218043535) (lf 6862891440528599253016) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819292319) (lf 9371765739143089799212) (lf 12819292319) (lf 12819292319)) (node (lf 16980353229) (lf 1157559254988521498) (lf 16980353229) (lf 16980353229)) (node (lf 17114783935) (lf 1044928579017981972) (lf 17114783935) (lf 17114783935))) (node (node (lf 8560118009301034123428) (lf 9371765728147973521432) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15638077641) (lf 9298122885732774887482) (lf 15638077641) (lf 15638077641)) (node (lf 1621361844068098120) (lf 1126010968322555978) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3522857) (lf 7748380198661611896868) (lf 3522857) (lf 3522857)))) (node (node (node (lf 43432789811215) (lf 3342691) (lf 9076897056040585953322) (lf 43432789811215)) (node (lf 1523892) (lf 8855419025868775440412) (lf 1523892) (lf 1523892)) (node (lf 1744981) (lf 93467145748488) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 1125991174495322120) (lf 1974385) (lf 1974385))) (node (node (lf 101165808427158) (lf 7600761199080276983824) (lf 101165808427158) (lf 101165808427158)) (node (lf 12685107371) (lf 9372080983420424912926) (lf 12685107371) (lf 12685107371)) (node (lf 51133398278219) (lf 141300800765972) (lf 51133398278219) (lf 51133398278219)) (node (lf 69827377979483) (lf 7748542316153569624078) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 29140078370853) (lf 8855148807692109463576) (lf 29140078370853) (lf 29140078370853)) (node (lf 1056817) (lf 9150404811357684154414) (lf 1056817) (lf 1056817)) (node (lf 17114587355) (lf 1125990077601628196) (lf 17114587355) (lf 17114587355)) (node (lf 3318163) (lf 1062964968028782612) (lf 3318163) (lf 3318163))) (node (node (lf 1053937981860438154) (lf 9371864807339775852568) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1053962173398212746) (lf 8043744296414825070664) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 8255283307) (lf 1157560360539963508) (lf 8255283307) (lf 8255283307)) (node (lf 3359031) (lf 8560181053094384680996) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7600842271574581174410) (lf 3539313) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 31339772698647) (lf 8043537107742221467678) (lf 31339772698647) (lf 31339772698647)) (node (lf 65427317907539) (lf 88520215658510) (lf 65427317907539) (lf 65427317907539)) (node (lf 1675405039931916340) (lf 945866977925742600) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 102815008776331) (lf 8043555114444149587984) (lf 102815008776331) (lf 102815008776331)) (node (lf 4094074925) (lf 8043618178033072422952) (lf 4094074925) (lf 4094074925)) (node (lf 122610245066955) (lf 909815645481811990) (lf 122610245066955) (lf 122610245066955)) (node (lf 1144052860663447738) (lf 747682203089190932) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 100617059377319) (lf 9150341748868272947224) (lf 100617059377319) (lf 100617059377319)) (node (lf 2105505) (lf 8043618184630142189620) (lf 2105505) (lf 2105505)) (node (lf 106390194915959185433296928) (lf 1157533967294447658) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522833) (lf 9076536757075279380502) (lf 3522833) (lf 3522833))) (node (node (lf 15906218155) (lf 9372080980121890029592) (lf 15906218155) (lf 15906218155)) (node (lf 1941709) (lf 9371909873022863589454) (lf 1941709) (lf 1941709)) (node (lf 1941613) (lf 90162369560584) (lf 1941613) (lf 1941613)) (node (lf 3227975) (lf 9076861023945032040484) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 172041) (lf 3457353) (lf 7305676356389798494246) (lf 172041)) (node (lf 130304812884133) (lf 6715326497336932417564) (lf 130304812884133) (lf 130304812884133)) (node (lf 52232104534031) (lf 9372062995410194464846) (lf 52232104534031) (lf 52232104534031)) (node (lf 68726792233005) (lf 115454224007176) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 44531361898505) (lf 3252619) (lf 44531361898505) (lf 44531361898505)) (node (lf 65424633159703) (lf 6862972508620426952734) (lf 65424633159703) (lf 65424633159703)) (node (lf 65427317907527) (lf 725164211931660302) (lf 65427317907527) (lf 65427317907527)) (node (lf 139104664330421) (lf 1044950569250865160) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 981886983818403978) (lf 8043591143241168617488) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 8389107741) (lf 7600959370658021179432) (lf 8389107741) (lf 8389107741)) (node (lf 120410684874907) (lf 1062938032812687382) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732084845) (lf 1044919782924828692) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 127004935774343) (lf 7600833261072361553944) (lf 127004935774343) (lf 127004935774343)) (node (lf 1736904) (lf 8043618185729653817398) (lf 1736904) (lf 1736904)) (node (lf 1826977) (lf 1157552658992398378) (lf 1826977) (lf 1826977)) (node (lf 3375385) (lf 9076545764274534137878) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40134926016521) (lf 3195219) (lf 8707908129171172032550) (lf 40134926016521)) (node (lf 105015105904783) (lf 8043555121041219354652) (lf 105015105904783) (lf 105015105904783)) (node (lf 5436465169) (lf 9372063002007264231514) (lf 5436465169) (lf 5436465169)) (node (lf 1135039063399416012) (lf 1125982378402168840) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 46732801155093) (lf 3391869) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825655861) (lf 7527109338470707314718) (lf 3825655861) (lf 3825655861)) (node (lf 8191327264458147414166) (lf 1157540562485264398) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204444672215) (lf 1107963581577723918) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 34636696870927) (lf 9298086833846011674640) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228309039) (lf 9298140890235679752232) (lf 4228309039) (lf 4228309039)) (node (lf 6241820701) (lf 891797397272313882) (lf 6241820701) (lf 6241820701)) (node (lf 9445872513899808129212) (lf 891803990382395412) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 57727112224777) (lf 7600869289869380583448) (lf 57727112224777) (lf 57727112224777)) (node (lf 1035941177416278150) (lf 9372026953419035902006) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2023655) (lf 1107994370789785670) (lf 2023655) (lf 2023655)) (node (lf 3490079) (lf 9224110711864247484442) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11611119761) (lf 3408225) (lf 8707773023381373927466) (lf 11611119761)) (node (lf 11879702673) (lf 8855274910680699322396) (lf 11879702673) (lf 11879702673)) (node (lf 50033618231379) (lf 17247141896) (lf 50033618231379) (lf 50033618231379)) (node (lf 15772278959) (lf 1098968476816801800) (lf 15772278959) (lf 15772278959))) (node (node (lf 819742003801809030) (lf 6862873421732043227152) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 16711622825) (lf 9298086841542593069086) (lf 16711622825) (lf 16711622825)) (node (lf 14564384981) (lf 90168610816020) (lf 14564384981) (lf 14564384981)) (node (lf 113643749955258445950812216) (lf 7748380186566983991310) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8191210140627843072142) (lf 6346391613663047041048) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9371806279240076607646) (lf 9371873825534146887724) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376087631) (lf 747687708901818404) (lf 6376087631) (lf 6376087631)) (node (lf 1056893) (lf 909835981346619412) (lf 1056893) (lf 1056893))) (node (node (lf 1400875) (lf 9297996766251510611992) (lf 1400875) (lf 1400875)) (node (lf 58829979623499) (lf 9371927876426256826426) (lf 58829979623499) (lf 58829979623499)) (node (lf 128108608430249) (lf 1157560358258262098) (lf 128108608430249) (lf 128108608430249)) (node (lf 3309867) (lf 9224119724561060380708) (lf 3309867) (lf 3309867)))) (node (node (node (lf 96216999387271) (lf 3178861) (lf 9224317903835385970762) (lf 96216999387271)) (node (lf 11363464596172608667668) (lf 9372026939125384740892) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14564368595) (lf 141300800765960) (lf 14564368595) (lf 14564368595)) (node (lf 16175177937) (lf 1062942977795899400) (lf 16175177937) (lf 16175177937))) (node (node (lf 32437673631771) (lf 6862900443329807499280) (lf 32437673631771) (lf 32437673631771)) (node (lf 16845889723) (lf 9150368779262130241576) (lf 16845889723) (lf 16845889723)) (node (lf 67626341195859) (lf 141303619682324) (lf 67626341195859) (lf 67626341195859)) (node (lf 69827243630651) (lf 9224416950041839468558) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 98967590600869) (lf 6420223625954293252120) (lf 98967590600869) (lf 98967590600869)) (node (lf 1564833) (lf 9150485876150976970798) (lf 1564833) (lf 1564833)) (node (lf 17114587343) (lf 1157533967026012198) (lf 17114587343) (lf 17114587343)) (node (lf 3514795) (lf 1108015258624950292) (lf 3514795) (lf 3514795))) (node (node (lf 59927477723179) (lf 9298086838244058185752) (lf 59927477723179) (lf 59927477723179)) (node (lf 12249124504285802504266) (lf 8855419050058031251528) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7181262891) (lf 738668406630367240) (lf 7181262891) (lf 7181262891)) (node (lf 3506491) (lf 7748542328248197529636) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 11208351879) (lf 3244363) (lf 7453376409769309945894) (lf 11208351879)) (node (lf 1433647) (lf 7600770212876601507868) (lf 1433647) (lf 1433647)) (node (lf 114912858267791) (lf 8855419057754612645974) (lf 114912858267791) (lf 114912858267791)) (node (lf 110016824881924623630434348) (lf 135247849226248) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 10035389090458612408334) (lf 3408249) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 16577405111) (lf 8855220868584682405918) (lf 16577405111) (lf 16577405111)) (node (lf 103366625961301253300994070) (lf 1157515273717448718) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 138554908508340) (lf 1126015363751493640) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 51129237069845) (lf 7527109330774125920272) (lf 51129237069845) (lf 51129237069845)) (node (lf 16980091067) (lf 9150485872852442087464) (lf 16980091067) (lf 16980091067)) (node (lf 8191345281055680184474) (lf 1157560354231730198) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727731888189) (lf 1125984577425457172) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 819750800968704134) (lf 6862972505321892069400) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1468220762757857351) (lf 9371864823832450269238) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105561) (lf 1157559256062263338) (lf 2105561) (lf 2105561)) (node (lf 3490073) (lf 8707628897198181531670) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1400971) (lf 3342675) (lf 9224434977634488516646) (lf 1400971)) (node (lf 12819226767) (lf 8043564128240474112028) (lf 12819226767) (lf 12819226767)) (node (lf 5436416017) (lf 9372081028500401651824) (lf 5436416017) (lf 5436416017)) (node (lf 1135039063399170220) (lf 909811792090447880) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 47830836387863) (lf 3506557) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639541) (lf 8043618172535514284062) (lf 8120639541) (lf 8120639541)) (node (lf 9076798001593970114710) (lf 1157554856136638478) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310192311) (lf 8559964868217642598414) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 52228882882575) (lf 9371927853336512643088) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341871) (lf 9298275998224501112872) (lf 8523341871) (lf 8523341871)) (node (lf 14832853205) (lf 945844442769276954) (lf 14832853205) (lf 14832853205)) (node (lf 115457138711704186634616894) (lf 1062940778772611092) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 101716168335525) (lf 7527091320773662916632) (lf 101716168335525) (lf 101716168335525)) (node (lf 57730333745223) (lf 8043681238323460374586) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781927) (lf 1157540566511796298) (lf 16577781927) (lf 16577781927)) (node (lf 3211559) (lf 9002758790178584969242) (lf 3211559) (lf 3211559)))) (node (node (node (lf 94568470151306) (lf 3514795) (lf 8560235099588448108586) (lf 94568470151306)) (node (lf 11879653521) (lf 8043681221830785957916) (lf 11879653521) (lf 11879653521)) (node (lf 185823505596499) (lf 90170758299656) (lf 185823505596499) (lf 185823505596499)) (node (lf 17114456239) (lf 891803990382395400) (lf 17114456239) (lf 17114456239))) (node (node (lf 963870386419851398) (lf 9297843639466133225488) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 67624059232283) (lf 9150566932148176764958) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564368585) (lf 141298384551956) (lf 14564368585) (lf 14564368585)) (node (lf 136905775456441) (lf 9076545759876487626766) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 270361) (lf 6862900447727854010392) (lf 270361) (lf 270361)) (node (lf 1056831) (lf 9371909854331165917228) (lf 1056831) (lf 1056831)) (node (lf 8523604055) (lf 1157533966891794468) (lf 8523604055) (lf 8523604055)) (node (lf 2105597) (lf 1126008766681628692) (lf 2105597) (lf 2105597))) (node (node (lf 1342130966160048171) (lf 7896107267041817853976) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 1486246157188956235) (lf 9298276008120105762874) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 136904835670185) (lf 1157560359734657128) (lf 136904835670185) (lf 136904835670185)) (node (lf 3440941) (lf 8560054952304818077732) (lf 3440941) (lf 3440941)))) (node (node (node (lf 113811198697611) (lf 3285391) (lf 113811198697611) (lf 113811198697611)) (node (lf 93091568025198314593222676) (lf 6420223629252828135454) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16443482325) (lf 134148203487240) (lf 16443482325) (lf 16443482325)) (node (lf 2007157) (lf 909835981346619400) (lf 2007157) (lf 2007157))) (node (node (lf 1270046982769180699) (lf 8855148803294062952464) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 138001260044443) (lf 7600878305864728363048) (lf 138001260044443) (lf 138001260044443)) (node (lf 50033349713947) (lf 141304022384660) (lf 50033349713947) (lf 50033349713947)) (node (lf 13946297033705294348346) (lf 765694402843820052) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1368103) (lf 7379454317788934766616) (lf 1368103) (lf 1368103)) (node (lf 1548449) (lf 8855419035764380090414) (lf 1548449) (lf 1548449)) (node (lf 778329) (lf 1157540564095877158) (lf 778329) (lf 778329)) (node (lf 3244303) (lf 6051225692985136201750) (lf 3244303) (lf 3244303))) (node (node (lf 97318390292645) (lf 9150548914451132366872) (lf 97318390292645) (lf 97318390292645)) (node (lf 15906480331) (lf 9298276015816687157320) (lf 15906480331) (lf 15906480331)) (node (lf 15906726059) (lf 945833992576417800) (lf 15906726059) (lf 15906726059)) (node (lf 3440961) (lf 9076707901557701165092) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 13356032135) (lf 3375437) (lf 9002902911963730853926) (lf 13356032135)) (node (lf 34637770711055) (lf 8855148809891132719132) (lf 34637770711055) (lf 34637770711055)) (node (lf 13893197967) (lf 9150666042126304673878) (lf 13893197967) (lf 13893197967)) (node (lf 132507057873101) (lf 765694402843820040) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14026940559) (lf 3506553) (lf 14026940559) (lf 14026940559)) (node (lf 12819292311) (lf 8855247890182446678046) (lf 12819292311) (lf 12819292311)) (node (lf 119311441748119) (lf 1157518572252381198) (lf 119311441748119) (lf 119311441748119)) (node (lf 69827109511223) (lf 1126035154961088520) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10478164998020239958036) (lf 9371783738148436525072) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 12684992669) (lf 7896134297435675148328) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956382669815962) (lf 1157515274522755098) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419772) (lf 909817289648668692) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1035927981531652230) (lf 7822203197156533583896) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 179226167328839) (lf 9371873831031705026614) (lf 179226167328839) (lf 179226167328839)) (node (lf 9445732885817342951584) (lf 1157562554597195818) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3277083) (lf 8560181045397803286550) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13624270987) (lf 3424599) (lf 7748524317148222898218) (lf 13624270987)) (node (lf 7583703087) (lf 8043600157037493141532) (lf 7583703087) (lf 7583703087)) (node (lf 16174948559) (lf 88521021857818) (lf 16174948559) (lf 16174948559)) (node (lf 17114734823) (lf 1125984577425457160) (lf 17114734823) (lf 17114734823))) (node (node (lf 1252047977422454807) (lf 3408255) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12416639157) (lf 9371783745845017919518) (lf 12416639157) (lf 12416639157)) (node (lf 8120901719) (lf 1157560353694859278) (lf 8120901719) (lf 8120901719)) (node (lf 1144050661371592886) (lf 7748326143371455447054) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 86441664369572614550798350) (lf 5829873772398985314328) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819325087) (lf 9297942734051098345516) (lf 12819325087) (lf 12819325087)) (node (lf 14832804045) (lf 1062938033081122842) (lf 14832804045) (lf 14832804045)) (node (lf 140204578889919) (lf 891806189405683732) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 128104984289445) (lf 8043600154838469885976) (lf 128104984289445) (lf 128104984289445)) (node (lf 14564270279) (lf 8043708259921224646714) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642281) (lf 1157559258209747018) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326247) (lf 6272640672762163413028) (lf 3326247) (lf 3326247)))) (node (node (node (lf 112161730035856) (lf 3228003) (lf 9224317886243199926314) (lf 112161730035856)) (node (lf 12483739828) (lf 8043708243428550230044) (lf 12483739828) (lf 12483739828)) (node (lf 14363033811) (lf 141298384551944) (lf 14363033811) (lf 14363033811)) (node (lf 1144046262452601006) (lf 1062940778772611080) (lf 1144046262452601006) (lf 1144046262452601006))) (node (node (lf 84628054252200188107210772) (lf 6641530507245635469328) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 67623924883483) (lf 9298239963929923944478) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564270233) (lf 108862456250388) (lf 14564270233) (lf 14564270233)) (node (lf 9445854496202495295672) (lf 7748524301755060109326) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1319065) (lf 7822131139562495524888) (lf 1319065) (lf 1319065)) (node (lf 1056829) (lf 9372062976718496792620) (lf 1056829) (lf 1056829)) (node (lf 8523603999) (lf 1157552658589745188) (lf 8523603999) (lf 8523603999)) (node (lf 3219847) (lf 1107996566926999572) (lf 3219847) (lf 3219847))) (node (node (lf 96218878664843) (lf 9298059816646293913624) (lf 96218878664843) (lf 96218878664843)) (node (lf 1053962173398221003) (lf 7896134315027861192776) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1117020816129196200) (lf 1157560360003092588) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3359023) (lf 9224137738959569895460) (lf 3359023) (lf 3359023)))) (node (node (node (lf 6420178585566483398790) (lf 3457393) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702591025317) (lf 7379454321087469649950) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106587159) (lf 141303753916424) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727329169461) (lf 1098987168514752520) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 102814874558603) (lf 9150341744470226436112) (lf 102814874558603) (lf 102814874558603)) (node (lf 4094124077) (lf 9371765736944066543656) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825608357357961242) (lf 765700457405693974) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067032763) (lf 1098960780235292692) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 161631296618535) (lf 7895963151853741735960) (lf 161631296618535) (lf 161631296618535)) (node (lf 2105529) (lf 9372062977818008420398) (lf 2105529) (lf 2105529)) (node (lf 761937) (lf 1157560355305472038) (lf 761937) (lf 761937)) (node (lf 3440913) (lf 7453223278585886048278) (lf 3440913) (lf 3440913))) (node (node (lf 11611234469) (lf 9150666008041444212760) (lf 11611234469) (lf 11611234469)) (node (lf 15906513101) (lf 9372062994310682837068) (lf 15906513101) (lf 15906513101)) (node (lf 16846250187) (lf 1125977980355592200) (lf 16846250187) (lf 16846250187)) (node (lf 3547567) (lf 9002956954059747770404) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 4899086345) (lf 3359055) (lf 8560235097389424853030) (lf 4899086345)) (node (lf 11879702699) (lf 6862945485923151052828) (lf 11879702699) (lf 11879702699)) (node (lf 14966972559) (lf 9150666044325327929434) (lf 14966972559) (lf 14966972559)) (node (lf 139104396091597) (lf 1044917583901540360) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 29139004497941) (lf 3219847) (lf 29139004497941) (lf 29139004497941)) (node (lf 16577388695) (lf 9150404802561591132190) (lf 16577388695) (lf 16577388695)) (node (lf 135804116164807) (lf 1157536164438687758) (lf 135804116164807) (lf 135804116164807)) (node (lf 1684415537923153974) (lf 909805195020632078) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1302559) (lf 9298077826646756917264) (lf 1302559) (lf 1302559)) (node (lf 4228341815) (lf 9150548923247225389096) (lf 4228341815) (lf 4228341815)) (node (lf 8389369947) (lf 765700457674129434) (lf 8389369947) (lf 8389369947)) (node (lf 139105067245805) (lf 1098968476816801812) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 57728185999399) (lf 9297942723055982067736) (lf 57728185999399) (lf 57728185999399)) (node (lf 118210990497927) (lf 9150548930943806783542) (lf 118210990497927) (lf 118210990497927)) (node (lf 1908967) (lf 1157552660871446598) (lf 1908967) (lf 1908967)) (node (lf 3473693) (lf 7453223280784909303834) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11611021451) (lf 3391835) (lf 9076689890457726533674) (lf 11611021451)) (node (lf 7583703081) (lf 7600896313666168111132) (lf 7583703081) (lf 7583703081)) (node (lf 16174948553) (lf 137449759055994) (lf 16174948553) (lf 16174948553)) (node (lf 17114734767) (lf 909817289648668680) (lf 17114734767) (lf 17114734767))) (node (node (lf 100615985488007) (lf 3539327) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416622761) (lf 8043699237328807100446) (lf 12416622761) (lf 12416622761)) (node (lf 5973385241) (lf 88521021014036) (lf 5973385241) (lf 5973385241)) (node (lf 66528440393833) (lf 7748371179367729233934) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7010483411371519295630) (lf 7379400274593406222360) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325175) (lf 8043618180232095678508) (lf 17114325175) (lf 17114325175)) (node (lf 14832738461) (lf 1107974029354909722) (lf 14832738461) (lf 14832738461)) (node (lf 17114587327) (lf 1062942977795899412) (lf 17114587327) (lf 17114587327))) (node (node (lf 1044931881915957412) (lf 7379535382582227583000) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 15638143177) (lf 9371909862027747311674) (lf 15638143177) (lf 15638143177)) (node (lf 1621361844068098088) (lf 1157562556744679498) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3162411) (lf 8560036937906308562980) (lf 3162411) (lf 3162411)))) (node (node (node (lf 43433863553039) (lf 3178857) (lf 9224480015829785559082) (lf 43433863553039)) (node (lf 1523894) (lf 9150566931048665137180) (lf 1523894) (lf 1523894)) (node (lf 64327135158293) (lf 141298653020168) (lf 64327135158293) (lf 64327135158293)) (node (lf 13577380161132188794928) (lf 891806189405683720) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 118757994471574) (lf 7822122127965194256400) (lf 118757994471574) (lf 118757994471574)) (node (lf 12685107355) (lf 6420241649148895789096) (lf 12685107355) (lf 12685107355)) (node (lf 51133398278171) (lf 115459526115348) (lf 51133398278171) (lf 51133398278171)) (node (lf 69827377979451) (lf 8560235084195285319694) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 3020234789) (lf 9150296712871999160344) (lf 3020234789) (lf 3020234789)) (node (lf 96718788214909369626001440) (lf 8043618181331607306286) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070879) (lf 1157562554194542628) (lf 14967070879) (lf 14967070879)) (node (lf 3350935) (lf 1098993765584617492) (lf 3350935) (lf 3350935))) (node (node (lf 1053944578930204810) (lf 7822347312344609701912) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1679437) (lf 8855401035659521736776) (lf 1679437) (lf 1679437)) (node (lf 7315742795) (lf 1157562559563251828) (lf 7315742795) (lf 7315742795)) (node (lf 3506487) (lf 8707755005684329529380) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7600842271574581174406) (lf 3178869) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 65424767508519) (lf 9150341752166807830558) (lf 65424767508519) (lf 65424767508519)) (node (lf 52232641470487) (lf 141296773791758) (lf 52232641470487) (lf 52232641470487)) (node (lf 1675407238955171892) (lf 1062960569982205960) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 120409073901723) (lf 9297933711458680799248) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094074909) (lf 8855274917277769089064) (lf 4094074909) (lf 4094074909)) (node (lf 138003676356819) (lf 1157536164975558678) (lf 138003676356819) (lf 138003676356819)) (node (lf 1144052860663316666) (lf 765696601867108372) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 96218610196615) (lf 9297915701458217795608) (lf 96218610196615) (lf 96218610196615)) (node (lf 9445588753034933305504) (lf 9371864822732938641460) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827037) (lf 909820594022334506) (lf 1827037) (lf 1827037)) (node (lf 3211543) (lf 9224110709665224228886) (lf 3211543) (lf 3211543))) (node (node (lf 11879686309) (lf 6198817663272125448220) (lf 11879686309) (lf 11879686309)) (node (lf 1695823) (lf 9298140911126400680014) (lf 1695823) (lf 1695823)) (node (lf 68727060930667) (lf 91262015406088) (lf 68727060930667) (lf 68727060930667)) (node (lf 3260743) (lf 9224434976534976888868) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 303113) (lf 3539273) (lf 7453250308979743342630) (lf 303113)) (node (lf 15906218149) (lf 6862900449926877265948) (lf 15906218149) (lf 15906218149)) (node (lf 12322848423588720623686) (lf 9372081009808703979598) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 13429788193594314408012) (lf 127550328307720) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 44533509398537) (lf 3277175) (lf 44533509398537) (lf 44533509398537)) (node (lf 11437260579666835849238) (lf 7379481342685233922078) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 65427317907479) (lf 693632416597884942) (lf 65427317907479) (lf 65427317907479)) (node (lf 138555110105300) (lf 1062964968028782600) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 981886983952621706) (lf 7896026197850478526480) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12685107381) (lf 7822320299542938452008) (lf 12685107381) (lf 12685107381)) (node (lf 138003407855771) (lf 1157554856673509398) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732084797) (lf 1062934181702746132) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 100617059360903) (lf 7895981166252251250712) (lf 100617059360903) (lf 100617059360903)) (node (lf 1736908) (lf 8855337975369133785142) (lf 1736908) (lf 1736908)) (node (lf 1810649) (lf 1062942981353209898) (lf 1810649) (lf 1810649)) (node (lf 3408153) (lf 7305676347593705472022) (lf 3408153) (lf 3408153)))) (node (node (node (lf 40134926082057) (lf 3227987) (lf 9003056034351061729318) (lf 40134926082057)) (node (lf 11745452175) (lf 9297933718055750565916) (lf 11745452175) (lf 11745452175)) (node (lf 7583965261) (lf 9372081016405773746266) (lf 7583965261) (lf 7583965261)) (node (lf 1135039063399415980) (lf 738675003700232200) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 5704687637) (lf 3416479) (lf 5704687637) (lf 5704687637)) (node (lf 3825655833) (lf 7600896314765679738910) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061571222) (lf 1044913185855119374) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204444672183) (lf 1125977980355641358) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 52228882915343) (lf 8043735258429244735504) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228309023) (lf 9371927866530652176424) (lf 4228309023) (lf 4228309023)) (node (lf 8389369933) (lf 1157533966220705818) (lf 8389369933) (lf 8389369933)) (node (lf 9445872510601273245884) (lf 909818389160312852) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 89464347826477860678582280) (lf 7896017195049270280216) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1035945575462789254) (lf 9372062982216054931510) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1892551) (lf 1157560357452955718) (lf 1892551) (lf 1892551)) (node (lf 3178789) (lf 7305658335394219212826) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13758603409) (lf 3440993) (lf 9002920928561263624234) (lf 13758603409)) (node (lf 11879686313) (lf 9150422815860589019164) (lf 11879686313) (lf 11879686313)) (node (lf 1522266157846528083) (lf 88520752545800) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 17114652879) (lf 1107975676205760520) (lf 17114652879) (lf 17114652879))) (node (node (lf 963857191877664902) (lf 7600743184681767469072) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 16711622809) (lf 8043735266125826129950) (lf 16711622809) (lf 16711622809)) (node (lf 14564384969) (lf 141298250317844) (lf 14564384969) (lf 14564384969)) (node (lf 113643749955258445145505848) (lf 8560036925811680657422) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1318945) (lf 6420178589958019465240) (lf 1318945) (lf 1318945)) (node (lf 516157) (lf 8855401020266358947884) (lf 516157) (lf 516157)) (node (lf 8523604059) (lf 1157516374705487908) (lf 8523604059) (lf 8523604059)) (node (lf 1056889) (lf 945864778902454292) (lf 1056889) (lf 1056889))) (node (node (lf 32438747504683) (lf 9371783742546483036184) (lf 32438747504683) (lf 32438747504683)) (node (lf 58829979639883) (lf 9150666026733141884986) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905372803273) (lf 1157562557281550418) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326251) (lf 7305676355290286866468) (lf 3326251) (lf 3326251)))) (node (node (node (lf 113809185431687) (lf 3244397) (lf 9224434997425697816650) (lf 113809185431687)) (node (lf 11363716799950966136868) (lf 9372062967922403770396) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14832804051) (lf 115459526115336) (lf 14832804051) (lf 14832804051)) (node (lf 16175177905) (lf 1098971775351734280) (lf 16175177905) (lf 16175177905))) (node (node (lf 50029859676187) (lf 7600770206279531741200) (lf 50029859676187) (lf 50029859676187)) (node (lf 12550758555) (lf 9371729708147047514152) (lf 12550758555) (lf 12550758555)) (node (lf 52232909840411) (lf 135250735710228) (lf 52232909840411) (lf 52232909840411)) (node (lf 69827243499579) (lf 9224480000436622770190) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 11544101029) (lf 6641584554839210524696) (lf 11544101029) (lf 11544101029)) (node (lf 2105535) (lf 8855401021365870575662) (lf 2105535) (lf 2105535)) (node (lf 14966972575) (lf 909818394999078950) (lf 14966972575) (lf 14966972575)) (node (lf 3547567) (lf 1126029657402867732) (lf 3547567) (lf 3547567))) (node (node (lf 11068316686594672508964) (lf 9371873814539030609944) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1495254456089575501) (lf 9150566955237920948296) (lf 1495254456089575501) (lf 1495254456089575501)) (node (lf 1941739) (lf 747675606019325960) (lf 1941739) (lf 1941739)) (node (lf 3350935) (lf 8560199067492894195748) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 13355835527) (lf 3260747) (lf 7748524314949199642662) (lf 13355835527)) (node (lf 26941189349415) (lf 7822131141761518780444) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027448463) (lf 9150566962934502342742) (lf 14027448463) (lf 14027448463)) (node (lf 13429788191944845393964) (lf 137447140917256) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 82209907429036952849072136) (lf 3424633) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 101717107859607) (lf 9297942726354516951070) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151126) (lf 747686058359308302) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135043461982617780) (lf 1108015258624950280) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 10478020867438799962132) (lf 7822257235954015617040) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12685058221) (lf 9298059825442386935848) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029675162) (lf 1125988427595989014) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366109) (lf 747687700647411732) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1035927981531660455) (lf 7379481339386699038744) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1468220762757857351) (lf 7896134305132256542774) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1777825) (lf 1107978977626996778) (lf 1777825) (lf 1777825)) (node (lf 3522841) (lf 9002776802378071228438) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1663115) (lf 3391829) (lf 9076897053841562697766) (lf 1663115)) (node (lf 7010555477762724118670) (lf 6862999529118679597084) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7583965201) (lf 9372081032898448162936) (lf 7583965201) (lf 7583965201)) (node (lf 17114734827) (lf 945840589646282760) (lf 17114734827) (lf 17114734827))) (node (node (lf 47832447000599) (lf 3539325) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825541145) (lf 8855274911780210950174) (lf 3825541145) (lf 3825541145)) (node (lf 1777753) (lf 1098966829294845966) (lf 1777753) (lf 1777753)) (node (lf 135805189939383) (lf 9002686725987477143566) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 52231030431767) (lf 9372026932528314974224) (lf 52231030431767) (lf 52231030431767)) (node (lf 8523341855) (lf 9372062974519473537064) (lf 8523341855) (lf 8523341855)) (node (lf 14832853197) (lf 1157540563290570778) (lf 14832853197) (lf 14832853197)) (node (lf 14093889002893577273406) (lf 1098969576328445972) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 128104447402149) (lf 7600878297068635340824) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259986953) (lf 8855337977568157040698) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 1044946175029739594) (lf 15503777959) (lf 15503777959)) (node (lf 3227943) (lf 9076545766473557393434) (lf 3227943) (lf 3227943)))) (node (node (node (lf 112160656195722) (lf 3539297) (lf 8707809052178392956970) (lf 112160656195722)) (node (lf 16174686377) (lf 8043699236229295472668) (lf 16174686377) (lf 16174686377)) (node (lf 120410953392339) (lf 141298250317832) (lf 120410953392339) (lf 120410953392339)) (node (lf 1144046262452797646) (lf 909818389160312840) (lf 1144046262452797646) (lf 1144046262452797646))) (node (node (lf 13745439023113) (lf 5829873768000938803216) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638576050203) (lf 9298140884738121613342) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885013) (lf 93461307203604) (lf 16711885013) (lf 16711885013)) (node (lf 9445854497302812360920) (lf 9224119712466432475150) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 270353) (lf 7379409281792660979736) (lf 270353) (lf 270353)) (node (lf 499769) (lf 9150566939844758159404) (lf 499769) (lf 499769)) (node (lf 6376054815) (lf 909817293339967524) (lf 6376054815) (lf 6376054815)) (node (lf 2105593) (lf 945866977925742612) (lf 2105593) (lf 2105593))) (node (node (lf 1342130966965354539) (lf 8043681219631762702360) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1486246157188972619) (lf 9372062984415078187066) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1117024664621465800) (lf 1126027460996972648) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3457325) (lf 8707628904894762926116) (lf 3457325) (lf 3457325)))) (node (node (node (lf 96217938911367) (lf 3375473) (lf 96217938911367) (lf 96217938911367)) (node (lf 12416622757) (lf 6641584558137745408030) (lf 12416622757) (lf 12416622757)) (node (lf 1098999269854716114) (lf 134151224066056) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 68727597867093) (lf 945864778902454280) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1270064576834289691) (lf 9297870661063897497616) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 9224227824150619963546) (lf 7896026211044618059816) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 67626072694811) (lf 725164212468531222) (lf 67626072694811) (lf 67626072694811)) (node (lf 13946306040904549089338) (lf 909809593067159572) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 30239724216359) (lf 7527028270378879615000) (lf 30239724216359) (lf 30239724216359)) (node (lf 2105533) (lf 9150666020136072118318) (lf 2105533) (lf 2105533)) (node (lf 778321) (lf 1157552658723962918) (lf 778321) (lf 778321)) (node (lf 3293455) (lf 6125057705276382412822) (lf 3293455) (lf 3293455))) (node (node (lf 11879686315) (lf 9371909843336049639448) (lf 11879686315) (lf 11879686315)) (node (lf 1679563) (lf 9372062992111659581512) (lf 1679563) (lf 1679563)) (node (lf 2056427) (lf 1044913185854963720) (lf 2056427) (lf 2056427)) (node (lf 3473729) (lf 9224281854147646013476) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 891803995751956615) (lf 3391821) (lf 9076689888258703278118) (lf 891803995751956615)) (node (lf 11142112670088899674126) (lf 9150296715071022415900) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 14966972615) (lf 9372026971011221946454) (lf 14966972615) (lf 14966972615)) (node (lf 132507057873069) (lf 891795194289242120) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14027202705) (lf 3539321) (lf 14027202705) (lf 14027202705)) (node (lf 16577454263) (lf 6863008537417445982238) (lf 16577454263) (lf 16577454263)) (node (lf 122609976631495) (lf 891801246435426318) (lf 122609976631495) (lf 122609976631495)) (node (lf 66528440148023) (lf 738668406630416398) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12684861595) (lf 7896107262643771342864) (lf 12684861595) (lf 12684861595)) (node (lf 16980091053) (lf 8855364989270316662824) (lf 16980091053) (lf 16980091053)) (node (lf 1810525) (lf 747682203089248282) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 945846087204503572) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1384489) (lf 7895990173451506008088) (lf 1384489) (lf 1384489)) (node (lf 118211393167559) (lf 9371900852629469298742) (lf 118211393167559) (lf 118211393167559)) (node (lf 2900074) (lf 1157536168196784198) (lf 2900074) (lf 2900074)) (node (lf 3375389) (lf 9224434968838395494422) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11476885643) (lf 3473751) (lf 8560181056392919564330) (lf 11476885643)) (node (lf 3288702993) (lf 9371765730346996776988) (lf 3288702993) (lf 3288702993)) (node (lf 14027432137) (lf 141300800765985) (lf 14027432137) (lf 14027432137)) (node (lf 16175128783) (lf 747687700647411720) (lf 16175128783) (lf 16175128783))) (node (node (lf 1252047979033067543) (lf 3441023) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12416639145) (lf 7527172388865490616350) (lf 12416639145) (lf 12416639145)) (node (lf 5973401625) (lf 1125988427059118094) (lf 5973401625) (lf 5973401625)) (node (lf 1117028512710705334) (lf 8559982882616152113166) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 86441664369572614550765582) (lf 6198808653873847435288) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325179) (lf 9371729710346070769708) (lf 17114325179) (lf 17114325179)) (node (lf 16980353237) (lf 1157554856941944858) (lf 16980353237) (lf 16980353237)) (node (lf 17114816735) (lf 909820588183601172) (lf 17114816735) (lf 17114816735))) (node (node (lf 128105521160357) (lf 9150404799263056248856) (lf 128105521160357) (lf 128105521160357)) (node (lf 15638012103) (lf 8043735281518988918842) (lf 15638012103) (lf 15638012103)) (node (lf 62129453998121) (lf 1107996569813041226) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424553) (lf 7305658340891777351716) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1171471) (lf 3260771) (lf 9076861027243566923818) (lf 1171471)) (node (lf 12483739828) (lf 8043735265026314502172) (lf 12483739828) (lf 12483739828)) (node (lf 14631469267) (lf 93461307203592) (lf 14631469267) (lf 14631469267)) (node (lf 1144046262184165550) (lf 1098969576328445960) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 84628054252200188107210760) (lf 6862891436130552741904) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11585104751533025091626) (lf 9372026940224896368670) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 16711884953) (lf 141300532297748) (lf 16711884953) (lf 16711884953)) (node (lf 2056315) (lf 8560181040999756775438) (lf 2056315) (lf 2056315))) (node (node (lf 1319057) (lf 7895918115857467949080) (lf 1319057) (lf 1319057)) (node (lf 466993) (lf 9372080991117006307372) (lf 466993) (lf 466993)) (node (lf 14967070935) (lf 1157554857613033508) (lf 14967070935) (lf 14967070935)) (node (lf 3252619) (lf 1126010965704917012) (lf 3252619) (lf 3252619))) (node (node (lf 837765199746654346) (lf 9371846792941266337816) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1053955576194228362) (lf 8855365006862502707272) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1117024664621220008) (lf 1126029660020228204) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3391797) (lf 7453376408669798318116) (lf 3391797) (lf 3391797)))) (node (node (node (lf 7600770206283894702214) (lf 3482023) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1098981675520925860) (lf 7527028273677414498334) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 65426915254343) (lf 137449758998536) (lf 65426915254343) (lf 65426915254343)) (node (lf 1675407239156768852) (lf 1107994367903711240) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 120407060603019) (lf 6862963493724590800912) (lf 120407060603019) (lf 120407060603019)) (node (lf 4094124061) (lf 7379535391378320605224) (lf 4094124061) (lf 4094124061)) (node (lf 121510733439179) (lf 1157518572789252118) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204578660539) (lf 1125982378402168852) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 161631833489447) (lf 8043537104443686584344) (lf 161631833489447) (lf 161631833489447)) (node (lf 1450145) (lf 9372080992216517935150) (lf 1450145) (lf 1450145)) (node (lf 1056861) (lf 1157562554328760358) (lf 1056861) (lf 1056861)) (node (lf 3457297) (lf 7748371183765775745046) (lf 3457297) (lf 3457297))) (node (node (lf 130303739125925) (lf 9372026936926361485336) (lf 130303739125925) (lf 130303739125925)) (node (lf 1712333) (lf 9372081008709192351820) (lf 1712333) (lf 1712333)) (node (lf 16846250155) (lf 82464848642056) (lf 16846250155) (lf 16846250155)) (node (lf 3162439) (lf 9076743930354720194596) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 2751668233) (lf 3408207) (lf 8707809049979369701414) (lf 2751668233)) (node (lf 11879702695) (lf 7379454319987958022172) (lf 11879702695) (lf 11879702695)) (node (lf 8191291231262545068174) (lf 9298239996915272777818) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104396091565) (lf 1062931982679457800) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 46731190542357) (lf 3244411) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802505322663) (lf 9297978755151535980574) (lf 135802505322663) (lf 135802505322663)) (node (lf 118211661586583) (lf 945833992576573454) (lf 118211661586583) (lf 118211661586583)) (node (lf 1684412239320891446) (lf 945833992576466958) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 17044242358287) (lf 9371864802941729341456) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228341807) (lf 9371909852132142661672) (lf 4228341807) (lf 4228341807)) (node (lf 6241869853) (lf 1157518573057687578) (lf 6241869853) (lf 6241869853)) (node (lf 139105067180221) (lf 1107975676205760532) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 57727112241161) (lf 9371729699350954491928) (lf 57727112241161) (lf 57727112241161)) (node (lf 127007083520135) (lf 9298122883533751631926) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577798375) (lf 1062958374515998790) (lf 16577798375) (lf 16577798375)) (node (lf 3490077) (lf 7748371185964799000602) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13758505099) (lf 3490139) (lf 9224263843047671382058) (lf 13758505099)) (node (lf 7583703057) (lf 7822257242551085383708) (lf 7583703057) (lf 7583703057)) (node (lf 14027399313) (lf 88520215609352) (lf 14027399313) (lf 14027399313)) (node (lf 16174932143) (lf 945846087204503560) (lf 16174932143) (lf 16174932143))) (node (node (lf 118208171532423) (lf 5756068777307456864272) (lf 118208171532423) (lf 118208171532423)) (node (lf 12416622745) (lf 9371864810638310735902) (lf 12416622745) (lf 12416622745)) (node (lf 8120901705) (lf 84671052595220) (lf 8120901705) (lf 8120901705)) (node (lf 66528440393817) (lf 8560027918612425900046) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 8191075032088930599054) (lf 7600761203478323494936) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819226783) (lf 9371864818334892130348) (lf 12819226783) (lf 12819226783)) (node (lf 16980353181) (lf 1157560354500165658) (lf 16980353181) (lf 16980353181)) (node (lf 9445881521099733975230) (lf 1098971775351734292) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1044936279962468516) (lf 7600896311467144855576) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1044953874766045382) (lf 8855419042361449857082) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1621357445551554600) (lf 1157552661676752978) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3195179) (lf 8707610890496253411364) (lf 3195179) (lf 3195179)))) (node (node (node (lf 43433863667727) (lf 3211625) (lf 8707773038774536716358) (lf 43433863667727)) (node (lf 1482805) (lf 9298140883638609985564) (lf 1482805) (lf 1482805)) (node (lf 12544200349672429731860) (lf 108862456250376) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 13577380161131920359472) (lf 909820588183601160) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 972878685320454294) (lf 7895909104260166680592) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 16845873339) (lf 7379481348182792060968) (lf 16845873339) (lf 16845873339)) (node (lf 51133398212635) (lf 141301337702420) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727732002875) (lf 9002956941965119864846) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 1315079681447624741) (lf 9297870665461944008728) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1564861) (lf 9297996778346138517550) (lf 1564861) (lf 1564861)) (node (lf 14967038159) (lf 765703206922960934) (lf 14967038159) (lf 14967038159)) (node (lf 3416479) (lf 1108000964973576212) (lf 3416479) (lf 3416479))) (node (node (lf 1053944579064422538) (lf 7896134288639582126104) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 59928820162635) (lf 9150548940839411433544) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315742763) (lf 1157562559697469558) (lf 7315742763) (lf 7315742763)) (node (lf 3359035) (lf 9002902910864219226148) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7600842271574514024582) (lf 3277173) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 34638307581975) (lf 6862963501421172195358) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426781003847) (lf 725162012908371982) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104933028053) (lf 1098989367538040840) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 837756402579759242) (lf 7600842263873569800208) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 8389107765) (lf 9150422822457658785832) (lf 8389107765) (lf 8389107765)) (node (lf 122610245066907) (lf 1157540563022135318) (lf 122610245066907) (lf 122610245066907)) (node (lf 1135045110511911098) (lf 891797393312530452) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 127005338443943) (lf 9371702677753190219800) (lf 127005338443943) (lf 127005338443943)) (node (lf 14295867593) (lf 8855419039062914973748) (lf 14295867593) (lf 14295867593)) (node (lf 1827033) (lf 1157536166317735978) (lf 1827033) (lf 1827033)) (node (lf 3227927) (lf 6272640665065582018582) (lf 3227927) (lf 3227927))) (node (node (lf 130304007577765) (lf 6346391615862070296604) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535523139655) (lf 9150666037728258162766) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727060930637) (lf 93461307097096) (lf 68727060930637) (lf 68727060930637)) (node (lf 3293511) (lf 9076897052742051069988) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p34934 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x447e3a287490c11447607787950eb2203c1e7511b81661e043ac87b102ed20f64538870903f209c40ec885113d13ce2ed8479080e207440f87690ebe210c41e857b08ea13ca23cc48108f213cc2bd883b1166210a88bd117009d152e2a5840308f215ec422875f102e0f8c3075119a1421e4288bc3dd0c1d445601681f50099444e13d827f06b944464598832a21722cc40e4577823e15dc164910aa21f16942cd510b803600641098171220f09e412e50ef9132219286dc27304ad428e10990a3039915de2bb801b0426428c0e445778036006408f821302e209fc13d82790212020c0a78005000e07841808577022a1e643ce875f0ec61fac3e7835d03d6177c3a48745010201541ee825d059220043de90bd8ea621943034577823e006400d821302e209ec13f8301000e053c041857706ba1fac3af87cb03d6177c843d0cb02e941ee42985969a3f169435b4afd8f021d643d8817495ef1f5c3ec875f0ec21fac3cd835d101b15dc08a417182e202cc3d8886d0f011ffe27790ea823b1d443a78aff15ee16cc57e406d82da1d443a6874b06f20d9c2f786fb05d204743278651045e01b403980028eb721043ff411d8bde1d343a586fb05d20b242ce811d1a3e34cc406875b032e066c68a90bd02cd317642a8757210d20363a6874b0df60ba468f87510bca177c69590c91a6d1d6e2d2811d1a7e441c2f7874d0e961be43a8875b1a56140c697847f101a1efc3aa87ad0ff205d483d8394901b169408e8d3f0bde1d343a586f90eb634ac2818d2f220e11fc37d82e91a3e0b2426c87511002322420a8655041a05d43aec7b5089a1d744164801842607423adc11d0bde1d343a586fb05d2347c16486f909b21d443ad8800823b441c2ce85a50bde1d343a586fb05d20b2437c84d90ea204744068d911b7237342f28c5d0eb60744106865507fa0f3c40587550ff243bc1c8475b8ea21d2c3df87c50eaa1d6c3d6881102ea0f3c83dc20d07fa195262ec19f18e920362f7874d0e961bec164811d0ea2203432a820d18ba41ec3e0875710aa442c2cb507b8ea21d340e881c90bca177c0f086271b6531762f7874d0e961bec174836702da0de43a8880d0caa08bc37c84d905921674883811d20f6169c2d28cd318ba1af46c690af21b53176014909102da1d3c2c6858306ea0d9c67b82a109560a142448b9c901b17bc3a6874b0df2136437d82c905d21674883811d20f60ff44068d7f221e202c3aa87f907220ebc62e510f8ea21d341e783c90bba0f743128d88901b04741fe85ef0e9a1d2c37c84d90df60b242ce816d06f20dd488787570f82203488581cf222207840e08166a21717bc3a6811d0ea2442a888c7510e9a073c1e781e11aa2189c0f18db2a21f21542cb87510e9a442e2f285df1b6644261fd8624a0f71d443a58db11b0a179483d880183a2083432a83fd21590476883859d0b4e16942f7874d0e961bec17482c90df213640b687510b1a160c1bc83670a06128c884910b100211fc875844d07fa209441386550eaa1d5c11787ad0ff21e4c0bc8175072609e414290ed023a340a876c7510e9e43b2400c4d922160b240b687510e960de41b38d911b9a200432a822f006a443c877839309024244686510f8ff21ffc3aa875b0f7e1ecc0e4817503c243da400c7510e9a0ff41e8862521e237541c885df10020744886c75d0f8d442e3a8874b041a19541fe841521d636441098cb4a21317bc3a6874b0df2140c37d82e905921d446c09109041a084c32a8415194944266c087510e9a44242ef90c91b8144268428d80a20f17bc3a6874b0df60ba42d38d7b05921be426c8751220e42142f285df1b2e43246d051078b4e1d443a5820d0426195464c83fd082a365c882c5e52159440e2f29101879e42ac0e850ffa1320e4287ec75d0f6943ee3da839521f31d7440050f7832e066c0b38d58a1c7100c87150f58ea21d3c2e785d10756065c1c881750ffe21043d950f38b3a173a878c3ab070543be1d78c74823b002c077811d01992e8e3a8874f0b6e16e45d150ed8b6e16e460a50eb88fe43a61ca844d21cf1fe4872c89d1049438e2ee90aca1c3221440650df8ea21d3486450dd87de0e1a86dc0091a9543663a8874d06f20dbc01783ef0c4a082c02950d18ea21d3486850d788e21132415c8411055215e42b8596a1ab165c225885790ae434e4368828a1a307dc31350cf88de0e12866c3b70b9d432e2cb87ad113a214a864c3ed0c49431e23886b0a18b066c0bb50c390ae165a860c8990f4d42fe2ee90a4a0ef41dc40650bd83c242ee83d81cea17300a403c50b787ba429285ac69916e942ce34c8c058d2e3012858c029213d42be3a7874d04e61a22856d09d079d425685483ce96671d443a69095166542ae3e290a990822042853cd51033636c2852d09d0799428e3df90a18eaa1eb40ba509f801e000a84ed0811019426e1ca9099a112202a84bc74f0e96127435850958ea21d34301860516e12cce59a85ff1665424e1428176a123002c001508f8052000a846c597072a422e4299089913a1fe2843c7c1039d42162cb907903a1420e44287c0a0eb41d40e850818eae41fe42a8596a0fb1ac414e84a4a0f7165c83cc7c120ef221442a507582f241ce3df9071913a1eb2837c7510e96088c328506d9b0a066c6a5506b8c4e35c2834c5ad0d65) (ReplayFast.packedGroup 6 0xad47938cdb19b22be6149837c878f0f1c12d4a8987de444a3b5c5ef08f316a42cd43c787de3c9c7ab8cdb19b205a417281ad06f9062623c818901d205c408f80e30152006400d8057000a001c3b5827901661df43bf87550eae1efc3b6806307860f1c0e88f231e222a240b3818309163d0a544c0431512094c0b08af89513096c0b490e502f62a223b5c47909da062400080e909b205c4084811f01c602a400c808100ae0014003825d04b243943b5805507ba337478885e503a22bf43df83fd08061d543be80b508e211647dd91211fb13376002825904de097418381671ff617940e887bf0eaa1df405a847108b23d847948cdd19be29da89ac1ab06f93fee12c826f04ba0c1c7918cd119a63d0c53bc1ab1ff51dae26c801d0032006c002800703c2010c88c8a770786018c3b587550f7e2ade0e48f1094ef29dc4a88ab7057a44ce0aa84d501bd4466137911902c2115c22c8943098a448e0aa80de88f3062401780e902e2042408f84791a9f0064040800704f202cc3be87550f7e353c8918054a263177c7f45123800a0fec79b8f530bbe07426a7c1e10392401c6be8fc91afe0a2c149820303fa0df223cc189005e000428f80e902e2042408f80e301520064042814f0102015c002800704ba096488b805522363ee47e48d4f07f63fa42ef81d10f7e1d543b5877d00c602d41fe854508e211e47eb91218b5e0ea288dc30704de3d5c66d8cd901b60b9409e837d02ce090c4a35117a2263c520c4c51f01d205c4084811f0152006400d8085029e02040028007009a013c0f0818903921efc3aa876b0efa018c05a80b304f211c42a284d900060fbc88b84ed0806116412e825922323eec00a8fd8a2330c240fe826f1ec2337466f8ffaa22f445c889c25d2226096288bcfb91a9e005423c8fd6a2270c240fe826f1eae336c66c8ffb85ca0df20c4c3dd01c6015c00283ef00063fec791818b0312061412e8a6d21cb054419a813c9ff700142cd85d91e6e3c8c00a8afd0806122c81f4afd80c60f2c3b5889d101520ce2d685ab102b005c001480da1ca1eb2398d0e1104d1bd62d3859a8dd317e42cd4577879e447440582c90eaa09743be8279016515c62f9859a8a970c14895447d8be6443a1aac8850ed909ee2f8910e842b17e41ed41718036006408f85710aee042407180a9010602140a7808100ae00140038171041a085402e854b15fa09ec419847d079e0f242ee83dd0a520f9c02a804f102a206401687690ec622c43ce811506aa0bdc182872b01de1e443aa877d016609e412e86e920b2081c7ea46e985ca1bd437b89fb15b6055409e427b800a178488e83cf05ee202c40787550eb21df445080b5016609ec406912b0ed21ba445887430a9a1cc223ec0190212053c040800510660f3c1e485dd07ba14a41f3804f102e2064016875f0ec621143ce811506aa0bdc07787910eaa1df405a8ffb08eb11f423a857a90670014405880f0eaa1d643be879510652bf626c84ed09e22bf40168ffb803200740028f4310ca0e443fe87590f0202d423884591e712bf600d80190ae205b4054801d01020014003804d009e0f747fd8afd07221fe43aa880b079618362ee860ca1431ccc2d286b89ff707d42798ff92006000c00b849d08b12bf60028f4310cb122c2d38f348a970424002800721420134027854b03ea219244dc5f10b3521961f78f14906703bc05982f705ae2034308c8b30fbd15c6142911a8a970fbc79b44f38be60ba40ef448b8bde166a0b8c5770212047c00c801b010a053c0408005000e226c28f848b06aa05c40ba87af0f621d5c3ac876d0f02018c05a8545078e13cc88c41718036047c898889b0036006408f8171050a09e42bb81090102001400383fd0a96446420184f102ea1ec43ac8781016a11c42b88001005a183402a86110ea7169c1d44571809a013c30681f503f63f747fd8ffd0b5615c2308cfc7040e40e2306c3fb1e79152e00d854b10ca1d4c899454b89160c141aa889b000e00140a780830aee006c00c811f02e2448c2a583c30c1d15c639986b88a97147c0038005029e020c00d801902e2448c142810902ea0ff400c8085029e02043d887590f0202d4238854b222e0004016802f209240cc2d583a88917226c28f8007000a053c04185770036006408f8171224609fc13d8109010a0204895880d022a1da43cc879d10661d7c3b187eb1032444c3a4848b02ea1eac3d787530eae21943b6806322420f1c30891188917006c08f91310e9215e42b8801b0032047c0b88285010a02040028007224244cc3a988650c1a44642458afd0169122e20184ed091544ce3d58174a2430f0c1f1489b829e020c2bb801b0032047c0b880812242226c898c0630eda1d5c3d78174a24309fc0848005000e05d43d687550f2203bc17b880d0ed21f7c16b85db0bc24466850804d009e44840fa81fb07de3fa2850c02d005e3cda44dc01b023e226c17b9118913715dc00d811f223200140a78083003600640b8880d0ed222c43ef827b04fe44ac16b817104fe0a1489786e92142226a897c7430aa21cc288cd11901dd44b63a18730901b1e5c3f4880ca2571d14295835d022a1fac894c8a70f31449e3a4865f224b0d7443a88770fdd448e18081e70f961f3c3af87630fd61e74406c80d22254486890820707e63f22890c3ef2089)) (q (ReplayFast.packedGroup 6 0x1734336829312ba252c15491470a962554342895e821302040a7811f015235248038943129e0d9c1b1835f0212058402a894506fe0c044aa8525022a1e643ce875f0ec621c43e781e703d60b544a6833704e625843ca87430b62172c32f895a878f001c002814f0106006400d8943003a253c1b3836306be0c6c36b894905fa0f1c0e185cd12ba0ab42a58af704da257c33686730e4614dc4aa43c7803225241b3835f02d6078400c820705fa00744a786d701c6053c00283c7070e437423083f9088613bc2898958878f02040849115003200744a786d701c602140a7800506fe013c4a8802f0a5204543ce876310320f9c1f184f112b214b4288855b0e4a144c2ac896112be11a44a986dd0e0a01741e38f3ea28f12ec2928463105e20c43af8761111a1e6c364834f022907e600c8d490036250c36b81090102001400381f92292451c1878307009a253401682d51e2145264a18109222a09c48a641f9803200744a7801b12861b5c0408005000e452c8a3836b03860edc78981f900aa01341fd83ef005a3c6c78a8f110bb613c420182d5223907e60fc830922923c428a3ccc3198e0df4123824f00aa25144ad83f907f63c6c3929146a29744540b582470406452a8a6c6d701c60bbc8a5894d03560b54791514b8dae038c66982ef22930b544a647958bf610dc3ca866b12b6451e300895ea28b17a4315514385ca4506149825c81b702a406d513f8b9a1b5289ec5e90c51401e0549006a2330bf488c4d5d87f6082a230c2fd040e0dfc4aa8525022a1e6c3b0883108c219b433a879512bd356e6ad8d5d06f944ee0aa91230b1a0df289cc11504da1e6c89bc8910fb144861618cca9ff717dc2cd4d4981c6015c0a8813d01c635240748ffaa2370bdc15182bf05860ae45378a7122330c7488bcaf704c9444e2d1859aa0370c3c123837ca00f055406d4ffb86ca015c09f833f0afe15742b39123133201744f04d6182a204f26a7c5e90b3535261b28057027e0cd419f857f0ace448c66ec9bf00ba2632665ca7509ab135406e4afd94e60b0c4a64ab788060e42544c79f06ba1d943f84a87999633341be47958a761c9a3acc97d22662c3a306cd5f1ac20df22bbc5ef0de90f265439133128d06260b88109010200140038189005a01340fa8f211e1e088c27943c781de07240c5c79510da1f0a0c4c18902e2042408f801900ae001c0c583c7079201742bb85d90bca11e47da43c981c602a400c801b0102001c1e4827901661df43aa87910f7e202c07782c904b6183415a81e1061e1d64407c5e503991d667da8d491a960a4c09e8a8906f90f26040800704ba0b2407787950eb21f0c40783c90c1b01541ee83cd0bca17741fd8fce87930b24002800703c22ada1e3c18b031205c4084811f0032020402b8005078e0174306827901661df43aa880b07920f3c1ee8055040e44d2306c00504ba0b2488e9135040e0fec02a43c7815200640408005078e09e4059877d0eaa1e443df880b01de0b2412d82b504e218340f0820703fa44d40e691191e450f1e071801b0102001412e82590592439413780ef0f2a1d643e1880f078e183602a83dd079a179430643c7860e0b240f081fd02c20724536833319a5062e00383c7031600bc57cc0051e292a26120824714d9062e1e3818902e20424040804d009e078408f8019000e0fbc1fd80031f923ee47f78fe90bbe2a240e68cdd0316122a544c7bf0f861d543ac877d0f2a02cc0778a7784f21e06164825c878f05c4084811f01c6015c1e38001005e2a24002820d14ee406c10181fd0f022be2544c0a900320014544816b200e446c12e4a89800a001c10181fd222e353c3c0c2c915fa096a1e3c081000a01341e3804e83132a24276818900ba03a426c81710212047c07180570f0200047fd805d041a00640408005000e3c442f2911304f202cc3be87550f7e202c89b5113a2263c3a7fdc11f021205c4074818900ba2a2400c80811ff609e4059877d0eaa1efc4059120a26f417c1e581e107ba0152890c005224201541ee83fb079644d62f285dd1e79448600281e1040607f482f8f23051644661498cd399a2334c1be505f8bca073a7fdc05701c6047c084817109b203a40c4805d151213b43c08001041a02a400c801b0102001482f805507ba44647918ffb0319446610685e50796202c3aa877d016a11c422c8f29222716a40ca478181020014003804d009e07841ee87811e2242ae2f283cb207342ac0e747818102013c1ee804d0152007400c801b000a081c82f827901661df43c087550eb2202c3fe83cb0bb217942ee83911e46166c2d79038a0bf097412c90e522312a260c4820d01d205c408f8005000e2a24000802f15f2406c7dc876b1fdd406e53b900782d6059c15a82711e4e336c66c8293226929de12e8259060e09bc7938f5719b6336453b818c95f3017400e8019000a001c0f0911704f202cc3be87810eaa1d643df87fd15f23ee47e481cf19bf176423c4af983c2080c10381fd15f2073c2ec85df0722417c80d85af0b352be68038d7d1afe0a2c57c4a89831203a40b88109023e00640408007009a013c0f08a8919ba09e4059877d0eaa1efc1f783fb1f923fa42ef81ce99bb0974184820d07de0fec7dc820b048e16a40c74a8982120204026804f02e200141e3c20303fa2a241f783c715fb) (ReplayFast.packedGroup 6 0xdf2078c0b30152007400c801b010602140a78057000a001c0a884450efa0a8c1b08d61028a15042ae85630ace15a423a80f301e20e7c4b6897f12ee25d44b5874306461b9c4be82bb056a25ec4b3869305e645c6396914da29a0d724bec97f0e8625d414189730dce0c8c4b4869903ce1cb44b388b105821da44bd8843096a0dfc2bd851b12dd0e7e2c0837506e20d840a78057057a0adc162916d13f225f4001817d002e08bc1cf85f303ba193c2e5866b03ee06f24bec14f0a96209c0f38cdc88eb02a402b815106c205142b485630aba15f42a0837506d2053c8c4893712fe25dc4ba87430a3e0a0c08889730f2e1e643b4875f107621142bd8475096a13d44bd86d70db645c44be51898152015c0a88361028a15a42b3855d1ac20a8c04082bd056e4624015837106c204140269121000546260a78a6d090e152c41382fd0652445a3bec77d230f0cec19a825c9f4705840e14af795ee3e8a419c8330d65275e78f816100a1273e08c8594937b1e7c16c87650fc91f7e49e89d7137a26ac3a182f7021e1e5c3cc87690ebe1f7c3f5835d0552274c16c86d70dce1b744e789d50d0214c4391518593c601744cd516da2da275a8c1c3b5083d46061e8804ea2ff0e6c001517d883e45ee2f88650a23710cc1df8399032a070288cc2a522311df622281510152007400c801b010a053c0408057000a35840a2857f0b02160c2ae85630ace15a43be80f101e6096c188837d223625b44bf897712ea25c43a1828300ba25cc4b291798482459288dc31106fa02a402b824f0486446c12e917b22f220cc358517b8b9a0efc36985ab0cad45e6001818105411df6054805702a205142b485630aba160c2be8541088a02cc00c801b010a053c002877d22f224dc4bf897712ea1d0c28f8283022225cc3cb87990ed21d7c41d88450af611d425a84f512f61b5c37386db0d0625ac4be83070e4545e63be80a900ae05440a285831ac2020480d9174a2ef120420189dea2eb00ac02651738b9a0efc369916f8b561ae28b3c98100ba26123bec0a900ae05440a285690ac615742a084450166006400d8085029e00148b789f922ce259c49b897b12ee25d417e877c93f31d0c3a389f88efb147c08784b50ef945a63b3884ea2cf020402b80a91ac205440a2858322ce15748b4516f8152015c0a881450ad2158c2ae85830afa15040a7916f12ce24dc4bf897712ea0bf408787430a3e1e5c3cc82830ed21d7c4b9883b108a11d427a86d70dce1b6c4b5897d061a45c633f8722a2df015c0a881450aba160c6b0808122ce45a28b6c74322d726ac4d181e7137945a60158104a2cf054407d804d048e0c241be444582a202a402b844506c205142bf80dc95131d84447479182221df62bd8799114e2112222c15101b50a0e28c844482132a2408740ed914e1f2a059c0a9003a006400d8083010a053c02b8005000e038c08f810901660d841b483731ac20a0c49a8943057a0adc1628949129625743a381e701da1e443aa877d016a046c28bc5170a6614e44ac8955088b150c222516586fe01420f3c31d03cd44860e9817d045d0a0e1b980a9224104f63a3826d0fae1d7c3f5888d06ba0a0c36240b38212047c0718019200e04f449a815301660d7c08d91638a7214f41c3445f87de107a222c4b1088a15ec22f9161908a457e453882e90971d94425857aa2b30ccc8ac894ca2bb15ec4218769116244b28adc5650689456618d83390682252c4b091578e86079a059c11f0032001c042808301c60424803813d126a054c0598311023614e429e853f0cea25444af894522ab0c0c8a848318736005a3e6c74d0e9e1d444af895d12b6148c181866f0976180423181eb106222443e6467580960e1a059c007000a053c04280830036006400e80e3023e0424803813d129e250c49a89490166455c178836b062a0c644a2895f22a225441bf89550cea05ac0e191551e39455e0a9811b06fa14f429f824712a2257c4a282ff22a145562e6868ea2a712bc26384d3099a255c4ae8955055a19cc2918188a2a3149c30281eb07ce1f4440dc84d1035453e1ae912d229b1fa48a5c8b3116102ce00280070e821d2c3a6874f12c2257c4ae82ff0ce20ab413687d70ebe1fac1ae8323065203b40598791229322743be51478e821d2c3a6874f12c2257c4ae832d08c30bfc156813f8ce2118209ec01901c6042480380a900ae054409e813f067e0d7c2be85670236121a88dc98f00ba27226a4c6950d3227b2662cff909da3fba57bc81500820e1a0f3c2f3054a0d740f3826494df229c3eb4a6d933e01744f34827931601744d7481580061e4c3cac1c1002a0efa3c9c1af076e20522a5c98900ba2692243c93900ba24fa230c26d06ba079e3eb88a70fd506263a38463105e1d7c422888d0af6121c3624109823e038c05480190036020c0a78057000a001c0c486d702120a8c1b083691ac211844a182bd056e25244a582fd22322bf417781c504ca1f6457b8761064a1f344a381e703a62512230c36906c20a8c15f82c30572446c5398a7114de0bbc17e81c504ca1f6457b8761064a1f3453681e703a629aa1e3c4d30da507e6138816a82e303bc41388850f25042600c80a91a92047c00e8007000a053c042801b0312401c4a7894302e2020c0fc831b06be0d8c1e381090372070c66282770b62))) (q (q (ReplayFast.packedGroup 6 0x25544af8747055a19cc14183190312256408d852101ee09ac4a844d79292451c21981530222255c28b893d12ba1d1c26b493d8b9a44fc369866d0d221a9c4c9896112b21d0c2a3832d0506255433f895f12730bfc28e86db126f1cb438b88b11166228a28bc11112ae25244a5893712ba1d1c34b81e7129a145c3c9c30b0866054c08d859501ea15948bf86b5077e1e4c78f4937886617341df839b0732446c0ca824702d606fa2a0c04b12a1135e26b85170b29135e15687470a8215642b2895912c21a4c19684d70eaa25343c8c2f30dce45c23aac15306160cc41be44d7865a0ab43a38247128a0b1e17d914e822310cc0a9855f22c6165206dc15301b5043e22a850c821303c4059801d0032006c041814f000a043c1518109022225b453a8a1f057e0b1c0958ae909ae2c32088c2a3057a0b0c16289a3129e24f43aa89d28213043c1b88361054603c405980a90032006c041814f00ae00140888791128624dc02c812b00b625944b887df02120bdc17e830112d6259c4b182b50582074c4b4822f016216a432689750326131c2af83970956000441947df8e8619344bf479186e6135605484d48223043c15180f1016600640418005000e0af415b82c3058a04443c882c3056e0af41ba8373029e020402b802b22ea013c49c81d302061f7c02d8993127d24e61b8836906c208bc0d68d5c8f23053c23a879100b20c9449a894909ae25723c8c947127226244cd87558256135e17e8747021109fe02e805b128d044616182b7057a0dc41b082a3029e020402b8ef9035a445477d8efd045e084c23a8939131209fc17e9116821f03c405980a9003a006400d8085029e0014087811112da29d450f9123025a12bc26884d7160e2c3429287470f21044608780f1016602a400c801b029e020402b913312860164095812d00b604444b241c786660df2088c007000a02a48998943126e25c408884330056013c0e3836506ce0ccc19c810312d2156429780b10b2a131c4ba41c7a2ea0904015804f0eaa03fa088c0a9197a3be46608cbf02d2059c4c98241061e25dc1be851f06820ccc19c811112fe25ac4b487970dce02c43b489751162131c2af839709561a44396410f81e2007400c808100ae401c0e3810f129e01644c78243005645d400180ff19a70ccc890410f838e03c4669810e99b71fe41c94cd380560b8c07f4a6d8ab216521dac3b50889121e1238486821f043c0e38081000a001c536824722e929b62439174932710cc2ac854b0efa16541e884cd070d121e0b0830f090d19ae2ab8594887b1d4421e866a8f8f090c3e3800302fa06e21dcc55908660d9c1b2852f07a2165420f83b91ac124fe49f89a5137e44644d747df926a252c4a6911912911f663a8866a8eab0f740f08005000e0b241848487222a334c855875506fa0fbc66d475587de33621dac05d00b60f22087d007038e03c405980190106001408783b5066600ac07f43b58056020402b810101fe0cdc1da843322fe15648c0841e876b0ed43a18a6c821f401c0e380f1016602a400c808100ae0014003810f0056090c07f804d06121f1c243410f8056043a2a5c52d0a5e0e1a087c10f0201121e6638cc306f9043e02b8081009e043c135c43722fe1564132c3d1083d043e0a784870a960bf4087879b0ec21f64132826b055a19b48c2874f09a644fa229c34106660ce48b6444592a601644c943b58636053c243854b088a0bf408784d30f3246143af82ad073f1fac1ae43458b2e41e40e641c7a00e03c4059801d0032020c0a78005000e0e7c18d835f06ce071c4a78059131e0d0419983390fbe45b20e3c39f06ce0d94059801d0102015c0028007068a3be40b09115009a015401783dd07f20dfc1fd8f01226a071c1fe877d079615642af880b08a61d5478187f9076a105c77f43b589020e3a0e3c0b3000a02041a280071df2058402a804d005e0dfc88a8efd073e401c078801d0032020c1da81c7104f0ccc40ac33904b9071e0b08cbf06ce0c6c054814f090e459c0e383010662043c41387990ebe09cc3f5913f06ba0aa48c247c78f26000c0be81c0868b0e7c1b1836706ca02cc054808100ae00140038ef9222a05ac77e81e1040e33742198345070e43741fc80430efa15fc40a43458166001478385df06c600741a2820d039a1efc3aa87f90f8e0edc6b0c22903811f1e1fe83911dfd0d1602b8005016613340548433000e3be41b18815000200bc6b08f0101e200741a2833104b50d161fe800506c60d1488d82c9076e417c77f87c721f20e426b0c43306c615941a0833d083e0edc88d4cdd8166001400390071df20e7c1b1816b0152006402b8cdd070e437421b8043076a205266ec00501060064803839f016632fc266844506660ce412a498b816226ba222c36706c60c6c0a784870a960bf408787990ebe1fac1ae82a5055a209c8c285cd0da60a7c0e0439fa00e03c4059801d0032006c0408005000e0e7c22283fd197a3be4660901b222a013402a8efd005e0f741fd8f01226a0f2c40587550f5a09c41be81ab1df625f610981748efb10cc8c1859488eb252c02c898a888b02041cf80a9197a3be466091151dfa1114138837c888b090c0d58efb042611121dacf01098e0ed422a8eff22ee3c0a0e3d16719ba071c222c3c900b6264a1cfccbd1df233040b582470406) (ReplayFast.packedGroup 6 0xc644b1875922a20dfc4b740b5821203c4059801d0032020c0a78081000a001c06d80b5129e0164095898f038e0ed418d4453874205f400b43b982a6046a1dac75113a21d344ea83671982121c015898300a218041fd8ce286370c441218153104e0df2163c4310705071e12181531346114c0e3837d0e821d343a789d508c2274a0e3c30b04b502d60038005010a020c00c801d01e2042406d8153016602a40a7808100ae02d418881c7025604b402d82c7095e15fc2c3858d098e134c26683b504861d541be834106660ce435a88330cd626cc4f789c11a922bdc4f583b9063519ae1a083390d6a27e412180a901621f344dd89b707721a4c18dc31b01ee275a1dac0590152053c02b83b5132e266c4ca80b10e8e11d4141898913310b1e02d812d025602a40a7808100ae0b1c33587410e9a1d3c3e389370f22278c4f289dd096b12ec25a493792721d3c3a586b5126e26cc4f78d4919d124de3a7874b016226ec4c689b6906726c405889e88f8f0d9c4a38cc08cd7090c188815301520df41a08333067219ac4fc87c70f22279c4df89af13c61a5441989dd09762bdc4f085330aae165421b8a1f13b11f1e188815304860df41a080a906660ce433589f90eaa10cc26b87c70f9a26cc4f689ef138227a44f584bb1a922bda3e6c0b113620a0c4da47c78622054c29c811b0056041a335c5cd227e1a0c3e686d30cda1a043c8869113ca279c4df89dd0e8a24da163c12d00b202a40a78057076a145c4cb80b108ea26444ca84b1058e1d043a6874f133a266c25ac66f0a4615ec8b08462858f10cc26b899905061d143a3899d13361a0489f41c7829e020402b82c7038e15fc2c384c709a613344ab895d12aa1d1c141895914da0c6e087802f0f8d071e49c894b0636254c3c88957038e257434b89811296255c4ae86970e8e10cc121831102a60df426b834112b21ad4141898b12a90c6e49c894b04860c6c3a0874b0e9a1d3c3a8896112be25744ad855106520aa434a912d11621da43f4886f06ba197c18185b11f46251218dc9391296090c188815306fa0c6c1a0833312c225342a884b515d2257434a883312aa12ec4a88af712b214cc3354af78e86146437389b98af626e439648338622054c29c898b023600ac4194ae98e86173489f86830da619b434089550d22257c49bc2f90dba148c49b44b58622054c121837d068225843a1831b1272252c4ab86990f9a257435a84b513162554141895912a22bdc536c0f70f8d25462a88743086e254450fc52122b926e68a5884293170c440a98539023600ac1bf89d68f9b090c2e686d3038205fc35c42c7829e020402b83b5058e163426384d3099a255c4ae89550e8e0a0c3e689589313262c07b83d3021d1f360a98992858f10cc28b8957058e26244ae874713222554141895909ae1f344cfc6751289264618881530a72046c015898ba2fe000c0c08016931310cc3a7913f0d06135c340895512b2257c3a28282858f145c4ab894b038e257434b82c713031d2c35a8ce8858f252c28b8957038e257434b874708660c440a984d712b20a0c4aa8539058e046c4a3c487127f00ac8b244d782a62602163c43302a614e42ca879322b5071e21981530e9e44fc8b986830aca04fe1c3853d0b2902d60038005010a020c00c801d01e2042406d814f00ae02d4095812d00b60b1c09f84af0b1a131c26984cd127e1d5449c824302a6135c4d989ed13d20a943a3867303ce04f44e082f1038d135e1218153016226dc4d88747055a135c339828306fa06244da8521077226b23aac9df1272262a09fc2430152251c09f84330eaa1e4449c8153131226cc4f6874703ce2704185833306fa1d2c35a89ef0d2a33a24c4c0b1136e135c4c4874b13761ad44c6c69319d126260a9837d06820ccc4dd89a90d261db44da89818a6629b226bc2ad0e8e0bc418c835d13721fac338875f0fae09b209fc24302a624e44d782a51302135c4f1874703ce26fc185837d0e9a04fc4f2498186820ccc4f39157137d251e05489a50f2224fe4d380b1134224e619c893e8f2310cc2af839709560efc2cf877f8c8a166a3aac43304861d3c2e684d702221b4c1df8341067245ba163c05902a602a40a78057076a262416384af0afe161c2c684c709a613344cb899b132a1d1c1568673050606244cc852113220f261e8877c858f10cc02c812d025602a40a780570792266c3a382ad0a2e265c05884750eaa0b1c3a6899d027f0bfc09f42c782a60b1c2ca47558a6614e44cc828313290b1e15687470ab215944cc899f0d261db44c68755048e0b1c4c0476d855a1d1c3c845178866157c1cb84ab02220efc20f859f0e961d448bd43c980b204b40958153029e015c3a785cd227e0444369866d132e1a44058899308ea2664353899f0e860a0c4ca867f1272267205ac007000a02140418019003a03c408480db029e015c4a483c9041a090c8ac893f129602d426b895c816b04240a980f10032020c0a78005000e1d1c15681e70a2e2534031830b0eda0df43ab874d0efe257c05a82ff0ce212d409e493f848605ec11781c1127b16742b84517855a1d1c0a981e7129a0c2c1be874b0e9a25844af83290d2a0bfc8a6912e89af054c3a785cd06fa070c18a816a879325240a980a9029e015c1da83c909ae12bc2c384c709a613348a9895712ba)) (q (ReplayFast.packedGroup 6 0x205c40c875f0ec621c4455866106a208e411e871b16762bd4336867108c101a61e9874b0ea22e943a68ba9095e2e342ff8c39084e149c3a78ba70e820de41ba83b709ae37242da8af5038216bc0ca83e7090e205c3af884510e215ec034890b047e1972034c74b0b220dec1bc809900d601a418d44d78e961d445d2874d175212bc5c685ff07a6160c1bd837906ea0dbc1b3800f00260e740a2913b1a0e2e8455080ad137512be1bf874b0ea22e9426b8af50cae1d345d4858d06f60dd43478601095e2cea347c74d0e962ea43a78ba7172e19bc1e987551ba5135e26b83d30d1e374c3abc37f0eab1d3c3a686868d1f1d2c3a78ba70e9a2ea4337837f172d121e3a5874f174e16341bd83750986121a335c74d0e962ea4182852b0ea22e94217823f029e1d3c5d3874106f61b24446888f0ebe1d843cc8775108e044c046857b01c6049c02b801d1541135e3a58751174a1d345d4860116761d543a78ba70e8216341bd837506fe2e5c33784bb0a4619ac2d886c9111a1d7c417846301c226ec04f84d68cd71d343a58ba90ea22e943008b3b0b2216341bc8375077e070400a84528caf0f4c3a5874f174e1d445d2874d17520de41ba86570b6216d457a8c6b038618042ff8b3b171a05841bf8b790d1e19c463840418082000a097c0a90e9a1d2c5d487410b060dec1b3852b060a15ec089835d025e038c0a08aa08caf1d5432b866a8eab1d2c3a78ba70b1a0dec1ba86758566121a335c74b0e9e2e9c5cb84bb0e9a2ea43378751174a19ac2ff8b8d0c022cec3a086c9111e1d843ba8049121608fc339c049121619560a786548cd70f4c635465787a61d2c3a88ba50e9a2ea41bf8b8d0bfe31aa32ac42f012115062788dac8a4308fc21786608a2f0bfc38d44d7809628da26ac3050a561b2438d888d096b229c45244af8092242c010848781c226ea23ac049121511861e88b7888a7010c00143d38ea2179c3a6910887a3058413b43c98ece1e3a1dacce90d7a33821b4c6e11a850c6e5ca855315410c4632b85990ca90bee2c6837b06ea0382151c2eb04b90a0e018810684d71d443a685e70c49079e3a6874b0bde1bea0e3c74f0e96169435841898056000a0b1c2f11a6d04fe8658178827b1d343a586f90a0e01b2096c7b521f20e4a088c37906ce0054007822e821f0de41b38011001608ba084c49f075103de0e687c10eae215407b40fb8062000a07bc5e50b2d03c60f0834481bb1d443a685ed0c49036e19a80fb028502d62e486d48167091c0b081b8810b021417c82f5144d021651183031491020e2c1874b22f900761b385830285006e00e80190036020c042814f00ae001400380f10212054c05982a306ea02d406d894312da0164095812d00b625944b887df01ba25cc09f84af0afe161c26384d312ea25ec058828312d225dc15a89670ce6062429083c912dd0376219837502a602a429c84cd0b2a135c2b2855f12ee25fc4ba80b112d20aec15a897b12ce1a4c3b6896b063603d408840db816a0a8c054814f0102015c15e82b7058a036c07b812b025a016c06e89ab1392268c4e980b10e8e27348b5845301ea04444e584bb0ce604f417f89d50a7e043a088c539021d03d607a8002821f0da41dc40dd858a0adc15e82a301520374087811102c620cc4d989a713da12ec339813d05f619d44c34163898e1e42088c2c5056e0af415189a5135e278c4ee84bb0ce604f417d86751309043e23880b1106626bc4d089b7097619cc0c487470a421f344d6804104d5037616282b7057a0dc41b480a9099a043c08887911366269c4f6874703ce03744e04111858a0adc15e837106d226944d789e30e8e079c06e89be821f133429c82c5056e0af41ba837106d2054c05889af134226dc21984d70b2a26d42b289bb0d261db406e89a881ef0b1415b82bd0546053c4a78949129625743a381e715fa03dc4aa84bb0ce604f417d899e81ef015c1b883690102037629c8153023603d40018cd322c9036e15b80b50152015c13f8475088a036c02c80b1131e265c263851681b702d413f8445056e11d416282bd06ea0a8c054814f129e25244ae874703ce2bf406d8955097619cc09e82fb128a03742638957031214842a040dd8866044426b89570506256206dc27f088a10cc15b8475058a0dd40a980570a7213342ca81110aca255c4b086990f2502d60a980a905860ae406d80b515d602c458484cb01b9036e16181530152332a05ac15309a902ce08480f1016602a400e80190036020c042814f0102015c0028007016a036c4a1896d00b204ac096805b12ca25c40b180f70e821d343a7875912f6043c25a8972821f1d444bc8cc706fe059c4b782070bfe338a07bc31102a602a43ef81c712e604fc2bf8587098e25d4058828312d225dc19c837d0482043c07b80030637061c418410f821e0f4c1e88050838f0c4421981530a7213342ca811b0abe00ac4ba80b112d20ce48bc837c82c702a44b381630e821d343a7875908c225ea0b1c96712da10cc3ef816312e604fc257857f098e134c4ba897b05060ab43398977031214844b783d1083e0e643bf413f92e610cc26b813f12ee0a0c4ba416392da13340b1413f8866054c2af813e82c725b42198153015214e42ca855f12ea02c44b48339038e0df41208163127e3be2178c02b00a1071e4b682f1062a) (q (ReplayFast.packedGroup 6 0x1d4461683050a56052c3a085890b060c9c15481130f2e1e7c3b487650f4222b409987170a921b5c2888c2085530c9c3a5874f0ea230ac154874d185a0c1429587410b12160c0738c210a221b5c0368717050e228c3edc8b30fb521d63a6874b0ea230b4182852b06f6007456b80a90e9e30ac3a085890b0634ec65880e7024a308428886d700da1c5c6b988a305321da403487db05520a1a41ec74b0ea20dec00e8ad70e9a30b43a78c2b0b1a16242c1866d0cde19c46048b8108de20f406684590532094c2888bcb00da039468d483d8e961d441bd801d15ae16442c1844f093e308420f80e71802322469584031a4d20ce44a878d909a1e32417c2350cc11eee18281148a2f19c428b47938ea21d2c3c985b30f751e4e3a8874b0f262faa413c37906ea3e8a3cac5b50f2920162bd87891122211a3f5c7630eed1f7e3d081348faf22cc3d047cf81b2195c08a47cd913a220a3e5c02b0039121e243812a84d736846e0847f1ba904ae3a8874d0e9604ac1358c2c8f7716e459547938b6a2c42257c74f0e9a1d2c6178697183509ae3018b5682571d443a5812a84731d443a785d70e9630ac4fb8b2b17d616e40138c68825717fc3028b50817702ec3dd866d047216c4095874f0e962fd43a88bf30e8209ac17d89db09861b24447876110e61e4c257891f0f9308fc217865e8f271d5411c426b825609ac3a5875117e61d345fb87930c022cfc243c48700051f1e05586971a1902ee095826b0e961d445f9874d17ee1e4c3008b3f090e02ec00147bb825609ac3a5875117e61d345fb87930c022cfc1b78379041608e42d8874f17ea1d042c4837b06ea0bec13b89db16fa096c26182b305ce1eec08d809d14a112be2c8837b06f20dd425781b88f7719c417f82690f331b243eb88a7111902ee3a7874b17ea16341ba82b30552276c03480bb22451e4e135812b1aae002467147678ece1dea11cc74f0e962fd43a88bf30f262c4c2da8ce1025635541358239090e000c17d89db0f32340c0678c688f3300446b7819918d11e560108c688f2704ac1bc8375038508e6095826b0e961d3c5fa874d17ee1d445f9837906ea2cfc3008dc90b6a070c589412b825608e40b3438d871a099e8458596847342bc0fa81e10e9e1d2c5fa875117e604ac58985b504d61d345fb823904ce36146e485df0e0a3744245874d0e96166437d87918b2e0b2462e42678e9e1d44095868e84731d3c3a58bf50ea22fcc0958b130b6a1a3c6e5412b82b21d2c3a78bf50e9a2fdc3a88bf30e8204ac5e984bf085616cc11c8b3f02c22df433882ff055a1b24133888c847308e4300830303d6198441e87ca825709ac3a5874f17ea1d345fb875117e616442c6858906f60de41ba836f025619c45be8161167e180463584d501c2046c67189db0056033c02880031a0e1e3e005809889ab16441bd837900aa014c0148098825705643a7874b17ea1d345fb85910b1a0dec1bc83750256247c04c80290f1e2944029852b060a05845be82ad0f22027426a4791829644e23c7c59106f20dec04c805702b209ac3a5874d17ee1d445f987410b1a16241ba836f008a2cfc11c8601060630e463581eb0f921f3c3b487630f4222ac0708ce302361c6c4ed80cf01c615ac683813102722afa095c58906f60dbc040812b02c20154028802b023504ae3a5858d06f60dd45be84d50e9e1d2c5fa82ad0e9a2fdc17f81590b120dec1b784c302560274528811b00561e3c133c75f0fae099a3c7c74f0e962fd41568741111a1b242d8876d000504ae3a7874b17ea130c156874d17ee0bfc3a88bf3085e08fc0a781590e82160c1bd836704da1f5c3af87730f0e1fac04680d506ba015c054812b028a2afa3bfc5f320dd1db62c8858d06f20dd43ca4759802a07023aac7510e9e1a3e2ce85d08ceb1d443a785a3035e1742339c8510b2d19ae2cb90770795195e3cc88a70f0d135e3b1887489ab03844ed44af801a0262243c37906de00b410544618d920ec4449812f90ee2012035c37906ea0702034c74b0ea22e940348b8b08561d3c5d385b30e9a2ea40978b3b0c021d0411c866110e21d7c3e5806b07a6374c3388b7906060dd41b781eb0637056413b412f8e9601ac3a88ba50e9e2e9c0348b8b0b660f4c3a68ba906ea0dbc18d867116f204bc5c685ff1b9209dc3a8874f02c2175a097c74b0e9e2e9c17d89bb056605340348b8b097e1d445d2842b08c2012c0248a37121608fc33987730eea1ddc3af87610ec61e643c487ef109204bc06b44758ece1eea18dc74b05f626ec0358751174a0f4c3a68ba91ba617fc5c6831b08c31d2c17d89bb00d22e2c011847480d71d2c3a88ba50e9e2e9c0348b8b0b6612fc215874d17521d042c6837b06ea19b40358b3b0472180433088730ec2223c33a86c880d701ac3a7874d0ea201a42e786890b46175c1ba80b286371d2c3a88ba50e9e2e9c0348b8b0b6612fc215874105661b244478761063605343ba8a37008a242c11f809086371d2c3a88ba50e9e2e9c0348b8b0b6612fc3a68ba90e82135433585ff121601245c6406b8e961d445d2874d17520f4c3a78ba700d22e2c2d98dc90bfe2e343008b3b0cda12fc2c6837b06ea0124025890b146e19d433540698b22163403483bf0b621d2c3a88ba5095e2e34213874d175217fc293874f174e1d041ba836f07ce) (ReplayFast.packedGroup 6 0xdec2c883790b6611846708023019e24cc3c78d02807b1d2c3a6803d17e200fc3a6874b0e9e30bc2d9837b0b2216341bc837501c231a44fd80231266423c04c403d8e961d343ef8b830e9e30bc01f837b0b1a0dd407089fb0eae13544138b310f2a24cc01e8002897f0dfc3434461885616cc25f84608fbf1d3c3a6825f0d111ad635a84ae8f9f167c2cd47cb8b8a166a3ddc7510e9e16442c1841f0b3a0e6c2e7479f83c635523afc52b0f761e7c38d44af8e9a1d2c257875f18351f1e0a682b30986035441986c88f3f22b43bbc84d0f3d1d7e0578d0c825704ac5308a4b01d6286a095c12b156a039c5e2462d841a0c4222fd1250cc10da601f874f0e962f3c2da8b02825703a40728ad0811305bc6b7403f8e9a1d2c3a88c2d0e9e30ac17d89f7029a130c159803f170204ac316858906f60dbc08d808903110aa60a6852b013a1eea095c7510e960bec4fb812b15ae00fc5c080890b120dec1b78003005200ac3bb809d1982047c63e403f8e961d440958ad7007e02243a78c2b05f627dc15984c30e9a30b42c685890b060dec1b7845f0f421f1c8578003005200ac3af811b14ca14ac1828799013e302415480a9015a02ac60b8069094e113c1298c210dfa2f2c073836885531d2c3a8836f0b120dec044803f0f8e000c015811b14ca00bc336812b15ae0aa4034829904a633c40728bca8f8f02243e380030e961d440958ad70b120dec1b78029005600bc658811b1a76047c53288751a151f1e01f87a108be1d2c3a8812b15ae022417d89f70e9a30b43a78c2b0b1a16241bd836f0cde30242378003211e00ac017811b14ca20f43e580e501ce2f2c6108253089e01a43e38c168f9734cc35e8d3e876b0ed467247a18e9e1d2c2d6829b0d651d7e3a8874b0b220dec1bc8375038602645958021125d117e01f837506de19d413b803f0b4619d42d8874b0e9e1d4461582fb13ee0acc261874d0e8219b436486870b9e22343af8817076e0dfc3a6874b0ea230b405d8527011216442c4837b06f20dbc001908f005a00ac04c845f023601541f385fb04151e660a687ce8f131d3c3a586b28ed31d3c3a684690d0d195e1ae80d70fda08e64488788825704ac11c462d94ca14ac04e87bb0cae0352181c7ed06b904ae1bd80290f9500fe04480030ea21d343a5837b06f20d9c016802900561da4117801d16e62b5c02c892f007e00f405d862d025636241818d708eef046c53247698e9a1d2c3a88c2d0b12160c1b78367005a00a4015802f192201b4177851119722f2c3708c208ec7106c18843038ea21d2c1bc836700ae084c1178b728473000c044c74b0ea202240d3806500ce0c420d3c59106f60de404c41858ea21d2c2c88083062102260d3874b0ea224bc17d89f70b220de41ba823901122fac01183030ec207040be8185010624da3b0c7510e9e43ca181c7510e9e002c006806b1892220c2cf85ce8113069c3cc874b0ea224bc3a78c2b05f627dc15984c3029a1d3461687410b120dec1ba836f0eda16c449c8057001600340448c01084a1ddc5b9806f15ae154c181834b046e2d440598b810ce202743648a651116046c3b480e30fbd0c0e3a5874f0ea230ac17d89f70566130c0a6874106ea0d9c046877506061d8419387628eef1d2c3a7875118560bec4fb82b3098605343a0837506ce08cc046877506061d841928763911e01a436386910541022649c800d00ae069c3b685b10e961d4417d89f7125e1e643a78c2b0566130c0a6874d185a1d04038807315ae2dcc195823306060234044856f0852033c05d813706fe1e8460487690cde222c36443038e961d3c3a88c2b0566130c0a6874d185a1d041ba87750eee1d843b1888f0fde1b241ae867106062e040598b5092731d2c3a882fb13ee24bc0d382390b221db42e280010b060de41ba8367126e107c04183ef02fa08bc02881f5037124de0d3874b0ea20c4448fc7510e960de41b3817d045e1d962f9864e847300043a8874b0e9e160c1bd837906ea0d9c009800f002a05140e08ad70b421d942e78c1722fe02b4600805b1901069e3a58751125e000417d89f7029a2cac010823b0472069c3b08775012202242128057180245fc22f41a7847600843a5874f0ea230ac15984c3029a1d042c8858d0f121edc44780d70152247c1df85b1034e1b1c0b686911105247e00087510e96160c1bd836722fe003c6008c41028a016c56b47998e961d444978799123e10a421680bb17d61d443a5874d185a1d3c615837f181219bc3438ce48f331d2c3a882fb13ee08dc5a887991889247e3a58751125e00043a78c2b05f627dc15984c30e9a30b41bc83751216008c0108beb165624dc0dc879900a2247c337837f1811247e8578ce48f330dd41bc874b0ea200845958937037205640118beb0eda16c43a78c2b0566130c3a68c2d0e82247c0598b810ce21e6413649378ea21d2c2c1837b06ce0034008817d18fa05145b9805915ad247e3a6874b0ea230b42c4837b06ea0dbc18282ff05f229945c08bcb023602cc079800d02fa2b5c63e805916e5242e0a680d9012222963c488910ee9220e3a8874b0b1a160c1ba836709560a8460b80af00d11d963a8874b0b220dec1bc83a1073a300404c8beb125e008c02d8c4088bf1d2c3a8859106f20dec04c892f0b0610942148c0108be02ea154c74d0e96))))) (q (q (q (ReplayFast.packedGroup 6 0x16746c2882f00d642446bd8d9106f20d9c1ba836f0c1a1d443a7858d0b0633dc25582a1050a12244bccb9b12ef2bbc2da8b9c92eb1b7436d910092e72c5c58c85b3160925c63a7874b0f262cba4b7c82f00051f263a7874b0f9225bc34a869316b125be3a5874f0f9201a434b8b6a8273002c09c807e92d70ff41e74961a1f605e249bc59d0b5224dc10689611b7a35a42f1896a92db16cc58e496b92a6421a4b3cddb0ed237124b2cc110dba304a4b0c827126e08342d485a50bca2574164908492bb20bc1ba8367129d254642d8596926f169c41385a50b5216743a8874b06220ff449b8dbd1b72365c2f18951211a2556238847f08b236b24a8cdbd1b72178c6b484d912a2254c377c59710a6215444e88850ff21eb444f839502ee1a6437749539b62067c6324951905e0dd41b382c9129f09744a5d091054124de3a8874b06220ff42d3859d0bca24da4a4c4710729251e6148b290b722fa24a2c5910b1a0efa49fc6e70dc200f249cc1e11b92078c0b38d54926f16442c6909d079624be1ee888f877e0e0a446c5e50cd5220e2ef90ba868b084c1a2482f805a20ba43ac5db210d21ce02d805d151520f627885e1214920ce2cb908b0721209e2cc85910b06209a417c5990b22160c0178029104f201c2d3841e900f1d443a5837906ce0c4432785a9045d1e163a18785116622c439747ed8296027c15780d88fbf008c11b890a8f932d6c85a8b688f8f0a5412e833501891106220825101310c6618c872484cb10c41324795886e14bc2ca465f8e92197a3c7c2350cb91dee34285370e451de63a682c10d021b4207ac06501e91db606482bf01c11d8618287188eaf131c2af84330b291d5600580748d6b052c180811481bf002c0c4403d807a00a4001874b0e9a0dec1ba803d0016163406f89fb001a1d5426a87510e9e0d9c35a82790542167c2e885cf0bae065c1d584710eae1d840968cf3019e31523b0ccf9019e31823abcccd19ae04b609681768d6b1d2c3a6837b06ea00f4005858d01be27ec3aa84d50e9e2ea435a874f0e9616342c184ab0b3e1aca3aac757007a1d343a5875519c2000c00582fb18d2340c06789fa8eab1d543a6874b0e9e30bc01f85910b1a16cc1df8bf08eaf00a401e4755a16200f22d5c22103bd13563a8874f0b424332257c02d000512966588cab0d7a32d21dac2b1035100f63a6874b06f616441bc803d0f1d020e2d59096807b13543a6874b06f616341ba80e113f61d545f88083188a008459883b7007a1d343a5874f185e0de41ba83b50f420702041c74d0e961d545f8837b06ea163407089fb01021354041874f185e00fc25783b7094a1d5a3aac74b0e9a0dec1ba858d01c227ec3a78c2f0ec200fa26ac0830e9a1d2c1bd858306ce13543aa8ada8ecb0fbc017804e89ab1d343a584d50b220de41bd809912661d3c617803f0b1a160c1ba80e113f61d845f883bf0eca008459885c5094a31f466b805900b62ddc60390f5083e1914666877f0cea43623b2c74b0e9a16441bc837b013224cc26a858d007e1d3c617837501c227ec3b08bf1077e1d446208c4500b2016c2528b77180e192c2e84761898610bc11f814f0b66008c04883b10ef61fd440347558312050a26ac083095f0dec2c4836f0f29129601e874d0e960dd41b78a69013e02746058b8306fe09dc0b08054890f065c3aa44279ba6355c1318ce2810700fc3a6874b0e9e30bc0418bf10b660dec2c8858d06f20dd404c8933084e004c06f89fb00461d846344427807e1d343a5874f185e020c5f885b30b22160c2438cab1b3a109c6d8841f0806301a243c0830ec1109e04183e387de0e0a041c7510b2216342c183e30736107c1df859d0106069c3a8874f0b2216341bc837506ce0efc2e8817d037208bc00081f507de01421f1c74b0ea216442c683e300260efc213810f0b3a1d92213c74b0ea20c421f1c74d0e96301c0d389330ea20dec2c6858306ea0d9c06f814513f62b6c02d8c4100420c44598876d0b8a247a020c84d0ef100f63a6874b0e9e30bc01f87410cda00f42d882fb13f60acc26186c9111e22444398041034e1f2449940418e9a1d2c3a78c2f0cda010417d89fb056600f42d8874109861b24447889110e61dd40a6803f00ae046c499806500ce2ddc60382350846197a08dc23f085e0232020c74d0e961d3c617837b06ea163407089fb09860acc336803d0b621d04364814d09aa223c4488847111a229c40b876900820dfc5fb803f084e1d343a5874106f616242c1836f0312046c53485290af60f8c1e0850d184e138c2738d2e80831d343a587410cda00f42d8837b06ea163407089fb0e9e30bc24380a90f8e302c1c3809f008229a2243c4d5007a0edc26a874d0e961d3c617866d06f60dd42c680e113f60acc01e85b10e82130c364888f112221cc01f87510b060d9c3b484a5215e1a1c1bf8bf7084e175c2578ba90542168c2e8817b16ee20bc2fd84868baf1d3c3a5859f0d6113563a78375007a1d441bc85d70b9e168c85781b8807b13541b7858906f600f43cac189023513563a5874d05f627ec3a78c2f007e0dec2c8858d06f213545f8876d077e2cc400787950f1f026449947578f2a2cc201ec74b0e9a00f4000837b0b2216341bc84d517e20efc3ab800f0132013a26ac74b0e9a0bec4fd874f185e0acc336803f0e82) (ReplayFast.packedGroup 6 0x36ac6a68da30a82066c35e8b228563072421185091b3a35bc1588db08847160c2c4850f10c612945ed423d86f6072402b801d0b060de41ba859d03761634251823d05f6032211ec811039208f46b78d031b620a146ce82b18806258211ec74f0eba26644bb81e78b061624287874f12da1a542a08c0e817b0de41ba8367135e16740dd864b041a16342c184a3105e16643a7874d0b12074c0f3825d04f20a844c680bd09b2142c1eb8049047a0ac42118d651b3a36ac6a6879303361a4c08e86e58dba2cb2211c37906ea06ec3a7838b08fe371c6df8d6d1aa6267c0cd85b316310ac61bc8375037614246b789911b7d08f61bc837503761d3c11e842308fe35946ce82b11a99108e1bc837503761d3c6df8d6d1aa60ac63c9819b135908f63a8874f0e9a1d2c5ea8be317ba2f845ef8b091756245c21185b5056208f419182f9029e449a05ec82f042a1b9408380bd00051b961bc837503761d3c4b886e512aa35946ce8dab1a9a1e4c2a0819b0d262c8a372c6e50a1237424b8c37906ea06ec0e489b312aa35946ce8dab1a9a15044b8495592aa26d623f8dc693671b945ea8dab080636f24b6cd77050a3442284c74f0a1243b44b649b195762d9402c8918935f20bc279859903be0b9c0ed85830392015c3a8874b0b220c4420f882f0b32160c2c4850f07b2012c024876490531d3c3c986950d3220a2044c74f0e9626bc3c98089162126be34a869917bd07262d481c8935714245ef85b5161107262d381c88a8326ac2a08d2e935713bc2758d2a934f1d3c3a5803f184a16d459349a58ea21d3401f8c1f0dba2efa252cd431b8e13b46de41c983921294371c74b0b321d3417486fa894b072425285a50dc5262626c844c93031bb440e885492df176c2cb49538ea21d3c3a68c1f13462dfc60e86711b95218e3a6874b17c62f6c36d8be08dcb1d343a586e5127e2ef436d8bba8dc7089c431882f0b32077c17387510e961674188894507fa10543718dab1b36349c6cb84ef0bc242b2371c5830b12143c4a9896f0dc525c60cd8b0a92ab1d3c4aa847f1b7e34bc3c984f10d261ffe4d18be70b6e2c8a371c06b0f821b8c6ba8d6d0ffe346a4a9cddf1b8e350c6de84ed21d5218e4318459105e16643a8874b0b12160c113831103be1054173851090c720bc2c68583212212aa371c3950ff22274405885310c61e4c4a986e30b2d254e43187930b2e1d342f086d912a62c924b2c5e10b2d218e6998db10bc213c41e744a58b4a32642528ca5196a11fc4d38c908dcb1d343a58965177112964d58c91193207243a7874d06f6167465586e505ce00744b8827904a626044d2868902ee12943da87e710c617024b8c37b0b1a26243b682588dcb16746558cb519221d3c372898b131a26044d28971135b1a4c58649ab996a32646488471134d26a6840889e934f1d3c2ce898d195626044d2812d13161e4c34a8b0c934b0ebc62046e5839220bc2cc81df04ba083413c86e502f1268e3a8874f17ca30742dc8b2092bb1d443a7895c933b16d45d847c38f821f0c6d347c18f822672444c20d027d1b963da87e7111232d434f87690949072637281c90b521d2c2cc874d0df60de41b3837506de1834175806c839316942d481c893432e3c34a8bf893331d443a78c150d2a2e6a414d0ed163920463e087c39b36120c67c47c188fe122467f45098ea226620e4c6e50a121d2c2cc874d0df2136437d82c90ea2169c175806d1aea35943e08503082a35b4188847f041a1134414886d0f8607440e485df03c241aa3e0c74b0b321d3437d82eb00da1be426c82c91ad217942cb85e50ea21d2c42c88551082221440887c1079e0744316c3fd0c5914263a585990e9a1b9437c8c9100da1424413499f8f261d443a789470dba04745e385b9175d251e3a8874f0e9a251a4cecdc5090234324cdc75b0729266658d90ed17b91e4e3a7874b007e1e4c4b885b717dd1bbe3a8874f0ddd24e62da85b716c9072e2cc87510e9a36741ca87f9113a1efc0e581e10c4e24e24bdcc55000a2a1a4aecb6f15c616e45b1494f8a0a116249bc48921191d763a7874b007e30642da8b1e8ddf2da457085b516cd1b96377897a8dbf1b7c372803c8ddf16a42d385a50b3a24dc41785990ea21d2c377841506220f6c10684d9129e14144ae80fd0eba35dc6ba8d651ada178c4cbc47f1297215c226475d8b1a160c2518945105e01ac2cc83db09b226643ae8da7129609e4142899719f11d762cc882f07b613644a58279132e1d443a7899b050a33fc23f875d02ea43b45ee85b517bd266e6868dc509021d742268175104a43b444e8cda929720bc1ba83671296263e3a8874f131e2e8c5c385b5171126662c68583094637346ce8dbf08fe1d740bc8279050a340c4cbc00b0199253e41785a90b4a0dd41b7836705de253a4cacdd11a66178c16a907493231d740bc49858bc64212377c5a90b3a166465c8cab1922201c2f183fd130a169c64c85a5196a16a4648859d19561d3c3a6825d059226044c5898d12e2263c34a8b2d0db61bba4c7c7510e9e2bc457985b315d526362d3859d1289262e2d4859d00d5262664c8cb50ea21d3c2c68583190212ac1428489173a2e6c2da85b30259261613c89811307432c0bb4981833e310249bc93712f725ec64a496f801625ba4bfc279027d25ee2d485a70b4a)) (q (ReplayFast.packedGroup 6 0x97412d899f04f2097c0bc87b50f5a1f9c44e885b0f5209943b6c7f7023b04742da86dd161d09962db82648dcb02242cc813d1bbe1d443a6862721ee21d46ea448d8dca2bfa203ca9d00b62422061c0890b3204f406e85a70b3a192c106882f018636746e8840703ba097413c81790f6a1f9c42d8954880f02242cc813d1ba20724106882f0ea21d3416481d30c4e37244a985db10a6215444e88850ff21eb444f817902ea101c2018db107b6136463486ed03321c146aa90af1b95101e3a7874b21660e52061c08906ce03742d385a50b3a192c106882f0b320dd420382e712ba097413c82a102f225143da87a70fce216c24680c3094912363c980890b3204f40e48693091a36ac4b28d96891b1d3c3a68403071636f45d886dd17d9101e2d385a5105e26343b68407091a030c12e448d880e037432580890b3226343d385a70b3a083441787510e9a074c313848d07b6201e22783848fff1af434f448d8112166409e81c9091a09e40bc87b50fce216c3ff840312ca36aa3ffcdbd12de36ca246c0890b12166409e85830a22115c22d879303921d3c12c898f04be1a5424684031b56349c27887fe891b02242cc813d1b7a36cc2ed859710a6214444e88990f5a21f40ba867b214e42bc6da44078392015c06e864b0112166409e898d0f261e9c2a885a50b4e1db4054837b003a0834221882f0e9e16242c184a508b2115434c86930a22116c4c7817907820f5c3da87e71102201c0ee80490fee0e2c21084b3080e12344108877106d201e0e480570b321d443a7874d06f616441bc81d304a6189c34480990fee0e2c6d58da31b421c1433b47f79576016c48c47a78ea2201c3d385b90b6a2f5a3d3c7510e9e2ffc2db8bd88edb1e4c2c6858306ea0d9c25582a102df23d425240dd8b4e03743b6859d0b4a25846e640dd8eda03742d28d7481bb16740b7876d105e1d443a5837506ce169418882a1018603720b7c76d0112096412f8599027a20bc0ed81e10ea21d2c2d283111b9a369c6ef83fd01ba11c41ca89450fee1fe44c78899113a05bc3d3885304cb16640af85971ab2176c8688dd481bb369c1fe80890b3204f46ef81c900ae160c22c826501ba43c46ea83910bb6099a3b6c5a70b3a1db441485910b1a35bc1df842292bb14141ed476d8b3a02242cc813d039220a441781db00ae1d443a6874b0b060c443b6827902f226343da84230fce37444ae885b08e2254c22c82650c491db63a8874b06220dec0e48057105e16640ef82e7003a076c3b68961931a108a414c59d0b4e20a248bc0890b321d343a585030df120a63a8874b062220a448b488790da221a48bc0890b22072402b8583083e0ff448b86e31aee35941ca87f9113a214c4b0896f1ae125862cc90de90530dec0e48057105e16640ef82e7003a022437187510e960c4416481db0e9e1d342c188291ba21db412986891b962574238845909b2099406e8dc912a6176c3828980914321b4450495d8dc637446ce83fd072a1fe444e885312ab07ec4a9476d9b3a1b8c6e883fd06f6163412c81fb12a6214c44e87f9072a11c4244876d1a05254e4b78dc890530dec0e48057105e16640ef82e7003a02243a8874b0622160c414891788e21164132898d070523d634c898e90c729f402c88f49053160c348882f0b1a20a4255898d10c6030e061800290c71e4c0e480570e9e0dec2c88379131e05bc34a8a7d00b2026447a4829931a1292044c5a70b520222408c9a117f5108e3a78422900f1d443a789728f8320446c8475d8ea21d3c4bc411d8e9e267408e46df832e421a0f3cdab136a377a044c5a5011101b61b7836700da0bba044c08903ce07246ba8d9104260de41b38057045e1d3c2ce8dcd131a01ac211c95d12722b942d98ade83cf02243718ddf1aea369c2c6858309461d3c3a6859d1b9a079c3e0898d00d61e4c403820d084609e40bc87b50fce216c3ae899f0b2e1b7c36c811d0b6a2f323aecdcd0dc6377c6e2874f0e9a16242c182e703a6094c2878d3f21ee1a24277875d12a5201e2ce8dcd0dc6377c6e281c900ae20bc2cc87510e9e1d2c1bd85910b12160c0ed81df06220b9c20f850f003a34fc1ec84ef0092268c3ae85b50b6e26c23aecb230b662c2a0f3c0890b3a37342c685830946263403584a4817b0b9c12e4089817a072402b858d0b06128c2cc85890b3a209c40383fd131a022413c806b0eba2044414821302f21eb444e87bf03ce42bc86741e7902216643a8874d03ce189c13585df039a078c6a9847f1a9920a66b2847f1ad920466c0847f1af51d762528509839236746b782b112c112963a78509135502264c6859d06f20d9c0e48057045e1f244c582b1131e20a404442b19b0a084c6b741e78b321d443a6837906de432410540bd817a16642c68583094620bc15881e7084612942a0c1f503b912960e9825302d5108e0e4805706f6163412c825d05ce00743b641e78562192c37180bd0b1a160c251837506ce0a84408859921a220bc12e87510e9a16242c182e703a6143c10a81e716722e6c5cf8b990c0215046ec41e78b061624287874b12da079c2a08c12856320bc2cc80bd03ea076a11ecd65050a33e205ec58d0b06128c41785990e9e1d342c4837906ea26bc106859d0c9606ec05e81dd05d20b9c2878215047a09e4129898d0d120ac44aa8d651b3a) (ReplayFast.packedGroup 6 0x19cc42785ef0dea20a412f8273202a3c9435e845d0cf5215e0f0816a90a700147264841879a20de225882787ba116c1c345bb8d7a19dc2ff85ba820b165c41590a920f61f340d181051f3213b443b83cf08e211fc24183fd1f6e3dbc0098752820b17bc17582a304f221341e0810486a7068c7de882710523ea41a987e290530bac12d482784e6409c795845d0b2e0d4c3f9c82b08911f8e42b88768fbf0e3c3eec3cb08f70eac239c3dd07050d4e238847f090640447c185a700260ea41fe8597064a42a44138fa8864b004c0c441a3834617bc83d85970f9a20ac11888771f560a9617582a3050f09e442642318bde11fc37a901283471b5c0f1835304f241ec2cb907f0ce6422442c87cd215220ac841885d218207340e7911f041a0c940d18877050e11ec11881a102be113415282a31f4d0a961ca8393078616dc30541a1864a0a94179847305b21af430887e9034208d42de42318592083436b87df04621ca434d423190ee1af43618473046111ee1518d1684631b0c0af80090462113427187f288e70bcc16c87e3226e0024134428785463ea20d1c47f08e6120c23d869710821a74238885307fa21f41e783cb02be136c1ef80090346332442587dd050d0d4e0f1907b0b2e41fc3e6882b2106073c164884106a620a23efc5ef0b4e1ed432c84d912d50d4e23f83530d3b002479243538bde11ec239847103c641fc84181cd039e0c7c106885d223e19cc8608597215241ec3e688590dae21f40af80090462068c3f988370d3a1f7c1fe835310220f3a3f9c7f30b6a0be4304487d8592097c12d487789da113243ac403072921b60048f2c90cf1974428c4d7108d2136350844d0e521364380484180123caa3f9d11f0b6a1b043f9860a8fbf11c442983fd10a11d7e21687de8297052c3af4461829644aa222c74708c109fe13f84448f8309943e047ed897a1fb23c7c7490f1d1fd64cc803e8ec31d143b045178e8e145a397c01d123d02d63a780b48e5b1d3c89f46c98e8e1b22363c7470d8d044e0a58112822b052c08a472b8e861cb238ac7430e5d053e3a1872a8117053c04546c58e8e1b12330c7450e2902460a78090811b053c046414d8e92198206cc14d01b103560a680d481a7053406940d7829a035a38bc7450e2d1c6e3a2871a8e271d1438947198e8a1c6232ec7490cb91f4e3fa87d2907f213441f47a5909a1e923c1c8410f05206643b8818906b224441a48039122200a40bc8a7102d1f8645387e0907722cc41d485f90da21fa42ec88510cd216644e885e909f226443e4849913221722cbc8590b2d15ee427857a908f21242bd4845908e15ea421c8450af51fc6421857a86bb1fc41ae47ef8fde0d72431c751003a1d2c3274131829204c2099c149026504d60a48134811f053c0474137829204da3bdc74d0ef50f1e3a783c686331d3418c411b829e046a290c7490a4104260098108830b00740c240db82a2036a059c2bd016502660ab8098828b05440a2414182a2050242dc5e5079903860aa80e08e4f1d3439346d58e9e1b52369c74f0da51b463a786d08d9f1d3c367414382a2050a39fc74b0e7d1c963a687248e471d3439147218e9a1c82284c02d0a1111060ab8440842b00ec10a485584ca35ea3bfc5a90efd214e2f7883690a31fcc1e548378b4e194c1d1865b075616ea3dbc8910f6d20be38186fe8fe70f841ef8cc90efb0d742bd91690fe504160158d471a8a11c423f8483105e3edc7b785a700260ea41d383fd082e0f3c26c810502321df2417c47108fe1f547db48298d42113439484d90f69209e27683ce90430eac1c848118e52136427187010e5e0b2445881cf116607943f4c7e906b91fe61ae87f50fe51f9e0cd89828fab169c20d800f07511ed62f787008f5b17842f185db208904e601881388dcb11fc37247a991661f52243c48702e91dbe0cb89828edb36e423f8dac8b5700cc2d546e589d643a2371c4812119072600e874f0e9616342c181c8811302243a7874b102114262f681fb03b9123684c83ce86f7066c6ad42b190821dba132c01d0ae1072e2448394839341f4359416f82de1e4a08ec4ef0899037654c805b120d00764c5801c818716a40e040898e9e1d2c0448c0500d102263498699172500762d485a701120074061837906ce072402b822f0ea21d2c2ce8311104e35bc6c282b107fa245c6e885e301ba253c238850914ee072a06ecd8500da441c4ca401d8186072402b88270b4e245c00e882f0b32022428283ef07b100762d8837906ce030c0e48057045e0dec2c8836f003a0bbc4a28423023a026406e411d9b2a084c6bb40dd88461d3c4cf80dd0b6616dc43140dd933e1e4c3a7874d023a26c2061c5a90392015c06e859d018635bc2d38d650c96022441785990e9e1d341bd86e3131a35dc3c987a7080635a41eb895d003a09944c786e503ba267c024876d0b6e16cc246476d933e1e4c3a7874d0ed91b963718d77131a16746b785a51aea169c6b285990ea21d3c3a681d304a6189c3448d711ae61c1462a86bd075e2fb2132c1c90b3220bc04480dd0c96030c2d38d650b3a35bc4c687a7080635a41ed85a51aea1e4c34c88070949030e0448599027a072402b80dd0b4a030c6ef85a71b4e16746e6864b041a20bc3a7874d06f626343c987a7080636e41eb895d003a1b940f081d30092))) (q (q (ReplayFast.packedGroup 6 0x100c49b47dd841a0742248c45708aa12444e745bb8e021be418687268b730c4c393449585761b4205cc76b01710e06201813d8fba0e4205cc0b9130215dc1c085bb20f61f3442c90710b2e1d6c83f90830bde04f4245859d1396276c2dc8285092a002c7bc8e11075e067c1c986970b81125664589dd1d5211a422a8457070a0e1c24a849b0f2916e63ad817713c2002c32d819f0b7238424f0cebf033e37922dcc4890b720e4a4eecebf13ba37941d7819f0b81277675f86bd1d81272e7ed89cb050a3dcc00589bb1d75272e0bb819f1c7516ee4c08673109e41ec42c85970eb641fc87083811396122c2ce85ef027a276c2dd859d0bde423c1c1838519163afc1fb853508b611942348595139e3b0439b86bd0df21c0c33b45bb87560e4c84784711d7e115422c845b08d2136476085bb10b5272e4c0907f210641ec83885770702272a4ebc49b08b1272e4dd908f1d7526ee109880114ee05e205cc5970eb615dc1c080b91fb226ec4e58e3f075e26447f849cb87260e4424484031eee002c75e49bb870226042bb80b91fb241fc84183550312423c7cf8ebd0426100c871880101d6018a4c0c38107c11a7e23883928b7316e434f4979833e05da44cce45000a3c7232dc9bb1e310f8671b80051e1d0f7e23383f88703226432d899113ae0e0483f90e1210619cc860885d000e41ec83885970eb60f7c00583e112f217bc4c083dd1c3a1224878839287c3001c70b89cb1ce10f7e0f181cd0426001c4bc8dee8703275c83f908320f61f3442e90e10b2e0e042f7898087030f7c1f083dd0eb61b5c34e89db000e394c6288de70016384c24481cb072610041d583ad070225dc23486bd1cad276e20190e3072a276626c847108b1275e007801313ae168424549d783c6275483f907b210641c40e680070426378c4e58dee93ab001c0048dfc8cb7264432d49d3858a1b4244cc991113104be1d8812f108d226644c81e320fe420c0e6821313a518262f786090df5274e003908f13a300246f049cf89f213f42ca48998aee196c2f7907f10ba420c870898107ba165c3ad8383139e11c41d58898939f17bc83f885d210643844c089cf0786423c34e90e3133d273e1e784d908b1196e05c907f210619cc860907b20e2270400389791d09182638183110cb618224e6c3b70705272e14290c4939343bc33949c1800e39424dfc469070d266e201899a9377001472049b78012001c70049b58202054c4e749b388ba11224d8d083116121f6276887c935f1cc41e740b98ed602e24d6c45b089526ae305860703ca1c5a4d1d10d03992686159877c9303078c4c0499f800e379a4cec213050a05e24ccc285027d26563d2835c8173264405c484d910e2132140c21302f109f6140827d0ef926462ce848a931b099c44f838508b6257244ec267072522661c9869c910b0edc1c24811870a0e0c26285350b290a9626486d083471a747db41a189b220ba05cc5ef0bf604140d081a320f6165c83f8673211241c44159083218225e41528877017222144088279054622740058f6c90232214152907b0f9a41c4844813f02ee1a7c10985b907263dcc0058eba817341fc8418597105641ec3e691490bde1b5c14280b9016e204409f42a588fe120c442889900163aec1528e3a910b003c0098ea91c220a961098287833e421a0d1c1a320f6165c83f87cd1056420c43b8287054a3e82143c1e3039e0b24143825c90231a8434f844d02920cbc159820f0e8620420d1c47f0906068c4428fdb0016078c1a28ed68347003c0098f791d5a38741098199210d06860d1907b20e241fc8418673218217bc2cb882b10b2422436b898d10ee166c2d38189123206824c6d07b20e241fc8418673218225e423f8577211e3aec109880114ee04fa4bcc19b03c643140af81cf04f2097c164825683433e6c6928d210336078c862815f039a06840e741a3834617bc4c6907b0b2e1f344158978923324641c9498d88fe3f6c0f1907f21060734109898ba11e3b5a0d1c5ef0b2e42a483f9083105641ec3e681a312f321dc4bc4981905e13641e64979854a3e840048f04834711c4241875307fa106c1e784ed03463e8475b81e30463084c0e641a38462068a4bbc69f0d361d0c19488810e2925ce1d78392905f073c30782c9105d24661d58919070925c641590a909da20dc42d496f83c225ac0cb816692db055c026496b87ba180c1c183ab0b7d25961ee83870706116c1d585ba92c31af433d495d8fe6165a4aac40321360f2a4a9c383070e0eac4a2c45b0726247e87384489233116c224491785be096a484c3fd0cd5241e21d809891eb10bc89348b3a21a22c616481ce87f30fe41c348a78806072a44fc3ab0725227675888751f35226623f84831ee5224621a824f0fb1221623f84831f2921f61e7873110ed1f8e18b872686a7083432d8652846300240038e0683470c947bc410583460d4c0828fbf046221f43f18faa90fb0a8c414827904e640a442bc6bd108341ec3e6869e820b0d4c082887d0b2e20ac854907b211217bc42088910892165c415887720fe217422d888504e61a3438188570c1d224643b83dd070e166c22d85a7088e3e9c1e187de9083165c41590a908fe15dc7d384ed108122167d6845d1df5220642588ba90fb21f42f78597105641ec3e682a490ff09cc414487d88fe) (ReplayFast.packedGroup 6 0x2544339907f109e4434870867713f209946c649f98bc21d443a583cb10b60ff449f87dd8fba0c424e4c3ab0b6602ec4fc85e107a6430c42f83850ed2116c33b8dd28c5b1d3c3a685b116a6272431649f98dae0f4c3a7874d0b12160c6e0850b09d6308a316c3d30c5a262c6c449c98bc211cc4d6c9c90c1d262e2f0895120fe4434870898b09c918b61bc837503ea27e2272c7510e96073431683ce89670ff4188442b909e19ca05dc3d31b66176c61b85b308561b5c1d5874f0e961d042c4858314361804384870b0e0a17fc4d68db516aa02ec3b490c3070a36b428590d308b6012c6128a6709de13940898449225212cc4214a1b87a636cc2ed85b3075616c42db90c30ce6217c877838508b619dc6da838307ba183c85783d31b660de41ba8d510376078c3bf8d7e935b0f4c6d985db0db61c146da87691b5a430c86989ad070927de0cd8174928f31a40028ce08b6f0eac3a7874d128e16dc2d98b2c934f16242c1844f0a15268e2f289a2890b065c24249a393460f2a1b4c9f706d224fc4d349f98efe06ea4fbc7510e9e1d344fb893f0db62f245e685b5160127de3a689a513ee16d459286dd15f527de3a7874d13df308c36e8bc093db179c2cd476d8eda365a3f2c7e50cb927ae48f83948d371af434d49e98bda07ec01681da93cf12d442149e5a12a1f124f0c4eb089926ae275894a910f221c861498b927e073a4b7c4d50e9e1d2c5ba803f06f20dd42da81c115cd21be01b82ed03bd1e3e17381de8e1b00540dc4235846a1e3c437887910f6452c3fc884b0e1a1c524b2d07b10b2170241fd0ff07951f9626b88b88f9b1b6c85646f38bd600bc1f983d680d7003403546c38d8631a40cd8c548d8706640d28d6e8d8317ac1eb46bf8a5a1442350c0150329182619f81428c0f133426283a28b7b141c22b44e38756174a222cd031a020df2200c4cb01c10c3625a839e84fb084c078427585b213d441f87e483cb0e1c22d867c81ef17bc07b81a18b3a166a09ec50708b103de07b81a1027a138a0d0c13d017217bc2cd85fb0d22068483f85bd210619240e681d103c20b24082816a834309cc234838502d21a2c16283c6827b083405c85ef0b3616a42d3801d0bf61a4483f859720f619cc84190e110ba1d6c83888590f9a213c18685bd0426083c0d081e103ca059c0b581970fbe097c18887290e7209d409e896f0796216c26c854508b211c434d86a10e8e1b0c36086bd13560e4c1ff83af088a181c28e8c6d04f904f64c589650de61bdc09e817708ae0ffc200845b0cf619f43a386bf0e1e09f48478ca6834308342de85fb017217bc2cd907f21c2420c186885d20f641c42d381cf0592182439b87390342065c4b249ab93560af413a8ed92172024c0e049ab82d6091c101908f1db2325c234837d058a1a2a4b2d10702ed068639480b90b36084c83d87cd003a1a440b3816904ea25940d0830f03fa27844d5908f195e3abc1be8189057e0ad40a180c493c339d40028f4a935712244f2496582ce07f40b4830f211e32a4137837c8de7423c77145bd8bf602e42f7859b20fe4384841830d0ce6213c83d88590b2e1d6c2d485a70d221bcc0f0816702d6065c3ef825f062209d44d589650d7a1b7c30085bc8de717ec05c85ef0b3641fc8709083061a21742cb875b0b52169c34881cf059218244d581a112ca11a413a868d0de6115a4b2d0150702423c76541a18ce6213c83d885920fe21748418965034242fa13ac46904ea0e1422b83c70de61a1a4d5d0110702423c76345b9861e09041be419d8b4e0e9207bc0b901ee067407841058e021bec29885b881ef02e4082819d01ee41fc84181cd03c2059c0d7898d9ca225ae0028f2881ef02e42f78105033a17ec07b81e102ce05ac0cb82bd20fe165c83d908321c21d6c42c81d1059215dc4c68381091600742d4830d203a35ac762896b0052216c26c86ff0e020c4c324873900f2024c1be498d8bde11e480749779a5e34b41be40f7833a03da458c6850dfd1b7e35e867881e31b7c0784105820a067427147df887a093c1c187b188721f62271c6df017203c60788166820b264408244df84e2245a082c5fb0ed60412242c25f02d111de83f859721c21d6c1c043ad910e1ec21c5c47f131908462d189e0833b26440c4857709c61b5c83f859721c21d6c4b883810ed606743ef840107fe0e4c1d5838307ba423c83f90e110b641ec3e6885d1dba3ad46518c9f075a137c4bb884b0d7a16cc45689aa833b41fc87085970eb60e0423b848513ce0844107813d07fe0e2c4f4908f0ce6213c83d885920fe438484180b91946327c458825f04e63b7c35e89650b8219e442d819d0e2214743be49e9a11e3b724f3d08f1d8925c67a380051cdd24660f0816689c717ec3b584e30209227e1c19089113d138e1078213211e138a417c47f1231138e83f908321c2217483d90710172165c4b8875b0bde279c1c183dd0796216c26c84e309b620bc0f081e502ce065c0c48eb3190e3adc641847f07260ffc1d6827d02ed279e1d589e303123aca4f2c2850d41278e23f8392861b17bc1fe864707960f3c1ee84d9070e1c0437c82c9061a14dc0e7872703c21a140b549e1835e06424eed14d0e2922c60b5825b03c222c24edc16702d6272e15e81c0887b10f4127824b02cd268e4d188129303379c0028e98926f)) (q (ReplayFast.packedGroup 6 0x3542036c06d09aa36c2036c01d00da02ec01f8015032a06440cb83d31b661dfc6bf85df0ce621242e08109027e1e846dc413f9b5a00fc3a7874d0d7a36d4343845b12ba120c4a24109810636e435e844680db0f4c6d9803f0efe35fc2ef8015003a083411584d51b62166c4b386450ea601b46dc813f1b5a254488681d10b060d9c00e8109028a36f464e84d51b6200fc1e98db30e9e1d34164825d02f6069c1b489a70d0e36d435e87051262300c02d8ad8827f36f410683d31b66177c01f85890b06110c4a8850b221a0744164836902f60972036c7a1007f04fc2eb803f0836218c2ec820d1ad200743b18db900da04244cc8cfc80db04fc2eb803f044e1d646de841b10c617640078753041a35a400e87510e9e16342c485830a16129c84381970ba236c41b480df00d91d8e09f85d7007e106c43185d9041a35a400e874f0e9625fc359413f8bae083401f8d69003a1d443a782651b2e03c46d885d10b9e065c1d581750f661d6c1c9813f19fa043c84745d787a636cc00e87510e9e1d2c2eb82651b2e03c46bf8db10bbe173c1d5831107fa20ca2ebc03f0ea21d2c3b1449f8bee21ba09fc4710912175c6dc403f943e36f464e82651afe35a410983d31b66177c1bc8367045e1d443a58375030a0c4401f8dad010604fc0bc87af2106200416482d504ba34ac19282a0827f020c6dc8279050a1f2424f8cfc807f36f41e98db30bbe00743a8874f0b12160c221850b007e04fc13c87891b721f241cb85cf1b6224e4843403f8ea21d3401f8b710db62db209fc5df027d287e2f7826506f20d9c117801d0ea21d2c3284889803a1d443a585f3111219424e4cbc301ca297a4d4c70513521bb24a2c29919f924be2ef907e92330624177490989e20b54881488f831234da42ec3b900a920fe14c80c48fe700b402847c192ea37623cfca8910891c361bc83750e191db61e9879f1b911a7e6ea81e31ab119e601783d8807b00fc2ff803c8c9f2aac54b80af129912fe36d8ab4884f00ec0ee41e7805e000a0e4c03b03bd03e601783ef07ad03c605d85b10b22163407c81e70392109c25f892f01e109ae201883281e31d2c00e87510c9e17bc188820d0bba0994078837b192a09ac65c437b880620fa078c74b003a1d4432785ef062208342ee82650b6208ac33c826b1aee0de41ba836f06ce03c41bd90868cf30de41ba836f06ce3654306870520fe421c42e819720da246430744bf884e03e40f385dd017616c41fe84bf07ba20fa25fc5910b1a223a213c5b10b221634497885501f2079c2ee801d0ea21d2c213864f0bde27246d5442781f2079c2ee890884d741fc8529083127e07420e4c5b10b2216341df81c901f2079c2ee847304ca363400e87510e9641fc335908321c20ff44fc864f0bde37720f3c1c901f202ec1e98dd304ca36242f2801d0e9e1d2c0f3847104d61ac46ea86bd08aa41ec861845b10b2217c2e0867b032e097c0b4842683cf09941e98d890bca22746d041c987a6079c6d08769039212fc135c3d3003a1d3c3a584710d6209aa25fc3d30ed237043a7874d097e254a0e4c3d303ce1da407c82651b1217941c2845b07a637040e4859704d61fca0f3c0bb03ce2154132874f0e9a1da46c081c90d0e1f044a241e78ed2072407c81e70e9e1d34343845b03c617748578d4d1ab2354c17dc47f12b9079e3b4874d01f2177405d87510e9641fc83d898b2106438484481cd039e139410682c909b20c4437e83fd1b560e3c17d81e681f302ec1328d7f07a636cc2ef80f907fa1a7c6dc874f0e9a0de41b7907b2186216442f88630bde36f43b68db50e0a1af433c85c104be065c0b4820b1aa2078c5a9476d81761a7c1e98db304ca35fc2ef907b2112365c1c987690ed91a7e6cb80bb143e00743a7874b0d3e1ac250fc2651afe0f4c6d985df04cd111e3b48db481f302ec07c438d8d260e3207cc2651afe0f4c6d985df1066365a05dc967088e0eac05d896708e60f4c6ec8dbd0bba0994484801d0ea21d2c07c4789803a1e224fac1f502cd259e00e848a8f4f16c407187a68eb300743a8874b0bde1d6432747dd865e1c523acc01d0ea21d2c1bc8367083617bc11786508c5b0f4c1bc837506de0d9c6ec8d5b03c6365223dc6910e55111e05d8dab075e31e217dc769039103e61d281110621038e00e837906ea1d641d240bb87561b5c05d803f0c5a176c3ee86dd0db61c24385870508f6038c1c282fb01f2430c869845b0ed2259c2388447214a36b24b3c03f003a1d443a7874b181a1a4c358844b12cd0bee36b85890b06142c3b480f9a14a36d2071c03f0ea21d3c2c48583183a2f1c28880f901fa038c5318ad3070a0cbc2aa8113134e1e5c17d8c150fae27d40568132943722ec89647dd817618b42ed83ab07060f7485e86728f9b061420f872e8c5b0f4c6d985e112a2165c88690a904ca362487883dd13f116de36e85e10ea21d2c3e6895107fa44343ee40bb81760eac2db826507a618b46c484730bc227262cb90a912a244344fc462d8b66180438289c90db618b436b83d30e9e16242c1837906de42bc1058b4f0ed2142a4e4c3d30e9e1d2c1bc836f16aa082c857862d931636322dbc0bb0bc216cc36b83ab003a1d3c3a685890b0616dc31689c90c060e1450d850b184613ac4a8907f221a43844fc85711b01286e22d85e10ed2) (q (ReplayFast.packedGroup 6 0x994078860d1b0a00340a4401380ce01941bc837506de0d9c00a860d0026071c1d080708027019c00a800f192216441bc80990b060d9c0098145003a1d443a78375054235d403483a1073a173c0718d6f01761e9c3c9898f0d2a1fda034c067002a0dd41b38013054201941b783790c1a00743a8874f00d21744035839b00e101a600a8375001e1d443a5837903821eec0444067803a1d443a7874b00ce17442e78069001e0e6c044c72f062101a63a8801d0e9e019c2e783ab0ba2065c032826510aa01a40058cf700da36440e3878908e209e4096406d89120a1409640698e9e1d4400e80670ba216442c187cc80cf0194033826501e23612033c16d00ca00fc2c8858d0b060de41ba83670026003c89181450132070403383ab07360e740e382a100da01a46408c41196a067c1428a7115de02b44b4406986ea0d9c0b681c7054201a43ae8073033e31d41428c4880e729e458a805b11e501a61ba836702da0a842c6912307a601a40398d07189234342ee819f0d2e2592039c285016202bc63a819f128501a63a8874f00d22e4457685b5172501a6034874f080e1a4c6c880718be6218a036c37506ce05b40e382a10b0605143a7837906de32ac2228dcd01120a1403480dd0d26101a033c16d00ce071c1d08379001e00743a8874b06ce166c18885f3045d019e1bc837502da07042c8800f0132004c032803f003a0d9c1508067074201b405d87a70f26263c2cd80710be63642038c58306ce05143a782850d2a1fdc640406d87a60de41ba836f06ce36146e484451b9a1774142888880cf0de41ba816d0382003c2c1836700260514032806704ca3612033c37506ce05b415080bb094a05bc4c78d0d18ea02c40cf8a7480cb1d443a5837906ea0d9c0e2806d00ce004c088800f00ca0c443dd83a1106207040e382a100d6084c655816f196901ae6b7816f1ae9019603381c5022201b43a8874b06f20dd403284d51ade07040dc842280cb00fc03281e10bca07343df907100ce0714088806d06f20dd403581c1128e04fc238817502f2071c4b7819f0d3231d2035c03f00ca07842f281cd0f7e41c4243406780da019401f80f100d6002c033820d00e6218c2f781e10bca07343df9071003a1d3c3a5837906ea0dbc1b380711ade11140bc8279050a1acc6e6407183c217940e687bf20e200743a8874f0ba2065c0ba810e80cf01ac00580f100ca078401f801d0ea21d2c0848651062217bc038806702e61fec0be898b1b5505f600e87510e9e05f441085ce82fb00743a7874b06f20dd41b78367088a072c1ca90c71b9905ce1b7806503c200fc2f280010b12420c87081cf09ca0f2c16484d907ba0a0c1dc804e821f262c6bb41098ea21d2c259406b80da0714035406d838a0dbc1bc83d300ca082c0f0803f0b22163400a800d0cea03c46ce83bf1956100c0c2820d08e6268a032c06502120054036810f02cd01b6084801501e20194036801d0ea21d3c3b681498ba2043e0be81848213019403681c5003a1d443a7874b06f20dd41b3822f021211c408781490ba21db40788013038e0a840b9816f03730e6c188417387a61a7a0a4c37906ea06e2084c10f00ca01b40a480f1021105260e2837906ce08bc3a8874b00261c340848311074220c4252413f88460e74377410f838a01941bc8367045e1d443a58375021e059a035c37906ce08bc0c2406580da00fc2f2801d0ea21d3c3a5858d0b060034007800b01e204240b3819700d601942e783ab027e12ac3598279046904fe0e3813f113a0dd41b381c705421fd41e9874d1b4208f43008b9e827f31d40028ce8821300743a8874f06f20dd43b681b90ba10196032800f0ea200743a7800102ce01ac2e7800b08e2071c3e1874b0622019c0b940658016003c23881c70f861d4400e874f0002059c03585cf00ca05ca036c03f0bca000400e87510e9e04240b3819700da0034007800b00d6173c09f820d00de01940e687bf20e2052423881c70f8605ce8b28454829316341ba9123003a1d3c3a5858302921acc2558a81169a2d244c38b3901561a54686414984f205cc0d3413f80da003c2c68751003a1d3c084816700d6173c1d583750016448c078800d032e00fc3a5813f0ca20c442f783fd00e2019c0a486b30d6209e42388235834e04b4630800519ad069e1bc837506de0d9c4bd41498bca16342c1837506ce12ac15081490f86116426c83cf04ba22cc40941498ea21d3c3a6874b0e822a0447c8b4d16962d245a38987167205241978555085e08fc26182b3224e02ac11a870b1a2104fe01f874b166e1d3459a85e507a600743a88651062217bc1fe89a312ea2ccc6ec406d8212059c0e287510e960de41ba806d002a0444087c1c10f760c42084c1c5003a1d443a78109021e01b4646801502221c346a38c4f0ba2084c6aa819f15b9043e00e87510e9e0de41ba800d001e03c40dc85d11aa9042600e87510e9e16341bc837506de0d9c084800d001e002c078912303721744361844518d2258c0678ce08213071400e87510e9e16442c1837906ce01b400a801302221c340a280990ba21b0c53588f115ba01640038c4080db00fc2f281c5003a1d443a7874b06f20dd41b7836701e20614106822f02fa043c0c381cd0ba2111435987bf195636746e69089114d00fe01f806d01e236c46328675000e) (ReplayFast.packedGroup 6 0x13a418c25d04b60cf4410c2b50541207e23f89b28a6714cc1dc43158a660c5216ec2dd04b5134615f84d101c112ee25d866f0d8920464c8873e88db0b0434186d488d711ac236813e8fef0fb41ec44238be6108a3a9c75302c606723fac3a708660ea20b8c5e90e01047608e84ef02e11f361ec843107b51a5e2f4871d0dfd11ce103808307f618a4239862a886f14bc1c284370d2d1f2612d87c3856a097207ac1fb13d214241fd87f301ea014a302c5ed0c0916ee2fa85ba851f0cc40b5828f02d1108e11381de838f10c40e384590846115a3e0c46507091eee2f883da8f5f0b9414b825c8f4f1784275844b103e1bb23d0c5a1076e174a3cac1af0ba51e4e0ab8153009d1e2613981688eff002c03b476d8756065c2ea426384c619f23b4c70513591d8e42d85e520711d760a88155000200ac0638cee8eb308e41814757860a1c5a3a8c58f0b0a16b42d784aa8e9f1b2c2ea474d85be1bea15cc2b903251d2e15e82b50325020e103816a80fb14b42ab808280f701ec000807c8e830ad40b44731847e10bc32f44ad8566130c06b88a5011d12a6256857f09511cbe02c832b026d1cb615b824302f607020a1c2b30d890306060825d21ca0cd40a1849b0e59030619d80c102861cb62ae8458840b133426283a6840708140ff812c83fb07f4101812c8ca70ea432983110bde09aa386c5f1082a0f5a377c48108911b0e21f80988d830fcc10380508d53064c19c82b5002515060168540874316a41d041d383da074a0eac1af0002059c0ea821083a707cc2d181af03a6063c1988169056a04b22ebc1f50bad1a8621a863f03b607b40fb87d88d3f156c37b873e8d3317e419c8331039115962b2833d0e7d1a5e2ab813f098e13141c24695870e0f641c184cd0ab214b4219813e82c7155c0b146758ac618222e1c1f513ea16dc2e1816a8c5b279c38b46058002175e0ee81db02ce05ac2dc83070bad170e18385c28c0717cc0ed45d78666170e121812c8b7305ac15e81668b6f07d44fa82bd02d516ae005859588b2115c26284aa8b2300342d4822b032916360b3830f02d116260d781668b071acc35c856789921b52272c5af0d41111e35e84470b8111162e681c2844300cc110800d0be616a422285aa89ab086c127824b032200040ed44b38be616a432c4163898e058a252c731089911160c881db06620a3e15b830881830cec06081458ac6051206dc5f3044616a42598445066a036c0a281db002206540c8828f061111162f982230b5212cc22281df06761292259c5670ad21962252c0370285109e2fc84268613091c184812c892305440aa883e81bb055c0a8822100e901ce24090e8803f055c490815111d2017c480848701560374054837306ca0a840bd801f00e5121e0ab815102aa277c464805b12ad11ce189861d0ef60e1a223c75b10c1111611185a903be00040ca4423898a101e2af813e87a7169439986b08743194432c889103210e7628183d887370cd42ae80fd02810df6838908907261a5c0bb4315862a0ee21bcc4950d52353a1bac6ab09290dbe26486d286d3128422a42c5858a1cb21b3c52b096a44a4076871902260b540f442ad855a19c4362426b8ac20cf4356873e84cb0fb436042498fb21c942e1848a847b0c4c11ac59b0bde1c920e8c22313d1072e1fd8382838f14bc29a84568373014c02782490131069e33186288027004c2dc4185802620420bec013136905ce009849082df004c4e7416380261e520adc0130ead05260098992827f004c2ca412d80260df2088c4d90429043e4e48ace803b039c52440138026007444d410996be2d8436d8b5c8027259c00940f188ba4352071c555065e26e205dd14b0e2901c65278abd01ca2eca009c01300e233b2044c9ff150603a453f4083889e1432038c013000a31e2032c05b00b2268a01fc48312b900f6089811b0fd61e72009c01309aa0192009c3d3003a00f400985711b11004e01f803d002609943b48d8c80d7067c0ba403f807a01940098083128e02ec01f85e10e0a09946c886bd20f6430c42c885f0b821b7c0cb825f02d20f4c3a7874d06f20dbc1058d4b02b62d4a009c03d007e17840098d8109d601aa009c013095d00f64a3803f007a071426c893f09e202ec2f086d7002641fc83d908321c221640e7807106d2065c2df80890c0627e2044c3d3111d01c60098070807b1b5c00985890b0600f40c48510807b00fc2f0803d214901ae01f80650026007483f859721c220ac1e783fd21ae0ea201ec0130dae071401f8071134a062401e806b0c06262a035c03f07a60224035403d87a61d2c01e8bc501130b5469b407186de0d9c48c406b8bc241fc2db881d0dd901a640e9083039e1814376406785aa0742032c06700ca05b413287510e9616442c1837906ce107c117831080cb16442c18065083e019e009908e80cb0194078894680cb069c3a8801d0e9e173c1d58265007e1d2c33a831110c617bc106822b0bb2019442a826b192901962c88379013209941b783d3041600fc033862d00ca078c6d08cad08060dec48483dd02c50196009803f00ca24240c48d1480cf09941b7837907a6082c01f806900ce31042018c6080d30f4c3a8874d0e96268c5a08b45168617fc3e04067807e001c032cd4d08063232009c01d0ea21d3c1bc837506de0d9c03280670026)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5fc51080210b6a1b2444982198fd602420bfc37306da0ddc0b0820b037600b40bf81de842f054c0ab88e1085e08fc26182b30e8e19b40a88a13028e1fe43f4835d112e21ec3eb87a900821b240a185b30b6a293432e854f0432085c02c805b145a193452a421782a6085c3638a2c8a9f054c0a88a130b1e164c2a9854f14aa296436cc397077d08662ef821912a11b1e324859a8433054c0ab88e1047e054450990fd043228b43268a5500b6046a10cc72f00b2424c10c46c582a6022c52f858b06da1ed4392464f8b160db44c88724829f16141b286f10f9e2042045c15102a6284c190879f05f2022c52e82b30986053c25dc703015d053e3a2815302ae23840a88a13010e16140a3859306ee0d946eb814f0e7e04ac2aa84bb0b621f6452d823f13b912ee0a88153142615543a2815711c2051c25d8a5b047e10bc3fc877d112e1c3c36444bb82a2054c50985550e8a055c47081470e2a22dc45d88bd15121fe436482330e1e28b4425863f084a29520a7c74502a6055c470808702a2051c34884bb0b621b1c445889722961fe4119823f145a296c31e814f025512ee34880871bae1d140a9815711c205440a3859306ee1f646e78a5b047e16cc2ff87f9149a01c444b84bb06fe295a1a6c25d0d5a1162045c2f90e8a1c0c0a8815314260c840ab88e10f3e021c2c78373028e164c1bb808b0dfa04ac1a687d90da61b5452d86910cda08fc0a788b5117a12d43fc87170556148c518848f8d06295a1a6c08702a6055c4708c770046008452685cd14410a260108c7681171c0c2c2836501161cfc057c5ef0dfd022e0a8815314261e7c04381550d4e1a9451a80c901561ccc68740878b0a05440a9836502aa1b5c045873f0b4a0a2435386a50192021c1a682d50f3e02bc0728a59146a02c424740af82a205540648a9b159202bc247c57119e90d360a881550192162c1b686d70e4a055c0a381530b260ddc55689111786290c4e18bb9170a1d142958305016212dc2a782a7064e34143828d090d961f645df823f085e1df2043c6d70b0a0d9439f86910b160db43928151028e055427084ef09d20d34258801d0e8a021c07387090c9e2aac25b8845106a123a043c74502a205540648157028e054c50388d71466290405582a7064e12dc2478d051072444438583c90fd21fc404380d6869b05440a986c48513022c2c5836d0dae1c940a8815305120d34362c0eb01d21b8450c434d8dae16141b2873f0d22055c0a98891069a1b1438480e711ae10bc2128a450c7628f2362c4b109860acc2c5836d0dae1c9400e874509d213840ab814702a6164c1bb86d9109616c444a87d90d8a1c1c3be888f01ce235c11f8a44911f055c0a888e5047e2aba1a6c58b06da1b5c392801d096216141b2873f0d22223c1a6489182a2054c55880e7148d00760a881530039223e0ab81530e12039c19588d7145610bc31e8a448e13055c0a888e5085e1094557863b154d12c60a8815302aa24ec073894c869b0d2c1a4834d09d213840a8814702a6164c1bb84c30db2212c2d8889510f21f6436287050cba2abc0738a4485131b5c2c2836501161cfc348858b06da1c940ab8151028e164c1bb815505121f644478709155a24445e189c317822efc3a283050566130c11f842f09621d9c3fc812502351c260ab8151028e0b34169879f01ca2b3456788eb0e122b2a447c157028e054c0aa8a4314be2974470894114b60b3416987098e8a0acc261823f085e1fe4258c89710f61b14382865c85131b5c2c2836501161cfc348858b06da1c940a881530b6212c416682d30e120a243edca5d01ca2b32144c79f0d22055c0a381530e8e0acc26186c71116224c44b87db09ae1fe444786d9112203942a9854f0246238452a8a59051208cc32686ad145122460ab815111d61cc41198acb0c7a2a2a447c15702a2223c07288eb0e621094565863b1581223e0ab815311c21cc42128a5b0c762952384c2d50b160db436b872502a2054c4448a5f0e12361c2f987ce911303942958ace8f3f05440a9815512b203944a046d98e8e0acc261879f0d8d12c60ab8151028e054c0aa8aad12222f0c52189c317821d1429582b309861b1c449889509ae1cc45df863b176a154c212884a8117162c1b686d70e4a055c0a8814702a6164c1bb815502561d0c4308855155a24445e18a431386155429584b1047e08ec1198bbf15f604243ec85c90b9618fc5e08bad176a130c011842d00b6211c3f5808a8963054c521858b06da1b5c3928bc30a560c140a88aad0aaa0cbc0aa89c302ae24443a181470b260ddc258835d0ff222f444b912d0d2222245df87d90b621b645e085c7175a10b4260877c8db3054c521858b06da1b5c3928bc30a561b640a88aad0aaa05544e1815712221d0c0a3869309862ee442586c9085a10943828bad071a2ed41cb8d9e9113051c3fc887b02aa270c0ab89110b1e0dcc21787310efa16c426186d3178112c60a88aad0aaa0cbc0aa89c302ae24443a1858f06e6051c15782a705660aac57d8b8517822dec4378bbf085e2224369846d0d221aac5db912d177212c444048898b62173432f8bad10f21304425486f8b260ddc2e487d890c7023c3f587ee826f02ac1538995026d21860a881530dce1b74087485582a2054c36d801d803a2aca41fc15702a60db41bb820b005a) (ReplayFast.packedGroup 6 0x1ed4392801d0a3a212c26188910daa19b445a84b51176051c0a9851d0e2e212c17f84bd145e1a0c51f428982a2054c16b812b0e86038c0ab808b01ce235c2a484b1010e164c1bb87d90b62193c38a801d0dfa22dc45d88bd0a3a375c54484dd112221bc1448a1c89bb055c0a988d7028e0acc26186c910961c4421287f9147a08cc31f8a2a85af055c0a9808b01ce235c04381510b260ddc16b8a450fb218f431d8a2b00f601644c88cb685af054c04580e70962021c2c7858506e605441b281550e16137444885510d4a28cc06480ab1a1e1ccc16b44dd82ae054c07388d714560164217823f0e9215242588147098613742bd87670032023a26ec15302ae05441b6858b0a3a146426e8a49147e1c9439386f10b36191c03d846919411c2e32186c681c7055c0a9808b01ce235c258815106960cbc092812106560c9c0958a2b146618f42a88a45112210bc059c0190959022e0a8815301162ab40598bbf01c61956197832b025618f45ae40e382a6022c5218151155a164c1bb80b3177e1f6432789c9060a14ac0aa89c301c62f0426182b30caa055c4888087028e1c2c09585550e2a22ec45e884b0ff21094119872f976a18fc5ae470b82ae24440a88aad028e18f431d8b5d176a08cc2a984250ef918b62aa87dc8167055404589c301c62f0426182b30caa054c5218157122205445568373028e0db42c58377047e10bc0bf89c90e4a18b42ff82fd0602042c5bd8b3d1216008457d81610166070c10585a31ff518b60aa89c302ae24440a88aad02a60cbc092812106560c9c09584ad16ba2e140a780210e5a2bea2ffc5ff085e08fc3be835d021a01043c6811b023e03522ffc23f0bfd05fe11f82b3060a05fc2ffc129024e0d74020811a82ff0c14295842f047e130c159877d0af604943b3811a81c7195404581551386054c52181571222054455680870b1e0dcc0a3836d0b1617fc0bf82af054e0aac57d8b8516f621bc2a88bbf025610bc2aa862d0e4e1b4416289c90d222eb429584c101c518b60aa89c302a6290c0a88aad028e19b43418681176e272429284bd0c5919560458151155a021c0a987490e861d1461e8bbf0256272437886350b3505fe04587590bfe05fc0aa89c302a6290c0ab891102a22ab4043858f06e6051c1ae839f00821e3438784b5175a1cbc57d80210fda2edc38586d50b8e19545df472f81161d642ff817f02ae2444043886f0e5e10bc5df475982a22ab40a9832f064e04ac2a88b848bff054c0458a4302a22ab41b6858b05fa0c145bd85ff13911cbe0aa89c302a6290c0ab891102a22ab42c7814706ba0e7c3c684b50e1e2eb4162870b176e149425e809f0efa048c06a470f808209b2385c66d0cfe2724295871682ff055c488823b047e2bec4378bbe8117021c0ab8151028e054c3cf808b01ca0bdc475817f0ada15e42b984bd096e13042618ac715922ae456682170d4a04ac30886a70ff208ec11f8a7b088a2b2a353c58f02a20abc1558a7b15261a0c16246118b1e0dcc0a888bd115e1cac34886d10cda19fc30846a58b1e16141b983650d4a0b5a10bc15102a60c741918a9b0aa204aa0bfc151011603940ab88eb05ee1e7c0438373028e054c1b6817f14f6008411d82af042e04ac3538acb0e9210bc385831d1536154456685b51216024404e877515262a243db86c9076a19b418d470b855e08ec010835d0d8b010404846a782ae054447581470c7618f4560807b15161094439831f1862218a10bc79f055e055c0a880e511d608ec01082f7028e1d0c19187f906ba22f402080910ade1c520bfc151011603940ab88eb0f3e021c0a3815306da162c10b817f06920a9c15982ab15362b34549886f159610bc2a8812b0bfa1a443558ac90a9a1cac45d884b111217fe34087268bfb0544072815711d60bdc2c783730ef21b4c24a8889159e16c433687171156135c39845518b1e16141b983650d4e0b5e40886d282ff022c0728151010e054c0bf831f06460b3c545812b0c7a2b2c16b8acf0c9a190c2a8858506ca1bfc39f45518e66375c6c985fd0bfe08548528dba85af0db42c587250de21b1a0bfc08b01ca085c0ab815111d6021c0a3815306da162c0bf8233047e2a2c5658633088a18fc31e8ab9158204ac380842d0aa21c9438a8889110105fe04580e5042e055c0a888eb05ee1e7c043858f028e1fe41ae88af008209b455c817f15260b5c56682c50cda1a0444486118e2e2b3a16bc08b01ca05440bf8a930f3e055c4758147042e0bdc181823906ba01041368ab9088a2b2c3f486110ff222bc1b6858b05ae1c9c342854f158d05fe0a3808b01ca085c17b830304721e7c04e817f01b1153e04f801901b10b5e04582f701ca021c0a8815306da0ddc4448acf0ec21c5c3388601152602240b0820b038a0b5a222c59306ee172c3ec426d804610b4048421782a21d243a38acb10de2b320bfc08b02a203943cf8157003223aa045c79f06e6055c0a8814702a60db42c5837714262384190808b14be1c9c336817f0d0219fc5188a5705e60aac05284bd1866085c510886f14b608fc1818239226e0364136802302b211145264217804208ec3ac80d882ff162c1b681530116297c39287270cda0544509832102ae23843cf859306ee297415984c30c9e1f6452d823f085e1b14378821705ea0bcc5128a310b36)) (q (ReplayFast.packedGroup 6 0x407b4235815e022a10ac7b5011506ee0dd86e10dba2b420ddc4bf1559022e0a881530206021c6a0808b037608545568a850db61c2c55a421582a21b8436e8a8b0e162b420ddc15102a6040c0438d410116055c0dd86e10dba23ac56880e3072e2b020ddc15102a6040c0438d410116055c55688e50db6038c2308ab4829f19042cd408b82a2054c08180871a82162c1b68725029e022c61a858506e60ddc1b28acf1566147c37382f715b61cfc0dd8235063e0c741688a8f153e347432686ad08b208544bb84eb1a5108d60a8815711de08fc0a3835d0eee044a0ddc15502a2257c15382b3153e154456c40e3841a055c0a883fd01c5053e043815102a6040c0ab836d0b16053c3928d41037609245678ab311de1b9c56d863d0c7608d40718a8e84930ddc2c981510b160db40a78725010e054c0818d4103761f642c2836505122ab436d824915690a262c2815106ca1b8436e8ad104931cfc31787ce83772abc56586e115a9053e3da81bb0116021c0a881530206162c0aa84bb046a256c5618ad50c8e053a11ec09f197908d60a8859306ee1f6431d864f158906ee045808702a2054c08184bb0f6a164c1bb81bb13221f620ddc3fd02ae054447681bb151a038e03d80e28377162c0a88ad502aa256c324814f847a2a54059c09d1979022e0a9815702a2233c043810306da162c0458a190e4a1ed405986490c8e280403d8a0d01c7017464240b38b160db411a408b82a2054c5098a070206021c38186e1015e3502043c58f06e6055c0a8814702a60db42c58155010e022c07180eb01d224d4467814f142a1d2411f842f049202cc09587b506461c9438a8a19116a22e48a5851d05f212d426b87f10e2e197c261866d0b621b5450b40b38492054c04580e301d6055c0a880e9119e053c50a842f0e92051c1b6858b051202cc0dd873110f2212c28e8a190e4a1bc42cd41bb8116038c07580e9051209240a9815702a2233c0a78a15085e08fc3a48155126a021c2c78373028e0db42c583770b620c6c34887330e4a375c50c851d05f2180442188451096022425a8a890e2e19b436a8a17056616d4156835d13fa280c18e8161140a0a6c0dd431b816616141b2848b0e7d0b5e10c88468167054c0ab8151119e10bc11f8155126a163c1b9859d0b4e16a42d286490c8e1b4c500807b141a285c02e8cb3192e32a464785b30b6a01b4059428982a605440aa8935096e130c50886a5142d09260a9808b01c603a407581510a8a28342a3812b0b16191c12482f905e6286411e8a028493038c04580eb01d205440a9854702561514506864d14020c7c0aa89350a8628443528a170566055c467814f142a10bc11f858f028e164c89385b10b661b64504414f8116038c07480eb02a2054c0a785470a8a04ac31d8a0c829f022c07180eb01d209240a7815102a6164c1bb87d90c9e286417c851d0e8a16c40ab88cf02aa24d404381471096211445687b910061c5c1448a0900460ec2144c66d02a2054c2c983770fb2193c50c85b102ae233c0aa893506e60db416b8445142e27f4338802104760ed418d8a02849305440aa8153126a13042618a0905ae285a0a7c0e302a2022c07580e902a6164c1bb87d90c9e286417c874502ae233c0aa8935010e051c2b78425085a2834504863b0c7e0b5c0958a01142e0c8c11982b313b9038e045808702ae05440a3815306da164c2c583770962038c50388e5029e0a2444882b309ba15bc2178425085a2abc5538aa30c7618fc124812b150a00741968233060a277226ec08b09620a2444884c3029e05440a980e3140e147c0ab88e5010e051c26e812b0a8e212c2bd88bb0ece1b2438a834b04da153c5518021088a29ca364c08b09620a2444884c3028e05440a980e3140e147c0a784dd0256151c36444dd829e022c25882891122130c0a8815301c6281c28f814709ba15ec3b3815711ca1bf455387110c7a2a14119805d01191c460a880e3029e022c25882891122130c0a98a070a3e051c26e86c98af6055c36488e48dfb053c04584b105122244261815102a6038c503851f028e13742bd815711ca18ec364c88f0032153e3b3809089bb022c0a880e30a8a118655383978c820ca6323859a85ff05441cb8411154616cc6d74289829e0544071808b02a6137417f82890a86151c55586a50255053e0a880e3010e054c2c983770e921d0c3a28c3d155e04ac559814f0fb10bfe0a880e302a6281c04584b10b1e0dcc25e84b709822aa45558aa30d4a04ac16b888f0a9e1b4c36a846d0d5619fc5488a97003a0bfc04e82ab065211822a7c2d7111e054455784dd02ae23942d885cd14e60084048804110f2197a16bc59306ee0b5a26ec15102ae23942c98377085e10b45578aa305af171c3ec4289811605440a980e3140e147c0ab88e50962051c2c983771096210c2bd88ad22521d9c1e48289155e1f6443785c714e62a8c11d826c8513022c0a8815301c6281c28f815711ca12c4043836d0b1608fc144866d0e4e00743b0860101120b5c1548a9085af05440ab88e506e60db4048802104ee0584539428982a2055c4728153140e0db42c5875715661c9c33f868115522a44155854e81c7055c0a9808b01ce235c1448a45085e08fc0a882d702561d0c07185490962021c2c78373028e0db42c58715117222ec26b865f0b62) (ReplayFast.packedGroup 6 0x5440a38155156a271c5e88bcf0a92016419581350e0e0c6e1598994821305440a981031a72163c1b987290dce151c36d810915660cb402c81350f4a22ec89686910da20c6a16cc1090dc22dda156c36d0b161c2c02f872305b205440a981031a82010c22886e70dba00942c783730bce0ab461181a10da90ab61b6858b0e16017c39182d902a2054c0818d410086114437381550dba27c416582d1186a00942fd814705660ab460f823f085e449413a42ad82a20db42c5870b00be1c8c16c81530206350402184510dce1b745678d39004a18fc3318bfd1a62016c35e82ad1a79114616582d102a2054c0818d39004a163c1b9814702aa111469e86d108a21b844f98c250d7a0acc6988663184208fc47a445182a2054c0818d3d186a00940a38155184e27ec5348adb185e147c2a486bd098634c42fd866301ee30b2222c025076b179c88743978bce068216cc15102a6040c16c8d40865310543dd431b82a2054c0818c35004a17ec0a38155178629244e28bcd0a3e1af42618d3101ee198c5e442d9841a2612156c69102a2054c0818d4106da162c02f872305b20b4436e82ad159d0b660a88691155a0cbc156c555026a1e9450d4275847e197211ec4d70cb904ce0a88aad00b601645da864b16b904c6309859a823718dc2cd41138c72166a07bc23f085e219a071c4c31341017e0a881530206017c12d40d184ba166c22c82990ea102ce2f580b1805e1fda045c15300a9010e021825a810f17ac3fb404386da162c0a88153020635040ab804301621c8c02fc2730559010e0a88153020635040ab836d02aa23844658911125a1b7449580430ef608f4493404382aa055c465815311c2054408180b3120900f612d877b08ad00960a881530206055c1b6858b010e34d418d8d1d004a00f40f18d13011605440a98103010e00f40f081571a6a0c6c68e804d005e34a400080d0807b0c6c1b68377007a082c02180e300bd010e02183dd06da0ddc043815102a6040c69a8793005e34a41c380250b0a0dcc0ab858b06ca0f0c07b86d709d61c944bb80b108d21cfc69c85a50e0a166c320892481ef021c0a8815302063504071c31b010e05440a98103008634d41ee8793005e34a40008d1d01a3177c3da873301ee34f2021c025010e05440a9810302ae010c486891b072e23640688d4080870c6c1b68377007a082c012808702a2054c08181570b16010c045c7251a82017c04580b181621b8436d89148163244c37389328117017c043815102a6040c6a0858b06da1c942c283650e7e1694012808702a2054c0818d350b1e055c2c58155011634e438288e3119a0d3465e846f013e24a2045c37306da0ddc1b2859b0be234a4275897708d21a1c352845080bf021c0a88153020635042c5836d0e4a009469a8157122224ac36e8705125a34e413990db0aa21a22021c03d00861ed402f80658bea0f6c2fa832880bf01943da802502ae00f4021831b02a2054c08180871a6a34742ef808b0b0a164c694885b102644340e6820d0e6634f40588c8500be08c44918d19083e005407b40b18e6605440ab80750eaa00344184065807a0c6c1b68377041600940a881530206021c68e808b00ca055c0a988d70dae34d42ef81cf0f7a43bc05883050c1d02c60ab815311ae147c0aa88c50a92163c2c581130f2e20ec27a8443197a027404f8903121e09cc237406581161b5c012808702a6055c0aa832100ca02c445f4065810e05440a9810302ae01943b28d2880cb0c6c1b68377007a082c012808702a2054c081837302ae162c1b280d101c6019428e851909b6238c46e897708d21c9a071c15702a60db42c582f905e6238c46a82730e4d0196068808b0642152436b808704ea022c19086d7010e110c03287a30fc20b62032c025010e054c045858f0b0a055c09980a9015a019446f40d181160c8436b80870163147c17b89bd022500f6012808702a2054c081808b0b1e16140ab8155118223dc47d88d10642152401e851f05ee044c36b87970fae20ec09984f5015202b422188f900cb1ed439984a6807b055c1b6858b0e4a350437088fc804b021c0a8815302060c6c045802507ba34d468e85df02ae054c02a81e1009e00a46428059039a420c497402582a2054c08180871a6a0c6c68e85df0116055c01281e1009a00a40178c851a52016c3354025810e05440a98103063634740458d35076a34a40328c850052312c68e8065190a177c0ab8151007a216c4058813211241c488681cd041a038c03a8755001e00346778d231a320e441ca8025016205da01ecd1d0bbe03440328c350a92183c305851d00790346434886b215244341e580e3039900f60a3815302aa10bc08d87710fd61f5c4238131026a03441a38321007a24ea1dac15302ae1d921cbc15706da162c36b86e10e4a247218dc15302ae05440818087222a0ab668980091979092625283cc846b13ac85242158bb61da2045c08b042a08d412486f10b36191c144c02f0f7509260a881530206021c0458215046a092468e82ad0de20a240f086c703b10ab60ab815307ba015488a883e851305440a98103010e08d469a8d290bba1c0c4d642499a6a34a43998d3d0512177415683dd04921e4a156c5771a461bc42cd815702a216a432486471a3201ec64284030426268a144c5dd02ae054c0f0804d0493))) (q (q (ReplayFast.packedGroup 6 0x22c08d8bb48117051c0218151155a055c4888155138604340818747098603540858153004a02c434b84a502560cbc2ff8bbf0aaa022c2fd842500b6045411b8b3d0c3e043c295884b115a1c6a08ac7ef0fd60232058c1551386043408184c30e8e03540858157122205445568043004a051c1b6858b022a2efc0bf823f085e17fc5e1812502420cac1938723095a2d7405885e90042008c57d8bad0f961cb208ac151155a010c0a98655021a040c3a380d50116042c0ab80250bf6051c0a981150ff208f445780550c3a043c295871a822b05544e1810d0206130c3a3808b0216055c4888151155a010c01285fb028e054c11b8233167a2d7408a86210c7a043c5d9812b0a561c6c214855513cd043606a808b0216055c48881551386010c01285fb0b1e0dcc0a38759021a30ec36a85b108be2efc05a8afb004231ba086c0430eb20354045810b02ae24440aa89c302a22ab401285fb028e054c34b84a502561d0c0868bbf047e17fc3fc8573097a22bc5db871b0cfe2f0a086c42300490356045810b02aa270c01285fb06b20acc155810316f603543408683021e2edc04f814a81ab05544e182b302060a9c05882af15f60d5c012858f06e60db42c580b506f22efc3918133021d022e0aa89c3004a163c1b6858b0cda022c5e1872301aa0a9c15980b106f2040a06ac02506da162c336808b17861c8c2f4815712220aa459e8237021605544e18151155a010c2fd858f06e6051c06a810d013e02745db8b7b08de09dc15681590206166c38081eb0e8e130c076839f0c9218d4094832b01ee2db206ac15712220aa459e8237021605544e18043028e03542bc857309861ad408187770eb20d7206ac15712220aa459e81551386010c0a881530ebe2eb406a85290a4a01c41bf8bb681ab055c488815513860aa459e875f175a08dc336810b02a22ab4021858f028e1ad43cc879b0eee008411c8afb01aa0b1409081030e8e0d72045c2fd020619bc5db867116f605544e1808b02ae24441548b3d046e19b408580250bf60dcc1b6827702b20dfc0f58bad0e1e1f4217ec66d02ae24441548b3d046e04cc5df8745021605544e180430b1e0dcc0a386d50eb202d42e38afb175a0abc387835c8117055c04582a98cda055c488858f06e60db408a810f047a08ec11f8afb177e02d4081867107a22dea11ec115021e055c4888151155a00940998bbf0c422ecc214823d0fd6023402c805b0e5d08f60128115021e05544e1837306da1e741548b7b040e09da099c52b0e8a042c0ab891102aa270c0a88aad008600942fd858f06e6051c0a9817f085e040c36a87590b62148443c887b09ae01043fc8375054e2bec05882c50aa22eb409584c10aaa211a08ac10b02ae24440aa89c3004a0db42c5861f0c36188c3918bbf176608fc2178529047a1e7408a809f176e04cc04e8b7a8267162c2c7846f02ae24440aa89c306e60db413b816115f61c042cd82ad01a200841a68133020620c405484ac847b055c488842f047e00942fd823c8217010c012834f06a20c0417e810b060a2cf45bd8bc30c3e2efc26d8157122210bc0aa89c3004a17ec2c780911216010425e84c310f22edc081814d0b6211b226dc1571222055400c89c2897f1c6c21489e688bf08fc217845e8977054c0ab88e11486010c0128237047e289430f8444894b16141b281348947187442a4461885e214429042d98852210c40b83e48177054402180250d2e114405280e7096219fc554809f08c1029602184510962009434b866d0bf605440a982d9025602ec33f8681147e28bc052846199d613c40598cd8817705440a98a07065e152400e88550a3a02ec3894451804a1a5c33680430bf605440a980e901d60b6409586e70a8e0c8c2288a1905f2198405dc0bb114511460a8815502a624d433f8681141e280c0528cea84d305440a98043004a1a5c16c812b14260c843cf866d028e0b34430867f0d02295c51882ab014a0e7c5378268888b05440a98a5b01ca2b2a211c3b506350dd601080908637163c1b986d30cc6009216cc58506ca1cfc35189ec8207010c0818bc0855b163c22c837504b9043e021815102a6043a084c1f703b1040e0a881530fb502c6021815102a62e1454b80e71465010e0128043021205440a98103004a142468e80430bd202c469485e50d2e34e469e82ad0e021ca422c8471034234c4443869a85a319cc165c84f0cf90ab61b9802500861a5c0a88153020634f42848d1d0bd202c469485e51a720db41bb836512ee0b2c1688cef09060ab44ae42d182a600940ab80a90eba0fec02742cb804a010c2f480b10b1e1614251815102a6040c01280430d2e34f42848d1d1a7234a42f2815702a60fec0e5805507560edc1038c4b1a62344c35e81a512c90ab622e8cbc82131ccc0b84043804a05440a981030086142468e405f8066108a021c05f02a2054c08182ad00863504012858f0b0a0dcc1b6858b06ca1c8c69c84451a7a1cfc36881091a621af44f78c248213179c331859d0ca1010e1b6858b00be1c8c2c283650212010c222873e82130ab40a8815302063504012858506ca042409ac3b50e7d0426084815102a6040c69c80250bce30d42c7837305b204d436886d50b4a198c3284135846605440a3815508a20b4416586e113f62b6c617854900b20c6c09a44518466) (ReplayFast.packedGroup 6 0x8cc516835702a2284c0aa894106e60d9426180e301ae02a405580ad146a29640bd82a10d5e166a071c08b00b212ec087815302ae238411b8a25004a010c521823f088a1884527852708520d441ad8151142617ec0a38787047212d442287190aa603b452a40b1823e049c40280d680e3054c0ab88e10476288411b8a2502aa25041b98377004629342e58207038501660a881530116284c0aa894102ae23845218043004a0dcc1bb80710162047c02c805b145a295432680e3069e0bd41798a251462186c08581030986039406b80210046288452681610f96070a072c153011602c40a88a1302ae238402c8a2d00b629543268a43008604ac072812706421e12071c15102a6010c04580710162284c0ab88e100b228b402d8a550c9a04ac3a180e5024e047c521832102aa25042c78373028e0434089810301c61fa4181914b04721cac06b8691097a1b4433f8a568227130c1598656821b054c045815711c2055400c894081cb054c0ab808b11c2054450980b10086047c0388a43064205544a08025028e0db42c586d7059a1c8c252812b0e8609a408184c305660c0c11c80d18032035a058c0710162054c0458a4300860544509832102aa25040ab88e1004a051c1b6858b01a21b5c1668723094a04ac3a18269021903460a9808b02aa25040ab88e1003201c405881530116290c0a88a130642055c47080250b1e0dcc0a3808f0082039406881030da2038c3bc8697146230f4179835c81a3054c0ab808b11c202c4047804100e2290c0a88a13064205544a080250b1e16141b9814706ca1d1c15984ad06ba02a405580ad05ea28d452c8a250542129c30d80d081cb054c0ab808b11c202c4047877122960104521815114260c840aa894100861a440728103095a02ac0568123146a296439586ad0255039603881530116290c0a88a13064200940a380e302260d7417a82f3144a28c430d80e50215044e0a98043004a05443a18c3d025617a4072c6a30b35038e0aa81530116250415382ab146a28c42a8810a80e302c40a9808b1486010c0a88a130642055c47080e30ad60394038812b0226046c0478771022a452c23d411b82aa054c4a081570032238208ac0e502a6022c521810f05f21d140a88a13064205544a080250bf6163c1b981470ee6010425a835d0cc20acc33686d10205044e045815302a2284c0ab88e100b6295402c8a2d008601c409580e50162290c01285fb0c7e18b43f2844480e3054c0a8808b1426055c470811314aa01c402c864d145901c60458153021e038c2918a5702a2010c29380710ad6290c17c87450162284c19081551282055c4708147026e28d42a8810305661fbc3f5808f00460dfc526411382a6022c08780e302a215ac52182f90e8a02c4509832102aa25040ab88e1028e016c09b8a350aa2043608182b302290396087815102a6022c5218043004a16141b286d70dba04d409540e382a6022c521810f05f21d14058815114260c840aa894102ae2384021814701ca1b7409580ed14aa016c2a9813701c628d42a8810281db1b5c2c2836502a2054c021810f0116290c36e812b0e7e16940a740e582a6022c52182f90e8a02c40a88a13064205544a08043004a17ec2c78373028e1c6445188ad115e452c3fc82a705660aac51a81031462154409585550e56212c34884bd091e1b42058c1530116290c0a8815711c2010c0128429085e1094038844514aa185408d408d8c7604aa045c043004a17ec0a8808b0f3e0394086811301620d2416982170206130c046810f11121d84454823901da026c06c40ed8086022c072815102ae23ac3cf810d022602c401285fb05a60234444810f0ec222b43878ab91156135c18f8a8b063a2a6c0108a7b0e5a16c42e5852108890236021808b0f3e039408681130162085c08184c302a2054c191812b063e2a2c18e8a9b059e055c47582f7004a17ec0a3863d088a10bc07680890c462af4294812910f2010440d884b011a0f94202864d158104a60ab815111d610bc13a40ed885e07a43e880ed008221c4048814d004216c43968a7a8227055c0a880430116039401281530e921d142228acf0c3a187c02a410d82ae0544021808b01ca23ac11f8445004a054c11b80890c2e08cc0898a8a81630544021808b01ca0bdc3cf814702a60db42c580b10ada15cc25b84bd098613045648ac702062ae435286a702561fe430886d710c219fc39140b182a2010c04580e50f3e00942fd815301620a9c15982ab1536040c54985510256042c087888910c21d8445688a3229604342a68ac90d560c6c2fe8444821b055c0a88043011603944758147109610bc39584450d220c6a085c02506da162c34080d582e21c8a058c15702a2010c04580e511d60bdc3cf814702a61fbc3fc839f06ba206426b88af0e1e2ae405880d502161df4294852500e20dfc563410b8086022c072815102ae23ac17b80250bf615ac32e84450216043c38c81bb0c7618f44398ac082170544021808b01ca00942fd861d07ce2af206ac14701160bdc1cf80b10fde1fac0ab81510086039404688ea8163055c0a880430116039447582f7004a17ec0a98429085e01c4222861d0c42043c1b380888117010c012815702a2051c0a98155155a270c488810b01aa04340818747098602c434b84a502560cbc2ff8bbf0bce)) (q (ReplayFast.packedGroup 6 0x22544568aa702861c4c02a838d003a186c2cd83991b51006602c80430082039c0a88aa309622a9400c805c810b05440ab88e5028e2abc447842f05ad01760a880430042016402080e70a3e19b403884b10566130c02e837f1551017604f80d908c6457c3c3401982a2055c00c88e48083010c02c84b102ae054c46b801902a2054c021802500421a5c252812b00b2281c2a4815711ae19b403884b10566130c3a385fb028e010402e8a45010a0d4411b8a230c42187c51d84bf003902160a981470962055c46b8151140e152402e8a45065e0294214809d094628ea02ec23f085e0292020c15300860094010869700b212c428e851909c2007451f8685145e0284675402180b2010c02e80e709620234012804300b2021402e80e702a6146c51d8519147e055c46b8021148a10bc11f807109620acc26185fb0082047c06b82190f1502360a981570032235a020c15702a6235c217823f011e010443c85210b660dfc51c408582ae054c02c804300ba039c46b8021148a10bc11f854900e212c415984c30e8e051c2bd8767003202c4047402182ae054c02c804300ba039c46b854900e212c415984c30e8e00942fd8151028e02d40108a1d011a211c4258819115a02ac511823707ce28ec30e8091003a021436d877d02560cac31e8a2a815702d40a985fb06e60db430f801d0a2e0f445174091816a17ec0a986210c3a021438c801c811b0164021805d01ce054c0ab88d700e212c41598747004a05442148425147628f43108a230c7608dc095832f01220272010c0250086016407380b502ae054c46b854900e212c415984c30e8e05440a380ab0852109451d8a3d0c3a007401086db01190086073815302ae235c0a384b10a9202d405584291476187400e8621010a008411d85fb013a1c6409088a90472035a05ac1530a3a146c00e861d147502ae010823b014b02c42bd8767011d02760ab815311ae17ec0a38575085228ec310861d010a00743fc88af0e310176012815702a2239402e809d08520fec552405d82a20174539807100b2010c0128709096205440ab88e5004208ec0a98a070a3e130c3a385fb028e153c43d857b0a8a2a9c052863b155d02962da852080bb05440ab88e5008600940a9805d111e08dc1198089150a188455284290c7a027202ec05902a2054c503851f02ae2394038804309620acc3a380250bf6051c02e812b01220274214842f084a2a945578aa70c42187431f8089003a2a141808719065a0c3204ec04300b205440a9812b0122151c503851f00e212c42618747004a17ec0a3836d0b16212c456876101aa0072048c36d0b161b5c39188548117008c21682d680bb01640a88153140e147c0ab88e500e2010c25884c30e8e00942fd8147011601742d8866308c22aba02ec15102ae23942c781470b260274557863b0e1218f455387f10af62a14885876700ba10241368389012102762fd814701ed022e0a8804300b212c403880250bf615bc27385450a862a9c555808b0c762abc0a8815711ca163c2c982ff04ea21e43878091877e2a8a045c1510ade17ec2d8808b029a198c557408b82a213a40a98a070a3e055c47284b10bf60db42c5887910e21c3c25a8aa30ec2171400e8d4f0e4501c602c8043004a17ec2c7837302ae05440aa807101ce03a4472894d1562022c04882c50daa02d455185b1155e223c072409180b2010c03880e702a203a4558851f004a17ec0a9866d0d2e129405d812b003a151c42a83050e36228c8a5809106961c52048c66d00e2010c02c80e901ce054455880bb003a0c1428f80250bf61c6c456808b02a205544a6815711ca163c1b9870f15461734055408b80b2010c03880e702a203a45588155129a055c472851f004a17ec0a98a730042022c3368697094a02ec095801d10aa0c1438d88a904721fb4554868315220274675408b8086016403880e902aa0544073894d02ae2394010823b156200942fd858f06e61b54045809102a2055c47283730b1e1b5404585b102aa2534010823b0eea01044018879029a2abc2e380ed1545022e217842d155e171c551407180b2010c01285fb0b1e0dcc0ab81530116029436a807101c612c446b80d3020610bc2168a450b8e28e2081c15702a6235c50e80210476040c04740d382ae054c46b8a1d004208ec1578151140e0dcc2c786d50b6217ec0a3836d023e04943318a450e92148422f887910f61e3423a80d3035205641308277145d040e0ab815311ae2874010823b06e6163c36a85b10eea01044018879029a29142e38a3901db13041d840e386e6163c02c80a50daa16c4021802502a2054c07589fd01c6198c50a40e382a205540a9804300b203ac49a8157119e008411d80250bf610bc071852080e3010c02c808b06e6163c05286d50b6200942fd8071058a040c0ab81530962235c52280ed1471040e1b9858f00b2029436a85b1008600942fd815702a2054c0aa80eb119e24d450a8a0901db08fc072c42f0a42008c071c6c510f1022e0a88153112203ac50b407180b2163c1b9815300e2291c05280b480e30164021858f06e605440a980eb142e114405a4059808600942c7837302ae054c0458a4311c2016411d823f1442111403881030b9202ae1da86d280e3009404580590086054c521815711c208fc2228071046e289430b823b1442) (q (ReplayFast.packedGroup 6 0x5a21ccc1af0b4618cc0c743178cc618a431283170a6e1c8a1c6c46908a9052e262814a828717bc0a1437d870a0e1c0b1845685971c141654351805a0d421bcc5f308f10c6621b83868477177c18c42218b520882033c5e300cd04262fb823a81a300b408440b581a2003405a437580221242095c02f02550d9e11185a903210d76350865086b71c7437c43598bbe3a420f5c02d03d50bfe01682fe86af1c748a243518bee0bfa195d08920e20e441958174869f1aec2ea434d82d205ac0d681fc845f0eac117434b88fe1122086c10d08990c162d1830486931b2c343417f8bb605fa1a3c34720c2179481f43478bc61784819432f8ab602aa193c5ed064d047608f811c865b17942f08f928657065c271432783f60fcc31443238e3a1a32190cfe50bc23fe218fc31d2082178482a431d8bc6179483240ef823e03ba18dc3190f5a416218cc5e30bca419a181c6cb0d1507ae0f58302861b1b2c3584305842206bc0b486a902cd0c0e2f985d68603047c88e42ff8bae07ae0fa81ea85fb0b041b7412b8be204aa17cc5f50b350bde20c840d027d0a06865828085eb17742ef8f3685e7117422542bb85761b5216cc33502810b5e201848d10e90b4e238887485a3257422e8f14859f120443b42cd880621f2162c5db1ead0ace1fe8948855f1ccc38042ad845e439c37742ab8bb626a2154c24b0fb10a9e2ef85e31ff902060ca82b703210186040806084eb0024704426d9e26001471d423d800e08f2134c0091e9d098600480071c0508fe0028ee8847b0024702423b85d2077211cc3af106508de0038df6846711744ae422f89020e4a110c2230329013602680510a7a0ee210cc5590d7d085e38287a684130134483805283df0b0436a41eb82a625b20f4c21f031d0726183825c837f0a2c0c741bd90be19f20ddc7050bb60b420d9c1b3031d06a614d818e82ff1c14376417d84ee0ba43e1417b853a0a8a0b8c3390025053e198812c82170fac085414d86160ee20a5c3db0f9a101a0a3c3330329050e39986f8826f30fc0028c7a826b0824100812c826713b41e6412b88220f6c3a983d682530a6c12c412785d21422092c52d0a6a0f62090c19b0241048e26786ce82430a140bb83ad0ffd046e1ca83fd13120f6a08ac2e904b5044e173825a822313ac2f090d4821f1aec35b410d87fa0442085c3f1027d02ee0178503017602cc1f885ba821307bc10e81da8207179413e40698bbe01a207bc00f0b5503d6015817c81db169c32940e98666170a073c69507ad02e62ee80b881cb10c402e40e3856e1d02018c03101e903762f7910e81b717b408440d9837e0dc40de40d7877a1f0206ac1f70c09034e01786c081a308842c840bb8bea0e7205ac03301b902c60a880da8157088c25940a58bca0f2a050c0370f1d0276267846c81230cdc34f408f8bf20722046c53f0631022e1be85c08113278c042c47f123d01c60fb816a80bb10cc1c140598a2a15f42894043843e0652020c489072500f614e8258804b09041174021840e059a00ec59907d20e0c21983d6803305440a98043003a04ac02c801901d603a4012803d0042151450686471a9e129201ec6d7094900860a8815300860074095807100b20064074815501d624d42618157119e1d1c01285fb028e00f41a3831f140201040108a190e3222b4425842f0c7a2852010c02500e21d1c0218059003203a4075815102aa054c49a84c3007a0d1c00e812b063e280402080210fa60b3c1a58157119e17ec0a381e900ba0222020c15102a6147428d8a1914161864363403d82a2054c021807100b20064074815501d624d42618157119e1d1c01285fb007a21ec020808905ea08dc01085750a3a146c50c8a0b0c3a197450a4021915e17ec0a8814702a615ec38c8021143101060a9815702a2233c0a380410af610a42178a0b0c422852020c15102a6021201ec0710086016400c80e902a205540a980eb126a0acc0ab88cf0e8e00940a38041011200f4042c51d0a3628643118a0a807b010c0a9815100b20064075814700e21d1c0748157119e055449a82b30082022426180250bf600f450c805d8c3e03dc50a404185ea08dc3fc403d80e2010c02c801901d205440aa815301d624d415984c302ae233c3a380250bf6051c17c87190ff222b411f82371096285404484290c42282a00ec0710086016400c80e902a205540a980eb126a0acc2618157119e1d1c01285fb028e1b9c2a38323003a286428e82f90e3222b4457884b0ff210a42178237141628543108088803b006419180590a8e1b9c038804301d205440aa815301d624d41598157119e1d1c0128147003a146c505861d0c462854044823f05ea277200ec0250086016400c80e901d6008419185470dce1ca4038815102aa054c49a82b309861d1c0a3836d0fe215ec8a583c90e561a443498a11003a05440aa8153126a055c467858f0b0a129c05480d08043054c0ab8151119e10a42178a0b0c3a285200ec17100790066038874700b2010c01285fb02ae05440a381530962130c010866d0d2e0104073851f11ca129409585470032008c216808b010a212c1a88237115a1c6c044861f0039006602c815102a6010c01280210d2e010407384a50256151c0ab88e50a3e19b403884b109861d1c2fd8147154600641ee842905b2212c27883c3078a) (ReplayFast.packedGroup 6 0x80a06ac01901a9058e00c8162838f006418c41938032074a0c3c019038d061600c830881d3006407440e78032039a009c019002505ce00c818482df00640b9415b803205ba0abc01902b5052600c8148827f006409f412d803204b20aac5e109d609220a9c29d04b9054601a8328826f07fc1278166818717941e740258bee443a00cc02502a6055c3b291150032059c8ba845106e60ddc24589910185040601a870c81ff179c37a40f58446180a064c45b13d5027e019809e818f07dc0b340ad85d2097204fc22709e5026e113849e8123066c0af4077a0e2016e88689ba804b009462180091899009600380051985008e1f6838280371694359862f0b9d006600c801b00460a6c2c840238032006c2d6844b0b1e16141b9802301ba009414d836f0b3604a435b86b302c2190c204402588a2006400d85ad0b0a05440a9858b0a16016c08040238032006c2d6844b035e008c14d81928047009422580230032006c2d681e102ae05440a98001030e037422880ff0202166c16484d90bb20e643218795078a013c1d5847107ba11243b18c93079a1d8c4058d792112100c1c74025889600640d781a90035008e00c8015003616b4225829b03260584094401b80360064014822a8037006400d85af002a016c001401b80320dd4012801906ea008c2c785850956164c20f815300ee024400d8c63187e319c6218403090e294c04f89ea80370244002801b18f5024624084891b8501de62f8c971b4a33546cc80cf0906121a011c0770b1e00641ba85850956116426c809101361224011409b80320dd463f8cfb19ea100c88240918b1e00641ba85850956116426c809118fe33ec67a85e505ad02462c7801906ea161425584590b26107c26c80910b36176409b848705ae318c0678cd8812316a400c401f8b5227b200dc01b003d01d60d785a3031d009662380051975008e639800519cd006622580f5004600642c785930b1600942378075077e0e1203ac59d09161182012c37306ee1e240e0859d00b5006603a844b0b3a169401180f50032008c000815102aa0314014802480330dcc000815106ca055415080c70b1e164c048816904a60efc403801881230dcc1bb81c0804b03d42c28593083e0d940128075089616942cc858f06ee12ac1e184590122081c1de40758046016e2cd85850b1617bc1f584368047055c0a8802300ea1d5402d844480eb01d41b2836d06ee0dcc543800518a501d607a807500ef33540028c5e80eb112403a8077013611e40a8815301fe0b24056409b80ea01dc224837306ca11442f7859b0b3a1694150809b0f0202b626c81e104621d8a04dccf518b2360c0368d8e80ef008c07a844b0b1e16141b9815102a6164c2c58377020211442f7859b0b3a16940e083bf01ee1e2486740758046055c0a8807500ee016e322864b0b35008e22480f506ca00942c28593083e02b409b815702a6055401184031ac6084c02d88d30136230a02dc213080605440a9815504fe016c500809b81363352011c1e1019208c44d180a50426202c6b1908902a2055413f83910046314a118c3dd0f2503260ab815302aa23fc46388db04260dcc1b6837706ca026c54340ad81ea16142c9841f06ca0094225837302ae05440a9836d06ee05546be860d1af2324c201823111ce231c103804f1b0e0f742ee837b12aa0f2c23880ad101633d483880c904f205dc0138c58846305440aa827f02ae054c103804f1b0e0f742ee837b0046316207ac0f50aee114207ac23103c2163c2c2815702a2054c2c9802b2162013c07a80ff1926118c64d423183c2163c2c2815702a2054c2c982311ace357c015804f08da03d2118c32503c208c467d8cf50bca0d12118c36506e611d42d382a113da0a8c22581e10b1e16140ab815102a6164c015804f01ea166c07f825907ba13642ec82c904e611ec11887630f7e36dc838899c88f7364c6c582151b0d11d623a847999a2001462c447588ea11262248c6288eb07840ab815102a60374015804f086e11b607f846387ba1364164876288c316142c5850b086d112e0ab815306da0ddc105844b0396013c01584510bd2166c2d3858f0b260e5c1df445f93ca0732228c5850b16144421b444b86ee0db46ae4449800a3362222c15702a21dfa21bc0190b1e16140a8836d0b260d9407a82ee8457055c0a8800d045601d2217c247038110b619b82ee885320ac37744258a6a11ba211c1ad04de05a20c1c18304b1106629c814c881b05a4184816a83930a6c0e48128835316b40d44409831a063c0c8829b002a12aa203c7210e4e13e429b845686df0dbc094809d04e6159c22a436f8da60dbc202c4cf08a903b600a821f0322093c07641efa0d20f1426481ee87e30ed43ec43eb805600bc28843e789da13ac7d943e58c62166a0b8c02d03ea075a036c19f075e01b20a7c2b5029d042615a810902e213ca0d8c21f0362063a1edc5f70e010f5e2f985a909aa19421e8c3d11f4a3e7c2758f9c87a3331427884ef1fc9052e092814a851b09bc146825886d30a7435c403d86d2128414e803d0793134406443c5853616b435c43c384ba208412d43bd8cb20c442ce87d8867703fc19d825c83f307cc0fc439f83560e7a1d8c53907710636008829903190eb61b583b8873f07b40b3428f84e60964147825a86fb0df422a439d835e))))) (q (q (q (ReplayFast.packedGroup 6 0xe821b7cf491e9a1c147a5436b898a0e9a0abc15707c504fe1ef813e848f0fdc1c141a586d6091c42e418b83c6428a085c3b3070903be0858467034a0dbc1c1406785aa019c0c580ee87ab155c2af83d488230fd418c4313827e056c4eb42db88b6093a0bec17d06260b6c324874c86a7179c31481d306720cf4188405ba1fa016a183c4110be203e20dac25d060e0962035c06b06a606d2212c0051eb10e8627d83a0836b067c2df41ad836a04b20d5c1ab035a04b2178c3b703390b661fb82f082770e142128382827300d40808151082a14bc09c82d90276143a236c47f10e90b6e16d830f03b111ae27882aa82bf078c0af40fb801e03ea231c2c104ed11862038313122d104e2ef907a87530b9c02f426b84d615941d4439b88061b9216cc00b00fd0af615b82bd04b1069e2f381a6809300ec0a88101082a017c113839b0c06012403d40f3a17201ec00582d901e6013a092c125099a104c09f445f85aa0aaa220d0cb12f110fe0028e48885b001471343f3800a390a1f8c3ef02010f5e0048f2685730b0c15c43cd88e226ca1e5c7290b050bce4d782f2874313dc09f408b875e067c42c808a86ef19a4347418584b6061412c40798be601e2037c50700dd0db601783ca86cb16a41d042a1856e0a8219dc1f3079908d62f0823483df0a6c0f743178bce0c5a181c2e3067503b62d480ec826b0af409a421b84360f5a0d8c5a30361067620d819c81a317cc06840b1816a02c20e1c6cb0d0e0c4c18141078d6e158435940b78b42041a013d089072641c48a480b7004e05da06cc1c301b20adc27243438e66160a199c5e508bd0c8e7858f5509da3d7a17ece470483001478f42019fee00247af418382b61162098c71d0d0e04c41918343061e0b04125812d0e7217a41b286fa82630e5c09840138666004a09ac2471f4504c6191871d0d0e0b041a183650e3a17a4312834306461a1c09882fd0582060c369857f0b0e1bfc1f984550a1a0a8c19e813483070d0c100871d0bd21bec1918343061e1a1c16082e5025904c6191871d0d0e0d0c18782c10bd204c409687350df6060c1be4131868609041be41238262048c1b6436585ca04d21a1c5e90b3617a438e836506861bea1b2c323060e1c7434385e90c4e0b04172866702590d0e2f4871d067f18d431342f7888213fc09f404382520a6c2d68042853f096422a8d1f0d72167c04e42918e6610b2084c5570956161c28840ad815a042408a41dd806e0b9c050834303b9094614f82910259076e28385bd10520bac2f788b0834b17d428183d481d3142407489e8811f0b9c0474079844e00cc0ed804900f10676007819c832310fc1c14173802a16bc0c841458b420edc2e784cf1109041e1db817280df00dc176849f0006041c037833f0289048e0cc81a51e550236091808c8083099c02041319c0e0d946fd41238b4a048c1c285a502460ddc1b887d90c3a0e1a091c67f0245023604680dd0261023609883f10b360dac12582510c260bdc0468054826304c436985870b36184c3ec836b0bde1182098c37102621f62230c9ed0e490bde29d86190e49058e0b1855705ed114600882990891112e0ab8382879717d407c83e321ba10cc1e5435b8bd20d6a224c04304b1111618d8e388883116422b842b892e0e9e233813e874b10ac4b04315809e0c54028431b801237fa0b9c3a7074a0c6c0b9443b89fe0992147c5e1051d039e01780e6882f002c8474329882e0ca221bcc57000a333a218c5e108060a3a213c4271cbe177c73e44278bca177473243a184520e8419e8194881b07f409681ab02cd102e16a8e0e88130ff444643eb8882026421d862881a7179c37983f3040e034c20a84410c510d0609681fd036b06d40b342a1854206ac096421f8682108c10f812d04e208c21ecc26f00250e063ad90a90701081622c845507521fd42ac852d040a04fa0a7c307029d0f360f6812d066e0d040ef433189a61b420b9c55f02e5054e1db85a1093a0e8c442815308b10616198816b02d20adc0c2430d8b3e0c321e5c5f503fe0dfc28083d886fb16941be432785d2023e12d808f04b903964f483270c7e1bca059c0b30de615641f9802301ca0e1c266854b027d0f1e35e8964811f0ad404784270d32004a1e2c08707870fb408043bd8c12033205fc0bf020d0e3e11381388297025402740fd885619ea060c4590296115a01ec0fd018200f21a1c25b0f92004a089c037054604240894245848a1b0a0a0c34302810df639985ef0ca10dee1728701067a09721bbc5c7078d05062b4814084cb126422c4043832a010c3a5825d03070c1c199812c828f05ac0b482550306051c0c2408784ca021c0a4802286eb119409f40e78be20fbc0734373850a122405b436f886604fa1b6cf0f033e3c621b2c19b1bf90d362af85610cb10ca6205813e858f0fec1c3420380123d020a9c5590a5a1194101813f02920b1a07ec03d0942054c07e8458864b15742b18458855f17bc157431b88620c661dd83828433115410c8458861311a4127430587060bde1fb8172851f13ac856427f84761eb418d85dd2095006600c828e829700640a5424f80320df2084c0190211053e00c814e84930064206423180320d32115c0190609080e00c82f682170064085412b803204aa09ac019026907fe00c846a83fb00640fe41d38032) (ReplayFast.packedGroup 6 0x174204cc5a707be093c2328329048e07341d3845508b214b410283a300020dfc04c83148767396c0038fc4875b12b412c42478766091a1c0c4f108bd0df674c80091d710d5e1ab89d11bc90d5e0038333800a3a5a195ce5b000a3cca17bc0051cd50b4e72c82cf800a3cc211fc23f1c210ad600a83e0856305a4217816a85030a142f087e684d717942f08fd484cf17742f08ffc83e307c408542378be605d210ac5e51cd507c643f850705d6118405740f3805203ca0a3c423028d07762d78214834b09340d241db87b2096a0e6c4650855069e2d684c880a305640284175817a077419c80a082bf3cac0028e5282bb37cc0028ea482a713c485641438aee050a031c0631fe5050e02880dd1fee3f640a98f77028613547e5414380a23f642f284170285054e028806d1c7d050e75e813d870207c208cc4171c2d014608c813d00a2002400381430bde0c2470580ff221e38320a4c475077d0146028823c827b054c00482368227037c21640bf8906424c406887680df13b41594051800e002409e81b9017e05240cd80511c0617942cb8983105609e416782a3085901460a4819b000e01440dc81130bca42c44c1828500dd044e00380290225052600380090287264470340bf800e002405f8050827b014404f8119028605240cd8009000e37fc2f2813d0bca001c0cd842d09da054c2cb907b105605d4226847f1c45054e20b8050829326440288417000e38720a1c1b904c104f625d82a2823326dc8588050819f033c1d64113a13e39b205fc09f1bfd01be06e8e7680b7084c02d403785da00dc283806f0279024632483da80a300240dc8051085a0a8c13c80910226066c74e826b017d044e00489911d4102fe0898e9a812301442168829054609e412f8009017e066c0bb87ab218202440f081430426057c0a4810b03723d4c01581cb07f60d5c1c38053099a04642374143822604ca05fc1b900a210b415182790012050c4c880bf02263cea0a1c00913223d42052c4030cc6167410985e506561efc40581cd034e0292090c26708d902fe2f2828080df01bc05f80028217141c0ed882905460bac05782b504ee1c7c23040ff89120482028c00713a203fc003800900a206e47018009000e057426a8dfe81ff06e40288009000e380c700810b0012001c70084d50012001c6ff85e501fe050a085c5a102a60edc085846908ca12cc17b8439139909a60ad826482bb0ccc0f884d90eb60b4c22c41498bca421a075c5dd05650146028800713a10346406909280c7177423b405189aa014406881b904d211ec109833301d61794109840300c503ae3d987c512fa057440740638562018c075908481a3014400385ef0dea39ba02dc149210d0146003805b06fa100c27690eb083e17dc06e802d01a2438c74781fb07f60fac028441f80b60df42768333080643ac00480dd1e810cce201821306650df626a81b906fa002406e8f5486fb016c1be85ef0372068410980091ea227dc1a287b286fb00241be441580123cda1bec1b91e6d0cce19980c302ba202c838897c80e7100c039431b800e0024706418b8e6617bc15781798df614c43934143800e00240b68e090246062a099c007063501de0048f3480b7135403b81430bca13b402d882d102620dc09941438012219203bc4d5037200240a18f37037201dc7a94143801206e46a785a71e89023613c8179041a0df432c8435011a107c2ac8142843b167c3a741f18bca0f52082c10504b501e62f482e903e208740ec40498092002c20a80790201046e2cb882b0eb611fc08d43e3a0fe125c4a840778bbe104c03b895087ab1ecc3e289ba875b1e0c1b941b98bea007417c409983720eb404c43458eb620ac41741758b4a05d20a4c15d0689007600e812587c60fbc07c81490cf1007601783e321ba03e400e812481df140c22c8457098a17d41f683d501dd00f601e903c89af00cc1138602831b169426b401380260632064c47f019204c226dc7fd0b32434c42644d78b523eba0bec599022a0c240be44d5805a02b2269c5a90b4e3e9a24ac0332121086e00a821b04410b06368849505820962267c4811355085600a82148993004410a44c7801a423a261c99b0b2d130624189e0816f005405b44bf88ba0e92159c2b321a912f627581110567116c85b838682eb41c484487330bde05dc0ba8279041a42841598658897709e44c142bb8ab60aea25bc81f1df512d611a8827022110b62168007001237e21a7c197069d098e382826289671e84866814513a510b62168ef889570ebc1e3416f88fe12aa085c10b02dd12c623f89aa895b06d4177836104ed09ae2f28982834f0f740d3421b844616a400a826b02e6086c06c40cb818a19d406544738bce11ca255c3fb12a5085614d8448834f07840d341e5842a1c141ee81e4888f11fc1d7844712e5129e03a80130b11129624c836b060b0eec18244a3a11241c41c9876d02ed128600a822a893b38b40028f00892f420c87e89ba80d70ff403544918bba430a247c45d05f512362ad86b8890f3aac7c384031f1111ee79c80091f9511e610381a685771ac415d86b887b320541ec444b805e119c23c844b0742064418a444b88ce112a23cc50508971164225828888eb1334263845485ef119c215818305ee08641d143758a6a0dd21d3c45908aa13fc1ba43a188ca)) (q (ReplayFast.packedGroup 6 0x384123409d80b21dac00f82a70779019e2f084ce807300e402c83328073016403380391fb2023c7f2876b064211da01cc03900b20bf201cc06700b20274050876b007202c4135838a81630164136408789d603c201cc067013a0164050876b0072021c26585f10072016408d826c813b019c2d480590916027404780cb1ee63df41cd8f74813b019c02c80a90ed60de405b842d04d60274166838501623fba05bc059013a0e2c01184ca813b3e6c7e380b11fc5019e00a80b7013a15dc0c480591ff2086c7e583071fca16a40848015085a0f4403384751eed019e16a8067060208341fe84e502e603b406c409d80b20bf404e80150311027605b809c821309ac6a78330813b0164266823f085a086c23480b10ed60e8202cc05906ad018605080e10ed6042202cc059036604a414d825d0b52054c0e281c901c2047417181b1013a11c43b5801f047609140308260823b047412e41b380b206cc070801f0216054c11d8245077a09820d9c1b302a6071402c85a908a2091400f80e10ed6138c00483bd1ddd06ce0a98245003e0384216876b047606cc24480091eaa0ae47b541b38476002400382610512383a0a9c05902a60a6c12e821905c60b2423e80e10ed604a42d48245003e0c2413f81b103de1ca40d9806108e2027622a809d1a3d06ce13f904b208a411c38284b3218506c6184829b039204a42d487cf036209dc0d982bd0d9a18cc2e8406188060c2409481c910ea0b5c3fd84d906aa116422b826506d609dc1b881bf0416083403082d8843301640a9820388fa0a6c12e8129039216a408ec291023a1aca0a9c0590b5211441228153021603840508203065a0ef47c4420382a6028402c80e102160914101821908e2122422a84592092417426c8403079e2024427845b003e0e3482b905b04c63d0210cc20301c2091426182608407054c050805901c2042c1bb415380b216a422880990ed6080c070842d02123e4c196848702a63e22084c5a908a2026411185f3069a042422a8219065e1afa1a6c09908b20d342ca42038ed6091402c80e1085a1054238848908aa116410c86bf0ab602ac101441586f20ddc20a82d7001213c47a14377803e09fa15cc40305aa0c02144c4f105ad0916122805883030a4c145818106ee04b20dfc2bd037d09160038009013238020d3ce5d023f001479a403d813200f47c3411d8612118a058c2d50239028611185f301410166241823d06ae001c02c81a708fa1dac13d821504c2100c371828f1c490166003808f0ed6016410a838b06350166003808f0ed60e2411185f309b60284254842d00b209140588e8105120b3471140b1816211fc26e838b023e0ae42768ac881970a6400880ca865b0cb47c444e389c6178c2ef8f9689cf3cf42ed8f4289c73e4c2ed8f8c89bb38941cd8e18890713744db411d89060472270c4bd1e9913763b5823d060e001c0048261096a383a10ac4dd0bc2085226ece830bc6397a10dc1dd0ed6086a26dc01105320882266c0150b5e11d614c80ca870b09ac7e48fd508ea3f2a198c38506623f22180c4f10601099e1338fef0bb63fa2265c2a71faa176c7e74331870a17747e7426b84d60cc42f18fee87d717941de431787d641042ef906284a30fec18b8386836709440d9812c877b100c26189d921590ae674185db03a239f2144ce950bb63a3a0cac1e1041103862d4889a803b166400e40cb832a032c15c80e10afe132c1de41578a0a253c1ef815705111326008818886670ccc6f244c5800e383a259c8a10dd5035e06b813e895b024c02640eb89da03aa117c4810b2e25743ad822e870b1794898422f88b608bc1c2449783c6220a23ac4cf1ee111be03b8fc688db00147464461875e22720e6c1cd0ba5111e0e98628887f0ec422b43f981d63efa1a4c349000a03ac78d434981d6390a0e1c3f90692070c392414d805a0f7c1fd81fb0a12053402943ed849e1194252845909fe04fc18cc3f70631009e013907a848b0fec0e581fb13d209143f943e9806a4242166c48105990eb62f2847684671204119402388fe0fb401143a1887e3c821c8c3ed137d071e1d6825c80d701ac123413985ce142207cc4db13c503060cf8446810b11940c1402380460e1c1d5845b010a0e4a035c06b018206e407c82131fa903e60dc80b3054d03062ed85e3042602cc7e7406b80d6039c7eb406b848e01ac060838b04f60fc476140c180ae023e2f8812480d7196c03585f10b2e38dc3ad83af07220ff407c406b842601ac04781b902723fe47cf8e3f05aa067c06083f11d7904e61f181390203054408083e90742071c22a41399bca17c42308138842717c400e86e880d73f2c71c85f1033e0ebc1848fd1078e165c33989511fa61d6c42490fd0b4a01ac1c84139a21e3b0a060c80120e625f2047c5f1018238fc2f880c1011e3f2c0dc8287041a084c75e81391eee01b413d8ff688d338e4225c0051e210fbe1f7844b21b91186045907a88bf001c72c44398bc20aca21ace3f000a3c5a217c25f00e110ae1eb8fb8883f050c0288ff087d717942ee904e813342c404c434f87560d3a1edc15b06f50f66183823a869f254487e828521260d3c42043a39c9e0014793437f800a3952198c26b1f910ca67258315800a3c8a17ac2f51ea5091e57c8e3c8183141401c80c0840b00247ab41cd8662) (ReplayFast.packedGroup 6 0x119400c834101c20c64172840702b602ba082c07b02da008400c81a105ca097419e85ef0209068603d816d004207c40c2827104de093c23283df025a07f40b387df048606941fb815b030604fc0c381958ac20c42049cee7074a3b9203dc473038a09fc0c2826f04e2093c23283df02da0654025807b025a07f40b38197049a023c17784bb04b9023e04c818905b2005c09f849b074d01ee0b681c5032a012c0d6847304fe093c232818506c6461c4e5816703c201ec14a825d07920b24238849b039e04fc3df83f7113d01ee0b6805d03c2093c2328099002e114c1c183ab077e160435f8459011e11c414b839304ba26c43fd405d8132062417181a1002d012e0c2826f04e2093c23283df0052012c09681fd0126059c02682d9048604fc1d383250abe01ea025c473030a09c4127846506c6272c0b3804b0762041c09f87d9045a107439e83108097461c014824f08ca0c0c17181bd008a012c0ed813f00ba01ea0ded18705c613fc14141b3a30e119414a83c909360c1409f4195838a093c239818504e209bc1a0819f09a206b413f8019032a06cc0de80051ed2010477a41bd9c42010474941b38032093c23981c504fe06b40c284d104e209bc1a0819f032a1194160825f08b606ca0cac363082e0a543e3825d000241fc16482e30832420c0ca81ce836706cc002907b0ce6213c0de867c836741ec339884f0cfa06fc0d9870500823a3a0d9c1b31d2906fe70f87051c4906f60de87051eca010477941bd9dee3dac0d9c4890b3a0a1425141b18b4a0a5c39d8582835b11cc0c2825f049e116c00c80990362001473c8e751cda39cc38281ac83633d2c7a28f4906de06b60de849083430a5412e419f894a0a5c39d829e82fb0374719417b879a1f520bcc19f095505ce77680df1df9054e2f185e51ead05367a185e11e6d04f679c80051cc104e60f681670486075a092c57f0aae0aea090ce6b0bb63992068c0d10981047639c81088237410413e8eda821f07f40b3410d8b4a0d0a084c1790e0100861fd8207004216e489e81370381041e01483f7029503b62ee838a81c30fec23c40d983a606b2065c22f1c49032623b8ed2816309f476a40a78b4a067c1d789730b8211c408740a1832e05a40b3825f03c20792048d13505e9023e04c8594811b0c6c17e407d9f7601ce263803880831674020405988ba044200dc3570036016421a401b803609b42bb8073060e091a039c5a713da0e84275834880c30fcc78d402585d60412011c5ed011d006e02c8435004a008c00d80610072100c2f7859b221e3f0c09090eb00e601f2012c0610046006c01c836d1f71008e00d80391f8a008c7e2839b1f86169427589ed21c63efa011c039003600947e18fb90072008c7df85db0715009613d8fb88037018402c801b0142009426a8403011a01f4090408d9fa6179409e407d8782179419880c91fa501ce26c84ed085a0bb4048849e804b0164030801b01420f042d28733004a029c039808d0bca0cc47b8813106b60da40bd807c814f136427682af05d610b2012c05900360094050408d8e6616942f7840307820e241e782d7101611c483883d321420c3404640a1814202c41e0826b0242029a058c5f308060f0405390eb02ea0f42050c47d078202c200dc0390142006a052c82b0eb604341ca401b80c20e2401c801b014a01ac05b8fed04d63f241a283d4816f167444d40a580720e24031c93d00d5006e1c4910f076a11f413d85a51f9201ac36581c308b6006c1d583bb055a07fc7ba829d020d006e365821d0036065c14e897d1eea10a43d9406180c2016401c80b71f7606e47f2841f00c602940938fca816f032c01c80610372028405b84770bca0cc40b78fd28197135403040b781ba0182050c389132201aa047c02d07f614240fd838700a618ac29c830b0e45018605080610b4a00e4047889b076a132c4a890fd221a02dc7dc89bb1f9102de4a8910d21fa100c1478fc513763f52047c0a100b23fe47e585e3011e032a050c47d00c3023c0308059016e09ac05080cb08fe048416840cb88ee3f9205bcff71fda029e2189002814302847f540618be6049401c805900c2099c0658fe51fd63fb42478f1480c30e24030825100d5018620180611fee3ffc8018f1f09d617841794061880604e403040a19fea0e6c800406187a243ac19090ac80b30c2404c803900c23edc02c80a11f8e02640dc8fd70bca0f8a050c4d500b300e402c83c10be2028202cc06101323f8c0538fc70132018401c80591f6d029e23e809900c23f847ef8fe31fae02dc7ee849110be1c1404c80611fbe3c4c2f981a11fb61af436f80a70ced018603085f10782026401c809c80c3018406c817d1ff5036601c8061016e17cc05080cb84ce11da05bc2370299018601c80b7066201841de8fc880c302dc19883e300c102de2f380a1075a11a2058c26b08ed028604c809d834201aa030cfb507d63ee2020c489069e010202cc5e307c500e602c833300b2018401c81dd04da018401c805904f61dac1238403086a0a3c1d040618132016404e80a1040601847e385a908a2007c0308f7101c23f4c2448fc90662130a050c5a908a2007c04c810b014203842658fc71f92100c058829b04ba38e417181b104723f32058cfc901323f1c7b8810b099624dc7e9409d813201641368059013a))) (q (q (ReplayFast.packedGroup 6 0x1047068e0b01fe381a013c417001e09b40468069000a009c7744069801e39147088489050a215c0208e40809703741da804a80cb097c032404b8612012c007806907da10b40518007092e0024205406980d2028e003827480d3078c007816d21760b24004825d024612ea025c5a5001e012c21683a100d20c64051845909b202bc0078060815f0b5400782ab113101a616a800f02da01ac2cb883d20fe421485d84f121522074034820f01861bb47ee83ff22a9012e0e2800f07da012c4a8910d049e119409f8107012a045c16c81e10416073c1b882c904ee096a051c49901ad02862ee82c4811f0b0c0b2406588b606ea017c02f0176140c0324087867e1bea03dc12d0cce111a007c00f02da0082012c26f01c60962007c0250372003a012c00f004a0ba403d827304b501ee0078025005b3fec2fb82e903f20424324811503b209bc0f6807b025900960128991001d009600c80a3015e003c0128829005a15dc050808f010e412482390431cbe030481940878162021a047c08f1bfd028618b903501423982051c0a301230244058c005084d028e012816d02d605a415881e1056e1e4412b4087800a021c2768e2880f717bc08e4025801e01ec0648091004a3cdc05e85771e8900960648091004a02c403d826f04e2003c2bb80a300de3c247828eff01823c2a012c0c901220092064c005016301ec21380b10192380c0378df8819302c403d826f04e2003c2bb80a3084e0324736838b1d0103262cb882b00de38c40be881f1c5502c62138025801e0a8c13c826f0bde009439c81fd0ede059a051c18b04a60432047cf3f1e6a3d040608f3a80f701ec2bb800e80f7097c03d802d015e0c5c0518425000a023a057c0dd001d028e0028f4680f700b418b800f1cc23a247378e7b1d0a381406e8e8b0b2e0e94081878301460dcc03d40a1a0a241340bc9052811f3d740bc8f5e801f07ac007407f8bc6177c7b3400f81ce003a036c4ef0939015613781b702d1003e00c800f00aa3cdc0028e5e80ab0154036802d001e11cc13f807f011e3cfc7a18dff1e763cf4275844114ee0aaa047c2f70bc213ac002808781e2399a02ac06d001e01541a38f35207e021c81d406d801e00b473080a1001f0064058800f011e11cc20b83d9015e09f40028e9c801f01b404780b1005a11cc1ec800f00ff16841db88850276181c1f28144801f03247018f51050e09f41068e9d0052003c07d819d083601fa064c5971056001473f817b015d02c6036808f016211cc1ec80c9020601bc75380fb1e190326239806d011e02c41ec810300de001471a80fb1be902c623983d90979023e0368055068e023c053ce6d000a3d12047c4e1097a001473c406d8032023c20b8473005a0c7402a80b104fa3a7c08d800500d9023e016808f005a0c7402a80a712e216841db8885139a04ec1ee84090c0d029e239802d04fa25c403680051eb23a7c1438029001e03ec0ce841b041a01fe21e807f02820c42036c06d01f637b202ac019014e015423980c920963cdc823904508ba06ec065c25f0309032602a80a708e609fc064847700de08bc0b98e9a81930154053847304fe032c20b80c909d610c40788ed08197029c02a847304fe001473382331c29029e02a802d1cc2028601680051e71015600c805508e609fc05080a7017b09f41178e9d082e3bba053c0a7082e0014057c27d1bd5029e0028e7f04663862050c4bd0142040c1178ea7082e3bda050c4bd020600146fa84170195025e6fb84171bc1015600c847304fe0154016808f9e9e001473d405588e600b402a808f1ec23d7478183811eb5023e02a8473005a0014036ce2f1d1a3a241c08e8680ab11cc016810300da3d847ae8e9f1eb6105c702841309223bc4844907110b2217c050802d02ee424c13c8f5f030a029c02a825d04de3d64171834080db00b4239846d020600b4036800500f737b420b8e1a80db0014016806d032e059c0b481e104be3a24743849110be0792036c02d1d123a1c24887051306228413c82851d1606142d2805504ba09bc16482e30dd60d041e5405d80ce383a02ac27105b9012e0928264807b17a40c2826f04e2093c232841107b60362016c16d005a06141378271049e11941ef803d00ba04b40fe8167049a023a01ec02103e20614137827100960d0418c81bd01ad00ae01582e703f216dc05e817102720ce4096402d830a09c4137815b007a07d401689f5222a0934096820905c208940b8403d830a09c40ad826f04be093c23283ef07be01ec00c816d004201b4054841701c200f40d08313025a07f41fb809700a900f6127845b013209fc057903b007a0e9481b40e1830a09bc138824f03660d02057c27f049e116c0d680050349008623980e1004101b60cf8099030a097c127845b07de01ec00c81a7015e06fc08f80051e763d040368eec837f399c7348e63084e0e920d3c27f034a047c13f81a5000a3d047768027850a122401341a59cce39ac73282cb0ce5067e03d8099034e0694239807b02da067a0d2c18504de09c4127846507be1ebc09681fd02ce06941fb826906e9067e1f7827f033e06b40028e5f08ee37a20cfc18504de09c4127804b033e04120d6cf37077a3a6a0d0c29505ca097203dc3ef00f5056e299843e820b00a40fe84ad025901ee03d8105015f06141378271049e) (ReplayFast.packedGroup 6 0xb41e1809100e2021400785e101223c82038c051001e3c542f280711e21023e06280cd08020afc04740a1800e006a04ecf270bca3c8a048c005005d00b6073802c811300742454083800e00ba034c22904220d92016c091010600b40348083001e01440388330810b003c57c802e80e3003c0384083805e001404e402f805e003c044801b01460984017800f0112006c2f08026805f00bc05180850142393a017c02f00fe02bc06a82230442036c1298082815f1764017807f0b52088c057800103aa0d9c1b28221010206ac0f981d904a60922057c02f0bb201fc07a80ab08460cea055c07f01ea088c0ef81930b520d7405540a3805e176417f80a301ca00ba051c0a30bb6022400d8009010a00bc03f80271e65028e0448275003502260178049005e089c042802f0146178404440a3810a00bc74185db13d239f2050c5e11cb502760508f530bc23d9a044c5dd13d23a42042c085064e00ba042c085005e02242ec854081130ba40174085805e01c40178127005e01a603f806910da17741eb407f816a00e2038c051013e006a034cfbf0bba3ee2017c02f00d2003c0dc80511c7a00bc034800f00a2179471c406980d200bc03f8071029901fe034802f001e02cc265800909cd01c6007800904d501a60178069001e09ac2f285e3040901a6059802f001e132c004807e805f01a401781210bc60d62034c1b900d100be017807301a601a6017876b042900be72585e5005e393a02cc08508a900be0178e4b0166177c2f1902d0886007417c402f9c96177c2f18059005e0e4403480ef206100be184802f205901a672d866d005d01662ef85e3003a408c6a7901e809701cc7da402780120144262401d80b2003c2d3859d0b52009c035801d001e0224034401d80b2003c013801b00be16a42ce85a700d6007403880af0b4a0ba4025900300ce12547bd404b801e0014076816f1c85009e004801d803a01c402c80af0b4e1694025809700a2009c7a18f41029a12c479b402782a6009a04bc00f1e2a3c44044c5e5004d012e057807101120164007804b00363c5402f82e91e42019c24a8ee8809716742cc805100963d8c7ab819b046e3c3427680bf21d63bdc20184951d4d012e04b81750095025e23f844d104a001c84489e307560e0c1ee81551c0502262d280af00b2003c78f8f5500a208dc7b58323087101c602c800f0b4e16640388f1300a23d3404b8f35011205d477f408980b201c42d380af011200747a24089801e3c4c0288f4d0bc201ba038c00900e101e60cd80b080e3016400785a704d9016600e80890b5201e443685a901120f5c2d485a50b4e02bc04480590d3a177407684771d99016602c85a900f202bc2d385a500e2405c809900d0bba165c41580eb09a6037c7c084c1014602e480c4071811201c42d483d680e316a403c80af0b4a01c404485a900f202742ee886c813b0e2c057408980b216a403c80af0b4e16947db8fc31f7e02240768fb88113016400d85a900f23efc2d28fc30b4e3edc057804902a23ed426c85df132d01e602c808900360f0c057809d0b5201642d280891f8611fc2ce8fbd00f23ee478780bd0262116c1a58825211225cc71b40bd80363f0422e82fb0bca027c7da4089811200242d4801d1e4d022603c80af00b202742d285a903960fec09383ab070e116c05e85e50112402a05ec1cb07f60e1c22d83ab055a116c23b82fb00de3e140898ecc813b169c2d48059034501e605785a70b5201e480c80e7096a403203cc01d00b202bc2d285a900f202f404e83b2817b117c7e1409d8bc20e2a03cc0590b5210aa02cc0590b52039c1d14071a056177423b822f00de3b347c280df031901662d485a50b4e02bc2ce80590182404480b80bd20263c9400c901508ba01c480285e5074a01bc12f809c80e301c406380791395030605780190b5216742d2815f0b4e01640608e591cae37f422e881f05f6208c2f285dd109e392c72a842f12c103062d285a9075e0304167847f13c61ff48698877096e3eb2060c5a50b520bac1518279059e0ebc23f80f880b3006402c80c12062409c81780c31cad03060608f311e663cac6fe80c388fe178423040c188ba04440028e5a80b340647928059202902f679285dd00de134c00c8829202a097c25f402d805a09cc08a40af8b5202bc05e80051ca102f62d480af1e5102ee4e0807c815f007400785a50402003c2d3859d017a11ec013831f00a202ec05740bd801e167405e843500a200247a78f611eb20a0477840bd801e125411e801a8177003c0dc81431fc902c60cc8e70815f003c02881b91f9a17947f340a38b32134c0ba9004813b20a426940978bc6016a036c47d00b604cc23e805b001e01a671c800f0895018627882ab1c89016e01380612162016a030c027001e0176858801a80b7016c0204027804e0f8c020c00f06ad009e0138041047a0fc402b89b7000e0144004809700ba380a025c4eb00d901060258027001e05b420b83f100d2028c2f7809d008202e4136800f02de0182051c00f04da003c0514041801e0104723404b87e2009c0578417009502be007841704da003c06e806901470e8411f8067048d01a60078434809726dc028823d000e0024130805d1bed009e184804b004d01060078240804f009c003802700ae010400480968083003c004808d1c02)) (q (ReplayFast.packedGroup 6 0x284127818508b6097c0708021001e0094032832b000a26440724021804a0082014c101004a00a400b8099007a3edc71b8005005500f601c8029820200b400b8027007a00940148fd300563dc471c80cf008100a600b802d0265009e014804506120f7c0c28027051a09c4028813f009e025418c83b905b204340fe4051808a0614138828d0b4a10ec02c829702090116012806d07c200e601289d4804f124c2328454804b01cc013802505260a2c124825a804f16a40128293051609c400684510542043a012c5a90b2209640da844900720004137802306c600c4114815b031e058410440238b2200e42d481ab03d204b2010c00706fd007e211914309be1032003c007005a008c239807301b1001e00f8025000e005c0108fb4804b005c0994007802e04cc0138017000e16c4007808302da0ed40124007802e0e5c0078fcd000e398a021c279018d00f604c801708dd009e0138099002e00b479a8099002e009c016800f00123f1a013c01f004d00c61719140801b010c14d8129010a0032013c0991e4a110c010800901d900967da8fcd1fa6022c71c40239a9e009401380e302b60e5c011801b020e00f2011c0231a9e009c071815b037200c40298107072e00f60e58099029100c602880ea8057025c78740278bd2245c16f871f061e021a012c03d004a137c1278465004e060c1fa8665070601ec21982e506a60972013c023004a137c12785e9089e0dec0e9807b025a059c1fa837501d2061c1218194804716a46a740178062005c0038023001237da011c0450046032c24a803a804700c400380991c02002401840178062002400380a900060144022800f02da026401383091c16008c2578e09002e02cc382805f11420b2405184f1005500c60018045001e08dc216801b00be0b2404f83090062016c0028f1d1e4211ac78d405b9c86018472440458426000c007816d01320984031402b846e10b2001c02b0006108c02280010056000c2f980f5067602aa022c00300560e7c2f98223044201140b5814f03b1011600185a904460204015839f03e607dc022812c80b3099424c848c808b00ac00185f300d100ae03f80038006084c0158019046e03e4216402b8056000e00181eb017500ae01589d503d6011410983a300363e64276809d092a12047b7402b8142016422e89d504260e8c02d802b00363efc02f809b0592085c195405b81c6008a02cc05b00b20caa02dc9d5008a17dc6fe805b0f9e01c41a88fc280b7011410983a31e560ebc069804109021d6c7758ab701be260202cc04504260e8c218828f00ce26041fe838f1dd5011607884af03d6275415a4037896a0caa001c09901e2084c1d1805b016200dc22b84590006103c20e836a8007115c233822709ae037401983090be6011439b80f70005011637c83110c3e1f8a01bc991006e089c26b805f09b21bdc27e805908e202bc1fe80d702c6011407940af872a426405740d7844e135c0198311049607ec06b405988aa016420c810681630c24050832b0162207410983a3022a016c26b805f059224f408b800701a611c422c84d902fe044a08bcf2b001207d47de411584260e8c02d84d703ea37f40048e36822707d40fd8fbe812f0e2404b407b8bce01ea018c033006104361b081b0821726dc13640ab8be602aa084c3090111040e00783a281ff015c00d40fd800a3cea075c0990d39014e3b580ea806300c416383fb0a1207ec20c805281f700742b840f980de0e8a064c4ed019103c60f581a281df214c79240ed80fa02647db400d801a00e2075c02f00b60e8a074c1370c42276a072ce53017e3962071cd4f0b520224010810a816b120405a40e181c63cc412f83090142093c22d80bf1e56038418480a100ca264479940e3861202841da8f2d00ca037479940e180423cb206dc0cd074503664ea83e0809f0fdc0c8804e81af0aa43d8814a80b703344c0402d805a016a06ac02d2175034e0168460819b00b423b40cb805a0ef2064c02d132d01be016806e818f00b43f340c5805a0aca060c02d01f902fe01683a4817b00b41e340b9805a03c205ac02d12b902ce01690c2816300b483f40af805a0f3a051c02d0dd9028672b80051e5d00fe016803e80cb0614032824e813b00b44a5406d805a01b2048c00f1ca102161388273012207bc042825c812700b41174083805a41ea038c02d071501060168596807700b401d804100e201b40414071812200e2020c041007600e421183090b4606bc88981cd00e20e741cc822b04e20602038c2a5080a1b4201dc03b00830104041403b80720c240c28271007601c40f7873b035500ee0168039030a093c22d825f0612027401d8093037619cc050801f1dc10286427896102b902766f880051d4502460d78070810b087c19b81ab0351020e1be803b08e63b24065803b1d9e0c2476582db037501c6211829b025206a400c825d043e129c0f7403b8ed603744c8802f1d9a3b1c1848ecb005a00ec00d824f08b6032c1d2403b933e00be0078051003500b6016801f010600bc093802c805f00bc003803b0bc201c401680e91f89020e01d85e500e20c54017403b805e020c050803b078600b2041c03b01a600b201dccdf007601c40178005013900ee041803b010a01c42ec82ff1f7102160e8802c807700ec1e2802c80e300bc003800f0036) (q (ReplayFast.packedGroup 5 0x4611a832a801b001c004802d000226340388009005a0004169400b800e003c794800180e6000400b8031001a01cc0b4800b02d50006006801100021122008c007003900360398293005d002e00481e102c2009412a40098012001c07d4009800e04f40058009000600840078015001a009c4c0400d8042002400180930166434c00c800d003e004414c814704e209740098167011e0cd40d5401388460584009401580ae002c01180150042003c725402380160084002800f098e3c8a010c0070012000c2d8813300e6012c00d801d091601ac7ea806d1fa6030c01140098266002402e4015898e37a2004c033002a04ac0c48021000a0022010ce5f00de38a2005c13300163f340078021000603f401440218042024c7c5402182663f340078021002213240f38fb100de410a005c02b001604cc07f8033801e0ca2005c1330016012c00d82f11e2201b400280228017003c4c082f10006423c007800b01263dfa015c01700e500a6099804b1c961284731401f9f223e3c40f8eec8007042c00389710006039c05340038052000c00f802f052600ac00082590063001c017829306c60d7c263801d0452063c09a8209006201341d88047070d00ae0c4802a805f108c1188271081900a6003800f201e039c1d18007001e022401b4003800e25c407380a7001e000c00b801900aa02840178f81096a0cac26f8f25068211743d7803f005100be0078017006e015426f81a1068100ae1f380c4802f06bc2c68423002e043a012c2c901a9000e001800f0215008e0118025001e098471e4025804a00ac01780c90752003c216402f804a00ac01980ad001e38ec73c811901a224f403c402b805a003c2224025801e0232011c007004616c4012802b005a01240178c5b1cc210dc020847f0eb620ac4f183950696113425c84210a8a1464097402b898e393400384c71ca200d484880931c25009601584c71cb1008e263802500463964015c02d009239a2011c3c100d6008c016802f000e00ac0248e60805f012472e402b808211fc05281328047001c0118e4c8053405c016903c804b001c0078e4d1cb2008e0388e508043000c8044017852601cc03a82290045002679b806f1df9001e184802b004a0084017800702b2005c0048157005202dc0e380431e75002601d8039000e032c004802b002e3cda01dc021007500e604c8017005601dc003402b805a0092014c009000d009601c80078042006c0078025000e0e8c4c08099019a03ba003c02100360094184827b001e06e419580a1000e061405b824f04be116c03280c120561af4812402781ce036a010c4170612009c0128029001e) (ReplayFast.packedGroup 3 0x40168008800300044ea8005000600040088103001e003406e8036800b001c001800f00023944002800b0005004613d800c80070024016801b2162001c0008f0f00fa0044050845d0036000c05a80b91ede037c1f48f9909da0e8a008c0070002003413d83a300fa04247e284eb076a0fe2006c011001a01740014011801a000c183801900020034001800f014200441c18387139a0eac22d80150aee004a00ac007001e0004810901d017e121405e40138002003c195838708b604440814011801a0f74008857700050046003800f0002040c008896b0121)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34934 : (runProg 6 (evenMask 217) (s34934,get4 s34934 0) p34934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [15] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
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
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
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
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h57 h68 h70 h73 h74 h89 h98 h114 h119 h121
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u6 := (R u70 Z247 70)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s34934 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3651,Z7565,(R u65 Z24 65)⟩,⟨(R u70 Z1137 70),Z5059,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1988,Z5834,Z1988,Z1988⟩,⟨Z2749,(R (R Z6755 u68 68) u74 74),Z2749,Z2749⟩⟩,⟨⟨Z353,Z3849,Z353,Z353⟩,⟨Z1378,Z5216,Z1378,Z1378⟩,⟨Z2204,Z6108,Z2204,Z2204⟩,⟨Z2985,(R Z6861 u68 68),Z2985,Z2985⟩⟩,⟨⟨(R Z666 u73 73),Z4820,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1533 32),Z5371,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2335,Z6270,Z2335,Z2335⟩,⟨(R Z3157 u121 121),(R Z7194 u74 74),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z970,Z4952,Z970,Z970⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5649,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2474 112),Z6468,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3427,Z7323,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z158,Z3684,Z7616,Z158⟩,⟨Z1186,Z5083,Z1186,Z1186⟩,⟨(R u48 Z2035 48),Z5865,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2776,(R Z6776 u68 68),Z2776,Z2776⟩⟩,⟨⟨(R u2 Z473 2),Z3870,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨Z1411,Z5257,Z1411,Z1411⟩,⟨Z2231,Z6142,Z2231,Z2231⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7047 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z736,Z4877,Z736,Z736⟩,⟨(R u32 Z1575 32),Z5408,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2359 48),Z6313,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3206,(R Z7214 u74 74),Z3206,Z3206⟩⟩,⟨⟨Z1002,Z4979,Z1002,Z1002⟩,⟨Z1809,Z5697,Z1809,Z1809⟩,⟨(R u113 Z2604 113),Z6584,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3460,Z7405,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u70 Z282 70),Z3756,Z7660,(R u70 Z282 70)⟩,⟨(R u96 Z1229 96),Z5142,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2076 112),(R Z5960 u68 68),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u119 Z2827 119),(R Z6800 u68 68),(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨Z557,Z4736,Z557,Z557⟩,⟨(R u96 Z1452 96),Z5287,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2260 48),(R Z6176 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3060,Z7092,Z3060,Z3060⟩⟩,⟨⟨Z773,Z4916,Z773,Z773⟩,⟨(R u96 Z1607 96),Z5484,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2401,Z6346,Z2401,Z2401⟩,⟨Z3264,(R Z7236 u74 74),Z3264,Z3264⟩⟩,⟨⟨(R Z1040 u68 68),Z5006,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1871,Z5744,Z1871,Z1871⟩,⟨(R (R Z2652 u50 50) u51 51),Z6636,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3521,Z7498,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3799,Z7775,(R (R Z323 u3 3) u5 5)⟩,⟨Z1324,Z5186,Z1324,Z1324⟩,⟨(R Z2161 u34 34),(R Z5996 u68 68),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z2866,(R Z6822 u68 68),Z2866,Z2866⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z4763,(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨(R u89 Z1503 89),Z5334,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2305,(R Z6212 u74 74),Z2305,Z2305⟩,⟨Z3115,Z7158,Z3115,Z3115⟩⟩,⟨⟨Z920,Z4936,Z920,Z920⟩,⟨(R u96 Z1644 96),Z5541,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2433 112),Z6404,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3333,(R Z7277 u74 74),Z3333,Z3333⟩⟩,⟨⟨Z1095,Z5031,Z1095,Z1095⟩,⟨Z1932,Z5777,Z1932,Z1932⟩,⟨(R u49 Z2698 49),(R (R Z6731 u68 68) u74 74),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3591,Z7537,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z3661,Z7572,(R u2 (R u1 Z43 1) 2)⟩,⟨(R u70 Z1141 70),Z5063,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R Z2002 u55 55),Z5849,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z2756 u50 50),(R (R Z6759 u68 68) u74 74),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨(R Z374 u6 6),Z3857,(R Z374 u6 6),(R Z374 u6 6)⟩,⟨(R Z1383 u25 25),Z5226,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2209,Z6112,Z2209,Z2209⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z6866 u68 68),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z671,Z4846,Z671,Z671⟩,⟨(R u96 Z1547 96),Z5376,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2341,Z6282,Z2341,Z2341⟩,⟨Z3166,(R Z7199 u74 74),Z3166,Z3166⟩⟩,⟨⟨Z981,Z4966,Z981,Z981⟩,⟨Z1765,Z5669,Z1765,Z1765⟩,⟨(R u112 Z2479 112),Z6476,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3434,Z7335,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3703,Z7624,(R u70 (R u65 Z221 65) 70)⟩,⟨(R u119 Z1192 119),Z5103,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u48 Z2045 48),Z5869,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2783 u114 114),(R Z6781 u68 68),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z512,Z3876,Z512,Z512⟩,⟨(R u32 Z1420 32),Z5261,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2239,Z6146,Z2239,Z2239⟩,⟨Z3034,Z7054,Z3034,Z3034⟩⟩,⟨⟨Z740,Z4887,Z740,Z740⟩,⟨(R u32 Z1579 32),Z5413,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2363 48),Z6318,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3211,(R Z7220 u74 74),Z3211,Z3211⟩⟩,⟨⟨Z1015,Z4991,Z1015,Z1015⟩,⟨(R Z1817 u97 97),Z5707,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6598,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,⟨Z3489,Z7417,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3761,Z7665,(R u70 Z289 70)⟩,⟨(R u96 Z1241 96),Z5146,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z5968 u68 68),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u119 Z2831 119),(R Z6805 u68 68),(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨(R Z561 u73 73),Z4745,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1466,Z5298,Z1466,Z1466⟩,⟨(R u112 Z2274 112),(R Z6181 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3078,Z7102,Z3078,Z3078⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4924,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1628 32),Z5496,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2405 48),Z6354,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7260 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5013,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5748,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2672,Z6656,Z2672,Z2672⟩,⟨Z3527,Z7504,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z334,Z3816,Z334,Z334⟩,⟨(R Z1330 u25 25),Z5192,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u98 Z2170 98),(R Z6008 u68 68),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u119 Z2873 119),(R Z6827 u68 68),(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z628,Z4778,Z628,Z628⟩,⟨(R u89 Z1510 89),Z5342,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2311,(R Z6228 u74 74),Z2311,Z2311⟩,⟨(R Z3126 u57 57),(R Z7174 u74 74),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4940,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1648 96),Z5574,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2437 112),Z6420,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3341,(R Z7290 u74 74),Z3341,Z3341⟩⟩,⟨⟨(R Z1119 u6 6),Z5036,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R u98 Z1951 98),Z5784,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u113 Z2712 113),(R Z6736 u68 68),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3614,Z7541,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z3668,Z7599,(R u65 Z128 65)⟩,⟨Z1159,Z5067,Z1159,Z1159⟩,⟨(R u119 Z2015 119),Z5855,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R Z2760 u50 50),(R Z6765 u68 68),(R Z2760 u50 50),(R Z2760 u50 50)⟩⟩,⟨⟨(R Z379 u6 6),Z3861,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨Z1395,Z5236,Z1395,Z1395⟩,⟨Z2217,Z6120,Z2217,Z2217⟩,⟨Z2999,(R Z6877 u68 68),Z2999,Z2999⟩⟩,⟨⟨(R Z693 u6 6),Z4854,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u96 Z1557 96),Z5381,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2345,Z6292,Z2345,Z2345⟩,⟨Z3176,(R Z7203 u74 74),Z3176,Z3176⟩⟩,⟨⟨(R Z985 u81 81),Z4970,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5683,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2484 112),Z6488,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3443,Z7341,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3710,Z7631,(R u65 Z231 65)⟩,⟨(R u32 Z1206 32),Z5122,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2058 112),Z5883,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u119 Z2816 119),(R Z6790 u68 68),(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨Z531,Z3880,Z531,Z531⟩,⟨(R u32 Z1431 32),Z5265,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2243 48),Z6160,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3046 u121 121),Z7068,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z746,Z4901,Z746,Z746⟩,⟨(R u96 Z1599 96),Z5417,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2377 112),Z6326,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3236 u55 55),(R Z7225 u74 74),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z1022,Z4995,Z1022,Z1022⟩,⟨(R Z1844 u34 34),Z5714,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2628,Z6608,Z2628,Z2628⟩,⟨Z3503,Z7428,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z3765,Z7670,(R u70 (R Z296 u66 66) 70)⟩,⟨(R u96 Z1247 96),Z5164,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z5977 u68 68),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R u119 Z2835 119),(R Z6811 u68 68),(R u119 Z2835 119),(R u119 Z2835 119)⟩⟩,⟨⟨Z574,Z4753,Z574,Z574⟩,⟨Z1481,Z5306,Z1481,Z1481⟩,⟨(R u112 Z2281 112),(R Z6186 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3101,Z7115,Z3101,Z3101⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4928,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1633 32),Z5505,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2409 48),Z6372,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7266 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5017,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1899,Z5752,Z1899,Z1899⟩,⟨(R Z2676 u114 114),Z6672,(R Z2676 u114 114),(R Z2676 u114 114)⟩,⟨Z3533,Z7509,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z344,Z3827,Z344,Z344⟩,⟨(R u89 Z1338 89),Z5196,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2189,(R Z6020 u68 68),Z2189,Z2189⟩,⟨Z2959,(R Z6850 u68 68),Z2959,Z2959⟩⟩,⟨⟨Z646,Z4784,Z646,Z646⟩,⟨Z1519,Z5359,Z1519,Z1519⟩,⟨Z2315,Z6236,Z2315,Z2315⟩,⟨Z3133,(R Z7181 u74 74),Z3133,Z3133⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4944,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1652 96),Z5582,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2459 48),Z6432,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3392,Z7308,Z3392,Z3392⟩⟩,⟨⟨Z1125,Z5049,Z1125,Z1125⟩,⟨(R u70 Z1959 70),Z5788,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z6745 u68 68),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,⟨Z3618,Z7546,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z3675,Z7604,(R u2 Z152 2)⟩,⟨(R Z1173 u55 55),Z5071,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2021,Z5861,Z2021,Z2021⟩,⟨Z2768,(R Z6771 u68 68),Z2768,Z2768⟩⟩,⟨⟨(R Z404 u68 68),Z3866,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u89 Z1400 89),Z5252,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2227,Z6136,Z2227,Z2227⟩,⟨Z3018,(R Z7040 u74 74),Z3018,Z3018⟩⟩,⟨⟨(R u70 Z706 70),Z4865,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u96 Z1561 96),Z5394,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2349 48),Z6298,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3182,(R Z7209 u74 74),Z3182,Z3182⟩⟩,⟨⟨Z992,Z4974,Z992,Z992⟩,⟨Z1797,Z5693,Z1797,Z1797⟩,⟨(R u113 Z2511 113),Z6574,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3452,Z7398,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3724,Z7655,(R u65 Z238 65)⟩,⟨(R u32 Z1216 32),Z5138,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2070 112),Z5934,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u119 Z2820 119),(R Z6794 u68 68),(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3884,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1445 96),Z5272,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2253 48),Z6168,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3051 u121 121),Z7082,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z761,Z4907,Z761,Z761⟩,⟨(R u96 Z1603 96),Z5448,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2387 112),Z6338,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u119 Z3252 119),(R Z7231 u74 74),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R Z1036 u68 68),Z5000,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1852,Z5738,Z1852,Z1852⟩,⟨Z2648,Z6624,Z2648,Z2648⟩,⟨Z3514,Z7493,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z308,Z3773,Z7681,Z308⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5178,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R Z5982 u68 68),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R u119 Z2839 119),(R Z6816 u68 68),(R u119 Z2839 119),(R u119 Z2839 119)⟩⟩,⟨⟨Z591,Z4759,Z591,Z591⟩,⟨(R Z1489 u25 25),Z5310,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2295,(R Z6202 u74 74),Z2295,Z2295⟩,⟨Z3107,Z7142,Z3107,Z3107⟩⟩,⟨⟨Z883,Z4932,Z883,Z883⟩,⟨(R u32 Z1638 32),Z5526,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2429 112),Z6396,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3324,(R Z7272 u74 74),Z3324,Z3324⟩⟩,⟨⟨(R Z1090 u81 81),Z5021,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R Z1922 u97 97),Z5765,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2681,Z6688,Z2681,Z2681⟩,⟨Z3566,Z7532,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z349,Z3831,Z349,Z349⟩,⟨Z1360,Z5202,Z1360,Z1360⟩,⟨Z2198,(R Z6028 u68 68),Z2198,Z2198⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6855 u68 68),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z654,Z4807,Z654,Z654⟩,⟨(R u32 Z1523 32),Z5364,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2327,Z6260,Z2327,Z2327⟩,⟨(R Z3152 u121 121),(R Z7188 u74 74),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4948,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1656 96),Z5597,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2466 48),Z6458,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3397,Z7314,Z3397,Z3397⟩⟩,⟨⟨(R u70 Z1129 70),Z5055,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨(R u98 (R u70 Z1968 70) 98),Z5825,(R u98 (R u70 Z1968 70) 98),(R u98 (R u70 Z1968 70) 98)⟩,⟨(R u113 Z2726 113),(R (R Z6749 u68 68) u74 74),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3644,Z7551,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z3654,Z7566,(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,⟨(R u70 Z1138 70),Z5060,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1990,Z5835,Z1990,Z1990⟩,⟨Z2750,(R (R Z6756 u68 68) u74 74),Z2750,Z2750⟩⟩,⟨⟨Z359,Z3852,Z359,Z359⟩,⟨Z1379,Z5217,Z1379,Z1379⟩,⟨Z2205,Z6109,Z2205,Z2205⟩,⟨Z2988,(R Z6862 u68 68),Z2988,Z2988⟩⟩,⟨⟨(R Z667 u73 73),Z4827,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1534 32),Z5372,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2338,Z6272,Z2338,Z2338⟩,⟨Z3158,(R Z7195 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z971,Z4956,Z971,Z971⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5652,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2475 112),Z6470,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3428,Z7326,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z159,Z3697,Z7617,Z159⟩,⟨(R u119 Z1187 119),Z5091,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R u48 Z2038 48),Z5866,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2780,(R Z6777 u68 68),Z2780,Z2780⟩⟩,⟨⟨(R u2 Z474 2),Z3873,(R u2 Z474 2),(R u2 Z474 2)⟩,⟨Z1413,Z5258,Z1413,Z1413⟩,⟨Z2236,Z6143,Z2236,Z2236⟩,⟨Z3030,(R Z7050 u74 74),Z3030,Z3030⟩⟩,⟨⟨Z737,Z4878,Z737,Z737⟩,⟨(R u32 Z1576 32),Z5409,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2360 48),Z6314,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3207,(R Z7215 u74 74),Z3207,Z3207⟩⟩,⟨⟨Z1004,Z4981,Z1004,Z1004⟩,⟨(R Z1812 u97 97),Z5702,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2605 113),Z6592,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3462,Z7409,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u70 Z283 70),Z3758,Z7661,(R u70 Z283 70)⟩,⟨(R u96 Z1232 96),Z5143,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2083,(R (R Z5962 u68 68) u74 74),Z2083,Z2083⟩,⟨(R u119 Z2828 119),(R Z6801 u68 68),(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨Z558,Z4737,Z558,Z558⟩,⟨(R u96 Z1456 96),Z5288,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2261 48),(R Z6178 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3061,Z7093,Z3061,Z3061⟩⟩,⟨⟨Z774,Z4921,Z774,Z774⟩,⟨(R u96 Z1608 96),Z5486,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2402 48),Z6348,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7237 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z1041 u68 68),Z5007,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1873,Z5745,Z1873,Z1873⟩,⟨Z2660,Z6646,Z2660,Z2660⟩,⟨Z3522,Z7499,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3800,Z7798,(R (R Z326 u3 3) u5 5)⟩,⟨Z1327,Z5187,Z1327,Z1327⟩,⟨(R Z2162 u34 34),(R Z5998 u68 68),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u119 Z2867 119),(R Z6823 u68 68),(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨Z618,Z4766,Z618,Z618⟩,⟨(R u89 Z1504 89),Z5336,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2306,(R Z6216 u74 74),Z2306,Z2306⟩,⟨Z3119,Z7160,Z3119,Z3119⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4937,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1645 96),Z5547,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2434 112),Z6414,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3335,(R Z7282 u74 74),Z3335,Z3335⟩⟩,⟨⟨Z1102,Z5033,Z1102,Z1102⟩,⟨(R (R Z1946 u6 6) u34 34),Z5778,(R (R Z1946 u6 6) u34 34),(R (R Z1946 u6 6) u34 34)⟩,⟨(R u49 Z2699 49),(R Z6732 u68 68),(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3593,Z7538,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3663,Z7576,(R u65 Z125 65)⟩,⟨Z1143,Z5064,Z1143,Z1143⟩,⟨(R u119 Z2009 119),Z5852,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R Z2757 u50 50),(R (R Z6761 u68 68) u74 74),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R Z375 u6 6),Z3858,(R Z375 u6 6),(R Z375 u6 6)⟩,⟨(R u89 Z1388 89),Z5230,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2210,Z6114,Z2210,Z2210⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z6867 u68 68),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z677,Z4848,Z677,Z677⟩,⟨(R u96 Z1548 96),Z5377,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2342,Z6284,Z2342,Z2342⟩,⟨Z3167,(R Z7200 u74 74),Z3167,Z3167⟩⟩,⟨⟨Z982,Z4967,Z982,Z982⟩,⟨Z1770,Z5671,Z1770,Z1770⟩,⟨(R u112 Z2480 112),Z6482,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3436,Z7337,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3704,Z7625,(R u70 (R u65 Z225 65) 70)⟩,⟨(R u119 Z1193 119),Z5104,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2047 48),Z5870,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2785 u114 114),(R Z6784 u68 68),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z518,Z3877,Z518,Z518⟩,⟨(R u32 Z1425 32),Z5262,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2240,Z6148,Z2240,Z2240⟩,⟨Z3035,Z7056,Z3035,Z3035⟩⟩,⟨⟨Z741,Z4896,Z741,Z741⟩,⟨(R u32 Z1580 32),Z5414,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2364 48),Z6320,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R Z3233 u55 55),(R Z7221 u74 74),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z1016,Z4992,Z1016,Z1016⟩,⟨Z1818,Z5711,Z1818,Z1818⟩,⟨(R u113 Z2615 113),Z6600,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3498,Z7418,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u70 Z293 70),Z3762,Z7666,(R u70 Z293 70)⟩,⟨(R u96 Z1242 96),Z5147,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z5970 u68 68),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u119 Z2832 119),(R Z6806 u68 68),(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨(R Z562 u73 73),Z4746,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨Z1475,Z5303,Z1475,Z1475⟩,⟨(R u112 Z2275 112),(R Z6182 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3080,Z7104,Z3080,Z3080⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4925,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1629 32),Z5497,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2406 48),Z6356,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7262 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z1064 u17 17),Z5014,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨(R (R Z1894 u5 5) u33 33),Z5749,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2673,Z6664,Z2673,Z2673⟩,⟨Z3528,Z7505,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z336,Z3817,Z336,Z336⟩,⟨(R Z1332 u25 25),Z5193,(R Z1332 u25 25),(R Z1332 u25 25)⟩,⟨(R u98 Z2176 98),(R Z6012 u68 68),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z2892,(R Z6828 u68 68),Z2892,Z2892⟩⟩,⟨⟨Z634,Z4779,Z634,Z634⟩,⟨(R u89 Z1511 89),Z5353,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2312,(R Z6230 u74 74),Z2312,Z2312⟩,⟨(R Z3127 u57 57),(R Z7175 u74 74),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4941,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1649 96),Z5576,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2456 48),Z6422,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3384,(R Z7292 u74 74),Z3384,Z3384⟩⟩,⟨⟨(R Z1121 u6 6),Z5042,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R u70 Z1954 70),Z5785,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨(R u113 Z2713 113),(R Z6740 u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3615,Z7543,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z3670,Z7600,(R u65 Z129 65)⟩,⟨Z1160,Z5068,Z1160,Z1160⟩,⟨Z2018,Z5856,Z2018,Z2018⟩,⟨Z2762,(R Z6766 u68 68),Z2762,Z2762⟩⟩,⟨⟨(R u70 Z382 70),Z3862,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u89 Z1397 89),Z5242,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2218,Z6122,Z2218,Z2218⟩,⟨Z3005,(R Z6881 u68 68),Z3005,Z3005⟩⟩,⟨⟨(R Z695 u6 6),Z4857,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u96 Z1558 96),Z5389,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2346,Z6294,Z2346,Z2346⟩,⟨Z3179,(R Z7206 u74 74),Z3179,Z3179⟩⟩,⟨⟨(R Z986 u81 81),Z4971,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5684,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2485 112),Z6490,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3445,Z7342,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3716,Z7652,(R u65 Z232 65)⟩,⟨(R u32 Z1209 32),Z5127,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2061 112),(R Z5887 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u119 Z2817 119),(R Z6791 u68 68),(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3881,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1432 32),Z5266,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2247 48),Z6162,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3047 u121 121),Z7073,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z747,Z4903,Z747,Z747⟩,⟨(R u96 Z1600 96),Z5427,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2378 112),Z6328,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u119 Z3248 119),(R Z7226 u74 74),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z1024,Z4996,Z1024,Z1024⟩,⟨(R u98 Z1845 98),Z5720,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2645,Z6612,Z2645,Z2645⟩,⟨Z3505,Z7460,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u70 (R Z298 u66 66) 70),Z3767,Z7671,(R u70 (R Z298 u66 66) 70)⟩,⟨(R u89 Z1281 89),Z5166,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z5978 u68 68),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u119 Z2836 119),(R Z6812 u68 68),(R u119 Z2836 119),(R u119 Z2836 119)⟩⟩,⟨⟨Z586,Z4754,Z586,Z586⟩,⟨Z1482,Z5307,Z1482,Z1482⟩,⟨(R u112 Z2285 112),(R Z6188 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3103,Z7117,Z3103,Z3103⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4929,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1634 32),Z5506,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2410 48),Z6376,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3318,(R Z7267 u74 74),Z3318,Z3318⟩⟩,⟨⟨Z1070,Z5018,Z1070,Z1070⟩,⟨Z1912,Z5760,Z1912,Z1912⟩,⟨(R Z2677 u114 114),Z6680,(R Z2677 u114 114),(R Z2677 u114 114)⟩,⟨Z3534,Z7510,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z345,Z3828,Z345,Z345⟩,⟨(R u89 Z1342 89),Z5197,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2192,(R Z6022 u68 68),Z2192,Z2192⟩,⟨Z2962,(R Z6851 u68 68),Z2962,Z2962⟩⟩,⟨⟨Z647,Z4793,Z647,Z647⟩,⟨(R u32 Z1520 32),Z5360,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2316,Z6244,Z2316,Z2316⟩,⟨Z3134,(R Z7183 u74 74),Z3134,Z3134⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4945,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1653 96),Z5583,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2461 48),Z6440,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3393,Z7311,Z3393,Z3393⟩⟩,⟨⟨Z1126,Z5050,Z1126,Z1126⟩,⟨(R u70 Z1960 70),Z5813,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R u119 (R u113 Z2720 113) 119),(R Z6746 u68 68),(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩,⟨Z3619,Z7547,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z153 2),Z3677,Z7607,(R u2 Z153 2)⟩,⟨Z1175,Z5072,Z1175,Z1175⟩,⟨(R u119 Z2022 119),Z5862,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2769,(R Z6772 u68 68),Z2769,Z2769⟩⟩,⟨⟨(R u2 Z470 2),Z3867,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R u89 Z1401 89),Z5253,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2228,Z6138,Z2228,Z2228⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7041 u74 74),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z720 u74 74),Z4871,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1572,Z5404,Z1572,Z1572⟩,⟨(R u48 Z2350 48),Z6300,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3184,(R Z7210 u74 74),Z3184,Z3184⟩⟩,⟨⟨Z993,Z4976,Z993,Z993⟩,⟨Z1798,Z5694,Z1798,Z1798⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),Z6576,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121)⟩,⟨Z3454,Z7402,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3733,Z7657,(R u65 Z239 65)⟩,⟨(R u32 Z1218 32),Z5139,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2071 112),Z5943,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u119 Z2821 119),(R Z6797 u68 68),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z546,Z3885,Z546,Z546⟩,⟨(R u96 Z1446 96),Z5274,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2254 48),(R Z6170 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3052,Z7086,Z3052,Z3052⟩⟩,⟨⟨Z768,Z4910,Z768,Z768⟩,⟨(R u96 Z1604 96),Z5453,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2388 112),Z6340,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u119 Z3255 119),(R Z7232 u74 74),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z1037,Z5001,Z1037,Z1037⟩,⟨(R u98 Z1856 98),Z5741,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6626,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3515,Z7494,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z309,Z3774,Z7685,Z309⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5183,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2136,(R Z5983 u68 68),Z2136,Z2136⟩,⟨Z2840,(R Z6817 u68 68),Z2840,Z2840⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z4760,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨(R u89 Z1497 89),Z5312,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2300,(R Z6204 u74 74),Z2300,Z2300⟩,⟨Z3108,Z7145,Z3108,Z3108⟩⟩,⟨⟨Z894,Z4933,Z894,Z894⟩,⟨(R u32 Z1640 32),Z5529,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2430 112),Z6398,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3326,(R Z7273 u74 74),Z3326,Z3326⟩⟩,⟨⟨(R Z1091 u81 81),Z5028,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1923 u97 97),Z5774,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u49 Z2686 49),Z6704,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3572,Z7533,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z350,Z3832,Z350,Z350⟩,⟨Z1368,Z5203,Z1368,Z1368⟩,⟨Z2201,(R Z6102 u74 74),Z2201,Z2201⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6856 u68 68),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z658,Z4808,Z658,Z658⟩,⟨(R u32 Z1530 32),Z5368,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2332,Z6262,Z2332,Z2332⟩,⟨(R Z3153 u121 121),(R Z7189 u74 74),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z967,Z4949,Z967,Z967⟩,⟨(R u96 Z1657 96),Z5603,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2471 48),Z6460,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3399,Z7318,Z3399,Z3399⟩⟩,⟨⟨(R u70 Z1131 70),Z5056,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u98 (R u70 Z1969 70) 98),Z5827,(R u98 (R u70 Z1969 70) 98),(R u98 (R u70 Z1969 70) 98)⟩,⟨Z2734,(R (R Z6750 u68 68) u74 74),Z2734,Z2734⟩,⟨Z3645,Z7559,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z3656,Z7569,(R u2 (R u1 Z37 1) 2)⟩,⟨Z1139,Z5061,Z1139,Z1139⟩,⟨Z1992,Z5836,Z1992,Z1992⟩,⟨Z2754,(R (R Z6757 u68 68) u74 74),Z2754,Z2754⟩⟩,⟨⟨Z360,Z3854,Z360,Z360⟩,⟨Z1380,Z5224,Z1380,Z1380⟩,⟨Z2206,Z6110,Z2206,Z2206⟩,⟨Z2991,(R Z6863 u68 68),Z2991,Z2991⟩⟩,⟨⟨(R Z669 u73 73),Z4833,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1535 32),Z5374,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2339,Z6274,Z2339,Z2339⟩,⟨Z3163,(R Z7196 u74 74),Z3163,Z3163⟩⟩,⟨⟨Z972,Z4958,Z972,Z972⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5658,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2476 112),Z6472,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3432,Z7330,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z160,Z3699,Z7618,Z160⟩,⟨Z1188,Z5097,Z1188,Z1188⟩,⟨(R u48 Z2039 48),Z5867,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2781 u114 114),(R Z6778 u68 68),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z475,Z3874,Z475,Z475⟩,⟨(R u32 Z1414 32),Z5259,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2237,Z6144,Z2237,Z2237⟩,⟨Z3031,(R Z7051 u74 74),Z3031,Z3031⟩⟩,⟨⟨Z738,Z4881,Z738,Z738⟩,⟨(R u32 Z1577 32),Z5410,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2361 48),Z6315,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3208,(R Z7218 u74 74),Z3208,Z3208⟩⟩,⟨⟨Z1005,Z4983,Z1005,Z1005⟩,⟨(R Z1814 u97 97),Z5704,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6594,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,⟨Z3465,Z7410,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u70 Z287 70),Z3759,Z7662,(R u70 Z287 70)⟩,⟨(R u96 Z1235 96),Z5144,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2084,(R (R Z5964 u68 68) u74 74),Z2084,Z2084⟩,⟨(R u119 Z2829 119),(R Z6803 u68 68),(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨(R Z559 u73 73),Z4740,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u96 Z1457 96),Z5290,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2269 112),(R Z6179 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3075,Z7100,Z3075,Z3075⟩⟩,⟨⟨Z775,Z4922,Z775,Z775⟩,⟨Z1624,Z5487,Z1624,Z1624⟩,⟨(R u48 Z2403 48),Z6350,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7257 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1042,Z5010,Z1042,Z1042⟩,⟨Z1879,Z5746,Z1879,Z1879⟩,⟨Z2664,Z6648,Z2664,Z2664⟩,⟨Z3524,Z7500,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z332,Z3810,Z7802,Z332⟩,⟨(R Z1328 u25 25),Z5189,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u98 Z2164 98),(R Z6000 u68 68),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u119 Z2869 119),(R Z6824 u68 68),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z621,Z4773,Z621,Z621⟩,⟨(R u89 Z1505 89),Z5337,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2307,(R Z6224 u74 74),Z2307,Z2307⟩,⟨Z3120,Z7162,Z3120,Z3120⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4938,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1646 96),Z5548,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2435 112),Z6416,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3337,(R Z7285 u74 74),Z3337,Z3337⟩⟩,⟨⟨Z1104,Z5034,Z1104,Z1104⟩,⟨(R Z1948 u6 6),Z5779,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R u49 Z2700 49),(R Z6734 u68 68),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3595,Z7539,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3665,Z7597,(R u65 Z126 65)⟩,⟨Z1148,Z5065,Z1148,Z1148⟩,⟨Z2010,Z5853,Z2010,Z2010⟩,⟨Z2758,(R (R Z6762 u68 68) u74 74),Z2758,Z2758⟩⟩,⟨⟨(R Z377 u6 6),Z3859,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u89 Z1390 89),Z5231,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2211,Z6116,Z2211,Z2211⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z6868 u68 68),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z678,Z4850,Z678,Z678⟩,⟨(R u96 Z1549 96),Z5379,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2343,Z6288,Z2343,Z2343⟩,⟨Z3168,(R Z7201 u74 74),Z3168,Z3168⟩⟩,⟨⟨(R Z983 u81 81),Z4968,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5679,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2482 112),Z6484,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3437,Z7338,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3706,Z7626,(R u70 (R u65 Z226 65) 70)⟩,⟨(R u119 Z1194 119),Z5110,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u48 Z2048 48),Z5871,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2786 u114 114),(R Z6785 u68 68),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z519,Z3878,Z519,Z519⟩,⟨(R u32 Z1426 32),Z5263,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2241,Z6152,Z2241,Z2241⟩,⟨Z3044,Z7062,Z3044,Z3044⟩⟩,⟨⟨Z742,Z4897,Z742,Z742⟩,⟨(R u32 Z1581 32),Z5415,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2375 112),Z6322,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3234,(R Z7222 u74 74),Z3234,Z3234⟩⟩,⟨⟨Z1017,Z4993,Z1017,Z1017⟩,⟨Z1826,Z5712,Z1826,Z1826⟩,⟨(R u113 Z2616 113),Z6604,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3500,Z7420,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z3763,Z7667,(R u70 (R Z294 u66 66) 70)⟩,⟨(R u96 Z1244 96),Z5152,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z5974 u68 68),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u119 Z2833 119),(R Z6809 u68 68),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R Z564 u73 73),Z4749,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨Z1476,Z5304,Z1476,Z1476⟩,⟨(R u112 Z2279 112),(R Z6184 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3087,Z7105,Z3087,Z3087⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4926,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1631 32),Z5498,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2407 48),Z6368,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7264 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5015,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R (R Z1896 u5 5) u33 33),Z5750,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2674,Z6668,Z2674,Z2674⟩,⟨Z3530,Z7506,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z342,Z3823,Z342,Z342⟩,⟨Z1333,Z5194,Z1333,Z1333⟩,⟨(R u98 Z2179 98),(R Z6017 u68 68),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z2946,(R Z6848 u68 68),Z2946,Z2946⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4780,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1512,Z5355,Z1512,Z1512⟩,⟨Z2313,(R Z6232 u74 74),Z2313,Z2313⟩,⟨(R Z3130 u57 57),(R Z7176 u74 74),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z936,Z4942,Z936,Z936⟩,⟨(R u96 Z1650 96),Z5577,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2457 48),Z6424,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3385,Z7293,Z3385,Z3385⟩⟩,⟨⟨Z1122,Z5044,Z1122,Z1122⟩,⟨(R u98 Z1956 98),Z5786,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u113 Z2714 113),(R Z6741 u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3616,Z7544,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3671,Z7602,(R u65 Z130 65)⟩,⟨Z1165,Z5069,Z1165,Z1165⟩,⟨(R u119 Z2019 119),Z5857,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2763,(R Z6767 u68 68),Z2763,Z2763⟩⟩,⟨⟨(R u70 Z383 70),Z3863,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u89 Z1398 89),Z5243,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2219,Z6124,Z2219,Z2219⟩,⟨Z3006,(R Z6883 u68 68),Z3006,Z3006⟩⟩,⟨⟨(R Z697 u6 6),Z4858,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u96 Z1559 96),Z5391,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2347,Z6296,Z2347,Z2347⟩,⟨Z3180,(R Z7207 u74 74),Z3180,Z3180⟩⟩,⟨⟨(R Z988 u81 81),Z4972,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5686,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2487 112),Z6492,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3446,Z7364,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3719,Z7653,(R u65 Z233 65)⟩,⟨(R u32 Z1210 32),Z5133,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2064 112),Z5895,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u119 Z2818 119),(R Z6792 u68 68),(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3882,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),Z5267,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2248 48),Z6164,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3048 u121 121),Z7075,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z748,Z4904,Z748,Z748⟩,⟨(R u96 Z1601 96),Z5429,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2385 112),Z6330,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3250,(R Z7229 u74 74),Z3250,Z3250⟩⟩,⟨⟨Z1028,Z4997,Z1028,Z1028⟩,⟨(R u98 Z1846 98),Z5727,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2646,Z6620,Z2646,Z2646⟩,⟨Z3506,Z7489,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u70 (R Z299 u66 66) 70),Z3769,Z7672,(R u70 (R Z299 u66 66) 70)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5167,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R Z5980 u68 68),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R u119 Z2837 119),(R Z6813 u68 68),(R u119 Z2837 119),(R u119 Z2837 119)⟩⟩,⟨⟨Z588,Z4755,Z588,Z588⟩,⟨Z1486,Z5308,Z1486,Z1486⟩,⟨(R u112 Z2286 112),(R Z6198 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3104,Z7138,Z3104,Z3104⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4930,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1635 32),Z5507,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2411 48),Z6380,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3320,(R Z7270 u74 74),Z3320,Z3320⟩⟩,⟨⟨Z1071,Z5019,Z1071,Z1071⟩,⟨(R Z1918 u97 97),Z5762,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R Z2678 u114 114),Z6684,(R Z2678 u114 114),(R Z2678 u114 114)⟩,⟨Z3536,Z7511,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z347,Z3829,Z347,Z347⟩,⟨Z1348,Z5198,Z1348,Z1348⟩,⟨Z2193,(R Z6024 u68 68),Z2193,Z2193⟩,⟨Z2965,(R Z6853 u68 68),Z2965,Z2965⟩⟩,⟨⟨Z652,Z4796,Z652,Z652⟩,⟨(R u32 Z1521 32),Z5362,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2318,Z6246,Z2318,Z2318⟩,⟨Z3141,(R Z7185 u74 74),Z3141,Z3141⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4946,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1654 96),Z5585,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2462 48),Z6444,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3394,Z7312,Z3394,Z3394⟩⟩,⟨⟨(R u70 Z1127 70),Z5051,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u98 Z1962 98),Z5815,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u113 Z2724 113),(R Z6747 u68 68),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3620,Z7549,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z154 2),Z3680,Z7612,(R u2 Z154 2)⟩,⟨(R u119 Z1178 119),Z5077,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R u119 Z2023 119),Z5863,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2774,(R Z6773 u68 68),Z2774,Z2774⟩⟩,⟨⟨Z471,Z3868,Z471,Z471⟩,⟨(R u89 Z1402 89),Z5255,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2229,Z6140,Z2229,Z2229⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7045 u74 74),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z724,Z4874,Z724,Z724⟩,⟨(R u32 Z1573 32),Z5405,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2351 48),Z6302,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3189,(R Z7212 u74 74),Z3189,Z3189⟩⟩,⟨⟨Z998,Z4977,Z998,Z998⟩,⟨Z1800,Z5695,Z1800,Z1800⟩,⟨(R u119 (R u113 Z2602 113) 119),Z6580,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,⟨Z3455,Z7403,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3735,Z7658,(R u70 Z276 70)⟩,⟨(R u32 Z1219 32),Z5140,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2073 112),Z5951,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u119 Z2822 119),(R Z6798 u68 68),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z555,Z3886,Z555,Z555⟩,⟨(R u96 Z1450 96),Z5280,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2255 48),(R Z6174 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3054,Z7088,Z3054,Z3054⟩⟩,⟨⟨Z771,Z4911,Z771,Z771⟩,⟨(R u96 Z1605 96),Z5459,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2389 112),Z6342,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u119 Z3257 119),(R Z7233 u74 74),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨(R Z1038 u68 68),Z5002,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u98 Z1858 98),Z5742,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6628,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3517,Z7495,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z310,Z3793,Z7687,Z310⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5184,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2146,(R Z5984 u68 68),Z2146,Z2146⟩,⟨(R Z2864 u55 55),(R Z6820 u68 68),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z4761,(R (R Z613 u68 68) u74 74),(R (R Z613 u68 68) u74 74)⟩,⟨(R u89 Z1498 89),Z5313,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2302,(R Z6206 u74 74),Z2302,Z2302⟩,⟨Z3109,Z7152,Z3109,Z3109⟩⟩,⟨⟨(R u2 Z895 2),Z4934,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨(R u32 Z1642 32),Z5537,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2431 112),Z6400,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3328,(R Z7275 u74 74),Z3328,Z3328⟩⟩,⟨⟨(R Z1093 u81 81),Z5029,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1924,Z5775,Z1924,Z1924⟩,⟨(R u49 Z2687 49),Z6708,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3578,Z7534,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z351,Z3842,Z351,Z351⟩,⟨Z1369,Z5205,Z1369,Z1369⟩,⟨Z2202,(R Z6104 u74 74),Z2202,Z2202⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6858 u68 68),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z660,Z4811,Z660,Z660⟩,⟨(R u32 Z1531 32),Z5369,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2333,Z6264,Z2333,Z2333⟩,⟨(R Z3154 u121 121),(R Z7190 u74 74),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z968,Z4950,Z968,Z968⟩,⟨(R u96 Z1658 96),Z5624,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2472 112),Z6462,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3424,Z7319,Z3424,Z3424⟩⟩,⟨⟨(R u70 Z1133 70),Z5057,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1977,Z5830,Z1977,Z1977⟩,⟨Z2736,(R (R Z6751 u68 68) u74 74),Z2736,Z2736⟩,⟨Z3647,Z7560,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z3660,Z7570,(R u2 (R u1 Z38 1) 2)⟩,⟨(R u70 Z1140 70),Z5062,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R Z1998 u55 55),Z5837,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R Z2755 u50 50),(R (R Z6758 u68 68) u74 74),(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z372,Z3855,Z372,Z372⟩,⟨(R Z1381 u25 25),Z5225,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2208,Z6111,Z2208,Z2208⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z6864 u68 68),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨(R Z670 u73 73),Z4843,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1546 96),Z5375,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2340,Z6276,Z2340,Z2340⟩,⟨Z3165,(R Z7197 u74 74),Z3165,Z3165⟩⟩,⟨⟨Z979,Z4960,Z979,Z979⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5668,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2477 112),Z6474,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3433,Z7334,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z161,Z3701,Z7620,Z161⟩,⟨(R u119 Z1190 119),Z5100,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u48 Z2044 48),Z5868,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2782 u114 114),(R Z6779 u68 68),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨(R u2 Z479 2),Z3875,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨(R u32 Z1419 32),Z5260,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2238,Z6145,Z2238,Z2238⟩,⟨Z3032,(R Z7052 u74 74),Z3032,Z3032⟩⟩,⟨⟨Z739,Z4884,Z739,Z739⟩,⟨(R u32 Z1578 32),Z5411,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2362 48),Z6316,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3210,(R Z7219 u74 74),Z3210,Z3210⟩⟩,⟨⟨Z1014,Z4985,Z1014,Z1014⟩,⟨(R Z1815 u97 97),Z5706,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6596,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,⟨Z3488,Z7414,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u70 Z288 70),Z3760,Z7664,(R u70 Z288 70)⟩,⟨(R u96 Z1238 96),Z5145,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z5966 u68 68),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u119 Z2830 119),(R Z6804 u68 68),(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨(R Z560 u73 73),Z4743,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u96 Z1458 96),Z5293,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2273 112),(R Z6180 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3077,Z7101,Z3077,Z3077⟩⟩,⟨⟨Z777,Z4923,Z777,Z777⟩,⟨(R u32 Z1627 32),Z5495,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2404 48),Z6352,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7258 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1044,Z5011,Z1044,Z1044⟩,⟨Z1885,Z5747,Z1885,Z1885⟩,⟨Z2671,Z6652,Z2671,Z2671⟩,⟨Z3525,Z7503,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z333,Z3813,Z7811,Z333⟩,⟨(R Z1329 u25 25),Z5191,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u98 Z2167 98),(R Z6002 u68 68),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R u119 Z2870 119),(R Z6826 u68 68),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z622,Z4776,Z622,Z622⟩,⟨(R u89 Z1509 89),Z5339,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2310,(R Z6226 u74 74),Z2310,Z2310⟩,⟨Z3121,Z7172,Z3121,Z3121⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4939,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1647 96),Z5573,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2436 112),Z6418,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3339,(R Z7286 u74 74),Z3339,Z3339⟩⟩,⟨⟨(R Z1116 u6 6),Z5035,(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨(R (R Z1950 u6 6) u34 34),Z5780,(R (R Z1950 u6 6) u34 34),(R (R Z1950 u6 6) u34 34)⟩,⟨(R u119 (R u113 Z2708 113) 119),(R Z6735 u68 68),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,⟨Z3613,Z7540,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3666,Z7598,(R u65 Z127 65)⟩,⟨Z1149,Z5066,Z1149,Z1149⟩,⟨(R u119 Z2013 119),Z5854,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R Z2759 u50 50),(R (R Z6763 u68 68) u74 74),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z378,Z3860,Z378,Z378⟩,⟨Z1394,Z5233,Z1394,Z1394⟩,⟨Z2212,Z6118,Z2212,Z2212⟩,⟨(R Z2998 u114 114),(R Z6876 u68 68),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z692 u6 6),Z4852,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u96 Z1556 96),Z5380,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2344,Z6290,Z2344,Z2344⟩,⟨Z3175,(R Z7202 u74 74),Z3175,Z3175⟩⟩,⟨⟨(R Z984 u81 81),Z4969,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5681,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2483 112),Z6486,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3439,Z7340,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3708,Z7630,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1195,Z5116,Z1195,Z1195⟩,⟨(R u48 Z2050 48),Z5872,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u119 Z2815 119),(R Z6786 u68 68),(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨Z522,Z3879,Z522,Z522⟩,⟨(R u32 Z1430 32),Z5264,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2242,Z6158,Z2242,Z2242⟩,⟨Z3045,Z7065,Z3045,Z3045⟩⟩,⟨⟨Z743,Z4900,Z743,Z743⟩,⟨(R u32 Z1582 32),Z5416,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2376 112),Z6324,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R Z3235 u55 55),(R Z7224 u74 74),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z1019,Z4994,Z1019,Z1019⟩,⟨Z1828,Z5713,Z1828,Z1828⟩,⟨(R u113 Z2617 113),Z6606,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3501,Z7421,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),Z3764,Z7668,(R u70 (R Z295 u66 66) 70)⟩,⟨(R u96 Z1245 96),Z5160,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2110,(R Z5976 u68 68),Z2110,Z2110⟩,⟨(R u119 Z2834 119),(R Z6810 u68 68),(R u119 Z2834 119),(R u119 Z2834 119)⟩⟩,⟨⟨Z567,Z4751,Z567,Z567⟩,⟨Z1480,Z5305,Z1480,Z1480⟩,⟨(R u112 Z2280 112),(R Z6185 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3099,Z7106,Z3099,Z3099⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4927,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1632 32),Z5500,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2408 48),Z6371,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7265 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5016,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R (R Z1897 u5 5) u33 33),Z5751,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R Z2675 u114 114),Z6670,(R Z2675 u114 114),(R Z2675 u114 114)⟩,⟨Z3531,Z7507,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z343,Z3826,Z343,Z343⟩,⟨(R u89 Z1335 89),Z5195,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R Z2185 u74 74),(R Z6018 u68 68),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z2958,(R Z6849 u68 68),Z2958,Z2958⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4782,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1516,Z5357,Z1516,Z1516⟩,⟨Z2314,Z6234,Z2314,Z2314⟩,⟨(R Z3131 u57 57),(R Z7180 u74 74),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z941,Z4943,Z941,Z941⟩,⟨(R u96 Z1651 96),Z5581,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2458 48),Z6428,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3388,Z7307,Z3388,Z3388⟩⟩,⟨⟨(R u70 Z1124 70),Z5046,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u98 (R u70 Z1957 70) 98),Z5787,(R u98 (R u70 Z1957 70) 98),(R u98 (R u70 Z1957 70) 98)⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z6742 u68 68),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,⟨Z3617,Z7545,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R Z139 u68 68),Z3672,Z7603,(R Z139 u68 68)⟩,⟨(R Z1172 u55 55),Z5070,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨(R u119 Z2020 119),Z5859,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2764,(R Z6770 u68 68),Z2764,Z2764⟩⟩,⟨⟨(R u70 Z395 70),Z3864,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R u89 Z1399 89),Z5247,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2226,Z6134,Z2226,Z2226⟩,⟨Z3009,(R Z7039 u74 74),Z3009,Z3009⟩⟩,⟨⟨(R u70 Z705 70),Z4862,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u96 Z1560 96),Z5393,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2348,Z6297,Z2348,Z2348⟩,⟨Z3181,(R Z7208 u74 74),Z3181,Z3181⟩⟩,⟨⟨Z989,Z4973,Z989,Z989⟩,⟨Z1796,Z5692,Z1796,Z1796⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z6572,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3451,Z7391,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3721,Z7654,(R u65 Z237 65)⟩,⟨(R u32 Z1215 32),Z5137,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2067 112),Z5922,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u119 Z2819 119),(R Z6793 u68 68),(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3883,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1444 96),Z5268,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2249 48),Z6166,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3049 u121 121),Z7076,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z749,Z4905,Z749,Z749⟩,⟨(R u96 Z1602 96),Z5430,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2386 112),Z6332,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u119 Z3251 119),(R Z7230 u74 74),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z1030,Z4999,Z1030,Z1030⟩,⟨(R u98 Z1847 98),Z5733,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2647,Z6622,Z2647,Z2647⟩,⟨Z3510,Z7492,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z300,Z3771,Z7680,Z300⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5173,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z5981 u68 68),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨(R u119 Z2838 119),(R Z6815 u68 68),(R u119 Z2838 119),(R u119 Z2838 119)⟩⟩,⟨⟨Z590,Z4757,Z590,Z590⟩,⟨(R Z1488 u25 25),Z5309,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u112 Z2287 112),(R Z6200 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3105,Z7139,Z3105,Z3105⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4931,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1636 32),Z5508,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2428 112),Z6384,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3322,(R Z7271 u74 74),Z3322,Z3322⟩⟩,⟨⟨(R Z1089 u81 81),Z5020,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R Z1920 u97 97),Z5764,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R Z2680 u114 114),Z6686,(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3564,Z7531,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z348,Z3830,Z348,Z348⟩,⟨(R Z1359 u74 74),Z5199,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2197,(R Z6026 u68 68),Z2197,Z2197⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6854 u68 68),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z653,Z4802,Z653,Z653⟩,⟨(R u32 Z1522 32),Z5363,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2326,Z6248,Z2326,Z2326⟩,⟨Z3147,(R Z7187 u74 74),Z3147,Z3147⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4947,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1655 96),Z5586,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2463 48),Z6448,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3395,Z7313,Z3395,Z3395⟩⟩,⟨⟨Z1128,Z5053,Z1128,Z1128⟩,⟨(R u98 (R u70 Z1963 70) 98),Z5816,(R u98 (R u70 Z1963 70) 98),(R u98 (R u70 Z1963 70) 98)⟩,⟨(R u113 Z2725 113),(R (R Z6748 u68 68) u74 74),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3642,Z7550,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z155 2),Z3682,Z7613,(R u2 Z155 2)⟩,⟨(R u119 Z1181 119),Z5078,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2025,Z5864,Z2025,Z2025⟩,⟨Z2775,(R Z6774 u68 68),Z2775,Z2775⟩⟩,⟨⟨Z472,Z3869,Z472,Z472⟩,⟨Z1404,Z5256,Z1404,Z1404⟩,⟨Z2230,Z6141,Z2230,Z2230⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7046 u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z735,Z4875,Z735,Z735⟩,⟨(R u32 Z1574 32),Z5407,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2352 48),Z6304,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3193,(R Z7213 u74 74),Z3193,Z3193⟩⟩,⟨⟨Z999,Z4978,Z999,Z999⟩,⟨Z1801,Z5696,Z1801,Z1801⟩,⟨(R u113 Z2603 113),Z6582,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3456,Z7404,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3739,Z7659,(R u70 Z277 70)⟩,⟨(R u32 Z1221 32),Z5141,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2074 112),(R Z5958 u68 68),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u119 Z2823 119),(R Z6799 u68 68),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z556,Z4733,Z556,Z556⟩,⟨(R u96 Z1451 96),Z5284,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2259 48),(R Z6175 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3055,Z7089,Z3055,Z3055⟩⟩,⟨⟨Z772,Z4913,Z772,Z772⟩,⟨(R u96 Z1606 96),Z5480,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2390 112),Z6344,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3260,(R Z7235 u74 74),Z3260,Z3260⟩⟩,⟨⟨(R Z1039 u68 68),Z5004,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R Z1869 u68 68),Z5743,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6632,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3519,Z7496,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z320,Z3794,Z7771,Z320⟩,⟨Z1307,Z5185,Z1307,Z1307⟩,⟨(R Z2158 u34 34),(R Z5994 u68 68),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R Z2865 u55 55),(R Z6821 u68 68),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R Z616 u68 68),Z4762,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u89 Z1499 89),Z5330,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2304,(R Z6208 u74 74),Z2304,Z2304⟩,⟨Z3114,Z7155,Z3114,Z3114⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4935,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1643 96),Z5540,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2432 112),Z6402,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3331,(R Z7276 u74 74),Z3331,Z3331⟩⟩,⟨⟨(R Z1094 u81 81),Z5030,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1927,Z5776,Z1927,Z1927⟩,⟨(R u49 Z2688 49),Z6712,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3589,Z7536,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z352,Z3847,Z352,Z352⟩,⟨Z1377,Z5211,Z1377,Z1377⟩,⟨Z2203,Z6106,Z2203,Z2203⟩,⟨Z2984,(R Z6860 u68 68),Z2984,Z2984⟩⟩,⟨⟨(R Z665 u73 73),Z4818,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1532 32),Z5370,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2334,Z6268,Z2334,Z2334⟩,⟨(R Z3156 u121 121),(R Z7193 u74 74),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z969,Z4951,Z969,Z969⟩,⟨(R u98 Z1749 98),Z5643,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2473 112),Z6464,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3425,Z7320,Z3425,Z3425⟩⟩,⟨⟨Z1134,Z5058,Z1134,Z1134⟩,⟨Z1978,Z5832,Z1978,Z1978⟩,⟨Z2748,(R (R Z6752 u68 68) u74 74),Z2748,Z2748⟩,⟨Z3649,Z7564,Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34934 ok34934)
