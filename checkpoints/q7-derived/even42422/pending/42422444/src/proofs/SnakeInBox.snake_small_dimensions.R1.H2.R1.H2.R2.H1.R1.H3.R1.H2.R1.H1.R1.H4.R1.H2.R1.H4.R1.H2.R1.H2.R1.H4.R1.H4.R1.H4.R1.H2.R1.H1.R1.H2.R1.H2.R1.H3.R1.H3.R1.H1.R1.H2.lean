import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s35862 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 108863597101106) (lf 57349)) (node (lf 59926403915789) (lf 6862963500321660567580) (lf 59926403915789) (lf 59926403915789)) (node (lf 7969930299079227113608) (lf 141303619682337) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16712081609) (lf 82472767504396) (lf 16712081609) (lf 16712081609))) (node (node (lf 112711552868493) (lf 3506545) (lf 9076897071433748742214) (lf 112711552868493)) (node (lf 12685058213) (lf 7379508364282998194206) (lf 12685058213) (lf 12685058213)) (node (lf 7583965263) (lf 1107974028549603342) (lf 7583965263) (lf 7583965263)) (node (lf 1675407238955171892) (lf 7305649321597894688782) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 10256777044238889312262) (lf 7896125277042280857616) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 103916399648923) (lf 8043681228427855724584) (lf 103916399648923) (lf 103916399648923)) (node (lf 135804116164807) (lf 13557309514) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329366077) (lf 8707754997987748134934) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 52231030431759) (lf 6715425574329711493144) (lf 52231030431759) (lf 52231030431759)) (node (lf 1564833) (lf 9298077847537477845046) (lf 1564833) (lf 1564833)) (node (lf 6241820701) (lf 5534662808028219293704) (lf 6241820701) (lf 6241820701)) (node (lf 3375377) (lf 108862657576996) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764917767) (lf 3490121) (lf 129755660517446) (lf 4764917767)) (node (lf 8707709976289488437388) (lf 7379535384781250838556) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 42336231399437) (lf 1157532865501102088) (lf 42336231399437) (lf 42336231399437)) (node (lf 1639371844329504812) (lf 9076536751577721241612) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 13892722831) (lf 3195259) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407855638) (lf 7600959365160463040542) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16174948497) (lf 10335035418) (lf 16174948497) (lf 16174948497)) (node (lf 66528440148023) (lf 137448483930126) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10268893321) (lf 9297861658262689251352) (lf 10268893321) (lf 10268893321)) (node (lf 4094009373) (lf 9150485875051465343020) (lf 4094009373) (lf 4094009373)) (node (lf 5973385289) (lf 16778215457) (lf 5973385289) (lf 5973385289)) (node (lf 115457138711704186634616894) (lf 91269800181786) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 270353) (lf 7896044216647034552344) (lf 270353) (lf 270353)) (node (lf 46734412128261) (lf 8043699252721969889338) (lf 46734412128261) (lf 46734412128261)) (node (lf 6376087631) (lf 6125012661583527231496) (lf 6376087631) (lf 6376087631)) (node (lf 3162395) (lf 9002902910864219226148) (lf 3162395) (lf 3162395)))) (node (node (node (lf 110512261177481) (lf 3227987) (lf 135256305746036) (lf 110512261177481)) (node (lf 7583703081) (lf 9371864809538799108124) (lf 7583703081) (lf 7583703081)) (node (lf 130306155323589) (lf 1157516373094875148) (lf 130306155323589) (lf 130306155323589)) (node (lf 17047617742) (lf 137448349712396) (lf 17047617742) (lf 17047617742))) (node (node (lf 82209907429036952849072140) (lf 3473791) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9076653869361651925158) (lf 9371927861033094037534) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12544308438262711230546) (lf 11007172644) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2039929) (lf 9002704744784033169430) (lf 2039929) (lf 2039929))) (node (node (lf 12550643867) (lf 9371657641756916432920) (lf 12550643867) (lf 12550643867)) (node (lf 4228341791) (lf 9297996778346138517550) (lf 4228341791) (lf 4228341791)) (node (lf 1794139) (lf 1126007669787672644) (lf 1794139) (lf 1794139)) (node (lf 2105593) (lf 7231925402294775332890) (lf 2105593) (lf 2105593))) (node (node (lf 1368103) (lf 9150512885654113337368) (lf 1368103) (lf 1368103)) (node (lf 4899528711) (lf 9372062992111659581512) (lf 4899528711) (lf 4899528711)) (node (lf 14966972575) (lf 91268592222216) (lf 14966972575) (lf 14966972575)) (node (lf 3260709) (lf 108862791794726) (lf 3260709) (lf 3260709)))) (node (node (node (lf 24740957921293) (lf 3408225) (lf 9076861031641613434930) (lf 24740957921293)) (node (lf 168229171806259) (lf 6862945487022662680606) (lf 168229171806259) (lf 168229171806259)) (node (lf 12322848423588720590862) (lf 1157507577135939598) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 2007219) (lf 9076707888363561631756) (lf 2007219) (lf 2007219))) (node (node (lf 14228357272) (lf 6346391609265000529936) (lf 14228357272) (lf 14228357272)) (node (lf 12416639129) (lf 7379517376979811090472) (lf 12416639129) (lf 12416639129)) (node (lf 48934106587159) (lf 1157559255793827878) (lf 48934106587159) (lf 48934106587159)) (node (lf 1702428837122097210) (lf 107762206408726) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 10537361549) (lf 7379472332187444281368) (lf 10537361549) (lf 10537361549)) (node (lf 17114325167) (lf 8043681235024925491252) (lf 17114325167) (lf 17114325167)) (node (lf 122610245066907) (lf 1157560358258262098) (lf 122610245066907) (lf 122610245066907)) (node (lf 3482023) (lf 9003074042152501477402) (lf 3482023) (lf 3482023))) (node (node (lf 101716168335525) (lf 6862900449926877265948) (lf 101716168335525) (lf 101716168335525)) (node (lf 12101460473106039095364) (lf 9372026969911710318676) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1827025) (lf 137448081276936) (lf 1827025) (lf 1827025)) (node (lf 3522861) (lf 7453376409769309945894) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 4630585349) (lf 3506497) (lf 134152364916786) (lf 4630585349)) (node (lf 97318390243469) (lf 9297933718055750565916) (lf 97318390243469) (lf 97318390243469)) (node (lf 181424653697099) (lf 1157502079175065608) (lf 181424653697099) (lf 181424653697099)) (node (lf 16644964552) (lf 6567734521552385032204) (lf 16644964552) (lf 16644964552))) (node (node (lf 17043571204103) (lf 3277173) (lf 9224317903835385970762) (lf 17043571204103)) (node (lf 1499191) (lf 9371765731446508404766) (lf 1499191) (lf 1499191)) (node (lf 5436448785) (lf 10066599958) (lf 5436448785) (lf 5436448785)) (node (lf 16443416757) (lf 7231871352502177021966) (lf 16443416757) (lf 16443416757))) (node (node (lf 118209782161559) (lf 9372062961325334003728) (lf 118209782161559) (lf 118209782161559)) (node (lf 9224227824150620029082) (lf 9150512894450206359592) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122609976533143) (lf 14093918290) (lf 122609976533143) (lf 122609976533143)) (node (lf 114852675792889672121417788) (lf 9076861016248450646038) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 105014032031895) (lf 6863008534118911098904) (lf 105014032031895) (lf 105014032031895)) (node (lf 1548449) (lf 9371900852629469298742) (lf 1548449) (lf 1548449)) (node (lf 14832853205) (lf 78074452492296) (lf 14832853205) (lf 14832853205)) (node (lf 3490065) (lf 134151425392676) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13745036271621) (lf 3260747) (lf 115462277578826) (lf 13745036271621)) (node (lf 1360121175480778766) (lf 7896044218846057807900) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 100344237589254090412032012) (lf 1157554855733985288) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091565) (lf 7231871351402665394188) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13892837519) (lf 3309947) (lf 13892837519) (lf 13892837519)) (node (lf 101717107859607) (lf 9150485867354883948574) (lf 101717107859607) (lf 101717107859607)) (node (lf 185823237144659) (lf 1157532866709061658) (lf 185823237144659) (lf 185823237144659)) (node (lf 7986667575) (lf 9002902898769591320590) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 6641539518842936737816) (lf 1269787) (lf 1269787)) (node (lf 12685107373) (lf 9150503889449974857772) (lf 12685107373) (lf 12685107373)) (node (lf 5973286937) (lf 891810593559330866) (lf 5973286937) (lf 5973286937)) (node (lf 17114816735) (lf 7748380193164053757978) (lf 17114816735) (lf 17114816735))) (node (node (lf 1319057) (lf 7822320290746845429784) (lf 1319057) (lf 1319057)) (node (lf 1459212463588810756) (lf 8043735281518988918842) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 8523604055) (lf 9002704737087451774984) (lf 8523604055) (lf 8523604055)) (node (lf 3293467) (lf 9076707901557701165092) (lf 3293467) (lf 3293467)))) (node (node (node (lf 109962438246537) (lf 3391829) (lf 7453367409167124955186) (lf 109962438246537)) (node (lf 11879702673) (lf 8043744272225569259548) (lf 11879702673) (lf 11879702673)) (node (lf 130305886822541) (lf 1157522970164740108) (lf 130305886822541) (lf 130305886822541)) (node (lf 17047339182) (lf 9076599801972504543244) (lf 17047339182) (lf 17047339182))) (node (node (lf 97316510998665) (lf 5829855753602429288464) (lf 97316510998665) (lf 97316510998665)) (node (lf 9076653868811560468630) (lf 7379472340983537303592) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510330785989) (lf 1157533966891794468) (lf 121510330785989) (lf 121510330785989)) (node (lf 13872528070710259515480) (lf 7305649325995941199894) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 14698143899) (lf 6715371531134182948888) (lf 14698143899) (lf 14698143899)) (node (lf 8523341879) (lf 7822320302841473335342) (lf 8523341879) (lf 8523341879)) (node (lf 67626341195859) (lf 1157559257941311558) (lf 67626341195859) (lf 67626341195859)) (node (lf 3195139) (lf 7305793443383040573466) (lf 3195139) (lf 3195139))) (node (node (lf 3691307015) (lf 8043744270026546003992) (lf 3691307015) (lf 3691307015)) (node (lf 5839052807) (lf 9298140910026889052236) (lf 5839052807) (lf 5839052807)) (node (lf 778329) (lf 7453232278088559411208) (lf 778329) (lf 778329)) (node (lf 3260711) (lf 134151559610406) (lf 3260711) (lf 3260711)))) (node (node (node (lf 42334217805837) (lf 3514795) (lf 9076743947946906239044) (lf 42334217805837)) (node (lf 1482805) (lf 8043537107742221467678) (lf 1482805) (lf 1482805)) (node (lf 114912858267791) (lf 9529729038) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056403) (lf 5682272792713718054926) (lf 2056403) (lf 2056403))) (node (node (lf 116560313417880) (lf 7895918111459421437968) (lf 116560313417880) (lf 116560313417880)) (node (lf 16711622837) (lf 8043600163634562908200) (lf 16711622837) (lf 16711622837)) (node (lf 47834326425623) (lf 11945787425) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980599003) (lf 129752439291926) (lf 16980599003) (lf 16980599003))) (node (node (lf 14832345229) (lf 6641611576436974796824) (lf 14832345229) (lf 14832345229)) (node (lf 516153) (lf 9372026952319524274228) (lf 516153) (lf 516153)) (node (lf 8191345281055680184474) (lf 1126029660020228204) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3178761) (lf 9224480007033692536858) (lf 3178761) (lf 3178761))) (node (node (lf 11879653543) (lf 7822131141761518780444) (lf 11879653543) (lf 11879653543)) (node (lf 119310502125765) (lf 9372081014206750490710) (lf 119310502125765) (lf 119310502125765)) (node (lf 2105565) (lf 7453367386077380771848) (lf 2105565) (lf 2105565)) (node (lf 3162419) (lf 7748542329347709157414) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1006706695) (lf 3195205) (lf 111063828348996) (lf 1006706695)) (node (lf 130304812884133) (lf 8043564128240474112028) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893214411) (lf 738678858701897736) (lf 13893214411) (lf 13893214411)) (node (lf 136355549610152) (lf 6125057699778824273932) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 43432789794823) (lf 3408249) (lf 9076861049233799479378) (lf 43432789794823)) (node (lf 34638307680279) (lf 7822257243650597011486) (lf 34638307680279) (lf 34638307680279)) (node (lf 14027448525) (lf 1157554856673509398) (lf 14027448525) (lf 14027448525)) (node (lf 139104664330421) (lf 97866064740366) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117659959230615) (lf 6346382606463792283672) (lf 117659959230615) (lf 117659959230615)) (node (lf 1548349) (lf 9372026945722454507560) (lf 1548349) (lf 1548349)) (node (lf 9076798002144061571222) (lf 17248911468) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664395965) (lf 7231862351899992031258) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8191075032088930599054) (lf 7822239225953552613400) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 2105529) (lf 9372026953419035902006) (lf 2105529) (lf 2105529)) (node (lf 14832804045) (lf 9076437670186895654920) (lf 14832804045) (lf 14832804045)) (node (lf 3227927) (lf 7453286336677250744356) (lf 3227927) (lf 3227927)))) (node (node (node (lf 40133852274697) (lf 3391821) (lf 137452510462026) (lf 40133852274697)) (node (lf 11745419407) (lf 9297996768450533867548) (lf 11745419407) (lf 11745419407)) (node (lf 130306155323595) (lf 1157560353292206088) (lf 130306155323595) (lf 130306155323595)) (node (lf 138554573168812) (lf 9224119711366920847372) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 9346855575561) (lf 3416479) (lf 9346855575561) (lf 9346855575561)) (node (lf 100617327796375) (lf 9371864810638310735902) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430150867) (lf 945844442769276954) (lf 14430150867) (lf 14430150867)) (node (lf 140204444672215) (lf 9076707889463073259534) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 50031738740763) (lf 7526983234382605828120) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685058205) (lf 9371900847131911159852) (lf 12685058205) (lf 12685058205)) (node (lf 14564384969) (lf 1107983375673507890) (lf 14564384969) (lf 14564384969)) (node (lf 9445881521099733975230) (lf 107762474844186) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1315075283132653572) (lf 9150485864056349065240) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 116561924391109) (lf 9298140900131284402234) (lf 116561924391109) (lf 116561924391109)) (node (lf 8523603999) (lf 90169080578056) (lf 8523603999) (lf 8523603999)) (node (lf 3440925) (lf 9224317882944665042980) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1269901) (lf 3539285) (lf 9224254840246463135794) (lf 1269901)) (node (lf 16174686381) (lf 9371927859933582409756) (lf 16174686381) (lf 16174686381)) (node (lf 8707854109071898132620) (lf 909815644810723340) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657395039200477232) (lf 7748515293456293724172) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 7674638256168252850316) (lf 7895891089861657165840) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639543) (lf 7379481348182792060968) (lf 8120639543) (lf 8120639543)) (node (lf 16443416787) (lf 11140382753) (lf 16443416787) (lf 16443416787)) (node (lf 16712130805) (lf 9224110709665224228886) (lf 16712130805) (lf 16712130805))) (node (node (lf 33537051025421) (lf 7600815246673852039192) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819325111) (lf 9372026949020989390894) (lf 12819325111) (lf 12819325111)) (node (lf 67626072694811) (lf 945866983227408458) (lf 67626072694811) (lf 67626072694811)) (node (lf 3260675) (lf 9224254827052323602458) (lf 3260675) (lf 3260675))) (node (node (lf 12215189671) (lf 9372026936926361485336) (lf 12215189671) (lf 12215189671)) (node (lf 117661570236615) (lf 9372026965513663807564) (lf 117661570236615) (lf 117661570236615)) (node (lf 761937) (lf 97865662087176) (lf 761937) (lf 761937)) (node (lf 3457321) (lf 7748434242956652068902) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9887797121271134789636) (lf 3244397) (lf 9076897070334237114436) (lf 9887797121271134789636)) (node (lf 11363464596172608782372) (lf 7379472335485979164702) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14966972619) (lf 1157532865903755278) (lf 14966972619) (lf 14966972619)) (node (lf 2007157) (lf 9076473702282449567758) (lf 2007157) (lf 2007157))) (node (node (lf 47830836387863) (lf 7600833256674315042832) (lf 47830836387863) (lf 47830836387863)) (node (lf 1531963) (lf 7600896320263237877800) (lf 1531963) (lf 1531963)) (node (lf 103367511432038939215151174) (lf 13153894433) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16846119099) (lf 9076599807470062682134) (lf 16846119099) (lf 16846119099))) (node (node (lf 17044242358287) (lf 7527055291976643887128) (lf 17044242358287) (lf 17044242358287)) (node (lf 1056829) (lf 8043618185729653817398) (lf 1056829) (lf 1056829)) (node (lf 9224371956382669815962) (lf 1157562559563251828) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326217) (lf 7305658340891777351716) (lf 3326217) (lf 3326217))) (node (node (lf 97318121808009) (lf 9150296715071022415900) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455614601) (lf 9372063002007264231514) (lf 114912455614601) (lf 114912455614601)) (node (lf 1777825) (lf 9002920909869565952008) (lf 1777825) (lf 1777825)) (node (lf 3309875) (lf 8707809049979369701414) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1543626759) (lf 3342661) (lf 135253084520516) (lf 1543626759)) (node (lf 1062952877965025444) (lf 7379517370382741323804) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1679437) (lf 10805641224) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 7305649320498383061004) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 81605370723245044590043142) (lf 3506553) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 34638307581975) (lf 9150422816960100646942) (lf 34638307581975) (lf 34638307581975)) (node (lf 14027432137) (lf 1157560354231730198) (lf 14027432137) (lf 14027432137)) (node (lf 69827109511255) (lf 115458251046926) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10330428900450345598984) (lf 7526974227183351070744) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8389107771) (lf 7379535393577343860780) (lf 8389107771) (lf 8389107771)) (node (lf 1777753) (lf 16509747233) (lf 1777753) (lf 1777753)) (node (lf 9445872513900345000124) (lf 8707601877799440515098) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1318945) (lf 9297978751853001097240) (lf 1318945) (lf 1318945)) (node (lf 9445588753034933305504) (lf 7896107285733515526202) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832738461) (lf 6124994647185017716744) (lf 14832738461) (lf 14832738461)) (node (lf 3424537) (lf 9002893903664964468772) (lf 3424537) (lf 3424537)))) (node (node (node (lf 79791760605869319544422404) (lf 3457359) (lf 137453047332946) (lf 79791760605869319544422404)) (node (lf 3288703017) (lf 9150485866255372320796) (lf 3288703017) (lf 3288703017)) (node (lf 112713566560397) (lf 693631317086257164) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114734799) (lf 111060070252556) (lf 17114734799) (lf 17114734799))) (node (node (lf 44531361898505) (lf 3539325) (lf 44531361898505) (lf 44531361898505)) (node (lf 135802505322663) (lf 8043744273325080887326) (lf 135802505322663) (lf 135802505322663)) (node (lf 48933972369477) (lf 1107974029354909722) (lf 48933972369477) (lf 48933972369477)) (node (lf 17114783927) (lf 9224480000436622770190) (lf 17114783927) (lf 17114783927))) (node (node (lf 1270064576834289691) (lf 8043492068447412797464) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 16980091037) (lf 9372062976718496792620) (lf 16980091037) (lf 16980091037)) (node (lf 14564368537) (lf 1157540566109143108) (lf 14564368537) (lf 14564368537)) (node (lf 1056889) (lf 129752707727386) (lf 1056889) (lf 1056889))) (node (node (lf 98967590600869) (lf 9371864807339775852568) (lf 98967590600869) (lf 98967590600869)) (node (lf 1630279) (lf 9372080998813587701818) (lf 1630279) (lf 1630279)) (node (lf 14967038159) (lf 7453223270889304653832) (lf 14967038159) (lf 14967038159)) (node (lf 3408159) (lf 9224471005331995918372) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1663131) (lf 3178841) (lf 8707773027779420438578) (lf 1663131)) (node (lf 1466419) (lf 6346436652957855711262) (lf 1466419) (lf 1466419)) (node (lf 43435743043599) (lf 1157559254048997388) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974449) (lf 8707754992490189996044) (lf 1974449) (lf 1974449))) (node (node (lf 14295474329) (lf 7600761199080276983824) (lf 14295474329) (lf 14295474329)) (node (lf 8120639529) (lf 7600869298665473605672) (lf 8120639529) (lf 8120639529)) (node (lf 16443416773) (lf 1157532867514368038) (lf 16443416773) (lf 16443416773)) (node (lf 69827377979451) (lf 7453232285785140805654) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10478164982626875817996) (lf 9150341748868272947224) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12819292335) (lf 8043618184630142189620) (lf 12819292335) (lf 12819292335)) (node (lf 121510733439179) (lf 1157560357721391178) (lf 121510733439179) (lf 121510733439179)) (node (lf 3326211) (lf 9224263834251578359834) (lf 3326211) (lf 3326211))) (node (node (lf 89462576903014139050622984) (lf 6346391615862070296604) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1646665) (lf 9372026966613175435342) (lf 1646665) (lf 1646665)) (node (lf 1056849) (lf 115457848393736) (lf 1056849) (lf 1056849)) (node (lf 3391789) (lf 7453367402570055188518) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11611119757) (lf 3408241) (lf 9076707920249398837318) (lf 11611119757)) (node (lf 12148170917) (lf 6862972508620426952734) (lf 12148170917) (lf 12148170917)) (node (lf 13893165199) (lf 1062938032275816462) (lf 13893165199) (lf 13893165199)) (node (lf 68727329169461) (lf 9076491716680959082510) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 47832447049751) (lf 7896026197850478526480) (lf 47832447049751) (lf 47832447049751)) (node (lf 67624193450011) (lf 7527172394363048755240) (lf 67624193450011) (lf 67624193450011)) (node (lf 135804250415303) (lf 13288874054) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727732084829) (lf 9002893895968383074326) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 52228882915343) (lf 8043564126041450856472) (lf 52228882915343) (lf 52228882915343)) (node (lf 96718788214909369626001440) (lf 8043681236124437119030) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369947) (lf 76974940848136) (lf 8389369947) (lf 8389369947)) (node (lf 3326221) (lf 9076545771971115532324) (lf 3326221) (lf 3326221))) (node (node (lf 11879653513) (lf 6862945485923151052828) (lf 11879653513) (lf 11879653513)) (node (lf 114912455598217) (lf 88520082333708) (lf 114912455598217) (lf 114912455598217)) (node (lf 974919) (lf 78074720927756) (lf 974919) (lf 974919)) (node (lf 3359031) (lf 9076861025044543668262) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 17314136068) (lf 3408193) (lf 111062620389426) (lf 17314136068)) (node (lf 11068316686594672459788) (lf 7379472334386467536924) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1663051) (lf 134151224172660) (lf 1663051) (lf 1663051)) (node (lf 16712081577) (lf 6051225687487578062860) (lf 16712081577) (lf 16712081577))) (node (node (lf 112711552966797) (lf 3539313) (lf 9224471024023693590598) (lf 112711552966797)) (node (lf 16443220149) (lf 8043591150937750011934) (lf 16443220149) (lf 16443220149)) (node (lf 5436465169) (lf 1157560353694859278) (lf 5436465169) (lf 5436465169)) (node (lf 16980582645) (lf 9076536752677232869390) (lf 16980582645) (lf 16980582645))) (node (node (lf 10256777044239291965446) (lf 9371864802941729341456) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 138001260109979) (lf 9150485872852442087464) (lf 138001260109979) (lf 138001260109979)) (node (lf 118211661586583) (lf 17248632906) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672658419804) (lf 7748542320551616135190) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 86441664234464075638292494) (lf 7379508360984463310872) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 2105535) (lf 9371864823832450269238) (lf 2105535) (lf 2105535)) (node (lf 8389369933) (lf 5682236760618164142088) (lf 8389369933) (lf 8389369933)) (node (lf 3408145) (lf 111061680865316) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4765048839) (lf 3162443) (lf 134153707094086) (lf 4765048839)) (node (lf 1433647) (lf 7527109337371195686940) (lf 1433647) (lf 1433647)) (node (lf 59928551710733) (lf 891801246032773128) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429788193594314162220) (lf 9224110704167666089996) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 113810124972175) (lf 3219847) (lf 113810124972175) (lf 113810124972175)) (node (lf 93696104730989123407757334) (lf 7822320294045380313118) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728595) (lf 10805788698) (lf 1728595) (lf 1728595)) (node (lf 8523800663) (lf 7748434229762512535566) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416393353) (lf 6198817661073102192664) (lf 12416393353) (lf 12416393353)) (node (lf 8389107757) (lf 9298059827641410191404) (lf 8389107757) (lf 8389107757)) (node (lf 8120901717) (lf 16778535034) (lf 8120901717) (lf 8120901717)) (node (lf 14093889002893577273406) (lf 6567788572444494970906) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1319071) (lf 8043618169236979400728) (lf 1319071) (lf 1319071)) (node (lf 1459212463857270853) (lf 9298077849736501100602) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523604059) (lf 84671522357256) (lf 8523604059) (lf 8523604059)) (node (lf 3195163) (lf 9224263839749136498724) (lf 3195163) (lf 3195163)))) (node (node (node (lf 110512261243017) (lf 3277139) (lf 137455329034356) (lf 110512261243017)) (node (lf 7583703057) (lf 7896134290838605381660) (lf 7583703057) (lf 7583703057)) (node (lf 114912724033677) (lf 9395511308) (lf 114912724033677) (lf 114912724033677)) (node (lf 17047617710) (lf 7231925394598193938444) (lf 17047617710) (lf 17047617710))) (node (node (lf 82209907429036952849072136) (lf 3506559) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9076653869361651925142) (lf 9372026940224896368670) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12544308438262509879364) (lf 17248321572) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 66528440393817) (lf 9224065673668950442006) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 14698127515) (lf 6346436649659320827928) (lf 14698127515) (lf 14698127515)) (node (lf 8523341883) (lf 9371783754641110941742) (lf 8523341883) (lf 8523341883)) (node (lf 67626206978131) (lf 909835987185123398) (lf 67626206978131) (lf 67626206978131)) (node (lf 2105585) (lf 7305712378589747757082) (lf 2105585) (lf 2105585))) (node (node (lf 3691323431) (lf 9298086838244058185752) (lf 3691323431) (lf 3691323431)) (node (lf 5839118407) (lf 9372081006510169096264) (lf 5839118407) (lf 5839118407)) (node (lf 17114587295) (lf 6567788562548890320904) (lf 17114587295) (lf 17114587295)) (node (lf 3309861) (lf 111061815083046) (lf 3309861) (lf 3309861)))) (node (node (node (lf 42333143965709) (lf 3440993) (lf 9224434984231558283314) (lf 42333143965709)) (node (lf 102816619602099) (lf 7379454321087469649950) (lf 102816619602099) (lf 102816619602099)) (node (lf 114912858300615) (lf 725164211931660302) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056439) (lf 8707809035685718540300) (lf 2056439) (lf 2056439))) (node (node (lf 116560313417880) (lf 6715326490739862650896) (lf 116560313417880) (lf 116560313417880)) (node (lf 16711622839) (lf 7600878305864728363048) (lf 16711622839) (lf 16711622839)) (node (lf 52232641470535) (lf 1107976778603741222) (lf 52232641470535) (lf 52232641470535)) (node (lf 1702429936633724986) (lf 108861718052886) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 12684861595) (lf 7527046284777389129752) (lf 12684861595) (lf 12684861595)) (node (lf 17114325151) (lf 9371864822732938641460) (lf 17114325151) (lf 17114325151)) (node (lf 138003676356811) (lf 1126015366369067090) (lf 138003676356811) (lf 138003676356811)) (node (lf 3514795) (lf 9076861018447473901594) (lf 3514795) (lf 3514795))) (node (node (lf 92919941079177) (lf 7379409283991684235292) (lf 92919941079177) (lf 92919941079177)) (node (lf 12101460473106039095304) (lf 9372081013107238862932) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 2105567) (lf 7231925392399170682888) (lf 2105567) (lf 2105567)) (node (lf 3359023) (lf 8707755006783841157158) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 2483134469) (lf 3522881) (lf 135251876560946) (lf 2483134469)) (node (lf 130304007577765) (lf 9371720694350722990108) (lf 130304007577765) (lf 130304007577765)) (node (lf 181425459003467) (lf 725157614459142152) (lf 181425459003467) (lf 181425459003467)) (node (lf 16644964520) (lf 7231817308207136849932) (lf 16644964520) (lf 16644964520))) (node (node (lf 25840603766799) (lf 3309941) (lf 9076897073632771997770) (lf 25840603766799)) (node (lf 31339772796951) (lf 7379535385880762466334) (lf 31339772796951) (lf 31339772796951)) (node (lf 7583965257) (lf 10805755926) (lf 7583965257) (lf 7583965257)) (node (lf 139104933028053) (lf 7453232281387094294542) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 118209782210711) (lf 9372080975723843518480) (lf 118209782210711) (lf 118209782210711)) (node (lf 1126004373065261210) (lf 7896161319033439420456) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804116066455) (lf 17248698450) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852675792886373586534460) (lf 9076897045045469675542) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 122606218076311) (lf 7379517368183718068248) (lf 122606218076311) (lf 122606218076311)) (node (lf 2105533) (lf 9371909859828724056118) (lf 2105533) (lf 2105533)) (node (lf 14832853197) (lf 6567680476157833232392) (lf 14832853197) (lf 14832853197)) (node (lf 3522833) (lf 135250937036836) (lf 3522833) (lf 3522833)))) (node (node (node (lf 22541129293829) (lf 3293515) (lf 129755928952906) (lf 22541129293829)) (node (lf 97318524477583) (lf 8043618171436002656284) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114947084) (lf 1098966828892192776) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057627309) (lf 7305658327697637818380) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 113811198828687) (lf 3342715) (lf 113811198828687) (lf 113811198828687)) (node (lf 135802102669479) (lf 9298059819944828796958) (lf 135802102669479) (lf 135802102669479)) (node (lf 185823505580115) (lf 891801247240732698) (lf 185823505580115) (lf 185823505580115)) (node (lf 17114800375) (lf 9076689875064563744782) (lf 17114800375) (lf 17114800375))) (node (node (lf 32437673631771) (lf 6715326495137909162008) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107357) (lf 9371864818334892130348) (lf 12685107357) (lf 12685107357)) (node (lf 8120901657) (lf 1157536166854606898) (lf 8120901657) (lf 8120901657)) (node (lf 17114816703) (lf 8707610884998695272474) (lf 17114816703) (lf 17114816703))) (node (node (lf 1351717) (lf 7896107267041817853976) (lf 1351717) (lf 1351717)) (node (lf 1459212463857246212) (lf 8043744288718243676218) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 6376054815) (lf 9076491713382424199176) (lf 6376054815) (lf 6376054815)) (node (lf 3326235) (lf 9224281854147646013476) (lf 3326235) (lf 3326235)))) (node (node (node (lf 109962438312073) (lf 3424597) (lf 7748515314347014651954) (lf 109962438312073)) (node (lf 16174686383) (lf 8855419025868775440412) (lf 16174686383) (lf 16174686383)) (node (lf 130306960629901) (lf 882794047046451212) (lf 130306960629901) (lf 130306960629901)) (node (lf 1974385) (lf 9224173754562449391628) (lf 1974385) (lf 1974385))) (node (node (lf 114910844559497) (lf 6346364587667236257808) (lf 114910844559497) (lf 114910844559497)) (node (lf 1515577) (lf 7600833269868454576168) (lf 1515577) (lf 1515577)) (node (lf 14832804051) (lf 1157536165915082788) (lf 14832804051) (lf 14832804051)) (node (lf 113643749955258445950812216) (lf 7453223278585886048278) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14698373275) (lf 6862945483724127797272) (lf 14698373275) (lf 14698373275)) (node (lf 4228243487) (lf 7896107279136445759534) (lf 4228243487) (lf 4228243487)) (node (lf 67626341195803) (lf 1107994370789785670) (lf 67626341195803) (lf 67626341195803)) (node (lf 3219847) (lf 7453367395972985421850) (lf 3219847) (lf 3219847))) (node (node (lf 10846928735012546469894) (lf 9150548914451132366872) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 12027664488512367419398) (lf 9371927886321861476428) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 778321) (lf 9002758780282980319240) (lf 778321) (lf 778321)) (node (lf 3309863) (lf 135251071254566) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9887652997286160605188) (lf 3539297) (lf 9224317900536851087428) (lf 9887652997286160605188)) (node (lf 31339638579237) (lf 9150341752166807830558) (lf 31339638579237) (lf 31339638579237)) (node (lf 122609439695047) (lf 10805690382) (lf 122609439695047) (lf 122609439695047)) (node (lf 2056371) (lf 6124994650483552600078) (lf 2056371) (lf 2056371))) (node (node (lf 1237015) (lf 8043492064049366286352) (lf 1237015) (lf 1237015)) (node (lf 12416524441) (lf 9150404808059149271080) (lf 12416524441) (lf 12416524441)) (node (lf 65426781003799) (lf 11946696754) (lf 65426781003799) (lf 65426781003799)) (node (lf 16980598971) (lf 134150485868566) (lf 16980598971) (lf 16980598971))) (node (node (lf 14832607389) (lf 6715398552731947221016) (lf 14832607389) (lf 14832607389)) (node (lf 516145) (lf 9372062981116543303732) (lf 516145) (lf 516145)) (node (lf 9224371956933029675162) (lf 1157562559026380908) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211529) (lf 91270471270436) (lf 3211529) (lf 3211529))) (node (node (lf 101716168335497) (lf 7895918118056491204636) (lf 101716168335497) (lf 101716168335497)) (node (lf 13490512069) (lf 9298239996915272777818) (lf 13490512069) (lf 13490512069)) (node (lf 1810593) (lf 9076680864566774104072) (lf 1810593) (lf 1810593)) (node (lf 3195187) (lf 9002920926362240368678) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1543577607) (lf 3227973) (lf 115461874925636) (lf 1543577607)) (node (lf 130303739076749) (lf 7896017197248293535772) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698520779) (lf 747686057956655112) (lf 14698520779) (lf 14698520779)) (node (lf 1941613) (lf 90169349013516) (lf 1941613) (lf 1941613))) (node (node (lf 9961448981879765196806) (lf 3424633) (lf 9224480037820018114642) (lf 9961448981879765196806)) (node (lf 30239992635415) (lf 7896044219945569435678) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027448521) (lf 1098966829831716886) (lf 14027448521) (lf 14027448521)) (node (lf 1135043461982617780) (lf 107761669537806) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 963870386419859607) (lf 6420169582758764707864) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4094124085) (lf 9372062974519473537064) (lf 4094124085) (lf 4094124085)) (node (lf 9076770979996205891734) (lf 16375513121) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104127525053) (lf 7305649328194964455450) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8191210140627843104918) (lf 7896026202248525037592) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1450145) (lf 9372062982216054931510) (lf 1450145) (lf 1450145)) (node (lf 16980353237) (lf 9224011622776840503304) (lf 16980353237) (lf 16980353237)) (node (lf 3277079) (lf 7748434241857140441124) (lf 3277079) (lf 3277079)))) (node (node (node (lf 79790579942186610048679940) (lf 3457357) (lf 129756465823826) (lf 79790579942186610048679940)) (node (lf 855780697969049742) (lf 9371783744745506291740) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912724082829) (lf 1125988426656464904) (lf 114912724082829) (lf 114912724082829)) (node (lf 131957301805228) (lf 97865930522636) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 26939175854093) (lf 3441021) (lf 26939175854093) (lf 26939175854093)) (node (lf 135801968418983) (lf 7896134291938117009438) (lf 135801968418983) (lf 135801968418983)) (node (lf 14698602707) (lf 1157540563290570778) (lf 14698602707) (lf 14698602707)) (node (lf 140204444672183) (lf 9076743918260092289038) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1270046982769180699) (lf 7600770210677578252312) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 16980091061) (lf 9298122878036193493036) (lf 16980091061) (lf 16980091061)) (node (lf 16711885015) (lf 1157560356110778418) (lf 16711885015) (lf 16711885015)) (node (lf 2105473) (lf 108861986488346) (lf 2105473) (lf 2105473))) (node (node (lf 1315079681179164676) (lf 9298059816646293913624) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 13691846853) (lf 9371927876426256826426) (lf 13691846853) (lf 13691846853)) (node (lf 14967070935) (lf 6567779555349635563528) (lf 14967070935) (lf 14967070935)) (node (lf 3473693) (lf 9076861023945032040484) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1663117) (lf 3359063) (lf 7453376416366379712562) (lf 1663117)) (node (lf 11879653521) (lf 9372026939125384740892) (lf 11879653521) (lf 11879653521)) (node (lf 8707854109071898083468) (lf 945844441829752844) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13577380161132188794928) (lf 9076680866765797359628) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 7674638256168252850312) (lf 8043465042451602014224) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825639449) (lf 9150368779262130241576) (lf 3825639449) (lf 3825639449)) (node (lf 14564368581) (lf 11141390374) (lf 14564368581) (lf 14564368581)) (node (lf 9445854497302812229816) (lf 91269531746326) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 51129237069837) (lf 7822176175558769311768) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819325103) (lf 9372080992216517935150) (lf 12819325103) (lf 12819325103)) (node (lf 67626072629275) (lf 1157540566511796298) (lf 67626072629275) (lf 67626072629275)) (node (lf 3285391) (lf 7453376403172240179226) (lf 3285391) (lf 3285391))) (node (node (lf 12215238823) (lf 9372062965723380514840) (lf 12215238823) (lf 12215238823)) (node (lf 13826064583) (lf 9298276018015710412876) (lf 13826064583) (lf 13826064583)) (node (lf 1056861) (lf 107761266884616) (lf 1056861) (lf 1056861)) (node (lf 3506473) (lf 8707664934791293583398) (lf 3506473) (lf 3506473)))) (node (node (node (lf 10537279629) (lf 3309933) (lf 9224480030123436720196) (lf 10537279629)) (node (lf 11363716799950966136882) (lf 7527046288075924013086) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 13893197967) (lf 891801246435426318) (lf 13893197967) (lf 13893197967)) (node (lf 68727597867093) (lf 84671925010446) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 47832447000599) (lf 7895981161854204739600) (lf 47832447000599) (lf 47832447000599)) (node (lf 33539064487963) (lf 7822257249148155150376) (lf 33539064487963) (lf 33539064487963)) (node (lf 103367511432038939215151126) (lf 13154656324) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1144052860663316666) (lf 7453367393773962166294) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 34636696870935) (lf 7600842268271616311320) (lf 34636696870935) (lf 34636696870935)) (node (lf 466993) (lf 9297996782744185028662) (lf 466993) (lf 466993)) (node (lf 1810525) (lf 1126035157578367094) (lf 1810525) (lf 1810525)) (node (lf 3178765) (lf 7453232293481722200100) (lf 3178765) (lf 3178765))) (node (node (lf 11879653541) (lf 9297870667660967264284) (lf 11879653541) (lf 11879653541)) (node (lf 14564270279) (lf 9372063014101892137072) (lf 14564270279) (lf 14564270279)) (node (lf 2105553) (lf 9076897037348888281096) (lf 2105553) (lf 2105553)) (node (lf 3326259) (lf 9076743931454231822374) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 2617368583) (lf 3211591) (lf 137452107808836) (lf 2617368583)) (node (lf 1062946280693858444) (lf 7896026204447548293148) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 44535388921925) (lf 17248092168) (lf 44535388921925) (lf 44535388921925)) (node (lf 68726792233005) (lf 7453223273088327909388) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9961593105864873598982) (lf 3539321) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 65425170161687) (lf 9297996769550045495326) (lf 65425170161687) (lf 65425170161687)) (node (lf 14027432081) (lf 1125988427595989014) (lf 14027432081) (lf 14027432081)) (node (lf 69827109511223) (lf 129751902421006) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10330573028833030774806) (lf 7600761203478323494936) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 4094074925) (lf 8043618180232095678508) (lf 4094074925) (lf 4094074925)) (node (lf 5973401685) (lf 16510099574) (lf 5973401685) (lf 5973401685)) (node (lf 9445872513899808129212) (lf 9002749782979330211866) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 270367) (lf 9371765728147973521432) (lf 270367) (lf 270367)) (node (lf 1613893) (lf 8043681238323460374586) (lf 1613893) (lf 1613893)) (node (lf 16980353181) (lf 82472499068936) (lf 16980353181) (lf 16980353181)) (node (lf 3473689) (lf 9076680879959936892964) (lf 3473689) (lf 3473689)))) (node (node (node (lf 79791760605869320014209028) (lf 3539279) (lf 134156257230956) (lf 79791760605869320014209028)) (node (lf 3288702993) (lf 9371846795140289593372) (lf 3288702993) (lf 3288702993)) (node (lf 130306960629963) (lf 1157509776025010188) (lf 130306960629963) (lf 130306960629963)) (node (lf 17114734767) (lf 115458116829196) (lf 17114734767) (lf 17114734767))) (node (node (lf 44531361882121) (lf 3359103) (lf 44531361882121) (lf 44531361882121)) (node (lf 135802505322647) (lf 8855419026968287068190) (lf 135802505322647) (lf 135802505322647)) (node (lf 51132995625029) (lf 1157560354500165658) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577650871) (lf 84672461881366) (lf 16577650871) (lf 16577650871))) (node (node (lf 10671595675) (lf 8855148807692109463576) (lf 10671595675) (lf 10671595675)) (node (lf 1564735) (lf 9372080991117006307372) (lf 1564735) (lf 1564735)) (node (lf 16711885001) (lf 1157554859760517188) (lf 16711885001) (lf 16711885001)) (node (lf 1056881) (lf 134150754304026) (lf 1056881) (lf 1056881))) (node (node (lf 11544101029) (lf 7822347312344609701912) (lf 11544101029) (lf 11544101029)) (node (lf 5302198343) (lf 9150539933640156676168) (lf 5302198343) (lf 5302198343)) (node (lf 17114587351) (lf 7748371176069194350600) (lf 17114587351) (lf 17114587351)) (node (lf 3490079) (lf 9224480012531250675748) (lf 3490079) (lf 3490079)))) (node (node (node (lf 111061010333836) (lf 3359067) (lf 9076707909254282559538) (lf 111061010333836)) (node (lf 32439284441139) (lf 6420223629252828135454) (lf 32439284441139) (lf 32439284441139)) (node (lf 52232104534031) (lf 1107974028415385612) (lf 52232104534031) (lf 52232104534031)) (node (lf 2023669) (lf 9002902897670079692812) (lf 2023669) (lf 2023669))) (node (node (lf 14295670937) (lf 7895909104260166680592) (lf 14295670937) (lf 14295670937)) (node (lf 8120639513) (lf 7822230227550390878248) (lf 8120639513) (lf 8120639513)) (node (lf 9003002018649834406084) (lf 891803996489564198) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727731871803) (lf 7748380190965030502422) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10478164998020239958042) (lf 9297915701458217795608) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12819292319) (lf 9297996781644673400884) (lf 12819292319) (lf 12819292319)) (node (lf 121510733439131) (lf 1157554860700041298) (lf 121510733439131) (lf 121510733439131)) (node (lf 3350935) (lf 9002920919765170602010) (lf 3350935) (lf 3350935))) (node (node (lf 10920724719606218145800) (lf 6420178592157042720796) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 40136939708425) (lf 9372062995410194464846) (lf 40136939708425) (lf 40136939708425)) (node (lf 106390194915959185433296928) (lf 129751499767816) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3440941) (lf 7748515307749944885286) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13758603405) (lf 3441009) (lf 9224281872839343685702) (lf 13758603405)) (node (lf 16443154611) (lf 7379481342685233922078) (lf 16443154611) (lf 16443154611)) (node (lf 14966972559) (lf 1157554856136638478) (lf 14966972559) (lf 14966972559)) (node (lf 1675407239156768852) (lf 6125057700878335901710) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 10256632915856673923078) (lf 9371765723749927010320) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 67623924949019) (lf 7600959370658021179432) (lf 67623924949019) (lf 67623924949019)) (node (lf 119311441649815) (lf 13288611910) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727732019293) (lf 9076680872263355498518) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 52231030431771) (lf 9150368770466037219352) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564861) (lf 9150485880549023481910) (lf 1564861) (lf 1564861)) (node (lf 6241869853) (lf 6567671468958578475016) (lf 6241869853) (lf 6241869853)) (node (lf 3162383) (lf 9224119724561060380708) (lf 3162383) (lf 3162383))) (node (node (lf 12416524425) (lf 7379454319987958022172) (lf 12416524425) (lf 12416524425)) (node (lf 14564270277) (lf 88520216551438) (lf 14564270277) (lf 14564270277)) (node (lf 974887) (lf 6567680478356856487948) (lf 974887) (lf 974887)) (node (lf 3522871) (lf 9224434977634488516646) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 872488965) (lf 3440961) (lf 115460666966066) (lf 872488965)) (node (lf 11068532865974057410572) (lf 7600833263271384809500) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 50033081294923) (lf 137449759055994) (lf 50033081294923) (lf 50033081294923)) (node (lf 16174882985) (lf 6125012663782550487052) (lf 16174882985) (lf 16174882985))) (node (node (lf 918828892453732493) (lf 3178869) (lf 9002956974950468698186) (lf 918828892453732493)) (node (lf 16443154597) (lf 6863008537417445982238) (lf 16443154597) (lf 16443154597)) (node (lf 5436448841) (lf 1125988427059118094) (lf 5436448841) (lf 5436448841)) (node (lf 16980549845) (lf 91268994875406) (lf 16980549845) (lf 16980549845))) (node (node (lf 100615985504407) (lf 7896134284241535614992) (lf 100615985504407) (lf 100615985504407)) (node (lf 855787295844221082) (lf 9298059825442386935848) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 135804116164759) (lf 14093533217) (lf 135804116164759) (lf 135804116164759)) (node (lf 114852675792889672658419772) (lf 9002920917566147346454) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 86441664369572614550798358) (lf 7600869289869380583448) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1548473) (lf 7896134305132256542774) (lf 1548473) (lf 1548473)) (node (lf 6241755165) (lf 6051171642093026263048) (lf 6241755165) (lf 6241755165)) (node (lf 3440913) (lf 115459727441956) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1122313) (lf 3195211) (lf 135253218738246) (lf 1122313)) (node (lf 34637770711055) (lf 7600896313666168111132) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388872717) (lf 945844441561317384) (lf 44535388872717) (lf 44535388872717)) (node (lf 1639378441399271468) (lf 91268860657676) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 113811198713999) (lf 3244411) (lf 113811198713999) (lf 113811198713999)) (node (lf 101717107957927) (lf 7896107270340352737310) (lf 101717107957927) (lf 101717107957927)) (node (lf 50033618231379) (lf 17248239642) (lf 50033618231379) (lf 50033618231379)) (node (lf 8523800631) (lf 7748515294555805351950) (lf 8523800631) (lf 8523800631))) (node (node (lf 14563877001) (lf 6346391613663047041048) (lf 14563877001) (lf 14563877001)) (node (lf 8389107741) (lf 7600977387255553949740) (lf 8389107741) (lf 8389107741)) (node (lf 5973385241) (lf 17249026170) (lf 5973385241) (lf 5973385241)) (node (lf 14093889002893308837950) (lf 7231871359099246788634) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1319069) (lf 7527172385566955733016) (lf 1319069) (lf 1319069)) (node (lf 11953868503918762827780) (lf 9371864826031473524794) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 6376087583) (lf 7231817306008113594376) (lf 6376087583) (lf 6376087583)) (node (lf 3244315) (lf 7748542328248197529636) (lf 3244315) (lf 3244315)))) (node (node (node (lf 92369178460297) (lf 3293523) (lf 137455463252086) (lf 92369178460297)) (node (lf 11879702701) (lf 8043708243428550230044) (lf 11879702701) (lf 11879702701)) (node (lf 130306960629957) (lf 10805673996) (lf 130306960629957) (lf 130306960629957)) (node (lf 16107815086) (lf 8707664920497642422284) (lf 16107815086) (lf 16107815086))) (node (node (lf 82209907429036952849055752) (lf 3539327) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9076626847213796245654) (lf 9372062969021915398174) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544308438262711230532) (lf 882795697723179044) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 66528440393785) (lf 90170020102166) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 120409073885339) (lf 6420223625954293252120) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228309039) (lf 7527172397661583638574) (lf 4228309039) (lf 4228309039)) (node (lf 51133398278171) (lf 945864784204152902) (lf 51133398278171) (lf 51133398278171)) (node (lf 3162371) (lf 8707664928194223816730) (lf 3162371) (lf 3162371))) (node (node (lf 2751782919) (lf 9371873814539030609944) (lf 2751782919) (lf 2751782919)) (node (lf 47834057990151) (lf 9371900864724097204300) (lf 47834057990151) (lf 47834057990151)) (node (lf 9371950412022486253726) (lf 7231871349203642138632) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3326245) (lf 115459861659686) (lf 3326245) (lf 3326245)))) (node (node (node (lf 42334217707533) (lf 3473761) (lf 7748542345840383574084) (lf 42334217707533)) (node (lf 12282405043) (lf 7527028273677414498334) (lf 12282405043) (lf 12282405043)) (node (lf 14027448523) (lf 1157509776159227918) (lf 14027448523) (lf 14027448523)) (node (lf 2023635) (lf 9076897039547911536652) (lf 2023635) (lf 2023635))) (node (node (lf 14228553880) (lf 6862900443329807499280) (lf 14228553880) (lf 14228553880)) (node (lf 12416622761) (lf 7822239234749645635624) (lf 12416622761) (lf 12416622761)) (node (lf 52232641470487) (lf 1157560355305472038) (lf 52232641470487) (lf 52232641470487)) (node (lf 17114833147) (lf 111060741341206) (lf 17114833147) (lf 17114833147))) (node (node (lf 14832345243) (lf 7600833261072361553944) (lf 14832345243) (lf 14832345243)) (node (lf 9371806279240076607646) (lf 7896161325630509187124) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 138003407855819) (lf 1157559260491448428) (lf 138003407855819) (lf 138003407855819)) (node (lf 3547567) (lf 9076897047244492931098) (lf 3547567) (lf 3547567))) (node (node (lf 11342766245) (lf 7526983236581629083676) (lf 11342766245) (lf 11342766245)) (node (lf 12101460473106039078920) (lf 9372026971011221946454) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1826977) (lf 9076599799773481287688) (lf 1826977) (lf 1826977)) (node (lf 3457327) (lf 9002902911963730853926) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 4630618117) (lf 3547567) (lf 137450899849266) (lf 4630618117)) (node (lf 130304007577741) (lf 6715398554930970476572) (lf 130304007577741) (lf 130304007577741)) (node (lf 181425459019851) (lf 1157507576733286408) (lf 181425459019851) (lf 181425459019851)) (node (lf 16107765928) (lf 7748326142271943819276) (lf 16107765928) (lf 16107765928))) (node (node (lf 43432789811215) (lf 3252619) (lf 9224471026222716846154) (lf 43432789811215)) (node (lf 31339772698647) (lf 7527109338470707314718) (lf 31339772698647) (lf 31339772698647)) (node (lf 5436416017) (lf 17248206870) (lf 5436416017) (lf 5436416017)) (node (lf 139104933028021) (lf 7748380186566983991310) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 100066162573463) (lf 5829873772398985314328) (lf 100066162573463) (lf 100066162573463)) (node (lf 1126003273486450842) (lf 8043744278822639026216) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9076798002144061571270) (lf 15838576673) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664527069) (lf 9224480004834669281302) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 122608365592731) (lf 7527091320773662916632) (lf 122608365592731) (lf 122608365592731)) (node (lf 1515697) (lf 9298140897932261146678) (lf 1515697) (lf 1515697)) (node (lf 16980353243) (lf 7231763262812585050120) (lf 16980353243) (lf 16980353243)) (node (lf 3162391) (lf 137449960325156) (lf 3162391) (lf 3162391)))) (node (node (node (lf 40133315338245) (lf 3342667) (lf 134153975529546) (lf 40133315338245)) (node (lf 11879702695) (lf 8855274910680699322396) (lf 11879702695) (lf 11879702695)) (node (lf 100344827939109294114897932) (lf 1157559253780561928) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127393965) (lf 8707610877302113878028) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 927837191354318991) (lf 3375485) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 105015642841255) (lf 7896125284738862252062) (lf 105015642841255) (lf 105015642841255)) (node (lf 185823505596499) (lf 1157533966220705818) (lf 185823505596499) (lf 185823505596499)) (node (lf 16712130775) (lf 9224263827654508593166) (lf 16712130775) (lf 16712130775))) (node (node (lf 50029859676187) (lf 6862900447727854010392) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091067) (lf 7896134299634698403884) (lf 16980091067) (lf 16980091067)) (node (lf 103972048106303450790821912) (lf 1157540564901183538) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 17114783967) (lf 9224119719063502241818) (lf 17114783967) (lf 17114783967))) (node (node (lf 29140078370853) (lf 8043681219631762702360) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111747322053) (lf 8855419042361449857082) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523604047) (lf 9224065665972369047560) (lf 8523604047) (lf 8523604047)) (node (lf 3375389) (lf 8707809048879858073636) (lf 3375389) (lf 3375389)))) (node (node (node (lf 900812294652559497) (lf 3473749) (lf 8707746006181656166450) (lf 900812294652559497)) (node (lf 11879686313) (lf 9150566931048665137180) (lf 11879686313) (lf 11879686313)) (node (lf 8707854109071898132676) (lf 1157532865769537548) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1657395039200706608) (lf 7305793435686459179020) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 6493974569610265067656) (lf 7526956208386795044880) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3825655861) (lf 6641611585233067819048) (lf 3825655861) (lf 3825655861)) (node (lf 134704470319301) (lf 1157554857613033508) (lf 134704470319301) (lf 134704470319301)) (node (lf 13872528070710259286072) (lf 9002749780780306956310) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 981886983952629915) (lf 7379454317788934766616) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8523341871) (lf 8043681231726390607918) (lf 8523341871) (lf 8523341871)) (node (lf 67626072694859) (lf 1157560357452955718) (lf 67626072694859) (lf 67626072694859)) (node (lf 3227907) (lf 7748515301152875118618) (lf 3227907) (lf 3227907))) (node (node (lf 100617059377319) (lf 9371909843336049639448) (lf 100617059377319) (lf 100617059377319)) (node (lf 118211393167559) (lf 9150666036628746534988) (lf 118211393167559) (lf 118211393167559)) (node (lf 1056863) (lf 9076545756577952743432) (lf 1056863) (lf 1056863)) (node (lf 3408169) (lf 137450094542886) (lf 3408169) (lf 3408169)))) (node (node (node (lf 9887797112474236461060) (lf 3424615) (lf 9003074065242245660740) (lf 9887797112474236461060)) (node (lf 64325255864371) (lf 9297915704756752678942) (lf 64325255864371) (lf 64325255864371)) (node (lf 13893198023) (lf 17248141326) (lf 13893198023) (lf 13893198023)) (node (lf 1728691) (lf 82472901722126) (lf 1728691) (lf 1728691))) (node (node (lf 17044108140551) (lf 6346436645261274316816) (lf 17044108140551) (lf 17044108140551)) (node (lf 16711622825) (lf 9371765736944066543656) (lf 16711622825) (lf 16711622825)) (node (lf 65427317907479) (lf 11946434610) (lf 65427317907479) (lf 65427317907479)) (node (lf 139105067032763) (lf 135249997512726) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 8117414157133615939724) (lf 6862972505321892069400) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 499769) (lf 9372080995515052818484) (lf 499769) (lf 499769)) (node (lf 9224371956933029609626) (lf 1126034055449444385) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227913) (lf 6567788577942053109796) (lf 3227913) (lf 3227913))) (node (node (lf 12416524455) (lf 8043492070646436053020) (lf 12416524455) (lf 12416524455)) (node (lf 110514274869385) (lf 9372026973210245202010) (lf 110514274869385) (lf 110514274869385)) (node (lf 1777873) (lf 9002902895471056437256) (lf 1777873) (lf 1777873)) (node (lf 3227955) (lf 9076707902657212792870) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 2617319431) (lf 3260741) (lf 129755526299716) (lf 2617319431)) (node (lf 130304812884109) (lf 8043591149838238384156) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698537163) (lf 1157516372826439688) (lf 14698537163) (lf 14698537163)) (node (lf 68727060930637) (lf 6567779557548658819084) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9961593097067841052678) (lf 3449251) (lf 9224480052113669275756) (lf 9961593097067841052678)) (node (lf 65424633258023) (lf 8043618172535514284062) (lf 65424633258023) (lf 65424633258023)) (node (lf 16174948559) (lf 1157559254720086038) (lf 16174948559) (lf 16174948559)) (node (lf 2023543) (lf 108861181181966) (lf 2023543) (lf 2023543))) (node (node (lf 117659959279767) (lf 6862891440528599253016) (lf 117659959279767) (lf 117659959279767)) (node (lf 4094124077) (lf 9372080988917983051816) (lf 4094124077) (lf 4094124077)) (node (lf 9076798002144061472918) (lf 16375881844) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445872513900345131228) (lf 7453223280784909303834) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8191210140627843104910) (lf 8043600154838469885976) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2105521) (lf 9372080996614564446262) (lf 2105521) (lf 2105521)) (node (lf 14832803997) (lf 5682272789415183171592) (lf 14832803997) (lf 14832803997)) (node (lf 3375385) (lf 7305793448880598712356) (lf 3375385) (lf 3375385)))) (node (node (node (lf 79791760533807327459983364) (lf 3490125) (lf 134154512400466) (lf 79791760533807327459983364)) (node (lf 3288719405) (lf 7896107269240841109532) (lf 3288719405) (lf 3288719405)) (node (lf 121509793849541) (lf 1157507577001721868) (lf 121509793849541) (lf 121509793849541)) (node (lf 138554371571884) (lf 107761535320076) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 44531361898509) (lf 3473789) (lf 44531361898509) (lf 44531361898509)) (node (lf 135801968418967) (lf 8043708244528061857822) (lf 135801968418967) (lf 135801968418967)) (node (lf 119861130461395) (lf 1157554856941944858) (lf 119861130461395) (lf 119861130461395)) (node (lf 136905775308983) (lf 9076861011850404134926) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1270064574955225115) (lf 7822131139562495524888) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12684992669) (lf 9298140892434703007788) (lf 12684992669) (lf 12684992669)) (node (lf 14564384921) (lf 1157533969039278148) (lf 14564384921) (lf 14564384921)) (node (lf 1056895) (lf 111061009776666) (lf 1056895) (lf 1056895))) (node (node (lf 1315079681447600132) (lf 9371846792941266337816) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 14228717765) (lf 9372026955618059157562) (lf 14228717765) (lf 14228717765)) (node (lf 14967070927) (lf 7231862342004387381256) (lf 14967070927) (lf 14967070927)) (node (lf 3490077) (lf 9224434976534976888868) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1269903) (lf 3424599) (lf 9076689894855773044786) (lf 1269903)) (node (lf 16174686377) (lf 9372062967922403770396) (lf 16174686377) (lf 16174686377)) (node (lf 1695823) (lf 1157554856002420748) (lf 1695823) (lf 1695823)) (node (lf 1974509) (lf 7453376395475658784780) (lf 1974509) (lf 1974509))) (node (node (lf 7674638256168252833928) (lf 5829873768000938803216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639541) (lf 6715425583125804515368) (lf 8120639541) (lf 8120639541)) (node (lf 16443449557) (lf 11141128230) (lf 16443449557) (lf 16443449557)) (node (lf 2056315) (lf 6567788570245471715350) (lf 2056315) (lf 2056315))) (node (node (lf 51131384569883) (lf 7895963151853741735960) (lf 51131384569883) (lf 51131384569883)) (node (lf 12819325087) (lf 7379517383576880857140) (lf 12819325087) (lf 12819325087)) (node (lf 104576584825608357357961242) (lf 1157554860163170378) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293443) (lf 7748524308352129875994) (lf 3293443) (lf 3293443))) (node (node (lf 1384489) (lf 9372080980121890029592) (lf 1384489) (lf 1384489)) (node (lf 14362935495) (lf 9372062994310682837068) (lf 14362935495) (lf 14362935495)) (node (lf 729169) (lf 108860778528776) (lf 729169) (lf 729169)) (node (lf 3522857) (lf 9076599816266155704358) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11611021453) (lf 3285391) (lf 7748542346939895201862) (lf 11611021453)) (node (lf 11363716799950966136868) (lf 7895981169550786134046) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14966972615) (lf 945844441963970574) (lf 14966972615) (lf 14966972615)) (node (lf 68727597867061) (lf 8707556835206096961550) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 30238650327047) (lf 9150359758868735950864) (lf 30238650327047) (lf 30238650327047)) (node (lf 67624059232283) (lf 7896044225443127574568) (lf 67624059232283) (lf 67624059232283)) (node (lf 103367511432038939215052822) (lf 17248583748) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2072701) (lf 7748515298953851863062) (lf 2072701) (lf 2072701))) (node (node (lf 52228882915351) (lf 7822203197156533583896) (lf 52228882915351) (lf 52228882915351)) (node (lf 1056825) (lf 7822320307239519846454) (lf 1056825) (lf 1056825)) (node (lf 6241869909) (lf 6051162634893771505672) (lf 6241869909) (lf 6241869909)) (node (lf 3244301) (lf 7748380198661611896868) (lf 3244301) (lf 3244301))) (node (node (lf 12416524453) (lf 9371657643955939688476) (lf 12416524453) (lf 12416524453)) (node (lf 13490512009) (lf 9372081028500401651824) (lf 13490512009) (lf 13490512009)) (node (lf 1712289) (lf 9224470989938833129480) (lf 1712289) (lf 1712289)) (node (lf 3391797) (lf 9224317884044176670758) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 4764852231) (lf 3342663) (lf 111063962566726) (lf 4764852231)) (node (lf 1062952877965025420) (lf 8043600157037493141532) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 51132458688581) (lf 801729253485199368) (lf 51132458688581) (lf 51132458688581)) (node (lf 1639378441600868428) (lf 7748371178268217606156) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 10671497359) (lf 3162491) (lf 10671497359) (lf 10671497359)) (node (lf 65424633159703) (lf 9371783745845017919518) (lf 65424633159703) (lf 65424633159703)) (node (lf 16174948553) (lf 738678859909857306) (lf 16174948553) (lf 16174948553)) (node (lf 8121147479) (lf 134149948997646) (lf 8121147479) (lf 8121147479))) (node (node (lf 84628054252200188107210760) (lf 7895909108658213191704) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094074909) (lf 7822320301741961707564) (lf 4094074909) (lf 4094074909)) (node (lf 8120901719) (lf 16509837430) (lf 8120901719) (lf 8120901719)) (node (lf 9445872510601273245884) (lf 9076536759274302636058) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 270365) (lf 7379535382582227583000) (lf 270365) (lf 270365)) (node (lf 46734412161093) (lf 9150485882748046737466) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826911) (lf 7231799291609604079624) (lf 1826911) (lf 1826911)) (node (lf 3490073) (lf 9224254832549881741348) (lf 3490073) (lf 3490073)))) (node (node (node (lf 92919001391241) (lf 3162451) (lf 135255768875116) (lf 92919001391241)) (node (lf 7583703085) (lf 7600977378459460927516) (lf 7583703085) (lf 7583703085)) (node (lf 121509793849485) (lf 738678858970333196) (lf 121509793849485) (lf 121509793849485)) (node (lf 16174932143) (lf 134149814779916) (lf 16174932143) (lf 16174932143))) (node (node (lf 44533509398537) (lf 3383707) (lf 44533509398537) (lf 44533509398537)) (node (lf 135801968320663) (lf 9150566932148176764958) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327135158341) (lf 1157516374705487908) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204310192311) (lf 7231817313704694988822) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 102815008792731) (lf 9150296712871999160344) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341815) (lf 7379508373079091216430) (lf 4228341815) (lf 4228341815)) (node (lf 14564270233) (lf 1157559257807093828) (lf 14564270233) (lf 14564270233)) (node (lf 2105599) (lf 135250265948186) (lf 2105599) (lf 2105599))) (node (node (lf 12080971941) (lf 7896134288639582126104) (lf 12080971941) (lf 12080971941)) (node (lf 5839069255) (lf 9150548940839411433544) (lf 5839069255) (lf 5839069255)) (node (lf 14967038111) (lf 9076536749378697986056) (lf 14967038111) (lf 14967038111)) (node (lf 3178789) (lf 97867675353126) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1155085) (lf 3318163) (lf 9224281861844227407922) (lf 1155085)) (node (lf 168228903354419) (lf 6641584558137745408030) (lf 168228903354419) (lf 168228903354419)) (node (lf 12322848423588720623686) (lf 1157560353560641548) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 2056437) (lf 9076689873965052117004) (lf 2056437) (lf 2056437))) (node (node (lf 14295670941) (lf 8043483056850111528976) (lf 14295670941) (lf 14295670941)) (node (lf 12416639157) (lf 7896017203845363302440) (lf 12416639157) (lf 12416639157)) (node (lf 1761367) (lf 1157540564095877158) (lf 1761367) (lf 1761367)) (node (lf 69827243499579) (lf 9076545764274534137878) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 85837127663781805736280076) (lf 9371702677753190219800) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17114325175) (lf 7822320306140008218676) (lf 17114325175) (lf 17114325175)) (node (lf 138003542139083) (lf 1157559258746617938) (lf 138003542139083) (lf 138003542139083)) (node (lf 3416479) (lf 9076707896060143026202) (lf 3416479) (lf 3416479))) (node (node (lf 10920724719606218129416) (lf 6641539521041959993372) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 44535120437257) (lf 9372081009808703979598) (lf 44535120437257) (lf 44535120437257)) (node (lf 1827037) (lf 134149546344456) (lf 1827037) (lf 1827037)) (node (lf 3457325) (lf 9076680881059448520742) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13758734477) (lf 3457393) (lf 9224317901636362715206) (lf 13758734477)) (node (lf 12416622757) (lf 8043564129339985739806) (lf 12416622757) (lf 12416622757)) (node (lf 8191291231262545068174) (lf 1098966829294845966) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1675407239156768820) (lf 90169483231246) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 10256777031044749778950) (lf 8043618164838932889616) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 11585104751533025091634) (lf 7822320299542938452008) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 122609976631495) (lf 17248600134) (lf 122609976631495) (lf 122609976631495)) (node (lf 68727732019261) (lf 9224254824853300346902) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 34636696838159) (lf 9297942723055982067736) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564857) (lf 9371846809433940754486) (lf 1564857) (lf 1564857)) (node (lf 6241820749) (lf 7231754255613330292744) (lf 6241820749) (lf 6241820749)) (node (lf 3211535) (lf 97867541135396) (lf 3211535) (lf 3211535))) (node (node (lf 6789194545579406164104) (lf 7600815248872875294748) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 119310502109321) (lf 88521021857818) (lf 119310502109321) (lf 119310502109321)) (node (lf 581671) (lf 8707502790911056789516) (lf 581671) (lf 581671)) (node (lf 3359035) (lf 9224471006431507546150) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 2483101701) (lf 3473729) (lf 129754318340146) (lf 2483101701)) (node (lf 90673421238059478307602444) (lf 8043555121041219354652) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1486237360290627659) (lf 725156514947497992) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16711753897) (lf 84671790792716) (lf 16711753897) (lf 16711753897))) (node (node (lf 1171471) (lf 3228021) (lf 9076743951245441122378) (lf 1171471)) (node (lf 9002857885867424759972) (lf 8043600158137004769310) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7583965261) (lf 1157562552718147598) (lf 7583965261) (lf 7583965261)) (node (lf 16980549813) (lf 6567788565847425204238) (lf 16980549813) (lf 16980549813))) (node (node (lf 118208171548823) (lf 9372026932528314974224) (lf 118208171548823) (lf 118208171548823)) (node (lf 1126004373065261234) (lf 7822347321140702724136) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 135804653068487) (lf 14094180434) (lf 135804653068487) (lf 135804653068487)) (node (lf 114852675792889672658288700) (lf 9076707893861119770646) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86441664369572614550765582) (lf 7896017195049270280216) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548465) (lf 9371873831031705026614) (lf 1548465) (lf 1548465)) (node (lf 8389369885) (lf 6124958618387998687240) (lf 8389369885) (lf 8389369885)) (node (lf 3457297) (lf 129753378816036) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13745036271623) (lf 3244363) (lf 137452242026566) (lf 13745036271623)) (node (lf 11142112670088899641358) (lf 7822257242551085383708) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 59928551661581) (lf 1157540562082611208) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091597) (lf 6567788564747913576460) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11745353871) (lf 3277179) (lf 11745353871) (lf 11745353871)) (node (lf 101717107957911) (lf 8043681222930297585694) (lf 101717107957911) (lf 101717107957911)) (node (lf 1522266157846528083) (lf 882794047985975322) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 69826975031351) (lf 9076680867865308987406) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7969822190145161576584) (lf 6420178589958019465240) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12685107381) (lf 8043699245025388494892) (lf 12685107381) (lf 12685107381)) (node (lf 8120901705) (lf 1157532868319674418) (lf 8120901705) (lf 8120901705)) (node (lf 17114816759) (lf 7453232287984164061210) (lf 17114816759) (lf 17114816759))) (node (node (lf 1319065) (lf 7600959361861928157208) (lf 1319065) (lf 1319065)) (node (lf 1459208065542299652) (lf 8043708259921224646714) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 6376054863) (lf 8707556831907562078216) (lf 6376054863) (lf 6376054863)) (node (lf 3277083) (lf 9002920925262728740900) (lf 3277083) (lf 3277083)))) (node (node (node (lf 109961364504713) (lf 3342675) (lf 7305793456577180106802) (lf 109961364504713)) (node (lf 11879702697) (lf 8043735265026314502172) (lf 11879702697) (lf 11879702697)) (node (lf 121509793800333) (lf 17248124940) (lf 121509793800333) (lf 121509793800333)) (node (lf 139654084542638) (lf 9002812825677532119052) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 79724190736521) (lf 5756068777307456864272) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653869361651826838) (lf 9372080983420424912926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311307530437) (lf 1157532867380150308) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528305946681) (lf 7231862349700968775702) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12550660251) (lf 6641584554839210524696) (lf 12550660251) (lf 12550660251)) (node (lf 4228309023) (lf 7600959373956556062766) (lf 4228309023) (lf 4228309023)) (node (lf 67626206978075) (lf 1157554859894734918) (lf 67626206978075) (lf 67626206978075)) (node (lf 3187075) (lf 9224173762259030786074) (lf 3187075) (lf 3187075))) (node (node (lf 3691372583) (lf 7896161310237346398232) (lf 3691372583) (lf 3691372583)) (node (lf 5302181895) (lf 8855419052257054507084) (lf 5302181895) (lf 5302181895)) (node (lf 778333) (lf 7305658325498614562824) (lf 778333) (lf 778333)) (node (lf 3211559) (lf 129753513033766) (lf 3211559) (lf 3211559)))) (node (node (node (lf 24740957888517) (lf 3490145) (lf 9224281871739832057924) (lf 24740957888517)) (node (lf 102266796671155) (lf 7822176178857304195102) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027448519) (lf 1157516373229092878) (lf 14027448519) (lf 14027448519)) (node (lf 2023603) (lf 9224479999337111142412) (lf 2023603) (lf 2023603))) (node (node (lf 14228553884) (lf 7526983229984559317008) (lf 14228553884) (lf 14228553884)) (node (lf 12416622745) (lf 7896026211044618059816) (lf 12416622745) (lf 12416622745)) (node (lf 65426781003847) (lf 1125991177113255974) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204713140411) (lf 115458787917846) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 12684861581) (lf 7895981166252251250712) (lf 12684861581) (lf 12684861581)) (node (lf 516157) (lf 9298140896832749518900) (lf 516157) (lf 516157)) (node (lf 9224371956933029675210) (lf 1157560360003092588) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3383707) (lf 9224470999834437779482) (lf 3383707) (lf 3383707))) (node (node (lf 97318121824393) (lf 7600770212876601507868) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912455614661) (lf 9372062999808240975958) (lf 114912455614661) (lf 114912455614661)) (node (lf 1810649) (lf 9224173752363426136072) (lf 1810649) (lf 1810649)) (node (lf 3506479) (lf 9224263840848648126502) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 4630814725) (lf 3178821) (lf 108864805060676) (lf 4630814725)) (node (lf 103915460010125) (lf 6862972507520915324956) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410416455883) (lf 1157509775756574728) (lf 120410416455883) (lf 120410416455883)) (node (lf 16644636840) (lf 9076491715581447454732) (lf 16644636840) (lf 16644636840))) (node (node (lf 43433863553039) (lf 3375481) (lf 9224480033421971603530) (lf 43433863553039)) (node (lf 65424767508503) (lf 7600896314765679738910) (lf 65424767508503) (lf 65424767508503)) (node (lf 7583965201) (lf 1062938032812687382) (lf 7583965201) (lf 7583965201)) (node (lf 136905641074869) (lf 9224119712466432475150) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 117658348617879) (lf 6198808653873847435288) (lf 117658348617879) (lf 117658348617879)) (node (lf 1126004372998078618) (lf 9150548923247225389096) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8191327264458147414166) (lf 15839010924) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104664527037) (lf 90170288537626) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 7010483411371519295630) (lf 7600878297068635340824) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1515681) (lf 9371927874227233570870) (lf 1515681) (lf 1515681)) (node (lf 14832853149) (lf 9002650693891923230728) (lf 14832853149) (lf 14832853149)) (node (lf 3211543) (lf 7231925407792333471780) (lf 3211543) (lf 3211543)))) (node (node (node (lf 22541666230281) (lf 3375437) (lf 135253487173706) (lf 22541666230281)) (node (lf 12819226791) (lf 9150422815860589019164) (lf 12819226791) (lf 12819226791)) (node (lf 114912724082885) (lf 1107974028146950152) (lf 114912724082885) (lf 114912724082885)) (node (lf 138554573168844) (lf 9002758782482003574796) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 1187857) (lf 3391869) (lf 1187857) (lf 1187857)) (node (lf 105015642841239) (lf 8043699237328807100446) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410953392339) (lf 1157536165243994138) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130743) (lf 7748542316153569624078) (lf 16712130743) (lf 16712130743))) (node (node (lf 50031738724379) (lf 7379409281792660979736) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058221) (lf 9298086849239174463532) (lf 12685058221) (lf 12685058221)) (node (lf 14564384981) (lf 1157554858552557618) (lf 14564384981) (lf 14564384981)) (node (lf 17114783935) (lf 97866870046746) (lf 17114783935) (lf 17114783935))) (node (node (lf 1315079681447624741) (lf 8855337958876459368472) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 116561924391109) (lf 9150566947541339553850) (lf 116561924391109) (lf 116561924391109)) (node (lf 6375989279) (lf 6125057697579801018376) (lf 6375989279) (lf 6375989279)) (node (lf 3391773) (lf 9076743930354720194596) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1171597) (lf 3490133) (lf 9076680887656518287410) (lf 1171597)) (node (lf 11879686289) (lf 9298140883638609985564) (lf 11879686289) (lf 11879686289)) (node (lf 8117504253868195217548) (lf 891801246301208588) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577380161132188794928) (lf 7453367388276404027404) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 7674566190327676371080) (lf 7822104113566684741648) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3825655833) (lf 6715398561528040243240) (lf 3825655833) (lf 3825655833)) (node (lf 14295916741) (lf 1098968479837356068) (lf 14295916741) (lf 14295916741)) (node (lf 13872528070710125068344) (lf 9076536757075279380502) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1286173) (lf 7527028270378879615000) (lf 1286173) (lf 1286173)) (node (lf 8523341855) (lf 9150485876150976970798) (lf 8523341855) (lf 8523341855)) (node (lf 50033349713947) (lf 1126008769299300422) (lf 50033349713947) (lf 50033349713947)) (node (lf 3252619) (lf 9076680874462378754074) (lf 3252619) (lf 3252619))) (node (node (lf 11678318759) (lf 9371927857734559154200) (lf 11678318759) (lf 11678318759)) (node (lf 117661570236615) (lf 9298239989218691383372) (lf 117661570236615) (lf 117661570236615)) (node (lf 761945) (lf 9224119709167897591816) (lf 761945) (lf 761945)) (node (lf 3424553) (lf 7231925408891845099558) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9887797121270329483268) (lf 3178861) (lf 9076861041537218084932) (lf 9887797121270329483268)) (node (lf 64324987412517) (lf 6862963501421172195358) (lf 64324987412517) (lf 64324987412517)) (node (lf 113813078204559) (lf 801729253887852558) (lf 113813078204559) (lf 113813078204559)) (node (lf 1126035163149123762) (lf 7748308128972945932302) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 30238650343447) (lf 6715389541134645952528) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622809) (lf 7379535391378320605224) (lf 16711622809) (lf 16711622809)) (node (lf 65426780905495) (lf 17248436274) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114816731) (lf 137449020801046) (lf 17114816731) (lf 17114816731))) (node (node (lf 1302559) (lf 7379481339386699038744) (lf 1302559) (lf 1302559)) (node (lf 499761) (lf 7379535399074901999670) (lf 499761) (lf 499761)) (node (lf 9224362949183415074970) (lf 1126034055919255668) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260681) (lf 7231871364596804927524) (lf 3260681) (lf 3260681))) (node (node (lf 11342766217) (lf 8855148809891132719132) (lf 11342766217) (lf 11342766217)) (node (lf 14027399367) (lf 9298276025712291807322) (lf 14027399367) (lf 14027399367)) (node (lf 2105561) (lf 9224263824355973709832) (lf 2105561) (lf 2105561)) (node (lf 3277107) (lf 9224281855247157641254) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 4764803079) (lf 3293509) (lf 134153572876356) (lf 4764803079)) (node (lf 846773498580074636) (lf 6863008536317934354460) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 119860593524939) (lf 9127075848) (lf 119860593524939) (lf 119860593524939)) (node (lf 68727060930605) (lf 7231862344203410636812) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9961593105863934074886) (lf 3473785) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 65424633258007) (lf 8855274911780210950174) (lf 65424633258007) (lf 65424633258007)) (node (lf 14027448465) (lf 1107967980363235350) (lf 14027448465) (lf 14027448465)) (node (lf 8523817079) (lf 111060204470286) (lf 8523817079) (lf 8523817079))) (node (node (lf 1253401) (lf 7379400274593406222360) (lf 1253401) (lf 1253401)) (node (lf 4094124061) (lf 9371765739143089799212) (lf 4094124061) (lf 4094124061)) (node (lf 9076798001593970114710) (lf 17248977012) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445872513900345131196) (lf 7748371185964799000602) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8191210140627843072142) (lf 9150404799263056248856) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 2105505) (lf 7822320309438543102010) (lf 2105505) (lf 2105505)) (node (lf 16980353229) (lf 6051207670890045292552) (lf 16980353229) (lf 16980353229)) (node (lf 3408153) (lf 7453367401470543560740) (lf 3408153) (lf 3408153)))) (node (node (node (lf 79791760605864921497911300) (lf 3359055) (lf 135254024044626) (lf 79791760605864921497911300)) (node (lf 3288719377) (lf 8043681221830785957916) (lf 3288719377) (lf 3288719377)) (node (lf 130305886871749) (lf 725164211797442572) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135039063399170220) (lf 108861046964236) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 26939175854089) (lf 3506557) (lf 26939175854089) (lf 26939175854089)) (node (lf 105015642742935) (lf 8043735266125826129950) (lf 105015642742935) (lf 105015642742935)) (node (lf 1744981) (lf 1157559254988521498) (lf 1744981) (lf 1744981)) (node (lf 17114783959) (lf 9076897040647423164430) (lf 17114783959) (lf 17114783959))) (node (node (lf 1270064576834273307) (lf 7895918115857467949080) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 16980091053) (lf 9372026947921477763116) (lf 16980091053) (lf 16980091053)) (node (lf 14564368585) (lf 945863684692525124) (lf 14564368585) (lf 14564368585)) (node (lf 1056893) (lf 115459056353306) (lf 1056893) (lf 1056893))) (node (node (lf 99517413531813) (lf 7600977376260437671960) (lf 99517413531813) (lf 99517413531813)) (node (lf 14228750533) (lf 9372062984415078187066) (lf 14228750533) (lf 14228750533)) (node (lf 14967070879) (lf 7305649318299359805448) (lf 14967070879) (lf 14967070879)) (node (lf 3359007) (lf 9076897052742051069988) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1663119) (lf 3539287) (lf 7748542335944778924082) (lf 1663119)) (node (lf 16174686353) (lf 9372080982320913285148) (lf 16174686353) (lf 16174686353)) (node (lf 44535523139599) (lf 1098966829160628236) (lf 44535523139599) (lf 44535523139599)) (node (lf 1974481) (lf 7748524300655548481548) (lf 1974481) (lf 1974481))) (node (node (lf 12147990681) (lf 6862891436130552741904) (lf 12147990681) (lf 12147990681)) (node (lf 3825541145) (lf 7379508369780556333096) (lf 3825541145) (lf 3825541145)) (node (lf 14832804037) (lf 17248337958) (lf 14832804037) (lf 14832804037)) (node (lf 69827377979483) (lf 7231871356900223533078) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 10478020867438799962124) (lf 8043537104443686584344) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 17114325179) (lf 9371765743541136310324) (lf 17114325179) (lf 17114325179)) (node (lf 104576584825608357357895706) (lf 1157559258209747018) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3318163) (lf 9002902905366661087258) (lf 3318163) (lf 3318163))) (node (node (lf 22542605918217) (lf 6198817663272125448220) (lf 22542605918217) (lf 22542605918217)) (node (lf 14362984647) (lf 9372081008709192351820) (lf 14362984647) (lf 14362984647)) (node (lf 1056857) (lf 111059801817096) (lf 1056857) (lf 1056857)) (node (lf 3375405) (lf 9224173768856100552742) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13758505101) (lf 3375473) (lf 9002920943954426413126) (lf 13758505101)) (node (lf 12685058227) (lf 8043555122140730982430) (lf 12685058227) (lf 12685058227)) (node (lf 122609439662223) (lf 1157540562485264398) (lf 122609439662223) (lf 122609439662223)) (node (lf 66528305913909) (lf 9002704740385986658318) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 47830836371463) (lf 9371720687753653223440) (lf 47830836371463) (lf 47830836371463)) (node (lf 34638576115739) (lf 8043618178033072422952) (lf 34638576115739) (lf 34638576115739)) (node (lf 119311441748167) (lf 13288128545) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727732084845) (lf 8707745990788493377558) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 34636696870927) (lf 7895990173451506008088) (lf 34636696870927) (lf 34636696870927)) (node (lf 1056817) (lf 7896107283534492270646) (lf 1056817) (lf 1056817)) (node (lf 6241869901) (lf 6124949611188743929864) (lf 6241869901) (lf 6241869901)) (node (lf 3293453) (lf 9002758795676143108132) (lf 3293453) (lf 3293453))) (node (node (lf 11342749833) (lf 6420223628153316507676) (lf 11342749833) (lf 11342749833)) (node (lf 14027399365) (lf 9372081032898448162936) (lf 14027399365) (lf 14027399365)) (node (lf 9445732885817342951584) (lf 9224479997138087886856) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3424565) (lf 9003074048749571244070) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 2617434119) (lf 3408201) (lf 115462009143366) (lf 2617434119)) (node (lf 1062952877763625100) (lf 9371765730346996776988) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928551710789) (lf 882794046778015752) (lf 59928551710789) (lf 59928551710789)) (node (lf 1639378441600868396) (lf 9002749775282748817420) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 11745239183) (lf 3187075) (lf 11745239183) (lf 11745239183)) (node (lf 93694038668630720082395158) (lf 7527172388865490616350) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14027399313) (lf 1157515274522755098) (lf 14027399313) (lf 14027399313)) (node (lf 8121147447) (lf 135249460641806) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330573028833030774792) (lf 8043483061248158040088) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8389107765) (lf 7896107278036934131756) (lf 8389107765) (lf 8389107765)) (node (lf 5973401625) (lf 17248993398) (lf 5973401625) (lf 5973401625)) (node (lf 14093889002893577470014) (lf 9224110711864247484442) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 270361) (lf 7600896311467144855576) (lf 270361) (lf 270361)) (node (lf 42336097181701) (lf 9298059835337991585850) (lf 42336097181701) (lf 42336097181701)) (node (lf 6376087639) (lf 9076473698983914684424) (lf 6376087639) (lf 6376087639)) (node (lf 3522841) (lf 7453376408669798318116) (lf 3522841) (lf 3522841)))) (node (node (node (lf 110511187435657) (lf 3195219) (lf 137454792163436) (lf 110511187435657)) (node (lf 3288670225) (lf 8043699236229295472668) (lf 3288670225) (lf 3288670225)) (node (lf 130305886871693) (lf 1157515273583230988) (lf 130305886871693) (lf 130305886871693)) (node (lf 17114456239) (lf 135249326424076) (lf 17114456239) (lf 17114456239))) (node (node (lf 82209907356971112272592904) (lf 3441023) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 7010591510958326464662) (lf 9298140884738121613342) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12544200349672429731908) (lf 11006148641) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1144050661371592886) (lf 8707556839604143472662) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 120407194837147) (lf 9297870665461944008728) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341807) (lf 8043618181331607306286) (lf 4228341807) (lf 4228341807)) (node (lf 16711884953) (lf 1157560357318737988) (lf 16711884953) (lf 16711884953)) (node (lf 2105597) (lf 137449289236506) (lf 2105597) (lf 2105597))) (node (node (lf 12081004709) (lf 8043708241229526974488) (lf 12081004709) (lf 12081004709)) (node (lf 47833655336967) (lf 9372026963314640552008) (lf 47833655336967) (lf 47833655336967)) (node (lf 17114587343) (lf 9224110701968642834440) (lf 17114587343) (lf 17114587343)) (node (lf 3227941) (lf 107763280150566) (lf 3227941) (lf 3227941)))) (node (node (node (lf 15944059559941) (lf 3375457) (lf 9224317890641246437426) (lf 15944059559941)) (node (lf 168229171789875) (lf 6715371534432717832222) (lf 168229171789875) (lf 168229171789875)) (node (lf 100948774286038799349235726) (lf 1157562552583929868) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2007251) (lf 9224263826554996965388) (lf 2007251) (lf 2007251))) (node (node (lf 12080873624) (lf 9371648630159615164432) (lf 12080873624) (lf 12080873624)) (node (lf 12416639145) (lf 8043591156435308150824) (lf 12416639145) (lf 12416639145)) (node (lf 48934106587207) (lf 1157554857747251238) (lf 48934106587207) (lf 48934106587207)) (node (lf 1702429936701104218) (lf 97866601611286) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 10478164998020239958028) (lf 6420241640352802766872) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12819226783) (lf 7896107282434980642868) (lf 12819226783) (lf 12819226783)) (node (lf 122610245066955) (lf 1108000967859552338) (lf 122610245066955) (lf 122610245066955)) (node (lf 3449251) (lf 9002956948562189631514) (lf 3449251) (lf 3449251))) (node (node (lf 97318121824421) (lf 6715326497336932417564) (lf 97318121824421) (lf 97318121824421)) (node (lf 48933166948361) (lf 9298140914424935563348) (lf 48933166948361) (lf 48933166948361)) (node (lf 1827033) (lf 135249057988616) (lf 1827033) (lf 1827033)) (node (lf 3506477) (lf 9224254833649393369126) (lf 3506477) (lf 3506477)))) (node (node (node (lf 112710479126669) (lf 3482023) (lf 9224434995226674561094) (lf 112710479126669)) (node (lf 16443187381) (lf 6862999530218191224862) (lf 16443187381) (lf 16443187381)) (node (lf 5436465225) (lf 1157559254183215118) (lf 5436465225) (lf 5436465225)) (node (lf 1675405039931916340) (lf 7231862345302922264590) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 10256777044239291973655) (lf 7600977371862391160848) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 94905178124558541550665754) (lf 7896107275837910876200) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122609976631447) (lf 13556596769) (lf 122609976631447) (lf 122609976631447)) (node (lf 68727329366109) (lf 7453376400973216923670) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 52228882882575) (lf 9371729699350954491928) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564849) (lf 7896125297933001785398) (lf 1564849) (lf 1564849)) (node (lf 8389369941) (lf 7305541231908302716936) (lf 8389369941) (lf 8389369941)) (node (lf 3244303) (lf 107763145932836) (lf 3244303) (lf 3244303))) (node (node (lf 1417261) (lf 8043537106642709839900) (lf 1417261) (lf 1417261)) (node (lf 13490495625) (lf 141303082745889) (lf 13490495625) (lf 13490495625)) (node (lf 196820500791334) (lf 9002650696090946486284) (lf 196820500791334) (lf 196820500791334)) (node (lf 3350935) (lf 107764085456946) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p35862 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38fa112c88d0efd055601481710bf602dc0d081550532089404785a70b9a0bf4002800121ca103418b882510521d2c3a9878f114e03f407d828d080e43ac3b386df11761cd42d4872485fb096401481a105fa1032270c4e509c2176a17ec00500022094414874b0ea61e3c3d382fc8b9b153c2a985fb0cd640e4332904485fb04e407d831705fa101c45e87fc8b4f014c278c667205d0a6614c8325063a0dc42d3857b000e00140d080b7005600a40b887c919da0a740aa80b900120004278809b0ef61dfc3a3874f10de22143c880fd0b3e17f486e86230aa61732311c82f0f4113c62d3817102aa053c003845509e21e8422c854f0aa600ac01487c9053a02bc0048007113a188c04288a507a60fac41b46238c46228480748a59f02084c81048a18c4620de80c85012025188e22490330cca40f2278c455005600a40b887c9053a055400084f110de1d1c3c690ec89e30a6419283710b4e001c00281a1016e00ac01481710f9233b427884050c491736330866b208513c60038005034202dc01580290f9233b405c8009105d0a662d3857b000e00140d080b7005600a40b887c919da0a64146815521d6101c0af87670f5e1ecc41b88530eba1d84401883321be1cec2eb85cd005600a40b887c9053a001c000862301361dec3bf87470e9e21bc3c880fd0bfa187c278854f0f41188e39d85d70b9a00ac01481710f920a7405c8009000a001c22a88a1114a1d1c43786230f4211642a78553113a3474684850119f522963e4829d00021e3407e85fd09e2153c22e48a1880a10a22d3c007000a068405b802b005205c43e48ced02aa02e400480010b4e026c3bd877d0e8e1d2c43787a3104a04e42068317114a1e86029902b04f23e0a2d3c455000e00140d080b7005600a40b887c919da0a7400085a7062e0c9409c87a10f461ea43a3874b0eae21bc3c788a901fa13742fe86e1114222761eb9021204a409c32a889c9143187c32583d7204a409c44ec7270c81169e0038005034202dc015802902e21f246768299051a055405c8009000243ac20387670ffa20dc45d889d114204e43d187a70e961d4c3c7882901fa169c2fe845d08161614216815f106621fc3d948a1800a068405b802b00521f24203876711761ff4146829921d6096417e84550f920a6414e800121e21b7c450874b0f1e43b607e84dd0bfa43b2878c7350b5a1c9244ec7c905320a3444e81390f421d1c43790e70c3d22763e4829904b20bf43e48299051a0a7400090e70c3e21bc3a3878d113a03f436f85a721df1cd439244078f5a200420350ed87ae199c81250eb8e6e161c1bc815f100643a645887aea1cf1cec32890cf86f221f443f880699db0c8410187d90fba1d743b088030f66101e86790de82ab05c401480b7017206840048005000e00042038155011e33b414980fb0f1a1e3c3a3874b10de1fac412826104ba0bcc0978269081a2294815c0531f0640ac869c213037d229645287370e76187a676c029034202bc676831721a643942a785fb2016199480250e582721e9c3a988290819434e029900299db001c004814f21a633b40028001038e03ec3c6878f0e8e1d2c43788250bfa229420484191ffe4004871c3eb07652296417858702be1ebc3d9875d0ec221e4419865108521882417c6250c3e16142148651106222c443c48279082174e44688a482ab05c4203814f005200ac0578009000e1f241498ced0ba60c5c18e832502aa209c09c882f21a7434c0428fff0892401a869cf7d0426401a417c02b00521f241498ced053a02e40d08009000217f4417809b0ef61dfc3a3874f10de22143c8861f01fa192c2cf90dd21a520be0048005000211542d090e309ba03f43c6874710de1894202842908ba436441750e39ffe4004870c3eb079d434e7ff900b2002402436890ba904f00ac01487c9052600043d1874b0efa1e3c04d80fd08aa0f0c26e83d72001174e015802902e21f2414e8293016e0684002800121be200440187670eba214c3d7815f0b8e173c2bd85810b0a17f4029900308162094413874b0e9e1e3c42090d301f9101e0a78029005602dc0d080af000a001c00081ff06420214101841900a61f643ee875d0ec2200c3d9815f0ba615ec86f80fb0f921e3c047874b0fd620942038f832006097413481bea1bf0a3414c8378a1bb19f4340851d094a176c278885f21b722f442950d9917a20da422c4ab108a1a043ab888aa1af09e40df50d5850a06fa869c4ab09e143463fa87f70eba1d7c40187b106f2433e2e9815e8f9300040e580fb0f921e4e43a87929a9b19ac6a650a9a15210323a6c74d0005433685387a48eab000c3ab87549a9b198c6a650cb91461df2864c503022935363a1873d0c820e0c39f873d0716353418286f29a9b432423685fd0bf63532864c5e90bc619a42b450c7914620fa3e2c88d104d1d6e3ad87c4a18b10e41db50c3a13a20f284bc003212e06d2860c25f216e12aa85fc85d108942f643a8842a1770fac30450b9895a098485bc84510ba1fc285ac8a30fd542ce1498c98a1630a5413050af8fd21ef644f87bca15b09bc12f4773913e1dca3f7c8750fdd42ae20590a98006209c853c88d0e99429600781b0a147427c1d3482b90ba20aa850c41f0815427e411909d913e203a84dc1b32133000c84bc7bd113e1d1240dc8a31035) (ReplayFast.packedGroup 6 0x25a404789849227244c047891a94e303ac04381a70b4e14642ef85e70bde14e429e853f0a6a06445318aa515462aa44f1873901ae2a0433b82d502aa0ab42be857f153e2aac19c839902da0cec0418a7106361b2613a837909db1fd44588802855b1ce426288490eba218444885db09da1b2a0aac24d14e20c6c13a87f70ebe1f6c10140e982e204a40758029005602dc0d08087000a001c15686d501d20b2c1be83852056055449182e505be24a449590d1061633b20aac38506fa0bac86f830b14c103a6156815502e203ac0168029005602e40d08009000a001c01290c70d92248c716892f0daa053c0048005000e38540748e1721ba0382074c0e90daa053c13c80e121ba390c71482fb125a43b61a8835303a503a61c1837b0daa053c07490ed21ba444270ac005000e443c8808277064e0a0449682fb1c29440e2558f99827221043d2c88d0f4938b6012802901d6431c0b8802d000e001400481a1017200ac15686c9125e248c716910f06f60e0c7cc86d5029e03847bf90dd87060dec26b84d922061c64192893e9f331b540a78129036e09e4492830d064224b4070910314d938b60128029218e00b4015814f015e021c004800701be38b47cc8277064e24b417d8f7c9f331b540a780e11f323dfa663ccc7198a0e627ccc129099e135c029830b0ade24b409789389c5b24bc491814f036e0214094828104f2038445283ad14db0bec7ff46c98daa053c07585a70a32179c2f785390a7a14fc29a90dd01ce2a945518aa906f6160439c8a6d076a38b433884c510921d7443088910bb613b43644e2d8e323e643398aaa94db2a8c36a8285076a1c645558673202d0ab60b8812901d600b4014802b016e06840438009000a001c1568e2d06fa40ac53650ed92520c740a78e29220603a2536c14f21da0e441c68385029e0b9c17582ef14c629ac52e831d01ce44640dc8a591c2e135c1d684d914ca387c2c2867502be29b43d9871d0ec2184c3ee8206a23306f410b51138a461312888c1e51c2d440e26b83ad09b224c42c2815f0f661d84419842d0c261c7449f861521f3181449d4e2d804a001c0028009034202e40158029005a055415680eb218e440c1bd814f02e243e4491892f2222037c889814f01be03847168e17222f13641434e2d83ca38b288ac32109ae0eb4498858502be1ecc3b087dd040e184c30d871d127d38b64928e29075a1814498893b0c3218cc716511384f219ac71151118052009407590c702e200ac00380050012068405c802d055a43e4491814f222206dc70b8e2301c219ac26c90f6a223009401480eb218e05c400380050012068405c802b005a0ab487c910f829e037a87cc14f01d6169c28c85390a7a14fc29a80e714c62a945518aa90b021ce48868a71064243e2886c1b722170ed470b510382e2440a884c6071279441e49f86751279440e0a790dd1246440c06f510583ca38a2881d1010502384a880cc471c4a31141cc81df1c2543fe126832f036e43f661f8c3d073143ee126832f036e085a86ec14f01d6169c86e85190a7214f429f853514e22a945518aa90642160439c90f982be1ebc3d8875d0ebe218442584e1097d434618e90d0a1eb069c2d385ef073143ce0af82750f6222543fb50c78252021c0d190c7031d0ab61568171025203ac014802b016e06840438005000e43cc165837d070a40ac1828ced062e437c49182e505be24a4868892aa1e70ab40aa814f02e204a4075802d005200ac05b81a1015e021c0048005000e009487a837b070243cc8638923125e038406f86890a6e43dc14380850b220eb426d81e50cd23f7a863c1291a3a04bc86350f3829e169c2ef85e70bda14e429e819101ce298c55183b50b0243e40428a7100a60c8487950f9836e43dc32e8f9ca1eb053c09480eb205643d4491892f01c2037c344853721ee02142c883ad09b6199433484b10c0e0b0c8398937127a1a8449550f7836e0cbc14350f5829e169c86e85e70bda14e429e808514e22a8c1da805306421604879c44d02be184c3da82070ec61f7a876c92321d70b9406f50df862e0b2c17382eb05c2297452f90d184b60cf48688270a1bb069c2d385ef0a7214f40738a6321af0cbc1268398a18f0e04043819106be177c2db85c10b4e25e404789bea057068c0c74d1d8702021c0c8835506be177c2e085a71a13267c047896c914b0c14452818f125a17345454ced94c20bac4964cd78f6a0de43b18808914b068c0d3892c9143256c2e68b04913b33bc675839890df334c66b8398906f0d44182477d81be1df4073482594f6173449342ad855a053c0b880eb0052001c01280010cce19ac33688251f763ec427580fd095a20be863878e904b09e406f80e7037a1e86175877d8a72169a17ec27901bd0ab60a780eb000e0094156854f0cd619b46b182fd1f6117360d3853d024d169e0d38126855b014c0aa8129000e0ab43358fef1f56074c13c81bf04ce083c1a9830a855b001c15690d71f050ab67e18d011f06340c15282ad041e08241cc44078efa228c412415582e200a40028155080e169c2e68e328ea712ac392c40b0c471f1442045cd85f617322d3c1550b4d1736000829301f61e3c3a587eb04c1169e2fd80051c82198c71f440782aa17ec002828c85fb09e407380df037a14e4175812685330c94875428d8cce)) (q (ReplayFast.packedGroup 6 0x17bc29c853d0a7e14d40c8819706760d541ad835f06c6080c09f80d70dda1f5c0c787350e722f020c7ca030aea063c5af825b16ed280e5b0825b16f11f5e5dd8b5d16ea1ce412d46ed973a1ce45cb8b991736166e2ba818e84070cec1018aef16062b844fd83170e720b441b2ccd702ad080e073833b06ca286451d8a3514722884350873505a2166c0db8a03062a0de410188030dd722c43ec459b876a1afc7cd436586fe0d940ab87af0f621ecc3ae875f0ec2218442587dd21ba06dc2cd8581097e080c58f8b210e7213822cdc20316390d961bd836d062e0c941908b9717322e745cf8b190b020ab40db8671050e19ac38c429b8ae6163c2ca8939126a063e2cf913281d3068405c80b7005600a40b880e9031e021c075812906fa40ac14d892305da24f4000800705ca24a416f892b0e720dc409987a30e961e3c07e851d19da24341c8838505960d9412a86710cee19d449a893f0b2a1bac38c4371867a096a1b2c1a1017202dc015802902e203a40c7808701d604a41be902b0536248c1728929121a0e3c1c2831b063e249449f859b224d0a6e1c282cb02520024003800105ce0bac17082ef13ae297c52e8a6b01b2299c33b852304aa0c6c1898a590266130c3d18a650e9615f43c782ad01f9095639c82750fea1d74401889106f20a6c365418f86ca09541bd81710052009400380050012068405c80b7005600b409480e914e2063c48681a5125e248c06e89350fae249487289310dda0c8c1b8893f0b3605b2376c7df21f10dc68728025000e00140048029005a068405c80b7005604a40b880e914e2063c486892304aa0dec1b287d700a605a406e8935126215f449280eb00020dc418a8323125a04cc49f835706a61e8c4a088250e96023c3c7893301fa16a489989390b6a1bb42b650e582e200a40128007000a00240d080b9016e00ac016812901d229c40c7890d04aa0dec452c1a511491f5e06e8129036e130c1db80791c2d130e0d28599010605b21b2c025000e001400481a1017202dc0158029005a04a40b880e914e2063c49780eb04aa24a48888825011e24cc1c1837b121a06944918365124a0c6c302893b0fae44740b685950b3224d43ef893086cb09541bd81710052009400380050012068405c80b7005600b409480e914e2063c48681a5225224d41b2816d0ae6163c2cc859b127224c449f90e50e6e19e489586db0e0e22cc45a875f0ec2212c41984c30a9e10a21b2c1710052063c0128007000a00240d080b9016e00ac016812901d229c48948935125e03ac12a9111104a023c4998493070624340d2800102d2020c498857d21ca44ac178912d12820d9439a828901f61e3c3a587a3026a168c89989370a6216e42fb51338a3612942ed84bf22632184897c8b1109144b6249838306760d742df892b0bee096c29d8739127944ae19d8001125a04cc1a883570f4624ac4a0874b059a1cd43c7837901fa202428d85a910cf1d8c43385daa2230d4c888892ca1cb15f412a833b031e009400380050012068405c80b7005600a4016812902e203a453880eb00020dc4189892d02660d441ab83530f4624ac4a088250e96023c3c780fd0a3616a435385db10be21843b3875d117620c439084290aa64392894c25506f605c40148025000e001400481a1017202dc015802d025203a4538818f121a06942ca912780f205b2888c33b06b20d8449589410dcf1cd412d425582e200a40128007000a00240d080b9016e00ac016812901d229c40c7890d22220cc40d28923010e037449a8cc7124a1f6c1cc825512761b9c3ef8931114b166403d816c8fbf15f430c87de8dcf0094014802d01d600ac491890d066206941cc824704aa001c002800901ba331c4928129062a0c8c496893f0b36229413d87190dce190a3edc73f0e821d0c49f893d127615fc19186730a46185c2628207109622543ed4cc78662093487f81b701060edc663511182e200a40128007000a00240d080b9016e00ac016812901d229c40c78929125e248c486911106220cd419c8167124a24fc8928931224e0eb449a81bf0cf2387c3038692a24f06fc70b51258b06186c3efc207085a1f7c41ac869106944460d080b7005205c40748025000e001400480b9005600b40948a71031e24a4888890d034a24bc49180eb0732093412a8247124a24ec412831b0e76023c49987d7223a05b42b985950b32166c49a8931127e19e430d82070e161f7443f88b4a23b06940b4911c8faf1cec18d8005000e00042ce85b50b7e16e449c8941126e0d3489280fb0f1e1d2c3d181330dba080c391911f0fad449616686a722470de487791219002447e45e88baa23b124c2fb911b8a6e0392888c00700021ccc39e873f0e82250449f893d063e19d416a82750fea1d74401837906860d2409980fb0f46443e451878ea2031ccc39e873f0e82250449f893d069a431e18f82d51a3b19d4364418f804a001c0028009034202e405b802b005200b4094817101d229c407580870346063c0c8835b06be0d8c68e833b06f617742ef85e10b7a1704489816d1556385439a825b153e431c86fc96f011e269a86ec1d303f9434634d86a713953ec67d8854f1f55431e06e802509da0f5c20044ed80f60eda12dc313059a096c1bc84ed04e138b645887f49c2b25fc04789c4955725ac047898e953f) (ReplayFast.packedGroup 6 0x945b08e031c1606dc142891306c22aae302864092270e0c1bd81a112262b6c88a808b15552d86070853707060e040578b471e2206dc1428085093216442fb840109b62d7627e83d6968f0dfc1c1837b09ae13641d68085036e43dc10c866b0c0a1c643174af5831a037a1e8c0f9131d077e0c6813f01d200b401480b70342021c002800703be24bc48b808b02fa05fc046896f134e037c5508961036e327c1e84aa1848e0c840ab87ad0f5e1d9c3ae88bb100608cc0e6863f131626d439a90ef051e0de20efc18d027e03a40148009000a001c0ef80de953f124c57a85f683bf03ac05780e1153e30dc61d8e03050209e41cc8e09048e077c70282bf052625ae495808b12d52a7e54f8aa1193d2a7e1e88a9f01092c7627489bc955702344b94aa1995206dc1d68084953f0eb47888ca7050207cc1cc43d1836e327486b428b841e0e620c6c13f01d203ac01680870012001400380250b4e177c2f385ed0a7214f429f853505162a7c0c68adf01ce29ec1ac86bf00a201641e8910b04f20ed47218e531c9e393414b84ef08b22e120c6c087146a039c0c6827900a60ed47a08b131e9a2a845554b13896a19a42b64aab94f60f441ac8f490d7e13a47a7829716ed2a7e01280eb0b4e14d429e85ed0bbe04fc074802d010e00240028007153e0144555824715be29ea555c5a70a72039c29e90f50502442a54fc5a70a7a14e40438aab01ce2a7c53d428b81d6021c14585a70a6a14f42f685df15562b7e02c8aa09557169c29a853d0a7217b42ef818d00a62a861ea847c851703ac2d3853d0a7229ec123836121ea0a2c073828100a2442a53dcaa1011e023453d4aa19542022c5a34a9f848e2a7a145c0eb0b4e14f429c828a953f169c29e853921ea0a0451ac3b51e210a2e1da8f30831b0ed4705413f81d203ac014802b0172021c0048005027e06341be902b02760a2a3fec7210aab44841bc428b81d6021c0d1837d032e170c2de85b70bba16741c88385034243ac487895d12ae255439a857b0b3605644a987ad0f5e1d9c3ae885b10c2176c270851d0aaa256436a86d7146a256a0c6c13f034603ac014802b010e2b7c1af828b031a251404787fd12a1063614581a301d6021c0c687fd8b821ff251dc8bb0ece21dc328418d85162b7c1b1835f06b60d541bd813f034603a40168029016e068400480071556437c70a8d090e6a0dc454f8a3b0bba16f40c6860721a21afc0b680dd09db13b47a74a3b8516068c07580870ffb04ec0c842ff81ba05841db8e5285172b7c1b1835f06b60d541c1833b027e068c074802d005200ac05b81a1000a28ec4a6890f12ba252c4a489450e6a0c5c047815712a21eb43d785c109261d9c3ae87fd10060de4168828b12b20bfc29d86dd0db217dc4ab858d12b528ee56f836306be0d6c1aa838306f60cec09f81a301d203ac0168029016e0684043800514762c8458985c1163a0642589c36306be0d6c1aa833b16252c8648b89b5133a262c39a831702ae1eb43d787670eba1ff4401837905a20a2c4d882ff0daa1b7436c89ad13661a342c68718963f13ac14b8992963b2c74249805908fa181c1e686be963b124c004800500a2016423e83eb03a6394c2fd8e289627068455590df1c2a34244898735062e055c3d7875d10060de416886071382023c4bd4a19943226d257ac3e908f92bce1f5847c95bf03ac043902b02762b7a573c667058d2b7e07580870346065c2e185bd0b6e178c2ee859d027e03a4014802b01720684004800514762b7c487895d12ae255439a857b0b3605644a987ad0f5e1d9c3ae885b10c2176c270851d0aaa256436a86dd0dae1a3c4a5895b064e1c6256fc0eb010e068c0cb85c3027e00b40148adf0e6a2b3c30389b495bf021c07581a3032e178c51d85c30b8216f42db859d027e03a40168029034200145738adf21be2c4c5794adf95ea001c002802901d603a409f8a3b010e40ac0d181970bc601442e185c10b7a16740048adf163a09940f482be963b0024002800716392b7e86b81a1163e091c70a891315b62aac19081570f5a1d9c45d8ade963f014458ec39900b22c6607082811c2e386c1f584cf1c323874274845913792bd60028029005a03ac074813f14762b9c04381a3032e178c2e185c10b7a16dc2ce81a115ea181c86f8b13848e27f413b839895eb181c579c9ab122e26b44da899d13161a9c2bd83430dba0564390911f0f592b9e04381a3032e170c2e085bd0bc616740d083270732093412390df1c2a244c3038adb0642055c3d6876711762b7c55582630586198c1834adf869243448774adb92be023c4b24acf8e6a1ce44e94a658eca21aa51dc13f01bd28e60f28232946b1a2c38c4a198e6a063a4fec1cd057d063e4c5898306e2267209fc1a301d203ac016802b016e02e40d08087001200140038025027e0b2c1be838d05ce0bac17082ef2056065c2db85bd0b82170c4fe818f027a036450c8a3506e22ba4573859b15c928d657a8af70b362bca50ccadf15b6166c56e418f805627f407480b7010e0014003818f1407074411949fd8e6a1ce458946eda16a1e3a148c75f112509c60ac82038bb61ebc4588860831f06840c78203063a055c3d787b10eba1d7c40187f706f209c41488aed069a2b3a101c9fd011e27da0c7cacd011e2b6209fc1a301d6169c28c85df0bce))) (q (q (ReplayFast.packedGroup 6 0x442405781a5027e00a405b81a1000e000439c82d506e21674496809b06561dfc1cc874f0e7e1e4449f80fd063e19d428e82548fbb091c3c7c1cd0465167616a8739034a0dc4496832b07321cf439f8941127e0d2434d831f0aaa43c214dc0eb034225cc412911b05350d9626189308537069449491010c0e24f439c84930d8e24dc1b2859d053617da2cec2d50e7216742da85bf1272250434c834d0f1e0d4449687d786261b743fe4351834a0cac1a883988f1f0d3416a8739049a2494364c31b22451b1e24981a50b720f342fb84010b2a17b62cc83b686cb24a40d291010c0e24f439c892b06e224b416a8493126e14741b289350cee0ab42cd857315ea24e21b2c93d125624dc3508493034a16542fb85bf0d7e0cac0a0859504e306940b68f1d04b701e40df415581d606842d385cd01ae036428c85df0bce17b429f853502aa022c0be8271048e1b24363836504b60b3416a8b7a8d8f0d640e68ae713f9096e1b286c704b61ce45de80f916f51b26195835321e9096e12d87d706262dec33b86c88d8f2dbc07c8b9886cb2d5407c8b5e84e3068453d8b4916962cf45a7867705aa1ce4156859b0afa2d345a2840f02b205841da844e82b32c4c2b4415581d6169c29a853f01b2035c2e6814f154a2a8c5388a81155219dc0b182d50e7205542cd90f5154e0cec0a28a8b06261b22057c0af071a0df4165813f01d200a401580b70342021c002815904e2248c487808b02fa02344a289510a720d9418e894705ba280a29cc7350c7e2572138c2cb010e0b9c17082ef04e20e341be8a0286af0e141be8345860a19ac185427183420d14045817d159a27dc1388ad2868b275c52e8a6b14be296c18e8739068a0d92138c31d0e720d920c6c08f011a249a0acc0af05d643aa057c13f01d203ac0168029005602e40d08005004a0634057894d14c627ec2d3817f0a3214e429f8afd1606160439c8270815f063409f80e901d600a401580b70172068405780870012001400380250b9a248c045817d02fe02344a2815912a10a2e1a9839882b3124c07585cd121e248c145835701be038402c8adb129e16140ac87b30ec220cc21686130d8e385c14084e103751b1e07080df121e135c26c86c707120e2c57946c789c2250c0dd8321224a30fc38e895a89c3091410e4357986e30ec7018e0b187206f40dd8913050209e41228957073238242bd836106a60d640ac895d129625243d686dd052e1d9c45d8720851703ac2e6835700a20a2a1abc49307020e0c1ac894901f2255429885b9079a17dc200847d09ae4312145c0eb0b9a243c06f835712960c5c0ab87af0f661d743b0880310c21f7407585cd121e037c1ab894b062e124c07080530f1e0914145807d09c213644a787330e8232dc2c2837912b21b1c2ed478f9286021410383ad0b22184c22644e180a6124c122828b065e01f458f8399099e253c23e8cb117fa16141e684e112a90d5e19380e1060a09e464e8c9f1e220e641d682450109077e1d68400831b04fc074802d005202dc0d08087000a001c0c681df06ae24bc045817d02fe02344b789a7122e037c028878f06f60e0c1b0835306b22c823c7caa121fe25821abc9cf07060e040ef818d027e00b4014802501c214dc1ab8353029a16243c7849315eb16d42fb478f831a077c070813f139e00940028009005200b457a805106ae0d4c0a6858921f614dc1c1838106f602dc0d080070f1e385c1fb83eb099e13645ba85f71c32387404685b316391e3e0c681df01c204fc4e78025000a0024014802d15ea01441ab8353029a0d6411190fb07060e041bd802b016e001c13c8b191c861e3c8824b19850a06845a385b316322dd6486911512492d1e2c4853707ee17da58cc08d131e03e44de43578a6e0e0c1c080eb12e6124c1ab814d0b6a16242fb435786ae1814321497392e61f1a579c327029a244e24985b512262a7c2fb840f147314dc1db49cf95ea077c0c6813f005a00a40438009000a001c01280e100a2273c1238af3029a162402c8233147216d40f28b46947303842c482470a6e021c51c8c3f187a385c87e83f716322d862d985f69473091c51c4af3848e001c00283270466079487e49cf81c20144075808712e61f1c4e7814d0b1216d402c8b4703e62bca5a3cc3f187a2a7c70b4af38b6a0a045798b46939f03840288087064e01640a58b6107260e540f98e171c36133c26b84d91c3a2a7c14386070b7e16e413183030d7e25ac7118e210a9a43444e74b61864e124c58f847d07d62d1e6258c4d07312c7e2f185e507312bce2498af295b70eb42c8844e943316d424983830702162c20785f707e611f24b9c08f011a2092489c5890b160eda3e4c36106a60d6450c47c79266022c4b9474b90060de2145cca91e22382c653828a83bf063409f80e9005a00a405b81a1000a001c0ef833b06f60e0c3a5892f011625bc1b0835306b22c8450c478f85261f24046898e8e972bd413481df07060e040c680e9005200ac0578009000a001c01280e10a6e244c2498adb1c06382c13c84d7099e181c70485f71c1a16fc2dc874b0d7e2c7c707474b80020a2412e87eb0e961e3c3e3810101f613ac0458e0f03960ae47024adb8926038429b838307022d1c7888401036e02142c884750bed244e0c680e115ea077c09f80e9005202dc0048005000e) (ReplayFast.packedGroup 6 0x2b645718b070e72148c33b837104aa2bc418d828b15950afe17782e105d60b9c1c683850596297452f8a6b0e720dc406c8ced14ce148c33b825506362964145c35702c244620aac0af027e03a4075802d005200ac05b80b9034200240028007004a05541458923129a022c0be817f011a25144a882bf05fe1ccc39f87411142256406e87db12a50bfe29c80dd12a60cec2ef85e70a6225542cd841512ad0afe0758947057e1ccc39f87411142431c4ac42bf928e25340d280eb0a720bfc4a9833b0a3214c429d895512b203e416a867712920ab41ac857f12b60ce41cc822d058e199c15f433b92a6124c14d831112ae166c4aa42ff929a14dc17f4311892606942dc83cd0bee17b420042ff929a124c0d280eb0b2a17dc2dc895501f225241ac82ff073209140dc831102c2385c2678e1d07d613a470c43119e22133c78b84e907d63c4a17fc94d06220cd419c81b912862284892894f075a058c788428b834a03ac0d085a70b9a035c06c85190bbe179c2f7853f0a6a298c56b8afd16062bfc045808d0cee1ce416a80f90b362b4457d82ad15c22c042bf857d06b22c1457c8339081e0e640ac8245045a05840dc82bf0cc2387a0aac0af034a04fc074802d005200ac05b80b90342021c0048005000e00940aa828b125e022c0be817f011a25bc4d3824705fe0cc41a4839906760d841a983590a3226d44ce898b01f226ac2978533135226c434d8931135a050c2978a3504f20ed47a08293045e3c921a4c7330e7e1d044d989b101ba1f6c4d4433b8662091c0d2839906a60d644c580f9135616e44c5899d034a03744d4833b02ca17dc24a8491135e26941a4896102c244321a4c3150fbd0cee51a83b504f23d040f282931e490bfe12381a513061f2417f83990e661cfc3a089b3218e26c217fc7c9048e0cac19c89b30e6e1e3c0c7428b804a001c0028009017202dc0158029005a04fc0578155034a03a407581a1010e0a2c198833b02fa05fc04683510a32177c2f385ef0a6214ec29b84ed048e0f441cc836106a60d6435f89270692264c4e689a121a224c44e48a1905fd0d261b083590d7e2b3c19880f91226266c4cb8a190d320bfe17f834889db022c07581a112e625dc4bd89750e72166c20a897886a302340bf817d01d606840438351121e1ccc39f874101ba13b441989c1138626ec3edc5230fb513b63ee87410e7a1afc2768993139a43444b444ed8e821cf42f480f91336265c34c895f09d9249e4c880f9138d243e1238331034a03ac1cc836106a60d643038acf124e20cc4e2899f131e270434d80dd1376148c49889bf0b1e16cc2fb8499121e26da493c331034a091c1cc836106a60d643038acf07a2124c14d80dd1226264c4e589cd1342271c4e4852321a224c2489c0f91322166c4ca435182fe022c07581a112e61d3c4bb80dd12ea146c1a887330e7e1d044be897b0fb719cc2bf86e78bb644c4262435189260a6c4bc859b0e72181c4bd433b8662068404387db0676177c2f385310a7614dc49b893d126a1ce42cd893902860d260d2816d00a6056219dc7dd12560cec4998833126e181c49e86a10dce0d4449b433b8fba24ac19d87330e7a1d043a18941127a24ec2d683490d3628ec877433b8fba24ac1238331034a0e6419d836106a6250449685ad124e181c49e869b01ba24d42918913126224e42c78b6092631cd42ba86dd0ffb176c3fe8720924f0cc40d2824707320d844a087350fba24ac49b86a70c0e1afc06e89350b3624e42c7814309db0cc40d284ed02d9244e2d68735093224c4487c57d1177176c87787fda23e217a3edc1a112e61f6c2ef85e70a6214ec29b8937127a24d439c859b127210560a1841502b11f6e249874f126e181c49e873901ba24d42cd893905360e0c3ed8cc712491b9e39e86bf12d10d4649e873909260a6c49c859b01ba24d214dc1a512250a2e0128007000a002405c80b7005600a4016813f015e055407481a1010e0a6c0be817f011a0d4437385190bde14c429d853711760f443ee8247034a1ff44c989cb138e0b3439c867706e209544d0831105151ff612381a501f2265c4c8873905aa1ff433b859b07320ab44ca857d143226321e8c9bd0fba0f42373c24701d6243c37384930c0e20cc3ee81a5124e264c4e5873906e22684195835307321cf435f89cd0d3625a2493c0f9132e1ff4493873d13361afc34c89699976257e0b08c5c924f06941cc836106a6266c4c486990fae2654489c58f15e91ff616a873906220ce41bc8999100619d43ae87f504e91b9e12381a50fba263c16686e70c0e270439c8371133e0cac1cc873f0ffa270a373c36106a62714373899e921f03ac4c288331177261c07c89810fbb0d643ee48338b720f34412c50f0cca14521a8c08b034a03ac0d0808712e625a424983510a32177c2f385ef0a6214ec29b897712f625d439c82d50cee166c15689790afa25c4364c40f153e01ec22743518926022c0bf817d0342181c4bd873905aa1d3c4bb80f912d61b241a8873f12fa1ff618f8d1c86a306941a885f68d93163c2ca89790b3625d21a8c2d50e7216d42df897912fe1a643eb896d06a20934364895e8faf0b5439c87d68e9f1b1c2cec73d0e86190a14dc025000e001400480b9016e00ac014802d027e02bc0aa80e90342021c494829b0446091c88887dd1256)) (q (ReplayFast.packedGroup 6 0x14342738b8a8d4f00241d3464d862217cc2f483ad00a611322f6c3110e7a1d045c9873f172a17cc2f4867317120eb42f643e1862217cc2f483e10bdb113429cc05308a50f8639e873f172a14e43a08b930e660e6c1d68b890ce6148c2bf86cf11221d7442484c487a31cf43a18b910e7e2e5430a8311072a0e2c62a8065043a2c5a1abc05902d9076e188873d0e862e4439f8b950be617a40ed86170c2a2c5c5c1853906ae0f84229805d0102020c47d8a1f0342090c2c3832507a21e0c3ae87af02bd14e639e874317221cfc5ca86151706185c58b83110e822e4c1ca838b05b20b545768b57036e01f411043578e7a1d045c98b890a461cfc5ca86730e862e440ed86151706185c58b83110e660e541c586cf11261d7c3c2853906ae30b447d82430d260f4411081b70c1514e639e874117262e24291873f172a19cc39986cf11261d7c3c287431722076c30a8b830c2e2c5c18885f30bd214e41e883ff08a50f4602e808111f606841e841db86221cf43a08b930e862e4439f8b950e6630a429c85ed10f61d7c449864d03b62e2433984ed8a461b3a0edc73d0e822e4c1888c290c9a0fd43a18b910a7217b443d875f0f9e351c276852b1336010c57685fd03b5193616c82db15da010c4cd44ed862230a439e8743172214e42f6887b0ebe224c3cc8bff0e822e4c39f8b950e661b3c366867509da2d5c08e80db133517b639e874317221ccc32645398482090c576804111f513b6075869506221cf42f785e307ea351c28a84ef17150f86188873d0e862e4439f8b95075a2e0c30a83ff18510f4624780c48623184c39e874117261d0c5c8873f172a1ccc2f785e90bc618c4317831107a2173c2ea851d0a46149c2958b8b17122df44cd83ad09b619c406c8a1f064a196c3858511115e04843ae835710f223ec121865287a30c443a1873f0c5e184c39e874117262e5439985ef0bd2178c1e886710ce619d45c48b5709b6036c06e839b086e0eb44cd8a1f16fa067c2c3832507c21d743d788af02b61c240948569171e15442a98d5287c31cf43a18b9109161d045c982db033e1ccc2f785e30f2e207c448811b07c21b3407584ef0d2a14445c543d18c261cf43a08b930e862e4439f8b950e6617cc1cb839507a2287c0ce8587064a0dc4385837305b20b6c45788b715da266c3ae876310f21ed4329815f0916123c02e8b7d11f6010c06a43d18e861cfc31786310c261cf43a08b9317221ccc1e886cf1122224c44c875d0ebe1d8c457887b0f3a13b44cd819f023e00941ab88fb0a33090c247865289db1cfc39e8b950e66036406b8b8916ae15fc20ac31f0e150f4616d82d51336035c5ab4371864a161c367870b11220d9645888ae86af17cc1cb8395010203521aac6730a4615fc36784c1225e2242188c31106a31d043a1860a869320643ad81b486771f0c18dc85d102d0c463a1873f0c621cf43a08b93172a0e4432f866d21ee2d5c33a8d1685ff225445942cb8eca1e7a15fc58702bd0ab63a1873f0c5d0a96256829b8006210c43a875085171d0c39e864084e3000c01c874504ab227c3b441e18a060f5a0efc54d0955063e39e85bf0bed06362c7814302d905561aa81470329051612681b703f904fe09f8319062a282209fca01064628c2074c49903bd02be101815e805b0e0c2f18194805700b4014802b016e02e40d080870012001c01280e9027e02bc0d2815505960e44145814512462534045817d02fe02344a289510a72124c0c68953067614642ef85e70a6214ec4aa895901f2166c4a4895705ba251c33b82ad0afa1b244a7418d89260e440d285950a6e17dc14d85bf0b72255c4ae895501f2252417182dd12b2251c34c87d7129605041c6838506fa08cc1528836828b0a2c0d0808705ca0b7c1768145057e05f40bf808d03c226c439c818d031d078617682df05ca0e4416580eb05fe0c441388349124e264c4c389cb0a4619dc12a831b12ce0bb44e582df13260e341c2837d0466078431f82170d7e2734041869b076e3e6a1a4c531106509c617682df05ca0e341c2837d059626144c789c11376148c33b8255063609c44b24311834a137407c8927131e26044cb85230cee0ab424987390ae615f4489898d0b6a1b2217fc2ed05be0b94075853705fe0c444198993130e272c39c8371031a2682188c2ed05be0b944c2898f13821ce41b8818d133d0bfe29b859505da0b7c1728391034a03e44c78981132e124c14d85f7132a16fc4cd86990fae06344c442bf85da0b7c17281a1125224ac49e873906e2063467642718466078403c8216831b05041ab414585be0a2c0c6896b0f8e051404580f912de25dc298874e828b0a2c0c687c705be25ac17682e507220e1416581a1125e24a449e873906e233b413889350a4619dc12a831b124a0afc29889370b360ab449c857d028a0d9215fc4930d8e0a6c49b859b127109c60c687c709260b7c4b582ed072206942ca85370bee1b1c2df893712821afc35381410b2a0b941c2827085170e341c282cb03420b9c17582e105de0afc0bf808d05fe2b5c5708b030e720dc457780d915fa148c33b825506360a2c56442ff85de0b8417582e707220b2c29e80d905fe124c14d834906222b745878b0b161a1ce429186770aea1b9a1a4c0f915d22b545728aeb0aea148c33b82ac85ff0e341c282cb1612) (q (ReplayFast.packedGroup 6 0x1ccc2f183970706166c2d28be7158a064c458c10701c11206240848f17b6242423e80a50c85210e2bf87410e7a1ccc2f785e90bc6217c43088630ece1d743af87b70f5e21244578799098a12fc384867909461b545b5856717e21b6c2a8854d094a15245db815b195e2f9c52a813d0a1e035c56280eb13a606141b4811a89871d0439e838b064a0c641918a55176e2ce40a084c2902f0e6c2bf87330ce6148c262884910961d743af889111661c2c1b686ce89a317b42fe8ce0885b047c364815e84b7134439f87410d2609ec3fa825b0e86196c317842d0bda1e7a216c7430e7e13443a0862f0d260a14216817c89a31fd412d85ed09a11d5e0f181bc8d1312a485b825c89a3198426887f504b605f43a1873f0bd20e5c1c5880f03b6196c344862f0f3e1d1c3ab8121021a037c03c813b02d91d5e2f785e30a221d5c43d480f87220e0c32d82c08ed3048408847578e861d0439e8912877f0efc1d4425b82fa1d0c3a083910706182c30483d9124e0ab4330892b04b6196c69f87570f920b043b48cd88eaf34ec216c42d0e8f1d0c39f873d108623ec5fa425b82fa096c1428d11083e1d1c0298d028e8f0e541c58221108622c212dc65f0cba07543a0873f0d2612dc12d8c291ab635ac00483a9101e1d1c41e84ab0aa2153465a80591aa9096e0be87430e7e1cf4213841f04b6003c1d488170eae1f0c49881b084b70e541c5825b187e08740df425b80a6037c12d8cca925719840be8d2f1256349a498c6190c362fd2495c427083e31240298d2a924f0ab40be89271a211e7e6978d6707220e0c3cf4927872a248c33887430e821cfc39e85f3072e24c45fa8bf314a6160c421832512562da416a892703561f6c02e8063126703544834931872a248c33887410e7e1cf42f983970c2a18645fb8a57167616144958b6d05aa0c7421681ab0fb6017403180d5121524ae142842c924f1d0c39f873d17ea10b442149259a7e107c6ac49238e821cfc06c80d70d25244e481861517e6243e3508be492071d0439f873d17ee1a845f448fb8c322cea458c73f0e7a1d0c5fa85f3072e0e541c580d50442242c59d80650c323152450c3950716085c31b48438e861cf442148938e861d04308487b9a6642cc67248438c2a186c59b48338e861d042f985ef080218223fac4d9076d0f8615e86be82fb1cf439f8bd702fa0ab43a18bd107c2185c2168b2a87c30f843efc1d506a10f86156817d199a1cf43a08bd50e7e2f5c1f08bc50ce6359434983b7062209a469d83d9001e19341d343e1855a0f84697817d199a1cf43a08bd50e7e2f5c25b87df1a76003c1d5878b101e19d43a38d650fd220f4268865b0cba356c6b38d6b095212ac35086db04c11f7e15683e102fa1d0439e8bd50e7e2f5c3ef8b630cea13646b247df87220e2c88b47d987fe0eca3c5c3ab0c9b0cec0d945ed8e861d040f7860a87c3081c156805300a219343358d6a857f1d943c54207872a05f439e82ad0e7e2f5c3a18bd10716088459586171a2105f61a887410e8618241f0805d03561cf439f8bd70e862f4415f80250082240c0d08243091e03143c1875d0fb205f45b181b71656185c191820682fb1cf415f804313720104481874117aa1cfc5eb867502f90afe1f0873d0e822f5439f8bd7057e19d43398b63178a06dc06e85f3072e0e542f68084857f0f8439e85f3072e0e5415f85ed12051f6e0ce90f2857f0ab439e873f17ae1d0c5e882bf036e2cac30b82851ac90afe3a1873d17a2123c12181a107c201740d5874117aa1cfc5eb873316c60c7c16a817d137209d43fa87f70eba1d7c3c188030f6203041bc87db057e29023edc0870e821cfc39e839702c203640168693156205dc65b417d8e821cf45ea852b05aa1cfc5eb831f0e862f44247824303420f8402e81ab0e66178c1cb838304ea1fd43ae87830f2e200c060811b06f2021c075817d032e2ac23ebc52b023d1f1e2f98397072a010406a43e1855a1d0439e8bd50e7e2f5c3a18bd10f8e2d8c3eb8351036e0f845958a410c2e359406e867317891f5e39e87c7050a2d8a1f0c73d0f8e2d8c156873f17ae1d0c5e885f3072e0e540db81f7165603541f089028f931d0c3a081e50c151f1e15687410e7a2f5439f8bd70e860e441c186750f8e35943308d2f0cb6182c6b381e50f3f1e7c66f47c787160ab41ca873d0e862f4439f8bd70c2e0874595479f85821da614a81da8e9f0e9c19d81b08d931ebc45887968d8f1d8443e464d8daa1cf439f8bd70bd2178c1c58383061615b45d286db179510b61ca838b04310f860a781ff0c2e01840428c5487a31d0c3a0860b008618220edc7430e82076c30443118e861d0430441db8be6076c012831107361cf43a18b9107c22e0c243873f172a18542c18733072e0e541e8805d085a20c43ae88790ca6090c47d85ed809e034a1e8c73d07c22e0c0ed80250be60e5c1ca83d086231cf41f08b8303b600942f98397072a0c441e8c0d507a223ea188c1db004a17bc2f984010e7a1d0c5c8873f172a0f845c1861503b6009418885f3072e0e54028804f005a32d40698c7b151223ec0b8808d19222e1c1e6811487c30f8418885ed1aca10642f985e90d8e0eb432684528d8f076c1ec83110e7a1d0439f85ef0bc61a4c134865b0cbe19846b38d5b1a5e09743f48747101e1a9c69d83eb1a8e) (ReplayFast.packedGroup 6 0x14ac0cf805d0e7e2fd439985ef0bd2037426d8a53064a0f443d7875d0f2e046c0788be5079a12bc5ec8bed090623ea0c2c73d0e8617cc1ca83971086013c069890700a6243c2cd8ac30e822fcc05f89d10a56067c02e873f17ea1ccc2f1818508fa2f642d7808d0bb631fc43086730eba07645f0484384f6210a495c79b0fa321fc3e8442d833e10b2487c73f0e7a1d0c5fa85870afe294c06e8be090870e44421802d07161f24143484390861cf43a1859b158602fc4e883910706197c32d82c303b603bc487484384b619c439e87410e862fcc05f89d105b614ac0cf873f17ea03ac08d879700f61d7452980e10b0e0c9426c8842921f1cf43a0874317e617bc2f18c990a22243a402c379023a2014493c8950f31244e529858707a21b2408d484f900a0de22cdc3970b3500b63a1873f0e7a0e5c1ca8383009e01444278233005a2d44561808b120e01dc03a890982fa18dc3a38d10909f1cfc39e874317ea17a42f1838b0706013c028805318ce3534185856d190e2ed436d8bec906f067c08f80c5103f1e6444a87848ff72f8406e8b688f6f154c5f6461b8ec6213a0ecc0dd0f5e0f4452941858e7a1d0c2f98395072e034c48385ef0bc6120c246848917b22efc0be847d0872100205fc05d017e03ac3a1873d0e7e2fd43a08bf30e6617cc2f48397009e014402981d9005a294c561819d0b0e0c941e887b10f6a1d7c3b1884b116e1d940c2861b0e16076c12d8613021211345f2839b09b214742628be08ecb1cfc39e874317ea1d045f986730cea2f8406d8b688547226c15187650ff5061639f873d0e862fd41928587033a1ccc2f485e3068e207c0ae87ad0f6a1d9c3b187b7116e061438385a50daa15b45f6481f868e1cf43a0874317e60b4439f8bf5064a161c39985e90bc60e2c1c1812d02562fb45da856d060a1b546a682590e0e0a7c45687cd917a1fe230dc73f0e7a1d0c5fa83250b0e0e5c0168ac301d61d045f987330bd2178c1c58383196e31fc096812b02ee2fb45da856d060a1b546a682590e0e338445682b10ece076c3fc82d1053d02fe1ca839107160e0c05f90f483b31cfc39e874317ea1d040ec8bf2847315ac36a8706817f0e5c39f873d0e862fd43a08bf30bc60e0c0278197158602fc52981d981b2248c03d807917c205f431b8b370ce6060630d8d64817f066c028804f004a017439f873d0e862fd43a08bf30e660e541c583830b0e0c941e887af0eba1f3440180bf166e060458882d904720de41a5834706822d440ed8bb5046620dc0e0826303b206b45b441818e7a1d043a18bf3008600f45df89070476060205fc73f0e7a1d0c5fa8587033601741e887af0eba207c3c18053009e00943a08bf30be6178c03a807d120e05f424480c5017e08fc0468b1117b2010c23e8bbf0772149c1f141818e861cf439f8bf50b0e12343998527033a21842ed85ab17ca200c3c183250bde0e4406280c1004a00c40c089d106f2169c168810903b523ee0ce812d0b4a080e101815c90f71d0c39e85f30bd20e5c1ca838b089e104c02b805908222fb4068816d005a2f644838a53158602340968c6490871ccc2f985e90f5e22bc1e8870b00ba184c22948259132205e434879c89a31d0c39e82310c85105608485a687a30c940af42ff8cea105211ec2ff106608f42918673004a1cf439985ef0bc60e441c185ed09a2198432d865f07a20b0428681db0ed20b4443d86cf0d4222644e68763033e1e7408f44d189a23522245c7430e7e18c211ec2ff047a0ab424584b70be617a422783578bd20e5c1c5835701c11e1e2ed84c38f322254431448b855a01ec240c4b701c108f624087410e7a0bfc156857f0be617a41cb84c314aa0c942458ac5047a205c227859b80a2013c016423d8be617a42f1839707060094090823d03260164227448b8e821cf42f985e9072e0e542458025047a113c02c859b0822015c6328bdb01a20234484423d8e7a1d043a18bf300ba01f403b815f167224243d9823d091e03143b0c7610f0d122e39e87410e862fcc39985f30bde17a42f18401178214842458817089e017402780af08fa16bc5ed48178e821cf42f785f308022f0402c859b195232b41ed8c0e8b3704a43a0873d072e104c02b8bf1005a04b456244c38be617a41cb838b00f60d5c22744818e821cf40ce819f14aa274c49180d7180219e45b542ff855a12dc3a0873d0be60e5c1ca8449076a205c17f819f0342274c484803f01a90bfe3a0873d102e0ab422485ef0bc60bfc2e485d50a3614945f389d3098604a4412873d0e821d0c5f987330be60e5c1ca80eb0242042408380d503b62b1448483470901130e39e88170e820bfc28d8be70a4a274c2ea85c9055a112421b85e90bc60e5c1c5816d14aa130c259856889871d0439e85ef0bc62fc4412873d0e821d0c5f987330be60e5c1ca80eb0242042408380d503b62b144848347025a12061218653030a21dc45e87b685ff1d0439e88170e862fcc1568437073615fc39985f30bc6130c42182ff0902176a17fc2ad073610dc40b84c3089217a41cb838b0b96166c0b682fe8b371d0439e85f30bc6166c5f88149158a16bc5ed805508f9166e3a0873d0be6178c2d085a517b62b14054847c85ff15fc3a0873d0e6617a42f1859b17e215a42b684a30daa12fc38482ff1095166e25b87410e7a))))) (q (q (q (ReplayFast.packedGroup 6 0xc1a05ac40300f203ac01687430e7a178c1cb838303262b0c05a8bed025a169461d815d13a21cf43a0874317e60b6c295873f17ea0c942c3819d005a1ccc2f98397072a056c3d7875d0f2e218408f85db004a02ec499415d8e7a1d0c1c185e300f203ac1cb819315861694096873f17ea0c942c3819d07161d940ad8cb70f5a1d9c42d85570daa1b6c5da8661061102d639f873d0e862fd41928587033a057410389d10eca056c65b87b50ec622dc05a420782ba1cf43a183830bc601e4075839703262b0c39f8bf50e822fcc2f780f101de2f940ed820704722f82103c2db0a560c942c3819d0e821cfc3998391070612dc3398cb702b61a4c13d87af040e0b0a13ac84b0981057639e87430706178c03c80eb072e064c561838b02ea04ac5da827517c2057436a830a84eb1cf43a183830bc601e4075839703262b0c13a89d102e21d9402b841304b631fa13ac73d0e860e0c2f1807901d60e5c0c98ac30bde03c40778be503b608e625786bb0a21081e3ae869511221b2a0aec73f0e7a1d0c5fa83250b0e0674016874117e61ccc2f98397072a19cc2918707115e22cc45b875d0ebe1d8c3cb886110961ed42ed84c507a21094103840f17b2120c23f8907177e03543e3803f004a2c444e882d9023d02e61c58395042e1d0c39f8908816b0c942c387330bd2178c338865f047101e639e8743005a0e541c580b500f2085c59b40798e7e1cf43a18bf50b0e067403c875d0f5e0f4405c802d0be60e5c1ca81ff00c2241c0ae80d0817302d401687430e7a0e541c5817d0172088459b874700d2315205cc0b50e7e1d0c01688a0816b02e415687430e7a1cfc5fa874117e60c9403c875d115e161c39980b90c261c2c3398be1016a00b41d6887a817302d403c875d10921cfc39e874317ea161c016874117e617cc2f480b908a60e6c1d68be10ce6444a05cc17d04ea01e43ae87af017109d601687430e7a0e541c58069043a2cda0c2c6130be617a41ca838b00b208740c1c4510e8e05f20aec73f0e8600b42f985e900ae18c422840b5816a07dc44940bf8cea0b5413a40b580f21d743d7873f0e7a1d0c5fa8587033a00b43a08bf30be60e5c1ca80d5120e057433a8b6907a2018459b81b711261cf43a180790eba02fc05a8be082bb1d0c39e80790eba02fc5f088af0f5e1cfc5fa83250b0e1ccc383870b0c261b5439e87430be60e541cb802d01aa241c39f8bf5064a161c0ce85e90bc60f440ad80630252081c22984d9099e15ac6ae855117d902fe39e87430be60e541cb802d01aa241c45788490f5e1cfc5fa83250b0e06743a08bf30e6617a433985230e16184c1e884c500c60e6c229820681731cf43a1873f17ea0c9405bc587016502d63e4873d0e8617cc1ca8397005a035448380790eba20c43d7873f17ea0c942c3819d0bd2178c05a839b075a05f4031848902ba310421481291a9a100c62f856d0f6d02d639e87430be60e541cb802d01aa241c03c875d115e1ebc39f8bf5064a161c3a08bf30e6617a430580b300c2018c59b8207036e114c5b4861305fd02ce0ce815e80f31cf43a1819d0e822fcc3cb807913a214ac16d811a80f31cf43a1807916d222443a08bf3072a0e441c58383016643d406d8be10a4602dc16c8b1100860c42059c02d0e7a1d043a185f3072e0e54059890701aa00f401f861081671cf43a0874317e602cc5f2851d10c21ee439f8bf50b0e06740168733017e0da416881db020a048456185ab0bb6061c05c80b5181102fe448873d0e8601e45b4874117e602cc5f2851d030a218440187b90e7e2fd41928587033a00b4399838b07060de43b281210d961a840ed8105158616ac1a085db176a098c1828129017e060c05c8c08830b0dcc05bc73d0e821d0c5f987330eca1b3a059c73d0e8601e45b488910e822fcc399810903b60b443b280db09da2f8203cc8030f721e5c39f873d0e862fd4192819d005a1d045f987330be60e5c1ca867505aa01e44e881850b921474291852717ca2f845df8355020e042456181db068e0de40c3808701a2241c05980b686ab00b464a825b03b3136443d40b38e861cf42f7839106d608fc0598b11030e010c56181070b4d02de39e87430e822fcc0c28527177e14745f285c90f2e01e44e882d510061ee439f8bf5064a06740168733186a041c0848ac303b60d1c1bc8187047e02dc58880431811061639e87430e822fcc16a873f17ea19d444887330d9d02fe43087b90e7e1cf43a18bf50b0e0674016874117e61ccc2f98397072a1a840ed8105158616ac2ed8183010e02d4068890680f30b540ce852b023500b639f873d0e862fd43a08bf300ba02fc4e8819f0a560b6c0168079122500b639f873d0e862fd43a08bf3005a2da433a859b158602fc4e882db0a5601743998391070603ac07781db030a0b0c34a86cb11221d743d7818100f2294a0c0c19f0b0e0f4203cc73f0e7a1d0c5fa874117e600b45b4867500f201ec59b863702fa096c0c041858e861cf405f89d10b362b0c0788be501d617bc2f186670cda1442016c73d0e821d0c5f980bf13a20b6c421805100a606140168be0830b1cfc39e874317ea1d045f987330bd2178c3398355196e355c251854f0ad22fb2016c7410e8600b430485ed030a0fac39e85f3072a0e5c421804f01a6241c487859b15862fcc05f89d105b6) (ReplayFast.packedGroup 6 0x49c0cb89d5158e00c40178bc3162a02e41e68bdd04ea023463080ef0f1e2e5205cc73f0e7a1d045fb852b05b60e441c18be901e216ac08d8795117a214c27a869512062e543e482c6808700fc01e87c9008602d61f583108087010460a86650bf630c2020cc2100f230b439f873d0bde17a461384db097a2f8a01fc1ab0e7e1cf43a08bf7004a0c441208043008200fc58a89d505b201ec0cf852b1256047a021c73d0e7e242c0d0831108fe090401281ab0e822fdc01687330ca221f4441887f101a1e6c3ea807b162a010c4ea82db0fad01ee16c81dc807b1d0c3a086090e861cf439f85f3072a0e5c01e80d3121610a405a87410982182c1cd807b005a123c12181a117ee1ccc2f785e30b3a19440e6887d172a21fc16880b9112e1e6c42680e917c6148c36686cf0d2a240c33b85150a1a2db407584a3023612fc4ea858101ae295a260c395007a1d0c3a0839103fa182a214c39507061f24119859c816b00f4419407b80a61cf42f987430bc611f4320403d8e7e1cf43a08bf7007a01ec01e873d0e7e10a448581a1004a02d4434879d0e822fdc3ef8b1500861f5c4ea448b8e66194205ac03d08fe09040168733016910a601e80250e7e1cf43a08bf7072e17cc1ca80d1008200fc58a89d505b21cf439f807717ae1d045fb852b00ba01cc03a8a571676161421444878b0210b223fc0250e7e1cf43a08bf7005a0e5c2f983950baa1744247848712162f5c0688041007e020403f805d162a275459d8a5705b210a6190842c848300b439f873d0482090c58a8041121500f601e873d0e7e10a409089d488531d043a18117085100f601e87430e8210a630881ef008e17cc1ca839701a21d0c39e85e30706014c23e82330c8d00f639f873d0bc60e0c1cb8197158e1d0c3a0861103de00f44858c6d0e7e1cf41ca83830647022c1198b5284eb1cf43a1864684b721a43c441858486123c060407b85b20b6c58a804313a901e603d827504b619842f985e900f21364227873f0e7a0e5c2f485e307160e0c02b841300b20c140ca816d1772061452b407984ea1d0439f8395071601e4349427580fa096a0ecc869016b2204328407b84b602d402e805100a601ec03b82750e7e1cf41c583830cc20c145dc865d03b109d6338802d0e7a1ccc2148a0b11be0c8c13a442984b619c401687410e7a1ccc2f985e9033a161c192815f06ae1ec430986170ebe113459c884b073613648898b3086af161c1e883570e151096281810e82b71d0c39f815b02f90dc61f683b285ab1cfc39e890305aa2fa21abc8b706ab21a43da42d581e6326211ec23d14a228cc09889f4847b08f454e812d1765081e1d6845283b3329469282fb19dd061639e823d194902d60c28057016906162f4838b072e06140b685f3072a0344103805b03b202fe3a1873f02fa18dc3a380be84eb123c121861704ea22bc3ae88790ca509d639f873d14ae1ccc2f485e30e161c142bc86d50ada294211ec12f02562b0211cc2fb2171081e0c287430e7e0e541c5805b043a18bc0ecc4110515061602c80b4817f1cf41ca838b18aa087405f88df00d223da05fc06300ca282a05ac7410e7e17cc2f483950716096c228844f09b21a4c2458079850a085a016c7430e7a17cc2f48397072a0e2c016807914a605b405a80bf1246096c0c2805510f603440c9c3ed008d06161c5802d0bd20e5c39e874300f2294c05f825b02da1cfc5fa85f3030a016443d845109b208f45f040bf871600b42f483970e7a1d0c03c8a53017e05b439f8bf5028206345da8bed0db61bcc6b840b5817e00b405a819318b102d605a802d0e7e1d0410381d90d25081e39e874300f2294c1c5802d0bd2248c05a85f3072a0374142835708a2085c24541938e7a1d0c2f98395072e00b406a8907017e30b40588c7f0e7a1d0c1cb802d0bd20e2c03c8a53030701540b640b58e7a1d0c2f98395072e00b406a8907017e17a41c5807914a605b412d80b4817f1cf43a1807914a61cfc5fa874117e619cc33a87fa816b30b462c80b100aa31fa03cc02d0e7e1cf43a18bf50e822fcc2f98397072a0e441c5838300f203ac05f80d521ea241c4e880b502fa018c604802f1622096c62c867516d243ec0adc6370e8e315205ac73d0e821d0c5f9839507060e2c1c8807901d602fc87a89d105b614ac2f98397005a035448380b50e7e2fd41928587030619cc5f0819315b62efc018815a830717cc01680b50bd21144309873d0e821d0c5f9839507060e2c1c8807901d602fc87a89d105b614ac39f8bf50e660dc205fc73d0e86009413a8be1017e274439f8bf50b0e0c940c9874117e614ac11c415b833a081a05fc193016a1cfc39e874317ea0c942c3819d005a1d045f987330be617a41ca838b0eca036c5b4815b0f621ed43af87630fee22dc05f870b0356184c1108182832702d403c80eb0e861cf42f485e3072e0e0c0948193158604ac0968bb517da1bc42b64275816a01e4075873f0e7a1d0c5fa83250b0e1d045f987330bd2178c1cb83830ce6148c16a812903262b0c0968bed0ada15a436a84a30e0e22cc3af827485ab1cf43a0874317e6148c39f8bf50ce602d41928587033a00b439985f30bd2056c3d887b50ebe1d8c42588b7098a1c2c1cd844f02fa096c2138c588473067416d8207823e1b240ad40b580b202d20aec38b0706)) (q (ReplayFast.packedGroup 6 0x122a430c0110ea9217e14b885d8eaa1fc412e485b8e2e2166416840890ab1b1c0ad485391220d94383484d8cfe1d143f4484b888e0eda353c41f0d4d212625e83a280df02c40374843800e06c241cc4a5081520ce3d78831881a1374410c45507ad20362a783d307aa115426e880b881a188c3d747c78a9e1f1a404c3ed0761201e0098754900708c40e7480187a60f641d347ff88f20f4a3fdc3370da51fe61ec87f788aa0f4a3f9c011016200143a6874900dd1f96137825d215e06d23f1c2b103a51f863a886248fbf002c0d847db897a12a23ebc12101c11f5643388c28f9f115420447c78e4a1eba3ddc4a921860eaa3dcc42308111ede13087b58ef220b23d7c54f09591eae0b080e68f53193c3d3c6c70e6502be0ce80ae832f12340cb403f833e00fa1abc19d06ad1e7e18e87da890f1494243479d80aa2b7a14cc19d0531076629281d881ab1cdc06a42ff8e720bfa1e8c19d07a11e6616f89fc8d9f1ce436746cd8e721b32390c7350e411c8e39a87228e3f1cd438f46cb8e721b2a382c7370e0903160d080c481830684060411f833e047a08dc19f023504660cf8118823b067c08e47078e6e1c1a385c7370e151c0e39b87028e131cdc384464f8e76193a3c7c80d0fc11e2643488208eff21a43dd47178ffe1c5a3bcc7ff0fe51dde3ff87aa8eeb1ffc3bc47718ffe1dc23b5c85d0f511d9e42e87768ecb21fc41c476390fe1f922ffc8950bfd1d7e44a88548ebb21d4444475990ea1e9a3a8c88d10e11d2644687748e8f228c3b5452d913e14b23a2c89f110917fe43685fe8bb721ac2ed473390ca176a398c8630bb51c7643085da8e37217c2ed452d90b214b21bcc80906f11c66403837880071d1400147178eb2000a18fc7490005030e0d080c2830f066c0c341578b7a055a093c73f024d060e0d48182827b06a409e4043863e010a0c2c1a10309146639d851881d314dc074418d834a06320aac1a302a9051617281448e2b126456d46f185ca43da067c1a9019d03360d480cc81a706a406940d1835203420b6c1a502d91b4e39f871c8ca71d043694191834606420cac1a30329194639e87308c6f1cfc38d45ed8e7e1c622eac73f0e2d166e39f87148aaf22543e7452786f2176c532880a8a4720041bc451d86f2203440544ed88f20f5a261c5ed1065130645e87e2897f10e4110448b8ea2000a23fc6f70c3910a60588096872f09bc0d742d990ea229a0edc2d905aa1cfc0ed82d90db22e321a8c55308190c8e66e82951a590b6639f81db16e21b5c5b942d58dba1b6c01e42c78e7e05f45d186d717410a7e046808f14f909d65e48bc70c2e2c9a120c09b0006429c3bf41d9833a0b5c08f4197806208ec03088368307093c0684123824603920afc4990b1617da0adc73b0ca1055e0d38107032d04f624f80d0824f1a442c98718820b1cfc174868d0da5035e127821c81ab0c9438440bf8c5a0eda05cc1a100c616140af4079833a0c84030815e80871cdc2bf86790e15010600190cd026500fe16d852b0bb6130c08d403d807e013c01e403f8bd217cc01f8041089e015c01e4041807a1cfc39e83970bd20e541c58bd7055a087459d815b00d2060c52b403f8e7a1cfc2f4803d00aa0e2c1cb804f02da295c2f983950e821d0c02b803f01aa242c016819d010e1ccc02086130a3222044348789030a018459d806317ae02d42f783110c1603a487d80e6808317cc2f483950716087422880be807f0ffc304403d98da00f439f873d0e820e5c2f985ef0bc60e541c8838306220fd4069890b007e049c0208195020e04145ca86bf120630c4058805118b9010601e831107ea0e5c39e873f0be60e54069890b07062b1c0458b5304661cfc39e8ac7062200f42f98395072e0fd4069890b011a2f741e683910bde00fc093811501162d4c0e68350807f1cf439f85f3072a0e5c01e831107ea034c48583eb007e01e42f785e90bc60e441c5838313aa010c02084db005e039458a828703fa199c05c81970a222b1c16a808b172a07345a940b9807e0e441ca803d06220fd439e873f13aa17cc1cb80d312160fac0218041005e2c540fe81c100f20e2c2f485ef09b60394143825901621d045fb852b05b606842f1838301d60ac408d8b95021a1e543cc8195117a225409487f90f620a7c1b3833d02ae2ee409e8a5680871cfc39e874117ee275429582db007a0c441fa802d0be60e541cb80d31216123c12181a10e6602e40758043023502e639e873f0be60e541cb803d06220fd4069890b0bc60e441c18197158e022c0468b5317ba0f345f4866501e20b546068b95005e0b1c0e68b14808707643ce403f862202e408b8043007a01e439f873d0e822fdc3a183d90f920fac30581d5007e31fc6338c71002a002401c87710ffe20641d383a9083219dc25e8b6d18ee09e40db86650e8e18dc3cf403f8e861d0401e860b07d61f241ec80b9022e1cfc39e80430be60e541cb803f01a6242c0d583830162004406b859b06462b1a06bc1d500f21cfc39e874117ee0e441c18c4d18b2002401c87710ffe20641d383a9083219dc0ad90ff16d902e639f873d13aa1cf439f85f3072a0e5c01f80d31216068405c80eb0e822fdc29582db02361e744348881005a123c121848a8173010c39e873f0be60e541cb803f01a6242c0d0803d077217bc2f183910706) (q (ReplayFast.packedGroup 6 0x266c3e48cc2864726fc55f4311825a28c20edcb4116861b5c59f415d8ef2097a0a2c00f0c9a0ea205ac999005b0514016805502b900b626880b508a200b468187430e821cf4145864302ba198c2ce805103b6311c21183231799076e2688311079a076c1ca838b055a087405a8451005a13443a18741136e182c1fa87c9039a2694226899e88a317cc2f482ad0bde114233bc5b1069e1ff230cc34f0e4517be028815c8bc712f43dd444d8d321a6c5bf43238d2e347a163d11f0e4509d651f8aaf02562e820edc0b51a06108c623417d93b229dc0978a6e82bb1cfc39e85e90bc60e2c1c1866b0cd20c142b486f2828b051469240b5855a05146b580b50cd2356a05ac15d09a20ab40be8ccd094605146b587430e8217bc2f4839107160a2c335865d1a5e3594143826f0c1202d41e68d3b09b612f45b2415d855a05146b5865d055a05f4666815d1ace05146b587410e7a0e441c58d650cd634bc143826f0d461a745b5417d89a21f242ce415d828a0ab43318d6a805b00b40be414583b6051468189bb083e05742f985e9055a134405a844d0daa1cfc2f18d1f0cca159c1638d0a83b7134405a8cf482bb134405a8cf50e8213444dd85f30bd20ab405a844d1a061cfc20f817d10de05160a2839509a2340c4dd841f0dee345c2f985e9055a02d4226817d0dae1b542f1838b043209d432f8566828b26ec3e4815d028a076c19186f70bf63382191c5f30bd20ab426880b5089a340c20f817d0e821cfc43741db89a202d42fd8cd8828b05743e489bb0be617a415684d1016a11343a187410c120fd430586d51a061cfc2f785e303b634fc69e86650dee159c26d8d390a9a2f245f58bef17be186433b8b35028a2d9a0edcd0309a202d43a187410c12182c0ea83d90be617a4156844d13761f240ae86d50e7e178c20f832303b6339467086650dee159c1638cdc864717cc2f482ad09a202d422687430e8218241fa86d51a061cfc2f18c31185a199437b8567184e0b1e2a68bc883b7107c00486a7002a204440987470f8a00e401b89890e861d0439f8bcf17a60b6c295848f04861b340ad86c7112d05764dd865f09a21f24330880f0cb617cc2f482ad016a113436a8d030e7e178c2b3815d0a9a270c6b0817d06461b5c5c0415d89a21f24330880f0cb617cc2f482ad016a1134681815d058e076c20f892519b20a54693415d8cc21b540ae49c3855a356c20f8d3890df1a5c5e944d1938617cc2f1839507220e2c1c1828b08fa134443743e18e821cf41f049c38bfa33f24e0c29304b926fe5d8812b149d0b1e39f817d17921b6416349bb855a344213ac7430e7e09d24dcc2b1021926de3a0873f17a6185c59449b58a9e12aa4d9c00f074d26c61488730935f12f41d446218fde097211cc551047100f63a88620805b00b430a803c935b2a4c54280f3125926ae36b8a9c93531c0429349a78d2a1c824d2cd1119860804623498d83c6012a101c19d064201a4101474f801e0eaa261c1e303750ab615683d906210ab63a1873f072a0e2c15680b50c6218bc22482170f9233f41ca839107160e0c4c642ad8e861d0439f85f30bde182c30481d5134a130c20081f7055a18c420c81ff134e1d3c65e85fd1991269e2618d350bfa33624d2c2ad083233d43a087430c1616743e4860907ea075439f89a503fe18c23a7c00f0e9d269660d8cc300121d3a4d0d0c30951267e62e8c830fe630c24cec00f214516762ce87430e7a0e541c1823308f219024c5c98b0c9d266e3a1873d072a0e0c11984730c81026e0b8809a86930d241d3478b84de003c3c549998e861cf42368640932f13743ed49958fe209824c9c4bd094d26461b2871c931f153425649078a9a241a4c6c5fd10dd262e36388c0931305f436b840a930f068439987310ec2249c0618373023d26160b6833101c9260e055897a9303015c0ca497f866a08724bec1ed03a125ee1af819492f314dc29783ce8eeb1dd4416497786ca1d2a4bac28903a125ce006894292e3122c3ac813492df0cbc122839892db00444a1496b996632c41cc4969897a1a02484c29504b90e8e1d188130f8a102422a890907ad259e0fb81bc92cb0a44367496182420392451c4eb1145125624a83d28aab1554391495f8f8a102a4aec4dd07ad256e14281bc92b3126c0c143a387460f641ea890989ba24224abc009120525560fb83f50c19254e254895187b2253e26e83d4929b07940e7494b87b20ed24a4c0091b5d1fde1f587f6928f0024009874c928b107c1d549438e9a240c3e287f89283098449ec7ef091524ee2338892926715d41d5493186661b4a308c63d0c2124ae17186529247119c1f783d292270a5c13042c987da0f52162c2c906fa0b12487c86d07551fe63fc8408921742741d349098952210441e87c5213a10243fc83a2920f1c94256490390da0e9a47dc1ed055207421d7c3d9075d23de2068623095507a611681e9039d202e2a7880a91bf0a5c43848bd87fe0ed2457c29b0951229e25b84aa91470a7400f810291430f5c1ea845507b2227e8518408912b0b6c293489387ce0f4a448c3eb07a5210e0eb8842911b1dfc1bc488987d60f52442c3b5076614bc2c885f690ff14cc329487d8022371243dd09f081121d600780071b8921c6137825c90db4274001486b8242012a434c0110e2d219608088638f26) (ReplayFast.packedGroup 6 0x326a05ec5e5034606941c081a70daa076c32882a10d661ac408980bd09e62b0c079812b1492287407c8c8a81e7068c0d38113150e2ae40798c8a89e7068c0d381130bd60e2436a8637152a2ec45d58b7101f2323c37b86d1192502f636a85e50702194434a85eb071218dc0d18199034e151c2a8854b0df6225c1888737017a04b44c389ad1526147c398875f09e502f639b81a3034e044c0d48199034a278446b8a17145203bc16783470a3e13cc647885721b61bf416585230e3602f408e46fb8346069456442a183b617ac1c486d50c6e068c0d282a10df62b26098812f0db627ca37dc6d50bca0e043288695035206944d886fb130e04b446b848f090628b431c8a248df71bec44b4a0d8352068c4728243152d26c60d181a5153204b451743118346069418849878352068c472848f09062a5c31c8a8e912f068c0d281a7122a04b449646fb8a96151c0cc89b08d9706a40cc81a5034e28ac5278a4d11ba247c52582f505f21cdc16d852b0486123c28e889b11061b2c37b864e85431b542f2838103b6194434a85eb071218dc0d181a5130e0bec17a82f90df60a843e6ca4d02562af2150cac30d2a06a40cc81a50e720b6c29586cd111e225c44d87cd0d8e147456489b1159604ac2d785ab02ea23745228a49054208dc31f86bd14192b2e0d481a311d6207c11b8abb0c7629f2564c1a903462b1c09588eb103e120c55d863915692b1e0d481a511ba207c2418a4b0c72291237dc5eb07121b5431b81a3034a2b1452786fb1a1d2b160958587157d2b0e0d181a5034e24e4095891e93631ce416d852b13621b324c3c1a9034606640d281a7152a23f45d88a2b13462ebc39b858705b614ac366889711321b1c40f8bad0c722e9c2d7848310cd076e2f583890daa18dc0d481a3034a069c11e873515522a9454a88fd176228ac4d185b10b0e2b0c121823f046e2eb457b81db0c06181431e8baf17362e9c2958031091a02344c34ac3834a28ac2f583890daa18dc5d88587064a068c54a85b1069e069c4d181a911fa1cd40cc8ac30a3a23148778ac5175a1a5c5d78601173612342948526958b066428e88830352207c47e4ac383462a542d881a7134606a447e873503320b5c16d8af7175e180c5d6848f0c0e056c5cd88810a52219a558c0c30ec21c62446c0ef059e22340c34aa98346069436e86d906452a960d181a50dae0c461888a9a95470f4c1eb83d909ba2752550c3f510192a7e0cf819b09d203f2544c7a502692a062c7816c94f719743284a77857a2662323c17101f5060e0c184970942191a538c33714df091410b4a6b943215447cc473d8426434c22486330e7a18d249bc009126d299e416840c94cb09a4531c4b701cd297e26383b4904f12ac41386e094bb0fac30647df84021f7a4c9c4bd13a6264a52dca5b1a9617ec66d4a5b8bfa17e46714a598dee211252bc3d9008d10960d181a708490d26007834894ab32ac2fc8cb894a7249c42743e186ce0da41f080b294a30c943834a418da2183a51dcc130bf630ba51ac747063d28ce0f589cb0099272624b89c885cb0b9416e81d0943f09e40de4a198aa212b2505c3f507a5087e022804b093e060a10dc21b070e087a504c01d08b2216a501c2dd0379207e121848f02b5145e16d852b023a207c06145138a2e177c28949fd8a62143220ec41b083a1cc24fdc2db0d9527de00d80111b8d27d62a884aa842315bc2b685b516b9082e108820b05150826104820f0515275625489d3a1860ea2093c333024d02fe05f869293a30adc0e949cf89d212a24e6c1e3129a06f4261802d83a20d6416e802c93970b840e8498d808a04f44c645c387a60f5c298851086c70d8c2e181949393092405280d0938b12f43dd49c388a21bca4dec5bf13770d74328415f87a60f5c2d9815e937310841d349b78b7a25ea4d2c54d11ed267e4c8870693371d1c40883a8933308c40e947718ee200da4c4c1bb065e06f23b8c771103125be12a877a897f10dc25f493787b60e9a492c2eb021922162a68884913b07bc0e7415f8a62057a442c40d0c4612b2437c43507d20ab240dc24d06520a2a407c1e50c1d1f260d481a70f911ff60d181a713711f260f1804485fb06940d382fc8f770eac86184aa8e8706940d380e08e8306a40d181a7137a234404689368e7f06a40d380448e7b0ccc3138127076d1b26318863306661a762cb85ec8d3716f40c8464d883e10222fbc6af125517ce35a892a8bdf14bc25785108bd31bac102459d8b760d7435e865089a30cdc316863688e718dc228c65d0da511360b380de8897142c1eb43e18d92046a1ccc655072a0d8432043958caa19121c8c5e702d20e0e26580e701c20b9c2d3430f88960c3632a863283db07b415581d0805b00b44b742d5805a22120afc02d02bd0ab601685f6851700b41cc40b5861a0dec187402d805a02d467e402d805a17e43318d1e805b00b43a187411a4a2664145845508e60ab416a8cfd18da00741c18d1f0cca342c1c884ad107e182440d83d907950e461c18d1f0cca342c016899919fa1d0c39e86431336137427483e119190e0e01689990bf233f2156c2ad070634421c5c7ef21590e0e01687430e7a190c4cd89991a4a1cfc1ca839107160e0c67e87c90bf2113468f865b0cce345c1438307113a1bdc1378b5a889b00b43a1873d0c86)))) (q (q (ReplayFast.packedGroup 6 0x1cdc393865d1902194c63e89b10d861b144d44185834a01ec0968897017a17c42f2838f03460e040d3818513621acc3588a17022603bc64d872703b506160d481a5025a235c24782430e76169444b81990a5606141a3c1a5071217ac2bc85751462289c0e6c6850da5061643381779102056a079c1a9034a01ec09688d7112e02f40d1836b069e05dc0b9834b068e08f45078a170c761acc51689b1091e145c013802f00521d544fc87cb039a072c673872710a101ee0d181a500f62a540c28bad01e607661a7834b047a18ec59f40f3834a01ec51581a3152a06145d684c1137e0c942c381a7134603cc5d7852b05b607640d488fd017a066430c823d0b621c8c46188c510ce147424182370cef2e9c31e8b3e8c3306a447e81a3152a066431d8639167e2e9c11b85af0906149a2abc5b10c31118642986ce830b069c03d89a301e62ebc29582db03b2069451581a911fa068c54a8199071217ac1c98243091e11444df86d3030a05ec18e832102a22d6458d8837005e261c57b418583462a540d2834f08c208f20bdc17b091e090c293837902a6096c40b818502e2046a0bdc24302f51146121852b05b60c94228817b82f605d41bc8817023511461928587091e090c29582db0a4e05cc01f40f383b201ec0d389a3034a28ac0d488fd03462a5405e85f1071e06641c485eb145203cc16b82cf05a62bdc5b88b590c061acc5d6823d091e16c422886d30ca6181c4df86951736161c294867688a3069c4d181a51456068c54a81990ce21a3c3468ba9137e1604292899e83b301ec0d18a95017a06941c485eb0e6e301422889be81e701ec53d8a2901e6069c4d181a5145606a447e81a3152a02f40cc83890bd60e4c1bc874b109e096c40b8a4f06ca155c5cd8a5315ee00bc0ec8ba910761b4c4df86010b0e03540ee8bad0356123c30b80c5163601741104a5380f629ec51480f314a529ee0d18a95034a0d3c1a3823d0d662dc2514c1a500f628ac0d18a95071217ac18e832516b228a44df4a53834e268c0d488fd03320de452786071735293e40b8529111d20ee338868b137e161c38340f3835223f411f824315ee180c5d6407b817a06a40d18199034a2b0c079812b062e23ac03d85c90bae173c292851f0a5214ac55b8ab9154e2af438f86b1047a1a443e8851d047e090c534860515751f460d182d70c0e29a2348c5f1071e068c46288b90e421a5432986710d161a42358c5f10bca0e3c1c086b103b51c7e0d181a5067a0d0c54383a58d6608f203dc1a301e604ac0d488eb062e2b0c0cc81a5074a29a4017823f05ae20ec11e8a4f15761cec247871f067a2a1c3598abd106e0b5c11f802f034606941c4839300ba01840be811f04421e6c0d587d100f51c7e16b871e949f06a40d188eb033218e431d8ab5015a29f4241829f067e2fec558483b95860b5c0d481a3025623ac18b81990e6a0d0c38f43a5834603cc09581a911d62b0c05e8199034a0e242f5883b074a0da416782db05a62a1c55e8a830c062aec24786b3047a16b434a86b5157216a439088c310ce2b14514c68d0da516b60d1812b035223ac18b85f1020a24ac5628abf0ce21c1c2d688b48d6717c42f283810d6629ec49543a581e604ac0d181a5074a0cfc19e834314fa2a1c11e81cd0d7221462f2838f0702194433582c08fab118436945ad8d8e207a1d2c0f3025620ec0d481a311d602f40cc81a5071217ac1d28237048629f455d86050c7a18ec5538ab5047a270c24685ad0c6e1c8c56287d4874b03cc095883b0352068c4758317158606644278927111e2a9c1d2860715791a463838abe874b03cc09581a3074a2a0c56181a911d6066441d8317109e249c1bc888f154e181455d83550a3a214445c83890bd628a436986710d222adc2c08a4c874b0664079812b10760c5c427892715860e9408f4a4d823e02e426280270052240a514c0f3062e04ac05e81a3034a0e241c98ac5157e035438386750c2e2a0c0be8987836e0862447c031023d20ee0d1873b0e722aec3018abc874b068c079812b071217ac1d2873708e62afa1d2c0f3034604ac56181a911d6009c0148717103200c45538269062e02f42f88199034a17ac1bc8355017209d441d8ab7074a0eb46a0865d10af19a426d483b834a069c25b80e28e3f00bc11f8a53023d03ce0d280f30982293a37ec6970e4113062f5838908e511862f283810cb629ea079c1a3034a27b41a081a911ba2b0c37a831901e6293416d852b0dfa1bcc23082370486284431d8a4a88c31bd437982db0e6e06940d488dd034627b40cc851d0a4620ec44184c1158e439c52586390c76291450885af011a11842fe82268dfb06940d180bd0bca0e046b486fd0ca208f40d181a513da16c439b81a911ba066438f8a4b0486123c28e852711361bfc367471f834606944f685b10e6e06a446e81990e4622fc46188c50522147436782370dfe2844433863d0906291237ec737034a06a446e80bd0346066434a86cd111e226c88f851d046e090c5088a4b0c761c7c11e40f38dea2b0c07986f30df91d7e3478a468dfb02f40d281a911ba1bf46198031005e28dc30389fe8dfb06a40d384f30c0e0112279c1a9034e011a150c04d005e30ca079c5f10bca0e3c1c080f303b7194432e865281e7068c0d289ed158602f40d386b30d62287408980ef0e4e) (ReplayFast.packedGroup 6 0x8fc1218af7175a180c31584c1174214ac2448063016602bc3d88175124e046a33bc31d064606a447e81a3152a01ec30c8bad0c562e8424480630d0e1d84060808b011a19da343c1a911fa01ec18e83230c322eb43158ba102a21ecc05c46198b0e1cdc0a881a911fa069c4d181a3152a0a8403d861303320694228848f098229ec28c888111061b1c12d851d0c320b3c57b84730c0e1acc5cd823d0a5216c4399431d82a206a447e807b0c5218b45d68ba100c6161418e87b301650c760d488fd091e090c03d8613035f1b1c3274151854206a447e81a7134601ec1c485eb06de0c840a8831d064a2c6c5ac8bb10c522eb4343802f035e2bdc33886f10cd617b2343c1a911fa123c03d8613018a096c440864e835f2c6c5ac81a911fa069c4d1802f0052009c57b8755036e1f0c0d78687199d1c0e385848913211c060d281a911ba28ac150807b0476090c50386290ce51b463138aa48d870a84380807b0cba19c430981a3034a069c30b823d0d86068c0d289e1069e16941888aa50af21b44381470180f6197433882a10c26068c0d2812f0262185c11e86dd0b460d0c36289f306321c14368c2c711591b160d381a50d871a2c34680e284e7068c0d282a10cba185c11e89ed06822b0c338819905ea2aa417d868d142a0b4c3a58e2d04e519ce0d181a5149604ac55d4619805e0b5c06281510a39185e2f283810cb61942260c2a109822eba191c2a103460694191461586861c82260c1a3034a1f32239c2a1034606945b88a85025a285a230c6550c110f462fc8caa868f19540ee86e50c5d0a860d181a5029a328a103c65103bb195432141db8486123c8678184839b195403d41858486193a0bbc243091e1ea20adc52b112901ee0d181a5029a01ec65140bd8352069c0fb8044816f07dc0dd40ad8da2182a047c08f0db61b64560408f93562a5203dc1a90346069405e807b011e04c409788d5015a27bc121848f016e056c11e834303b5056e05b81a500f6023c09881a9034604bc46a80ad13de123c39d8199071217ac079881f1102219c2bc857513e607344f440f3834a068c0d3890d0a3e14ac4f586b113e102de0d2807b011e04bc09881a3071217ac05b8319062627cc4ee86870da502de047807b026204bc0d181a50b4608f42d089e70c7e276c19f81a7121a167c4f586b113e20b6c0d488d5015a27bc24782430332439a056c07b011e04bc09881a3034a02b42d185a1047a18e44f340ad80f6023c098812f016e02b40d181a5098227cc18c85790e6e06a446a81a7121a02f42f8838f0332219c2ed88b705961c1c33880f313c600c40ad89f10c06194c0268c330e4e1bca0adc1a3034e069448682db023d03ce05b81a3034a06a446a81a7121a180430289f113ae0b6c017811e816f068c0d381a5121a14a429589e30c0227c2056c08f034601ec098812f034a13044f983190e6e06a446a81a7121a02f40cc85cb090612344f389e30c7218f4300823d13b627c41a1823705b61552047c07b017a06a40d18199034a0e242f58897015a2784472820701e626c416d808f0b96123c2418a97151e18e431e8473047a29e4188834d046e0c942aa408f80f6225c07989b10a560b6c10381a3034a02b44f0857b035223940cc808f047a168c2ed82cb016e223c1108a8b005e1814530408f840e01ec44b80f3136214ac0d181a5015a27842bd8199030a176c16582bf10ce226416d81a911ca05dc547815b0c76130453c86cf062208dc0478673111e030454881dd1515056e0d180ad040e01ec44b80f3136214ac0d289e10af606640c2886711022a5c506815a84430b2c08f4185815a068c03d85a1151e05de31c80b7815a068c54b807b112e03cc4d8852b05b606944f0857b0352239405e84c1103e0c444408879064a0d541b2846101aa19cc33a86150c2e2a4453f8a8d016e05f2079c207034602b403d81a5030a05dc079859f0b462a4c358823c840f068c05681a5071217ac39a8737047a1f5454d4177834602b403d88970a4a14a45488a8b03ba180450681a3152e06140d488e50c0e298401780c504b605da0eec1a3035223940d289e10bea17ac02e8063040e2a320c2c1a3035223940c0c48f091a2a5c3008a8a81e701ec0d181a5015a27842bd81a911ca225c0cc88670e3a176c45b87d321d244bc16580f3152e180c3008a6115160b5c44740f380f6068c0d280ad13c215ec0d488e5112e02f41c485f50bd6192c12180f30ce21b4c18880d50c2a185c546817d030a2a4405b8a7f05a60604447805d040e2a2a05bc1a3034a278419281dd00ba02da0eec3890bea17ac1c9822108a606dc1d6860c830b068c0d488e5034a27841c483930cf20f4453f805d044206ac0db8a61005e0b5c0ee40f3834606a447281a513c20e242f58a5115361b4c345868d152229fc169831d111e2932056c1a9034a01ec09688d7030a28b42478243034602b411e80f30b4a02f40edc72310aa23020c2c1a3034a02b411e873501e606a403d812d11ae169444b80bd034e130439183110de622fc46188c50af235a414881851362180c30082a113f106160d481a511ae066416d852b0d9e219c38084830a3a289411b863d141d02b607981a9034a01ec09688d70b4a02f42f8838f034606640c28a2d0c7618e42608a0f144a02b41a38311046e022c2418c79190a)) (q (ReplayFast.packedGroup 6 0x1ec309863d0aae262c33940c1834a068c03c89ed035223740608a4501d2022c31f8a1081d301e40d280c1148a0c8c0ad857f148e068c150858304ea171c51583190e6e054c4f68341034e247c0d488dd0332223450e86b309820b6c38c83790ec21dfc0618187004a00c40788a3714920f3407440c1834a01e4191815b0afe291c0d182a10b0609d42e38a2b06321cdc0a989ed0682069c48f81a911ba0664046888d143a1acc26082db0e321d843b280c301820094018805d146e1c5407484030772117a0bdc3230346069403c8a2b054217941c086d50db21be411e86510cb634520adc1a500f228ac19183190e6e054c0d189ed0682069c48f81a911ba0a840cc817b0db208f405c8a45011a16bc446815b143a1acc26040b98daa17941c081a3034a0a84191807914561b6411e86510d2a02e435586ca82f7069403c8a2b06321cdc0a981a313da0d040d3891f054201ec30985f1071e066438488ad116e22e488f851d059e0b6c1698a1d09822854359823d0b621c8443386950a4a1d7c3294153834a01e451581a313da0d040d3891f03522374150807b0c2606642ec85d10912123c24182750ce629143158627064604fc05c87091172147416b82db13fe04ae30184c081730a840d181a50db202be31c823c80f30a8403d8613034602bc561812b0172054c03c836905f21c7c260852b02f60c8c56280d51166249c08f82a1015e04ac0d181a911d62b0c05c815300f20da403d861305f205ec562832301aa22dc5278aa7116a1b1c0178a690c0a1464339417b854202bc561812b0172054c03c871f098214ac0d181a5068608f419f8a7d035223ac18b807b0c26066431d8673091e05ec0be862d155e018c2c281971102096c41a8867018210ac22d863f1569065e0d481a30a3223aa0bdc48f00c2081437588790c9d054e0d481a3054202bc09588eb00f6069439d87370ce62afc3138629155e02140318bf8817306a40d182a1015e04ac4758237048629f4339863b0352068c15080af025623ac121867300f6069411d817d0c562abc3148ac506460c5c309808f01aa22dc1aa80b880f3068c15080af02560c5c5618199034a0e242f580790b92173c28f85250a5614a455c8ab709822a9c35887d1047a147434886d515521a2c2f6407983460a84057812b158601ec30981a500f20b3c16d82d3150e130454186b3047a05441918ac51552035445b81530b522ae435a81cd0b5a19ca0a9c1a903460a84057812b11d60664433848f039a19ca0a8c5f1071217ac082868d0cc617b203cc1a903460a84057812b11d60c5c03d86130332069438c851d0e961b1c45c90e902a2054c03c8527158a161413a862703b619ca03cc2a1015e04ac0d181a911d60c5c03d86130b8e193c339807906461c2404786390c760a7c55a40798352068c15080af025623ac03d81a50c5201e40be4153833202bc18b874b02a21c6436387610352068c150812b11d601ec30981a501820184031817d04ea18ac0c2867282a306a40d182a1015e04ac475831700f6184c0d28489091e09d4339862b02fa01842f440af85420e3c0d481a3033206941c081a7152a268c47e8151032e0a6426087390a56076432e8617047a0d3c2d8817b175a02bc5d3863d167e196c11b808b0cc21c64446876308e6089c0e082c0815f066415081a3152a06a447e81a713460a6426087390a56065c0a881a500f6076432e8617047a0d3c0bd8bad0b6202bc3098483011a054c11d8b1b0c520c8c2c38867116e1c2a0a9c7190a4e1d840a980c083b3069c4d18299098214ac39c819702a206a447e81a3152a0a840cc81a5071217ac0ec8bad08a205ec5d8834f0bda0c76372823c83b3068c54a82a1034a076414c84c10e72065c0578151035223f403d86130332069418e851d0cee22e458d806118ae021431383230b0e1c2a18ec1a713460a64260852b0e7202bc0a881a911fa068c54a82a100f6184c0cc81a5047608dc58d8b3f063a18ac31d8323174208f42c3870b091216c44c84299832e02bc0a881a911fa069c4d182a100f6184c0cc8a7b0532300c0ed8bad0c06180457b804d005e30aa14cc2a114f6065c0578151035223f40d389a303462a5403d86130332069432e8617047a1cd40e68bad048605ec28e85cf0a4a22e45d4870b0d162ec20cbc0af02a206a447e81a71346068c54a82a100f6184c0cc81a506ea0b3c16d82d308e613045ac86b3047a16c40cb868d0d1e0c8c5d485870a4a1c2c1ab88b700c2018c4338b1b04ea123c3158bac832f069c4d182db09820b3c23985f10bed02be0d389a30be219c405782cf05b611cc2fb84c0815f06a447e80af163608ec0a881a713460a840cc81970bae173c295807909820d5453d8378832f0e242f5867105322ec42f681a911fa02bc58d81a713460a842f881a3034a065c5cd83e10b0a160413a8ba9075a215a1f0c1a911fa069c4d180af1636065c5cd8061047605440d18a950542066403c842d0f620d54017892715ee046c303817309821ce41bc4299835223f40578b1b00c208ec0d389a303462a5415085870c32130429582db053205cc1f04619835223f40578b1b047618645d6873702a2069c4d182a1033229ec301860115ee2e6c16b8a4f06f102be0a881a911fa069c4d181a3152a0a8403d831d06461cdc2c3867706e6) (q (ReplayFast.packedGroup 6 0x6944f0857b0352239404482a1112e0b6c39c807b0c260664045823d018a00fc244848f09062a3454b8a8f0c56189c31e817d062229e41908709069a25da01fc2a100f2068c0d2823d018a168c4f0857b0112225c295873900f6184c2f885e5071e06641c485eb0702069c43388b701aa0c442f686630cd619a401f80eb058614444d640c5871217ac36a85ed1549023e0d181a911ca0664302808e818300c424680b98442176a045c079034606944f0857b0352239404482a1112e14ac39c807b0c2606640458655011f05dc54b408b854201e403d81a30b96184c045864f0caa2a5a045c1a30a9606944f0857b0c260e242f5887906ca035418886e50bd9022603c82a100f6184c0d481a3033206940d38089025a15ec09788e5125a2a6404586070c062a2c0c08a970a521cec28c8881149e219c16785a3074a11ca045c0790542022409681a3025e2a640d3892d035223940d28a61005e022c32e86170d8a08f4552873f1865022e1508079011204bc0d381a3025a24b40d488e5005e08fc54c807b0c2617c41c781a50ca6060404580c500c2018c0be8a8d0c5a0c4435586af0d5a198c04789ad0226326a045c1a3035223940c081a7125a00bc11f82d70f0a096c49388810c9e2a5c30080b91515022603c82a100f6184c0d481a501820224045889711ae0464079848f091a28b43008a2081e706a40d288d713f200bc11f80f3018504660d481a511ae27e401782d70346278430981710caa28b428c8881102e0462082c50b07a903ce0d481a511ae27e4017823f05ae1e1412d89271102193c5168601144202e6294811e811701e405c8695054201ec0d181a5026204144eb808b0caa27ba045c1a3034e06941508079026224340d488d5005e01ec309851910ee220488f808b01e608f436e86148117205c16b811e81130a8403c80c100f6184c0458607025606a40d18199034a225c46b89e1145a28842d2873b0486123c28c85290062220412d878910ce030c06283e50aee15d4044800d121d04ae03c82a100f6184c0d481a3033206940d3813111aa24344f789e30e76090c24785190a5200c444086c704b61e2406180c507c60f9400e800d0e2e206408287330aee24ca082c0790542068c0d285a30b3e08f435889ea8183068c0d289b1026227c205cc0790be20e3c3618652811706940458603145d022e03c82a103460694098860313e101e615081a9034a01e451588dd011608fc12189ff0ce604ac03d807901160a840d28a2b03522374121867301821c04191823b140e18ac51f8583091208fc4ff823714220dcc1bb81a313da069c48f861303320e0429580b9023a03ac0778175143a219c3cc88b705fe099450a40b980f2022c3808323034a06a446e823b140e01ec1508a2b048619cc3158a3f0b0612241b78377034627b430981990f2e249c1b287310e1216bc05c8a4481d305c40bc8787023903060d281a911ba08fc4ff81a7123e00c43028a368117068c0d2807913da069c48f8a2b054203040748171020a0db41898a1502a21304295811b034a01e407481a313da06a446e808b14220234522863f14560a8411e815302f20d041638794820b068c0d282a100f2030407489ed035223740458a11011a291431f823d0e6a054c0bc817114560d040d3891f0be20e3c0cc810502f613040ad8523109e447c4938721023a1a5429286530d16291a0bdc52b05b62012082c153034a01e40d189ed0352237407482a102f203045158341034e247c0cc802f006227fc51b860709821ce416d8523109e447c14881050e460c720a9c1a500f2068c4f682a1018228ac1a081a7123e06641c485eb02a503a606081a500f228ac15081a313da0d040d3891f03320e242f580e902a71b5417a85ed0ce2185c11e873504e6130429582db12ca213a074c1a500f228ac0d3891f03522374074802f0052009c4ff87550f86054c18a8313140e06c450a81b71981054e0d381a500f2247c06081a911ba03a401789ff006228dc30384c105b61ce451581a313da0d040cc8379109e1dfc14881050dca069403c8a2b034627b41a081a7123e0a841c78199070208f433185b10cd6061c44680eb05862872082c1a7034a01e448f89ff146e181c26082db0a560e242f585ed0ce21b3a074c0c102a6069403c8a2b034627b41a081a911ba17c41c781990186096c074817b0982194c0ad81050cba2854602831306f105ee0d281a900f223740a980c304b628ac0d189ed0682069c48f838f03320e0439c82db0a2e0de407580ef0626287450a8265058503a60d281a900f223740a980c30f02447c12d8a2b034627b41a081a7123e0a8434a80e90982145c07780f102ea287452487210d7a08f2074c0c1034a01e451581a313da0d040cc815b02f60de418980e882f7069415081a30e6a0c74602415b834e069403c891f05a603a60a88a148183054c0d2807914560a840d189ed068206a446e832302b6171c2c1857f04ea291c0bd80c1047a1bcc07481d901861e040cb911f134d07660d381a5123e06a446e80310052009c51b8903039b0eb46a0419782b605ec0d2807914560c8c18c8737034627b41a081a7123e01ec30985f1071e06643c1825b06ca0de438282db0ce2194c26040e980f206940d189ed035223740468a450116284415080c1047a056c0bd81531456) (ReplayFast.packedGroup 6 0xfc41e9424587e613ec1ea42438e2e211c3d7423f8a9e103211ec26f121108ee08b8038846f17ec741422788aa282a110c3f507a908162a790aa840720b420541db84de27020ecc95f1025073649e90ac835f13a411c4197887a0ab20c2c56b004d0606137817d85f61544860417b92f2136a0bbc5a70b9a05ce29a83ce82b711b450541538e2e211c4fa4151804213a4457413f853612aa097c1e3131900be292802e82571614101411f87ce21ba08ec32506ad04660108a9e82270b7c501406f800a01ba014c52b005103ce26c83b481d300744fb40d587f6297a062c5b30bdd030e3e489cc818314cc2f940b98b2e1342057c49701a1023e32a860a811715c42ee856e811308b40e9407b857a074a03cc58d0bd900fe12282328063084c0dd402985b61b32013c1a3034a01ec30982a100f2009c0978131006208f404480290b8e172c2d089e7007e27cc18c8709116a1b1c0d281a90346235431c818513dd00fe0d181a5054200c411e86e5071217ac01f4089871217ac36a86fb007f185c2f64029834606941508031047a022403c8027025e069c098890d0a5606a446a873900f6184c0cc803f06ce0cfc4ed808b005227cc38488b710ce123c31d89ee805301ec0448739054201e4013812f0262068c0d381a5121a14ac01f8367006208f404580af0f1e0dac0d488d50c26066401487330d8e02e44f280c1011e05f2060c065040902e601486130346069405c408b834606941c485eb0af215d44f989e90dca1a142f6403f83460694150808900f2009c09781a70262243429581a911aa1ce403d8613007e220c045817d062a08ec05785d10af215dc4f989e50173189c32789ee815f22e430981a3033206942ed8709005227ca045c1a50352068c46a81990116176c244848f13ca18ac4f7408b83460694057403f81120a8403c8027025e068c0d381a50262243416d81a911aa1ce403d8199011605f401f80af8af215dc4f9862d13c900fe15081a5034601e401381310332022439c812f035223540d3890d05b6022c0be852b00f6184c01f89f3011f18a40bb89ee81170c5411d851c807f02241508079004e04bc0d181a7034a04c448682db0a5606a446a873900f6184c0cc83190e12147445b82430476219c4f7817d091218ac4f2403181120a8403c8027025e068c0d381a50262243416d852b0352235439c807b0c26066436e85a3068600c44f9857906321c2445b88b910ce1474244848f047627944f7862b02f900c6013834300f2168c36e8089054204bc0d181a7034a04c448682db0352235439c807b033200c42bb89e50c4e18b44f7817d04860c542aa403180f60a8403c8027025e04c401483430b461b7404481a3034e0694486852b0e72066438d911f0df900a60d281a903462354244848f13ca189c4f7402781121ce403c82a10352068c0cc81a5112e14ac16d803f0cba009c096857b11ca185c11e85a3018201e40d181a5054200fc32e8027025a185c11e85a3035223942bd86710112225c2958739033200a424488671132030a014c0790542009c09681a3034a01ec01f865d0c2e08f42d181a911ca15ec044889705b614ac39c8613151a00a4018862b02fa0c84030842c8063068c0d488e503322a5c24780b8805f047c262912f0f2d00a60d18a8b035223942958739005e023c5304027807e19741508079112e06a40d288d7011600c40148027144202bc2bb85750a8e288c48181cd144d02be03c82a1034606944f081a911ae225c03d803f0cba185c11e834f0b4a19c404482db0a561ce40cc80af018a226444d88670a3a12242478a23145a18ac313813e818b14ac061c69713f502be0d281a911ae0a8403c8897011600c4510802f13f2090c3028a2c8117068c0d282a100f600fc32e8617047a01e44f085a50352235c3388089112e0b6c29587390c26066405780c3145a022c1b7823b140218ac3148a230e060c42045c1a50332225c0d488d7034627842d280c3145a0d3c06a848901161b4451140c38486123c06a40af854200fc32e80790a8e151432f8d62807f069403c82a1007e04b444b83890bd603142bc85770aea15141888a270bda03a403d82a100f200fc09681a50352235c0578a2d091e090c044889705b614ac30980c302e204740d7879a81d3069451181a911ae00c401480271442240c1d686691a6d030e0d481a511ae123c12180c304b6220428c40c58352069403c82a1007e04b446b80af145a169404488970a561ce403d8613033205da057c1a500f20a8401f812d0b4a022444b852b0e7201ec0cc80f3015e27e406285db059606a40d288d7112e0b6c295811f0062181451040c580f20a8401f812d034a06a446b8089112e0b6c39c807b034612242418a23144a18ac5008639047608f41a780c5011502be03d82a100f204b407981a9034a235c2d28089112e0b6c29587390346066407484890906288c51286270622044c36b80ae822704b40d281a911ae066444b85a501e603a42448a230c4e0c44315813f005e08fc309808b0e1205cc4598927023903ce0d285790aee0c443138a2281d300bc11f80d581d2176c15f80c2811706a40d288d70c2606642e88489144618ac313813f0622147445c8708807f068c0d488e5054201ec0d2808b141a08ec11b817d14f218ac54684890c7600fa045c0790346)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fc411087891be1214617d855113ea176c423877904c20a4c7f58e8b08f213b450583d309ba37241ec80091325200617d9077112e12f44fa817d108e09a43bc8261037a0a4c0f28fe08d77196c400846d10a20f4c1eb86bb0d6e2aac0e8485188da282c02b8851097a22541498fc8912b11b44ae823890a30bec4fa85db108e42f43bc82610526361c00480130915200617d8551112a214406181e5113612f44008dec913705f413481bc90a3214417d89f50bb6211c3bc82610512266474081811d51225617d8551112a226c45089f5097a3f9445680531cb522b600686ac914303ac42088470ba61de413082930c2e0c847f2489b90a2226617d855113ea05f4420884704d21e943bc90d304c20a4c71580f5100d225617d8895052609843f890bf13ea12f47d0800f0d59225e7cf818120ed22567b881811fc9176e17d85510bb51f3650583f503de1f32237ce8f08de3f9a447cfa3018637ba07cc55105f627d4423877904c203e4881488d80123782441cfe71f46076c841488185f603d243dc5f9201521e62fc902e90ef17f47b5486f801e2752433c0210261215e2fc8f8a90ab17e42fe8fca90a7004c0984851897a408a427c6830c6120ee0cd819f01f520de7178f7721a63fda41acf7912ce3732419c28512ce37ba418cf8d01863782417c5f92089205e0078716900f003438b48058aa2129a400c0090be51fe62fd90548c2f185c78047d581f22862352c6a504c11f4e32a862e806307dc01847d18aa241ea3e6c1cf139201223e0c82f09511efe32a860c8d4b1a9437147b38bf640da16fc2df05811ec60048dbc863b13ac25e831d11bd04c6275829709160a943c987ef020604c448947a980321d8a355c6550d551a1e00784bd0d0e175a3cdc4bd20811e6681787978bf63f0a3cac569004d1e3e008862c8d7b007c35e47898012201a3c3c17102711e1621089428e7712f439d46ad803e1ab23c1c2fb0aa217ca3c0c2fb207d17ce009894709160a943d287ef0be51cee39d8aa28ecb11e427686550d6e19021d1c42107451d8e2a687618e2e0a9441688308a4f106c293436d897a0db23afc2130d92434a27ad0db09e91d6e30386be830312f40c0463b8c7612f44e98582830b0e042f58389061206123a5c54f1fdd1cfe37a86308e77153422a88f68e73075c6d647338bf6402a393c2fb0e4b244c00c893c8c9b2064416864c8e4717ec790472181ee04e238fc46f07ad1c2600c81710e12122a37cc01f05261be238cc55105f617be00c81710bde122a385c47910061aac30283d28e131e4c081470780321c1627582a48e070bec13047018bf640ba2b8c00d0ae118f631e860c8dfb20ac37dc55308151be617d89408de3007c1b346eb802a250a36ec47914151b662378a0a805b25340f281bd005a06ea07ac13901ea0982355c47904621912326c64d083e1aaa368c41f11411b3e17d8f8c8d97142c276431185520c42363d0c3074d1b1617882608d87006c38b46bd85262172359c00d1c391ac6064828a8d5b0a4c4a046ab88aa2002348c55315291a3e326909f12891a360b3828a8d17140427646878eb61de4150468590f626ca33bc41f06e519ce20c89b288ef11b41eb446988ee11a4156464f80321d5231dc3d9101918e623c8e848a3f147c130421986fe08620ecc1d9075518a62a786288c5b153c38b8629908e20b441946278a0e188623a83d681c7053c0714619897a176230bc2931fc5185601e83aa8c23107c1d142f585ea08822fbc019120517ce09c80f904c117be3ac81388bd30f6448545e3901a004c1fa8dca8bb705c488145d98e2e175e423881906d9174617d90268b9f137415245cd80321c5a2e5c4270b8d172627c83d48b8f08043f945af8a9e42822bac29b0ae916b620f85848b4b116422f8a668b4713a42f1459f89d21eba1e2c3c50f5d163685f82988b0f12f40a845858a9e1c942c1c4bd136915fe007800d1c3515ee10090968aef109c10080708aeb12f44e74571884e243a1e0c3c9078227522b7ce13001a3dfa2abc253015d1556022813d0095152e2748ec48a8f09bc14c45259f8e08047124523a196025228fc1390ed61fc228ec3f104c1146600e85178eaa0a62268c01d0ea913061498260894f13a4244c021054911ce17d8a6a88bf007438b44518dee25a221ec1ef085510ce4d0874e885b005c1ed895688570af40e843f183de25d21f2c77911550f8e01084e904850a4614883a887c312f409fc54f027d0f362a790a8874b0f2c38b881c807b00f4409437989d628621bbc29b094d0dd6069808486e70c6c41587f913650bd650581ef039e074406082f486df0c6c85f836d92a60ea21b5c50307a90da62fd8e9e86cf107c4a1435785ce14d42d34355883e240a1a6c14f026d0d060108754867f153c3a943238a9a2962190c6f70dc106d60da86250ea21efa18ed0b7095105161ed8144863324f412f41978866065a18ac1ef03a10c4e154892503a10c460f581d085ff069c0d280de85f3092406942f5879a184216bc4f707e60f52169c5f91d3d0b3e0d986210f81085610a820d05150b2e64085f918e50b1e3ad877904e90afe2a7880d09560f644e942a184de09d214fc54f08150a663e187f104eb09d40d94291902a42f44e7427583aa25d412e4273908e206425483bd07510996004871684b7) (ReplayFast.packedGroup 6 0xd64125828a8b0b0fd40fb886a8a7b1954319862f066e164c2f6452d8b1214bc2d982ac8a4f108420544e58a9a1b7a0bec17d1f81130625e886e892b17e47e0446f87de12543044429844a10a2148c4c108de0a44004800d052617f42fd80531afe39740fb865b0cc606f472d8e5f04d212f412e87e90e8a19fc34086c10dee023c72c44c1852211b4004800d00a6282c6bc446f8522003c00680c3053510765058db08537014c02c8e02852317f40618175003e0a4425e829b10010f8632d8f3a823b1cdc08e41738a7a05ca148c0c300b23cec2fd865b1e7905d602c8f32820304040ba825c8247058406f40f986520c1207ac3d90ce5031e2a085ee818703e4091800f00120c7406180c70246003c00680f901ea0a44004839f8bf2377a063c1230012003c07c831d073e030e091800f001a03e407a802109d2030c0f783150512031c2cf8f82818f20fc88781030202045c0228e13018e05c473e439f81f2048c006800f0522015c3318123001203d4274839f02e211cc6f0439f824600246c442918186014c709412381ea219c1f1839f205e0e7c07a83e10cba048c433802109d21c5c152881d0a8215441488df687c30e7c07a812310ce0084274871702a20a9440e84bd0a8237cc148c3db07c2240a091c39f01ea03e4075825903de073c18a835905860b94171860f07b20a4425b812287c310641d083ca873f03d4331865b0b0e0e7a1d0c455082d0e7e402904281f303d407c885482fb17e47e540f98cb603d407c85fd0012370407a80f90bfa0e7c0fb8663037a09a40be84bd1f9105f60be8fcc873f003c7b540f98cb603e20bac2690263045c07240f981ea0f8c07c8587205903e60a884bd09d2015c7e482930e123a7207ac0eb094603d407c8131001e00240ba82f307420f841cf43a19b7a30bc01641758262002400780f91baa030c7c0413181f203d407584a3026205d41d082f310a60f862758297047219746f043a182ea03e409882f510a60e7e6ee8687063b30640168db082eb03e409880f501d6128c0ba82f31bbe004c316902e85e7282c11083f503de16e430782358a6614420bac23501ea04c432e815b00ae05d438c9044846b04c407a82350b9a1e6c2eb4235826203e407a80eb04b208d418e80131bbe030c1798e830d0e3ada18ed04107c240ba179ca0b07ea07bc0e78315014a0d6451982c2846b03d4098815b00ae3adc6c884bd0bb105d675c87831b2104c60ba84eb052e1c2411c8131002608d432e9026846b375407c80c303de08d418e8f80846b200c754417581ea409207cc0f501f205d40078009046a0bcc2758297047217ec17bc65d1f990bce004800f001a0bca11ad02509d60a5c11c865d106505d607c80f502ea0bdc27582970e1208d41cf8fc3048618e40098a0b1b810e7e32e823509d60a5c384823908de282c09880131b9d0bde7e586ad05f6197482241cba132210a07cc0f501f212f40ba81cb001a003c00482f309d60a5c25488470ef2097413485fb1ed6259c6e042f39f16377c71f82bf87ea07dc0dd80750091072e0ba80f9097a03d415f81cb0f2e0bcc7f641cb839613ac14b870900ae08d474242f3803e04fc81741cb9f9612f400f81cb00a638fa0e5c8070bad05d607a90250bf63f0207cc0f5039603e40048175208217ec2968fea82eb00340ba85fb00a638ba11ac01f026103e6820823501f204c211ac4eb052e1c244298ddd0db23a7207cc01f01f23faa0e5c0f5210217ec7f2417580a6399207ac66301e903e600f85e281eb196c1cf80f90bb603d400481cb1062176c1cf80f500121a540ba880d07ea37720e5c00f01eb03d4406862907ea1c5c0098de081eb153c17d86290eee1de407a871681f30e7c2ed81cb046a0bcc32d80f885e7176c1cf82350a9e1a542c188410f8a05d42068455141622320bac583108e1de417d84c102e903e6821800d0a9e0bec07c83a1053e20a43ac87ef217a04e43ea826081f303e40be833f047209a420f8293106d08d631d865b0b0a410a0e5c2350cb6072a11ac00f0c75072e007841d097612e42c28d6f1ada3ff400f82930d5a1af4121875505ee0bcc13584dd09ca1f0c3e582211bea075c42181cb046a149c10245858a9e0bec35685f30a5b2a846e5441d8a9e12ac09f8841108e007c3d2877911023ff21cfc5db0d2a225430b81c10e42002444781750cb6408a0bac54f05f612f42c18585104e03e40be9103107a0e7c39b86750472066c0ba80ef0a5a17fc20e47218c2e153c390854f097a160c09f8841108e004c3d287791102223a30bc8510cb6185a419c8331f45185e0069023097a16b42c188470ef2185c130825d05f609a4441907f21a6397a30bc0eb0526185c7f388991ee121462a7865b10a212f42c1813f1082211c00f87a50ef222047f348958bb6153c0078895112e1c8632d8720912f06048134721a1060bec2f98ded03de0744144823904c21fc43b587210ea9225600788950cb6214244ac00f097a060409f801f1fcd214684186f91fc9176600985d88bb7198c2ed46bb84d2039a2edc5db2062196c813846d14161aec25e90428d77015c40088471d421aec6f0480188da257425446bb801217322edc6bb0cb6200442885db097a40b22edc2fb13ea176c423877904c20a244cc8e9690a30bec42884bd1fd60a4c11c826109ba)) (q (ReplayFast.packedGroup 6 0xad62f285eb00a20ad2157c3930712085c153c051054e17942f582af0cd20ad62b482b4854f17942f5856d054d10460f7804487fb0c143ca43f987120e4c25f41cb802a072a1f6c28505fd0d162f585f5073601f42278389070201642098345004d0d762f285eb0cd619b42b543358cd60c1218dca5712050a9e013838907020a9a16fc5f1034a17ac0d382ff01c20a1426d42c98a820bc401342b587120e04013805106090abe2f283890bd60e04335866d0ace009c153c05106150a8e182802684af134c26b82ac849f0a8c36641f18112074c1af828a833310840ec418b8a7624aa0c1c1e50379051e02880530ad9049e1ad81110321044e0898f530fa241d2089c0ff20fa154c7aa40ff8a9e15347ac40cb8a9e04d203fc4a10b0d01ae07f8c890242032c08984b7033e06740d0819b05120394134828504f632fc674825d0fe21d9c03f88c9054e310c005806d00d610640ff82011a1a0edc678839d084224bc67f849f00ae161c319407f8512049c68280cb022612dc07f8c8901ca09ec674826904ba1fc418d8285197e0a0c16e80e103320d6c0a3828b00fe33c400782cf03aa012c02283d90372095c1d38c430832109c3198d0c80ff038407983b707f20ff40cc8599055a062c4c2807f0669044e0f88d1901fe32241578113197e0b7c0938d05019603fc64481990242060c07280df0b2a135426c8cf1056a0aa415b824f0bfe0a2c0f3804b008a0f6424f886f055a13740c5810e849f03fc644828919d2044c090818301be032c07284d919e2093c3f8826102c6328417d865d1a41093e65f81271a0a07c468c82df1886002c18d90bf075212a41ec84dd09ce0f5467b4183851233a40938d0503e234640898cbf05be310c005826904ba1fc418d90bf095213742738cf707aa0b241ec83a919e1044e06582850196198408981f10eae06fc160835906ba0b7c0f880ff1912048431c8183049d0abe15882ae866b067c0d0819b1192014402780531942065467f85b70a9e234a16fc0cb01fe32240cf819d0332068415a82a9056e04840dc8045118e079c34642b583e23464157c5fb19a10a9e0cf819d033601cc486424f833e06840cd88c9008a09361ad82de83e3196c06541b981920fb4141828a831b006c3aa4147866a0a2c126818c823309344bf40cb9a26049c68280cb096e12f445e8cf0819703fc64481271a0a067c0ce819b02320ad468c81b90196051c0f8810b126a037448641f1833e06741108cf709ce247406e89c6837303fc644812101fe322408c82b51a32049c682819f033a06840cd8047118e232446785370216165426d88d10326139c67b40cb81fe322408c82b5055e0a9c68981271a0a06640a380e501be0fb42ca81b9051605b406582530cd6012c2f6853712560ab40c58672837306740cd81630cd6328469089f50aa205265448840828f03fc0908c888233344c07f8c89024e067c0d0819b19d2048408c826904de039406f8cbf0b2a052408788c9018214bc0dc867509b6051c02a807306721b4c09e80d108820eca0a4c0ff1912344c6748121023209a406f826f197e044c0cc835b049e01140f88148849f037c0cc81b90293052414541b9849e094c0dc43ed889a1ac208cc0ff19120a2467481271a0a048408c8cd104ba1fc485f84a9095613741f684111a310fb6087828919d209743f590cb033e06740d0819b07da231c04e8c690036024c04a822308aa0f5c67b845919fe01641b1864887db04ec65085510cc6348208cc0ff1912049c682828905620aa415e82b71a3233a4689812107da046426e841189ce088467b4119823212a21f6c199096e03940708331050e0a2c0f184c3031b093c02241198332211c3bc825d04de00b465f40ff824e341414480ff19e206740d08119031a00646348057009e015467f8c43194210842a7840b0eea01b20c6c8631075046607f8cf1001e003465f8c4312ce014413c8ca1018633a207fc0ff19ee0ffc08c910f107e273c25b83b481ff067c0cd83ed129e03fc3c8910f0f8a20fc25484b7076210641e984550822102467f41418bfa33da093c66d19d205040938cbf04de197c6894127824e259a0a4c335037d051e06f80e5033e06840cd88c9021e01cc06085ff067219d20a0c2890cda33a4093819d033609743f8876b0cd234840a38c890c2e05020a3c19f033a066c09080df125204ec0a0cca105f604ca093c66d19d2067c0ce819b05121a0436c814101ba24340a381490cd2245448f8d21024e1b6c4904141851219b467486810db219a40708d2106620384334816102ca067c0cd81410276063449689390cbe1b6c2f6893e8c2f067c0cd86168db309a40cf819b0242322430bc6170032015463446818cda33a46508269033a066c144825d0fe21dac09982fb0cd2348233ac19d033619cc06c89dd13e619d44f84673833e066c8838928882b042c48642e185c2105231cc05501be0cd42ff422f845e274210fc121043d185e12e86ed01f517fe06f80e50b2a05b229ac2b103a1105629a84148be717cc2ff854f0aa2419a2ffd06b0aa641922f9cf511e9a15347a545e38bc63c7c78b854d1e29178e7d885530aa23e922edc5db1fea3ca42a98fe88bb7176c2a8854d1e4d176e3a58f2c8bb3141415a81148b3f144c288853107a5164e2e080a30321161e12b80d08497) (ReplayFast.packedGroup 6 0xdda013c0850b2a100403080c51a9632e40138d73017a357c2a8813280c3021401380c5017a19d403085f91a9e031c38b88470b2a0de46a240c7810a13cc1574061818a0f42013c401018a29540138057018a021416580610bf219d405e85cd108e16546a284eb095212dc3a140618cea0b2c0b880850352009c02984010be2098c2f280c50a2a02f40d18d4b18b6031c2ca82070e1223a403180b100c22ab46178a7507f20bf43e484a08597100406282ca854f11642044027854e009c1c4838106690a9e2f282a701090a8e2368890818b0b7c1c483810546100404282631112031420242df8802179413185f10cda14444448084855f19d4010801318450a9e2f585950ad109ee2808888817b02f40c2c053054d02f604280bd030a002c00284f31821061605e8085187a001c2798c06817b311405e82fd010a165413d82af030909ee0028c25183a19d413185f10bca0e3c1c082c30a2230bc275829704f50abe02c82ae84f706a40d28a1b00be23e2042c27b00b209ec042838907020b7c18d83450cd219b41848027081e12cc1e7434586360b7c13185f10bca100428883d4863709ec042831b087e0d1416f805719e610641ec83f5042e240a18dc27b010a17d42f5853885bf09ec04285f50bd614e467c82df04f6021421f83450cea008467984190352069c18d42df84f6021421f834507260fb433a802119e609ec042843f068a1d543f8841908020b7c1ed8c2f1856304446f85a3183a19b461243ed84f6021421f834507260fb4200c6670cca06121f6c5f50be21004679838f0ca60b7c40783db14750e4e679865b05be0f6c1f64345810a33cc1a2800f001a002461e80b7180d0b7e33a802119e616dc042427b8bd617d404282a7089d085e2b386748267129c33a406980d2232a076c1a9034a069c164891100ca231a063c6750032122c3ac8132810b33cc076800f001a00240638085187a301c0db80b6810b06a40d28084818f03b400680c700a6104a063c0c70aca03b4006800f00a60b7c61e40ed8cea0e241c9848100ba17bc07681710852085c16f8669018d03b6063866901da016433a85ef0032120402e838f034a0e241c98381034e25ac358868d0a82009c13d86388d6319d426e84e908ee32aa346c38107120e3c1c982a512d517be07680590bde015c63145ef8902017406380ed00b219d40d281a700ae19a463a80c318de09ee07085f1071217ac0d384db04f617fa240cc4500a603b2185c79d079d03b61858675036e10a42f782c901da06940d38481121d0c66134831888531a3435842c9834a069c48c81a9034e258c03088cc826705c409982c908511a360d481a3034a1a344f2806111cd1a360d481a3034a01a403288d48bdf108468045d98842243a208c675003e334c33a8013183206a40d384108acf004c00c8c0a8827003c2ec40c7818e1a34063830b835206940428c44828f154c2f740c7828e0174063866d1a02348c683854d0acd031e02c8057194633cc00684130cea0e241c0830b18d6031c01346c58a9a1c12358c1a90346069453989d900c62382344c1a9034a23fc59280611479176617e8c3c8acf06940d38cf3188a3404210840b1046427417e80e10bb23302209c14705e219b42094429803205c44b84413804e17942f5856b060f01642b342ff88aa42a2101c4290e99051e344838907020c1c01385e5071e17ac209805900aa051c0db82ff050e3114101800d000a02dc60f468987120e0418380270bca17ac209805900aa051c0db8c450d12080e01385410cea33cc6808c6b084217341014689801a002c86a8cc48827104c344868d80a63112344c38907020c1c6758413004e150433a8cf31a46328c00682fb0bde015c635406780ce1d521d7c4b7075d1a0600590968ceb098c64544a18942338a25fca3500650d7651a803684c7068c0d3810d06ba009c25f826319d513ce1ff84f284c7098c17f4617800a0632212c0050e2d0d7630b842500b20d72339c8db11e601a448044258c2e17942f584250cd6159a2ecc4b70e9d109630b81a30bb210943fe8a5a8367003c0d94617897e33aa2dbc419120515962b28639004d12fe25f85b7034606940d3861701c102160db80848b6f12fc12c85b68c730e241c080590609185e257810e8b6f0e241c080270cd20c1a2cac1a5034e133c0704587886e0eca2b6c26f09df001c0eb909a828b12f40a244d5a15a001c49e41858cc60612261c2a50eaa15043f886c5004d12fe68381a5034e038417f84b704d2068c0d3810d021e0a2426e8688880b0fac1da41858bca06121fec1a9034a23c403488d8855f199c15741b7836e130c157c6650cc612fa0dbc1b7055e19a40db840500aa0ff2202c1b70cd60abe02a8412836f0abc17e81b687db17e4617420789d213bc6af41b7855e081c0db894c856b101415241b787020abc103838f0346069c0db82c30fba043c15781a5034e0fb407084b1071e17c4329838907260ad4047821c836f07440db82fe89870bf415744a1852634c2103c4a1040e19ac20944a1840e104c33483fc882717941c485eb0702104a103c2af05fa0e042508087007e17941c483930986014410e86650cd2081a261c4bf0cc6334c2fd8d1a897f17941c485eb07020c1c2b380268943015463543fd8bca0e242f5838107f9104e185856d004d))) (q (q (ReplayFast.packedGroup 6 0x12c0f780af8bfa3342051c21501f632240358121021a04841fa8a0b008e012c05181b703f207ec0578189031d085610a8cbf01f632240358d13097a088426e84a910de20f41ec87bd02420434023804b03aa07e450581b3014606dc1348123015d0abe0e88cd0842b03ec2c28c8881f706740cd80fb001a14a46218cff00a232842a780c3026a33a43d286611082160c68940fb842a32fc1578c1700260c7c009819f0342066c3a3910f006603ec0ea8289143e0744674829319a108d60cf819b004213a418f910f01f9085610a852d182d0856007819f0342066c009823519ee085466881d700661dbc3c9852f01f508d6009819f0342066c27483db01fa00d412a878c842b003c00980eb0946067c0d0819b042a03f43c68255006600d40ea83d903a20f4c1ea85b90c1e1ad411a42158026067c0d084dd09d60f5468c83d9042a00d4144876f0f2620ea296c00f055f067c0cd852d003e0c7c88782af0a5f228c1498d190cce33a2296c06b062a3342294c00d0a47014c62145218a1611da18ec009001e0c7228ac171153507ce0f981ba8a2717e481b4511a042407480f8f33204616b4807407783de01da287c0110162148c18f450d82de137408a45058796129420640ef86a603ba1b8c53b0ca5082611088bd06e2282c29785910b72082405e44f3897a003c260826f0752175c40a87790eba0974350867e82031e4c3f7810081a317f48104077839e0ffc3ec80490936027c03b80d08987108434244b388921f6217cc37b070e08ca123c88911220fac06340a5814a0be20fec24703fa0df411944a18842102216ec2dd05820dec1434491837a012c06d83b4891b04ec458448187660ed4248802688fb1664070446993a20adc1af810c88cf16f4053897a887f1f0c0d94429884e08040da44138c8a0d843204411870e0e34143440f82420384072816302760a1c16e810c8803109c100834887fb0ff4783850320f10ff628085051dfd0fe64c280e087e7001424540d1849203421b0c3610ca10fbe26483b687db18bc538863287a30bec26a43bf852a2172176d0bb14ba0bb443f888887271c343e9432d865a02321c7c521073a1b9a183c3fb07690536183814c871316441c0c49901790bbe29f82ef0ca50de67c09021040238da03cc6e900f10dde3f790bd05b2097c25586790dc1064e0c9810c86c71954320434592460b5c05e84fd0c410cd6004800d1ae90c6e2dd864086173bc4767826f1e150c2617d8de0860716f428642fd8b7a043428942df87e602f216ac46701790b2e1f780bc824f049c0ca425184a21912164c3f502090abe00f80fa855b095c787428ba09a108482c42639eb63d7c2a68f6684af381c1008f3880eb048410f80750089092e02b80531bf9085e15e850b042b0f5c1ea81d303a2181c31f86be8417048408741eb83ce07ac04642098922081e1fb83b2818f16e41d98491018d07c61d98443018d06e61fa8048836f11542e080a3092e164c1b1819512f60dfc1ad80d301a21da409084dd00ea01cc02980e108fa12dc01385030a16074c05b81dd036e06e479385fb1eb906e60dc8f2b0bf63d8a0dcc1b91e4a17ec7a741b98c2206e40eccfaf0bf63dd20dcc00f0d1e42442fd8ff0836f06dc4058798836f40dc2fd8fc48353215c7c041a780020efa0d2c4591109009e01382568347009c1254197804e14b20c9c02703e1063e01381b8805b009c0164185804e11a20bfc027032d057e01382148257009c0af411f804e0822078c027041503be013881a81db009c08f40c7804e0b52062c027031d02f601382ac811b009c1454085897a0762034c4bd0ea501962fe8f8080c706ec1d9862b0c1901866c98a0b1d59009e0c28027017a19d40d281a700aa031407084b70e2e211c03089cf00c201a405e802700aa031404285950e2e20b40318419054e31d2030c08d00ca01a40138055018a02f404285950eaa1fc40d381a501be09a40d180610a8205341788d450a9a353c12f83031a51023603480bd004e01540628717105a018c20c87ce80cb021403181a7034a01940704069817a009c02a80c500b202142ca8717108e069c0d280e100c60eb425b86750bca17d46a889cf0952350c26e830a80cb0eb41e9406380ca31ac0768065018a009c09480bd0cea098c2f885e5035206942fa8063189e2fe4034817f018e314c28784e9040e1c5c0db847d18a220743a0845914120f2c5968a43120a1234294812a80d302142ca80ed00c6313c032867504c617c42f281a30bea314c28784e9040e11f462884591565018e0768065004e016404282630be217942fa81b708fa10a4031808d00d2165428740698cea10a403480f10352069433940ed80ca031404281a9034e0ee40c98061042e03b46228541040e06dc21481a3034a009c0a680bd0cea340460c854d0162348c034830301e203bc2618cea81db02142ca8d0680d306a40d382c900d203b210bc06518d5031604286750352069c01080c480cb01540134063834a1a241fe806500c62812030c411017a1c5c0308217108e02140d281a70b2a351445380e0842f021426e8888840f016401340c58032085c0c98c7280c3009c02a8675034a069c06380c518e6351400c80e1096e0182062c0850352069c0c980c482671fc448940c78b2a0212062c2170e8612dc6838061817a) (ReplayFast.packedGroup 6 0xcb2040c08112b107ae0f581ce869f0f6422a83ce866b11c405e409b8032026a181c30305fb007c17e4303860639ac00a8d808607006c00c8302864f0fa42e441918d3606442e083d685d70bac4e5431b8636417c2a990568637153c2a8905c860b004428b43038022366217ec0190026361a0aec62905f60572178c5fb209d0866149821885c3080434042db8032217216ac419067d0ade2ac80bc855f142c225820b0242170409342ab9c0e38cc17d8e408553133c1da414387b6050a13fc00d085106861a781a084a7003c19a4235801e0ea2115c537071100ee01d8d048083010467b42258d0618ba10cc2971fb90856211854d215507ee2fe85fb204907e61008e9a834316c40c3419f8b720c6a0cec4f901790516137814483370dec10c402985b600a20cbc7290179064e1a982f90609063e27a871a805300a42958825023506262b080bc809b0ffc45e896703ee01320c2c55b099612d20abc717103a20b4282827282ab0ae4155808c81b710dc51c8586809b036c026414d883e01a20a5c4bd07821c5c1394149884202120a1c017126e00243b8406383ee0ffc031414188d6118c013848101da0eda023c121008d04ee003886080e31dcc84e80710756053c531406f8402108c037412f8b521cd445d410b890a15f41c741079f0a3e2425e8f7e81f7006c6c440dd882e065c1eb40d99b3600646c440d388c6224a053c32721da022405340cb89fa132405e40af883e267420540ab8dee1452053c2e5011902961f583f51ba5028e26683b4812b0f6c00480170796103426e8541075212dc25a406b82420432020c03b1a0a1994035403b812a33dc0208c89046a067c0208c890146066c04a8cf7004203f4887883f007633c40528cd10bf2273c68c84b700ee0edc3318c17083234840028907188610e467f4041812a33dc02080ae810706740cd80ca8083025401d8cf109460104053808319d2034c3b481210cce0bf44fe83b48107029c02080a304b2020c06987690242063c070810d066216f409d8ca1015633fc4c0805300ae0df41bf812f050d034e0208c1701f6034a041c041007633c407280e70242305c0698007000a32fc62183b7010606fa069c09519ee005c01d8cf1033e068418f8747129600d2053c09519ee0af4035c5f91a31010601d8cf1012a33dc26c8d13005a32fc020828900d60ac460b8ce9002e001c04cc26f10b90106053802d197e00ec67884d91a26134c051809519ee128c0ce819b01ba048406c8c17002e001c06989dd04de33a4133809905e2010465040d3833a06840838a1311b609bc04e8ce90a6a099c12981550bc2034a06ec0df0222043409d830308ce01ea053c03b19e2028c04a8cf7033e06740d0819b01b6037448e88c7121a16f4013849f092e245c1dd891a8147025467b84e71a3213a464480a30856075403d8223057a13740cf81a103361da408a8c17014e005c63480930ef6095401980fb800e00b465f40a5812a0502051c095015e33da04ac03b19e20fac01d8cf1076a029460b80951912253c05140cf88ea0b52051c4b70026067c0cd80a2814b00ec1048cf081471f0407e4095807633c4444803b19e20824051803b19e2025465080cf0a12067c0ce81a1091a04ec01380a5118d033e0cf81a1033623240288055019e02961f3849b0765025626e80a3033e06840cd80ab19fe025408581931192015c634807301f6310a051c0a3194204840528095982e025426e80ab19fe015c634852301f7305c01d8cf1033600143fb850e815706740cd854f02921eba04ac115012a310c0558c6901520f5a055c005033e06840cd80110a1e0c7c22a8747079e0f6401a4095833a06840cd804f00a631a467f801101290296090803b19e20b8444440958a9e04d43d190cb10420252051c03b19e222240908c17007633c40518ce9033a06840cd850b0212041c68c80a5052a277c471805100aa036406783e709360ec2052c19f03423344028805503a2310c63481d5000a004425f40a3807633c405181071111028e01d8cf10132036c20240998cd6348401d8cf10946066c090805900aa33fc2a6809901b2058c0b281430cc217b455f8ab7150619e4689409980a206740d0819b01ce23544f684d7019e052c2f0814c8077028c60b800901f632240cf81a102ae07e4668818919ee0f541eb83d908aa026401d876d044a1f140528c690e3e33fc11f8055194102960d0819b0022025204cc455182e067c0d0819b03aa07440e782a9056e088c0528245015631a4008803512de0262055c19d0342066c055822b030a23540b5808c83f3028c60b81f91a2607ec65f819f001200540d081d7097d07ee00a8009033e06844ad81d5097d07e60518c17002a00240cf81a1097a07e467b83db133600d20fcc0a3182e078e0048618836f20641b6415781f632240c48cf70a1634642fd80fb1912028c0c48cf702ae3342052c4970149064e0cf819d03360b8420a41578a1213ec47d892303d208bc05e808d02d61c2c0cf819d0342066c06988c702ae23520c4c0a3182e00240cf81a1002e0f6c51a8034814703ec644806b014633dc0c484b7097a344c057818f82420394141827f0325062607d8c8900d61da426e80a319ee12a441e909d031232fc0c785fd055d063e0f180ae8313003c07d8c890242028c67b83a907b2)) (q (ReplayFast.packedGroup 6 0xd361ed823482b70bbc0ad80e483cb079450f434987d60aa2157c4b704b7150419a40a98a16112c15780a90415079e05e80cf04b5032606481e700890cd628184b483431dfc0d043338bfa3cca093ce7308b23cd2087c127021d0cae001909704d201c20fcc5bf03f10c9680387811e710c4e22c83a485d3106425b840b0c46077a173c8891122137422a888485bf153418e841f120e102c26e88230bd20f52165c21306190ab628581148557105c232833484a31bd4317424b85f6097a062c4930189092626783b68313072c24c83ad07d2062425a415982d6133c2c585b502b1072e2c58591096902e605c8637066606fa0ced0010ba23cca0b5c4cf0969056e174887e81bb141c0ce40ab869a039a051c3eb0145029e416881908120eec1d340a5800e072a01ec05708da029c030815b07a614841eb805307b2016405584dd05be1814505817f05460294129803d01ba154450c82a5107a42740b9816b1af200446fc41739d3600446ed416b884e05ca06ecde11f1a390475085cb207d00f6236815b00a60b7c1e985210156181405383d70a1212740bf8059055a282c02b806100fe13ec05e80dd0c020a8c05282530436192c1ec840302d6092c78c803d0491092e1258e0f0bf63812125c03d1cea369c79580b103ae23b20b5c4a3045e07440e78195056205ac33787110d2609a47038f0f08023ce2052cf3114160f5c26e83d320361544749824b002202920adc05300b2094403080a708da015c23b84dd07a60f640ad82ab082e106416582e700323a8473986c714310b9e23680a700c2094423b84dd07a60f640ad80570556105c20c8903059700347038e4101862864719883d0cc242744248e3c85570f4c1ec84dd094615042d9856b0b3e163c2c482ab054a003c0068e071c26030c07382791c650aae00080191326196c74e415b88da029c03084a304a211dc1e983d909ba3aec7008eef0aa22864006815b107a3bac84e83a70832105c2d9865b0b3d09461518ee100ae3a4c00c8061014e406c02c8f310aa211b4505805308ee1374125cdd31c6a0014152422b8bf63bea10ec5fb1bd507e635c89ba82ef17ec753406185be018423683d300a605dc302817f8376262410e417788ee11b432086b7015500f6213803c81c3003c359406181c20184236805300ae0b7c50581f92066109c71d416da0721bdc81a40b38bf63aca01ec03d074d02ae053846d0c8a1904128836080c3018423683d707a613dc16582b680c305dc236805900ae105c029841907a60f640308e071ce600342fb406180ae029c236805902ee05b4336865f03c212d434d8053082e106427b84fd02fe0f4c1ec82cb017a165c05585990ae619941dc80b3001a0e9c2fb89031032004c3bc806105f6244c74f406187720182059c053016a0aac720812d00a6100c059824b0dee37fa059c17113c22a6c5478a95064a02cc36b85a10f5a2a7486c836108ba1914241807f11c902ae05a822b055639146fd8e470156392a115c00d0bee3a420bbc16d08da078402c80a700a60f5c1e984fd09ee0f6416582b7017a105c336859908323aec0bb83a710321de476f8eef05f61aec12f4177801a3802070c0e102ee05b4151846d04560f4c165c5e1014e11b424e86450c820f5c2808360845708ac23681e100b23af40538efd00ae12d420b866d0cbe13f427b869b016a03b40bf8ef9017a3bdc37b85990b2e04b654d8a31025a2ec215bc55f056d08ae236855f0ab202f427b83d681c30b7c070417f887610c405e416d88da0f4c23b84fd095e08ac20b40e182ee0a8c053846d01c2105c029855f0ab20f4c23b85310a0205b424e841281c311dc23683d309fa13dc0bf846d093208ac229859901c103b680d8a6d1e61038607580e101ce282c07641778546404a0b6c0bd08a616cc20b416b845a0c4c04640a788da029c20b85630aba0f4c23b85310595056e0068992825704ac00580051b6904ae70b80071af9029e02980a68213003c0048dba81db0b9c0bb40a7814e056c0b5846d00b211dc1e7835708fa0fe2053c15b083205ac236805900ae0f4c1eb850909f60e04029812b079e03b421d85990b2e038432e810902da1bcc32480a70cd6064a0b6c0e105ce0f4c1eb83d903c21cac0b68281043a07cc046416d89ba09a40b690151efe38d474985c71ba505b60fc816d020e39f47c38db11c2600442b8416d84a60d240b6886f120612f40088ddc84e3004413841f99bb240cc74c8e3b0b8e3e120cbc1d7036505ce12983a682db37e40fc8e7c82d711b40b683e501ca039c0b9832b067205ac1f383d3025612640cb86f287030f4c1eb850907010f9e2368173082e158c1e980bd093a1bbc32043cf87a60eb41e7416d82da0f9602980dc879f0f4c4bc822b0b2213f432e84da81bb11b415182df124603742c8845282db11b402c80e700a605b45408599082d0b7e236839506c6195412883cf06c21b94317843108760b7c1e943cf88da0d8c35b847684a311b40cf83d6843b1384128821c87970fac3ff40c181820b8c1b883d48753107c312438f87ca09821c4c65305de14cc088429b9f223c547d280c31d95092614d8e1a827b006404fc4bd09d622ba025c04b008a027c124813c867b16744de83d685a30be4270424f8cfe0cf4168824e86ff055c1ce827286f7153c3dd432d86a6) (q (ReplayFast.packedGroup 6 0x404c104901e887717f421d42d58fb20b5445e443b887619ac04c843f08ba001c0078aa11ba510fe003800f201e1974331843f096e22f46ea443f8a9e12ac85b845288770264003800f010a40746eb8209202102662fe80988873153c2d24099813210e474c40998872006c335865d0cc6401481b8099206910e621d8439010a3a5c74a845d0cba3a4c74d85ad1d3910ee21c808508763a54335865d0cc6117421f8015101a0f641fa8d8d1b1636442798d8e887f153c0e08717105a102c206841908aa0c341a38399007d10e621c8085087e111c231446584de0ba46e94463848e021400d848b217a000c84e9011089f19741b6902c887f006c21f901d027f04fc25b83b70832081221fd01d00361c5c41690210b5e403a21cc43f010a10e4331865d0cd6111c00d87550fe2400c817823d205910e600d875508c611242278439076d118e00d848b217a40748078583082d11761f5880c8877198c21d42d5896e0b52229d001204608f4812444f8fe2198c83c866b20a608f432e9076888f006c316443f810a04a402d443b8bf63ac21f3c71707cd10e625b813e80c30184218c5fd203d026614a8098885312f43c544178cba408a042c5fd010910567cd800d1c41021604283e88803384c0028db087d300f47c040ab896e129405543e18bf2413a1e7c5fb1c7d0cce80c823d202d02162fe8084864f17ec80c4085807a021207dc01501f502160298085001638da156c26f05d102160298663010a0de402b865d0cd6408c8008e9504de006c84b408580ae19ac32e82ad0666106421b900f0ff2408c25e832701090cce32a83ed068d0c9e3bc86c3047a3aaa17ac5fb21010ace007800b1c690ab63348127807a407a042c8190e9d01f6274854d0911008679a82f51e1e0ab403e8021010a3aec79f83271e66049c797833309d2263c0d288471ce61de44cc828910e20f82093cf35010a008403e8f0f05ea0ab475d83271e663cfc15986651e6e13a44cc812711090c9e79f8327079e153431383cb127602f473980190ec2002c0038e071b46111c0138808879f09ec79b42f58cc601f2156c08500fa19940108f351e1e3cdc3318f3f0a9a0bd415680771b450ab61568f33000e005c85442f5855a3ccc53b8126855b01ec15e844b055a17044c142db89ce0a920b4c65505d903fe224830c80fb3cf41e7824700433cc4787800f01fe05a403e808505b6003c53b823107d2227401082f485b7100416d83e8880310ac0f783e9002e00746c143e98e2e09cc25e83e0870300741bac54d2151029e20f80a681ff02140b4807d07023c3c79a837501fe199c7a1819d082a196c7ab43758cce196c1ba43e7905a149a1c0c66300fb01f42fc8f3c86e700740ab407d9e1e3ccc03e8f30860b00443b040ef84de001c182407d82d20e04042807d05be03bc79f42df83de22741fa863d141503be79a82df1e7101f679e8f35070203bc0b4800f010a1aac03e8f3f0a9a39cc3838eba80fb3cd4251800f11f6195449181e9045e19bc046870f0c5e18c420c81ff00fa0dcc22787c30bba06c432881d506c61efc22a83d90986381a131c27704cd03be0b48381001e3cd40778f690cc21cec7b240ef9e6a02140b483810cc2128c00786ab01de0bcc131873b1d8636b4009809e84c7128c1318e770e0e3b02077c8fb05621f8c0e880890caa08bc077808c87cb15341c2c4eb00260a921c0c169010a19ac79786870cba3cea1bacf2f0d0e3cea0b4c1691e6d0bd600b8d9482d319940b442db8042007473442af84de14620b4c169079e3cf20b4c1691e6d09fe067838082d33cf40b48f30836b004426a4169810a0e1478782af1e6a197c17a866d1e5e248c0f48345001e3cfc79c8f3b0dee107c137827f036a381c0ff839102d2140c02781cb06e90b0614b82da855f3c3c00780850cbe19b41604235846a0abc20642c19e763cbc13782c10d56368c1a28e7300220eb442f8eba87a70ac418a43cf8bf23cca1d6c1e90caa23ec1178503011a072c389862e833f19540cf4085810a3c82174c01509dd02162fe80851e6507e645e82e90fb102160fc808507a63cd433182e71e7d0cce3328f3683930ffc43540859e620f4c1d681f90cce3c3c79a865b079e0ccc00783e70a9a0fa40e4808507c90f3e20083cf0a9a17f47a1819d1eae105613784bd2181100600783e70a9a0fa43b28f3b097a26940ef8455108e282c181871687d3003c225810508aa0f64365840d104620b484e89af0d8639da0dcc1d703710f9e0078f471ece09bc35e8ec30a16088439c81b887cb0c947a286ad1d7d021620f808487a73cdc33281f8879f17f47ac43ad8cc607e20e4c00f1ec21bc476041c5838a0724167438d801e426c0e1885c870b19a479b4313803a0c4a0acc2490a0605640f0436f8c9618221adc395137a07721abc1d503fe03d63df80f506190cc620f82a6865b1b0423041f98e463cf2088c1dd03f20e52086c10d136e044216ec0f10d9206fa05fc28521aa136405f423b8222075411d40ad8caa02b2160c1ef07ea1efa077c27704ce03bc1968630857f42940ff830c837312f4007826f06de10fa0c5c7bf0316023a050c72d03b9027609084d9076e1f5c0728331114901fe0fb8a0b057e25540dc80a100fd01ce1c2877c808b082c090876906b6011416e82c1013a037c1c680730aa9) (ReplayFast.packedGroup 6 0x6c444885d0e2e0c2c137882d103208d4838429d8cca079e176825b14160b5c23a81e705ea0a4c14e900a85eb0bb412d82fd0442137400f900b0916132c08042ed84b617ec80582f51f15032e17684051112195c065434f8dee0ea217ec5fb04b507ae046822d03d506562e0822f032901d603a81ba846b140c1ea81e107b2115411a425b84b600b417e415b89ee13f4258815b08de02f2181c82d103210241a783a685fb19a433682fd0606091c7e742fd85fa19b412d830300fe3a1c6e18fd71daa00440f081850e2e1154791882d06a10bf612d807f05fa0d9c33683031fa60c0c12d86550cbe0e0c3af8e268707096c03f82fd0f090c0e12d802d0cd2096c1c1830300fe091c43e8e8886070c0c1c18717105a0f021f7c64b08fd0f061e0836b03c206141f584551e4a0d447ef43c1848e3b5a1d6c41f113d0e0e12d8383075a004474243ad80fe37021c1c717105a0c0c1c18fcd1da63c840f0845506a10e0e76981e100a211542508e2486070c0c1a48fbe86070c0c20f825b00fe0bf44a143039f8e096c03f866501d60c0c7428dc11f960a5c42e826921a6389421087f303fe06fa12dc66904b505962f38164868b00342bb432580020f02159c2b30add032e26380ca8173165c05c4253886a0fba095c2530255008e0d5802280e3003403842bf85f61edc1a8425b8692096a13dc27b01460bb212dc66d057e3a141a2850307ae1154110865f0cda0afc1c18fcf1b860044854832504b50e0e1a2850307ae1154110865f0cda0afc201818500420e0c7ef8f7b1ffa373c368826f002208f47fd43838aa60bec1a890a9105200443f78daf215a372a1a2c66d057e3a14332866d057e0d147698fcb1ed6006414b885d04de197c7e443458cda0afc7de43258006427425b890f128a106422e42bf848e100c232802108ca0afc28183d708aa08841a2822f0c420eb40ca90c90512132c19a8541081a20b419283831d250c9620688290fde1b441928261200d0e0e4348dd2857f119416b84890cca197c1c182bf1d3e3a447368e9d052e09bc42e801305be362215fc2df090a11f4230808f07b2075424180190bee1d5420c87c3057d12267be86cf1f1a39f40a38ec4890b11f42428de1201a03bc8214485890617340a3864d0649119616b818508c9120e76f8d9b01de3baa23ecfff1ba603bc80b41898a060624124446585be0d1449185dd02ca02f21c1c653125625f20b2c165070506160f0850305ae0614067445d8a7a3f4a227c5fb1de10ff62a78020824b17ec6ef4023824a015401143578bf237920ebc90f097a105a011c1d700460494334800b06ae091c2fe804f1cad0d5e005800f009e39420ebc6690bfa049401181d70796407a0ebc5fd03ad08f638b8819212e0d5c84d41d78cd2075c1fe823d0046404c09280231bb200543ff83d90e2e0294481864d03fe1064210830d009e398a1fec1250dba075e01181d6847b02140118669205106e627683fd1e061b2c8434023810a00840928023037208f42fe8247000e002c16a804f1afd08f60118125009e0aca0dcc0230016003c04281250bfa11f2011c023010a00840dc84650cba17f411e42f5a0820ab46ef423d847a005422e423d84861d5426e87f11112113c34a823d05e9117616a845d1ba911960dc85fd024a02141e5901c837317f40dc425184de07120dcc1b90046021401081250cba094480790170dba1192128c54f04a213b436e87ff09ba0f6412184c10901094625190230a2209bc25e89c50caa211420c8250890300546ee41b98bfa008c04281250902404480e865d0371120636e901c837340b40dc8dd688fb11f40278e5488fb091c0278e4e80470494011800b0cd611f2229c3e31dc1008e0428021024a114c33580230a9e197480489c5084211f60278e3288db199c193445385b6400a195c201084e0caa0dbc01507e6201c85e81b685b7199c38040238a9e3ffc236900100460b6c229446d841222446e8845508d911de0278e3e88db005485441258bfa11b409280070bf611dc1238dd488ef0824227446d824a021404c802108d7014415941258bfa0494235843f0bf611b410486631b2219741568eb688db198c755446b8bfa049421f85fb089e0824331846a8387070c84d446b8036377c32e856d2081113e331902485d3205c2eb4125824a10fc0428099004217f40288e95089e09bc174444f8cba3a72174c2e9008e1af473642e985d23622092c125010a0264199c0510041075e334901e808f282c1fa80470aae21aa092c1251c6a075c3348e3a83af006c0eb85fd1c6d075e38b8819108e19741b68e3c824b10fc0c687f1024a19743318332824b0214227801b00061dcc12a8421121e12dc2fe812503ae02c4277803300da09a408b80e2824b10844878669024a376425e83bf8cba3772092c085013200842108669087e0cac0928943203d049648784b70e2e20644d983d9105a122c25e8125052620e40804125877e426c13480e701ca059409081251dc6033c50543bf83aa06b443583bf1dda2904775444fa02219a4814801b089e17f480e444f8e2e2064423844e88cf014472944638bfa4002229c663201510fe331843e888f1c54317443f8cd61cca17fc2ff141510ee2fd8d9088230e1c20885fe8417140c10540998cd210ec04c80071bb217f404c843b001e))))) (q (q (q (ReplayFast.packedGroup 6 0x11427684fd0ffe0f6436e83cb08f207340f081331dba3fb47ee8dcd002600243348717043a20643538ff8826707840998ed2843b0e541b083628267078402286dd07963efc6e086691f9a04cc02a8f2082670bec0994219808a002402781c6841700340cc41e18e160112099c7890265076e1f6869d0c61073602b80448397410c4388f8c830b1084851852680f30bac2d34045807a011403c86650e010116022802d030901161238044832b014c159418580f23f0a022c66d00f20114087c03d2005011603c803d1d2e00f403c81db008a3b2c0c28079007a19947d4821d007a01e43348fab00420bec2818621021e07840e5819521920a2413087f10eaa00440908db8808b011403c81db030a00f4772404583b600f403c80210432096c17d820b04f6197c33280451fda422c00d81cc808b199413e8feb215a1fc409d80451b9109f600d893d216109ee76c801b0eaa1fc4856865f1e09082e0ed803d00f23b940f0865f032a40b4077820b1bad096e03c803d0cd240c210cc03d00f2003c0038ef31bd202a40f08045032a082a0edc07903b600f47c141db83b6006401e807904320a4c13d825b10b909ee0288236843301e410c8079007a3f0c00c803d0eaa1f0c3f8827504b709bc32f902c83b701e401e81db1f05072e01e81cb1f2d076e01e802100f2096c0ed86f9049b003c80841db8046006401e8079049a1d543f881db04f5096e01e802104fa01e433282fb003208643aa825b1329086601e8219001e001c16f8de884fb01e4126866504b600643aa87f1007a21c4334827b8cbe423212dc03d052e40ba126c03d001e19a4833424186e2182a11bc57f1c9e002c7cb421d8bf63dca10ccf73001e3f62108c0070439079e2fd819680f319b403c41598432079a051cf6f001638a203cc6690cca028c108840302b201fc108802d046e0c9c03c82370012049211bc0791b8200247df4211846e0842022c503008908de05185030441011610587690cbe093402242118146100c0ac80790197032c0bbcdd3000e3dfa065c00f001236c2060c8750195028e12380c100fe03040518079005a08440bb8009087508466c380091d1103060608209014601e41208211046e003c0bb424185be0302108ce7b001e3a22060c0a300f20d240608d85001e3632060c007001239fa051c0a300fe030403c8211048e17ec11acefb0012367a108c0c1014600b476940c1814601fc06080790422379c004834920a108461238211018201e42fd822ba09e00246f24219801200346bd42118182028c10c824700f2100c115831d00a23d040c881710aa60e4405a80ed04222a52115cdc300123f3a10cc079005a370c0028e2683cf378c0028e428183028c03f80c100f2091c0928009064d071e6bc800d1ba5030612380c0838736840028e048183028c060807f00f2070c0168fde8387002418e8dce8183028c03f80a300f203040e18deb063a37320e1c079080600140048e53072201440c88f4f042202d407681710d21030614b81650182070c0e380511b49071e03c831d00a236820e1c079038600b46e241c3801a0c746bb40c180f200240608051005a3c92060c079001200140168e28814701e406080a30386001c0f385fb038d079e007822a8147028c76241c78412367a051c0a3000e003c76b82df1b39065e3d88f9a819725247b740c18182028e05180ca818301e4060819705e23dfc1498403203611ac0e34197818201e40078196838f00840b2c17102b70bec0ad40c180f203040b28fcf1f1e001c16f8de282cb003c0048f6d05be36ca060c165038e197c80c8079018201440f340c1852e01e40008403004202d40c880ed02e2244c54287eb067a03048878a9d15321a6408141e785be04aa0e3c07908060b1410c8f6f001638a40288021016a064407681c682cb059403c41cb85be0c720e3c17115090596007840305663e347c58051052e00840b886cf02b7154c28f40798cca096c1b486690cda199432f815b04b605940e58079038d072e12d815b02ca096c00d8717105a100c2fd81c703c211540ac90a9081241cc83785530846119c7a741c78bf6032c77d416582ca01e42fd8eec82cb006c38b882d0eaa21cc2fd8165083e1024181845509fa140c7868f0b07de104a0adc66502b504660de8119037d056e12d815b038e028c19341c78bf6032c80c415b8cca096c0ad8732831309f40de415b84b6056c2fd86ad05f641120b2c5fb2079056e12d80eb0d7a09a42fd825b00361c5c79e818912ce014432f8e3f08420c0c0b2815a831319a43368188838717ec76741978bf63e2a0c4c65f0cca065c0c4807983c209142818655019e072c186853d0c5e0cdc03c83348313079c12d81890bf639c20c4c19703ce096c00d85fb0caa09ec767830b047a3bea0acc36b031205620cbc665032e0a7412d844f0a060dac0f0888907b211542fd9061075a413a0cbc665053a096c11a82950386065c74141c384b608d414a829d05ae096c11a828903860784864845502de006c0e382408387096c00d8235052a0a7418581c2846b0a7411a825b046e096c2fd81979ce23adc75a850306d609bc110888907b2364475386a70676065a11ac25b053a08d42fd82d79d9e3ecc281836b03c222241ec8455075a3e6a11ac25b0bf6096c00d829d046a140c185885c846b) (ReplayFast.packedGroup 6 0x3b1213fc00b07c509f6273823884e317e4776425b8bf2421a120c2410c19094e0848fa4847700543b040a580220292108c443040d080e1ed827082d73eac7da87b91c4504b600290a8812b207441688190129047615e823b08550356144850c814b00141014079899e094c02c8077014a0354862807907f1029615480d507ee094c05e82b709fe05aa041c717108e20b41f588891122137422a84a9081212dc20c83b0804b091c04181090bf604740078025002a1d8c2fd8015001e008c052894303fe106420f830d212900962018259004a377a08ec0830bf6008c084840304b200941088deb20e6030600a8762810704742018259004a020c060812d0212100c12c80251b82096c0278fcd003e389212dce8504fa0c1412d84210a9a38c212dc40300260c1402885da825b04742018259004a020c060812d1f96042432e87ff07b213cc7e44173897a0e8a096ce85025a0424201801104fa0c1438b84210a9e211c40c802106da014432e8e2e825b100c12c80251b8104767df808384fe042412d870b01060474007812d0a9a007c1828df8825b390414e8ea0823b1c2c041805d0e1607a40848687001e100c12c802500260a5c14a854d060a014401080b50116030c314880d05f61d84736877707b204dc47d822f027202bc0a7811d011a05bc0b9870f02590a5620182951d41020e084840304b200940418de1003e35e2041c109080609640128de11b12020c199427f8212096c343865d0e1609fc14d82c59c7a3a7414ec42104f90a6e32e827f0e160a5e0848687001e100c74e829580a20ff4182427f82121a1c2018259004a377213ec00f12d9096e084840304b2009412d8dd3000e1c2c80d8e9304f71534182425b84b608d4077870b1d25096e2018259004a374a11ac65d202d04260098f85002604247e28013080609640128dd900260ab42fd822b82ca40d2110c27f061904260e082470211060607790348213100c12c810882cb196c81b4097880e025a084c013015206040b28fc50442004c6ec81090022076600989430842014471d418181520594009810900423f146ec81811c760764110c70b1d310766210896c8303004c7c2805d0302013c74c4181802604ec00880ef10d222a43a690350c9a1e9432e90390aa60bec370811d026d05960099012815302a4801813180fe02a409881650442282c26e8455110a3df4011900c82cb004c802413181520b7c7de40a980fe024610480251f0600940488f35015204c40b2800f00aa3a5c00d8717108e20642fd902f06da05e632d902c82cb00948084131802640a2054c0251f8600940488f3500a21f32012c20900fe0092023c00d07cd0096054813103020094023805100aa0594750801f1bf10596159801b0916000c85e909d0bf6250c1b684211c7a038632d8e3e815301fc00981310302014407080471c760fd4505842108aa10242fd87c5206e1b7408280a90e99009603f8047026202440bc802500461b7473e40258036014401180250566384c20e87170842115442c413180fe04c40c080470026014402a901320360acc749854d0036173c1104131808e008c03f8f7e808f059416f8047026201440ec82191c4908763318fcc8433198c00f8fcc82630244790404782ca0b7c0c081d900a201547428fcb1c4a108403f80471ed604c476941d980263f120c0c09102f301fc010416585be3efa00fc54d0842007c4a889068263003c275829705820064219886504d212dc09840a99d3200647734091841202a404890028167213412f40a9812202a405981650bf605e403f80910252004c164829a82f301fc7d44165815202440b240b38152024416f80b2815302440548179004607648188181205a07862fd865b205d0766048901082f3024416f8fc282cb01fc7cb40b380fe3dca054c2090026024482b906505be3fa4054807f1f4902a6009800f004642242fd90870df20b2478140918412024204cc00d1371024636e807f0026026405480b306360b7c55080131f263f44751800f02c9020e00782fb0186153c1dc880d0c520f643bb87790e2e020c09c809104c102ce054809905be02ca08ac5fb1f7502ce55080b300263e12059c00f016604542a982fb02f2112c082850b08aa0f64368840d030a20a43ac87ef05b204dc856811d0dc105e617d800f002605e474686ad1cdd05e62a9800f0026051c76d816580360bfa08ac013207102ce009811502ca02cc746416585f6154c00780131416115420690a91052006c3f782d90d4a3fca08ac0131fea17ec8494091851205bc0078179012222144d2889f09ba1aa425d84b90836045464b818e8153026416f8aa10252004c8358ea520963f6c2fd9069029202a477a41498526059204cc6631542004c04c82df03b10266009809905be3f12064c00d0291011623480c90119004e009850309da01120e6c00f001a3842009c0450d1619b400941b98d2e1b8a099c03d2021007e0068184802701140f081cd002604cc7788fd520b6007c334847909da0f2c36e84fd209e08ac10e836720c104ce0f080130bf63ef2009c1cd008a128c1dc84790ffe13b41e586dd07b213f40098133043206e477d82351b3e0054334821d06aa3c2210cc1330026011427684fd0ffe0f6436e83cb08f2073400f8669043a40bc80c903d04320d52099c5fb0027)) (q (ReplayFast.packedGroup 6 0x58600c864f0e321c5c3e187f10042211c13a816114ca077a025c053009502ae3a687a50aa2054c05582a481c737540da90228097038c11e889d062a0d640f7865b00960bac09082c2847b0244071807704620c5414481ef2046403c13787e5058e07fc1bc881901e9038e0488e3701c602446ea901f01de085e32f902281c702440f581871baa0044071900f0b9640840779023047a09a40d6806d02a605d20d6c65503aa06b404787f308320892071c0ef2046038c21b865507260fb432182250c120e541fd80c481c740842e384190fe901b625b801100061dcc18f8747016204e4019839d022e038c03641eb8122037c813409181223a44048801303d600f40548dd120064014003827a83d7024406f900c827719541f6409181be024401e813b03d61a1c74b827d1d3907ae09d8ea11d260b9c74b413b802607aa06cd0bd01a9024606f803d0486003c04880d902120094077865b04f6410a06cc01301ee40c409d80d91c7104ee008800f00a2008406188690276122c77288470fe21d6406a40d98022003c058813b0e2e1d3400187c30fe2175c3a4825504ea09a401a40d585f6154450c80d504c1024600780910506375c08480250a9a085c06c8760850702446f04243807a0244123801301be090c6e98007203609ec808413980220a0a06ac0d502710a5e25584d70a820aaa0c5c1ef03160c5214ac7552136222c0ea867d0d82023a141c0b106b908c6007800b1c9907ae0848eae81bf037c80080df048e3a4401e865d015237440088f7d1ffe003c00990050c3240220b1c41907d9037e06f8f811cfa004c7c281631efe0fa40488db1063a004438b884710320db432e8f8882c7037c1238f8081bf037c1238163082e37540778e9482c701dc06fc66901be058c11881b305060144029802103d63a4c6e981770f1e40420f5c05300a2008434380c303d50a0e71a86870cba38f2118c0f700a638ea0b1c0df201e3a5471b81630cd2407c0eb8ee3018608c20ebc053203a04840eb9023008a08d6141844c83af075c2c1823180a23cca0ebc26f001e1632022c1210622011206fc66901be075c1188e931ba603bc11a4231807a03dc343865d046109f632d80248463017481682c51bb907ae32e902d1dd6085c01241d781be06ce01e80a881bf3a5406f81639baa1974077902281bf19a480f900f01be016479980c31dc6105c090800b00ba19c413784110aaa07540d982cf0f860a2485f89970ed1037e74a800b203a108406f8ee30032075a06fd01d0842002c02e8121045e0c440f583870aaa075421490230506037c0728163096e0dec0104035896e039c072814f022e01b41ce80348363002c19541a980ce19a40d480670026400443d81a980ce004c14a9027100607544cc8231035209f4201835b113a40846ea8007009e0de471b80550362108c01086fd0f850a5640181d513320a2411881a904fa100c1ad80550042013c41782fb04c21fa42fc87bd207a1f7c71f41a980ce004c0d4427f90f2407213ec057205e17e403380132039019e385806684874194084904a830f002c0038d7e80cf019c335818700ce407c3318512830f061c03390010473198c43d418780ce061c4cc88030512075432e8f81204609bc167800b052d08de2fc908a830f061c02b80670cc608c402a802110f22274114c5f91bbe06be0038017048606861e183cc813b001c04e418780ce056e2fc86631f15044e22487f480cf1c2c03340f7a00a0424814406781ee015403380570042044c3338513203d044e04580b5009e26641448231010e070481c9005203e38ec81482fb02b6002c2a98261167e1fc43f6834b0682174c11486e303421f9a07bcf8500cf1c2c033805500ae03dc333899900420ac4089804f030e409c771901d204a0adc71b4187801e061c2a884a704e1061e007903107c63bba089c0210bc63e04027839b022617e4767841507c5044e11b84a71d9503de02a805700ce266414480f702260674027901d200238dc13087b50a4d03de03381af00ae01540108999051203dc0c38a770aa2003c2538edf05f609843f882951dc9061e00781870bf20a543f887032015061e801827d205d03de03381af00ae0154010882f14ee40c407b80c31ddd03de00783e31dbd027600b875480cf1c2c033805500ae0274010899901ee17cc8078667009e0ac40c382390016114a11cc5f91ca5061e11b84a71de503de4cc82b10cce013c07b8551030e40947718e3700160e140e5c0771ba9061e0c385f908ee09fc77641878aa217e473081871e0d03de07b9026830f002c25340f785ae17e4733827f1e19027603386670351019e385809d00aa0b2402b808b010e070405a804f046226644018021051207540339001200638cc00583e31dbe01ec43d40678aa20bec13082390a3e2cfc3f887e90b560d2c114876b217e1ef43f3813713ea1dfc30d85810a36061c26284e901ee0e5c0338e36813b01541648057009e406c8138f3f20624034720854f00160f8c777899914ee0a2482284e7054a12b485c8017108e0c243bc809d03950b5e2fc908e85931c2c0d7c0550352015c01081af1f010ade275829c855304ac7cb8ec71b6a3e6c1f28f9c853b1084483429b8bf24062129c2531f250a5e0278e36852b20ac85f8755078a0d420d7cf8d1efa266453b8289035e) (q (ReplayFast.packedGroup 6 0x39402084d10bf21f0c3f882a10455039602c8041005e007408584d10e2e1d343e187f10e920a8413a82690bf203bc1398053096e039c072814f0242051c0618e07068a3ce20a3ce01068a3ba2077c0ef202d042e03b802e812f05e48174035886e0edc25b8296805f00d404b8051005d025e003800b1af101ee22480798a7a0eda01ac0791d2201e4017804100f600d422c810b028e025c1ed84c30cca17e40288e48828f19941f0410b80f240140208079021600d46e8845907b60dca085c041006a116403d801d00f2412c085837520a1042e02085f90cc6413a071c459070101ee03d865b02a1025e332835680f701e4020810b00f201ec80240738caa0c3431886c90d3a0ce4039407b81c6010401a8459003a01e4017866f1ba2051c76f807b00a2088c8068e330a9a02c404b840c828f00742458a09217a10640a34151808201e443d40e380f208e4020403580f200d4801409d802e0f6c0ab842d07860ad203cc07901c6027203cc09d0cbe01e20a3c4e9139e0ebc189414580e2208a03cc041013a01e432e81450bf205920a2c01d08b217e4854854d025f196c82240798082027401a8078813b04bc04e80410bf2199474f412f80820abc020812f013a116400e87171bba025480b8459003a1d343e2840908320922097c041055e00d481640d9891642f42a6898f078642a204ec04101b23a7404e8d8881b30364157804081b3010401a80d9003a40b422c903506ea410a06cc5f901b100d602c802f805e00d40038dd080df41640379062806b00bc797802f1d2200bc01a8041025e4014801845f105a01bc334900c825f10e48014035808200bc01a85f90167196c8054035805e374402080b31ffe007422f831f000610b440c87470ee610641a680531c6602c42e58035200e0b94143832f0619047643689ae816700bc6e880b3200a0104085c5f90cca402a059c041003a0c7c3a3845f108e17e48058663201a054c2a88a19096e129c26e83b51dbe0f6408e402f805e001c08580b31b11042e01780071b4502ce01780410166001c6eb810b0cbe376432d82288217375c22c810b0cca0e7a085cddd1bae37642fc8ddf047e198c4148309071502ce003800b00a635e2017c02f016639ca084c5f90cb639e2059c0b3005e038e02085f90cb63a7a059c041005e362474e801700da0f44750406d8bf2198c74f402f80da197c01740798772196c13f402f80da0104017802109a21fc400e8717105a1974059806f00f102ce814903105f6092c13480aa80db0104017802100da007438b882d055e40b40378669208501b6020802f00da008203cc439207101b626887f10f860a848168439206900be017865f00da038c6d1406d808200bc03c865f00da19a41ed84d10fe21f0c150904305f6098414481d100a6075409c8e3c80f3010432f84d10fe21f0c03c82a1202d01b632f80b2805f01b479b8041005e01b47988da302123aec2fc8f3d0856196c0ea81451e7504261ed801d09d210b425383a5083215041d040df9b36030c6e9406d808200bc08480df09a21fc43e1801d0e2e20640c09013069a09d413480531c76172c03681ad2065037e00e848b0eb213443f88717108e037c32d810b0cba17e406a90448217042c06182708223197480d410b8bf203be32d901881bf0074245875909a21fc438b88470216035407785f901bd042e077901701863baa084cdd9008213443f887c3003a1c5c423802f09161d646e980c31b3603546f082a1077d00be020802f0212038c26c90c5076e106421b82570fe6381a084c10909b243141db8419086e17e432d903d0b8e38fa084c181003a1464134826f0bf24104331904305f602aa071c0ef1e75037e82180d98cc64102017c01d005e122c00187ef0f7a0a846d4865b0bf236aa017c0b31bb219c400e848b0eb213443f88717108e0e6c2fc851704d600bc6cd80d50cb619746fb402f803a122c3c98171005e129a059c01d0a2e09bc6ee402f82a213a42a2802f01f9027604e854680df11641a8404b8222074a020c0411f02012c0208f7c809706cc0378051008200f401082471f06012c048cdb100123dfa037c1b300260104037803d04a636c473e8091000a384a048c27b1f0501be02080df1f19016e1828db0809704243148e7d10d236c2020c09100824002022c12100f60af408640438eb21fbc06c404181223a54048804b0082010c80e804500a206d40288e37042e19c413782c702162064210874f096e103c3328ee305824092022c0410086037c048804b203a07ac0ce802100b604bc2a981471dc619940908045204a059c11a844d0fae408c13484b7058e02cc45581b880870244021806f00a2061a037c0910082012c80e80e30022000c3b9804300de408432f902304de425c0ff86550e7e0a52037c09100de014471b40e381223752021c0df012201040ce865f01c50106048901f012201040f58043025f003c085c077201d010e048804b203a01dc80780431c6e075c0b08ee280871534293820b105a12dc38b82c7003209a44b08ee28083024480f81eb0122012c80e8041000e3752020cdd500221c5c42381df0a9a20b4205857d054a146c854845b08ae2184454804119f61c741b2912f025e15f443087f10f8603bc13a810b098a02bc021412f8a9a139437083430d4604ba0dac0770461) (ReplayFast.packedGroup 6 0x1984816406d884238fa00ec003003a010400e85f9024d01063339036803b000c020801d00d901be3308e9c80db17e4025c6671d3d0076020802f000e003c001806d009617e400e806f006a199c77640958cce411200ec4bd003a04740a983db00fb37841e98eee80e3199c820406f8cce3cf2036c041003a001c00785750082000c025c6670bf219848204041807a3a54017803d000e000c0208ee30562074c330803d204612f4813800f02ea01160948153021a00440908dd48083000c333803d204a00f4007813d0cc2408a003c0030cce001c14d8040806b0ac411788fb0089001e020803500ee000c3338007073d00d600186670082144c001866700820b4c0208035000619ac025404583d20114046404b8bf240bc0719044806b01ac169800300a600d4335806d0bf23bb40258e3e80db17e482284a700b2154479e4035800619ac029803480970ac40e881d509a217e43e187df20790106020804b201e001c0e5404b8082091c16f81768083010474a8041048e3a4a020c041203e012c035c6670005012e020802f201e000c02582b10cc208bc47d81e907120234001807700d640746ea801104ee04fc1338301004101ae0f4807700a6033401a90251baa38dc0588379043623d434f88ee8097012c03b9027204a407477183e51ba9012e8138ee302ea154400c870520490106020824720250106123802f008204cc2a682df060a374a022c30104c50106123901a805f19ac001c003005e3df201ac437009500be0018e7d008a0104001802f006a01ac7bf831d1f1a3e0c159845900a201bc0104045800601ac022802f00823dfc00e8f830e2e11644168095066236c40388f86809704ec025406b80b200bc0ca80450cca000c0178f7f1e1e000c01a804109a21b3c3f882610512074c0e8831503aa01ac0868117040636c2035c6cf00d63b443928fba80d73e2c3938ec4808b000c7c28003006a01b4022806b063a010442b843d1f063e342a581a480db01ac017819480d70114001804100d63e140738f8280d701040018045006a3e1403588570cb6016400e871709a2122c42387f10eb2052c78d8ecd01aa3ee2035c05901863c3a022c0031efe00be03b802f0082000c3328856805f000c7c28035005e01740208003008a014401085e30d9e01ac22c823f10521d643f790bd026e098412f84ab0b020b347c683770f3d01ae02280031f050116029802f80061004001802f006a01146dd8e1d0082116400e80030e9a02943e2822301ca012c7d640458082116400e8003008a0dd47118dbf014a088c02540458e9a1f14201837502d500be00180351f06000c7c280410006134400e848b217a00bc4548f8d0bf23e1c7c5865b1f12011402c8f0e808b1b3c2a88320806b0104001815a805f036c01a4003805e000c085800f1d2500be001800f005e042c7ff402f808200bc001804500d6042c1268459001e01b402880210cd2406c037c3f1057d01b6001810b056501ae0228003001e00bc020806b0216404c007824d20360694274829b087a3b82035c0410006042c331800f05350116001802f00a601dc1594003808a199400182d3008101160228003005e01040358e9900b20b4c34a8e971d4201f4053406b800601b4020404580063a440378003005e010404c8e99015a3a7408480c31cda01147508e6d1d3e154417d84e7217211cc144816f00d502b613784bd058e0a6442388190eaa069c3ed40998082000c04c806e814f39b421e8e9e81333a640a585f90cba198c75b406f8006042c7494003805e01bc0018041003a042c7ff8717103207bc18a889d0caa1efc04780f506b20f64171890302be058a037c003005e01c40378003021600bc02080ef003a134438b87c30fe2206415080a7015a07bc18a889d0f7e023c07a82e306b20f640af80991c7502b684280ad04b5029e05380e788b2039a053c0a7015a007438b881909a21f0c3f882a1014e122c0f783150caa07a421e81ed0f7e03d414482b902aa3c1419b815f09d2111c08040a789a21f0c3f882a1003a029c11b40ef89a21f0c3f882a10bf2406480b80ad83de02b2073c01d0e2e0dfc50440718cbe01c2037c06f005e000c020801d00e2029e0f786550f7e023c1ec85b7044901c60f7831503161abc047406f805e000c020810b00b213443f8806f01da1472037c65d0cc6062a001c0710006010400e810b014e1c5c41680e720b2116442d828b1c8a0144010866900dd039e00e8717105a3ffc1989002814f401c7ff8053003a06c47194071800601040858071014e039c00e84d10e2e20b419880ee81cf13443e187f10542197c80b40e588b21ee2038c041000601c4053c4d10f861fc4150865f207501c6020802f0216000c038801d09a21f0c3f882a100a606c432f8e3c80e301c426887c30fe20a8432f906c80e3007426887c300a60c7c8878059014e07540e7822d00e1029e3ef8e3480e307442aa8289022e048477086471e61000e072810b008240140018fff003a1c5c416807102224162038c717014e400a001cfff00a6401c00e80031c6608042bd842704d201c2072c041021603940739029003a1c5c41682a72026107c81940e7803a134438b882d01ce03bc088c45906fe0a9a077c7c30fe20a842fc809681cf007426887f10f860a84808845921521534088901681cb)))) (q (q (ReplayFast.packedGroup 6 0x87a050c0f103e608ca04cc009038d00461238010811f16d44e1401183f6198c008404b8096029400e872908f60d8a03dc4490595016e37d87b50495004600880338cca004c0fd402f8caa1b22008c011005e091c051402f805e136432d840503f500be008803303820294025801d005e19bc23d872d06c500be052804b003a195402d84d9022622f401785bf03ba0be403e808f0d0629bc318402f8caa0e641ca803f00fa00ba02dc65500f619bc05082f914de076a019c0110cc20294025801d0bbe199c02d81fa802300cc0d58011013100ce12380d1014e00cc05682470bfa07ec800865b00a6408c71b826f001607142bd40ad848e00cc05380ad07fe22f407984b70bfa4084813901f203a4004811826f064502b60538247006617f40fd8dd52002196c1569022814f091c04140a38bfa028a052c441040d028e051806300ce027c39e90271c6e407c80e8dd5000a00541ba84550caa0e6416e40a38032027e079895b0c0e02fa04cc24701a100ae01583b3076e0fdc01340958bf6411202dc1690caa033c3968640809b0ddc00a83f28023004401986130136013402b8613013601342fd85fd012a016c74a4095848e3aaa043c1f707fe1242026c2470862021c1238083009a17f474a90232002407477186f70a9a0a4c02a819d071e1b82043c087048e10c2043c247012a01342fe8e95009e375480e8e37002a0202041c66703f5013612380828067091c03240118022091c0fd4011810e001c309809b00220264123809f0d2a021c026801b0c2607042fe901d2046375402986f7014638dc439888b000a02c418f8747006607fc16887f30c3e106432583b3076e191432183fb09ae0312019c1bf037609a40ea86bd0cfa00a401940a39baa185c71b409f8cce118a04cc011010e006c2fe8247203e17f4333854d08060134309809b2046375437b80811c6e026410785d500a2022c0ce80b5176102660df80510502022c0ce80b50baa2ec2040c005042900460088081010717f4813408180b640c2008c01b0bfa0044813404d8fb202dc040804c802340e420284d309ae020c1f58011019e001487080991c81026e26c80f312b61fd4142860701721a4a02dc40509ae034c0a0805a8133141c0f8409583ee0722049c01301ed0236002813881130734051407d800607f2012c1ab004901e601a8f7480df06a4001406b880604c2033c1f5031100d603380028023409c1048de0800f39f40088f85000e000c7b54007800e3e0401a865d007a3e0c01e803500de1984054806b0cb6079a037c0350036196c3b0854d022901ae01a83eb01e500d60038f81006a02147c1806f006a021403580a9048e04ac00d80111efe041c2ec8e1280df00d4042806b0152091c00d806f00a200842a781e70ec101be331803480d719ac01a405f8a9a07e201ac0071f0200d412385fb1f1a017c7cd8fb7097a1cec4d28227032d017e2018667015202442a6801b0ec1016e06e90e08097111426b83b6806b3e0c00383e8805f213c047402b885e10d400ec027060e02f200cc43700f100460098f81000f21dc001c003000e199c00840078032001c7c2802b000e0072015c00700d6215a00ec0131f0100660018667000e39f40038f8b0bf2128c00e8007000600bc015803501d600647ca805105e60aa200cc03500960c7400c8f9f1b6e0f947d14019863a006404f805b0cc23e9a02dc7a90cc23ee2025c03509d6012c7cf8fa3053a014470c404b81d6128c1794035809600d4763404b80960c7401a8ec91b2e3b2c13d8ed08097128c025402b8946001c0158f7f00b6017c18e405b800e128c00e802f0bc601bc7c1805b1f0101be00384a30056017e001804b862a0ac41798ec88057001c00e8021005e022c2f18011000603ac00c84eb02e21c1c256883f1082432c88787a5020603f43c3813505120a3c18b8f810322074c111809b0126115402f802b0b86121c2ee8ab70cc205ea00ec5f9000e0fa2008c011000e3e2a008c247000e17e47c04007800619b40088e990006199c00890370bf2004400380410005001e008901f00061984001801d002200bc0259029207201bc01a801d0042154c00182b1011208bc3f1810d05d6023434a82ef0022001c007807d206611841ec8277030a099c71d8329008901f620f867702da02bc439861d07b20dba037c0111dcd012e008901f009600640178011003a001c03780210022001c00781d880df0064075800f0b9a0d9c4168695207240cc1a8845507ae067c2e1404b80220074814401180de17e4008804b000501be0088e95000600440178ea1000e007474b800f0e7601ba008c007001e0044073807c802301f40088007000619ac333800f012a4094330873b00e101f6008801d09e2000a008c5f9002101161878245044100460018007003a00bc04c800f00223b8c80e9027056215340e98661204612f40cc8e3700a2011401040118006001c00e802f0132003c05280ad00421984053801100fa410c00f80511c79029e003800f019a12f405340cd8ec6410a056c00f0c5a004403e8661015901f639d807c815b0b7c6ee40a58006001c00e802f01323b9415887e30cc240b401a80a4814f003c17440a5801e043430c80110242375a04cc00f0132006480e86c5204d026600c800f01321ea404f8661208502660078019013e) (ReplayFast.packedGroup 6 0x3f1c17d809a805f004c2018031008200bc0378062805f004401782790cce19ac0c18fcb014e3f32017c013002200d40288e25080600bc0554041880611b4014403b8cc200a401d803100a211b402085fb00e1010602d84bd014217f41d180988053004c014806f1f7d00a6018801300a2010401a8e25084200dc0148fc10bf2196c7e5404180a209e433081831c4a1084014c0130052389401b8fc08077004c01d806f1f8900ee009803a8063004c037803105b63f0a018c01300623f1401dc5fb008100c604e803b01062a840568fbf1b82002431d8030815b2a842fd86670066032c2a7823b1bbd020e04180ab9f8217e43338fca813b027403180111f8619ac7e686671f96029e173849480bf017c1738dc1035e3f0204ec01300df079401a4063802600447e2403b80c63c82009c665002607ec332803b0cca19b4016806e8007013c001400f813a003c003409f80aa001a04ec04f011102162a7808510160f1c15240858792068203fc0571d0901a604f808480030004128406180120272021c02d006900ee009817c806f00f4017c0131f8a3f0c01b8f6b00fe00bc6e08fc921aa091c0ff8fbf084219847de87f31d0a01547908095053e20a402182f6806f00dc1238fbe806f3f0c0098fc5006e3ef410c80248073196c7e440379f8610840098fc50cd63f342a68069006319847e4402f9f86004c7e2824702e63efa014cfc51f9212f41cd80310b460eac01485f9103220540488779217a1d743ed8fcb1f9212f426f802f04de029a018c00f001200342fc8f6b1b8238947e58967016e00c413481ff1f8e0874030845080533efc7e2803b0bf23f2c014802f8cce3ef2014cfc9097a0eac40a875d217a20643bc88110e8e17e47e583250b46335425484ab09c60ef426f80a704d209b44b38dc1037a06fc0ea81ff007200a408d80ab006e19ec4938fc70cc615e4398802f01763892055c3ab10261d440a186150c4a123c40f86ff0f4d029e12f824f04b9029617d83190155026e37b8bb0810b197404d4075804600cc04280751f05024601a8f6a80eb17f436a8099004600cc12c8403015236c400a80930cba01d47c48f7f0122186203ac033004601d2051c7fb126206fa04cc0331f02008c81340959e423b4c0618fbe80cb00cc03240758796001a031c0330041018637b87e1110d016e2fd828c8093018c0fb80b707fe262406b8048809b010c245404583ee01d2019c033009a011401e8082809b01340308044809b0114026803d0bfa0044807404d808a01342fe840300da015c2fe82910146016a026c045009a00f4039c65b03f501362fe804508060134036c10f2001013602285fd0bf600ec029804c80b700f4771404d80220264148806d00ae03ec38b848b108e206401e90231baa409c67d804d135e0ddc3ed83df07ba15242a1818e809b01640ce4045808a1984026805b00890136022804d0bf601b486a8213050a00444b3865b025e377c8179019207a153400a8009083e1eec10284b70f563cf2026c045009a016e2fd8164809b0134022806d0bf604bc07080b30a9a0a144b3801100b602640398527105a1c5c02a80fa80e715342938829105a02b46d1804301bd016e32d80bc809b0784022c095008a199c03987b3009a09e486987010a9a17ec81e814d20810116026806d014a016c10985fd008a407a02dc095014a40d4802902900e60134819841f0bfa407c02780a91d32376400480a7069e07fc0df805104d2016c79b40a7831a21ca052c073012a013403680a5014e084c86982690bfa02c41098045204502c62a684bd00d2211420c86f50c69029e2a685fd014e40ec811841f009e02a407d8ddd001242aa053c4bd029a12ac81088470152013c6ed80fb04c9029604a8073009a40b425e85fd203a013c05480fb1bae00240a980b080e7013404a806d207240c482180a5207e084c2fe9027008b02dc0228072814b16b40288f3e812b0254026806d0022404c2fd85fd2032403c02780a5005f084c01790d2814b0044036901b0cce3ffc74980a504d201440ae8f30814b00443338fff00ce01b480d81bd037e047c39780a51dc2052479880a70f550296285810505761d6a04ac0112021013602686670f6602e4052804d0cce0f3c13c81bf03fe108404a854d028a149a04ac66700da025205cc2db009902960268667017902862a6820a809b01342fe806d014a408c05080a9090102960528e3b2052407c006842101521bac6ec40af884225ca052c06d002202940578e371c8202a404c873a815f12f403680c90a9a0e8c81340a59c72407400680a9036e375a050d043206a40b471e80818842153400690aa809b01b400885fd009a411c8289049209602a42a68de302b208ea026c5fd0022020480b806d00224044809900f1c6a406c2a680a900aa374c076804c810317f4036801103824044809900f1c6a406c74980a90a9a006c6e9812d0102115480a839900ce02841ca406d8cd210fc03685fb0cc640da036c0a5015e02e4036804f04b201ac07d86630cba17ec6ef81e3208101b605280b9015e198c12c806b0022026412c806b00da0054092406d928617ec03640bd80220c9a05cc0110cc60c9a057c0af014902c60288f34815f00f43318700815b005421240a783ee019c3d0877d02460462052c66303f5028e05b81f700a6)) (q (ReplayFast.packedGroup 5 0x38946e08051009e0024790878f1d09001e01e8000800b000c7df8003000204cc0018005005e3ffa002c4030066000c000800504b202a403a901b019603046e940058026404a000c00500ca00142fe8003201e00142fe80072046020c00285fd20020004137838c800f01cc002c0131f8a000c7df8003000e017400580891f8200140be400b800e000c7e08fbf001a06ac0a58fc9050a256c0ea80050bf220d41ed8061011a01fc7e1400780063efc00980071f82020c0018fc51f7a38940288095001600246e0804f0089002e0098fc500a23c8404280531f85001e0098fc100063f140be8fbf001e00160a58038800700440028077000608247e04003800a000c02480050022002c00380570039002e0088003000a01dc005852507fe03cc45e84d704360ee40be8fc70cc63f247e6859b0dee2c8c1dd83bd165e031c599400b8032002c002807700221f641ff843701e63f0c7e4801d04de005a00ec01300ee3f0c03c809f05aa008200cc00b000a01dc00887d907fe22f420c843701e612dc7e18fc90032008419f8062803301dc3ec84371f8622f425b841907fe015474284590812208c3a2832d0cfd002e04380058026010c00e80110006018c00580050546009c333802b00ce198c32d8fcd005a3a14074801900b21cb4238817f0c821924302860305f2068c16883b50d7e06fc25b84dd04d212a442387790e2e3ef412581c2805b015c002402780ae001a00ec00500220a8c0be4005848e001200bc011073600bc7de400580c60044013802d1f9a37047e08005002e0072016c0110cc605f2005c00b004f000c0088e248017018c008800b1b8200dc7e085f9002e3f2c331865b1f9a3f243338fbd04de007400c82e11f8d007606c8fc28007009c02780070006004400e80510cc6014c7e68fc30082008200ec04f0026009c001801100a63f0c0288021000e007401f8fcc803b00440288027000600740298021005a03fc0188419000e00d4394864908ea05f201ac0531f86177417c80411f9a19ac3948193011e00d2020c013007f017c7e2403580260be40298fc30c821964119835f06a600d404585c509ba1f1c03140358bba270c2d990e102f900c601380030022438c0be402d804e000c016865d00621124259820d00960d1c32a823300fa0df41204031803a00b4394866b0cba009c00180510bba066c3fd80f90de616d4324804f007d00b6008802700063f34028805300423f0c01380030022018c009805f0121009e0168011004e3f34034807b003a17740518fc900a2014c0188034804f0044331824702f90076108801d004e212a01ac013016a022c2ed8fbd1e42) (q (ReplayFast.packedGroup 3 0x405480930012002c03a800d1bae007c6f0400d8066005400680af1f0500362fd800d055a025a006c01500ea00940b980470a9a196c821400b80660ee40368f7d1ba2008c00a80812019002600180070066000405480cb01260ee4004806d1efa374401180150ec64032004c0070066000405485fb001200840288e131c7e35e4156865b1c79002600080070066024c00180a9019617ec00280c30012002c006804f0d9638fa006ce9701f618b2005ce6d009e3802004c001000e00cc0498005018601d400180a90196006c3618009014a3bba004c04d0c5240c2003c013000a00040018fc5000e3f0c01b802900d6) (ReplayFast.packedGroup 0 0x130086000401e80070bf6000c002803b09e100160038033000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35862 : (runProg 6 (evenMask 217) (s35862,get4 s35862 0) p35862).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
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
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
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
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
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
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6487 := (m.poolC false [20, 58] [63] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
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
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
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
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h21 h50 h51 h57 h66 h67 h73 h74 h85 h116 h119 h121
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have good : Claims4 f s35862 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,(R (R Z7634 u21 21) u85 85),(R u1 Z3 1)⟩,⟨Z1114,Z5091,Z1114,Z1114⟩,⟨Z1866,Z5942,Z1866,Z1866⟩,⟨(R u116 Z2671 116),(R (R Z6920 u21 21) u85 85),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z289,Z3831,Z7794,Z289⟩,⟨(R u74 Z1350 74),Z5237,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2038 48),Z6162,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7086,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z536 u9 9),Z4870,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1498,Z5377,Z1498,Z1498⟩,⟨Z2229,(R (R Z6462 u21 21) u85 85),Z2229,Z2229⟩,⟨Z3176,Z7365,Z3176,Z3176⟩⟩,⟨⟨Z744,Z4979,Z744,Z744⟩,⟨(R u96 Z1646 96),Z5678,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2361 48),Z6732,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3392,(R (R Z7503 u21 21) u85 85),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3658,(R (R Z7655 u21 21) u85 85),(R u1 Z103 1)⟩,⟨Z1147,Z5138,Z1147,Z1147⟩,⟨Z1931,Z5992,Z1931,Z1931⟩,⟨(R (R Z2757 u50 50) u53 53),Z6957,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R u69 Z330 69),Z3867,(R u69 Z330 69),(R u69 Z330 69)⟩,⟨Z1383,Z5269,Z1383,Z1383⟩,⟨(R u112 Z2076 112),(R (R Z6301 u21 21) u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3009,(R (R Z7117 u21 21) u85 85),Z3009,Z3009⟩⟩,⟨⟨(R u74 Z593 74),Z4919,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1533 32),Z5470,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2253 48),(R (R Z6489 u21 21) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3234,(R (R Z7411 u21 21) u85 85),Z3234,Z3234⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5006,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1730,Z5720,Z1730,Z1730⟩,⟨(R u48 Z2403 48),Z6780,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3441,Z7536,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z186,Z3701,(R (R Z7685 u21 21) u85 85),Z186⟩,⟨(R u32 Z1219 32),Z5164,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1962,Z6052,Z1962,Z1962⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),(R (R Z6981 u21 21) u85 85),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨Z377,Z3884,Z377,Z377⟩,⟨Z1408,Z5306,Z1408,Z1408⟩,⟨(R Z2159 u10 10),(R (R Z6354 u21 21) u85 85),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3052,Z7304,Z3052,Z3052⟩⟩,⟨⟨(R u69 Z652 69),Z4936,(R u69 Z652 69),(R u69 Z652 69)⟩,⟨(R u32 Z1575 32),Z5540,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2295,Z6566,Z2295,Z2295⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7434,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z936,Z5033,Z936,Z936⟩,⟨(R u51 Z1775 51),Z5787,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u112 Z2436 112),(R (R Z6806 u21 21) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3493,(R (R Z7569 u21 21) u85 85),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z261,Z3759,Z7725,Z261⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5197,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2002 u55 55),Z6108,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u121 (R u113 Z2928 113) 121),Z7014,(R u121 (R u113 Z2928 113) 121),(R u121 (R u113 Z2928 113) 121)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4769,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1445 96),Z5353,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2193,Z6440,Z2193,Z2193⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7333 u21 21) u85 85),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u74 Z702 74),Z4956,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1607 96),Z5612,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2334,Z6648,Z2334,Z2334⟩,⟨Z3335,Z7480,Z3335,Z3335⟩⟩,⟨⟨Z1017,Z5062,Z1017,Z1017⟩,⟨(R Z1839 u52 52),Z5849,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u112 Z2474 112),(R (R Z6828 u21 21) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3534,Z7597,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3618,(R (R Z7640 u21 21) u85 85),(R u1 Z39 1)⟩,⟨Z1133,Z5100,Z1133,Z1133⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5956,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),Z6935,(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩⟩,⟨⟨Z305,Z3847,Z7802,Z305⟩,⟨Z1360,Z5257,Z1360,Z1360⟩,⟨(R u48 Z2045 48),(R (R Z6245 u21 21) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u121 Z2982 121),Z7097,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z548,Z4902,Z548,Z548⟩,⟨Z1515,Z5394,Z1515,Z1515⟩,⟨Z2233,(R (R Z6467 u21 21) u85 85),Z2233,Z2233⟩,⟨Z3182,Z7390,Z3182,Z3182⟩⟩,⟨⟨Z762,Z4991,Z762,Z762⟩,⟨(R u96 Z1650 96),Z5692,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2375 112),(R (R Z6736 u21 21) u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3397,(R (R Z7509 u21 21) u85 85),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z152,Z3666,(R (R Z7660 u21 21) u85 85),Z152⟩,⟨(R (R Z1174 u21 21) u55 55),Z5142,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨Z1946,Z6012,Z1946,Z1946⟩,⟨Z2775,Z6961,Z2775,Z2775⟩⟩,⟨⟨(R u69 Z341 69),Z3871,(R u69 Z341 69),(R u69 Z341 69)⟩,⟨Z1394,Z5274,Z1394,Z1394⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6312,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u51 Z3019 51),Z7142,(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z618,Z4924,Z618,Z618⟩,⟨(R u96 Z1547 96),Z5478,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2260 48),Z6498,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u119 Z3251 119),Z7416,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5014,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5733,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2407 48),Z6790,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3447,Z7544,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3708,Z7689,(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1235 96),Z5178,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1969,Z6060,Z1969,Z1969⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),Z6990,(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨Z391,Z4734,Z391,Z391⟩,⟨Z1412,Z5317,Z1412,Z1412⟩,⟨Z2167,Z6368,Z2167,Z2167⟩,⟨(R Z3073 u52 52),Z7311,(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨(R u69 Z659 69),Z4940,(R u69 Z659 69),(R u69 Z659 69)⟩,⟨(R u32 Z1579 32),Z5544,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2307,Z6592,Z2307,Z2307⟩,⟨Z3319,Z7444,Z3319,Z3319⟩⟩,⟨⟨(R u51 Z956 51),Z5042,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R u51 Z1785 51),Z5809,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u48 Z2457 48),Z6810,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3503,(R (R Z7575 u21 21) u85 85),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z267,Z3763,Z7752,Z267⟩,⟨Z1307,Z5203,Z1307,Z1307⟩,⟨Z2010,(R (R Z6121 u21 21) u85 85),Z2010,Z2010⟩,⟨(R u121 (R u113 Z2936 113) 121),Z7053,(R u121 (R u113 Z2936 113) 121),(R u121 (R u113 Z2936 113) 121)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4778,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1452 96),Z5358,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2204,(R (R Z6449 u21 21) u85 85),Z2204,Z2204⟩,⟨(R u121 Z3137 121),(R (R Z7338 u21 21) u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u74 Z715 74),Z4966,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1628 32),Z5649,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2343,Z6686,Z2343,Z2343⟩,⟨Z3351,Z7488,Z3351,Z3351⟩⟩,⟨⟨(R u116 Z1022 116),Z5066,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1846,Z5862,Z1846,Z1846⟩,⟨(R u112 Z2479 112),Z6840,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3553,Z7605,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3633,(R (R Z7644 u21 21) u85 85),(R u1 Z89 1)⟩,⟨Z1139,Z5110,Z1139,Z1139⟩,⟨(R u69 Z1901 69),Z5974,(R u69 Z1901 69),(R u69 Z1901 69)⟩,⟨(R u116 (R Z2679 u115 115) 116),Z6946,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨Z318,Z3859,Z7825,Z318⟩,⟨Z1372,Z5261,Z1372,Z1372⟩,⟨(R u112 Z2058 112),Z6276,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2991,(R (R Z7107 u21 21) u85 85),Z2991,Z2991⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4906,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1519,Z5414,Z1519,Z1519⟩,⟨Z2238,(R (R Z6476 u21 21) u85 85),Z2238,Z2238⟩,⟨Z3203,Z7401,Z3203,Z3203⟩⟩,⟨⟨Z772,Z4995,Z772,Z772⟩,⟨(R u96 Z1654 96),Z5704,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2385 112),Z6746,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3425,Z7514,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z159,Z3672,(R (R Z7666 u21 21) u85 85),Z159⟩,⟨(R u119 Z1193 119),Z5146,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1953,Z6024,Z1953,Z1953⟩,⟨(R (R Z2782 u114 114) u117 117),Z6970,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z354,Z3875,Z354,Z354⟩,⟨Z1400,Z5284,Z1400,Z1400⟩,⟨(R u121 Z2112 121),Z6322,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3031,Z7150,Z3031,Z3031⟩⟩,⟨⟨Z634,Z4928,Z634,Z634⟩,⟨(R u96 Z1557 96),Z5493,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2273 112),Z6526,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3260,(R (R Z7424 u21 21) u85 85),Z3260,Z3260⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5018,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5745,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2411 48),(R (R Z6794 u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3454,Z7551,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z3715,Z7696,(R u69 (R u65 Z225 65) 69)⟩,⟨(R u96 Z1242 96),Z5186,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1974,Z6070,Z1974,Z1974⟩,⟨(R (R Z2865 u52 52) u55 55),Z6994,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z403,Z4745,Z403,Z403⟩,⟨(R u32 Z1420 32),Z5330,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2172 74),(R (R Z6401 u21 21) u85 85),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R u116 Z3080 116),Z7319,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z679,Z4944,Z679,Z679⟩,⟨(R u96 Z1599 96),Z5583,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2314,Z6602,Z2314,Z2314⟩,⟨Z3323,Z7452,Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5053,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5813,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u48 Z2462 48),(R (R Z6818 u21 21) u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3512,Z7581,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3813,Z7766,(R Z272 u5 5)⟩,⟨(R Z1328 u10 10),Z5212,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u119 Z2017 119),Z6132,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2946,Z7066,Z2946,Z2946⟩⟩,⟨⟨Z519,Z4805,Z519,Z519⟩,⟨Z1466,Z5365,Z1466,Z1466⟩,⟨Z2210,(R (R Z6453 u21 21) u85 85),Z2210,Z2210⟩,⟨(R u121 Z3150 121),Z7351,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z735,Z4970,Z735,Z735⟩,⟨(R u32 Z1635 32),Z5658,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨Z2347,Z6708,Z2347,Z2347⟩,⟨Z3359,Z7492,Z3359,Z3359⟩⟩,⟨⟨Z1027,Z5070,Z1027,Z1027⟩,⟨Z1851,Z5867,Z1851,Z1851⟩,⟨(R u112 Z2483 112),Z6860,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3560,Z7613,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3641,(R (R Z7650 u21 21) u85 85),(R u1 Z99 1)⟩,⟨(R Z1143 u85 85),Z5128,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1924,(R (R Z5982 u21 21) u85 85),Z1924,Z1924⟩,⟨Z2750,Z6950,Z2750,Z2750⟩⟩,⟨⟨Z325,Z3863,Z325,Z325⟩,⟨Z1377,Z5265,Z1377,Z1377⟩,⟨(R u112 Z2067 112),Z6288,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3005,(R (R Z7111 u21 21) u85 85),Z3005,Z3005⟩⟩,⟨⟨(R Z586 u10 10),Z4912,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u32 Z1523 32),Z5454,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2242,(R (R Z6485 u21 21) u85 85),Z2242,Z2242⟩,⟨Z3207,Z7406,Z3207,Z3207⟩⟩,⟨⟨Z777,Z5000,Z777,Z777⟩,⟨(R u96 Z1658 96),Z5711,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2389 112),Z6766,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3434,Z7528,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z165,Z3684,(R (R Z7672 u21 21) u85 85),Z165⟩,⟨(R u32 Z1212 32),Z5154,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1957,Z6043,Z1957,Z1957⟩,⟨(R u119 Z2821 119),(R (R Z6974 u21 21) u85 85),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z360,Z3879,Z360,Z360⟩,⟨Z1404,Z5298,Z1404,Z1404⟩,⟨Z2138,Z6342,Z2138,Z2138⟩,⟨(R u121 Z3038 121),Z7172,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4932,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1561 96),Z5507,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2281 112),Z6544,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7429 u21 21) u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5028,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1765,Z5752,Z1765,Z1765⟩,⟨(R u112 Z2432 112),Z6798,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3462,Z7565,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z3725,Z7707,(R u69 (R u65 Z238 65) 69)⟩,⟨Z1254,Z5193,Z1254,Z1254⟩,⟨Z1990,Z6092,Z1990,Z1990⟩,⟨(R u119 (R u116 Z2873 116) 119),Z7004,(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨(R u74 Z498 74),Z4760,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1431 32),Z5344,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2182 74),Z6412,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3109,Z7324,Z3109,Z3109⟩⟩,⟨⟨(R Z693 u10 10),Z4949,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1603 96),Z5603,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2326,Z6624,Z2326,Z2326⟩,⟨Z3327,Z7460,Z3327,Z3327⟩⟩,⟨⟨Z1010,Z5058,Z1010,Z1010⟩,⟨Z1818,Z5834,Z1818,Z1818⟩,⟨(R u48 Z2468 48),(R (R Z6822 u21 21) u85 85),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3528,Z7589,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u69 Z281 69),Z3827,Z7774,(R u69 Z281 69)⟩,⟨(R u74 Z1341 74),Z5224,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u119 Z2022 119),Z6150,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2965,Z7080,Z2965,Z2965⟩⟩,⟨⟨Z531,Z4843,Z531,Z531⟩,⟨Z1482,Z5373,Z1482,Z1482⟩,⟨Z2223,(R (R Z6458 u21 21) u85 85),Z2223,Z2223⟩,⟨Z3164,Z7359,Z3164,Z3164⟩⟩,⟨⟨Z739,Z4974,Z739,Z739⟩,⟨(R u32 Z1642 32),Z5667,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2351 48),(R (R Z6719 u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3380,Z7499,Z3380,Z3380⟩⟩,⟨⟨(R u116 Z1034 116),Z5077,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1857,Z5879,Z1857,Z1857⟩,⟨(R u51 (R u49 Z2589 49) 51),(R (R Z6889 u21 21) u85 85),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3572,Z7625,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3615,(R (R Z7635 u21 21) u85 85),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R Z1116 u21 21),Z5092,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1871,Z5943,Z1871,Z1871⟩,⟨(R u116 Z2672 116),Z6932,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z293,Z3832,Z7795,Z293⟩,⟨(R u74 Z1352 74),Z5242,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u48 Z2039 48),Z6164,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u121 Z2973 121),Z7093,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z538 u9 9),Z4875,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1511,Z5379,Z1511,Z1511⟩,⟨Z2230,(R (R Z6464 u21 21) u85 85),Z2230,Z2230⟩,⟨Z3179,Z7370,Z3179,Z3179⟩⟩,⟨⟨Z746,Z4981,Z746,Z746⟩,⟨(R u96 Z1647 96),Z5679,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2362 48),Z6733,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3393,(R (R Z7504 u21 21) u85 85),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3661,(R (R Z7657 u21 21) u85 85),(R u1 Z104 1)⟩,⟨Z1148,Z5139,Z1148,Z1148⟩,⟨Z1934,Z5994,Z1934,Z1934⟩,⟨(R Z2758 u53 53),Z6958,(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨Z335,Z3868,Z335,Z335⟩,⟨Z1385,Z5270,Z1385,Z1385⟩,⟨Z2083,(R (R Z6302 u21 21) u85 85),Z2083,Z2083⟩,⟨(R u51 Z3016 51),Z7121,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R u74 Z605 74),Z4921,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1534 32),Z5471,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2254 48),(R (R Z6490 u21 21) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3235 u55 55),Z7412,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5007,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5723,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2404 48),(R (R Z6781 u21 21) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3443,Z7538,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z187,Z3703,(R (R Z7686 u21 21) u85 85),Z187⟩,⟨(R u32 Z1221 32),Z5166,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1963,(R (R Z6053 u21 21) u85 85),Z1963,Z1963⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),Z6982,(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨Z378,Z3885,Z378,Z378⟩,⟨Z1409,Z5309,Z1409,Z1409⟩,⟨(R Z2161 u10 10),(R (R Z6356 u21 21) u85 85),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z3055,Z7306,Z3055,Z3055⟩⟩,⟨⟨(R u69 Z653 69),Z4937,(R u69 Z653 69),(R u69 Z653 69)⟩,⟨(R u32 Z1576 32),Z5541,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2301,Z6570,Z2301,Z2301⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7435,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u51 Z945 51),Z5034,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u51 Z1782 51),Z5788,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2437 112),Z6807,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3495,(R (R Z7570 u21 21) u85 85),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z262,Z3760,Z7726,Z262⟩,⟨Z1281,Z5198,Z1281,Z1281⟩,⟨Z2004,Z6110,Z2004,Z2004⟩,⟨(R u121 (R u113 Z2930 113) 121),Z7017,(R u121 (R u113 Z2930 113) 121),(R u121 (R u113 Z2930 113) 121)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4772,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1446 96),Z5355,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2200,Z6442,Z2200,Z2200⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7334 u21 21) u85 85),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u74 Z703 74),Z4957,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1608 96),Z5624,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2335,Z6650,Z2335,Z2335⟩,⟨Z3337,Z7481,Z3337,Z3337⟩⟩,⟨⟨Z1018,Z5063,Z1018,Z1018⟩,⟨(R Z1843 u52 52),Z5852,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2475 112),Z6829,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3536,Z7600,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3619,(R (R Z7641 u21 21) u85 85),(R u1 Z41 1)⟩,⟨Z1134,Z5101,Z1134,Z1134⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5958,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),Z6936,(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩⟩,⟨⟨Z308,Z3848,Z7815,Z308⟩,⟨Z1363,Z5258,Z1363,Z1363⟩,⟨(R u48 Z2047 48),(R (R Z6246 u21 21) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2984,Z7099,Z2984,Z2984⟩⟩,⟨⟨Z557,Z4903,Z557,Z557⟩,⟨(R Z1516 u85 85),Z5397,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2235,(R (R Z6468 u21 21) u85 85),Z2235,Z2235⟩,⟨Z3184,Z7395,Z3184,Z3184⟩⟩,⟨⟨Z763,Z4992,Z763,Z763⟩,⟨(R u96 Z1651 96),Z5697,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2376 112),Z6737,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3399,(R (R Z7510 u21 21) u85 85),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z153,Z3668,(R (R Z7662 u21 21) u85 85),Z153⟩,⟨Z1180,Z5143,Z1180,Z1180⟩,⟨Z1948,Z6018,Z1948,Z1948⟩,⟨Z2776,Z6962,Z2776,Z2776⟩⟩,⟨⟨Z346,Z3872,Z346,Z346⟩,⟨Z1395,Z5275,Z1395,Z1395⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6314,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u121 Z3026 121),Z7143,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z621,Z4925,Z621,Z621⟩,⟨(R u96 Z1548 96),Z5480,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2261 48),Z6504,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u119 Z3252 119),Z7418,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z883,Z5015,Z883,Z883⟩,⟨(R (R Z1737 u33 33) u50 50),Z5738,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2408 48),Z6791,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3449,Z7545,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3710,Z7690,(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1236 96),Z5183,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1970,Z6062,Z1970,Z1970⟩,⟨Z2840,Z6991,Z2840,Z2840⟩⟩,⟨⟨Z398,Z4736,Z398,Z398⟩,⟨Z1413,Z5319,Z1413,Z1413⟩,⟨(R u74 Z2169 74),Z6372,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3075,Z7312,Z3075,Z3075⟩⟩,⟨⟨(R u69 Z664 69),Z4941,(R u69 Z664 69),(R u69 Z664 69)⟩,⟨(R u32 Z1580 32),Z5545,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2311,Z6594,Z2311,Z2311⟩,⟨Z3320,Z7445,Z3320,Z3320⟩⟩,⟨⟨(R Z957 u17 17),Z5044,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R Z1787 u33 33),Z5810,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u48 Z2458 48),Z6815,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3505,(R (R Z7576 u21 21) u85 85),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3764,Z7753,(R Z268 u5 5)⟩,⟨Z1309,Z5205,Z1309,Z1309⟩,⟨Z2014,(R (R Z6122 u21 21) u85 85),Z2014,Z2014⟩,⟨(R u121 (R u113 Z2937 113) 121),Z7055,(R u121 (R u113 Z2937 113) 121),(R u121 (R u113 Z2937 113) 121)⟩⟩,⟨⟨Z512,Z4779,Z512,Z512⟩,⟨(R u96 Z1456 96),Z5360,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2205,(R (R Z6450 u21 21) u85 85),Z2205,Z2205⟩,⟨(R u121 Z3138 121),(R (R Z7340 u21 21) u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u74 Z716 74),Z4967,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u32 Z1629 32),Z5651,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2344,Z6688,Z2344,Z2344⟩,⟨Z3352,(R (R Z7489 u21 21) u85 85),Z3352,Z3352⟩⟩,⟨⟨Z1023,Z5067,Z1023,Z1023⟩,⟨(R u116 Z1847 116),Z5864,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u112 Z2480 112),Z6846,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3555,Z7609,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3635,(R (R Z7645 u21 21) u85 85),(R u1 Z90 1)⟩,⟨Z1140,Z5121,Z1140,Z1140⟩,⟨(R u69 Z1906 69),Z5978,(R u69 Z1906 69),(R u69 Z1906 69)⟩,⟨Z2734,(R (R Z6947 u21 21) u85 85),Z2734,Z2734⟩⟩,⟨⟨(R Z321 u5 5),Z3860,Z7832,(R Z321 u5 5)⟩,⟨Z1374,Z5262,Z1374,Z1374⟩,⟨(R u112 Z2061 112),Z6282,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2998 u114 114),(R (R Z7108 u21 21) u85 85),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z563 u67 67),Z4907,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1520 32),Z5416,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2239,(R (R Z6481 u21 21) u85 85),Z2239,Z2239⟩,⟨Z3204,Z7402,Z3204,Z3204⟩⟩,⟨⟨Z773,Z4996,Z773,Z773⟩,⟨(R u96 Z1655 96),Z5706,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2386 112),Z6747,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3427,Z7515,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z162,Z3675,(R (R Z7668 u21 21) u85 85),Z162⟩,⟨(R Z1195 u85 85),Z5147,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1954,Z6026,Z1954,Z1954⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R Z6971 u21 21) u85 85),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z356,Z3876,Z356,Z356⟩,⟨Z1401,Z5286,Z1401,Z1401⟩,⟨(R u121 Z2121 121),Z6324,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3032,Z7156,Z3032,Z3032⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4929,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1558 96),Z5497,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2274 112),Z6528,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3264,(R (R Z7425 u21 21) u85 85),Z3264,Z3264⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5019,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5746,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2428 112),Z6795,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3455,Z7559,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z3716,Z7697,(R u69 (R u65 Z227 65) 69)⟩,⟨(R u96 Z1244 96),Z5189,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1976,Z6074,Z1976,Z1976⟩,⟨(R Z2866 u52 52),Z6999,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z404,Z4746,Z404,Z404⟩,⟨(R u32 Z1425 32),Z5337,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2177 74),(R (R Z6402 u21 21) u85 85),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3101,(R (R Z7320 u21 21) u85 85),Z3101,Z3101⟩⟩,⟨⟨Z680,Z4945,Z680,Z680⟩,⟨(R u96 Z1600 96),Z5586,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2315,Z6604,Z2315,Z2315⟩,⟨Z3324,Z7453,Z3324,Z3324⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5055,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5814,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2463 48),(R (R Z6819 u21 21) u85 85),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3514,Z7583,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u69 Z275 69),Z3816,Z7768,(R u69 Z275 69)⟩,⟨(R Z1330 u10 10),Z5213,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u119 Z2019 119),Z6134,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2958,(R (R Z7070 u21 21) u85 85),Z2958,Z2958⟩⟩,⟨⟨Z522,Z4807,Z522,Z522⟩,⟨Z1472,Z5366,Z1472,Z1472⟩,⟨Z2212,(R (R Z6454 u21 21) u85 85),Z2212,Z2212⟩,⟨(R Z3155 u117 117),Z7354,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z736,Z4971,Z736,Z736⟩,⟨(R u32 Z1636 32),Z5661,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2348,Z6710,Z2348,Z2348⟩,⟨Z3372,Z7493,Z3372,Z3372⟩⟩,⟨⟨(R u116 Z1028 116),Z5071,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u116 Z1852 116),Z5870,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u112 Z2484 112),Z6881,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3561,Z7616,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3644,(R (R Z7651 u21 21) u85 85),(R u1 Z100 1)⟩,⟨(R Z1144 u85 85),Z5132,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1925,(R (R Z5984 u21 21) u85 85),Z1925,Z1925⟩,⟨Z2754,Z6951,Z2754,Z2754⟩⟩,⟨⟨(R Z326 u5 5),Z3864,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1379,Z5266,Z1379,Z1379⟩,⟨(R u112 Z2071 112),Z6290,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3006,(R (R Z7113 u21 21) u85 85),Z3006,Z3006⟩⟩,⟨⟨(R Z588 u10 10),Z4913,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1530 32),Z5459,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2243 48),(R (R Z6486 u21 21) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3208,Z7408,Z3208,Z3208⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5001,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1712,Z5712,Z1712,Z1712⟩,⟨(R u112 Z2390 112),(R (R Z6767 u21 21) u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3436,Z7529,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z167,Z3688,(R (R Z7679 u21 21) u85 85),Z167⟩,⟨(R u32 Z1215 32),Z5156,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1958,Z6044,Z1958,Z1958⟩,⟨(R u119 Z2822 119),(R (R Z6975 u21 21) u85 85),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z366,Z3880,Z366,Z366⟩,⟨Z1405,Z5303,Z1405,Z1405⟩,⟨Z2141,Z6344,Z2141,Z2141⟩,⟨(R u121 Z3041 121),(R (R Z7295 u21 21) u85 85),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u69 Z646 69),Z4933,(R u69 Z646 69),(R u69 Z646 69)⟩,⟨Z1572,Z5508,Z1572,Z1572⟩,⟨(R u112 Z2285 112),Z6552,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7431 u21 21) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5029,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u51 Z1771 51),Z5771,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u112 Z2433 112),Z6799,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3465,Z7566,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R u69 Z244 69) u85 85),Z3733,Z7710,(R (R u69 Z244 69) u85 85)⟩,⟨Z1255,Z5194,Z1255,Z1255⟩,⟨Z1992,Z6094,Z1992,Z1992⟩,⟨(R u121 (R u113 Z2921 113) 121),Z7006,(R u121 (R u113 Z2921 113) 121),(R u121 (R u113 Z2921 113) 121)⟩⟩,⟨⟨(R u74 Z501 74),Z4762,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1432 32),Z5345,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2183,Z6414,Z2183,Z2183⟩,⟨Z3115,Z7325,Z3115,Z3115⟩⟩,⟨⟨(R Z694 u10 10),Z4950,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1604 96),Z5606,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2328,Z6636,Z2328,Z2328⟩,⟨Z3328,Z7465,Z3328,Z3328⟩⟩,⟨⟨(R Z1014 u52 52),Z5059,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1822,Z5836,Z1822,Z1822⟩,⟨(R u48 Z2471 48),(R (R Z6824 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3530,Z7590,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u69 Z282 69),Z3828,Z7775,(R u69 Z282 69)⟩,⟨(R u74 Z1343 74),Z5225,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u119 Z2023 119),Z6152,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7082,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z533 u9 9),Z4848,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1485,Z5374,Z1485,Z1485⟩,⟨Z2224,(R (R Z6459 u21 21) u85 85),Z2224,Z2224⟩,⟨Z3166,Z7360,Z3166,Z3166⟩⟩,⟨⟨Z740,Z4976,Z740,Z740⟩,⟨(R u96 Z1643 96),Z5669,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2352 48),Z6720,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3382,Z7500,Z3382,Z3382⟩⟩,⟨⟨(R u116 Z1035 116),Z5078,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u116 Z1858 116),Z5883,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z6890,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3579,Z7626,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3616,(R (R Z7636 u21 21) u85 85),(R u1 Z36 1)⟩,⟨(R Z1119 u21 21),Z5094,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1873,Z5951,Z1873,Z1873⟩,⟨(R u116 Z2673 116),Z6933,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R Z299 u66 66),Z3842,Z7800,(R Z299 u66 66)⟩,⟨(R u74 Z1353 74),Z5247,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u48 Z2041 48),Z6166,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u121 Z2978 121),(R (R Z7095 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z544,Z4877,Z544,Z544⟩,⟨(R Z1513 u85 85),Z5380,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2231,(R (R Z6465 u21 21) u85 85),Z2231,Z2231⟩,⟨Z3180,Z7374,Z3180,Z3180⟩⟩,⟨⟨Z747,Z4983,Z747,Z747⟩,⟨(R u96 Z1648 96),Z5681,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2363 48),Z6734,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3394,(R (R Z7505 u21 21) u85 85),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z141,Z3663,(R (R Z7658 u21 21) u85 85),Z141⟩,⟨Z1165,Z5140,Z1165,Z1165⟩,⟨Z1937,Z6002,Z1937,Z1937⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z6959 u21 21) u85 85),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z336,Z3869,Z336,Z336⟩,⟨Z1388,Z5271,Z1388,Z1388⟩,⟨Z2084,(R (R Z6304 u21 21) u85 85),Z2084,Z2084⟩,⟨(R u51 Z3017 51),Z7130,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨(R u74 Z606 74),Z4922,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1535 32),Z5473,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2255 48),(R (R Z6492 u21 21) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3236 u55 55),Z7413,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5012,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1734 u33 33),Z5724,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2405 48),Z6783,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3445,Z7539,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3704,(R (R Z7687 u21 21) u85 85),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1229 96),Z5167,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1967,(R (R Z6054 u21 21) u85 85),Z1967,Z1967⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z6987,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨Z379,Z3886,Z379,Z379⟩,⟨Z1410,Z5311,Z1410,Z1410⟩,⟨(R Z2162 u10 10),Z6362,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3056,(R (R Z7308 u21 21) u85 85),Z3056,Z3056⟩⟩,⟨⟨Z654,Z4938,Z654,Z654⟩,⟨(R u32 Z1577 32),Z5542,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2302,Z6574,Z2302,Z2302⟩,⟨Z3317,Z7439,Z3317,Z3317⟩⟩,⟨⟨(R u51 Z946 51),Z5035,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1783,Z5801,Z1783,Z1783⟩,⟨Z2453,Z6808,Z2453,Z2453⟩,⟨Z3496,(R (R Z7571 u21 21) u85 85),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z263,Z3761,Z7741,Z263⟩,⟨(R u121 Z1284 121),Z5199,(R u121 Z1284 121),(R u121 Z1284 121)⟩,⟨(R u119 Z2006 119),Z6112,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u121 (R u113 Z2933 113) 121),Z7034,(R u121 (R u113 Z2933 113) 121),(R u121 (R u113 Z2933 113) 121)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4773,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1450 96),Z5356,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2202,Z6444,Z2202,Z2202⟩,⟨(R u121 Z3132 121),(R (R Z7335 u21 21) u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u74 Z704 74),Z4958,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1624,Z5632,Z1624,Z1624⟩,⟨Z2338,Z6680,Z2338,Z2338⟩,⟨Z3339,Z7486,Z3339,Z3339⟩⟩,⟨⟨(R u116 Z1019 116),Z5064,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1844 u52 52),Z5859,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2476 112),Z6837,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3540,Z7602,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3620,(R (R Z7642 u21 21) u85 85),(R u1 Z42 1)⟩,⟨Z1137,Z5103,Z1137,Z1137⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5968,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),Z6939,(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩⟩,⟨⟨Z309,Z3854,Z7816,Z309⟩,⟨Z1368,Z5259,Z1368,Z1368⟩,⟨(R u48 Z2048 48),(R (R Z6248 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2985,Z7100,Z2985,Z2985⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4904,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R Z1517 u85 85),Z5403,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2236,(R (R Z6473 u21 21) u85 85),Z2236,Z2236⟩,⟨Z3201,Z7397,Z3201,Z3201⟩⟩,⟨⟨Z766,Z4993,Z766,Z766⟩,⟨(R u96 Z1652 96),Z5700,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2377 112),Z6738,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3422,(R (R Z7511 u21 21) u85 85),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z154,Z3670,(R (R Z7664 u21 21) u85 85),Z154⟩,⟨(R u119 Z1181 119),Z5144,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1950,Z6020,Z1950,Z1950⟩,⟨Z2780,Z6966,Z2780,Z2780⟩⟩,⟨⟨(R Z351 u67 67),Z3873,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1397,Z5279,Z1397,Z1397⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6316,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u121 Z3028 121),Z7144,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z622,Z4926,Z622,Z622⟩,⟨(R u96 Z1549 96),Z5482,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2266,Z6508,Z2266,Z2266⟩,⟨(R u119 Z3254 119),Z7422,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z894,Z5016,Z894,Z894⟩,⟨Z1749,Z5743,Z1749,Z1749⟩,⟨(R u48 Z2409 48),Z6792,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3451,Z7547,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3712,Z7692,(R Z192 u67 67)⟩,⟨(R u96 Z1238 96),Z5184,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1971,Z6064,Z1971,Z1971⟩,⟨(R (R Z2862 u52 52) u55 55),Z6992,(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨Z400,Z4742,Z400,Z400⟩,⟨(R u32 Z1414 32),Z5327,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2170,Z6384,Z2170,Z2170⟩,⟨(R Z3077 u52 52),Z7317,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R Z667 u73 73),Z4942,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1581 32),Z5546,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2312,Z6596,Z2312,Z2312⟩,⟨Z3321,Z7446,Z3321,Z3321⟩⟩,⟨⟨Z967,Z5046,Z967,Z967⟩,⟨Z1796,Z5811,Z1796,Z1796⟩,⟨(R u48 Z2459 48),Z6816,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3509,(R (R Z7577 u21 21) u85 85),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3787,Z7760,(R Z269 u5 5)⟩,⟨Z1311,Z5206,Z1311,Z1311⟩,⟨(R u119 Z2015 119),(R (R Z6124 u21 21) u85 85),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u121 (R u113 Z2939 113) 121),(R (R Z7056 u21 21) u85 85),(R u121 (R u113 Z2939 113) 121),(R u121 (R u113 Z2939 113) 121)⟩⟩,⟨⟨Z517,Z4784,Z517,Z517⟩,⟨(R u96 Z1457 96),Z5362,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2208,(R (R Z6451 u21 21) u85 85),Z2208,Z2208⟩,⟨Z3141,(R (R Z7341 u21 21) u85 85),Z3141,Z3141⟩⟩,⟨⟨Z721,Z4968,Z721,Z721⟩,⟨(R u32 Z1632 32),Z5652,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2345,Z6705,Z2345,Z2345⟩,⟨Z3353,Z7490,Z3353,Z3353⟩⟩,⟨⟨(R u116 Z1024 116),Z5068,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1848,Z5865,Z1848,Z1848⟩,⟨(R u112 Z2481 112),Z6853,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3557,Z7610,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3637,(R (R Z7647 u21 21) u85 85),(R u1 Z91 1)⟩,⟨Z1141,Z5122,Z1141,Z1141⟩,⟨(R u69 Z1912 69),Z5980,(R u69 Z1912 69),(R u69 Z1912 69)⟩,⟨Z2748,Z6948,Z2748,Z2748⟩⟩,⟨⟨(R Z322 u5 5),Z3861,Z7848,(R Z322 u5 5)⟩,⟨Z1375,Z5263,Z1375,Z1375⟩,⟨(R u112 Z2064 112),Z6284,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2999,(R (R Z7109 u21 21) u85 85),Z2999,Z2999⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4910,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1521 32),Z5417,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2240,(R (R Z6482 u21 21) u85 85),Z2240,Z2240⟩,⟨Z3205,Z7403,Z3205,Z3205⟩⟩,⟨⟨Z774,Z4997,Z774,Z774⟩,⟨(R u96 Z1656 96),Z5707,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2387 112),Z6764,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3432,Z7522,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z163,Z3677,(R (R Z7670 u21 21) u85 85),Z163⟩,⟨(R u32 Z1203 32),Z5151,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1955,Z6040,Z1955,Z1955⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R Z6972 u21 21) u85 85),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z357,Z3877,Z357,Z357⟩,⟨Z1402,Z5287,Z1402,Z1402⟩,⟨(R (R Z2131 u73 73) u97 97),Z6332,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3035,Z7165,Z3035,Z3035⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4930,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1559 96),Z5501,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2275 112),Z6536,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7426 u21 21) u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5020,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5749,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2429 112),Z6796,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3456,Z7560,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z3719,Z7703,(R u69 (R u65 Z231 65) 69)⟩,⟨(R u96 Z1245 96),Z5191,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1977,Z6084,Z1977,Z1977⟩,⟨(R u119 (R u116 Z2867 116) 119),Z7001,(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨Z405,Z4751,Z405,Z405⟩,⟨(R u32 Z1426 32),Z5340,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2178 74),(R (R Z6403 u21 21) u85 85),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3105,Z7321,Z3105,Z3105⟩⟩,⟨⟨Z681,Z4946,Z681,Z681⟩,⟨(R u96 Z1601 96),Z5588,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2318,Z6612,Z2318,Z2318⟩,⟨Z3325,Z7454,Z3325,Z3325⟩⟩,⟨⟨Z989,Z5056,Z989,Z989⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5815,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2465 48),(R (R Z6820 u21 21) u85 85),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3515,Z7586,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u69 Z276 69),Z3823,Z7769,(R u69 Z276 69)⟩,⟨(R Z1333 u10 10),Z5216,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u119 Z2020 119),Z6142,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2959,Z7077,Z2959,Z2959⟩⟩,⟨⟨Z529,Z4810,Z529,Z529⟩,⟨Z1476,Z5367,Z1476,Z1476⟩,⟨Z2214,(R (R Z6456 u21 21) u85 85),Z2214,Z2214⟩,⟨Z3158,Z7355,Z3158,Z3158⟩⟩,⟨⟨Z737,Z4972,Z737,Z737⟩,⟨(R u32 Z1638 32),Z5665,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2349 48),Z6717,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3375,Z7494,Z3375,Z3375⟩⟩,⟨⟨(R u116 Z1030 116),Z5072,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u116 Z1854 116),Z5871,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u112 Z2485 112),Z6882,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3564,Z7617,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3651,(R (R Z7652 u21 21) u85 85),(R u1 Z101 1)⟩,⟨(R Z1145 u85 85),Z5133,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1929,Z5986,Z1929,Z1929⟩,⟨(R (R Z2755 u50 50) u53 53),Z6952,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R u69 Z328 69),Z3865,(R u69 Z328 69),(R u69 Z328 69)⟩,⟨Z1380,Z5267,Z1380,Z1380⟩,⟨(R u112 Z2073 112),Z6294,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u51 Z3007 51),(R (R Z7115 u21 21) u85 85),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z590,Z4915,Z590,Z590⟩,⟨(R u32 Z1531 32),Z5466,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2248 48),(R (R Z6487 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3210,Z7409,Z3210,Z3210⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5002,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1723,Z5714,Z1723,Z1723⟩,⟨Z2401,Z6769,Z2401,Z2401⟩,⟨Z3437,Z7530,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z184,Z3697,(R (R Z7680 u21 21) u85 85),Z184⟩,⟨(R u32 Z1216 32),Z5157,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1959,Z6046,Z1959,Z1959⟩,⟨(R u119 Z2823 119),(R (R Z6979 u21 21) u85 85),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z372,Z3881,Z372,Z372⟩,⟨Z1406,Z5304,Z1406,Z1406⟩,⟨Z2144,Z6352,Z2144,Z2144⟩,⟨Z3044,Z7297,Z3044,Z3044⟩⟩,⟨⟨Z647,Z4934,Z647,Z647⟩,⟨(R u32 Z1573 32),Z5511,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2286 112),Z6560,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7432 u21 21) u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5030,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u51 Z1773 51),Z5776,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2434 112),Z6804,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3488,(R (R Z7567 u21 21) u85 85),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z247,Z3756,Z7711,Z247⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5195,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z1998 u55 55),Z6096,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u121 (R u113 Z2924 113) 121),Z7007,(R u121 (R u113 Z2924 113) 121),(R u121 (R u113 Z2924 113) 121)⟩⟩,⟨⟨(R u74 Z504 74),Z4763,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1440 96),Z5346,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2189,Z6424,Z2189,Z2189⟩,⟨Z3121,Z7330,Z3121,Z3121⟩⟩,⟨⟨Z695,Z4951,Z695,Z695⟩,⟨(R u96 Z1605 96),Z5610,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2329,Z6644,Z2329,Z2329⟩,⟨Z3331,Z7466,Z3331,Z3331⟩⟩,⟨⟨(R Z1015 u52 52),Z5060,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1831,Z5837,Z1831,Z1831⟩,⟨(R u112 Z2472 112),(R (R Z6826 u21 21) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3531,Z7595,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u69 Z283 69),Z3829,Z7781,(R u69 Z283 69)⟩,⟨(R u74 Z1347 74),Z5230,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2025,Z6158,Z2025,Z2025⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7083 u21 21) u85 85),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z534 u9 9),Z4854,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R Z1488 u21 21),Z5375,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2226,(R (R Z6460 u21 21) u85 85),Z2226,Z2226⟩,⟨Z3167,Z7361,Z3167,Z3167⟩⟩,⟨⟨Z741,Z4977,Z741,Z741⟩,⟨(R u96 Z1644 96),Z5671,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2359 48),Z6721,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3384,(R (R Z7501 u21 21) u85 85),Z3384,Z3384⟩⟩,⟨⟨Z1036,Z5080,Z1036,Z1036⟩,⟨Z1859,Z5895,Z1859,Z1859⟩,⟨(R u51 (R u49 Z2591 49) 51),Z6896,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,⟨Z3589,Z7631,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3617,(R (R Z7638 u21 21) u85 85),(R u1 Z38 1)⟩,⟨Z1121,Z5097,Z1121,Z1121⟩,⟨(R (R Z1893 u5 5) u33 33),Z5954,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u116 Z2674 116),(R (R Z6934 u21 21) u85 85),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z300,Z3845,Z7801,Z300⟩,⟨Z1355,Z5253,Z1355,Z1355⟩,⟨(R u48 Z2044 48),Z6168,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u121 Z2979 121),Z7096,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z545,Z4900,Z545,Z545⟩,⟨(R Z1514 u85 85),Z5390,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2232,(R (R Z6466 u21 21) u85 85),Z2232,Z2232⟩,⟨Z3181,Z7375,Z3181,Z3181⟩⟩,⟨⟨Z749,Z4985,Z749,Z749⟩,⟨(R u96 Z1649 96),Z5686,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2364 48),Z6735,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3395,(R (R Z7507 u21 21) u85 85),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z146,Z3665,(R (R Z7659 u21 21) u85 85),Z146⟩,⟨(R Z1173 u55 55),Z5141,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1943,Z6004,Z1943,Z1943⟩,⟨Z2774,Z6960,Z2774,Z2774⟩⟩,⟨⟨(R u69 Z340 69),Z3870,(R u69 Z340 69),(R u69 Z340 69)⟩,⟨Z1389,Z5272,Z1389,Z1389⟩,⟨(R (R Z2105 u9 9) u33 33),Z6310,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3018,Z7135,Z3018,Z3018⟩⟩,⟨⟨Z616,Z4923,Z616,Z616⟩,⟨(R u96 Z1546 96),Z5476,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2259 48),Z6496,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u119 Z3248 119),Z7415,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5013,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5727,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2406 48),Z6788,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3446,Z7543,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3706,Z7688,(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1232 96),Z5173,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1968,(R (R Z6056 u21 21) u85 85),Z1968,Z1968⟩,⟨(R u119 (R Z2838 u115 115) 119),Z6989,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z380,Z4733,Z380,Z380⟩,⟨Z1411,Z5312,Z1411,Z1411⟩,⟨Z2164,Z6364,Z2164,Z2164⟩,⟨Z3068,Z7310,Z3068,Z3068⟩⟩,⟨⟨(R u69 Z658 69),Z4939,(R u69 Z658 69),(R u69 Z658 69)⟩,⟨(R u32 Z1578 32),Z5543,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2305,Z6584,Z2305,Z2305⟩,⟨Z3318,Z7443,Z3318,Z3318⟩⟩,⟨⟨(R u51 Z954 51),Z5036,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u51 Z1784 51),Z5807,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u48 Z2456 48),Z6809,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3500,(R (R Z7573 u21 21) u85 85),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z264,Z3762,Z7747,Z264⟩,⟨(R (R Z1301 u73 73) u81 81),Z5201,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u119 Z2009 119),Z6120,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u121 (R u113 Z2934 113) 121),Z7036,(R u121 (R u113 Z2934 113) 121),(R u121 (R u113 Z2934 113) 121)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4775,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1451 96),Z5357,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2203,Z6446,Z2203,Z2203⟩,⟨Z3135,(R (R Z7336 u21 21) u85 85),Z3135,Z3135⟩⟩,⟨⟨(R u74 Z714 74),Z4960,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1627 32),Z5645,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2342,Z6684,Z2342,Z2342⟩,⟨Z3341,Z7487,Z3341,Z3341⟩⟩,⟨⟨Z1021,Z5065,Z1021,Z1021⟩,⟨Z1845,Z5861,Z1845,Z1845⟩,⟨(R u112 Z2477 112),Z6838,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3542,Z7604,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3632,(R (R Z7643 u21 21) u85 85),(R u1 Z45 1)⟩,⟨Z1138,Z5104,Z1138,Z1138⟩,⟨Z1899,Z5972,Z1899,Z1899⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),Z6944,(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩⟩,⟨⟨Z310,Z3858,Z7817,Z310⟩,⟨Z1370,Z5260,Z1370,Z1370⟩,⟨(R u48 Z2050 48),Z6274,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2988,Z7106,Z2988,Z2988⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4905,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R Z1518 u85 85),Z5405,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2237,(R (R Z6474 u21 21) u85 85),Z2237,Z2237⟩,⟨Z3202,(R (R Z7399 u21 21) u85 85),Z3202,Z3202⟩⟩,⟨⟨Z771,Z4994,Z771,Z771⟩,⟨(R u96 Z1653 96),Z5701,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2378 112),Z6745,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3424,Z7512,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z158,Z3671,(R (R Z7665 u21 21) u85 85),Z158⟩,⟨(R u119 Z1192 119),Z5145,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1951,Z6022,Z1951,Z1951⟩,⟨(R (R Z2781 u114 114) u117 117),Z6968,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z353,Z3874,Z353,Z353⟩,⟨Z1398,Z5280,Z1398,Z1398⟩,⟨Z2110,Z6320,Z2110,Z2110⟩,⟨(R u121 Z3029 121),Z7145,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z628,Z4927,Z628,Z628⟩,⟨(R u96 Z1556 96),Z5486,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2269 112),Z6516,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u119 Z3255 119),(R (R Z7423 u21 21) u85 85),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5017,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1759 u97 97) u114 114),Z5744,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2410 48),Z6793,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3452,Z7550,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z3713,Z7695,(R u69 (R u65 Z221 65) 69)⟩,⟨(R u96 Z1241 96),Z5185,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1972,Z6066,Z1972,Z1972⟩,⟨(R Z2864 u55 55),Z6993,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z401,Z4744,Z401,Z401⟩,⟨(R u32 Z1419 32),Z5328,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2171 74),Z6390,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R Z3078 u52 52),Z7318,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z671,Z4943,Z671,Z671⟩,⟨(R u32 Z1582 32),Z5548,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2313,Z6598,Z2313,Z2313⟩,⟨Z3322,Z7451,Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5050,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1812 u97 97) u115 115),Z5812,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u48 Z2461 48),Z6817,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3510,Z7578,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3810,Z7761,(R Z270 u5 5)⟩,⟨Z1316,Z5211,Z1316,Z1316⟩,⟨Z2016,Z6126,Z2016,Z2016⟩,⟨(R u121 Z2942 121),Z7061,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z518,Z4801,Z518,Z518⟩,⟨(R u96 Z1458 96),Z5363,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2209,(R (R Z6452 u21 21) u85 85),Z2209,Z2209⟩,⟨(R u121 Z3143 121),(R (R Z7342 u21 21) u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z724,Z4969,Z724,Z724⟩,⟨(R u32 Z1633 32),Z5653,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2346,Z6707,Z2346,Z2346⟩,⟨Z3355,Z7491,Z3355,Z3355⟩⟩,⟨⟨(R u116 Z1025 116),Z5069,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u116 Z1850 116),Z5866,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2482 112),Z6855,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3559,Z7611,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3639,(R (R Z7649 u21 21) u85 85),(R u1 Z92 1)⟩,⟨(R Z1142 u85 85),Z5127,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z5981 u21 21) u85 85),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2749,Z6949,Z2749,Z2749⟩⟩,⟨⟨(R Z323 u5 5),Z3862,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨Z1376,Z5264,Z1376,Z1376⟩,⟨(R u112 Z2065 112),Z6287,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u51 Z3004 51),(R (R Z7110 u21 21) u85 85),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z565,Z4911,Z565,Z565⟩,⟨(R u32 Z1522 32),Z5453,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2241,(R (R Z6484 u21 21) u85 85),Z2241,Z2241⟩,⟨Z3206,Z7404,Z3206,Z3206⟩⟩,⟨⟨Z775,Z4999,Z775,Z775⟩,⟨(R u96 Z1657 96),Z5710,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2388 112),Z6765,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3433,Z7523,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z164,Z3680,(R (R Z7671 u21 21) u85 85),Z164⟩,⟨(R u32 Z1209 32),Z5152,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1956,Z6042,Z1956,Z1956⟩,⟨(R Z2786 u114 114),(R (R Z6973 u21 21) u85 85),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z359,Z3878,Z359,Z359⟩,⟨Z1403,Z5293,Z1403,Z1403⟩,⟨Z2136,Z6340,Z2136,Z2136⟩,⟨(R u121 Z3037 121),Z7170,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4931,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1560 96),Z5505,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2279 112),Z6542,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7427 u21 21) u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z920,Z5021,Z920,Z920⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5751,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2431 112),Z6797,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3460,Z7564,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z3724,Z7705,(R u69 (R u65 Z233 65) 69)⟩,⟨(R u96 Z1247 96),Z5192,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1981,Z6090,Z1981,Z1981⟩,⟨(R u119 (R u116 Z2872 116) 119),Z7002,(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨(R u74 Z497 74),Z4757,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1430 32),Z5342,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2180 74),(R (R Z6404 u21 21) u85 85),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3108,Z7322,Z3108,Z3108⟩⟩,⟨⟨(R Z692 u10 10),Z4947,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1602 96),Z5597,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2319,Z6620,Z2319,Z2319⟩,⟨Z3326,Z7458,Z3326,Z3326⟩⟩,⟨⟨Z992,Z5057,Z992,Z992⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5816,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2466 48),(R (R Z6821 u21 21) u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3527,Z7587,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u69 Z277 69),Z3826,Z7773,(R u69 Z277 69)⟩,⟨(R u74 Z1339 74),Z5217,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2021,Z6144,Z2021,Z2021⟩,⟨Z2962,Z7079,Z2962,Z2962⟩⟩,⟨⟨Z530,Z4812,Z530,Z530⟩,⟨Z1478,Z5368,Z1478,Z1478⟩,⟨Z2217,(R (R Z6457 u21 21) u85 85),Z2217,Z2217⟩,⟨Z3163,Z7357,Z3163,Z3163⟩⟩,⟨⟨Z738,Z4973,Z738,Z738⟩,⟨(R u32 Z1640 32),Z5666,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2350 48),Z6718,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3378,Z7498,Z3378,Z3378⟩⟩,⟨⟨(R u116 Z1031 116),Z5074,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u116 Z1856 116),Z5872,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u112 Z2487 112),Z6883,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3566,Z7624,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3653,(R (R Z7653 u21 21) u85 85),(R u1 Z102 1)⟩,⟨(R Z1146 u85 85),Z5137,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1930,Z5990,Z1930,Z1930⟩,⟨(R (R Z2756 u50 50) u53 53),Z6956,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R u69 Z329 69),Z3866,(R u69 Z329 69),(R u69 Z329 69)⟩,⟨Z1381,Z5268,Z1381,Z1381⟩,⟨(R u112 Z2074 112),Z6296,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u51 Z3008 51),(R (R Z7116 u21 21) u85 85),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨(R Z591 u10 10),Z4916,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1532 32),Z5467,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2249 48),(R (R Z6488 u21 21) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3233 u55 55),Z7410,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5004,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1725,Z5715,Z1725,Z1725⟩,⟨(R u48 Z2402 48),Z6777,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3439,Z7531,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z185,Z3699,(R (R Z7681 u21 21) u85 85),Z185⟩,⟨(R u32 Z1218 32),Z5160,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1960,Z6048,Z1960,Z1960⟩,⟨(R u119 Z2833 119),(R (R Z6980 u21 21) u85 85),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z375,Z3883,Z375,Z375⟩,⟨Z1407,Z5305,Z1407,Z1407⟩,⟨(R Z2158 u10 10),(R (R Z6353 u21 21) u85 85),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R Z3050 u115 115),Z7302,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z648,Z4935,Z648,Z648⟩,⟨(R u32 Z1574 32),Z5537,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2287 112),Z6564,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7433 u21 21) u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5031,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1774,Z5785,Z1774,Z1774⟩,⟨(R u112 Z2435 112),Z6805,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3491,(R (R Z7568 u21 21) u85 85),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z258,Z3758,Z7717,Z258⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5196,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z1999,Z6100,Z1999,Z1999⟩,⟨(R u121 (R u113 Z2927 113) 121),Z7008,(R u121 (R u113 Z2927 113) 121),(R u121 (R u113 Z2927 113) 121)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4767,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1444 96),Z5347,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2191,Z6432,Z2191,Z2191⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z7332 u21 21) u85 85),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R Z697 u10 10),Z4952,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1606 96),Z5611,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2332,Z6646,Z2332,Z2332⟩,⟨Z3333,Z7471,Z3333,Z3333⟩⟩,⟨⟨Z1016,Z5061,Z1016,Z1016⟩,⟨Z1833,Z5845,Z1833,Z1833⟩,⟨(R u112 Z2473 112),(R (R Z6827 u21 21) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3533,Z7596,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z288,Z3830,Z7790,Z288⟩,⟨(R u74 Z1349 74),Z5236,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u48 Z2035 48),Z6160,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7085,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z535 u9 9),Z4868,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨Z1489,Z5376,Z1489,Z1489⟩,⟨Z2228,(R (R Z6461 u21 21) u85 85),Z2228,Z2228⟩,⟨Z3175,Z7362,Z3175,Z3175⟩⟩,⟨⟨Z742,Z4978,Z742,Z742⟩,⟨(R u96 Z1645 96),Z5674,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2360 48),Z6722,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3385,(R (R Z7502 u21 21) u85 85),Z3385,Z3385⟩⟩,⟨⟨Z1095,Z5083,Z1095,Z1095⟩,⟨(R u116 Z1860 116),Z5934,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R (R u51 Z2600 51) u52 52) u55 55),Z6898,(R (R (R u51 Z2600 51) u52 52) u55 55),(R (R (R u51 Z2600 51) u52 52) u55 55)⟩,⟨Z3613,(R (R Z7633 u21 21) u85 85),Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35862 ok35862)
