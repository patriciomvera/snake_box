import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s37773 : Store4 := (node (node (node (node (node (node (lf 1335435) (lf 1144003926154002462) (lf 1335435) (lf 1335435)) (node (lf 1482805) (lf 7896107275837910876200) (lf 1482805) (lf 1482805)) (node (lf 5973401685) (lf 7231871352502177021966) (lf 5973401685) (lf 5973401685)) (node (lf 17114808510) (lf 9224281872839343685702) (lf 17114808510) (lf 17114808510))) (node (node (lf 10035244966473436872716) (lf 1144013272338382900) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 4094124085) (lf 9530515470) (lf 4094124085) (lf 4094124085)) (node (lf 1925315) (lf 10335174682) (lf 1925315) (lf 1925315)) (lf 3506485)) (node (node (lf 10478164998020239958028) (lf 981902377450422358) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1613893) (lf 7305658325498614562824) (lf 1613893) (lf 1613893)) (node (lf 8523751503) (lf 111061815083046) (lf 8523751503) (lf 8523751503)) (lf 3211625)) (node (node (lf 128105521160357) (lf 6715371533333206204444) (lf 128105521160357) (lf 128105521160357)) (node (lf 130305886871749) (lf 747674507313201164) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905775308983) (lf 135254024044626) (lf 136905775308983) (lf 136905775308983)) (lf 1080971122617221136))) (node (node (node (lf 109962438312073) (lf 1116985077504344104) (lf 109962438312073) (lf 109962438312073)) (node (lf 1499191) (lf 9298239969427482083368) (lf 1499191) (lf 1499191)) (node (lf 50033349713947) (lf 882783596854001678) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326217) (lf 9224471026222716846154) (lf 3326217) (lf 3326217))) (node (node (lf 14295474329) (lf 927843788759089210) (lf 14295474329) (lf 14295474329)) (node (lf 16980091061) (lf 13288611910) (lf 16980091061) (lf 16980091061)) (node (lf 66527500509225) (lf 1098962979258777626) (lf 66527500509225) (lf 66527500509225)) (lf 3195205)) (node (node (lf 270365) (lf 1144050655733727352) (lf 270365) (lf 270365)) (node (lf 963883583378350274) (lf 882780298319118344) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 7986913395) (lf 7748515307749944885286) (lf 7986913395) (lf 7986913395)) (lf 3178869)) (node (node (lf 103915460010125) (lf 7822338307344378200092) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893165199) (lf 135249326424076) (lf 13893165199) (lf 13893165199)) (node (lf 136905641238713) (lf 1062957271447273522) (lf 136905641238713) (lf 136905641238713)) (lf 963859940656201752))) (node (node (node (lf 1207006484530167821) (lf 1144008874291871788) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 1515577) (lf 9298086854736732602422) (lf 1515577) (lf 1515577)) (node (lf 8389369947) (lf 8560181040999756775438) (lf 8389369947) (lf 8389369947)) (lf 3375385)) (node (node (lf 1261038684137005064) (lf 1080973872671359048) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 12819325111) (lf 8707493781512778776584) (lf 12819325111) (lf 12819325111)) (node (lf 1925227) (lf 9076897047244492931098) (lf 1925227) (lf 1925227)) (lf 3293515)) (node (node (lf 1368103) (lf 7822320286348798918672) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 8560181037701221892104) (lf 15638012103) (lf 15638012103)) (node (lf 2007157) (lf 13288128562) (lf 2007157) (lf 2007157)) (lf 3375485)) (node (node (lf 104465417232526) (lf 7379454321087469649950) (lf 104465417232526) (lf 104465417232526)) (node (lf 5839167571) (lf 9002902897670079692812) (lf 5839167571) (lf 5839167571)) (node (lf 140204713140443) (lf 1062964968028782642) (lf 140204713140443) (lf 140204713140443)) (lf 918841536836894748))) (node (node (node (lf 43433863667727) (lf 1080971124630487086) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416622745) (lf 9298239990318203011150) (lf 12416622745) (lf 12416622745)) (node (lf 8523603999) (lf 9224470993237368012814) (lf 8523603999) (lf 8523603999)) (lf 3195173)) (node (node (lf 102815008792731) (lf 963883580894396494) (lf 102815008792731) (lf 102815008792731)) (node (lf 466993) (lf 7231817306008113594376) (lf 466993) (lf 466993)) (node (lf 13429788193594314408012) (lf 137449960325156) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3440987)) (node (node (lf 57727112241161) (lf 9150296712871999160344) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634058124478226456770) (lf 78074720927756) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1135041812513849524) (lf 111063962566726) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 734173610343907344)) (node (node (lf 16174686383) (lf 8855401012569777553438) (lf 16174686383) (lf 16174686383)) (node (lf 134704470319301) (lf 7231817309306648477710) (lf 134704470319301) (lf 134704470319301)) (node (lf 114852675792889672658288700) (lf 9002902928456405270596) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 819744752982736926)))) (node (node (node (node (lf 22541666230281) (lf 810740302842593320) (lf 22541666230281) (lf 22541666230281)) (node (lf 64324987412517) (lf 7896134297435675148328) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973385289) (lf 9076545759876487626766) (lf 5973385289) (lf 5973385289)) (node (lf 1056889) (lf 9076843028238220197958) (lf 1056889) (lf 1056889))) (node (node (lf 97316511015053) (lf 927841589735833654) (lf 97316511015053) (lf 97316511015053)) (node (lf 4094074925) (lf 84665751052314) (lf 4094074925) (lf 4094074925)) (node (lf 1089999768120737954) (lf 115459056353306) (lf 1089999768120737954) (lf 1089999768120737954)) (lf 3359035)) (node (node (lf 12684861581) (lf 1135024764781297750) (lf 12684861581) (lf 12684861581)) (node (lf 178126521466949) (lf 8707610875103090622472) (lf 178126521466949) (lf 178126521466949)) (node (lf 8523472943) (lf 134151559610406) (lf 8523472943) (lf 8523472943)) (lf 3244397)) (node (node (lf 8560118009301034123428) (lf 9371702679952213475356) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15906480269) (lf 8707610877302113878028) (lf 15906480269) (lf 15906480269)) (node (lf 9372063017957968232630) (lf 135255500439656) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 734172511369134104))) (node (node (node (lf 13624254603) (lf 810742501865848876) (lf 13624254603) (lf 13624254603)) (node (lf 65424633258023) (lf 7600878308063751618604) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357895706) (lf 1044913185855258638) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326221) (lf 9224435001823744327762) (lf 3326221) (lf 3326221))) (node (node (lf 14228357272) (lf 1080966176089964602) (lf 14228357272) (lf 14228357272)) (node (lf 9298010295745849426076) (lf 16375513121) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1621361843598065704) (lf 9002893898167406329882) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3162439)) (node (node (lf 1368227) (lf 7822104113566684741648) (lf 1368227) (lf 1368227)) (node (lf 1646665) (lf 1044909887320375304) (lf 1646665) (lf 1646665)) (node (lf 8255365235) (lf 7748524314949199642662) (lf 8255365235) (lf 8255365235)) (lf 3277175)) (node (node (lf 846773498580074636) (lf 8855364982673246896156) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695945) (lf 945832893065084940) (lf 1695945) (lf 1695945)) (node (lf 136905708339384) (lf 909835981346619442) (lf 136905708339384) (lf 136905708339384)) (lf 1134996726496591896))) (node (node (node (lf 95118293082253) (lf 900815593925050414) (lf 95118293082253) (lf 95118293082253)) (node (lf 8120639543) (lf 9150485882748046737466) (lf 8120639543) (lf 8120639543)) (node (lf 6241820701) (lf 8560199055398266290190) (lf 6241820701) (lf 6241820701)) (lf 3375389)) (node (node (lf 1253513) (lf 1135017070347386952) (lf 1253513) (lf 1253513)) (node (lf 12819292335) (lf 6124958618387998687240) (lf 12819292335) (lf 12819292335)) (node (lf 1007723) (lf 747687701452734500) (lf 1007723) (lf 1007723)) (lf 3457357)) (node (node (lf 161631833538599) (lf 9298086833846011674640) (lf 161631833538599) (lf 161631833538599)) (node (lf 13490495625) (lf 9002920909869565952008) (lf 13490495625) (lf 13490495625)) (node (lf 66528305913909) (lf 15838576690) (lf 66528305913909) (lf 66528305913909)) (lf 3473789)) (node (node (lf 3288719401) (lf 9297915704756752678942) (lf 3288719401) (lf 3288719401)) (node (lf 7718232147) (lf 8560235083095773691916) (lf 7718232147) (lf 7718232147)) (node (lf 139105067032763) (lf 1062977062656868402) (lf 139105067032763) (lf 139105067032763)) (lf 954870333855924252))) (node (node (node (lf 87420906365067) (lf 1144009973803499566) (lf 87420906365067) (lf 87420906365067)) (node (lf 16711622809) (lf 9372081014206750490710) (lf 16711622809) (lf 16711622809)) (node (lf 778273) (lf 7231862351899992031258) (lf 778273) (lf 778273)) (lf 3326245)) (node (node (lf 120409073885339) (lf 1117005968225271886) (lf 120409073885339) (lf 120409073885339)) (node (lf 96718788214909369626001440) (lf 6125057697579801018376) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 139104396091597) (lf 1125990074983792676) (lf 139104396091597) (lf 139104396091597)) (lf 3440993)) (node (node (lf 97318121824421) (lf 9297915701458217795608) (lf 97318121824421) (lf 97318121824421)) (node (lf 8634058124478159274122) (lf 8559928838321111941132) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69827109511223) (lf 134153707094086) (lf 69827109511223) (lf 69827109511223)) (lf 878297594512916496)) (node (node (lf 11879653521) (lf 9372080983420424912926) (lf 11879653521) (lf 11879653521)) (node (lf 134154714497220) (lf 8559982882616152113166) (lf 134154714497220) (lf 134154714497220)) (node (lf 139105067245757) (lf 8560235113882099269700) (lf 139105067245757) (lf 139105067245757)) (lf 900827138461597726)))) (node (node (node (node (lf 1188989885655154697) (lf 918826693899681832) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 12416622757) (lf 7896161319033439420456) (lf 12416622757) (lf 12416622757)) (node (lf 5973286937) (lf 108861181181966) (lf 5973286937) (lf 5973286937)) (node (lf 3449251) (lf 8560235117180634153034) (lf 3449251) (lf 3449251))) (node (node (lf 9731940489) (lf 981884785264377910) (lf 9731940489) (lf 9731940489)) (node (lf 8389107757) (lf 11006148641) (lf 8389107757) (lf 8389107757)) (node (lf 16577781959) (lf 135250265948186) (lf 16577781959) (lf 16577781959)) (lf 3375425)) (node (node (lf 86441664369572614550798350) (lf 1117012565295038554) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 116561924366530) (lf 107761266884616) (lf 116561924366530) (lf 116561924366530)) (node (lf 1974385) (lf 891803990382493734) (lf 1974385) (lf 1974385)) (lf 3285391)) (node (node (lf 8560118009301034107016) (lf 7822203199355556839452) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 52232104534087) (lf 9395650572) (lf 52232104534087) (lf 52232104534087)) (node (lf 2039929) (lf 137454792163436) (lf 2039929) (lf 2039929)) (lf 783715955561054232))) (node (node (node (lf 909811796654784651) (lf 918828892922937388) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 12416639143) (lf 8855337970971087274030) (lf 12416639143) (lf 12416639143)) (node (lf 138003407790235) (lf 7453367389375915655182) (lf 138003407790235) (lf 138003407790235)) (node (lf 3293455) (lf 9076861061328427384936) (lf 3293455) (lf 3293455))) (node (node (lf 14429708441) (lf 1144016570873266234) (lf 14429708441) (lf 14429708441)) (node (lf 4228341791) (lf 6051162634893771505672) (lf 4228341791) (lf 4228341791)) (node (lf 136905372803273) (lf 8560181047596826542106) (lf 136905372803273) (lf 136905372803273)) (lf 3342663)) (node (node (lf 160531650773029) (lf 8855139796094808195088) (lf 160531650773029) (lf 160531650773029)) (node (lf 57729259986953) (lf 1125974681821003784) (lf 57729259986953) (lf 57729259986953)) (node (lf 8255332403) (lf 8707773021182350671910) (lf 8255332403) (lf 8255332403)) (lf 3449251)) (node (node (lf 1062952877763625100) (lf 9298113862040845713436) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1974477) (lf 1107962482066341900) (lf 1974477) (lf 1974477)) (node (lf 68727731871803) (lf 1126008766681628722) (lf 68727731871803) (lf 68727731871803)) (lf 774708756574732316))) (node (node (node (lf 918820095555379338) (lf 927848737299611694) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3825541145) (lf 8855365006862502707272) (lf 3825541145) (lf 3825541145)) (node (lf 6376087639) (lf 9002956941965119864846) (lf 6376087639) (lf 6376087639)) (lf 3522845)) (node (node (lf 50029859676187) (lf 963882481382768716) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325167) (lf 7305550239107557474312) (lf 17114325167) (lf 17114325167)) (node (lf 15906726091) (lf 107763145932836) (lf 15906726091) (lf 15906726091)) (lf 3424597)) (node (node (lf 1035923583082487970) (lf 5829873772398985314328) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1663051) (lf 9076743914961557405704) (lf 1663051) (lf 1663051)) (node (lf 13724936101522781667380) (lf 108864805060676) (lf 13724936101522781667380) (lf 13724936101522781667380)) (lf 3383707)) (node (node (lf 3288702993) (lf 8855337962174994251806) (lf 3288702993) (lf 3288702993)) (node (lf 981902380739748034) (lf 9003074034455920082956) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 9372081034555501134010) (lf 1099008059235991602) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 1116982328255512604))) (node (node (node (lf 113811198828687) (lf 918833290969448500) (lf 113811198828687) (lf 113811198828687)) (node (lf 11585104751533025091610) (lf 639585922534457352) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 12987084340327049003040) (lf 9224110711864247484442) (lf 12987084340327049003040) (lf 12987084340327049003040)) (lf 3309863)) (node (node (lf 837756402579759242) (lf 963886879429279828) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1548473) (lf 7305649318299359805448) (lf 1548473) (lf 1548473)) (node (lf 1135039063399416012) (lf 8560181053094384680996) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3539297)) (node (node (lf 97318121824393) (lf 6641539521041959993372) (lf 97318121824393) (lf 97318121824393)) (node (lf 42336231399437) (lf 84671790792716) (lf 42336231399437) (lf 42336231399437)) (node (lf 13798732086666477846582) (lf 127556905664586) (lf 13798732086666477846582) (lf 13798732086666477846582)) (lf 900809545336029200)) (node (node (lf 32439284441139) (lf 9297942731852075089960) (lf 32439284441139) (lf 32439284441139)) (node (lf 12617996333166656897094) (lf 90169483231246) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 139105000063164) (lf 9076897070334237114436) (lf 139105000063164) (lf 139105000063164)) (lf 954852741804097566)))) (node (node (node (node (lf 110512261243017) (lf 963862690173468712) (lf 110512261243017) (lf 110512261243017)) (node (lf 134702859460773) (lf 8855401018067335692328) (lf 134702859460773) (lf 134702859460773)) (node (lf 67626206978123) (lf 129751902421006) (lf 67626206978123) (lf 67626206978123)) (node (lf 3383707) (lf 9224416983027188301898) (lf 3383707) (lf 3383707))) (node (node (lf 417819) (lf 1135007172595253302) (lf 417819) (lf 417819)) (node (lf 12685107357) (lf 1044926379994693665) (lf 12685107357) (lf 12685107357)) (node (lf 1908841) (lf 909811792090644506) (lf 1908841) (lf 1908841)) (lf 3506497)) (node (node (lf 105014032031887) (lf 1135039058432458864) (lf 105014032031887) (lf 105014032031887)) (node (lf 1468220762757857351) (lf 127552476479496) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16175177905) (lf 1098969576328544294) (lf 16175177905) (lf 16175177905)) (lf 3457393)) (node (node (lf 11068532865974057410572) (lf 7822239228152575868956) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 5302214671) (lf 115458116829196) (lf 5302214671) (lf 5302214671)) (node (lf 113643749955257345633878072) (lf 891820483057057842) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 878304192119652376))) (node (node (node (lf 42334217707533) (lf 981879287706239020) (lf 42334217707533) (lf 42334217707533)) (node (lf 135802505322663) (lf 9371900848231422787630) (lf 135802505322663) (lf 135802505322663)) (node (lf 137453651968154) (lf 9002893891570336563214) (lf 137453651968154) (lf 137453651968154)) (node (lf 3440913) (lf 9224480049914646020200) (lf 3440913) (lf 3440913))) (node (node (lf 14362591384) (lf 927851487487967304) (lf 14362591384) (lf 14362591384)) (node (lf 8523341879) (lf 7231754255613330292744) (lf 8523341879) (lf 8523341879)) (node (lf 1117024664621465768) (lf 9224281848650087874586) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3539273)) (node (node (lf 810742502202319010) (lf 8855193839290336739344) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 12101532535098123534344) (lf 8560172030501967134728) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16443662547) (lf 9076843010646034153510) (lf 16443662547) (lf 16443662547)) (lf 3187075)) (node (node (lf 105015105872015) (lf 9298239962830412316700) (lf 105015105872015) (lf 105015105872015)) (node (lf 1974417) (lf 9076680866765797359628) (lf 1974417) (lf 1974417)) (node (lf 114248065300118170422165562) (lf 1098989367538040882) (lf 114248065300118170422165562) (lf 114248065300118170422165562)) (lf 819744752848519196))) (node (node (node (lf 1171471) (lf 963877534318641198) (lf 1171471) (lf 1171471)) (node (lf 12416639145) (lf 9298239987019668127816) (lf 12416639145) (lf 12416639145)) (node (lf 8523604055) (lf 9076842997451894620174) (lf 8523604055) (lf 8523604055)) (lf 3473695)) (node (node (lf 6107160603) (lf 1135019267223158860) (lf 6107160603) (lf 6107160603)) (node (lf 516153) (lf 9002650693891923230728) (lf 516153) (lf 516153)) (node (lf 68727060930637) (lf 127554355527716) (lf 68727060930637) (lf 68727060930637)) (lf 3359063)) (node (node (lf 22542605918217) (lf 9297861658262689251352) (lf 22542605918217) (lf 22542605918217)) (node (lf 1486246156383649867) (lf 9224416946743304585224) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 139104664330421) (lf 129755526299716) (lf 139104664330421) (lf 139104664330421)) (lf 3506559)) (node (node (lf 7583703057) (lf 9298086841542593069086) (lf 7583703057) (lf 7583703057)) (node (lf 1744981) (lf 6051225688587089690638) (lf 1744981) (lf 1744981)) (node (lf 9372076526007534436538) (lf 1126035154961088562) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 756694358199435294))) (node (node (node (lf 927837191354318991) (lf 981883685752750132) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 137451705696443) (lf 1044909887320236040) (lf 137451705696443) (lf 137451705696443)) (node (lf 1990887) (lf 7305658335394219212826) (lf 1990887) (lf 1990887)) (lf 3375405)) (node (node (lf 981886983952621706) (lf 1117009266760155220) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1614019) (lf 9076536749378697986056) (lf 1614019) (lf 1614019)) (node (lf 1135039063399170220) (lf 9076843009546522525732) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3260771)) (node (node (lf 128104447402121) (lf 8855148809891132719132) (lf 128104447402121) (lf 128104447402121)) (node (lf 12249124504285601103884) (lf 8560027917512914272268) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 140204444672215) (lf 137452510462026) (lf 140204444672215) (lf 140204444672215)) (lf 954852740864573456)) (node (node (lf 3959873587) (lf 8855256902879259574312) (lf 3959873587) (lf 3959873587)) (node (lf 14430134471) (lf 9076536752677232869390) (lf 14430134471) (lf 14430134471)) (node (lf 115457138711704186634616894) (lf 8560199086184591867974) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 1080953531370700830))))) (node (node (node (node (node (lf 1597579) (lf 774711505823563816) (lf 1597579) (lf 1597579)) (node (lf 31339638579237) (lf 8855337967672552390696) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973401673) (lf 7305658328797149446158) (lf 5973401673) (lf 5973401673)) (node (lf 17114775742) (lf 9076743949046417866822) (lf 17114775742) (lf 17114775742))) (node (node (lf 10035244966473436872712) (lf 837769597188259894) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 4094124077) (lf 78073983025166) (lf 4094124077) (lf 4094124077)) (node (lf 1925283) (lf 107762474844186) (lf 1925283) (lf 1925283)) (lf 3359031)) (node (node (lf 10537361549) (lf 1080981569252753494) (lf 10537361549) (lf 10537361549)) (node (lf 46734412161093) (lf 7453232278088559411208) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523751471) (lf 115459861659686) (lf 8523751471) (lf 8523751471)) (lf 3309929)) (node (node (lf 128104447385737) (lf 7600815248872875294748) (lf 128104447385737) (lf 128104447385737)) (node (lf 130305886871693) (lf 7453232280287582666764) (lf 130305886871693) (lf 130305886871693)) (node (lf 140204310192311) (lf 137453047332946) (lf 140204310192311) (lf 140204310192311)) (lf 1116982327450206224))) (node (node (node (lf 900812294652559497) (lf 1134999476013858856) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 31339772796967) (lf 9372080988917983051816) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626072694811) (lf 891790796242960398) (lf 67626072694811) (lf 67626072694811)) (node (lf 3178765) (lf 9224480033421971603530) (lf 3178765) (lf 3178765))) (node (node (lf 14295670937) (lf 954865386523361338) (lf 14295670937) (lf 14295670937)) (node (lf 12684992669) (lf 13556596769) (lf 12684992669) (lf 12684992669)) (node (lf 1621361844068098120) (lf 1107970178647736346) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3227973)) (node (node (lf 270361) (lf 1144052854756982908) (lf 270361) (lf 270361)) (node (lf 1035941177416278210) (lf 891787497708077064) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 8255348851) (lf 8560172046994641551398) (lf 8255348851) (lf 8255348851)) (lf 3277173)) (node (node (lf 130304812884133) (lf 9298077833243826683932) (lf 130304812884133) (lf 130304812884133)) (node (lf 113813078204559) (lf 137448349712396) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905708437736) (lf 1098986069003108402) (lf 136905708437736) (lf 136905708437736)) (lf 981874339165716504))) (node (node (node (lf 86321394720907) (lf 810743601377476654) (lf 86321394720907) (lf 86321394720907)) (node (lf 3825655861) (lf 8855392018564662329398) (lf 3825655861) (lf 3825655861)) (node (lf 6241869853) (lf 9076689875064563744782) (lf 6241869853) (lf 6241869853)) (lf 3424537)) (node (node (lf 1261056277933719577) (lf 1080973874818842696) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12819325103) (lf 9002641686692668473352) (lf 12819325103) (lf 12819325103)) (node (lf 893035) (lf 9224470999834437779482) (lf 893035) (lf 893035)) (lf 3342667)) (node (node (lf 30239724216359) (lf 8043681215233716191248) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490512009) (lf 9224263824355973709832) (lf 13490512009) (lf 13490512009)) (node (lf 66528306159669) (lf 13556596786) (lf 66528306159669) (lf 66528306159669)) (lf 3391869)) (node (node (lf 104465350049934) (lf 7600815249972386922526) (lf 104465350049934) (lf 104465350049934)) (node (lf 6107603027) (lf 9076689873965052117004) (lf 6107603027) (lf 6107603027)) (node (lf 140204713140411) (lf 1098993765584617522) (lf 140204713140411) (lf 140204713140411)) (lf 927831143905607708))) (node (node (node (lf 1216014782356914191) (lf 1116988376039227438) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 16711622837) (lf 9298122900026426048596) (lf 16711622837) (lf 16711622837)) (node (lf 778333) (lf 9224480000436622770190) (lf 778333) (lf 778333)) (lf 3227941)) (node (node (lf 120407194837147) (lf 981897979403911246) (lf 120407194837147) (lf 120407194837147)) (node (lf 1056825) (lf 7305604282303086018568) (lf 1056825) (lf 1056825)) (node (lf 13429734148749316948012) (lf 891802890870865956) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3318163)) (node (node (lf 26940786647049) (lf 9297870665461944008728) (lf 26940786647049) (lf 26940786647049)) (node (lf 8043708269824413548682) (lf 639588116256112652) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1135043461982617780) (lf 115462009143366) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 756694357259911184)) (node (node (lf 11879686313) (lf 9298122870339612098590) (lf 11879686313) (lf 11879686313)) (node (lf 14295916741) (lf 7305604285601620901902) (lf 14295916741) (lf 14295916741)) (node (lf 114852675792889672121417788) (lf 9076689904751377694788) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 837759151492251678)))) (node (node (node (node (lf 40133852274697) (lf 819747502097350696) (lf 40133852274697) (lf 40133852274697)) (node (lf 11363464596172608782372) (lf 8855364989270316662824) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 8120901717) (lf 9224119712466432475150) (lf 8120901717) (lf 8120901717)) (node (lf 1056881) (lf 9224416980828165046342) (lf 1056881) (lf 1056881))) (node (node (lf 9731956877) (lf 927848737836482614) (lf 9731956877) (lf 9731956877)) (node (lf 4094074909) (lf 84671052791834) (lf 4094074909) (lf 4094074909)) (node (lf 16577798375) (lf 127553684439066) (lf 16577798375) (lf 16577798375)) (lf 3391803)) (node (node (lf 103364630364300) (lf 1144031964036055126) (lf 103364630364300) (lf 103364630364300)) (node (lf 954875284611965122) (lf 9002758780282980319240) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1648386740367212622) (lf 135251071254566) (lf 1648386740367212622) (lf 1648386740367212622)) (lf 3309933)) (node (node (lf 8560081976655523119240) (lf 6862963500321660567580) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 130305886822541) (lf 9002758782482003574796) (lf 130305886822541) (lf 130305886822541)) (node (lf 9150697582724241866934) (lf 137454523727976) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 734173610880778264))) (node (node (node (lf 10403045515) (lf 819749701120606252) (lf 10403045515) (lf 10403045515)) (node (lf 65425170161703) (lf 7527172396562072010796) (lf 65425170161703) (lf 65425170161703)) (node (lf 138003407855819) (lf 1098956382189010958) (lf 138003407855819) (lf 138003407855819)) (node (lf 3162383) (lf 9076897078030818508882) (lf 3162383) (lf 3162383))) (node (node (lf 14228553880) (lf 1080971125435793466) (lf 14228553880) (lf 14228553880)) (node (lf 1564735) (lf 16509747233) (lf 1564735) (lf 1564735)) (node (lf 136905372803303) (lf 9076680874462378754074) (lf 136905372803303) (lf 136905372803303)) (lf 3211591)) (node (node (lf 1351717) (lf 7379400270195359711248) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 1062924286098292744) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986896979) (lf 8560181054193896308774) (lf 7986896979) (lf 7986896979)) (lf 3375481)) (node (node (lf 1062952877965025444) (lf 9298086840443081441308) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1974479) (lf 1044912086343630860) (lf 1974479) (lf 1974479)) (node (lf 136905574121656) (lf 1044943972181000242) (lf 136905574121656) (lf 136905574121656)) (lf 1144003925751349272))) (node (node (node (lf 112711552868493) (lf 900827139535339566) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825639465) (lf 9372062984415078187066) (lf 3825639465) (lf 3825639465)) (node (lf 8389369933) (lf 8707773007988211138574) (lf 8389369933) (lf 8389369933)) (lf 3391773)) (node (node (lf 1515673) (lf 1144024267454660680) (lf 1515673) (lf 1515673)) (node (lf 12819292319) (lf 78074452492296) (lf 12819292319) (lf 12819292319)) (node (lf 876619) (lf 7231871364596804927524) (lf 876619) (lf 876619)) (lf 3277139)) (node (node (lf 100617059377319) (lf 8855391997673941401616) (lf 100617059377319) (lf 100617059377319)) (node (lf 128106595131529) (lf 9076707886164538376200) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727329169461) (lf 16375513138) (lf 68727329169461) (lf 68727329169461)) (lf 3506557)) (node (node (lf 3288719377) (lf 7600878300367170224158) (lf 3288719377) (lf 3288719377)) (node (lf 7718264915) (lf 8707809035685718540300) (lf 7718264915) (lf 7718264915)) (node (lf 140204578791643) (lf 1099005860212703282) (lf 140204578791643) (lf 140204578791643)) (lf 963859940924637212))) (node (node (node (lf 96217938927759) (lf 819754099167117364) (lf 96217938927759) (lf 96217938927759)) (node (lf 9150418326558640242840) (lf 9372081028500401651824) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 761945) (lf 7305649328194964455450) (lf 761945) (lf 761945)) (lf 3162407)) (node (node (lf 102815008776331) (lf 1135020366734786638) (lf 102815008776331) (lf 102815008776331)) (node (lf 1564861) (lf 90169080578056) (lf 1564861) (lf 1564861)) (node (lf 139104396091565) (lf 8560172045895129923620) (lf 139104396091565) (lf 139104396091565)) (lf 3473761)) (node (node (lf 101716168335525) (lf 7822320290746845429784) (lf 101716168335525) (lf 101716168335525)) (node (lf 1679437) (lf 8707502790911056789516) (lf 1679437) (lf 1679437)) (node (lf 66528440148023) (lf 135253218738246) (lf 66528440148023) (lf 66528440148023)) (lf 810737552788455440)) (node (node (lf 16174686377) (lf 6715398561528040243240) (lf 16174686377) (lf 16174686377)) (node (lf 1761367) (lf 9002704740385986658318) (lf 1761367) (lf 1761367)) (node (lf 139105067180221) (lf 9076843027138708570180) (lf 139105067180221) (lf 139105067180221)) (lf 918823944785068062)))) (node (node (node (node (lf 1188989886728896521) (lf 927833893154439208) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 134702591025317) (lf 8855392010868080934952) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120901657) (lf 111060204470286) (lf 8120901657) (lf 8120901657)) (node (lf 3482023) (lf 8707809069770579001418) (lf 3482023) (lf 3482023))) (node (node (lf 11879456909) (lf 1080963977066709046) (lf 11879456909) (lf 11879456909)) (node (lf 8389107741) (lf 11006910500) (lf 8389107741) (lf 8389107741)) (node (lf 16577781927) (lf 137449289236506) (lf 16577781927) (lf 16577781927)) (lf 3408193)) (node (node (lf 10551960982613844549646) (lf 1135026963804553306) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1630279) (lf 108860778528776) (lf 1630279) (lf 1630279)) (node (lf 7584194665) (lf 909818389160411174) (lf 7584194665) (lf 7584194665)) (lf 3309935)) (node (node (lf 1417261) (lf 7895990175650529263644) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 107761535320076) (lf 5302214727) (lf 5302214727)) (node (lf 66528440393833) (lf 135256305746036) (lf 66528440393833) (lf 66528440393833)) (lf 810737553325326360))) (node (node (node (lf 1155085) (lf 927836092177694764) (lf 1155085) (lf 1155085)) (node (lf 135802102669479) (lf 9298059828740921819182) (lf 135802102669479) (lf 135802102669479)) (node (lf 137453652033738) (lf 7748515294555805351950) (lf 137453652033738) (lf 137453652033738)) (node (lf 3326223) (lf 9224435013918372233320) (lf 3326223) (lf 3326223))) (node (node (lf 14429905049) (lf 918844286085726280) (lf 14429905049) (lf 14429905049)) (node (lf 8523341883) (lf 6124949611188743929864) (lf 8523341883) (lf 8523341883)) (node (lf 136905372803241) (lf 9002902905366661087258) (lf 136905372803241) (lf 136905372803241)) (lf 3424585)) (node (node (lf 160532187643941) (lf 6198817656675055681552) (lf 160532187643941) (lf 160532187643941)) (node (lf 48933166948361) (lf 7305793433487435923464) (lf 48933166948361) (lf 48933166948361)) (node (lf 7718199347) (lf 9224281855247157641254) (lf 7718199347) (lf 7718199347)) (lf 3473785)) (node (node (lf 1433647) (lf 9371900838335818137628) (lf 1433647) (lf 1433647)) (node (lf 1679505) (lf 1125976880844259340) (lf 1679505) (lf 1679505)) (node (lf 69827243696219) (lf 945866977925742642) (lf 69827243696219) (lf 69827243696219)) (lf 783715955829489692))) (node (node (node (lf 918828891648401546) (lf 954858789453594670) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8120639529) (lf 9298086864632337252424) (lf 8120639529) (lf 8120639529)) (node (lf 6376087631) (lf 9224317870850037137422) (lf 6376087631) (lf 6376087631)) (lf 3359007)) (node (node (lf 6107144219) (lf 981896879892283468) (lf 6107144219) (lf 6107144219)) (node (lf 17114325151) (lf 7453124191697502322696) (lf 17114325151) (lf 17114325151)) (node (lf 16846250187) (lf 108862657576996) (lf 16846250187) (lf 16846250187)) (lf 3473749)) (node (node (lf 1035927981128999074) (lf 6862891440528599253016) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 50033081294923) (lf 8707908112678497615880) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104933028053) (lf 111063828348996) (lf 139104933028053) (lf 139104933028053)) (lf 3408255)) (node (node (lf 7583703085) (lf 9298059819944828796958) (lf 7583703085) (lf 7583703085)) (node (lf 1089988771796639938) (lf 9076861010750892507148) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 9372081034555501002938) (lf 1108015258624950322) (lf 9372081034555501002938) (lf 9372081034555501002938)) (lf 1134996726765027356))) (node (node (node (lf 783713206245908618) (lf 927840490224205876) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 138001394393243) (lf 738665108095639560) (lf 138001394393243) (lf 138001394393243)) (node (lf 942187) (lf 91269800181786) (lf 942187) (lf 942187)) (lf 3326247)) (node (node (lf 981871590655615114) (lf 981901277938794580) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1548465) (lf 7453223270889304653832) (lf 1548465) (lf 1548465)) (node (lf 1135039063399415980) (lf 8707773020082839044132) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3162467)) (node (node (lf 128104984289447) (lf 6715326497336932417564) (lf 128104984289447) (lf 128104984289447)) (node (lf 59928551710733) (lf 7305604284502109274124) (lf 59928551710733) (lf 59928551710733)) (node (lf 13798705064518622036022) (lf 129755928952906) (lf 13798705064518622036022) (lf 13798705064518622036022)) (lf 918823943845543952)) (node (node (lf 3691421747) (lf 9371729708147047514152) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856315822162) (lf 738668407570071566) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 139104597409980) (lf 9224471022924181962820) (lf 139104597409980) (lf 139104597409980)) (lf 954870333990141982)))) (node (node (node (node (lf 92369178460297) (lf 981877088682983464) (lf 92369178460297) (lf 92369178460297)) (node (lf 16443220149) (lf 9150548923247225389096) (lf 16443220149) (lf 16443220149)) (node (lf 51133398212635) (lf 134149948997646) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178761) (lf 9003074068540780544074) (lf 3178761) (lf 3178761))) (node (node (lf 679963) (lf 1144014371850010678) (lf 679963) (lf 679963)) (node (lf 16980091067) (lf 409633) (lf 16980091067) (lf 16980091067)) (node (lf 66528037642313) (lf 945840589646479386) (lf 66528037642313) (lf 66528037642313)) (lf 3522881)) (node (node (lf 12819095695) (lf 1135039060579942512) (lf 12819095695) (lf 12819095695)) (node (lf 179225630408775) (lf 134149546344456) (lf 179225630408775) (lf 179225630408775)) (node (lf 16175145137) (lf 1107976775717503014) (lf 16175145137) (lf 16175145137)) (lf 3482023)) (node (node (lf 97318390243469) (lf 8855256896282189807644) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302181903) (lf 127552744914956) (lf 5302181903) (lf 5302181903)) (node (lf 136905775554793) (lf 909834881834975282) (lf 136905775554793) (lf 136905775554793)) (lf 900809545872900120))) (node (node (node (lf 42334217805837) (lf 1080958479508570156) (lf 42334217805837) (lf 42334217805837)) (node (lf 16577454263) (lf 9298122879135705120814) (lf 16577454263) (lf 16577454263)) (node (lf 1126020317460381850) (lf 9076680867865308987406) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3457297) (lf 9224480056511715786868) (lf 3457297) (lf 3457297))) (node (node (lf 14362787992) (lf 954873083104755784) (lf 14362787992) (lf 14362787992)) (node (lf 4228243487) (lf 7305541231908302716936) (lf 4228243487) (lf 4228243487)) (node (lf 1080992019110232232) (lf 9002956948562189631514) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3162443)) (node (node (lf 94569275629730) (lf 9297942718657935556624) (lf 94569275629730) (lf 94569275629730)) (node (lf 13490512069) (lf 8707745983091911983112) (lf 13490512069) (lf 13490512069)) (node (lf 16846348531) (lf 9076897053841562697766) (lf 16846348531) (lf 16846348531)) (lf 3219847)) (node (node (lf 855780697969049742) (lf 9372026939125384740892) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1080977173958426768) (lf 7748524300655548481548) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 114248139087094465260372026) (lf 1107996566926999602) (lf 114248139087094465260372026) (lf 114248139087094465260372026)) (lf 900809546141335580))) (node (node (node (lf 25840603766799) (lf 981880387217866798) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639129) (lf 9372062992111659581512) (lf 12416639129) (lf 12416639129)) (node (lf 6376054815) (lf 9224416950041839468558) (lf 6376054815) (lf 6376054815)) (lf 3490079)) (node (node (lf 50031738740763) (lf 1135019269370642508) (lf 50031738740763) (lf 50031738740763)) (node (lf 1056831) (lf 9076437670186895654920) (lf 1056831) (lf 1056831)) (node (lf 68727060930605) (lf 129753378816036) (lf 68727060930605) (lf 68727060930605)) (lf 3424599)) (node (node (lf 57727112241189) (lf 6641539518842936737816) (lf 57727112241189) (lf 57727112241189)) (node (lf 1486246157188956235) (lf 9224470989938833129480) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1135043461982863572) (lf 134153572876356) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 3539327)) (node (node (lf 11879702701) (lf 7896161313535881281566) (lf 11879702701) (lf 11879702701)) (node (lf 64327135158341) (lf 6125012664882062114830) (lf 64327135158341) (lf 64327135158341)) (node (lf 2072701) (lf 7453376426261984362564) (lf 2072701) (lf 2072701)) (lf 774708756708950046))) (node (node (node (lf 927837191354310794) (lf 1080962877555081268) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 137451571470490) (lf 9395511308) (lf 137451571470490) (lf 137451571470490)) (node (lf 1892547) (lf 7748380193164053757978) (lf 1892547) (lf 1892547)) (lf 3277107)) (node (node (lf 1286173) (lf 1135023665269669972) (lf 1286173) (lf 1286173)) (node (lf 1630403) (lf 91268592222216) (lf 1630403) (lf 1630403)) (node (lf 8523751531) (lf 11140481062) (lf 8523751531) (lf 8523751531)) (lf 3309923)) (node (node (lf 97318121808009) (lf 9150296715071022415900) (lf 97318121808009) (lf 97318121808009)) (node (lf 13758980293) (lf 8707601870102859120652) (lf 13758980293) (lf 13758980293)) (node (lf 140204444672183) (lf 127557442535506) (lf 140204444672183) (lf 140204444672183)) (lf 963859940119330832)) (node (node (lf 63225878470707) (lf 9297978760649094119464) (lf 63225878470707) (lf 63225878470707)) (node (lf 16577650899) (lf 9224110705267177717774) (lf 16577650899) (lf 16577650899)) (node (lf 140204578889919) (lf 8707773038774536716358) (lf 140204578889919) (lf 140204578889919)) (lf 1116982328389730334))))) (node (node (node (node (node (lf 13020446858) (lf 783718705078321192) (lf 13020446858) (lf 13020446858)) (node (lf 33538661834789) (lf 9298059825442386935848) (lf 33538661834789) (lf 33538661834789)) (node (lf 8120901719) (lf 7453232281387094294542) (lf 8120901719) (lf 8120901719)) (node (lf 1056895) (lf 9224317901636362715206) (lf 1056895) (lf 1056895))) (node (node (lf 10035244966473436856328) (lf 900819991971561526) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 4094124061) (lf 1098956383061966862) (lf 4094124061) (lf 4094124061)) (node (lf 1990819) (lf 108861986488346) (lf 1990819) (lf 1990819)) (lf 3424567)) (node (node (lf 12684861595) (lf 1080981571400237142) (lf 12684861595) (lf 12684861595)) (node (lf 178125984563269) (lf 7748380183268449107976) (lf 178125984563269) (lf 178125984563269)) (node (lf 7583948847) (lf 127554489745446) (lf 7583948847) (lf 7583948847)) (lf 3342697)) (node (node (lf 128105521160329) (lf 7822176177757792567324) (lf 128105521160329) (lf 128105521160329)) (node (lf 15906480325) (lf 7748380185467472363532) (lf 15906480325) (lf 15906480325)) (node (lf 9372063017957968363734) (lf 129757942218856) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 1134996725959720976))) (node (node (node (lf 9597722763) (lf 1144006675268616232) (lf 9597722763) (lf 9597722763)) (node (lf 65424767508519) (lf 7527055302971760164908) (lf 65424767508519) (lf 65424767508519)) (node (lf 67626072629275) (lf 909805195020877838) (lf 67626072629275) (lf 67626072629275)) (node (lf 3244301) (lf 8707908153360427843666) (lf 3244301) (lf 3244301))) (node (node (lf 14295670941) (lf 963872585778118714) (lf 14295670941) (lf 14295670941)) (node (lf 16980091053) (lf 14093533217) (lf 16980091053) (lf 16980091053)) (node (lf 1621361844068098088) (lf 1125984577425653786) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3293509)) (node (node (lf 270353) (lf 1144052856904466556) (lf 270353) (lf 270353)) (node (lf 1035945575462789314) (lf 909801896485994504) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852679251) (lf 9076680881059448520742) (lf 7852679251) (lf 7852679251)) (lf 3211639)) (node (node (lf 130303739076749) (lf 7822347314543632957468) (lf 130303739076749) (lf 130303739076749)) (node (lf 113813011087502) (lf 882782497342373900) (lf 113813011087502) (lf 113813011087502)) (node (lf 1121531563521933496) (lf 1107993268392067122) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 1080953530968047640))) (node (node (node (lf 95118293049483) (lf 819750800632234030) (lf 95118293049483) (lf 95118293049483)) (node (lf 3825655849) (lf 9298113876334496874550) (lf 3825655849) (lf 3825655849)) (node (lf 6241820749) (lf 9224263827654508593166) (lf 6241820749) (lf 6241820749)) (lf 3473689)) (node (node (lf 10330573028833030774792) (lf 1117002669690388552) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819325087) (lf 5682236760618164142088) (lf 12819325087) (lf 12819325087)) (node (lf 8255283307) (lf 9224480007033692536858) (lf 8255283307) (lf 8255283307)) (lf 3375437)) (node (node (lf 161631296618535) (lf 8855337954478412857360) (lf 161631296618535) (lf 161631296618535)) (node (lf 128106595147913) (lf 8560199052099731406856) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727597867093) (lf 14093533234) (lf 68727597867093) (lf 68727597867093)) (lf 3416479)) (node (node (lf 1450033) (lf 7895963155152276619294) (lf 1450033) (lf 1450033)) (node (lf 7718215763) (lf 9224263826554996965388) (lf 7718215763) (lf 7718215763)) (node (lf 139105067229403) (lf 1108000964973576242) (lf 139105067229403) (lf 139105067229403)) (lf 927848736091652124))) (node (node (node (lf 1216014783430656015) (lf 1135002774548742190) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12416524441) (lf 9298239993616737894484) (lf 12416524441) (lf 12416524441)) (node (lf 778329) (lf 90170288537626) (lf 778329) (lf 778329)) (lf 3260709)) (node (node (lf 102814874558603) (lf 1080977171206242382) (lf 102814874558603) (lf 102814874558603)) (node (lf 401441) (lf 8559982879317617229832) (lf 401441) (lf 401441)) (node (lf 13429788191944845393964) (lf 1044925280483164196) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3375457)) (node (node (lf 57727112224777) (lf 7822176175558769311768) (lf 57727112224777) (lf 57727112224777)) (node (lf 8634004080183119200394) (lf 7305550241306580729868) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023543) (lf 127556637229126) (lf 2023543) (lf 2023543)) (lf 774708755769425936)) (node (node (lf 11879686289) (lf 9371909846634584522782) (lf 11879686289) (lf 11879686289)) (node (lf 16443416787) (lf 7453178238191565750286) (lf 16443416787) (lf 16443416787)) (node (lf 114852675792886373586534460) (lf 9224263857341322543172) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 878304192522305566)))) (node (node (node (node (lf 40134926016521) (lf 837761900606865448) (lf 40134926016521) (lf 40134926016521)) (node (lf 11363716799950966136882) (lf 9298086847040151207976) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5973385241) (lf 9529868302) (lf 5973385241) (lf 5973385241)) (node (lf 3318163) (lf 9224434995226674561094) (lf 3318163) (lf 3318163))) (node (node (lf 9731956873) (lf 954863187500105782) (lf 9731956873) (lf 9731956873)) (node (lf 8389107765) (lf 891797397272313882) (lf 8389107765) (lf 8389107765)) (node (lf 15638257863) (lf 129752707727386) (lf 15638257863) (lf 15638257863)) (lf 3506491)) (node (node (lf 1302559) (lf 1080983768276009050) (lf 1302559) (lf 1302559)) (node (lf 112163609419970) (lf 9076545756577952743432) (lf 112163609419970) (lf 112163609419970)) (node (lf 1648379043382935598) (lf 137450094542886) (lf 1648379043382935598) (lf 1648379043382935598)) (lf 3211631)) (node (node (lf 8560118005452542083208) (lf 9297933718055750565916) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1062962225558880396) (lf 9076545758776975998988) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9372063017957162926262) (lf 134156257230956) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 756694357796782104))) (node (node (node (lf 13624270987) (lf 837764099630121004) (lf 13624270987) (lf 13624270987)) (node (lf 11437512784544570728498) (lf 7600977387255553949740) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 120410684874907) (lf 1107963581577969678) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211535) (lf 9224471030620763357266) (lf 3211535) (lf 3211535))) (node (node (lf 14228553884) (lf 1116994973108994106) (lf 14228553884) (lf 14228553884)) (node (lf 4228341815) (lf 16778215457) (lf 4228341815) (lf 4228341815)) (node (lf 136904835915977) (lf 9224254827052323602458) (lf 136904835915977) (lf 136904835915977)) (lf 3227975)) (node (node (lf 29140078370853) (lf 7600761199080276983824) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259987013) (lf 1098953083654127624) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986896947) (lf 9076689888258703278118) (lf 7986896947) (lf 7986896947)) (lf 3408249)) (node (node (lf 1062946280693858444) (lf 7896161312436369653788) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1695889) (lf 1062926485121548300) (lf 1695889) (lf 1695889)) (node (lf 2056315) (lf 1098987168514752562) (lf 2056315) (lf 2056315)) (lf 734173611149213724))) (node (node (node (lf 112711552966797) (lf 918829992434565166) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825639449) (lf 8855355999663247949896) (lf 3825639449) (lf 3825639449)) (node (lf 6241755165) (lf 9076707889463073259534) (lf 6241755165) (lf 6241755165)) (lf 3473693)) (node (node (lf 1269787) (lf 927853684363739212) (lf 1269787) (lf 1269787)) (node (lf 17114325175) (lf 639585917232857096) (lf 17114325175) (lf 17114325175)) (node (lf 8255266891) (lf 8707610890496253411364) (lf 8255266891) (lf 8255266891)) (lf 3293523)) (node (node (lf 127005875314855) (lf 9298113855443775946768) (lf 127005875314855) (lf 127005875314855)) (node (lf 15638012041) (lf 9224281838754483224584) (lf 15638012041) (lf 15638012041)) (node (lf 13724936103172250681396) (lf 16509747250) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3539325)) (node (node (lf 7583703087) (lf 9297978755151535980574) (lf 7583703087) (lf 7583703087)) (node (lf 12470512453668972429395) (lf 8707908114877520871436) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 140204578660539) (lf 1108013059601662002) (lf 140204578660539) (lf 140204578660539)) (lf 981874339434151964))) (node (node (node (lf 113810124972175) (lf 837768497676632116) (lf 113810124972175) (lf 113810124972175)) (node (lf 67623924949019) (lf 630578723279699976) (lf 67623924949019) (lf 67623924949019)) (node (lf 1056857) (lf 7748371185964799000602) (lf 1056857) (lf 1056857)) (lf 3211559)) (node (node (lf 120407194820747) (lf 1135020368882270286) (lf 120407194820747) (lf 120407194820747)) (node (lf 1564857) (lf 738665109035188232) (lf 1564857) (lf 1564857)) (node (lf 132507057627309) (lf 8707745998485074772004) (lf 132507057627309) (lf 132507057627309)) (lf 3490145)) (node (node (lf 92919941079177) (lf 9298059816646293913624) (lf 92919941079177) (lf 92919941079177)) (node (lf 51132458688581) (lf 9076437672385918910476) (lf 51132458688581) (lf 51132458688581)) (node (lf 69826975031351) (lf 137452242026566) (lf 69826975031351) (lf 69826975031351)) (lf 819744752043212816)) (node (node (lf 16174686353) (lf 7379481348182792060968) (lf 16174686353) (lf 16174686353)) (node (lf 48934106587207) (lf 9224065669270903930894) (lf 48934106587207) (lf 48934106587207)) (node (lf 139105000128748) (lf 9224416979728653418564) (lf 139105000128748) (lf 139105000128748)) (lf 918841536971112478)))) (node (node (node (node (lf 1188989886728962057) (lf 927848736896958504) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 16443187381) (lf 9298113868637915480104) (lf 16443187381) (lf 16443187381)) (node (lf 1794139) (lf 115458251046926) (lf 1794139) (lf 1794139)) (node (lf 3514795) (lf 8707908148962381332554) (lf 3514795) (lf 3514795))) (node (node (lf 11879456905) (lf 1080971125167358006) (lf 11879456905) (lf 11879456905)) (node (lf 12685107381) (lf 945846087204503585) (lf 12685107381) (lf 12685107381)) (node (lf 15503777959) (lf 882790193923768346) (lf 15503777959) (lf 15503777959)) (lf 3440961)) (node (node (lf 10671579279) (lf 1144034163059310682) (lf 10671579279) (lf 10671579279)) (node (lf 47834058006599) (lf 111059801817096) (lf 47834058006599) (lf 47834058006599)) (node (lf 13577380161132188991536) (lf 945847186716246054) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3375473)) (node (node (lf 33538124849165) (lf 9297942725255005323292) (lf 33538124849165) (lf 33538124849165)) (node (lf 43435743043599) (lf 108861046964236) (lf 43435743043599) (lf 43435743043599)) (node (lf 113643749955258445950812216) (lf 137455329034356) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 819744752580083736))) (node (node (node (lf 24740957921293) (lf 954857689941966892) (lf 24740957921293) (lf 24740957921293)) (node (lf 16577405111) (lf 9298086850338686091310) (lf 16577405111) (lf 16577405111)) (node (lf 120410617757850) (lf 8560172033800502018062) (lf 120410617757850) (lf 120410617757850)) (node (lf 3375377) (lf 9076897090125446414440) (lf 3375377) (lf 3375377))) (node (node (lf 14429905055) (lf 918844288233209928) (lf 14429905055) (lf 14429905055)) (node (lf 4228309039) (lf 76974940848136) (lf 4228309039) (lf 4228309039)) (node (lf 136904835670185) (lf 9076689881661633511450) (lf 136904835670185) (lf 136904835670185)) (lf 3457353)) (node (node (lf 160532187676709) (lf 7379454313390888255504) (lf 160532187676709) (lf 160532187676709)) (node (lf 57729259970569) (lf 7453367386077380771848) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577896691) (lf 8560235097389424853030) (lf 16577896691) (lf 16577896691)) (lf 3506553)) (node (node (lf 3154436111) (lf 8855401011470265925660) (lf 3154436111) (lf 3154436111)) (node (lf 1974473) (lf 7305793435686459179020) (lf 1974473) (lf 1974473)) (node (lf 69827243499579) (lf 1044946171204288562) (lf 69827243499579) (lf 69827243499579)) (lf 878297595318222876))) (node (node (node (lf 918828892453707914) (lf 954870335063883822) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8120639513) (lf 9298113886230101524552) (lf 8120639513) (lf 8120639513)) (node (lf 6376087583) (lf 8707908115977032499214) (lf 6376087583) (lf 6376087583)) (lf 3408159)) (node (node (lf 50031738724379) (lf 1080976071694614604) (lf 50031738724379) (lf 50031738724379)) (node (lf 9371806279240076607646) (lf 7748272096877392019464) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 137454793089226) (lf 111061680865316) (lf 137454793089226) (lf 137454793089226)) (lf 3490133)) (node (node (lf 1035927981531652258) (lf 8043483061248158040088) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 58829174317131) (lf 9003056017858387312648) (lf 58829174317131) (lf 58829174317131)) (node (lf 139104933028021) (lf 115461874925636) (lf 139104933028021) (lf 139104933028021)) (lf 3441023)) (node (node (lf 3288670225) (lf 7896134291938117009438) (lf 3288670225) (lf 3288670225)) (node (lf 1089990970819895490) (lf 9076897039547911536652) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 9372081034554964132026) (lf 1108019656671526962) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 1144003926019784732))) (node (node (node (lf 927828394321764490) (lf 954862087988478004) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 138001528610971) (lf 747672307484598280) (lf 138001528610971) (lf 138001528610971)) (node (lf 23757471850) (lf 747682203894595610) (lf 23757471850) (lf 23757471850)) (lf 3424553)) (node (node (lf 981886983952629915) (lf 1080980469741125716) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1515697) (lf 8560027915313891016712) (lf 1515697) (lf 1515697)) (node (lf 1080994218401956012) (lf 9002956954059747770404) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3195235)) (node (node (lf 101716168335497) (lf 7822131141761518780444) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928551661581) (lf 9224065668171392303116) (lf 59928551661581) (lf 59928551661581)) (node (lf 13798732086116386258998) (lf 134153975529546) (lf 13798732086116386258998) (lf 13798732086116386258998)) (lf 927831143100301328)) (node (node (lf 3959857203) (lf 7379517376979811090472) (lf 3959857203) (lf 3959857203)) (node (lf 12618104422856315822150) (lf 8560027918612425900046) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 2089087) (lf 9224480030123436720196) (lf 2089087) (lf 2089087)) (lf 963859941058854942)))) (node (node (node (node (lf 109961364504713) (lf 1080956280485314600) (lf 109961364504713) (lf 109961364504713)) (node (lf 16443154597) (lf 9298122875837170237480) (lf 16443154597) (lf 16443154597)) (node (lf 67626341195851) (lf 135249460641806) (lf 67626341195851) (lf 67626341195851)) (node (lf 3211529) (lf 9224434997425697816650) (lf 3211529) (lf 3211529))) (node (node (lf 679987) (lf 900822190994817082) (lf 679987) (lf 679987)) (node (lf 12685058221) (lf 13153894433) (lf 12685058221) (lf 12685058221)) (node (lf 66528037642281) (lf 1044919782925025306) (lf 66528037642281) (lf 66528037642281)) (lf 3547567)) (node (node (lf 104464276209806) (lf 1144046257687216240) (lf 104464276209806) (lf 104464276209806)) (node (lf 179226167279687) (lf 135249057988616) (lf 179226167279687) (lf 179226167279687)) (node (lf 132506990739632) (lf 1125991174495420454) (lf 132506990739632) (lf 132506990739632)) (lf 3506545)) (node (node (lf 130304007577765) (lf 9297996768450533867548) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893198023) (lf 129751768203276) (lf 13893198023) (lf 13893198023)) (node (lf 136905775554745) (lf 945863679390810162) (lf 136905775554745) (lf 136905775554745)) (lf 918823944382414872))) (node (node (node (lf 1207006483456327693) (lf 1116987276527599660) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 16577388711) (lf 9298239972726016966702) (lf 16577388711) (lf 16577388711)) (node (lf 6241869909) (lf 9224254820455253835790) (lf 6241869909) (lf 6241869909)) (lf 3490065)) (node (node (lf 14362787998) (lf 963880282359513160) (lf 14362787998) (lf 14362787998)) (node (lf 8523341871) (lf 7748263089678137262088) (lf 8523341871) (lf 8523341871)) (node (lf 1117020816129196200) (lf 9076743924857162055706) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3195211)) (node (node (lf 98967322140834) (lf 7527082309176361648144) (lf 98967322140834) (lf 98967322140834)) (node (lf 128106595147973) (lf 9002893888271801679880) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577880275) (lf 9224480013630762303526) (lf 16577880275) (lf 16577880275)) (lf 3244411)) (node (node (lf 104465417232550) (lf 9372080982320913285148) (lf 104465417232550) (lf 104465417232550)) (node (lf 1728595) (lf 8560181039900245147660) (lf 1728595) (lf 1728595)) (node (lf 140204713140467) (lf 1126010965704917042) (lf 140204713140467) (lf 140204713140467)) (lf 900827138327379996))) (node (node (node (lf 43432789811215) (lf 981891932828155950) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622839) (lf 9298113888429124780108) (lf 16711622839) (lf 16711622839)) (node (lf 8523604047) (lf 9224434964440348983310) (lf 8523604047) (lf 8523604047)) (lf 3522847)) (node (node (lf 6107389979) (lf 1144026466477916236) (lf 6107389979) (lf 6107389979)) (node (lf 499745) (lf 9224011622776840503304) (lf 499745) (lf 499745)) (node (lf 62129722466349) (lf 134151425392676) (lf 62129722466349) (lf 62129722466349)) (lf 3359067)) (node (node (lf 26940786663433) (lf 6862900447727854010392) (lf 26940786663433) (lf 26940786663433)) (node (lf 1486246157188972619) (lf 9224479997138087886856) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1135043461982863540) (lf 135253084520516) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 734170311808974864)) (node (node (lf 11879702697) (lf 8855392005370522796062) (lf 11879702697) (lf 11879702697)) (node (lf 12544308438262711230546) (lf 84671925010446) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 68727732084845) (lf 7748524331441874059332) (lf 68727732084845) (lf 68727732084845)) (lf 783715955963707422))) (node (node (node (lf 1187857) (lf 1116991674574110772) (lf 1187857) (lf 1187857)) (node (lf 137451705688218) (lf 738668412871671822) (lf 137451705688218) (lf 137451705688218)) (node (lf 1892515) (lf 9076545766473557393434) (lf 1892515) (lf 1892515)) (lf 3375413)) (node (node (lf 10478164998020239958042) (lf 1135023667417153620) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1663171) (lf 747672308289945608) (lf 1663171) (lf 1663171)) (node (lf 7584178255) (lf 107763280150566) (lf 7584178255) (lf 7584178255)) (lf 3342691)) (node (node (lf 128104984289445) (lf 9297870667660967264284) (lf 128104984289445) (lf 128104984289445)) (node (lf 15906480331) (lf 9076536751577721241612) (lf 15906480331) (lf 15906480331)) (node (lf 136905775440087) (lf 129756465823826) (lf 136905775440087) (lf 136905775440087)) (lf 981874338628845584)) (node (node (lf 7717969971) (lf 9371765736944066543656) (lf 7717969971) (lf 7717969971)) (node (lf 16577650887) (lf 91268994875406) (lf 16577650887) (lf 16577650887)) (node (lf 17114808566) (lf 9002920943954426413126) (lf 17114808566) (lf 17114808566)) (lf 1134996726899245086))))) (node (node (node (node (node (lf 1122313) (lf 878297596123529256) (lf 1122313) (lf 1122313)) (node (lf 64325524299827) (lf 7822347321140702724136) (lf 64325524299827) (lf 64325524299827)) (node (lf 5973401625) (lf 8560036925811680657422) (lf 5973401625) (lf 5973401625)) (node (lf 1056893) (lf 8707908146763358076998) (lf 1056893) (lf 1056893))) (node (node (lf 79724190736521) (lf 918834390481076278) (lf 79724190736521) (lf 79724190736521)) (node (lf 8389107771) (lf 10335035418) (lf 8389107771) (lf 8389107771)) (node (lf 1597603) (lf 111061009776666) (lf 1597603) (lf 1597603)) (lf 3506487)) (node (node (lf 103914386186381) (lf 1117010366271782998) (lf 103914386186381) (lf 103914386186381)) (node (lf 178126521434181) (lf 8560036922513145774088) (lf 178126521434181) (lf 178126521434181)) (node (lf 8523702319) (lf 129753513033766) (lf 8523702319) (lf 8523702319)) (lf 3178861)) (node (node (lf 6789194545579406164104) (lf 9297915703657241051164) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13758931085) (lf 8560036924712169029644) (lf 13758931085) (lf 13758931085)) (node (lf 9372063017957968363702) (lf 134155988795496) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 1144003925214478352))) (node (node (node (lf 10403029131) (lf 783720904101576748) (lf 10403029131) (lf 10403029131)) (node (lf 34638307680295) (lf 6862999537914772619308) (lf 34638307680295) (lf 34638307680295)) (node (lf 104576584825608357357961242) (lf 945833992576712718) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293453) (lf 9076843034835289964626) (lf 3293453) (lf 3293453))) (node (node (lf 12080873624) (lf 981886984287633466) (lf 12080873624) (lf 12080873624)) (node (lf 16980091037) (lf 15570108449) (lf 16980091037) (lf 16980091037)) (node (lf 1621357445551554600) (lf 7305793443383040573466) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3342661)) (node (node (lf 1351843) (lf 5829855753602429288464) (lf 1351843) (lf 1351843)) (node (lf 1035945575865442498) (lf 945830694041829384) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7852679219) (lf 7453376409769309945894) (lf 7852679219) (lf 7852679219)) (lf 3252619)) (node (node (lf 130304812884109) (lf 7896134290838605381660) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695949) (lf 891789696731332620) (lf 1695949) (lf 1695949)) (node (lf 136905708437688) (lf 1126007667169984562) (lf 136905708437688) (lf 136905708437688)) (lf 1116982327987077144))) (node (node (node (lf 112710479093899) (lf 837765199141748782) (lf 112710479093899) (lf 112710479093899)) (node (lf 3825655833) (lf 9372080996614564446262) (lf 3825655833) (lf 3825655833)) (node (lf 8389369941) (lf 7748542316153569624078) (lf 8389369941) (lf 8389369941)) (lf 3490073)) (node (node (lf 10330573028833030774792) (lf 1135017068199903304) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 17114325179) (lf 6051171642093026263048) (lf 17114325179) (lf 17114325179)) (node (lf 7315742795) (lf 91270471270436) (lf 7315742795) (lf 7315742795)) (lf 3391821)) (node (node (lf 161631833489447) (lf 9150512881256066826256) (lf 161631833489447) (lf 161631833489447)) (node (lf 15638012101) (lf 8707773004689676255240) (lf 15638012101) (lf 15638012101)) (node (lf 68727597867061) (lf 15570108466) (lf 68727597867061) (lf 68727597867061)) (lf 3441021)) (node (node (lf 3288719405) (lf 8855193846986918133790) (lf 3288719405) (lf 3288719405)) (node (lf 6107619411) (lf 9076707888363561631756) (lf 6107619411) (lf 6107619411)) (node (lf 139105067163867) (lf 1126015363751493682) (lf 139105067163867) (lf 139105067163867)) (lf 954852741669879836))) (node (node (node (lf 1216014783430770703) (lf 1135014320159031342) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16711622825) (lf 9298239994716249522262) (lf 16711622825) (lf 16711622825)) (node (lf 1056863) (lf 738675004639838234) (lf 1056863) (lf 1056863)) (lf 3309861)) (node (node (lf 120407060603019) (lf 1080977173353726030) (lf 120407060603019) (lf 120407060603019)) (node (lf 1056817) (lf 8707556831907562078216) (lf 1056817) (lf 1056817)) (node (lf 139104127639757) (lf 1107975676205875236) (lf 139104127639757) (lf 139104127639757)) (lf 3408225)) (node (node (lf 89464347826477860678582280) (lf 8855193843688383250456) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8634058123378647646346) (lf 7748272099076415275020) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 69827109511255) (lf 129755660517446) (lf 69827109511255) (lf 69827109511255)) (lf 783715955024183312)) (node (node (lf 16174686381) (lf 9298239963929923944478) (lf 16174686381) (lf 16174686381)) (node (lf 16443416773) (lf 7748326143371455447054) (lf 16443416773) (lf 16443416773)) (node (lf 139105067245805) (lf 9224281871739832057924) (lf 139105067245805) (lf 139105067245805)) (lf 900809546275553310)))) (node (node (node (node (lf 40134926082057) (lf 900812295390167080) (lf 40134926082057) (lf 40134926082057)) (node (lf 11363716799950966136868) (lf 9371873823335123632168) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8120901705) (lf 107761669537806) (lf 8120901705) (lf 8120901705)) (node (lf 3350935) (lf 9076897071433748742214) (lf 3350935) (lf 3350935))) (node (node (lf 11879456911) (lf 963870386754863158) (lf 11879456911) (lf 11879456911)) (node (lf 4094009373) (lf 747687700647411745) (lf 4094009373) (lf 4094009373)) (node (lf 15638257831) (lf 134150754304026) (lf 15638257831) (lf 15638257831)) (lf 3350935)) (node (node (lf 10551960982613844549658) (lf 1080983770423492698) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 116561655931074) (lf 9127215112) (lf 116561655931074) (lf 116561655931074)) (node (lf 1648386739964330030) (lf 882796790993535014) (lf 1648386739964330030) (lf 1648386739964330030)) (lf 3244399)) (node (node (lf 8560118009301034123400) (lf 7600842270470639566876) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1695823) (lf 9224119711366920847372) (lf 1695823) (lf 1695823)) (node (lf 9372058511608756486326) (lf 135255768875116) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 774708756306296856))) (node (node (node (lf 13624369291) (lf 900814494413422636) (lf 13624369291) (lf 13624369291)) (node (lf 11437512784544570728486) (lf 9297978763947629002798) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 138003407855771) (lf 1125977980355887118) (lf 138003407855771) (lf 138003407855771)) (node (lf 3244303) (lf 9224480037820018114642) (lf 3244303) (lf 3244303))) (node (node (lf 12282224793) (lf 1135009371618508858) (lf 12282224793) (lf 12282224793)) (node (lf 4228341807) (lf 5239505895649074839560) (lf 4228341807) (lf 4228341807)) (node (lf 136904835915945) (lf 7748524308352129875994) (lf 136904835915945) (lf 136904835915945)) (lf 3293511)) (node (node (lf 1315079681447624741) (lf 7822122127965194256400) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 40136939708425) (lf 1107960283043086344) (lf 40136939708425) (lf 40136939708425)) (node (lf 8255332435) (lf 8560199068592405823526) (lf 8255332435) (lf 8255332435)) (lf 3424633)) (node (node (lf 1062952877965025420) (lf 8855392004271011168284) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1679561) (lf 1098955282677383180) (lf 1679561) (lf 1679561)) (node (lf 69827377979451) (lf 1107994367903711282) (lf 69827377979451) (lf 69827377979451)) (lf 756694358065217564))) (node (node (node (lf 774704907479523466) (lf 927837191689322542) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8120639541) (lf 9298077857433082495048) (lf 8120639541) (lf 8120639541)) (node (lf 8389369885) (lf 8560235084195285319694) (lf 8389369885) (lf 8389369885)) (lf 3490077)) (node (node (lf 32437673631771) (lf 954875282128011340) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819226783) (lf 7231763262812585050120) (lf 12819226783) (lf 12819226783)) (node (lf 16846266603) (lf 11006263332) (lf 16846266603) (lf 16846266603)) (lf 3391829)) (node (node (lf 819750800968704162) (lf 9298239956233342550032) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1044945627757707400) (lf 8560235080896750436360) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13724918087124272185396) (lf 16778215474) (lf 13724918087124272185396) (lf 13724918087124272185396)) (lf 3359103)) (node (node (lf 3288703017) (lf 7896107270340352737310) (lf 3288703017) (lf 3288703017)) (node (lf 120410953392339) (lf 9076842996352382992396) (lf 120410953392339) (lf 120410953392339)) (node (lf 9372081034555501134042) (lf 1126027458379579442) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 1080953531236483100))) (node (node (node (lf 113811198713999) (lf 900818892459933748) (lf 113811198713999) (lf 113811198713999)) (node (lf 94905178124558541550665754) (lf 639585916092006408) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 729121) (lf 9076536759274302636058) (lf 729121) (lf 729121)) (lf 3227943)) (node (node (lf 120409073901723) (lf 1144027565989544014) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564849) (lf 7231862342004387381256) (lf 1564849) (lf 1564849)) (node (lf 139104127393965) (lf 7748524313849688014884) (lf 139104127393965) (lf 139104127393965)) (lf 3514795)) (node (node (lf 128104447402149) (lf 9298239960631389061144) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551710789) (lf 6125012663782550487052) (lf 59928551710789) (lf 59928551710789)) (node (lf 13798732086666477846614) (lf 115462277578826) (lf 13798732086666477846614) (lf 13798732086666477846614)) (lf 837759150552727568)) (node (node (lf 8855234388183685070992) (lf 7822203205952626606120) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 65426781003847) (lf 6125057700878335901710) (lf 65426781003847) (lf 65426781003847)) (node (lf 139105000128700) (lf 9003074065242245660740) (lf 139105000128700) (lf 139105000128700)) (lf 927831144039825438)))) (node (node (node (node (lf 92919001391241) (lf 954855490918711336) (lf 92919001391241) (lf 92919001391241)) (node (lf 12685058213) (lf 9371900844932887904296) (lf 12685058213) (lf 12685058213)) (node (lf 51133398278171) (lf 127552879132686) (lf 51133398278171) (lf 51133398278171)) (node (lf 3547567) (lf 9076843030437243453514) (lf 3547567) (lf 3547567))) (node (node (lf 792713258540826760) (lf 1116992774085738550) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12685107373) (lf 11140382753) (lf 12685107373) (lf 12685107373)) (node (lf 1108013067185733798) (lf 891797393312727066) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3473729)) (node (node (lf 12819095707) (lf 1117024659922944112) (lf 12819095707) (lf 12819095707)) (node (lf 1468220762757857351) (lf 115457848393736) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16175177961) (lf 1044926379994791974) (lf 16175177961) (lf 16175177961)) (lf 3408241)) (node (node (lf 59926403915789) (lf 7600878299267658596380) (lf 59926403915789) (lf 59926403915789)) (node (lf 52232104534031) (lf 111060070252556) (lf 52232104534031) (lf 52232104534031)) (node (lf 113643749955258445145505848) (lf 137455463252086) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 837759151089598488))) (node (node (node (lf 42333143965709) (lf 963864889196724268) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819292327) (lf 9298113871936450363438) (lf 12819292327) (lf 12819292327)) (node (lf 137453652033690) (lf 8707745986390446866446) (lf 137453652033690) (lf 137453652033690)) (node (lf 3408145) (lf 9224471042715391262824) (lf 3408145) (lf 3408145))) (node (node (lf 12215107736) (lf 927851485340483656) (lf 12215107736) (lf 12215107736)) (node (lf 4228309023) (lf 630578717978099720) (lf 4228309023) (lf 4228309023)) (node (lf 1117024664621465800) (lf 9224263834251578359834) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3490121)) (node (node (lf 99517413531813) (lf 7600815242275805528080) (lf 99517413531813) (lf 99517413531813)) (node (lf 12101460469257547055112) (lf 7748515291257270468616) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16846332147) (lf 9002956955159259398182) (lf 16846332147) (lf 16846332147)) (lf 3539321)) (node (node (lf 97318524477583) (lf 9298122869240100470812) (lf 97318524477583) (lf 97318524477583)) (node (lf 1646737) (lf 8707745985290935238668) (lf 1646737) (lf 1646737)) (node (lf 67627683373115) (lf 1062960569982206002) (lf 67627683373115) (lf 67627683373115)) (lf 810737553593761820))) (node (node (node (lf 918828892453732493) (lf 963865988708352046) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416639157) (lf 9298122893429356281928) (lf 12416639157) (lf 12416639157)) (node (lf 6376054863) (lf 9003056021156922195982) (lf 6376054863) (lf 6376054863)) (lf 3440927)) (node (node (lf 3959676955) (lf 1117004868713644108) (lf 3959676955) (lf 3959676955)) (node (lf 516157) (lf 8559928836122088685576) (lf 516157) (lf 516157)) (node (lf 1941613) (lf 115459727441956) (lf 1941613) (lf 1941613)) (lf 3539285)) (node (node (lf 1384489) (lf 8855139800492854706200) (lf 1384489) (lf 1384489)) (node (lf 12175328519692063703115) (lf 9076842994153359736840) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 136905641074869) (lf 127556503011396) (lf 136905641074869) (lf 136905641074869)) (lf 3473791)) (node (node (lf 7583703081) (lf 9150512888952648220702) (lf 7583703081) (lf 7583703081)) (node (lf 1089990970954113218) (lf 9224470992137856385036) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9298289549712696230074) (lf 1126034055449444402) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 1144021518205829148))) (node (node (node (lf 927837190414786698) (lf 963869287243235380) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 104466222637210) (lf 9127075848) (lf 104466222637210) (lf 104466222637210)) (node (lf 1925351) (lf 7231871359099246788634) (lf 1925351) (lf 1925351)) (lf 3522857)) (node (node (lf 981886983818403978) (lf 1080980471888609364) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 104466222612656) (lf 8707601867903835865096) (lf 104466222612656) (lf 104466222612656)) (node (lf 1135037413930401964) (lf 8707908128071660404772) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3228003)) (node (node (lf 128105521160359) (lf 7895918118056491204636) (lf 128105521160359) (lf 128105521160359)) (node (lf 12249124504285601153036) (lf 90169349013516) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 140204444672231) (lf 135253487173706) (lf 140204444672231) (lf 140204444672231)) (lf 927848735286345744)) (node (node (lf 7717953587) (lf 7822239234749645635624) (lf 7717953587) (lf 7717953587)) (node (lf 135804116164807) (lf 9002749776382260445198) (lf 135804116164807) (lf 135804116164807)) (node (lf 8523833463) (lf 7748542346939895201862) (lf 8523833463) (lf 8523833463)) (lf 981874339568369694)))) (node (node (node (node (lf 109962438246537) (lf 1080971124227833896) (lf 109962438246537) (lf 109962438246537)) (node (lf 1098981675520925860) (lf 9371909852132142661672) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 67626072694859) (lf 137448483930126) (lf 67626072694859) (lf 67626072694859)) (node (lf 3293449) (lf 9076897073632771997770) (lf 3293449) (lf 3293449))) (node (node (lf 12147990681) (lf 918836589504331834) (lf 12147990681) (lf 12147990681)) (node (lf 12685058205) (lf 13288128545) (lf 12685058205) (lf 12685058205)) (node (lf 62129453998121) (lf 1062934181702942746) (lf 62129453998121) (lf 62129453998121)) (lf 3178821)) (node (node (lf 270367) (lf 1135043456478969976) (lf 270367) (lf 270367)) (node (lf 179226167328839) (lf 137448081276936) (lf 179226167328839) (lf 179226167328839)) (node (lf 1990771) (lf 7453367402570055188518) (lf 1990771) (lf 1990771)) (lf 3539313)) (node (node (lf 130304007577741) (lf 8855337961075482624028) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893197967) (lf 134149814779916) (lf 13893197967) (lf 13893197967)) (node (lf 136905775456441) (lf 1044942872669356082) (lf 136905775456441) (lf 136905775456441)) (lf 927831143637172248))) (node (node (node (lf 1207006484530069517) (lf 1135001675037114412) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 1107989974287311014) (lf 9372026949020989390894) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 6241869901) (lf 7748524301755060109326) (lf 6241869901) (lf 6241869901)) (lf 3522833)) (node (node (lf 1253401) (lf 981894680869027912) (lf 1253401) (lf 1253401)) (node (lf 8523341855) (lf 8559919828922833928200) (lf 8523341855) (lf 8523341855)) (node (lf 1117024664621220008) (lf 9224317877447106904090) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3244363)) (node (node (lf 98967590576290) (lf 7527109330774125920272) (lf 98967590576290) (lf 98967590576290)) (node (lf 110514274869385) (lf 9224254817156718952456) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846315731) (lf 13153894450) (lf 16846315731) (lf 16846315731)) (lf 3309947)) (node (node (lf 96768768655502) (lf 6420223629252828135454) (lf 96768768655502) (lf 96768768655502)) (node (lf 50033618231379) (lf 8707754992490189996044) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204713140459) (lf 1044950569250865202) (lf 140204713140459) (lf 140204713140459)) (lf 918823944650850332))) (node (node (node (lf 43433863553039) (lf 1080959579020197934) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416622761) (lf 8855392031758801862734) (lf 12416622761) (lf 12416622761)) (node (lf 6375989279) (lf 9076897040647423164430) (lf 6375989279) (lf 6375989279)) (lf 3178789)) (node (node (lf 87421711769739) (lf 954876381639639118) (lf 87421711769739) (lf 87421711769739)) (node (lf 1056829) (lf 84671522357256) (lf 1056829) (lf 1056829)) (node (lf 68726792233005) (lf 135250937036836) (lf 68726792233005) (lf 68726792233005)) (lf 3391835)) (node (node (lf 31338833174537) (lf 8043492068447412797464) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410416455883) (lf 5682236762817187397644) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117027414004367540) (lf 137452107808836) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 734172510832263184)) (node (node (lf 11879702673) (lf 9298113863140357341214) (lf 11879702673) (lf 11879702673)) (node (lf 12544308438262711230532) (lf 693632411296284686) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 114852675792889672658419804) (lf 8560181070686570725444) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 810737553727979550))) (node (node (node (lf 9346855575561) (lf 1135006073083625524) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548349) (lf 9529729038) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 9224119719063502241818) (lf 1990891) (lf 1990891)) (lf 3391797)) (node (node (lf 85837127663781805736280076) (lf 1144030864524427348) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 7231871349203642138632) (lf 1728707) (lf 1728707)) (node (lf 7584178223) (lf 108862791794726) (lf 7584178223) (lf 7584178223)) (lf 3178857)) (node (node (lf 101716168319113) (lf 9371657643955939688476) (lf 101716168319113) (lf 101716168319113)) (node (lf 13758980237) (lf 91268860657676) (lf 13758980237) (lf 13758980237)) (node (lf 136905775440055) (lf 134154512400466) (lf 136905775440055) (lf 136905775440055)) (lf 1080953530431176720)) (node (node (lf 11289920815357227335731) (lf 7600959370658021179432) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 135254360342726) (lf 747675606824828942) (lf 135254360342726) (lf 135254360342726)) (node (lf 140204511772862) (lf 9076707920249398837318) (lf 140204511772862) (lf 140204511772862)) (lf 1135014319085289502))))))
set_option maxRecDepth 524288 in
private def p37773 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa8c3a7467582ce0ba434a87310ce91a6e174847113fa1a6a348c69105d13e16174869d0d353e0e08a80749f03009404380529eff056c0a34f7d899a13146b94f6189863642730c02b1ec11c3e3878e611bb214cc7174e618a5e14c46e24e41899a0fbc20f8e608e1f14ac29685291b8d070e23a8e410e1d06fe0df82ef03853dee1b783049ef3132c1ac473f8d561982379c6f308e90f5e17f83d68d83105473545bb8b761cfc3604f779df60c7272ece5d06b91a7e35487390d3d3dd677e831a9ee73bec1824e8d822a3a327b8c32d1d4b0f6c183412f841204ba319c68f0c65275e75281488c631b8c318494793ae016c4a34f6f82c2051a772c42d06d13a0e265835c8e531c443944e7586de39d239ec1350cbf11d4772865e8def130c37c45b98992177474185b90e7a1bda743ce8702913db6393870e9ed738fc3504f699dce0c227b3c4cd084a0d72724c4c91c913d96357831e9c97045405e46f58dea392a37cc6f908e93d8e74081469ec3045403d470d8e761c327afce8f02911bf637e84749ebb1bd423a4f5b87d60c7a723c36b1ce5293e1968304949b11d4723831a9457293c51584db14993d6630581d7093e1452389c4cb0a1a0d6473287129eaf0a9c2f84f558ab217ba7a9c2930bc53d4616986030c0214ec2458eae9e9f12c4259801e86f30c0c1bc4f4d823e018478ec4711e3a044a19bc40906060cda188c4ef062104060928037089a04027a5c121051e00d40804f498a720bfc1f283d49e8f0954209863b88e218ec06146738ce6051a35cc0c9003518fe31f869d0d713d1638e863d8dde18f27a1c1d90101191e39a86ef0c8e031609180c49e8314d479fc48b09113c862278f210cba179279ec48500093cee17d833f06193ce609380049e53048c12a841301863ca42cc4f37889e0a4c2f280fd0cbb1d2c327c6ef0c9d185e30b865c9d3f3a7c28a4f35843a06a2799c33f00391a7e34f83089e630a4c22785e11dea1652797c293089e04840804f2d85d2031434a86438e62190a76fcedf05d1184609186109e1b190c39886388c2b048c39a86151e191b5630a86d48d071d443414f2b8c9603fa063c2550b2a031c794c7351e4f1bbc3234f25839a1452791c02d00093c8614981009def151c77b4f1f88e2044478ec6530dc918ee32187310dd1184e309863a8ca71d443294f1b81da0012775ceeb0da1186623886e50c32194c0874f1985f20c42392c73b0e493c5e0b6813c9e2b032405d4f13896e0622787c2f91e1d04f6093813c9e2302942ad4f0f87ce0c42786c64701853c2e77683049e130d2c1864eed9dda04ca783c6170c7d3c1672384749ce311d473883588e670c1477681308e33184c38c46b58e661c6c35a46778c2e19da781c02900093c0601780048c23021431c86110c86031277fc31d1dfb0c1c77dce550d513be60ec85149def0a342f24ef58e5a1d0e3a287429de70c24778c6a71ddf19a409a4e959d2a051a776c6670d4b1b8c3524eeb8e621d1a774c3051dcf11d434f8ee58e721bca746c02b01f139a61b88e688c371ce430d46738ce63a3418e4ee387f20c9a770c02b00093b2e073810a933b3b24765498d83c604dc0c3498b93160a1c141898c9317262c148899c9dbf1cbc34a432785f60c9a76ec64b0201039607280049db7009c02946cf88e21b3c1ef4ed988e217e433f86e49daf0a6476ac2c105ed3b3676684349c7b0bd41768e3c9da714dc2444ed1804e0012349c69305d13b3e289850c9d9b0f441e9853f08713b2e0c38191091e0552187c2f9061d3b260938129030d163617d80048b13162423c858c9d8f009c0274ec58a7616124fec6170de11cbe308872e8c9711c432587450dcd27ae4fe82bd13d5082e156820a8e9f013408546cf8dce1d1436746ed8c2a1bb4238467f8ea21d3a105c281048607c4174867f0415083e1078ec385d219fe33f87450d253b061368d3e9d7f133c27b4ebd896a16aa4b0c9630a8e258275dc4cf09e93ae60f1829d026e06a275bc53b09113ad609b8eb3853a087a758c29d03c60bda757c4cf09113ab616082769d57049c108816b02793a7617c8e9c8c5b18b439d86bc8e7f1b8c39f466d88ea19b40a24ea98c5e1ab2753ce3f0d793a960338ea38cde18be393862e8d131d443444ea18e8a192a74fc2e90e321c6c34b4e9d87c60f5239ec7270e791b663a886d88e0f1ce43834e9b843a04fa743ce8706351abe37186ae9d330fac05e4e97828a04cc74ace770cd53a4e06480a89d23397418d460f8c1e19ca747c673063e3a3630786b09d171cec3164e8987f202f2742c3951d093a1e35786e30ce13a162638e6b9cd611d235fc7270d7d3a0e26184748cd3183c33446cd8dc61b32365c7110d953a0623a866d8cda1cec37a4e7f82b604ca73ec1b5029139ee196831a9cf30dcc73a4e778e72197a311c7390c4539d62638e738c1a0d6a738ce410d7d19ee388867a9cdf021c736c02500ed39ae37d8e6506b939a61ad8e679cae0c12732c6e30d81183636084750c1a1bea731c3931cc30d7472fc31f1cbb1aac35e4e5b86de39661ad83091caf1aec72ac7390d3d394e11081489ca3120c2408e4f804a0012726c36f0611392e29084749c9311d418f8e478dea1aae39d86aa9c8b1bdc23a4e43890211fc1fc83d69c831c9c37b4e3f8e7619b271ec1290375) (ReplayFast.packedGroup 6 0x294286cc1b50cd9435e386850c9e570a4c01b8f2aa1a7434c32450d582420a3c01d8f2aa1a7194c08750d18bee15ba867c6f10de543361148f5ea197056c0a250c982da04ea863c6ad063543162908474a1870f3c21950c1899639ca85fc02f1e7142f61968a4ca177164c2b750b987f20f5a85bc4c908e93bc67788304a16b1abc18d50b3879e0fa2858c1b5028942be29283db079942b640e88250a062012855c8690a02217a854c1270911429e3a186e4a14b3ad47a28ef8a1473b9c18350a18a46164c2fb909f8ae2427639486f8a1370f9c18744fb89f611d284cce3f028d425e7ae86fb095142561c984cb1d233a441ac50938c421ac2848c16d02a1423e0418255082618e432180c4a11b0dac738438389a200a41c183649ee70cb47b9508b9df60c6a7b9cf73063542262688364a10f09742d442e1824a1ba437386130c86020c17080c4a10b042c14f80aaa1070a640855081854606ba83fc1c103ba054a83ec2cf0239400e29f9002894b164c252507b865212ea83cc2c920ef096c11f507587de0c7a839c3ef1f9941c61c98358a0df18a4361506d8e861a4a80cc3d9203141ae02f8082a0d312d42af50678452051a832c2c504ed418e1f5906187b20f4a82fc42f1fe13eb60c98faca0bb30845f0c09917c1416e687809918ed401e1b79006a0b30a5413b5057885e401282ac2ff1da1414e17f8ee0a0a3047405b504f97d20264614504d853a076c17b504ba03a1742824c5930951411e2ac85d69d37049c74d504587b61542772ce4508ea1afc3578ee4a05f123c817504398420cbc5665041813a308a81fc0c9015540f619a84a6a0770e541ac50398192007281bc32f15c940d604e8c20a0670fbc18e503187560c8a817c16f02a13dee19a8f7aa05b084409e4213842604f2815c0fb008140a60c1834509753d0e0948f42a04f10547f883eb1f9940961a5830e9f1f0dbc7c7502387f23b8c810c3a90649407e2e882cd0c05407615085f2a03709742d35011a022014280cc41507a9405e19481570e653b961ca8ee4a02b0c3c809c3af1e313b96772831aa0230a8c0d5500f86de403672284750d7e1a94803c35b082a401a805c3e3061d40261f5831ca00f0f541ec8308a00b0fe47f84f8f9f7e11d41c786a51f1d400e21783d4a0030fe41924ff787d63fda7ffc53f07a93ff625d84b704ce169a7fdc7070de53fe60ad8abe9fef10547f84ff5867a0c327f9c3e107a53fc629f83d69f6b391423a86bf0d4a3ed27f7c089009d3fae2478fea9fdb11d41ca8f649fd705dc11881529fd30e4c7384fe783c6014a7f2c6af0639192e28984a686670ccc325417382e605427f1c2a70bad3f862c884b89fbf026c7eec09d192d3f6e140869a9fb318a43534fd783be06f27eac33b06451756246833d0645174e2ea847f0ba53f4e0ac81309fa33c147e64fcf874e0c327e6c393063d3f2e1c983169f93196c1744fc7882a0d727e2c10f0d1b196c3464fc39e0a0c727e0c3d91e313efe1b78e709f7b3b9c7bd4fbb85f212227dcce5706b13ede0ac866c8ae715cc25081469f6b0c241e1835a9f67021c00f4fb1819200827d7c33106393eb60ab813a9f570cd45714fa98b26153a72fc3951cbe0d6278bcf1702da08640a8815305920bda7d3c32906393e9608a80729f4309cc7d04fa3842605ac09e4fa184ea0bda7cfc217027d1cb639687430bc13e761b9803f80fe00fa7cdc2010abd3e66197831c9f2f02746714f9582ca04c27c9c15702a13e4620a85d69f1f0c8c19483049f1b0a942f94f8b86de3e2673383589f0f1a8c37f84e49ea7009c7a6c2f900093d1e2c98f5d0e4a15ca79bc09b18e93cc614b81ae9e530aec7a64f258dda1d62270c5db0a221382790c2fb1def049c7684ee586b20ca41b5830c9dbb009c08180f69d630bec768475186e60d623a2c395063d1cee08180ac8e731c64374473182423b72393c6071e611c8e0918f468e43048479040c78c12031a38dc1211e6d1c460178ee48e131824794431185f20c421bcc44506f11bbe3038f528dc7182477b46b78c163c9234ec25f1d61166630485988b2f18242cb40ff824203fa07ec12101f917e630285f88b2b18242ca4085824a0212040c1250101145630585148187048c06140c1824603022f0c6070bc1179630385e48bbf181c2ef45e38c0e178a328c69d0ca11a3e37786b68cb71bbc32d46298d1e18a2310c68f0c41189e37186268c3f1b8c30f46c98e361b2236dc7310db51b4639886d08d671cc435946858e621a1236fc7450dbd1b1e3a286c68d171d1434546dd8ea21b72380c7110e451bfe39387088c4b1c9c31246fb8e761c0230ec73b0c391bc639c87208dd71ce437f44758df611d2238c6f108e11ba637584708dcf1ba423846e58dce11c234cc6e508e10ba634c82e88d2f1a5c1744f618bee13242874f4385f2393a087c11f021d044608f8110810704940414113823e044a784c4c91ec13be60928f429d6b182c77c498d84be26324fec25f1d690c3617c830c86cb0bf41b243d385fe0f4a1e8c2ff07a10c2e17c830a864b0bec192432185f60c82191c2fb06450f5617f83d486c30bf41b0436985fa0da20a7c129029d0546094815086c70bf41b1436785fa0d9a0a9c12902a5055609481548277049c09d4139824e04e209fc127027d1d3e17c8f088d2b)) (q (ReplayFast.packedGroup 6 0x1541d9804ea4df0d0c00e4f938cd206cc7c981329f7b131c1978fbca4db02645ee526b89860dbc7f45269884a39ca933c2c302a949960ba815297cb2f941c98be2a4c701441518052a4c3130c23a525f847a054a92ec3a70645015e14b8056a4b71a9c184525985a2180292bc5f31d5a17420d3c1a7033e0bda92ac32f15ad494e380854ea4a3132c23a524f82f20082926c0991849492e1f586c107ad49261978306a48f132c609524586de0d5a921c099184549061838e5706b91c163108704a47f02ac91ec0bf00293bee1838efb206548ee1969048a38b0cbc77f512f885647148975239813a303291bc345064948d61fe8324a46704cc2a484a8a46308240994f6b9ed60c1a917c4750d4a0f04183522d899a307a915c7010cc948a604d8be8a44f0cb4851522582b60cb47765223a0120f4a910c2091835487e0f081ba9f93048c7e44ecf89863b3a84ec4c921391ce630587389d3f049474f4f2d824a3cb2316c4cb0c593b6608f8ed8a1bf130c86f50d5889a43527dfc4c71f7d47f624690228d2f0ab434b45bb8a5a16ea8cac12523291a4e1408692a1a314a486850458a4a41127d4c5211f511c8e30487228e430a4c39040c78246031a7f9c5391fe5466e12c919aa373049c8dc5129852244a238dc6070e35479620991fca3c7122c8f251a78916478a0c6c44f234d062e0c682f5031505de2458176a25f134c8975029891a40a2388c2ff0e211bbe22786eea43b125419341b1891a06c290dc2d30bfd486624a8324a42f09a42d55167858e459a896c32d225a12a290ac41524270fac1eb5211866a0c1a907c2fb02521254244520d873606d47af520b888a0dda2bac5290ae948267b6866ea40f124c11e8154a40b103c24d8596a407076c0dd5201834a04ea34bc28104861a5a8ffcc41072631220a5c1dd0592052c0dd51fd84aa165a8fdc14b037947e622785e49d3f076474f47398e723ad28fbc49309113f167e282708b7b16f47dd50f1899243c28fac53d07f60f5a8f9c53d07ee0f5a8f8c65d01fd15d62fb8574a3df0f848f6c53907a947ae2968e44a207440c04251e9888216c421451e7830604ea8f2c59b096d478e2cd84b8a35313148d451e187de43328efc64f01f947762bc86029e5b094400481d51e59476e34886830459476637391d78db60fca8eac6130d2d3f261238fc39f92044a2ddc4cb04da10947b385f70b752a6623e847b1dc129e61968fc294eb2a6453c815b14e92a660ac81651531474e071810aa3a3100c22b8470a39f098c2ab85aa8c5b0e640da862ca39b0c941d48326a39714d424451c9854a076c0d44efd9dfa0c628e3c367238b0e9c1b451c3899e14dc2f385d6a3831bec33051bf87c63c628dec33f064946ee1ec80aca37306b441851b7860a0d5418d4ecf9c8a3db4767468d856209c43468110a36b123419e84baa36705bc25d51b1832e04c28d7c4c90cd946b619781590e6546ae2cd855ca35317742918ffaa1a7434c07e51a7852617828d2c59b0979468e32180c2a343096c0a9519f84be095c0a95189866a164c1839189095146760d2813e83630d1419141ad835a0bcc0d8519b84ae04f28ccc021076e006a73dc39b1cf541c626590709e1b03147868082a32f016c15d8112a32b11143735193858a04728c8c1a3033a0bda8c7c19b03420bda8c6c2cd2317160c3014f5585423d528c4c6a50e05461e01683a306c946161d583b5226d460e1da83b9003d46062f385d0a2ff123c25d517d8622158a8bdc4931d6d45e630d8012a2ef08dc0aa5175891e054a8b9c16d091e40bc09e90c922e3054c16482572099431e31790c6a2d745ac8b7c399073636a28b6c2d3023945ae6118393184945a60b782630279459e2e685fea2cb0b342ff516386e20c127dcc3711f720c228b0c13f04be04ea315c6230c55457e0bf813ca2bb0cd4182515b80fe004a8abc16d22ad45666d5832f1b3d455e09d829d027945561fe80baa2a716ac2c351518c421a9a8a7c32f0609453613280b6a27344e4254514b88563fc28a4c17902a1451e1cc835c8c5b0d743168066a28b078c14b82f6a28705bc24784bca28313cc89fc2a10bdd44f619684a722770c6c89cc6af0e0544de24a8322a26b13dc899c3b109e544c61f19014a25f10ac1b3512d9c7e1aac18e856b028d406e2c0901aa2570fec29e83d29d7b099c75e4693855a090c3495129889e00ec26f80ff0cba178a893c24f0a8e1652892c2cd0b0617fa844c3812111448e15284ef0be1448623e84b8a23f10ac7ff427d87160c320bbc1770466054a13dc27b05d609f288ec56d0a1d446e1b59119871e0d9288bd0cf0a9944561b58ffa9ddb3bb41834fad8a26129c7d684e2a227127409951118a26138a887c823103a136c4014ed988c20afc76c50dfa1be3d72886c42f01e5442e1e78434a213120c24285cf01de1742883c0870039441607f8ef92207184c3265101883e39ca87fc16102891a6e143869a9d230e4c74850fd80563e0a87dc52908e943e62638e70a1ef18fc19c50f58cbe04ca879c3711ce143c67b0852903854276294909d21a143be37586f2a1db009c0818054a1d70dbc18286a5098e11d27fdcffb09c943a624f8130a1cf3a0473e50e5805e10b41b350e387ca0f4a870c00b0c21437e37d864aa1bb0e5474850db86d63a42528c5130726) (q (ReplayFast.packedGroup 6 0x149c00084830cca0ca41a083a9075e0ed41a38cff06ca33f468090eb1a0e13d40c9927502691996332812908fa27f41d585170646341c67f93831ffb04a4000848306d60c3467e8365245527f623e8ffc8ccb04a4000848308fa4e041b5866513fa12dc18683ab0a2e33f41b28d0724570dbc68049fd8cca04a4684938106d6049c6638cfb04120004241847d06520ea41da8347069a0d9425c8cfd15f634040ab836f02663bb4683866107b213d430e89fd247d19969c0836b0252049c6638d0919f6082429380010906164433283a9076a0d1c1b28cfd1a020dbc68384f509e2064c2ed81350a9b48ac2a646658b3e4e041b581290002120c23e830d19fa19941b28d0106de0dc46838b7f0a2e13d425d83bb03ca024476446658252049c663938106d60c3467e859f0b22342467d82090a4e11f41d683ab0976055c9c3813310de19941819252a70304a4684847d2702167c9c48cff06820c8c1d383ab27094e260948d092702167c67d8127198e082423e9383270a0ebc1d983a709764e1c437887b10e60c5443b85790a0222029c3c127043e0bcc81c8ec8a70b04a467d8127198e3424104848310e2235410f829d054213d441888d909b6341a9c0c129024e331c67d820908fa4e0467f9383096e12e4194834702ae3c2c67e53838252000424183ab07620d9446683931a014e0623e937f868240c425b537d99f60f949bdc09d1a054de69ba8d02a6ef04a49bac09d19f54dce0da8cfca6e3217c41384db10c94dbe0948004a6db065c09a536b843a04f2938c10324e14da624684911b114d9e0178c649f930adc7e44f2988be3ca239cc1250e713a7e3058e9e9db3181476c517b825245ea9b2c4cb1ae547de09491f6a6c70d4465c52e385fa4b8a97bc2fd25ed44be269912ea177148485d47218c0e1c8299ec49326794abe29992aea6c304a482a52cf805e4b3a955c02f255548de2469236a46b124491a5007898e401a107c02f18e5057e0d9806482bb057c0ae820ea6bf040c078535d84c2087a9adc2fb1c9d4d6629b84cf241d4d5e0f182a5035d4d5614b8276a6a7179c2e75351866a05948ad534f898630629a6c2fd091e04a42698ed2a697123c0bc8152a693060c09e52f387464bca9a3c1291e470bf4791532187460c9a8d5c535235541ee990907a9d7f179c75f5345865a351a9a1c5e709e541ee3558e3f063641ec0a252cf89a64b3a955c4d32555349e2658d269d6f122c75b42718d1209c28bac16f22e94d062688d48a67f04f409f816b231d4cf611c81b902a94cee2688f40a05f123c81753398a6a166c2ad51f78a6a47da99bc18324014cd62108d78a66735b42668d60a66313246b6532f8bce13c2996c1a51d354cae73e8bdca65315748af85a8a0f7055c83d532784b208fa992c2d30c054c8e010801d03d206222bac4c90ae94c86288850ca63f14dc75752ed8bce4bb48e1531d8bce158298dcbdd263308a473e531782ae051a98ac16f02754c4e2648d0ca623132458f530f8992360a986cd6f099a360a985c4c91af14c2626584c91c39031e20980c6a60f09b46c84cb98996132465c530582ae4802981c6d907e94c06662852b25bd4bfe0f2928a8cc7198c0984edf9dbe1652979d2f306454bf69648584a4ef080493b52fb8756478a7d6c4c31f593e6e2c88f9a8aeb1be43948574a5eb14d497a52f98c2e1d6a97bc4d31d6d4bd62cd855ea5e70ebc8c3519f8b3616128abcd830a623512848d157212205b48648153027a076c164919f05ed40be817816f22e304f48b8813aa5e335342948d4ea5df30bc2918c2aa5db173c975c2c70c054ba613185a8a5cf0ca419052e584da3382971c4d325c314fc24452df997a14a465f4dc59b8a14846e152dd9a3a14a468d52db994649962948ca49e2f432484881db1e2d396e2638e5a846308c4932529f86ea065c94f52d98c02163a714c4c91c511ad635a8338a533130c94c52d789961bf296ac3f7064d4b4e17781aaa5a3132c1cc8e6aa59f10c41b3471387321c4a797c5e10cba3cba966c2c903754b1e1b492c706c94b2e1368d6ca593162c1668600a58f0d7c89bc3af226d4b1621a85d8a58741bc1ad4e5d872a39743a252998a264a62960c5db0aa14afe22b91d88c8f191c8f252bd8da20f7295dc6270ccd3bbe0cb8eeea5730e3c7ad52b786ea065c02050e9832e43a2958d2b10de516e6299842304da16e238fc1670cee1c7a95ac375149d4ace683819716fd04e60c78138a56339545275099a1321a82957c5270a6238b2956c5271a294aae2188368a1170cbc84552778bb649da88cc36b22320c6a954c4c31ab14a9e1148672a54b130c6a4508ba116453a951c32d15e933266728161199148ce0b29232a5430cbc18d4733866a05943995017a02e006a94fc4751c8a1bcc35286ff1cee43a418246638cc6138a94ec4c31af94a6e1978f74a533143490490caa52f077c17b52958986359a874d0e909c54a4e1b58f68a43b0fac90e529186520e3c89b521986520fac90c528f82b6056456b528d83ce07b4029528b853a06aa944c21f053e02a2943c2630b554a162658fd0a5073b9c9085281a45a304a92ac32d24a949fe14f829d24e149f630f8666a4f70a5410f527989960e4c7355277826a1394331c6ff0cc549d633086671cee1aac35291b70de549ce1d283baa4e3) (ReplayFast.packedGroup 6 0x4f8664493df813a32029eec7910e12218a9edcc850136358a9ecc4d325e54f5e7478144916b22cc45a8488a7ab05848c453d38192493a9e8c33b279f0dec1864fb988e63ee295dd2bb007d4f36267917aa7970fdc82f53c9898a11d29b2c4c326c94f1e1c98f66a78b0e5485a53c38a76162a3a8c4c70ea14f060da90f0a77f056409953bd87b23dd29ddc9f1141a01844e453b987c644aa9dbc38106193eee094848f1f753a8e1cd831a80cb01947518144a76b104c12a86150b294ece24e8708a763133c8e548c3867a0c3a425c8b91096141446153af8a764eb626790a8a757061c25d53a987360c7a494c00f12514e9e0798276a74b099c9d1c1e3031d4e8694b8155059e0bda9cfc32d1dfd4e761b88e58a73704f48a2813ea52f054c0ee8154a4eb05c40db8150a27b30141c98c02826f04dc2b050f7859602ea840c24303e20832837c40f001a128487b80829e030bf47804ef586a610fc37286df08510ce618a83388e6f037c08e467788ee13c20b3c1670cee1cda3ccc7970f320012765c2a303512aa6164929692c707940d4496181ce00124afc5390ac125761df84268fcb1f8c3f2800492b7077c0e04959853209da2cccef50b312556300858492a705ec09d495185964c9a493c1e32101010e0218aa506b7027454d40eb86b641bc01e40e5892a4242021c95101d62a6c17f80c90156029c1f28aa904122a440938f3901ca010c16589270216393c08e4927854604fa021c0a70156048c092811f124e02e4021901b27260a9c4b040e585fe048c08f80e501be07d44ae495181d62a6c17f8123023e026454380c90f26029c4ad80df000916c61fd905e81d70bfc0918121023e25f4064895f014a1e244a88005016a03ac076905f12a625545568f550b6225624afc97d0192095c80180a9155a0a7c05490030246047c895895f025249d43c5495f82060bfc091811f000a039406f8ecb12ba257c7a485b10bde258a4beca9b12f7026454349718192029a4b0c121023e2584050897112fa151c4bd49618246047c4b0895a8d03056c1968f73227a0c6c7ba86a90d621aac2228e770dd6183c09984a9028e05141448249081615240f9820d0d021b541ee84ff27330f147ae53978576044276ac2571da915ce3928e3f0d5614cc1f782290ae640ca9cac61f0d4a005418380bf07b202aa9c9c10b014d4a9e1f792a6a71312342444e9782b23a5a698cd311a3e0dd45c1537d86be10e29bbc261016d4ace140824b0d2148fe16481e105ed43ae27a84f1054a17ba874c477238d19969c490e907ca1992874c12919f64dec0948cfb247e43a421690eaa1d304a46808127198e405467e937d0002120c9c981350266064c0ab90e9075e0ed41db84f500a64aca874c12926ee43a491f841508fa12ec73a85171a0d4e4e0948d01247e4e4c639842f1a1a13349bb865ea72704a404c8cfaa7233ae425d537782524ddc67d50e9825233ec87493778a6614b4681912b1a1543a609490e926ee340c80a8cfd1a0a0fac9c886610cce39dc35586a527260fe467f539382520004241832d149e1bcc18b836b071e0d541b28d00a72304a40938cc71a0a4df4099815702ca2bec9c7c0c923314e3646c91b92717136c46a538982524de29bed3890002120c9be83af27030ea41b2537da71204a467d923f26fa10b49bd537da71204a49c08cfd26fa343467d8201247e19942428c7304f609b444e938b0ac202b44518f5706060df444f538b87ca10da9c4d37d247e19949c483e508654e26094937d1a1a3404266938119fa33ec2988201247e105421c8e450e761afc5bf938786e20d6a9c0c12919f64df46868531040248fc20a8665090a0f9c2b080ad1e323d5c1b583811a024c4c739537d82524df49c0901519f94e060948cfb21d60c040948665090a08049be85610bce341c2af923f08621cec680838d06de4e029c2c10300a14e0e1da84f0a6fb04a49be8664a70319940948127198e15542f3873b1a0e2dfc0cb91b8a50f12f425b81eb1d9149d6165823ea4bb09e416280f2a4a715e492e83fea47f19940948cfb013a3d24681511387c6404a875c09918e543a60948cfb090a0f4c9bd4ffd88fa097c13184bc93fb21bc439831510ed199687581290cca34140938cc71a1233ec104847d1ffa27f41918cff21d20dac1d8838519fa0cb4527886f11821a9c943866922262312874c12908fa27f41918cff21d234041868cfd065a0e4c45b49fd825243a46808ffd024e331c67d82090a4e120c1d383ab09ea064c4fe50e99ffa04a467d8127198e0824293800109060df4186836519fa0eac1ce839f09ea33fc0df8193065a212439e84ff11813ff60948127198e0004241847d1a0e3ff468090e906ca0c8c1bf837b19fe2dfc0d68cfd032e0cb441750e982520e9c1d5839d061a33fc67e8513065a23027fec1291a0e049c6638cfb0412149c26386fd08ea391433486a50dfe3ff41d383ab061a33f41b783050266127c46a4ffd8252341c0938cc708fa0c8c7fe8cff149e33f4186838716fe06b4874922b832e20ba875c12919f6049c6638d090412149c000848307520ebc1db83651a0243ac68384c70e7a064c0cb805316fd43ae0948483075e00041d483651a020ed468484f5032604a40938cc719f6082429389fd89961cf2332c129024e331c6848cfb0412)))) (q (q (ReplayFast.packedGroup 6 0xedc1d78ccd06ca075430880c5006619140d48613010601641cb805f1c7a521c5794d318252049c00780090f32332422e8453199a0edca4288cb117e07c48b3889c999b1db43c3877d03e2459c3b74cc9916e0edc3ba4799999205640b28d1682c711a423384630252000409387950f261e343cf845d08a61eac3d185ff22ce17042d687990f5207c4156828115da1784664874d02c63e12060c12704c609a417882f5293203042f2879d199a1e3c0d4804d014d338e006879a999b09a406094990eba17943ce82670f1a098c3c9825d0f2a51ec2ce85a10252049c23e812d075e0c8c3cd800d291e338a2f2c26904ce1e34131879304ba1e542a085e50aa602aa2f2c75d03aa0494093824105e20bd43d48607051a112c320878f035606a426b80330bca1d243a686131f0a020415a80591c7a1e42320c36b0002120c0938193025a00e426f805309ee2dea060d4990b3a04a4093826704c6097413482f105ea525c060880b0ec633340d48803075e204401c80ab0aa6208c32084df17122eb41148bd2999b099c0609499292e33341d78810999b099c3b182631012097440581230002049c12082f105ea0bb41b58053035619042a985e72852205c13c881d081a1114406860b03b23332320c36b09064e0a060c0c1292e52642d080010906049c131825d04820bc417a82ed00121db432083af0ee6014c0d58d310aa64e0a698c76b024612142b087790bce50a4206844504f21dfc3b7860b03ae33361568fda8c831dac094812703521d940968cc903e21dbc13c8641075e1dca320c7650252049c1b58ebf076a1dfc26e8cf702c23332060d497293251ec2ce85a1090a0004241812704ce098c12e826904820bc417a82ed0156029c1f38553075e0ed41b284f1016e06ac06080530c824e4c8e986dd019a03842eb85ff23d22bb4a5194191a62222443981f111415066418941911b134c61a98d30a947224443c81f1114d34c609481271a622d14a50c15b15e547a640988231022206c406835323d12bb60938aeca93f2c841968b22951f04a4547548d82b62bfc1968b00a5472bc49518aee95db523457654978b3a098c12e8269292d52761368b1ea92f02ac1f2847d292d526e004800f0ee152662ce847d04c6097413480ab07ca0edca4bc32307fe02eaa4acce322b25236094948ca92745645908b23065a2ca28acd15929230cc419a8d9899c7049c5768ce306623392a44c129024e52244168883113a04b40078aed291f2be41148ae8a91304a40939489290a003c0f8882f025a3322a44c129291204b441581f1291b2bf4a45c15b165152260938aeaa90f20140968826a90b202c0078884a90720cc18a8836a9031eec3e583150f8551fe14280cf21a551f63c681430f2151ee134826723314c9e0949326a5f3043c97c85f8a8f3182c0eb8690a8ef116c230890a8a9315241278594a8eb0b0483b4e03813a380a9f9c00104f60b0c9f954738732213aa38c129037d51be858866b1c7e39dc09981f71eb951b61d584baa8d70eb403954699e92364aa33c25b059a08faa32c6650002213c03d81b51839518e04e8d80a8c30264648545f813a353283cc129017241e405e545d8252049c003800b001221bc404945b896a062a31bc44b0102178c3a18636a8b3121c00080510142040c7665457824e04a40c58001002e09940c481e3074e014aa2ac09d1bed514e000848306fe0d94a28c3ad00a1513e23e83af076212daa26c127069e512ca278aef15e20cb4a26544f8252049ca25816119960cd4a26c8c5093a2302a25c81d1042126c4075449803a049c3d3879b0f1a128457a800d0eb9511e0f18ec8a88b12140949445131a1572a22c47d097a049c3c2891f118e208c00684a115e9510e47483151189510687b811ca87f22c42848846a87b0fec90d5427824e509aa1ac001024e06b414b9434a87702746bf543987b6371aa1bc4d7032e0dcc8dc543580a207940d5543386de14947b454319a9208246c651dfa3be1d2aa16c12703c650b2a17c127285b0a5c0d4542b89da06b2371c40f0b33093c37185470b3150a6152812709d6509e0f381aaa84b04a40ed81bca847208c38d87aea843027466b540da81a319299ad3351b05507e643841f1911197632e818ca83b36841b88db6a82f505c5c9541b80762e72a0cc127113e23742d78d911746065c670541786de2e5aa0ac11501e1504e02d87b2a82322bc45685451145503e3e383030f7d50365b881971919502e01a80371061502643289190a0a23aaa03c483024e501c0d652bd88a20efc20092bd0dcd501e27881e7035150162298ef4a5ff0004093805125fe0152a01ccd7013a333a679cd7306e23562676cced06e233caa00cd7d013a35229ffcbcb013a2eb282cc2c520b12a3e5838b5704522ca2539c4990252049c0218a75151e0584539459784a612742cb53fd83b2020a78dc12905fe14f411e83fb017a3c6c1eb53fb892a47329fcc32708f20f4a9fbc11501714906197839524814fd61ec83eb273d4fce079829904f1439e26490e6a7e3032405c4e1b9c360824679417582e205d417b4b5596aa2bd41048b28a7df0e9c9f6c34706194fae21c83d6a7d30f8480a53e785fe14fc7575301868a007a96fd3010a5e4b7a9f2c2f104be4e4a984c41f1cd53df67be9309098e35e29f1c09d1a85) (ReplayFast.packedGroup 6 0x433c2a754d187c6400aa67c5310a5a37d2a66c099190d532e1fd83f91bfd3dde1968f77149d53261f29002a98f421405454c588ea0cc47f254c3813a3552a60c09d1add52fe18294bd8d461afc83854ab88b252aaa4bc459292d52ee0f5825905ed440e7a58035220552e60d793ad035118ee296856f0e521bda117c245028608ba2cbc123089218ea0b3c49d02ce165a38fcf59001a127c38f54b784ca061a07fc44f052603faa5ac2b708be044aa59c00b048e104406254b185d60bcc0e051c989e2472427a520587d202b27c1c52f0a663292786c60b0c0e246a173c0031f050b8e2398e5e85c30b8417182e71e19438e29c90e2a3f30a4c8fc50a78242113c85386ee8d9f102418186ce8d6b126c35a9204a95f154c2d554ad87f20f42a55c5670bf152a62a985a6a6130bc4984454980b6072c041440b88161522a53c11f00ba4652a52c3bf08a247628cac45f1e391ace067845b21a90cde8ca86b3066d3e060128f810546014202bc29900ad526613485a6a92f15b42fc548f862a0fd2a44c5790b4d521622d90d2a8f7334c6b381971729438612690e086170dac26f830309f20c2c5db545d896a3af42d485350ac14c2617982a1054a04fc0c351e98b56062c0c781e31d35476e0da8c1ea3470a5416182f6a20314bc88051718a5e4c22331c4cb032e0dcc2898662a11312542ced17102a1097684483a9276d058e2958f05206501961cd81b500c903060b180c108fa099c131825d04d20ea41d3859d061a02ac1f483fb0175459e09387930f4a1e6c24f8b5499c7526c671875ca167075c0e7883a9fb7213c472850311dd3cb68b581f1287d34c6241800106d2238ca51916a93fb22240a1884e8b3f51f43ca420785020a34457416382c6098c13482070b3e1e4ca2e800f0ed60edc437420784d2099c8cc816301820004241847d04c6081c4398f2d064621bc69883b9076621ec25d8365061a21c424f8b3916822d1418189fd06a621d485988789a6309a413182672332081c3c98f2d10de104412e886b02c609043b58d3103aa38f402c8f0c9e5b09a413182672332081c12e886b02c604a417a82ed076e06f4698c76b10e604a4000884300ee050c02f8ac8999b0bd45a4c2ed0379167e134825d04ce058c33a8129024e167c0f987989617003ca4d8849077214144604ae98f3e003c45b459f84d2099c0b182f505da04a40de825d0cea167c000848316160ca41db83af068201dc1b28ae9199207cc8b54ae9825200243cf8ae90f212c2e0948001090611f425d832307720ec4a4d807706ca1e7c3c8875d15d3017c89e46758f2a521400483b70ed9167ea3e8143001e002442483b70ecd081e12e826901760bb42cf91dd02520bd41768207037a21a22ffc893214a1db22cfc12702520304233816305da050c8ee825d040e226a233c46715f9081e060812702c604a41038b5515da119c0ad8aea88cf2c2c1048ae8840f1814060816302520974134824105ea0bb424c81bd08ce213c444879f056a07240a1812315fa2c2c103867488cf18140b180c104ba09a417885090a021e44422885f05720ee425885170ece21242f9841110ca0a3479641638252099c17a82ed08ce167c0b188128b3f119c13380c108fa16761d483ab0976168a233c59d04ce09a43c6812704820bc417a859f075a0ea41d583a700361d8c407881d072e10440ec84668b3f167c133825d04d202ec2bc882510260ee4280881c8b3f099c409859f0b3a098c40480c10002120c093847d04ba09a400d8b55015602ec2bc874d07620ed41b28811061a0c8c40783e92546527c1e7820910360d4c5a4459d84ce09a43c6812304c6202412e880b04820bc417685e5102616742b2859f0bfe0edc1d783b50ec6204440e81d90c161d342bc8819080e2bcc40681f1055a0a048ed4af384ee09e42e680cd0b5a501440d474d903a204c28088248bff1e342f288130246202c23e8323101e1044005876307720ecc40e8811061a182c8ac81f1101a09dc13c80cd0b5a501440d80ef016d167613382690f1a1794409812905ea0bb40b1c1bd0c06201428488248183099c13480c102c61e342ce85e5875a0ea43b185a18016203a2cec26704d2058c3c680c1075a16741d48411101d16760b182670ec609a43c680c128f6049c12082f105ea0eac1d3881d03b2119c1cbc811103a1d8c000848300a6200c27a803909ba2b020b1c0c128f616742d08483024e099c131825d04d20bc417a82ed072e0ea41d583a702c602ec05b80ab014e154c1f284f107fe06ac1d0811d01c25222233c611006606a21cbc86b0f260eb41d483ab293621bc43d849f151d058e06083a7075a09a42f2879c818351ec2ce85a10a82099c131825d04d2090417680c108c611940b183971012204c22e8453104a206c2ff91670b8216b44068823050217848d18746872f0304234846708c616742a0848508fa098c12e824105da0e5c435887308ba115c229888110ee21e42ff91670b8216b4436856110fe0ab414383cf0bc20ffc3a683231f0a0edc0ea876a872f0bb4120826904ba098c13385410b421674a3d80c102c60bc46988af308ba0e5a579caed111207c445080a704ee03a407088e308aa1fba1cbc5a128f60974133859d01820bb4120826904c615040b18d3115da11940008483024e0bc417a8453292e)) (q (ReplayFast.packedGroup 6 0xde2494c96b125225024b5c00d001225aa88bc15902b62c627ffc5270412445a105c12d0415139e27385f0971f17242f8455584c6155410f4b8b857e17e232ec65d01fd2a5e5c58b85171e53245b74a7794ee2a5c7ff4a77874e4c7458a84d30e2229da98ec3e316220f641b583eb06124c7435053a589a60d829a9c6bd263b1aac7e651b787420cec1905103813a2c5a867cb1306022bac33281291632062c1a7815b065a203a863c53726393a560ad8e94a127166c23b91e3097a07ac0c34fd98a5e1bca7d4c537099e4d4a7b2c3fd0922473279ec21d1d364dac9d2855e95570b1c3004aa78206029a552c02d225d2a8e29090cf1f512a6e0e89102952f10bc53b4a9188f2157a543c2ed05e209e253fc3a9076e01d253dd26107363d9253bcadf12fb0264587497b873e0d921add3ef064500464bd80eb153e473453d832906b62a94aae8a9d12fa29dc4bd80eb153e048c0928479091a0f4c55383d9002129ee0758a9f06b62a94aae8a9d12fa29dc4bd8123024a0c9423c848d07a62a9c1ec8335002348448a8801092fb55644bdc0eb153e0d6c1fc8aa48c5f0fac4be40eb92f603ac3178a7e81d72a1c53b8aab065203ac53d80c9220d25ee5438a770086557454e8aab065a2a9c9a58a97065225ec55180eb14f60d6c55282ff024a0e3c1ca8a7f010e39bc7d981b302ae060c0a28a910cd639dc72781330eda07cc54d4aab950e29dc0218aab0d421aac18e8ea987d63c52555caab0d560c6c55586ab12f62a8c0758a7b2aba2a741ca8a7f063a0fac1ad8aa505fe393c24294f295572aac5438a7701d629ec1ad8aa505fe04947548a7f010e393c3b883a90ee93aa6092811f218e018a555ca8714ee010c4bd8aa301d629ecaae8a9d06b62a9417f8125072a29fc0438e4f0eda2a6c18281fd06aa3d72543c35b154a557454e897b1546048c092832f00221874350861b0d5246dc183831d07b20fac1e9851f1eb90d7619791b706320d741f58415060e25f61ec83d092f70d6c55280eb14f600a417f80051536120c04c8a870c5710b48e340eb92fa25ec1ad8aa501d60fec55540eb92f603ac1f5862b14fe557454e8ea914ee010c015835b154a0bfc091812126de001454b8a9b04521e5405087b8955b032405b40eb8c5629fc015835b154a557454e82ff20062ab40758f3d07a93aa6197909292f7557454e835b154a25ec1ec955f150e400c1e880eb155925ee54d897b2aba2a741ad8aa520be2ab429880eb07ae3f645518371099a3da2075c35b154a04840928415085a2a8c1b884cd01d518ae315897c8c5f557454e8125023e018c31786ad063e4a841f5955914ed18aeaad83d92aba2a743158aa306b62a94092811f085a3f641eb83eb07363aa27ecc35b154a0484092847f21ca0dac01e8fd90611556eaae8a9d0c562a8c1ad8aa512fa10b41ea83d108fe0fac388838f2ab5557e04c8a9a8c570484092811f06e20e5401e862b00c555761ad91311549424e0918125063a424c008555b824a047c754c0631d520c7a8b8c4cd22e13eae0a78fab209955660218f14aaaf3f3c191555582de4daa2cec4790b39011674d821d07ca011405653c98a464f22aa9c493275d55460dc9176aa9f468c16780f0aa9b131ca70554b876613d27f7c0251fdd4ae673092b91c9548360be813a9c5b08a49064e2b9c7638b42948e2a9c7714bc2958e3a8847108c2128d6eaa930dcc72f508d872a423478c553782f254da8a3c4cb228d551e0868e98aa8b12441fb91cca16f14a485b4693850207c4349868b04dd550e0e7828905d11cc62248035051e1cc2aa0c0d101f954fe0e8844f220554f616191449dab0a5476a4f2b8c0e3caa1f8c6990db20fc2a9dd3ef03614e2617d9388aa7300a4897519f8916467aa9bc34b0e9e0ecc00f5535865a54ce1ca831a9e070bf4781514f86ea453aa98c5210b26425a1acc39909960dc41ac552f84ae08fc175821ea4d31334934552d892a054aa95c1e9012d3dbe1148f6eaa5314b42938e2aaa4f09940c7527da4fa004aa92c531098a5482a91c1fd03ee3a52a90c15b2a1b3d743798e3f1cee54340a3551f818208d42c5551d86e23e2287cc39321f13cce06483b31e65546e2658e709d47130c7ae86ab1d45546604e8c88aa2f0fec8a5531784424c5a660c52d0a4e3302a8ac099190940de8bb82371f570b3c05b4cb199620cb481b4cb19f5632c2a89c0991915544604e950f81323222a86c1f30265542e1ba8f68aa070564a8155098132320aa83c0c9015602a414f821f04be4662944d289015554160ad950384523a52a80c3d9200553fe29885271c4153f607693f0a9f70dc45cd54f9899a365aa7bc5310a4e38ea8e0d1c109513a5674a8132a9eb105472c54f3a0c20c1aa78d05f27ea400aa77c4cd1b2952fe19794bea9db0bcc17a821ea9d7032405480ab020a037c10f8257016d53a61c98f72a9b30594a6c54e78a4e35fa785c32f02b23c2aa72c3951f7d538e263836f256153861b790dca4a30e4c1b78f72a16b0e4c85a9250a9bf0ff411e80bb242e162a778c3751de138a62618e289de3065c77854dda5564b3c1c7836b1ee5536e1b592cea2371abc352831b22360c1288ccf5d25621aac88c54d98266197ca6bc165066204cc33086ab0df60c6c27e84a6a9ab14c42938df2a9a714b42938bd48a9f) (q (ReplayFast.packedGroup 6 0x1ffc22b845b13851ffe3ff83df141a2256510850513e11ffe4f78a070fe7141450947d7823e049449946cf912a0b7c25d847d10ce14dc2f390c7099e156c131933922fe2184278957309ae15042d685d110b2205436788e712ca1f5c45586070ffe15b44c089f50fe627da3ffc7ff142d239e5048a1f0a02286246dc4090dc922ae511856d13f5225616f85e7099e4ce4445c53725d9219e16f82af0a6e3d441e989cc90c3407c42ec2c1047d2166161904c85bf179c86385370ab6098c16f85a890ab2d3c04d8ae490970b4c03d481f8576529a40ac0e90d290b7e2f384cf09e2431cab9829d0a6e156c131837d05be0bdc2fd85d11f5209d489584348ed307643b447d78fae1ffc2fc87530eb21d0c32d87c913f627249dd94b514191ffe50f8a2313121004ab847d7942e27bc2848a068f7b2b241cd8b0085bf55cc0ed85370bce156c26784f1055e431c26b854105be175c2e883a70aee15e42bd8ecd0912033405d809f0d0a1c6ca0446858f9e1ecc28287c287bf100437242dfaae6076c17785370bce156c26784f1055e431c14e84d70a820b7c342810d07be122413b80cd20060e9c1d787bd0b02494c05b809f0fad1ef648188570a0a23821efc68505be55cc0ed85370bce156c2b284cf09e2135c2a085ad0aee15f47d487bd07be03a41d380cd0ffe298c52b8a69136e102476c47ff8e36269c4da850513251a1616f85370bce156c26784f109ae16b434285770afa3ea43de83df01de03a41d389e113aa25dc4f289cf13c6276c305845d0fe710248534685aae60bbc15790c7053a14dc2f3855b099e135c2a0848904ee033480183af0fe61c6c34285790fea03843e54685819a179c26b85411f52273407486848fe7179c48487fd24a6273216fd57303c6076c29b85e70ab6133c27882af09ae15042d683df05be17342bb857b09121ef41d395472812033438d87f30802111c3e487470e921b4438c83dd077e243445f8f5910351fce3f880e10f8d1fb6448888d0fd310f495e42dfaae614dc2f3855b200603340f181db055e133c2b284f109ae15042d68fa9139a03a41d383af05be15fc24487d78f821c6c47589230a1221923e0c7d50f6614243e146858ffa1c6c3d642df8d0a100416f87c1023e116c3728a41145e142452347c1939625ca16fc2df0f820ae4a4b845908021d4c3aa87430db60fd43e489d3062a27623e4c4470bbd1f064f4871b12fd0b7e200811f08b60adc372810f1356194c224948505be1a62342c7c108b61f2415b810f0cae196c3428759292e285c1178a388f93266438d8a448f8325d438d89de8dcb181c22386e487bf55cc1779354855f14dc2f384cf05fa0bfc15787bd07be133c21a85d68f7b0ebc9c143dfaae60abc1ef8721858a4d521efc5e7218e55cc157829d09ae15042d6821d04ee3ab417782c7035200cc1c487d7023e02dc04f87bd07be23f449288db0c0a118436443df8e421f241ef87c08faf1fcc3ff87ed0fd20f7e204830307bd1b9637287430bbd1f1609284030dc91ed61d784ba8f030e2475c477785a24132157c5e7099e14dc2ad90c704c655cc14e957709e2033426b8541074e0abc2e88fa904ea03a482688670e361f5c3da85090f890abe26784f1075e0e241d983a71e1a0bfc23d829d04c6135c929939123221a7482682f70976007c0e285a90af6219c42582af1116214440a877711ce1da612281430e3d0abe15785cd0f02141442c885510ba207c3b4478191ee1e04482890f103f111c09292bc855f11ec0a882af103e141440342af85f20bec55c8a75055e216442a876910c2100c22b8447093e1ce2157c5051156225447b8905050e0abc12284471f0a4742433c91b11da1414433539184c617ec9c885a8aaef133c2f3853703ce3e8417b95758ba217ec28b85a8aae7179c2679133a2663afa775c00d1535273626785e70a6e17447d480ef08690f7e22383df1dd6177a4d5c9ab137a14244ca49cb9396273422b95718c0e429a4dbc449088e26da8f2c1d30a292bfe4f98b3902b62bfa30ad1e508261852724c39b1c91138699c84e123c53f967f290faa223130c88853c3a46a0ff4246823d240e497c05e84b5059e4f0aab7c23904660bda96ac49125a90d86269842b06c116fe2bd91648b7b16fc2de50df8652437aab6c53d07ad55ae1d4830ca2330cb488c5569843a02b2ab3c32d0c9547ee0ee82c923f5559624a8150aac7040c76353c387fa12449e186010b114e6660691bb813a3052337c39b216206d43378f6d0a190d6e19e835a9f3b0c6c7ba86ab273129763118e5500820c2407d91ba944f065c7ce49b38eaa1b6c1fa49b185220a341438a26935b26644d6856d1365268e0aa8188934326c44d084470892268a4d0c9b11342113c52e49b1888a112c22689b0919301ac83e47bd8f7a1c84464526788f60b049335561824a1bb2aafc55307d115561508554aab704a409388bb20d620d2aacc11f0d9153ce44088730a12210a98ed487025a21042848832a0d704b455c4cf183d60622675c7db232e1d92577c60508ba0de255cc9f325460cd41978cf0941f0724004906a93e72bbc6758161199527aea2080b892d72ac455f8ab902b60cb4559920f1575259622b8459141d2506204841112c909a613485a88d9f27ac15c82b513e51b2622286ce86f3111420486e90d92) (ReplayFast.packedGroup 6 0x44c2a085ab019a09dc9aa82f300b204a4093847d259a0ec49b884bb0a12016c0c380170ee91c863fa87ef0c7e1f9a34cc47d090612142e7858f0ba20b042ef83a70aca242c400892311de116c08f86070e4209dc14c86988e43181c1d388ef01d21a661d787d51196113c31fc403062a4c0c34c45df88fa12142c78ec50182120c2e882c10b9e15942d684ad0bbe0bcc13b80cd01d21b3c31f864110821f5489489228d9f1fac46e8641a8ee0afc97c45df890611f476280c1090a17442e7858f058212b40948ed71daa06f436785df0dae0ea48e683ad061a19042cd92048e2f137426f89188c830c3409481270312007c37286d10a06237432088808da31b4442646e58252049c40e88c1107641ac43d46cf88fa12142c784830ba20b0409481bd1daa3b140608ed70b9e12b42d6842b0d9e438c2d546d79fb61b5685585090a0a2472369c8e10fde1b5447746cf8002015406085650b364fc476486cf075a01ec04b46cf88fa47340008073074a53cc36984ab0da21b3c320850911c21fbc36ac4031db119064128841124619043c346d391ba213428488cc8d9f000403983a529e6049c36886cf17e2488460646d1900a210c41387670c822192367c6cf00b6017c3f746cf8f0e1424664468f824e49ea31fc7db0ffa44a43d645df8002120c7d083ab06ca10d22cbc409080623c2256d355052e03a4a0381a7286912ae225844d0fa511967408f7e881b2364418953f0f7d0f7e3bf849b0f050f763058609122d0ce678c82af281e113418188351dd61de2157c12702522ae4157816502b2348a157c129024e0b7c59c4263902e1f643b1881910421ebc401845b0c121cc203cc0790756431cab9807903ce14dc2f3855b04c60a7417b83391daa0b141dc82ae87071224a5c88111026205c407882500662bba19cc4cf0bce14dcaba42e585a20b0c2e842af8bce431cab9829d00f213b41578001280e014404f80b685bf523495142afaae601e4863829d0a6e179c2ad826303ce0bdcabb82af099e122425585a90bf615f47d4829d043a0f4c0d48383086901e629b85e7218e133c16f933909e201e42e8860305de55cc14e83891e690b8616280ef02390ae615a82b9147d01e629b82df0bce4ce426792ed00f214dc2f3855b218e098cab9829d099e13c416f82af26720e9c42c83b307be12242478861095a4e242cb82e50932135c2a085ad0b9a20541ff83bd20060b8419c85df0c7e112423280b1081a0f7436b86d31e0e1c64347894f147a283c4b7440d881a10244b6463f94aa2994522894d0ed228da232c1210a82112423281d70a2a1c7436a83dd08121414519446593ce29644a78a3d14d60aec02e84090c0a465219cc4d7089e1bbc3a087470e92194c36887190e421a3c19c83dd08ca10244a28a31232e274219cca5f13ba290c19c894a85c3150431f80b1058a464c17b8059038a1b3c4d489b91376267c49889af12ae1174204800d088e0b82367c5150e3a1c5c31e87430dca1f2436785de8dcb24bc49480828d9f14044de463f8a8218fc36785df137214144ca46cf8f9226bc4d28505132118fe3a087490ca61c6431f868f83ae145231fc9a9133625e4498833980ba52d203cc5370bce156c86382632ae6133c27882df055e4ce442c83b307be122424788610932135c2a085ad06720df497685cd102a01e431f89ad0f921d2438c8ecd1f42071428a89bb133615b44da463f8bce133c278853705be0abc99c83b306fa4bb419c84d70a8218fa03cc5e7099e13c429b855b05be0abc99c83a7218e098cab983b307be219c9768489091e21849c4859705ca0dac26b85411a1601e431fc71b019a3b3203cc0790c7e310c6ff81b50732263a31fc0790c7e313426583931d2224b44d489970ed2263a31fc1b50736263a19cd0c70a6e179c2ad82632ae6216426782df26720abc1ef8489091e218425684f1074e165c17284d70672177e5298a41146a25243b48a6086730b7c29b85e70ab60abc26783df091212b427883a7218e55cc2cb82e50932177c52c894f14ce299451e8409001a075402f83390c7e020a2efc5370bce431c267855b05be0abc1ef8489095a13c41d395730b2e0b9424c84d70bbe141449d45df83ae145438e868f0a0a28dc51d8a330802003419c43df8bce133c27882df218e55cc1ef85978bce133c3c084f085cb14dc2f3855b05be4ce424c84cf09e20abc8639573053a098c26b85410b5a0b9436784892712123c25688610dca17447d48859102a0ecc2ef80b1058a0bdc0e287390eee28545118a0513f6261c4b486050812091c506845d0b2d1dde3e491f913091ce63a387490c861c6428a8a0312ce24e4a5989f88dcb126426b85ad1ea21ddc1ff900307661a542efc6e508c61ce438b87430bbe283422f89c88e731ce422f89371d6a282a39cc9c70d6e26fa372c6e5130627fc49b8a0b140e283422784090e711b963da86e511291ed63f989ee8dcb1f5c3e486e50e82102432989c113da465c49a46cf8bce133c27883df88fa1ed2172c2df09320abc29b85e70ab6133c26b85410b5a1b3c2568489102620644118817103a115c1ef87c905ca1d2438c85148d9f179c26784f106fa14dc2f390c7099e156c13182df097611f4278957309ae15042d6886707661b3c3bb87d70ffe28244e28a011422287422f88da8fff))))) (q (q (q (ReplayFast.packedGroup 6 0xfca0a5c101090a120c1b3814b039e17621b3c101090a120c0e785d0856704a442e41cf825202e4a3a80bc82971fd420088010c0a116400085ad0b921f94159814b0ff6159ca5587550eb21cbc20587df0172027c3d6812108921bb20a5c801000217243f282b30c0a1fd40808129024e03042aa87df0502052c2b687e1047e02e417582ef293215042f381ab0fb600440648665018204a409381870fb204b40aec15d15d5052e2d688010fea116400085c90fca0acc2fc87590802181408090790fba109c28487ee82031214000847d0b5a15942c785df0296073c3fa880108b2181408087f108020d9c2e487e5056617e43ac8427874e1fac1d684452ac21d821b3c4011002116424284830b5a17643fb829b058209dc21e83bf019a109c8eb86e08203073c40087f508b2052c2ef847d1d8a12142c785650002120c08085d905360b0413b80f3049b028405c41018c0a049c2aa87df000216b42e483a70fca1fac159828107560eb42fc87f90ec21d4c3ad81d9024a3a847c28101049a1eb4050878a839f052c2ef847d1d8a159424385ad039e15241b383a907560fd433f88ff1d9a0334320467f818211f4a5784bb27e2077476443678aca11f4242858f0bbe073c16480b90a92000424185ad0bb20a6c13b80cd01e619041b3454988fa12142c78ec50182073c164811f0bbe159424185ad0a92176414d8277247e0334320890b122a247432ac401087a182ca524549890a0f641e981cf28ee047c0a585df0aca16b42e483a707560fd421a80cd0c821b3c48588b1123a111420082b10c1618621fac129073e06fa0e7c14b08fa3b142ef8129039e17a405c921707520eac25d80c92611073ea3b814b0bbe11f476280c1090a163c2b280010b5a073c2a485c9058209dc17b80cd01e602e41fa8641122a21a441282bb03d2043c0398655074a1b7c1a88429087a0d9a2a4c1cf08fa3b142ef814b28ee047c0608565090a000424181270b5a17641d48325074e0eac1d6830d00e60e941a8914b0862557c856867f0932166c2f984d709ea078c0d494470066001c3988b8b0ea61d5c36386130e321adc90588530a921de235bc8d50d6e2132398c91d1196237447f860b06f119fe0a5848507560e9c23e8ec5075203042c785650b5a02e411d82f703c6515c085867f121622c448e884111ba23fc3ea84010c161aca33fc6410cfe228c06787c68cff19fc76c86d38802165c45e467f889211143df41cf829600041fa946b039d0fd60a5847d20410d9e05088fe839f11f476285df02960eac0ab9477023e049c2aa80c10aca000424185ad074a0fd41b385c927020eb425d801f295e1a6430282bf17161d6433f865b039e465c281877e8d330c3446e88cb11fe1a2e18182ae87eb51dc08f814b024e11f476285df0aaa12142c785650002120c2d6835f0bb20b0413b80cd01e619044408869123a092c15d860b021e196caa1884103af13bc02681ac8297049c23e8ec50bbe155406084850b1e159400084830b5a052c2ec829b058209dc06683f500f6075ca79811f28ee1904477886905760184087865b0d16209412586d72852210498e8a7d2a851a2e16086d287eb04a40008aa900ea06fa0ebc7ef100214243ee414b88fa12142c7823b0295073e42188050e62075c0e7885f2852209a0a5c5df0b92049c23e8ec50aaa0304242858f0aca04a42d683f50d16047ca3b814b0d32181415f8b8b0eb219fc32d811300b206fc3e094f3054e0bdc0e287310a12228495988128e63211c95988048d33000409388b111de22043ea882505620a04153824b0d3250a491f886900f64c740308bf08d3323bc08f8129123a51e4329811300b201840df886882971a2c2ef847d1d8a0304242858f0b5a052c3ea82a70d320bda0a5d47708fa12142c78565057e2e2c3ac865b022601640a587c1054e1b4ea5d86d68d17049c23e8ec50bbe155406084850b1e159400085ad0fca1fd440087ad0fde1f7c1598459054e17e417b867f0d161f6434cd4bb03ba1b5a345c1c50c0a0acc95981250a021d840f687f8896304a4093945a87eb11f476280b90bbe172409385550aca00042d680fb02420fd434586050e62116434c86d30fca0acc2fc867f096202b2369c565025216b415f8b8b019e1d64450865b0a12044c4238059037d12c60608553295e028c75e84b10fbe1f643fc81d725651a662d685650e6211641fa80010c821f9414282b30bf21d4c75080fd089a0ebc3f5468b8bbe172448588011162116c1588285019e1a2c235c46b21a51a2e2e488b1019e0ac42d682851216116c08786550d1609bc32b86db0aca117604e83f287eb11744858801116223bc465845b0562033c18a8403021e0fd436d865688bb11743988699113a1b4c3f347318fea2294369c0cf0c811a6600084030d321f943f782b3062a26cc2fc4699880619045c580cf0eaa228436d948e8bbf11f4242858f0aca120c2d685d10b9e0b042ef83a70d32118c1d7845d0e621b4c46389090ffa23ac201831513662e2a398c7ad0f961174a4087bb1716100c4d9446381d2256222ec46308b91b4e34c85df074e15942d6844f075e1cc422ec45908ba1b4c45e473188fa3b1424184850ba2163c16080c10172177c1d383af089e0a4c09086990c0a15942d687210c820afc5c587530eb21d0c32d818d0bc6) (ReplayFast.packedGroup 6 0x1fbc3fc87610fba126c18a805f18810b7614288a10eea213c47288b701b6016c24d8be8850b098c423876701b601745f24263823e0aec0308f1d17ca106c20b8c46849b238c486850510b5081e24284830bae244c48f81010c1210142ae8207074e0ec422e9408840f1ff408f88d9087e529447d83e92ad611744758f2910c9043e02680bd02520b3405c825b047e15ec33f81990002120c09385ad0b821734126828508d6081c08780fb01e210d41b283f528a60eac1d483ad0cf206b41ee82630ffa22bc46c86b3107d098e07d89a104c6116c3f887eb0fce1d843ed80370615098e0908471214e185c9b88ceb09be4e2a103c46b075e0e9c1d883b308ba0b5c1ee9409040e1fc43b08447024a1c82103c11f05ba081c47a826311c90b7645d8849116e1dc4223881e840f047c1038853109e098e223863e840f047c15d850511be1dd4223805b1e39043e23580bd0172096c08787fd11f61f4c48f88d9023e116c222812d0c121b9c43f872f0815043e23580bd0172096c1f9810f08b60b5c3fd87ad0fd60eac1d4812d0ff21f9c3ef84d909361662087c3f30c0e02f405c825b08fa47340008483021e033421a836507ea0eac1d483ad096e098c10387eb11ae213446a889f10e2047c15d824f039a1a6a103c3f30c0e0ce410382dd09b2178c3a580110dd90ce6303887d10ea1f7c43785452ab10b7630387f9122e230447a811f0a8e1b22131c4850ab602f405c825b0252049c09694ed1d664fc43df87bb296e0ce4131410f890a156c0008483024e043c0968eb301e213dc02a940d0f61043e1f9810f023e0b743fd87f10fbe449c2a2872c88d7101420088f885af116c22b87ee821f181c1f984710dce1bb430b872f0e96043c3fd91270fbd043e08782d7056250442f043f3888e112c467428580020a1421a80a101e10a1624280010906028c2ae83e906f655ac1b2424d809a17342e080bd02520b3405c825b047e15ec33f8199077a452c895828508d609343d687d308b61f441f986d90e56449c05187b688d7101405087d0850b11f48e68699050a1adc22d80cf0562043c32b86db08d60fca35bc1210ff61ff43048405089e476422b87ef074e0eac1d483ad074a1fac3fc87e70ec2016426c849b006e429234cc1210fc622b4457845b0c12101422791d88cff01340948565017a519c05c467989060e9c1d584f083bf077c0dd45f9865e203a22ec129000206f40df81df00e9072609481272645066602680bd02520b3405c825b047e15ec483856527e2066422482bd03923b22224c6650252049c0c588190623445c575816119b10af623e84bd076a44820e7c129024e073c0b0816517dd073e094812717ea056460341c985e6215c3fa81290002120c09394bb03d2078c0c589030ef601cc41b944f00b6234427a805309ba00e45b54199844204a400081b3037e47ec0de81df03c2016453f8075103207143bd8903117a0e3c129906f081e00347af816682bb0574332414b8252052c0de415d836a30320a5c095025200040df81dd14fe007a096c485024e0a7c788821e8203000414a809f274d01360a5804d12160afc0e7845d28ee040424284830cca08a444780b904b60acc2e888a5025a07d443b412d8252096c15988a5024e54bc04f85590f9623c4224947e809b073c22e814b28ee040424281290906049c2d680bd20f202e412d82b3047e174415582eb05de0af40e4804d293215542a085e7035604b40ae81991086521c9f88ec8833306644368829050602647e241998cca06640fa882c8333080c302811f0512071c188869082bb049c66983ef19ad04b6332811f0252049c420888105124fc40c38825025a2a4c0ae404d81720af43329477090a04a4093867f0d8e027c2fc82811f8a033408593f1014200cc0c3855f0be6135c36f804d0d6e071c0cc86790623194c367404d8dbe50a4188804d22420d3c370869910491b862b38503122d1b7e434856710c51b3e0da81128d8f19fc00080f104e2033c3ea85670fa119fe4588567115909c664283ef191107268718101025202f483c81cf04e2159c43480b904b60acc4588609090a0f4c24185d1295208fc17782ab0296047c09385ad2a5e4fc42fc818701420a0441281c90fa909c6080848507a602f409480b904b6120c15985d1295208fc17782ab20f2073c0a5811f024e16b4456892110c61814871952f27e217e40c380a1050220843e881c983924acc06782708bf322042b3887c88bb04a408081cf08ba17e405e80b904b608fc15982ef0cfe049c3328ccf27e2061c5878159104a159c41046b79082159c41e467f890612142e883ef29520f4c6a2456b8ace15ac44d4641924215b444b445d88ba17e615e8d4088bb0404242848308ba452c05e80b904b60acc2ec84310bbf35142a4c09b1901117608090790296117442b8313181a01841d288e088bb04040009079084f51ac03d41cf8202353408081cf090a109c1e9814b020216b40008099013a32f432080f1116202e40fa809f1101109e05e8483090a109c2e8814b020204a42d680b904b608fca5482ab013251dc320810f1216248432b84050db61172213c101039d0d9e05080f2857b11f48e6414b82961fc440087f508b2040424284830b5a41e405e80b90fba096c15e82b30ba252a43fd8567080a52ac3aa86db28be)) (q (ReplayFast.packedGroup 6 0xedc1d686570cfa02ec00b952a8e431dfc3c2875f0efa1d9426c803b172e44a42108bca84ff11f40cc804d239a000424185ad04fe0edc1d483af270213c402886c78dda1b1c36cc48309e2049c0d686d90f621f0ca3d80390d651b6624184f1024e06b4a0586d90dcf20fc37388ea8db3120c2788127035a04a436c8059037e45b406691291066017c41346ed890613c4093800100a206b43b988cd0f7e46e4a0586e7a8f61ace1c98b9684ff121424185d7033211f48e6804d0002049c2d6827f074e0eb433c8051035a1acc02c86e10ee6235446c87bf2372136ca058b9c8dc3049c0008051035a1b1c37087b113161f4c01c86ce8dc3049c0d686dba8161b6441f871717391b6609381ad28160a4c367883b09b22e72367c1d10e2e18da363c127035a1dfc3c2875f0eca1364a0d46b78eca002c3c746b3a2da10c41d2427f88fa1214324858b018206642b2827f076602ec34d881d10322044409880f0f5e182c22b84ab024218fa34dc129024e07a400b81868caf11f48e68127011e02340458ec9035a19f213fc47d239a01341698199081a000403b916d019a013423e91cd05a6066420680bb019209fa30cc08503b2072c42f4617905e115c3e245e3824e1ec4a40947a881b04a424181bd037e50940ee8fef09e619f213fc47d090a19242c580c10332013416991cd0252000424181270b5a01dc8b6827f05ee071416c818b03c6166cab184f329da11bc0928443088e26c420686170f61111e0938909107e11b4463440d889e03f4326864f0c261d2c2f1937100be1414040803510750b66060847d09761ebc41185ab05260b6213fc0c108fa0bcc13f8ec909761ebc41185ab05b3150412741998c920134169847d090a00041d583b107720ed4328807722da0334238859705ee3e8430c858b0296041407b85c1033220643b188111026203c3d788230806049425582d88333000402683b907560b4c324865100ee45b423885971f420bdc23e84850c32162c0cc810501ee17041d8805104fe03341da830d024e16b4206829d035a145c223461985a615ec0578656888f165c23e91cd090a162c2d5854108d61a2444e844710dd165e242847d2a3d103602682d30ca211c400083b9075601dc8b6905f07620ed41868483081a3afc27b83e90bd6186417b440d876200041dc805302ae192402682d30ca211c41d5807722da417c06683b5061a11f48e685ad0a3a11bc15e81250182166c17b8fa107d2041407b85c113421a640068597081a1a6c41b8833107e0b643d8469b876a0eac23e91cd024e51ec54d94808d331214241847d105e22d43dd9129118d11c600083b9075601dc1d883b5061a120c1b2847d239a121494681e70a3207ac28d846f230619f4344882f116a22dc23888488d13049c00690cf055d19fe2508b188cfb049c40c8803102611b4407465787720ed400e83b109060bdc76482bd0a3a17ac27b829d0546029a328c12903c206f2324d3250099186606580bb04ae02aa2cac129024e165230bc04d090a120c09385f328f6520408591d30b3303842eb459584ca151e00e818a8a8b20ec26c883e88e300e402f941716d50a16142882f1066209ca41805f18210a16186848300020d94242812708fa51ec14288b5062a2332142c039282e0a12237c1270ef61d943ba877108db0c54a3d446b8eda1dac3b7826f850209ba220c88711aa227c2208870888f09bc3dc824f113109be156908103e219f4344826e888b11b4237841a8887222447288a110e61106305841b855a1a4a16cc4571e550b5e45e82dd116e22cc3dd882f08ae4352142cbd307de2f2a131c0c90315089e11391d4849f063422791de849b07740de4207840e1f7402f8760840f018402e8766829703040948127029506661dc80c10252049c8c18f4f19e1052e2598cf0821f1f843ee81430cc904060008426809b19fc23e91cd033201342428129090616b405e80b9059a096c11f857b021e0f5c0a585d7040e0404303824d0fee244443c811f08b61014893824f0a8e1cd439386ed0f9a111c05088f2849b04a4000845108820934142840508020b741318a7f076e19240df87830ca6465c4314285823e1104228860708e21b9ca5286510e5e098c893887501421edc149954084c7110447c887d051a0284aa087d0849b1fec3ef8405051a449c2a3872c8297120c00091c7059a1214094812708fa16b42e180f9050a09341d583a9075a0e941ee830d096e0b7402c807323f650940de814b00a613d417985f302161504131845105b20b5c3f587e70ec21f6c3ec84178072102e006896a85b3110c21f87be85af047c3738f1d0e5e0b6415885951159098e3fb88a711a620e435987cc849b0a1400080f90906471c22e807b049a0ee41da942900a6098c3fb88e3117e1df44698839062a017401c8b6484c7000403d82d704c61fec3f587e70fde1d84304843f024a18fa131c2dd04c61824456944301b62a32126c2d70002120c8e3824d080a0fce431833991d2141448b424d87ba000407c824d000201ec13187ef0ff214143ee4263823e098c45088cd01b60ac421f861884c7047c1318847109a036c77a4285890600048e383a7075e0ec41d9944f08ba0a1416ec40508062312142c3dd000201ec16b80f905ba24443fd828511d10b76000807b05ae03e412682dd0fce) (q (ReplayFast.packedGroup 6 0x3563248485024e11f42c5827f0b8215541eb820b01aa0edc1d9830d2abe02b206ac27f0b82170c105848507ae049c23e86490b1615540cc85ad077e0354152822e81ab120c00091c7084210041d387c30eea2394450888911c621cc09081d10c16035420d4421907620ac3d8882d0eca20a441c860b03b20ab409080d50d25100624184f50002013c07b8127281a098c5cb8b9117321084a5143bf809a0b4c000827f0b82170c10580f722da12141eb812708fa19242c58555033204a41c78077037a0bcc117c22f0159098e13180350dcd098e3af80390f7d082e241800104fe17048e3848507ae049c23e86490b1615542e180c10332013416991cd025216b415382f7038a082c0df916d074a033469884170c16098c0f2822f087a45ac0eb83bf0886049422094050a0a215c200885288871db40f8876e877f21dc3b5887110ea100416dc1252809075e09381d684c711f48e68649033209fc2e18127090a162c2aa8483000217048e3820b074a34c4026916d05a602ec09481bf01820a9c17b83d705b607a4395822f07760c3c13184d72ac60e32131c5ad033209fc2e1812708fa1214324858b0aaa030402682d3054e0bdc0e28483000217048e391cd04160e948b680cd07ae04a40df80bb1a620b6c0f4822f0e56105c1df849904c510f63ba81250885105e1d288e5112622a443d81f122d50efe30585150e2a1c6436e8417077e21d220bc43d0da6105c092846912ba1dea20bc44308a61ba21dfc77911462234092869685b7030416982a705ee049c2aa847d239a120c0f783b70766024c04a84bb09ea0c3439380a10b561b9432685410c160b6caad887485b704a409387e9077e29d454a420b8c92013413f85c10b86066408a820a845f03042a994af2abe17cc9f78347070a0eea105c47d090a162c06082d3054e0bdc0478059038a049c2aa8565239a000408580bb00660284064820b284a1a540f1819f00ee17cc1d485410b36105c326864f024a020431a86130d06114430582db10be08bc449464f9e321dcc3b8868b0ef1193678c88d1117a1a2c47844519e321fb422887e911a61a2c45f445191461a5c43a44178ec6207440c880f1022205c40d81250c161144364420b811e0714000848507ae049c23e858b0aaa473402983a7075e0e241c380770be607742a0859b0dca182c10587631032205c40d81250fd1082e3058129024e082c1578ab9093e32c420b863f865e0564695441781362d3a105c771110a20bc44e886f024a082a13fc47d090a19242c580c1009a0b4c241827f07da45b405d84170c7e25642eb463f890e0004241863f07660eb41b284aa8c7f121c09480010b32014c08582f3014206f4766839f00ed1666243812900020e9c03b81bd05e6042c1bf84ab81423b3220bc04d07da45b416984850002120ca1282a305ee07949aa8077073e175c34a9459280d0fb6242848301c6166216cce07065e2d4a13fc47d090a19242c580c10332159402682d30002049c2d6827f02ae0b641f68417284a06b40198051076e0eb425d86850b5604842a0864d1212246446c88eb118e182c255863e882f16b40268649033211f4242858b04fe0fb416c81570002015432783a9075a12ec20b840b28161b9e36d87728817055c00f847d09760c342428483024e1b3c2a28a2b08161dca2a2c7170a891b3e094812717122dec0ac8ac0882f055c00f830d000201542428483024e1d7c3d887bf082e1eea327c5ad009a19240cc847d090a162c13f83ed0002015416c91cd0906049c1b2864f076e1bb4373875f0f621f0c3e9947b00720a445cb83950d9d1b9e241800106ca1bb402a81270db61b9c241800106ca1bb436d80550b5a1c8489484df01322eb2390c48300020d9437680550b5a1b643b246dba81600ec3b2464f84fe055c7d885ad009a11f424286490b1603040cc827f07da473416c800100aa111c2f18157097616ac2a0864d0bc3113c2a082930bc21d2438c847d02ae12ec18683bb05a6473412780cd22da023c03582f704361b9432788330a0a209a327c03b09b63d64459464d889e0a4c79743ed85b2055c060847d239a00041d383af076612ec2d5854107da013c23785e3088e181c227818d0e961d0c3278f4b0c2f20dc30b883287db0b4c0008127284a06b403b8685006645b4066865d28110b660ab80c105a611f4000848309ae19e427884f3075e0ecca1284bb00ee16ac342916d0a82033438d89190f0a231c44c876910c909fe23e84850c92162c0608199009a0b4c24185ad04fe0fb427884f3075e4d548a280cd05b10fb6241800104fe17348e3847d090a19242c580c10332159402682d3239a16b41f683a7075e0ecc206807722da03347d081c501fe013c0f182d881ff11f48e68127035a178c2378121088e181c22780ff106e20cc417863f88ae18fa07fc12728f600d407f8b96888f049c0d6844711d503fe01a80ff0c9a193c309874b01021bbc1ca84db11c90fb624283d7018211f48e68001024e50d402a87270db61dcc46a88d111b21efc46991b90c16136ca05845128f62f2c1f690a68db7030400080550e4e120c8e3848507ae11f48e687210e5a0e9402c86db0f621f4c0e8871700720a4431b472d8182000402a87270906471c1dd872b10261ebc40d835328162e5a395c4b1003202ea393c47d239a) (ReplayFast.packedGroup 6 0x4a41659076849b093432089068107010c026808304a30eb436b819982520b3c7eb408388fa12140218585009a020c0cc80ba849b15ac4858569111d0666165932681ab04a4167824c8107010c04183a90e9a010c8cc808307520354890847d090a1614094812703322474481877f0f4a159c004825115f2056c58641998086466404183a901aa0ca4890849d033209443d585010f3d09460048b1883331e1c2808cc881ab248448b850111d1020e8cc8043010603540b3c0ff122e127c46240ff893a128446040d5808646640418ce322422c62041d12108fa12142c2882510421d8c40c878d2896203c2b3800b16ad010e23e91cd009a04a400082d30c9215940cc80d50af603fc021916d015e165c0b391212332020c1c7825100ee06f4a1282f30216014c1d7837f07be20843c6944b080b095430a43df8252049c67182dd07262c045a0815b15e10b760948127168a52845814251871e4664890847d239a120c09383b70766022c047806b1d9613d432b81d716160e3c2108aec82cf04a4093847d23f6059c1db81e91e25059e0948001024e11f403b83a9096e151a041c16700b200048909199045e094403b808310421d8c40e85e503b2423a128c0710469020e02c847d239a04a4000812700ee0e9c1d4830d2936020c3b88ab900b204a400080770752526c041877107be445c583408384a20754041908f0c72241c32182dd0189059e094812708fa1e843d387a50f3e10141d483ad096e00743ae818b03b21e34a248ce304a6445c0b34043809a04540214407874e0b6e2f28396845f448403e83ad199223a4409800f0cfd075e09387a10f3611b43c7404381fe01341f682a70906000407191c7019a066432480d50af60f742b282d308fa473409485ad037e02bc1d2859705ee010c0f281d703c608d4105822f0f421e9c3ae87a30f3a101416d422f87ba048c203822f120d101e12884130c2a030c24e86450efe217c3098a0e846b23a43cf88e51026094c24e8614841720843b1878d1022206c20982da808703fc08180ff009a0fb415382d30c92165c17b80d5015e0384071905f019a15ec0cc85650906049c2d6804309ea470c1c2820a8087120c00091c708fa47341d28129037e0f742f98541080208d40218499233207bc1db830d28965134539815b02ca101c3de879e88030ebc84d838c808704a409382350932062c0038043080e1e843d3879f0f4610043ce4407818e241c474822f845e235a11ac011046a235c384879c846b08d43d087a70f3e1e8c200c405280908d6384890711d208be48884072809048645687090f2d03fe32480d50af6066423e91cd009a000424185ad024208bc07f944f057a12dc1a6825923f60ea4a23807709ea45b413f818d8002100207fc22f0242066402682d30002120c093818d01fe50940d6838509e20c342e085c3075203dc03b916c81ff0634117812101aa0664324804d08fa47340948127046a0e9c1d7837b070a02bc00e818b0cfa42cc6718aed01fe108604c8127281a2b8ca41882e81ff1924090822f0332159400085ad019a03fc200c5c10b8603da11ac2d30252000424185ad061a13d41d48349046a10040de807722da3e8407b85c104fd100609481270316120c27a8f190b5a0bcc20083e70be5103640e84dd10051006241800106ca13d43768545077e1b643678762831b08bc090864901aa0664026847d239a04a40008127031a0ea41d7834f046a02bc8cc91fb031201dc0f1916d20be082c053848309ea00041b28129024e080405483d90ab21bb42a283bf179a2e245bd8bb7244a2efa1dfc2630db61ec216bcc4b186e0dc45b5427f890600041b286c6831b08bc090864901aa066402685ad031a417c8a58ff122da02bc2e085cd0b2e01648718129024e00740c5847d239a120c0538eb309e60e34370877310221a24459418d81aa0134093818d07d202b412b80af2511063606a804d031a093e05780a6831b150411781210332192406a857b07ba0134169847d239a04a424181270b5a095c057801d0316093c10d82f703de02a40df80710ab213cc206846f0bc6111c671953f089e06343a18616849f04a4093812101aa013416980af003a062c2a0822f0c9215ec0cc847d239a0004a1281ad09ae179c33c80770d0a45b406694230e36338ca2288eb222e1ef2117c1210c9203540cc804d05a600042d68033009e0144a1283a71cda08d48b680af019a1a1411785410cba2a9c0548559281108be0938eb3154d048632480d50af606642b2804d0b5a08bc2e08121049e022c8b680af154d093e32480d50af608bc2e085ad009a15940cc81210766120c27885cd076e0c3409381ad055209fc82f80af27250486241800107660eb41b284f108fa47341db830d096e0f74094812704ae4bfc22381ad015e178c0e48121089e062c33e824f086a0ef416b83bf117a231445b8405257d0efe04c949485af0c3423e91cd05ae32c4157424f875a0ecc1db8127019a045404b94ed0a82178432e422f8332192406a857b08fa0edc1d9830d075a013416991cd090a000424181270b5a0f5c11784f10bae50d402a85e3088e0a4c13f8ed529da0a542a08277019a093a13fc4850aba4812117c48507ae192406a83b707660c3402682d30002049c2e180f722da02bc2cb808f05ee17a4105c3e92511)))) (q (q (ReplayFast.packedGroup 6 0x14140de880481071e943c784db0f510136206881080870134000804301060eac1d883b9076a094414281d705e2030407794270be6014c30a8263080e11be12f80a6880f007423e91cd0252049c15e867d19c60b865598ff91561075e04183b9076a0a1400e842104a20ec400083ab008611f48e6804d1d920b84203942900a6075c30a867d2936098c55a440785c2020c21083b1090600041d583650086121423842e1850a09442418043009a121417085d10b9e0b143478463014d0b862f9901d0acd0a16041842104a20ec41da830d07720eac021847d239a0134242812900020b8420384ab285217cc02982eb054e11bc13181bd00ee02bc08e858f20be169c1f48285049a22f446888f106062ee2255c08307720eac02182b90099101e17080830842120c00083b107560d940218485080e11c62e885cf1f42438c21a440785c2020c210825107720ec4021804d000250a42f4840700a61852210c1e108e1101e1d883b9284e098c000805309060eac1b2851108fa4734242812905ee0b2c167858f00ee4d9428e840702ae12cc1268b8d178619bc5b64407824e0af42aa855301590b861288083076a0ee41d883ab008611f48e6804d090a04a4000812705ea0bc4060825b04ca06ac2c2824d057a014c33e80ef0be618541318b7d171a056c5e740ef85e20bb424284830ba2173c077827684a3094406580430106145c02683ab07720ae42f38251242e11f42428585084209341d880012852014c2f5851909060d9417b82c5059e176403b8117082a042c1318bd517622f1c5b6852725a10b6e093935c84a30134021808307560ee415c85eb0bce049c128821f04ae02ea15cc4850906174416282e084a304a404183b9076a14641d8830d0756010c02680010bce094417681bd00ee510482f857b2409094604185eb0a32013487b82f6849f15ec05341d783ae1e7a041c043009a094402680430106030424281290002120c093847d049e12642d485ab0b1e0b2c05782b90956101c2e885cf05c2118c25683a900a2098c0e4840b03160b6c3c64407809a010c04180c1049e126423e84850b52163c0578127080d12ae026804301060304127849908fa12142d4858f059602bc09383a705c2101e2aa94af01550b8624281290002120c2e885cf01de0b848328077077f0bcc0de42b9890617942559342849f01340218083018211f42428483024e0ae41df837d080e12ac27985550bce169c127858e8957121424184ef0ba2173c16280ef26a90efe15c83a7008600041df837f080e013c22c94250dad116609382eb25a5101e1d783a70086013424384850002120c2bd840700ee0474a2082c509561762203c04d008615ec04180c1090a04a4241847d059e06f406a82f3097641942d590e325890efe15c83af074e01340218083018211f48e68127035a11bc1df840701aa12ec2d586150bc600d4228c84110761404419440780860ae41d386d6877f0efc06a86d6877f049c0d6812908fa12ec00f867d16f22afc0ac8b868573013402180830182121423e85ad080e163c2d485a70bca178430a812708fa47340d68263077e51ec22886d707522e7430b891d12061dfc46088d511260ae43e7860508b204942019497089a3c9230bc4dd11ba140c42644518252000424181bf08d201641b28b9707261dd447288cd09ba42921dfc8411076114428084691065098e13183bf1061185624284830af6042c2f482990ba11786000812708fa014c02882a30af606ac17781e303b6047425d83a900ed101e04180c10086013424280010906049c23e82cb015e101c2f083a9003a511c25d85ab0bca06b402882a30af63ab408e85d921c60e7c21a45e589064cba2f0c04d0086020c1658407284a02bc0008483024e01dc08e857b00a206b427885998aaa029a2cbc7c30eea00dc466457b890a120c07180e10bb1101e041804d0596010c24384850252000424184f5080e0d942bd8077022a06f41798ead0ba217642f985531d9915ee2038043025215a60df86d68acf0a9c0534407809a0b2c23e91cd080e0e94967811c880f013404180c1059602bc1d4801d090613d4094823f00861214093847d073e045416e919f0976061c179925685bb0ea400e848309ea00040298129024e062c07f8ce3080e0b72234c1290acd101e57a8abf286e2d4a07fc3a9075a007c203878c8107010c026847d090a16140418421049a04a40008483024e094423486d7059e06f40df942501aa0bcc89080ff075e0d9402984f50ad20d242bd8cf9179e385ca1b8e308af7120c27a800100a6363c289877f11aa20ec01c94168ad723a424e88e48ad3010c23e91cd090a120c1a78e4b226209dc96240ff809a010c23e84850b0a020c210824d04a211a436b80d522420b3c09481bd05e650940df84830776392c13b85d90b3215a46c4944b01fe248428089168ad3000402787c30eea22dc47488e5106600d424d8bce88d311f42428585084209448e68129071e0e9c1d484690acf01c40df446988fa12dc186824d090a161409484691a723494696832d0a8f232c460846d8a062122234c24d08fa12142c2812708da11a466f446d88fa12dc12684850b0a3622234c47d096e0c340008483024e056ca2582651346078c02984f508a251ec3408d5c88a3210441d8503104d111e39f81308843) (q (ReplayFast.packedGroup 6 0xe14671816707d229dc5a041d580020eac3288076810b029c13f8043010a064c2208227014e4164105801d05c2121400084830ba2175c16981d523ba156c885824787560ec41b241d588fa12ec214857925d1048e0c5826a818b04a4093847d01824eac2d5408582460214113820b003a185c23e882b105e1d9435b82470822031405382e110060754a63861104c60ec421484bb239d031600e80c510060b8405340c589ae1d944178411048e1adc0ea8611018a098c322871907623d6441d44418906179c8994123844e11040534085844e082c00e81230c2e121c2428129024e11f42d687950f361d743c480850f1e06b426b84410f26090c1458445297250bc17885eb0f2e061c3d482ad0f1a181c37781d520d911160e281e303b6079c3c6859f0e3e1e92220c127035a000414e81a905de53b40ed81e7023a1794122c3a700ed02163ae8789003a048c01a80a705c21e34671824501090b86094812704be16840c394ed0aae531a113c2270ab2029a042ca6d0109089e066820b003a185c2d682e10882089c23785a0880b08a420242938452191a113c01d0246049c410880b101e1e343b187af0c120954005808510060a4c0d6408582520a3c0e88035010a2acc1138ab68527135ca1484ed1046204422582930dde00dc8f8444185c2082c00e84850906049c23e815719c612f41278441088a12843dd8771006e00d445a942b105d111609387830fa200dc01a88d7285620f2220c20b003a11f40ab84bd19c62c62170c20b003a185c23e84b70852135c170843f82520074093847d096e062c405880f0f1a1d8ca25881d1d6a1c7479394b2885304a400e812708fa12dc0c581ad0852203c3c688030ec6512c3d7800b006a2afa214c47d096e0fce00e82e199c60ae60b38b18849f04a409382e08437049c23e8487090a120c27885e509ea17aca5c94ed014d082e10d8043041602c4053421b8572093c24284830436042c8418fe28437010c058820b05720ed410d83a9075e185c2d680cd022e04542bd80e107ba048c241800106ca04a430181bf07fa0fcc698841706ee110421e940508261e543c984450f2d0ae6127820b008602c4241800107520ebc1b280a701c6442c842424f8416010c058848300020ea41d78365090a014402982a3049e15ec83280ab22161762127c00100860ebc02982b9033e0ed424184f109ae014415180330436082c05883a90c2e16b416985c30b820bdc135824f023a035403b424f85a602c4091848300020d9409480cd022a480c30183fd1a62105c1bb8441087a0d4c1274377839a07643b3424f888210f421f8453049e0dda15cc001075e014c02882a30752049c22c81ab0956040c08e424f88521b74362421b8906000402183a9075e0d941da81270436014402982a3049e11640d584ab023a47742bd424f8182010c24284830bca069c2d39489058a045c1fd92c48437030410580430162120c00083a9075e0ed42438485024e11f410d84f10bca13d48e485eb291252e403b82ef049e047210dc20b008602c41d4821b05e6192415c85f30c2a029a324c21b05de4774021421b8086086c19cc2d323b9086e1da83a90c721b5a105c00100860ebc1d4821b076a120c093855509e2082c02980b10672156609385550182010c88486492911082e0938459035a4a2c255820b0239086e1d783b5075200042418127043615642f284f529da3acc176811d0c7201da2acc21b075e0ea400081270ab2014c22c928b095604722acc21b0673010c058848300020ea41d78365090a049c19c8077023618e4a7694c70bc2442c8234339808602c41d48127023a45b417582ed0572087c085827f8ab202a210dc0430162120c00083a9075e0d941da83290252049c08b81150436001c8cc8349069a49bc12f869d031213d402994ed03ba1504a6483ff0aca09fc1f980c70f1e1e7401c875c84ff4d945ce8b93172e2e54a708b6084370ebc1da8487090a0004241812708fa086ca76827f09e213d41509385297109fe02183b50752045c10d83af0b5a082c80e83ed2212180c1fe827e8437045c10080430162120c00083a9075e0d941da8129024e150410a821b0bca532417b820b035a0ce41ff833b0682062c326865d0cde195c3c1876327661dfa337c83d10064ecc41d465d91ae23549d988108caf04a4093818b035a190c206803917a62dec5c48bad2a0a2f32326c127035a1e3c3c6879d0c861d7219cc127035a045402180b1090600041d483af06ca0ed430b8485025211f42b28587037e07bc0c5849927ba19340718339080a1e7c3c787a30f3a1d7401c8353172d193606685ad04c6063420384050c81082e08192fe8013048c000805309060d94105864d0012190c3c1875d0efa1dd42099404801320f43c780090ec9193646b879d0ee6002600480c68c93049c2ab855507da02a2321c039282e1b3a105c20b102519063d4865d0f1118e609482cf0379185e05a80428bc711f41d083228bc309dc14c8295014d022615380a505ee042c43e81c5011200cc87087828b4304a4093847d1d92062c0f584b689b7222442285091135048e09281230eb912b615383ec895700040f281db00ed11c624284832852079c7d085d0880f247c32e87d0850b06d4332425199c61d8c2d0878c83af02745a740ef9026207417a82ed0252) (ReplayFast.packedGroup 6 0x7c1a183a9069a0d942d580950fb21d8c409880d0f5e01740678be4812b120c0008365001201cc02180950b82180c2c1810f082e34c406380d1840e0a1442740c7890600041b280c70ad6165c5b440c78a0a2f9406887b2812b120c02184850bb2024e88580ac801f049c0d685e5090a121c23e848309e20a94a5c94ed03c60bd400491c900da003c041808f87521b5a041c00100e6049c23e801f097616ac856816700760a1442188490ece00345aa403b839e2b5a007c0090002170c2e080f88013120c093800901260ee41d9800f035a01b4278400f811e0024021803b01260ecc23e83b706460ee404185ad012a033407180b1022e048c063818d06721a6425b800e818f00240218083011e024c04a847d076e0c8c21783ff0162038c30b8485024e44242cc8586812b120c00083b306ca442c05894c68127023c01d8083001200041d983b90126015407180948127023c00483b90076024c04ac8c922da1b5a049c0090092023c23e8043076e0c8c04980830c2e121421783ff022e02542e082a50b0e030417b40958086002405883b90766120c27892ff014d023e1d68008810700241d6808f019a00ec0048043090a0004241847d0b5a020c1f691090bae0b4c0588123076e0ecc1dc832309e24774a1a84b700aa1a64007c00f233211bc0e4408380120ecc00483b9011e07540c684ad007600241698123008602c42e1848300020da430b847d264a47742b283fd076e0c3425b80ef00da13d42f98541018e02540f48083046a0b840b38b0b1631031e2a0803b008602c404780cd0012185c2d680f7012e0854003841703be031c070849b0f35077e44b88ad04de21f2077c04303aa0b4c004803b024611f48ee9325076e12dc1fd808f0162185c09481270126024407b818b010608bc0778b0b0525075624184850bb2002401d82c502460ee436b41238252077a047c03b090a120c08e916d058a1762041c59f0cc901b609382a512c501ae2f5896280770024035806d07721b5c2418001001201b402183b306ca0edc186806b011a022c04783b90c2e1214094812708fa0b4c8ee9325096e062c05883fb022a10d401d80a720b2175c15082f701de0a4c5748675161651f4332403b80120edc1d9830d090a042c14f80ab054e15741f4400f87720ecc24184f50252049c1db847d096e062c186800f0106048c3d788110076200a091c47d096e059c16c82ae810704a409383b7077211f425b818b0766020c2a29371045e141446a400f8252049c23e84b70316048c041910f001e093a091c129024e11f425b818b0d9e512c5e640f780020bdc7d084ad01ed002602180b1001104865bd8bad04122f42042c76b214a21ea004c043090a120c09380850012029409085590aaa416413f4121841604a400e81270012048c0c58251010a0a7c30b8485000211f409082ed05a6087c2c380790c2a116402983b10572202ca258a8e8243082c00e80090246021414f8617090a120c113857b20b2042c2e8830f02520074093818b04a2075412a83f3101e2504090425580020ec4a148052844f089c8958602844f082c1878129003a049c00481230316094402180010906089c135829307620eac12a836507be22da149c1d502ce075a135c3fd264909561058129003a049c0c582510c2e0004241847d07620eac1b2832305be2c1c1ef865113f9089e18781d50252049c0c586170002120c23e880f102e250409083b107560d94408832310260c0c59a8393166507560948127031611f45768b29101e512c818949e824711f47fe9286824304a4093818b0f1a202c410944b04aa0a4c5834009801202aa044c4b70b29002604280890af60b4c0ea82a70416185c02180090be6048406094888243135c00e812708fa048c25b843f19c6059c5aa812110f9048e09481270a32145c09182f682430074094812708fa12dc21f8ce315da459c5aa8b07080a21aa070c1210e121e5413787928013010c0008483010a022407191c703aa0384066820b003a185c094812708fa16b42a085e70aa6040c0d694c921361004235821b07560c8c1ff81150aca06fc004818b09324f74090815d044e1c242038794844f225c0f8887c801311f41918127035a007425e800905c21a2430488c484370074094812708fa12dc1dd818b01fe059c16e4089810a0754153820b008612140008483044e042c055808905a61764885821b06fe179c22c80528113010c0ea8085054e042c05582270416121424180890be6086c13e85d907d20fec99240898086075404280ab041604742f18227003a185c0948001024e15041f2855307fe1594044818b01aa4bec03b40898156007423e826b097a0b846718aed01121e543cb840783e21e4a044c0c7118a104404442e18f1a4ed441041d5810a082c021848509060fb405581d50aba089c13fc3390ba1089e16285e083ab010c1f684850906086c2e785d705a61782042c0a700020214027805103aa13bc13f8f8c83ab00cc09385ad03aa03342ac910907124a2ca768541264a1904203856527690756242848320b217448b6812707120e9c255928a810b082c02184850906089c0539059010a531c0ea85d704370f3c88593cf07d107560218227024e029c04294c704160074170861708fa1554150901d097a087c26b82ed023a178c0ea821b087e))) (q (ReplayFast.packedGroup 6 0x10c01b9429018e11f406d83a9096e049c15284bb03c606ac0609447000e135c0ab838f0932003c01983eb025206340df83a1021e4f5c332410f824e334a042c043006e50a4063847d01b60ea425b8127054a12ec0f181ab0bce406c0609489001e069c1559447003a001c26b8001074e01442aa859102ae12642ed803303260024094812d021e04bc0c6953d037e016404285ff040607c410284431d3e22a20c6c85f0ece0ddc28a8f450c3104be00081b3050a01cc60d412d874e0ea400484850002120c09691c70bb20b0c03983a501420c4c0ae87dd10be1d9c4348849109a214c230860b08120cda096c043071e00241f581290b920b540d981bf074219949eb8d40821f149c104854d025d036e01b9429001204a40008075037e1b5c06380372852010c23e80db077612dc277845923b9036e0008483008600dc2e091c70b8600240948075037e034406382a52852003c019834d075e043c176918b01b5043e0219447224252248ee85e508b1036e1a0834d06521264094812705ea03040d582bd09ae263420b90a5021d031e0048129024e031c0f1818904b24532063c0372852003c0198043090a04a4241812708fa031c06d82ed08b2135c2f384ef0b563acc09683a9003e059c0c682c3059206fc16885d922a601641d080850bfe0ffc5aa83cf0f32193c0f890a51151063600f82ed0b56059c00481290002049c0398083011e2c642e182cd050a03843cc884503e2210a06dd425006e50a406380db025b002435c8122821f1dac664844322d5036e004800100e60ea400f83a701b6043c0e782850ece0034424410f861a04a40938b1902ce0304a5780ef0ff21dfc46a88c1123a23d423082df0c0a1024189833681df127c23688ca81b7010c1d48009000201cc24185c10c0647748e38565011e0e94142831310be1d9c4248863001a094c20786b4818f00dc1529429001e00cc093876301b6076c06381aa81b720740ec80090fb2201402d80810c6a194c85685c30b82203440d845501b64e5a063c037285220743b180090fb2003c01981290002135c0cf85e7018e2014a1281bf05da016403a85ab214a0ea4a2540c7903a1d8c02d90a50a0a204c1d4801f018a512a01bc00f006600240948001024e16b401b83b1251a0eac1da805100ea0a8c0d584d70a2e06fc07780c705da165407b918302461f5c41188111042203c409810f0c0e103c57941238252000403a81bf024e03440e7803b158e056c564410f8fb21d8c4028823102220340e5805b050e18da063c037001e00041d88051054603bc0948009075601d4093928d035606fc28b84d7076a11f419180330086121424185ad034e04b40c49183021e0b1c2fd85d707fe10bc06387d90ec6201441188111012072c02d828d0c6d031e094800100ea06fc063410f801e00049468129024e06248c1800900ea06fc2418365008612142e784712216043c063c0d1039e031c04c8acc821f049c007800100a20a8c0d584d70012121c242848308fa1f5c1c140ef824e003c00083b1251a06ac28b848307560d940218485018216a42d5857900f255dc88585ce806f003c00480430252000401b845901de0ebc1d380752406043c8ee86d6821f0e9c0948127289e02540f18595031103be007803708b200cc00480430002049c2d68051054606ac0e282f503c6076c07b91dd025a03ba07bc4850906173c23185d081df03dc0008073090a44842ae810f0246075407788d710e212740c641d587ba1fe448b877f10f6246408f82bb04a6020414691d481df12142ae80ef10fe21f426c849d18a903be0c6849d0f0603bc48f418d824e30a45fa820918ad048e421885f10ca1d9c077884c821f034414283a91086217c432884d10c621240b3844b09b21b8a07bc7d90ec620144118811103a202402d80ef851a136431b403789060e24278400f801e0ecc01b800f074e03ba01bc127035a003c2778485090650b475c80370bad03be0948001001201d40df800f024e06b427783af09da010c242848308fa12ec04a80c10b5616a403c85790aae00dc2e74095803e4484000807301a2023c049c80500db20742828812806f010c09381ad001e00dc0368ecb05de180c2c191dd00120a8c4b181db0d2a03340f181c509da16b440a8431075e0e9c00f9121000201cc23e8323087a105c1038505100a023e0b3803a80db049c0d6800f09de121424185cf102a174201bc00f024e06b4277803709da002409480010cf20df403a81bf00da50bc177935501e6173436b406d8012010c24280010906175c0788092806f0ecc007c127035a003ca1481e7280e50bc765829d090612142eb8001006e19e41b240378012000407880930085003e09381ad0bca1214243847d090613c415294b929da078c17a81c505de00248e4800100da01cc021800f26aa042c04a8037011e038407780f7050a1d9a07bc009040e135c09280f70562016c3d9884310be213c145824b07523a7c24f884881ef002402185ad0ff21f7c30580a7083602cc3f040ef81ee03bc14287dc81ef1d84067875e81df033ca0940e18fc61dbc02d8846811f049c0d684832392078c17a847d1596073c15e84bb2912023a063c129024e2f6c562815917b100de3ec8763100a204440e8809101a1ebc02d8281019e113401b9104812b002400080730906) (q (ReplayFast.packedGroup 6 0xebc1da84f4831b010c09383cf01664a220b3c23b07fd043e230811281ef005c01b80430166159c00b82eb008602cc067c037009303dc0534037808612140948483024e53b412b952f1daa087c2c182a10ba1005e0248017001e000401b83ad00a5012609380cf009253b408740498086003c00b80370092033c1d4830d001212140948001090602b41f483cf221a0eac27a81670bae17642f982d1077d059e09482c3077e09da067c049002e00dc0078009019e001c1d6810104c6052c41387b30ece21342268a9a82970a145b040cf809200dc00b800f019e052c1d683ab03dd052e1d583a908fa12ec0628085075a098c5cd40cf809204a409380cf296e11bc0c340cf8012000400b80370092003c02183a9061a1214241812705de0bcc17a81eb29da168427a94890be6174413b910d2409012601b8043002e0ea400781290906049c02480cf0316059c2d08ec92912052c17782f301ee13d42f94167875211f406083ab096d0446094812703ba2d240c340cf802e031e1d4808f875a40e2024c017075201241d6801e8093005c1d4847d011e0124a3685aa8093005c1d680370752003c004800108fa12f4067810f00e6012414f82a70da20eac0634049806e005c1d4800f0012042c9678048821f00dc00b800f090a04a424183ab037a13d417585f305c9033e00b83a908fa12f41d68037061a003c004812909060bcc08592cf009206fc1d584f5010a17cc2f182dd0142033c205864f0d1222cc01c882e819f203c40188170ec6204441180390615023e01b80170752003c004812905da0bd417880c1037a042c96783ad009311f425e8001090601cc1d5821b09ea021404785f3182e0a143684037874e005e0078009090a04a40008483002e06fc22e807505d60b942f980358772552a00bc00f00120004093807b002e033401b8049019e209c3ee884f108a1d9c08f82b708be074408886590ca6184c04080350f6602dc04788430512090c3488a851506082453e40cf809200dc00b80cd0002002403d800f0b5a0574096812f019e09cc05b82db10e61f7c43588290ed6047c15b845f038e4e5c32c86530c2602040ca86651502088c34840cf800201ec096812f019a03c4067808f016d033e43688730fbe033c414408f853e0b6a024c037002e4aac0668001001201ec007847d0b5a012407c80f1082a0edc191804b011e043c096408f876e049c422884703e2210c14f821f04be3ff404f80c1233220141dc808e821f11f41db8323248e04a460d812f0a4e043c0b3913d1cd630120b3d247028643d2087c7e11056222444180cf88be0a0c34640498012005c01b80cd04e6033c12080c10092059c08740498002002403d8037024e2fc406780c1006e0004004807b001e04bc41387dd109e21140248863290e0a2422f860904ca3f243c8412fa4420572087c009001e210c43987df10d620a443e811f056e117c0e38609272e194c348829110fe170c2848880819f00dc00b80cd0002002403d800f0d1e3e840f481ed019e043c60d812d041221ec2828872825b049c5f8410f904e1f7442788451086201442f811f056e117c121828928f2194c08840cf824e2fcc0ae9487108500de00b8285006d0126007882703a60ee442f40378012213c06892ab08fa0e6c1cc83b70646358200bc009002e00dc1dc80d0806f0004004807b181a0004004807b24d9005e0878009001e005c01b812f019e0124096884f111207c433288730286097c409412f8002002403d8c0c819f043c00b80370002002403d800f024e012409687ef111207c45ee8873019e087c14f87c2825b0f7409687f9122e20ec449885f023e117c15b82490506071c7e1412d8a0a209c3ee8863108a0a0c0e9811f08be0adc12481f105d23f24421865b0f22044404f80cf0f65012645488470a0a228201bc0430182522436b4017821e0024021847d01a20edc0978017018252242d582d5097607a417b40178012003c08780d1076e04bc01b847d096e04a40938017031500de23e84b700920214096803702cf0b6c05b412f88fa002406883b70646003c241812f05420a7c27983b30002049c02a8285104e213c1cd947a825f0bc4179847d021e002406883b70092003c01b812f018a16ac25d8017802e02da097c2f105e6049c23e84b713460214096c285024e211ca4381f119c9043e000800900f6003c0218483024e11f4087812d0dae13d416385c323ba09dc17982f1052a0a6409783b7096e268c0428c17006e0a149b8948719ed04be000805500f604ba096c00100f604b402a83b9025f03441318b6301322d7a096c0010532042c1dc8052821f0024021812708fa0ecc1d783b10dae0b1c8ee8277289e025417982f1134500de421887300c21f7a007c037076e003a024c7e111120184422400f801e00dc0488048809745ac0ae884e8093003c01b8049011651c2024c00f006e012c1868129024e11f409683b90092043c25d83ad06460a14424885f100a2ae424f82af0c7e2c62096c00902010126025830d009204a4093847d07720eb4a29832301b62124427913d021e201425d803b02c20b7a087c129024e11f40c59447018212da06dc47d06462b2c06d8c11065e303a06dc8c10a0a22da063c085050a305a042c167289500de0048001024e021401b81b3050a01cc5f84037810a) (ReplayFast.packedGroup 6 0x9560b090b084a74dcc607424f8b364b240e8424b841208d2124c1b50e25091e5b88b9104da2e8a120c23d017908d60b28132845f0bbcaa742278926537a10dc5211e8d00de1d4803680970e9402540ff875603fa10ac4cb1cc5082e1968f9c840f099c8f44203899a44020f7d491293d07b6267888a83bf0cfcaab41d9898e49120eac48f2365043e15f810e83a7149471d41d18a6a467a0e7c52d29ed072e299952883930a6c5c741c5891e4522075c0eb153d069eaae8a9c832b14a42ba418d8a42129418f84fd0de5052e2cd85350ab60a8497a406184fa0e2c0d2919d076a3aec030406d835a078c80840619e320c347aa83b509f10176246835a80a7065c7e94043859e0b2405b40178252049c157863f1571003e0428b188013005c007800900860fac0008483024e11f4030814b00da06340d383651d7e0ee48c183b500a60c8c18681c928f6065402e8cf3172e1b3c1ca881280bb23343f5805d0ee50656093947b090600041b281c5032e065466a41c98fb620cc02e8764838b120c0008365024e51eca0b8b97072a2332088c1290221069e1d8818d831a01b60a5805900da018400b800f025200041d48441075a0eac1d38053003e06fc4028827109a217c3b384dd00721b3a0cac4c72a91052e0368061002e003c0a583a9088200ee23e83ab09760eb400f8129032a06fc402885f1092127c01d4195874e0c3423e83ab09760eb400f839f07420654401882f0d121d920cac47d0976007c0008053024e51ec0d38195103a203c3b18811072e0cc401c90a4832b0c343678cf30329069e186847d0976007c0008053009a065432184dd0efd06561868485090611f445a86890ee5052e0a5818d80da018400b800f001204a4000847d088206341d783b3003e12ec03a8123037e20120c6c001031a01ec03a8a7f0bc61174046808b05a21144186848300020d940ca881311ca233426e8cf30d9d0656186819511aa140446e4195824e51ec23e84bb032a103426e941711820dd4157419599e61aca0c6c48300020d94094847d037e209c427884d10be13740e28fd506460d0c1db80ee829701b40308017001e00240948001090611041dc9183076a0ec403a830d06ca06fc077412f818216a2088c2c3243d03be0008053100a209c42686430ecd01b60008009036603bc03d828500c2005c007847d088204441d883af076612ec00f812300d90446000848306ca04440298091076e0ee418680da81df0a140d98061002e003c0048043000211f41d4844102020eb41d583a700a612ec1868c17025a0214897818d073a0ffc2bc80ef215904460938bf118263064a1b8b6080c304440d98009000204040ae8061225e0a148dd4061801204440d98101002e003c220800100c20ea41d683a700a60c34142812d825a052c040883105ae0dcc1ba8c308103065c60c4061825e002408881b30202003c000806106520edc1d78053029614144198cc900722332030c12f001204440d98101002e003c220847d0646069c04081c509ba06540d980d100c20ecc3f5408182220a14004800f002e0444220812f034e06cc08080810766233426e8c188103002408881b3020211f41918043002e003c220812f07d6069c84d81cd0a2205741dd8775071a00cc040863d0e3a07240e58511036611f424c84b723c647942c885030c7651920e5c8b70b2a305c24d88e907f616a20e4c129024e07220d3c505106504be00481110366040400b800f0882055c000847d0396069c0e783b507560ee4186832301a2014c096812f10620b5c0a59437182504be9b28195119a04bc3ba41cfa6ca06cc080815700021fe441d88d5039e0ea41d6830d00a604bc3bf41cf8252049c23e88e500c2065419183410686062a0d3c1b3020211f41d383b1075e0ecc0d388e48397005c00781110012010c0948001024e11f4897818d07620e9c1d783b3064607261ff91e32072062a0c6c1b3020200042418365075a0eac029883b0efe235401c814a8223005c0078009008600042418111031a44bc22081c9048e217a0e4c001104e072442783a7075a21343b3805309ba00e45ce41c98a221f7409480010906049c23e838f06ca0ebc1d983230ece03441ff91e30316001c00e93fd016618d44228653296906360078111104e005c004847d088204040c683b707660ee41d6884d10be213c19184dd038b06541cd83991bf50636080847d031a0e9c1d7884f034f0344191819598220e4c609418d8ece4d944138157025200040938053109a04bc1868349068e062a097c0390252049ca0b8b6b16f62eb4a378b88822300240948001037e044453f8121811a40e207bc0c10b4d02a605480ad04c21a3a067c0c90391030e20980c28093049c2a29131009250746768e1b04120dc46f74049824e048201bc3ad074e0eac10d401780920bd409482ed037a005c12d825905e200dc021901b001e0024241812723320af408080cf0be600d407b84f5076a0eac12880d102462b1c404812f100903de27483af074e0252067c04905da010c00b825b231a033a024c043002e463401b901b001e002407b82ef05e602cc0c685f30091063617781290906049c28c803509ea0ebca27801d074e062c22e809481ef005c0078043090a120c23e80f705ee0b042e885d90be606340b3819506460e9c1d584f4832b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9ec1b49471048e030c1a14369801245b41afc0b9224a02da1a1c077001219941a1826d1af2307c8ed94728687321c5ee828528e50cae004827b048f50fc450415d813201da06ec26d17b9035e00480d7283e324a06bc42300124cd2061c0090002120c1b48437090600041b4836506fe531c1e789ea80ef035c0d980dd01860004123835f02ba0ecc03b415d82ba035a123c0c301ae120c252815c81af030c004827b0002120c09380d706560d941be837f048d0cae004827b01ae0cac42342b98a0222a2123c1ad105a333c6a481971721035e12380d705710d06485831511950ae600080c309060ae41b240d7848e035c06e80c30b820024242937d086e0f4c19588690b5e21941a085530bda0eac2c14341848e215c06b848508fa161436f8d4c86570fd4061424781ba030c2e08009086e0f3c80a845f048e4df41d483f50225091e06185c901ae0024000848306ca049c1bf837d0762091c0d6859f032e1142089c84d10a60c0c42440d79902002492c811301ae1f7215cc00908fa03748e685570b92030c093835f075e0df41bf82b90b3e091c0d6819729050ae6004812706fa0dfc2cf8247035a48aa15bc84f10ae0c54424411385a6180206ec0c30002120c8e340c38b82002413d80c302260ab406e8d41001204a48f983a10bfa05740df886910b616d4423411381860e3c004848501ba4fac1f583a908720f541ec83a7075a0c340898d9b1dfa0cbc81c8b248227030c242800901ba4fac1f5838f0b820c7c35686bf1ece320206ec5e5001217046a185e101860e3c15c8c9b1f0639aa061c5c10572002406180dd0876350c2f0811311c60e442f28a8b1512326c7c186f908ea39d473986cb0d5e0dc415b922f06390ade18a83790799044e2e0800904f611f42f088a70aae0c8c094812706860d040c5811315da206a06ec0c30b820ae4004827b08fa0ab42e480dd056e199419588a1114e10941a98c97087e227a195c00908fa155c195834106450cae24283d507b217040048129024e11f42ab8d470646056c19483432146062c2db881a856f121485c8da8823f4e7c6a340dd855a030c24283d707d60f541ec811f01ba238c1c98d4281bb170415c85b708ea3da4357831f06a6037464c411f890a0ab41ea83d90186170415c800904f62284453811f056d0ae62668d42856f3da41a98d42823f002413d88a7090a0f541ec83d707d6170400085230b6622c4a1e91250fca220c15b8eff0656047c7a48db8823f047c2298395083210945458f1e855b002421c424386da0ae2061cd3f1a8617342e0800904f611f4898843b0bc2229c47180c312020c9c2ab8315117e2c3c004843b068e044a116cf371a29044e094812703161e6440d40c38b8217842f1844f10f217042f088e3001209ec453848308fa3f542ab83ff07220e5406189150b5e244c2f6838521d60ed418640c38aca002489285791122244412182ad045a1a1c793865b02261fdc05880c30f45113e471800904f6229c23e913f122616bc48a9015014602947ea87a30f9a155c1ff844f072215e439189108bc70f9c809909a8b9b17042e68d43226217842f188e28bcb026c6a245e39a86002413d85c10bc2229c23e81df0726155a2f0c41f084a326a2e6c009226210ea2e4c127199d170e164845c8b8300246a7459f9a924c1c646459787b6153a0dec1db037a0bac0d54595854e042a28cc51921c9160e26890ea8af7304c0da8d008aeb0ee403b45678ace461a2b5c1ab24c606b2009c705002515362a683e31d99159e23b93208ab3448c2f882a1027d155e6a092cb190915361f183d08a3311fc1ea451583c63cc227ec387061913e60938129031513a61bd956b06c11376004848d1da51366268802f073a0d92256c5f71b4d12ae004848d27cd1296016897a893f0e141a4830c893b0dac101449ba1720fe423c8326890f44ac1fd83d929ea55b2238d35320e10afe36182be88df00bc21690e888db2cc42628b2a88ab2bfc4f9845502ca348a13ec53304f911ae0cb8b9888c7360c2ee8d7e88c3357c22fcec11905116604c8d4488ab05644f9444d82c2129a225d20d05ed1116a848d3e888702746334441aa1e3512040cb6101022fc221fc3af064510f6a8885de886b530c69f44299a8e2c3c87f8cfa8837027469f441782523d32208c16902d60bda10cc16902d64cfc10c82f6881f021c7c0440d865a446a032c07f00c91026a9892190435101e97a92772671101629b85e90ab9100e1f7874487ef148471541d986de399c0ec43f387b248421f8c6eb1cee0cd40b2923323110fb629484cd0df90f7611a873f1f5d0efe25485912012162a1cbc3db1df50e260b2833122723eba1c1c505094d0dde0649039004207a4034818905da097c39b80a686b70f6477f433987d6438a19bc4cd172d0bd62638e4d06de3e1a174c53d049f122c12742e187d63e9a16fc02f225d0b761f1908c85b70fac20a8e5c85b314b437942d7805e10c407c42d5865e3a9215fc6a7200d0af6403880500090aee12f91a28573115c18a840307e10ac662e8e0d072a3872155c375032e4aec8d84293804e4d7a148c33522b50a362c98521213d0a2e24a81de850f1254aab428387ce02aa140c5eb09e509fe13291a084fb14942978dd684ef149c2968e0e84df0fdc8de423184620bda135c1b51d9d) (ReplayFast.packedGroup 6 0xec9ff406f81420f64026838f0012000409383ab074e0eb47e7805100be06b4131806f0076154c2f6406f95822edc94d8bbe80bf0e9c1d5804d0012120c33c855321d50046026800f015a0414004848500be15842f885410182120c23e83ab074e0eb427a9447097609a42b28011089201bc4078817103a204403b860b0d92038c22d87d880ef01dc40d4085861e000442482bd02260aba03bc8170ec6207440c81250ca901b633281b51831017e0269217001e02b408280090bde1cec24283d308fa000409383ab074e0eb433c84bb00da00eca004057861e044c6ac404d8752003c004848508fa013408b83ab074e0eb4186805f016202bc19286010b16093403b826508fa0ea4007804d075612dc1d6805f074e0c340588325090a02bc2c5811700121804126805700ef11f425b8129024e021400f8cf91a7237ac7048b5702b217e202fc47d096e007427c8085016901361d4804d07560eb402f80cb019d01361d4800f000211f402680f107560eb425b8057019e041403b40cf803e021423e84b7016b094458c407787520134000800f01e211f41d584b700ae02141d38009090a027c14980a10abe17bc33c94070076361202bc3a9019e1682026c3a9001204a4093847d00ee0eac1d383ad096e015c05b804d0312020e17782f304f1013623e84b7001e00242428085003e013414c809f01d2028413c93f30abe0b1c041404d80120004028804d052e0226a1782ef04f1013600080510252120c093826309ea2afc5c38b79179a0564026405788fa12dc00480b30582007413c84f905320a5c02b808504a2098c55f40778012121423e80bd25fa0aca038c009052a09e2037c1270622199202fc0c108fa0eac1d680888077120c27a8545271900e61ce8432801721243c8800b0ecd00de0048a86801f017c1d4800f006e017c037838f016a06cc332803900120e842ab803b07d64f5c0ab8159003e01da01dc00f006e017c03881b300b2120c05e82c90ca20e9c8fd942509ea00ea03dc099192501de01c8077001201ea02fc037001e000402f81e10c720ee403a405f806e003c00080d500b6117403a82ed01c2003c06e805e81c31a6c05b40d5801e037401b80d500bf1d34332803900ee002423e80b502b6056402f84bb069a01eea4e8ade80bf00e403b8009191609b46c54037801e017c01b80dd0dad00de03b803900f600da05ac03900ee002409380e080f70e3c03d8039001e01dc0048485023a155c08793eb07d60c7c08086ab016a50f4097850309fe226c0fd8f5c825f00e4332831f0d5e01ec03b8f5f10d207ec27d410f873e003a03dc00f021e0e7c01c8009021e01ec08e8557071e017c42f800f00ee12149f583eb063e040435580b5287a224c48e81fb0a0e3d7208ec3a1001d043e02f800f11ca037436a40e1a5ca319202fc05f001d01ee03b80370071017e00083ab0ae900de04e80368073003c01c807b00be016c05e405f81c200242fe807b04f62284007811b1162017ca1f40e1801209ec03d88a10072003c242847d01ba22c42c7805b0596017c004827b001e01ec12380dd8012000430092591095035e3048209040a3b7a03dc00904f600e40078485073e0ab49f5834280b700042e1807a8073002413d805b108e496445880391142035c1dc82b881af002413d80391142016c42392591162003c00080750236017e32882b88073002413d805b108e4964458800f00b200041d683ab074e11a43b788a90fca00e477c86350ca6043a01cc89f0252120c0938033007247240de882c80b7003c0d9805b016a040202dc1b3001e002413d805b0f2e02c4080405b8012003c05f80b702361804004827b116206cca1f850311420eac454403780ee0024644826d1b05003e07089eb01c2017c02d9199075200dc23e83ad0756037412884bb07f604bc007405b80be038402d80b7023a0bbc17683a928e2049c4ce83ad0039016e02f83a9006e03841d683ab01ba00741fd805b04b23b24177932680b7007423e84bb04a2421c00740439d1e051a01bc0e100be016c83e80b91c7a04a402180b7240608fc2c0803680b7017c1568485074a42e40ae80e100be0eb41d4801d055a01dc004827b01ae016c45387a3117e1df4005949c82bb038402f83ad075200741d582ad090a04a4093847d023a0bb417782cb074a061c8aa90b9097609442d4808510a90386070916d090a02c423e80af0b1e41f40ae80770cca2f746488229050a2112070c15d00be01dc004827b28e219945ee8c930a620eb407081f921cd016e1568bdd01ae1fdc42d805b0ef903760048001090610dc8e3409584120f94647405f80ee026406e832b012a017c004847d17ba321c1ca8ee30aad0caea8c8076812b025406ec05f00ee0024a38884f050a037460f40c38682142415b4095890600041b2805f001204a423e837f07620df41d783230aae06fc04a8127035a209c1cd8080812b049c0d6839b0a0a020441d405f801209ec0008483114202541b29471108e049c1be837f076606b43b7882d00be020204ac2ad001209ec06188a1024e11f4453836906564494a3888470bfa18042bc82ed05de0de41a9889f289e0ec41d983af134602521bcc1290af50cae09481bf06550da6004827b090a0f5c1a1c0d7114d030e004827b055a229c06180d7090a02c41eb40c38012)) (q (ReplayFast.packedGroup 6 0xbe4064800507ce3c6474980ab053e002a083c00109160be429a859b1e82424c25e82ed04b2097c2c391ab0b7a1802080c347213503fe7998f3a81f304cc3308e770d561bec0c640f7873606d49eb40ef8cbe014a074c18320520ee498040e3a072038c7d840e1a0723ec407080e383d209640c440e18002163406ec3771559036e0ab801481ab0cbc1cb40d180024e22067c001092614f417f823d2ada163c24485cb087103160008f3e81870e6c04040c182da4daa05cc3891f360f7205ac3e32a0d02c629c83d500f210e2057c00102a612240ab84c121e902a6194900a81271cfc9df408982ae4daa042c2092a09020e2a184a8810313248788f930df901de0109499097901d61ec8415295901c61fc80e51e2a4fc4165823f00df08448af405f8002163202dc00105fa4cea02bc23d26950136196954c80970e647df404980023c0a023c1b5235d00e62988c66806f0dac1949094802300049d8400f828e0cb47b5400b808e042a004c00500030004005848300220ec41b2800f077243f401c83b5003a0c3423e83230252049c0df800904a200dc427880507be145c28d856b01dd00de1428aca8013002c0078011077243f4000848307620d9423e83b5064604a40df804b001200e400e81eb1d92096412f803709b653cc0f88f2d1141004600580090dae012401c800b025206fc0cc801080930024005800f025243f42b4400980121804169803900120d7a01cc0c9007100ee8ff839b073237e201cc06f0016003c00481290002120c093805b00760ed41dc83b1061a01d41b2804900be0fec21980f901e60134088809f296e034439d942f0072145c02b40398016000403a830d08fa0c8c0948123010a00e4129405f8002002c24183b106ca01241dc83b5016600040058075001204a40df85fd01a20004005848306ca11f41918129037e012c18684db00be213c089913d045230ea02fc47d00160c8c03840498012430c02f403b80de003c0008077075e00ec187837b00920d9a01dc129007606fc037800b00ee0ecc06883af001e0004093808301f201241bf837d035a020406d8826810704a40df800b00122aac36b4077825200ec0df806f0016003c0008483024e0d9402480f901e60134a5b81030142025c7658f1901a213d402bc12d01dd0126094803b037e016c005800908660fec2fe86d6807701bc005800f001212140008483024e398487e8a7f01ba117402b83b301160bac07c80f106ca0c348e481ad0be2027c050843300761584a0c804919e621bc43a887f061620a202dc06f017a016c1da83b7000229fc12d8009090a04a4093847d00ee52dc25882ef12aa08fa03bc00b025206fc0048077024644842df86d680ef002c049405b80de02f402d800b08fa0c9c09480010906049c21083b9076252dc03a8365061a4b340688077100a1d9c15b8849001a2b4203bc00b08fa0c9c038c12904a60de46088acb07260cbc45b405b80de02f400580090252016c0df80710476180436b40718252002c02d81bf0012459436b406f8016003c0048129022a02bc08b80b100de1084038921b0ad101c6004848508fa4b62037c47d0162003c08b80af0012121496c800f022e045409481bb001611f40588327015e002490d806f00e230246058c030bee1b5c47783b5018501c60078115015e02c409481170376002490d807080df01bc038c00b08fa0c9c00084830dae136c14283b5076221a44278857056e0d941cc856d1bfd01be005847d064e000424186d709b60ec41b2804b04523072036c09d187d017e007800106cd015e026800b058618e422e404d8012020a01cc817101e0c0c4084017872643ca008c05b016d002e1d48011001601340938599002e19e409381ad001600041d39450802f19e4005800f07560e9c1d68edb04c600ec5ce400b8752004402680c1001e0024094848308fa3f3c1d583a7075a007401c801702060e741d092350b5217f40df84bb1d92511c17784f504f23d5c01d941900ae01b4005405795822cec1b88b4680730ea4008804d075a00741d383ab0182003c0948483024e11f4179810705460a9c0c384f5007612ec01c4017802e01341d383ab07523f3c0078009024e040c02b80a500be3d5c0d6803b007201bc07b83fb07d101be1f291ab07fd015e00781030752004400b804d075a00741d383ab01821214094812708fa4a240558555280e19e401d80390976478c76483ff05de0f5411f80e3016d00e61d48011075a0074094812709f2094407f8b0915ee056c5a94017875200440078001090602e407191c70752004400793f708fa0c941d24011801e00240008483002202c41d583a7075a005c02880f1007219e427a829b011100e600080110162003c00b80f301e201341d383ad00a20eac05980c1001250d40e482630076102c0648057079e00e40374057801e03340008127015a02a4038854105de08bc4ce9422802f003c082800f0206002400b8f57009a027c00880b1074e0eac242812708fa06b401d80c90142158490b80c50976077402b810100d9005e0268011074e0eac0588fcf0252120c093847d09ea017c03b91c90352032408081e3097609a42bc9235010a094c2a390cf066a005c85640778206003a008c0c908fa0c940268485024e01bc1e980110aaa027c1d583a7075a19e497f81ad04c6) (q (ReplayFast.packedGroup 6 0xf9c84d8f190652436a10dc36b1e3101669ef805883f3164c1258165238101661128058836f07e46608ca282e706dc0b941438a5614cc6514059a7be0adc02c80af028507fe7ba831b07b21ab40d4c3d50d7e3f1a01cc03918e1033e1ca8e491cd60fac20a956c81631aac95040af87f6033a02cc2b71922320c64380590352098a02ccc83035208d46329023190e050c16393630df219ec37e86691916320402c847f0a72323c2c982091ffe1cf409985db0326055c27b815306d60884958855703fd016664382c726c6322c23a86af057202c402c80af196654d45f540af85fe082455180af07b2088410d83d280b3016415983d907a60fac64784518b264272058c3e501610ae615e84750d5e0bfc65b832d2a66116a159c2ff057a489c15c423585663242041c1650cce1c0c0418234856709a40d48c871906098e81182628353320c0d482b3028632442288c8688fb0e54950445199264d8c2948c8521f63d74357870d07263d8495081b3038a2b7a159cc8919220acc6418c870a7e09a42658c8f0a421142159cc891922320c1598c8704d2132c29b845088d3131c7c74465872645c20a1cc7327be050a209c16121be48d20e6c38b1e31050e0a18c8881af056c1988235002a11342548413039a035a0e3c65f0495050e0a193b9038d117e1c9913b0c950cf617c83771e1e0f9c0a584e72671041ea9d833d020d116e22d8bec88bb323c2938c8082874f7c0a143158a4a11d435286cd1d4a39ac18a90ae8287050c64142c188ba0b04661445d8a46149c652445b87da2dd2229c5310a4e330a228d00f19190a160ad8284858314c4650414398ca050c1608c870623322c0ad8c85050b0cb41c9831b0d02111a0a1c1c7050a31941608c89190e4d8c22486f31cee3d7417f853d057a0c441b38c81191e050c918444f996e14c464b4449992614c4640431187ca44aa0a1ce3f190a0c441c981430685110e1e28306850b4f7c142400180023d3221dc00112c110de0008f00884700049ad442180023c8a205c0011d6d101e00092e287eb000497b43ed8002393a1efc00123950f760008eae879f000482a43b78002414a1cbc0011da50e460008f5287130004770437980023ac21bbc0011e810da60008ed086cf00042444353898e0f6ca194285856e0a140e3853b190e408c00082ff0912133c6418c8d06de322ca748c84850b32241a98c8723fa0a121afc36f098e121a142c00127ce0d7c641828506de32146478c810a4e3fa21afc00127ce32321a9c35319110bd61b784c7080e0f6417a8ef30bb608048d54353838e000417f8eb707ca3d242e3933886871c3483d43238c3a48f2181c32901b9038e194909a81bb038c06e42af893a1d3a144c2f907f2153212dc1611ec508ae1c98e40838f071c9ef8225a2623222106c41507d608520fdc00105f23aba0e3cc83055e071c10241eb883e39d20e3c2af03f607ac15781c7077a4b7c64383531fba133437c86cb083e0fbc0b183cd0606080a0e3c34303d60abc1de92df190e08341a984cd07da183c7ec8e77038e2b7c115832904b639fc1008224838f39dc0ac81c720ce0fc464e422b86ce0c8a112d0a307b240fa106cc8706a60da41af41c782b206ec9df8fd320ce19b4112822b051208340e38a8b15123b0a1afc3ed0c1e0d7c56f436983620d9e1c7917086bf05648338c8086a70274652434388860abe1578c9086835484651430b86de40ea157c1eb190e0c2c1578c72865708049ca421b87d6086a157c2af18c90c9e37d8c9d192e056c89642af99260fb43078c8104520aba192c371149d0c2e64381eb061631cc1928c888573000415c432584424d8c649852907da3d74307870d0e4a408c642814702ae17dc1c9850b0ae214447f0430b98e6321c185832726c631941928c8f19263204642822904123d8ca81815715be3c5403b83eb06523f92193cc8918ca323c64082092a060fe478a8ade864b14842948cc28617321c1858c8900024d8c1638f5d1c7e0bfc29c8489057a0c469958e5116e10c2e1148c80858f14b493242c1a046322215ec37120190ae65f18e4f16e50adea888c9a856714b464042af9efe322a156c52d18e90a9e2968c9a83d707ac6484251840a32f20f5c1eb04a10a7e0ab8fb084a34f7c128429b87de0a562958fd0850b131c646426980024f9a131cc81191a322c642852d29c502160428c8e84a3320c6438251190a3204646852d24d5094600093e71911091e2658f6883d707ac123820503f6321c221852b04a1096e04e8c9c84a30bec0428c811916323c114815b025209446464247848e408c65e424783d6091c6328c73049a321a128c4c71ec509366408c8d191608a429684c708c9091e00082fb099e091c9708c7a848f0bec0948247099e0934042cc81010a322a126c00105f64b8465d42478002133c17d92e118d9081604e8ca283f7027463a41f98a5a148465041f184124efa0f5d3df035107260ac81bd84523d8a0ddc1591ec506a68fe8c8883330f6403c418da0fa02da0aec21d1d360f9c8be412f8176055c91e412d8b36124c9bf412980024c7a093c6fd214619a41ec81258266080497a41238926497a08ed5652a5a06cc11090f1032a0e3c90e411387de3e62088c21d21360064141410fa35217741b58fc10aa1002e29a821d07ce4bd479e40058002) (ReplayFast.packedGroup 6 0x357206ec3991ef1019e06e818b00ce15b41af913109b614fc0ffc32f03fd090e1f59061249107fe1c984cb03fd03762b6818b00ce0bfc035814104860d7c04c8acd185203741a4828518410d7e03580672499090e06680990b422b320c5c0670ada062c92182430a7e3d941fc913107a6438c1ec84db013230ac61493d51859090e2b6806723fa490a0c5c0670ada01ac0a0835f15a62b448fe818b251e2b5c5378a710a7e0ef47b290b907f22b6c898841507a6438c56783d915b2168c290859309963da484b8a1b048639aa1afc0670ada03342da924280cf16bc2b6806b00ce0d7c2c0853f02b216da2c0c06b07e702646a1435f81320d7c5928b29088e44c4590435f8132167c8988b21040a2cb406c8b2f091609a41af8b2a81b3132c2c086f480cf02642d7856d00d603642e1815900ce36a429f8db504aa0fe4338913107a61a941f98d9a8b87167c06c80992916019a2cfc0991649036606c81590b3e019e0da839900ce42c22cfc0990b3d036604c85c280cf19c43188e6500ce03648a345c3a3fa2c8a2dbd0b101ee19c41f58e6507ae10548a345af813201ac2b685b70b8216bc6a38447226234fa223c15b072a0cb434084472a6517060358d428b7f06248cc45bd85e653b49c945b79a8215b406685b587f20324a2085b387f24fc22d7c0cd0b430bfc0048031069a024481c459fa3fa36a22ccc1b5099619b22b8cd81091615c22c7c5f30ba1163629585251ba9162e358860f2161037606e80088b0b131c37e4581836a0e543558e3f0e1a1d1488e8e7c8617131c1854579891646922bac39b0ae306d41a14011892200422b6c09b08b115ae0da84cb1f6d15a629585331859158629d849103f5155e24881de8aab00c4004450982b60d64281cea7216112fe1ac84cb0c190a561848e5706b102569a8915122b901ae04a8aa5052a0254035912f005e2f6404a912f005e01ac25f8c6b085614fc1eb83eb18ce0fec7168c6e897f154c04ac06b0a06335a035c06b2a72140c14a806b0a8e3222035c437052a01ac2818c8909d2320a035c437052a140c284806b191210ac29f83d507b22dc404a940d191a0dd4779406b8aaa0a542818c89085614fc1eb83d5097e0fac1ec8adf273e01ac6454555886e140c14a8c89190a154e215900486c30df41b0454d87de29ea2a3c2fd06d1151628891a68a8702746a0451b805e002228bc37b0e9d142614a8c808a0f45e4354405380a62c72282c02f0001140e04e8295090b12140178c80889b0cc422644ff865e446a27dc029001113e601484d3073e0dfc1b244e782ae00861948020881b10343334295852a026c252809909d23512135c39b04d5136e04c8c20894b026469f4303962e05642524295852a0c0c04d897d0132351425fd14b223e12c61f583d9238912960328b98890b0bf40044303890a026c14a81410606116224ed14b223e4fd46a34303a29644bc88f83eb07b20c0c77f406b84d2134c1be834d00d640e2242c09b013235141a6903907660eb41b0401f803e0ee425f429581360a52227c39d0ba901ae1dc84f500d619da1aac4c30df90d061949048864f00b412e42b9a0ce35aa14ac29508b10a9e6c08b170a5a072214ac2a7052a10ac15bc47921710a9e22c9023052b02646a0427187ce01e20a6c2211d5100e69f0800f80b202140078493029a00e463f853118e900e6042814d058201640078491089e321c01c8485050a4fa46568531192905360428c8700b2003c9b18491092612140a68c79054e09c20a6c059190e1214007814d010a4d8c24882b92a420d520a6c085190e0164007936309220a54242400f890a021402c8c87001e4d8c1638341029a32d415382b6829b321c02c8143010a1214007832706824d8c163849722621be43948cad194e0e4c15985f715c24e3c064814d017639ac1f5841521763d24654432786824d8c1638326868312546394327854e3212007c48518ca02140a18059190e127489882c7001e33142668340801f0b1c0ad800f195a325426681bc801f0b1c0ad8479064e08a4a9084cd196e0cb400790630ce50b1e96d82c70a62331224ec08500b211e41fc93ea852b31ac14a8489872642f2242c1431915120e1258165066247021aac285192d0c9e0ad8ca3192e0c9c19686610d423d74182813106aa1a0215cc3110571116e1fc90e28623132ca9042b9a262325215bd13119550216643805918ca050c15b80851916320415c8c7309263244265852d054d0ae61898310810b02142488c84849b10541e98e6b07b20e3c97390a2810b3244642849518e6021411a824c856f44c464142b3866242d2153c32d08f211d491386af07b20f4c1f58fca852b44c46344271a26231da131c1b51ec108367f9820d23dd09467dc906308e108167a4820d21c5050e02c848b1922321c02c848d028608142658c8904e20a52102c059091a0adc0a1d131190e0164265848d0916050c12892df08ea1abc6428c8920e60812128cc83091e31cc2458c9119020b1c2658f5d1c7e098c98d414380b2122c1598251190e016424584cb0572050c23a86af20e632220a1c143054d0ae602c848d056f4f7c65742b3990e0164246848b190a132c159839308ea39ac3579026855b0ab463e42b3990214b4648426388f60fb42658479057a2dc211ac3e500f1064613f8190844b)))) (q (q (ReplayFast.packedGroup 6 0x543201ac09d1ac5001e00380352206530c080804300d6530404e8159005601546b1832f01162e64039836b1e160c1410086a106462a9a045c32f02b20dc4785830503e6426202ac423091a0bec02a8d7f0a4e082423495031afa049c6c04055891a0bec29b80d1025213046be82a708d60bd201acd3f000e35140808b0f0b8200d402a407382b2040c8768051032601f493e8fd2806b010c0398b9106e2422c8d683c5071e064c0cb84c121fa00d46a44073828a06cc0158115011601ca02ac0431a82108c5c8837100aa352426383c480ab2e441b8848d05f60f74094851f1a960f6c1234007886a100c02181010056002402f800706be358c06c8b99010e0b9c02a40d98202010c015805f01b2358a1afc09d06bd111e06493f686bf010c080802b088e0d7c5c8444780860404015805f1a820364201435f8206021cab1805103260dac064835e880701ac0ec43c79eba39ac35583c7063d0f167da83c507963962173c38f05cd0766a608d4282030764898810083b3076403584a500710ef604c8d9a83b304040ec806b0072010c1de80990a7e02341f0c1ff161d0ef603583f300710236046834d207103661b89071212a11c435e832907d638fc06c438ba18a1abc9504145865e056474b814504024e54338435f810e405c88341cb83963712080c10100d60c4622c80388607173c97585d684df0bfc00441d980d600e404c8d4123fa04046a2418b8a4e387a0c2c53701a1040603580e3813600e2049c52b1a9901de1f5806786520362021c1850086024c03b806b00ce00e404e8c13248e3054071905f0a4e0fac7e840e3982a076460d4043830a024c03b806b00ce00e4080818b04de010c11081fd03e60a6c0ad952102661984a6b86ab0e8a0fac82f8f15162d010e035826f072a0a6c0ad8f7f1d2a010c338820907d61abc82f953301c635fa14dd1311af509bea688d6e8203061404982f900ee01ac0338039013a0a6c13783950606102c26085b10ae20404a738f5c860744c46c0429b853644c40da83950a5a08a40a490cd1d0e275c30783eb065204342c28d7d27e20c341c58302853744c46b7426f80d6019c01c8d770b6235ba0dfc1b507360d0c7ae4185812601dc0358067007206140df818b05360d7c188952302b6445c6bd8d8926d209ba1afc52d062344c41888d7a853753446b141d987c2400a0dfc09300ee027402e91311ac5061603b806b00ce00e404e8d6120ae35ba049c093030a303c03b806b00ce00e40df809d182a53c460b41bf80d6019c01c818b1822415c60a4185830a024c607806b00ce00e40c581bf079e30520dfc1bf16c230541b8905f07d611c20dfcc1123fa30520c5c09d00ed0616049806b182503e604e8c46812701ac033803900ee03e4049809d079e3552049c06b00ce00e407c80770126062c04e83cf1af6111c1bc8d62812703e403b806b00ce00e40ec809d05360e5404982010e760f647ba832f0309067e217905f07f607b2049c093030b0f3c02ac055162d024e04992a080ab040c01380c91d262a9c1ec81bf1eea0dac1b7832900aa35f47d8819f030a1a741a9cfa1022e0a4a14dc379079e358a0ecc06b00ce00e407c8077031702741e78d6e824f14ec1ee410783620d1404740f980ee01ac033803901f22e4c5cb81071736111c5ca809d20ae2e62083c09d1732417c8fe83fb07d60e640da8b95219a2e8207cc07700d6019c01c809d020e01dc03580670072049c0c58d571aaa056c82f94c907f20fec1f58d5b1aa2357410480f883170dc40c5900307b20a520c5c5091af5049e03580670072049c6aa905f299247f41fd818b1aa1049e03b806b00ce00e41b88127072a076482f900307d60f6434f874483b30dc48458077162e03240df83d903b24a240c2919883b301e46be81971f7e0bd40e1c52d1b0106fe184925b1eea1a8430783290d563d6c06c412780d6019c01c81c320ae0dc40df81271afd06fe24682fb00d6050409481bf035a0e346be81b5032e28920e1cd63299235a4093c527097d041e04e8d6f20be0fe41f583fb1ac238b46bb40d99f624c5c78a4077981a01dc03581071a8635240da8399253101de60685c100ee01ac0338039024e03640ad84cb036a19b428f81c31a8a4f2c2db8d40838706d4265815b0cda35146a6842f0a4207b46a540d99b7e417c21783fb1b9a07b46e580d907f236aa093c5c1020e056c26581b50cda432c0938670820f351c03bc0770b8201ac0338039020e0c4c8b58c0d0386132c6a48d450a7e417c2db83eb02b2397c587836b06de1d3c69f41c38536122c0da84cb06861af47ae83cb228d041e60685c100ee041c6a091fd1a89041e0e18d41020e14446a4824906d60dbc7fa8d3e824f0f2c7329146820f35240838d4b0a4a0d4c2b58d3f2a762c3a083cd490732132c0a091e3234e041c19481571a7e07641e58126838735041af8511036a132c6a683990a1a14ac0e1435f9a92353429585990096055c8da8d3e80ef1704035806700723034267814100ee0c4c1ca83a5077a100c1af840a880735146a6842f03da03646a543bd8536133c205839502820d7e0da81bf10a10a6e265829b1a9901de03b8d410956351203bc4cf00ee14ec0688d4080ef133c6a08d4d05f6123426e852b0ad62c3c2cc834502ae01da1a4c4030a563c120c5cd5b01b2) (q (ReplayFast.packedGroup 6 0x132caa2845b049901d61a883bd05120ef403a8c9500e2369c212954506a2116c26d84cb1cd60e3c15b407580ea0ef602f835f85f60e2203ac35105125422038c05f07f255148fe855320be14fc9fd83d307b20d7c22d8075077a35d46b88d011aee4f540038b1500e233521dec3bd190d01d6265845b00be0fe429f83d30bf20bec1f683d91fe21054aa2939d00ea2e842908b9e8bf3017c1af8d3f00be0fe482f835f08b60bec1f6950909960fe429f83d307b23fc420a954500ea4e74a694071aa8a01c219bc337174517ce26584c91a6506560ca8d708bdf53bc6ba44f38bde13ca2d1c5a30a1517b626892f28bd30dc493445cd89964c2a2cfc52d0a42352a03dc5211659017e02f807b0bd22f7403d8099181915b62908c2a86430ebc190407baa8a01ec2b6859f00be17a41638c8100be17a46398c930b9a32422f4c42d005e390c8e3407baa8a15b42cf809900f60fe46a78d4d19f64bc426481b50cda439c878815704420e3c05d93f9014604f22f2c4f509e2068c2f745d58986542a02fc5d500be304a2f0c42f03d917568fe95450bc2017c2f285d51c2e388c02f8dbb0a6201ec023816100e22d2a2f2c05f0bc20c4ca65905f190e551404c8dba8317062c6dd45e38a5214b46de45e180be17542cf8d430452350c6bc852d21cd175602f83f927f634022cfc59f00f5155629685548b9f149c0e345558a4236e203dc07b181a01ec667807b0ada15546a78cfb0b9e14a4aa28d4c8b9f06d4264866d02b2056c58781071a8d173611490e68b8314f41b3407b8b8201ec2e445cb885a3d222e4c43724d901ee2b685c100f610dc17d95450012132429886fd0c1e172404c93191921172604c820e80f717042aa843700f5170e2d384b88b83017c66a856d0aaa017c2e0805f1826017c2b685551af25514264853100be1bf430785c3036a4c6486591fd1c2d170e02f8d008b83344c6de8c25099206d4aa28dbb0a5243c4336838f02b63b8c2468db48b6b026400745558aa616d417d83f920be15522dac56d2a72017c1bc800f0132170468944fd867613f22d9ce81263116be801842f1f42028407a459f87f24fec2cf449b898e356215bc43909350ab629c83e51e79017eaa282ad00be050415b859f87f2417c29f89eb07a647f42cf42b788b644c42b882b7245a0ab403a8c3d1876308461c85f704520a348fe8c348b471444875459f8b6a167a2d0c5110775167e05180cb0b3304f49d1813e856f0ab42cc8415056e408a2ccc1b5228e18b435e810d1c7e394c744424d8ae201d61fc807508f209341eb4597815a163609e8927027d017e156805f000e0d441fc905f010a026466744ab899a357a0cac4cd1b1503b68308e4c81c314b42988c6280bf116c1568141204611e4248848d0ae2017c26586f30dd603b46168c29185e2fcc615859302b6427425483eb06520f4c070913107b22b348c48c2081db408c02f84cb091a12442b882ad01da0654673858d19d1065615686fd0c1e06d486540ed9b9a16346e7405fa04612442b8848d08f20ab4255805f25ae03b45fc8bf717f6132c11490a081db183c33482ad02b604cc104906718bd017e1a88c5917ea316c2658229032a06ec1f58ad701320f5c02f800f01da16ca2c6c399278116166a585231a9d1606298852718c115c60e784da855b0ab42b6c495204515962948da688d30dc43798e551ce24a441824409892a05540a8822102ae1022156c2ad08d2551468d4469855a11a429f83f9226242e41e9841507b2132c2b6852121c63462156d545013211a429f83f92172417c20a8bdb055a4b42234d54508d22ffc68e92dd099a15c423c85648ae3133480080752226343a234c469204611e426583f921720f4c20a83d9226215b63798e6b1caa0e3c1908329060e4b446004565a1720e6436044ab88f212ac85c450d8a5a149c62f45098a5a149c71a44dd899a353a26dc4db0a4614846ec44db9baa14a46eb407588ea1a948008ee306520e3c18380751cd512ae20a92d0894b14b42938d3a88d314b42988d3c88b3289c5c844438a4a165a21ac02724e108be176822e844f4f0c11343f784ca4f921a1c5ad0685002e088800a874314cc2c6411182224daa15dc56507ed07760ee82ba800f04ac003426784ce51721a1c53125e10a6e1b8836916ed07ce1b48bd68087335c003c29b008601ac1d0834303e6001c6bd434386860bfc0218389053601ac1e24343868607cc0358d6e87430bfc04c83a08807132c9ce43c5813200e21a1c29b02b6132c02a42f59afe01e46be429b85360d0c1e282f487bb0fb45c843c5a26234fc14285c087430e2401c429b86860a6c2e0804302b6132c1e282ff07da2e9c1d083f925aa0c848718bb1065254c45d743c58a7e056c2658d4120460fe485c83a109220f4c87191b7082a0c841ec8329273a3694a988da286bf0fe48db434383e6351214dc5c1099607cc00380431af6359429f83f921720f4c20a83d91aca0a6c6ab842329f639620f9c09d03e50a9e1f68b9a83e70a9c0f943238d42110c7ae41f383e6170417a82851a7d0bd60038d4685cf00ac00042a7808601ac123c0010056038a0f9c04300d6026c01c802b00be35020a2c48b07b904061c9822481b3132c068c393078d022e2458342800f040402183b7008604040158001000d01ce0ac8055aa46) (ReplayFast.packedGroup 6 0x422ca748b170cb235ea027c39306e23ee4a7483d902e635ea012c3930996005c722847517321afc357802507da4a842408b17010e49d40ba840f02120dac0278357052e0a947c841fb8996124c079853b1e8607ec2358b991afa0dcc3a88e710d76149c73b87071afe46c488884e302ae15146bd44179bd2071c59b42318cfa351433e8d630cfa4d1c6b78d8109960e4c29684171aaa005c23a8b990d5e4a8458b83ed08f608c43058e70882f4d1c20b83c48cff0e4c3a8467d813a350433e84cb0cf2034233ec09d268e350a33cc3c90796085220bc02b082d08c693a9551046110362068f94895b130c6464441895a3692079c67901e6110233dccbf0132371a33cc0f30cef026c9ef46758136324a338cb1322ba3592337c32f2a3901ce6a280731add19960a28cee84ff13746a141778992353a079c02b00120bf4079417582ea09fa079c43301e505ce99e817302ee052c17b4661813a353a02cc09b00b10a661158d4c81e704540158e8d01e60a6413c926700110f7e17e83de8cbf14cc2978d4e8cbb435c7ae446b88d635f215dc2bb1c56148c7174173891e05ca32dd2af1b8e148c6e1465982f20d342bc465787de434232ac32d065e2d12329c4c9192513ce288914083b7076c27946518996403a13fc01b04fe0bda327c37b259d19361ce92c68c930cb426590a3203249e2323c2ff26dd191619783712129109621292788c87446c85b4603a4c21a948a745bd8aea1af22ddc3db2a1516ce1f78e4884df0cb414d4145a80609bc29f85bd19a20bfc667860319aa16cc0a28527040a33720a2c4cb072642f49358cd9028a336a2d9c5bd280609bc667860319aa132c1c98cd119be14b42dd8bf1009642f466d8cd904d216cc66345bb8b7a500c1378ccf0c0633541c98cdf0a5a334426590bd19b202342de940304de333c3018cd519be14b4265853f0b763342301c603225d16ee57583f9865e0a6e7ae86ab063a418c851426f99c20fe4a018ccf0a6209bc66a864517e20a6c6638643019e337a14dccd50726338429885bd19a20fe485e8cd905fe0a6c00780af0b76337a14dcbf10b7a33443188aeb065e0a6c86e464584de33546708ccf0a62500c322863723e9191666a8393199e338417f8cdf0b760e240074643a6324824131426f999e0264a01936704dd190617f83f684d3123c134462d87f6481c0918241059e18b231fcf1b015d0d8e184831f06d60e3c1b1463d81920feca2093f08c770fec903907d04810d6e1f5835a8c7300bc9b74637882a49e231ac1791f6518c6064934b02f2071411b895b003505c6064823d240e048c0b89037155a04540e043df89a20f7a316d4b102e91866a6d8304825f08f409781228c2f3c149504615a7d20f8ca75461387660e9c87e461188f215d2306c3e3061f0324a63403787c63c6401b830e824f122c093460b86d6103a304c02904b9181e29e83d4868f0d1c805460381324d9a2decccf22625082131c39b04c511a61cd907487f3132467043f7805a00221f9c33114990ef60b08046873f1344016839f06fa0d9219fc3d9223d0ade04e807284930da401c41f986e20252039c05f00e6335a0c8c23d02464a5c0c89154825b40ac0784073825a017c681805f06a2001c98682b700e62c5a096c33f06a20adc02f8b1703f2149c29683f31afe36046be82491aaa04b46bd81650cc60e445cc424980be35f41a882b7162e0dbc12493c31af5092602f82fb0e660da423541f980be0d4415b8b17028209241fb930d077a4d642b08d7f1b0201741438d7b065207e21fbc141049201740a0824900be0d4415b8b17067e0bec6bd816507221bcc5cc82870c360e24194915b182909261a88248867f0d441e2424980be0f142de84691a0503a625f8b988033180c6a180ff0c06006419f83f705f600240748d3f07f20da40158b911a8e30341b882031a9e0924248c4cb0c09092617d852b1a9a12449d782491a910fe630183f9190118161b88fb4867f180c00c83f900720cfc1fb8d3f06e2080c667835f800e353a19fc2fb03bf0da45c840198c060fe400c833f050e31d402f833f050e34542ab8d1b0a56077c186836b1532116c5ff40198032180c0728cfa80330fe401c835f07f200e430286031a7e33ec606801905f60da43018b9106e23534295845a8c0b017c6a28603813a0adc02f8d6e856f03fc15b4597843a165a2fec2fb09224eba15bc09d05f6017c300860306d20adc004802b182a2e648ab84be86430dc45b842b7856e0c8404e805f0bfa03a46bd45fd80be010a190c601056e17f4301809d05f6017c004802b06d230545cc84bf00be0bec2968d8109224ebc190460380be54422fec5fd056d180604e85bc8bfb017c04e8042856f0adc04e85fc8bff0dc410145fd80be340a2fcc09d18f516fe04e8d20856f027400c82b70b7a039424a83f900b211a626582fb06d2017c2348b988b7b017c6aa4019a46a048c11e801922a9159e07d8e928aa7336c0038d9088b70e64a8d43f9813602641fbc05f1a890fce02f915726b235fa1dec4c71af90e8629392af1a6e001c67a43219afa0dbc124c51304910ade02f82b70a5a351215bc05f1b010a262de85bf07ee4662126c3a1039501d604e8e2680e30dbc06e405f80e2017c17d838900ea321c03883f300eb0fe402f83a30642159a038c07500e2))) (q (ReplayFast.packedGroup 6 0x400c74e83eb07b247146a9400da376004c007845b013a1374a1d8527041200341ca84cb002e39c4379847506d639dc3578135023a064c8768abc801b149c1048395166e132c37986fd08ea0d0473b86330d5e123c099953302ae00340af815089bb02741ad8d6e89073c1408e445ba876003c1ad8527081302746b783f189963b921adc0b3002502c61c780b0816700bc0594347865e10b4924830507b20dac28c40b181621a8216dd0e305b63d2217ac395065e3e2a0e6cdb91b660b546cd418d85f236dc1f18009039a00c2009c18d00263202145c6a10d560472009c18d181a0634007801305ea350c587828b1a7e026c6a2853903fd0bd6009800f031a350c5878d4b072a0bd469f809b1a8a02bc6a6859f25423ef435486ab1a920fc47ae8d4704d2137217ac00f031a004c6a1809b1a8a02bc0008d4d07c600c42cf81cd1a92131c8464013801e06345878013051634fc197809b1a8a18ec87182ab07d6353c9788e488517026c9f48d4480270634587800f002634fc04d8d450c7635342cf828a8557447c1ad914a85170cbc1cd811d1eea1aac1ec8f5d223e05da124c4c108fe0fe2009c18d1a962c3c007809b1a8a18ec0248d4d068e2e446a3807f066205940099048843737343218dce83f318ec26d418da4da06341e241df87b20bd20c8c32f1629063604c9511001e2b7c0c693e919060cbc1cd811d1eea1abc1ec863b223e3244649865321f5063604c8adf2a22003c647845d04120634641832f0c7601246488b711de23234a6c8c8b091e09a40618c92831b323c56f863b068e32446458593090504761cd92a081f72d641978dec810f0e547b3400f801e334c0078ccf00be003ca10402381f603d2007c0231a82008c0078c108103481c11e818c801f06440408023023a0264007828b1ac235b42989361172a159c6a8845b07c6086a040c023023a0a2c0c88099001e35846b68b130a624ccc17f8369172a020429c93e9057a3542040cf1b1ad64ccc6b482090a620e640e38087010106460118034823b008c04c80b3005e3212059c2fd26dd008e2f08c0d0bc2017c17d828b0322008c6a18d450cbe026c01c805d03be34fa011c5e100be351402480b30322008c2f08b91161e113c69f809b190200bc9e18d4d023a055c15593410c9906462f0805f0cc601cc2f080b30cc60bec1248019092a2e446a38b0f1a8607e40c88d4c83f307e469f84090406352c1b58f0e8cc7017c6a282fb01360d1631c8c80816717841458d4e804748dc0bc934b068a02cc01183b922fd17862f0805f0d15189626484cb1699178604e805f086e543a124c09b04911586267917b0bc11166194924e882f452c059919887870e0496743418a4e105a14ac15706810a2e14a8d41052a0bec02f828b199e34fc6a28c0d0ac2350c00c8b0f0c4a4d646a484c706de026c01c836908b22e441e192c3144d18966a18d3f00be351404d803900be35146a5852505f6077a22cce4d0d460da4312845883bf132c30281de8ac3017c6a2809b19020e7495545139b6a36dc6cd8b250a26059481e440980fe05942c982870652004c254428b852a1a3c6a1805f181a351404d8039072201745c884cb00be0a2c5878ccf1a8e46140b286631a924d6426785611a963534126840908b60dac8e4468f80be35143278548838714cc0e1468d8a66539a2dac48f0b690afe77782be8d1302745dd4295852a1a2404e9511086e01ca345c09d00e51a2614a80348acf03241b884cb07320d64a8e86bb0652188c72a801d061201f41ec856700790a5614a809900be358416f8c84852b017c1a88689013200e489890031aa20f6460883710529194629686508d130d441e2805f079e2e52343c02d1a851a1601286838462199632083b7015d15162168ade864b0d6c1ea4231804a017c2a28d410a8a009417f832507da2e4411886651a9a167c9f48d3f06e211cc1c994e92a3a351c340c32927a518d65d88521175d0c962a28b0f004a0c9429f82310c6a07fc69f467da2b20c6a332c2310a8a009417f866507da2e442658393002e34fc7388373093e3522332c545161e009411883250a7e132c31a83f91a7d18de59581ff1b4118d601280370461138e1b894e886bb136c28f835d0a522cbc0ff820d1b490d76106835c864b1514978832486bb2cc40ff8da6864b1514012805f1a820d7411883510a8a09fc01282ff09c6003c31a83ed08ea1a94732860d278e373c6d38325176518d61a8827f08ea18d473293c68c6b2cc41598dce86bb1514012835d0c17017c6a0435d84620d44012835d09c61094007435d804a1514118835104fe0bfc1c984750d5e1a94732860b16620d7401b8da68c170fb4a9b8bb3002e369a2f1c6371e9116d617f853906cd15961c98f60846308c46a18545804a08c42da84e3876e0092240c48f1ae1103e197905f06b6400a1abc3e50abd0d0e2f18dbb054b178c2988e228463190401241fb868614b46cb40f3a99e159202cc05f028a334a012c0f3004a12549ec805900e505d6773915c80b303cc012849527b20bec1c4805882e7132c2618e1281071abc0414087891e3592027c4cb1aa5009633e8d450cfa358c1188493267a03cc29d867d0cca4d1c6b7839303f6355401285271afe013c5cc808700f20f647ba8329065e0cb458b86351af5021e1c98d7d06de) (q (ReplayFast.packedGroup 6 0x2040548083001e030c9f494d10b09030e21b80b59a8a19e46a14081801a02049f480b48103003c00680830152030c01c831322d611cc04d8db301920894040824c8187003404180a9018618b49f484e909b502a604180a9031a004c00780f303510636041800f031a07340d4cee51a85063621b80a9818606a4041800f062645ac05484d701e63b940c640a98152073626585608353003406180490c1903ce2658d428187177c041c00d01060be4061861526dd030e006808305f202649b7803900521832041d1bb001e020c04e835105f20c4c1d295110186132c7729157279a070a061c39506a205cc1c88ee503fa11ac0d68a29047a070a041c09d1ade1414a884013805e0972006c0c306a2003c0068083159a0c4c8b584cb01e6004c0678c208027004c07980c3001a020c265800f06a20c4c8b581a9041a4bbc05441a98996417c21783eb23de3f3461586af218a3c6c61640f3801a020c61380c3001a132c0078351062645ac0ef40c3801a020c1ad8c24812b35141ed8d4a8107003c0e68395018602540068013161e086c04184cb019f0cbc9508f750c2e1ab41ec851f0351020e1ca80830996033c29c80f2819f369c26583951b46148c19c8e711eba033c23f836b0e1a11042d140838626128429f82691b460c646cf9159010619f210dc00f001a02540e68b0f072a086c265832f25421aac1918d4484370e5412141df8cf20f1a0e6c013039a030c04a800f001a2c3c69f8d4309a202c61a380b10e2107360618095001a004c0078b0f0436077c19781cd05ea090424983df0bc20d02120c70f090507360e6827d0905077e10d800f1b36367417e84d10482077c8fb8da709ee16cc6d242418736368c29283f308ea367c357848f063e41d41f58da5048208f4903811720fd086e00784c11a7e0cbc12782f51a860bf401784ff23ee199c10d836b05160c1210dc02f065e0d941d483ab09ea064c206813102ae45fc10d42f5862601e426e93bc849f0cbc0e6839b09923dd4a1c8dd6839b0cbc18984dd25421aa472a86190399030e04a800f001a004c12780c281e73c6c6d280f30671093e265840f08da14e431b82f50a722c84026836f24d62ca417183eb20be093c1ae446d881e132c1ca846d05ea36846e88637071614f46e942f585ea34fa236cb21165a2cac1b7926b05c6148c1f5905f1661103e26583950a9e103c29a8dc0881f0e5417a82438a6a36720b2c3430535030e04a800d001e004c189846d018614e42078b0f02ca137c6cd916f06860cbc1218f750e060f640a5851289bf10b41eb83eb27521aa472a83471a7d05962f18b0e818711b404a800d001e059406184df09ee0e6c2b245e19b6614bc6de4565865e4a843558d4508e60c8a27bcda70a5e367226fc39b0aca030e1898b2b09be13dc9308ea30736124c35781ef01862ca20b2c46d012a00340098b0f001e350c18984dd269a4b3c8ac867d1a8e0dac35481651ee61bac3258da08ac3130c6db446d812a0034009800f0ac211b42f085850bc518ae6dc85231b79178e1cd85648bc32cb45928b2b166200bc216862b0a4611fc9098a7a88db11b413ec27d0cb511b61cd856516422cb45938b25165611b427b83db2a16012455b45618ac2103e16f8b25081e366a2b0c31309ba15846a285650b9714946a54565a54a11d435792a11a7d15865908b2d164e2c9459583db0a4a4b3c26192928ab70fac20a845b8996397204ac00f08b602522a7cb270a6b19e425e45199a9e13146a444f7964e14bc59844df8e1e2c9c59885b3165d13761c792ab22dd116e01b845a815311d435780a90635116e006845b1a8912f626583c688b7003c04a8679038f132c05cc395078d0256009800d0a0a350a006c0b9012a0034009800f08b646ec29c94c9245a137425e83f90a5a14c40e344dda99248b429c8acf15ba14c417f82bd06d22aba25ecc3d0a62178a250c2ff0ac1116e05c800d001e132c08040b9801a02e400980950b96304a05cd1bb012b00340078095040a02e219cc39524963fb218cd285242a49e205cc00d012a004c00793e908b64fa42e580b90a620ce472440b98a72379c5a68f1b21c60f941a183eb049202e42da8e188297166c29c855b029617c2121c32f0d5e1a94121831888b70b7c6a9840f1629077e17e8431279a07b204ac00f001a004c04e8b17012a35bc0ef930d22ae0e5422d82251aa9077e1ca8541099608946aa832f05ea077c7ba4095805e01240008b991aaa02548ab845ba61e120a04ad34d259e35ec1b5809487a3297435d4341865e11d4357861f02bf0c74097c3eb025d030e2cd8535063e0fac97e400d818600341ad8013001e057c60d41c79e36318a0afc5270412304c22d922d0de6391473b8f6d0266055c5658c1f038e3c6c60b8c1d091e05440d985648187003c0af8013001a0d04104852708b60e542659279250a1bcc7ae8e71082a0fac73b86f10d560dac1eb83d12ada04d4099953308f211fc1ec819302ae0ca42a785510b2212842ed84df097a13dc71980c31c61116e82f83eb25090d06007815f002600341a0845b09033c6c2b8445b89960bfc23a86af1cca00dc22d811d1ab5116e59e835906d22b0a1a0c53f163644c40ff8d5a82bf003c009835b001a35d458a815f1e3635dc6bc85270412173406181c70901057e29f905f085e) (ReplayFast.packedGroup 6 0x9f426b81cd098a3d7471f80471b0e095458d41cd862607346c581611e1243620dfc6611b05043e02c81bf09ae0afc0e982bb021e360a15dc4d7057e0aec1a0c09d1a950aee26b82bf03a6011c33041bf80b2135c15f827d057601740df809d021f35fc023c6f7008e1c040ab813d027608040c9810e837f131424581bf1a810aee26182ba867f027471442bb89ae0afc13e82bb091606fa17ac09d1b050afe1f3909b26d63c3c10e84b50ab2158a15dc2bb00ba381215dc09d00ba36c2152c5250b75005e265801680e7017c0394283899e4cba120c5330741062e2aa818a810b01ac042423183b64e6a112c65f22ad086e0fd92f0841b160497741d383a60aea105c12b056d07f617f8f3883f3087414141f78d0a00320f0c2310019076e0c0902c804b0094006410f8a46043a0e6cd6d0aae2c7a02cc0592805072e1ca8e6a835b148419c41798992357a0b8c4cb1add03862918ee4818f53e46bb40b98136050a007c4c31b090036007800d028902066bb84691add015e2658b96801b015c60680b9001a18b405c800f00ae031c0b88081181e0f149b080e118264a0400b8b6082e3015c2e440c7818e015c60640c781720034316800f0102015c05c80c7181e400c1ec82df248e4d840bc8269094205c4286922682f3015c04080b9018e303c16f853f182630743288c18818f031c1e2417198922da462c852d002d05961ea830307b24b02063c00f001a020402b80b917c2031c2038493091e305c60e832d0a5a0cfc85140c7a69e031c1b040c388ca309205cc057181a46ec02bc171001e003404080570172030c0b2843702f20c4c8b5863104fe4d840d6851f268a3dd41ec83d307aa0fac20a821a835b42f46da8017175505e6134905f20060fac1ec811f823e34fa0b2c0c30172015c006800f02e205e40d6863101e60c4c8b581651a8d06b6007831322d609a40d68d46838b372c2908dcc82cb0cb485e8f750a3e0f641e983d507d6105472e863b02c906b61968f7507b201e4a83417982e2030c05c8057001a003c2688179035a4d2c0e285b5059252c40e081e103b506b60bc81771a8e0e6c85e92f109260f7c0fc417984d212720b8c0b9010234fa061c0b9001e020400680c302f205c46a28473062645ac1e583c9041639740e541798172003c18980c322d6020400681ad039a36cc2658475217a1abc6df831b091e05e40e28329036612ec288865c839b0c4c8b580f3217a03440e5c6311b6906b6007831322d607f46ce41719b3619e46ce40c3886e177c05cc0c3001e02e404c803900ae00340b8852d0a4e06b417a8205090106b629885270a5a0bfc0d684a11e360a920b8c1cb001e05c41ca80b9013200e400680c300ae191c18c847f0a7e14e4a7583d91eea0ca481c83b3077243aa0e5c1710172003c00680c300ae020402781cb0a720ce20e5c3951ce20ce47ae836b08fe14fc355831b21d60ca41dc903882e3003c05c80990072003406180811aa618c46b8839b065a42f47ba95010b99030e00780b9013200e404e805701020034a6081cd0a5a3554106809d01860e546bd832d1eea0f6403c91568187027406181cb08f605c20e6c00f001a02e4a608395013a073426590bd0c6235ea0e6c081298506b60c593cd1c4102e602b800f001a02e40c68099035a134417e851f06ce124c23782c7046a33020d6c39b09a206b421b8224835b0cb47b990bd1eea0dac26483d921ca447c64940b9810205ca02bc0b91a9202e402b81cd010200340078d3f062645ac6a1804d06de351c7c4848f02f24d2c0e28329059207040f084ba80af020405c8057001e003402492a51a7e06b40248b9107360dd47b98d4703ee161432c92f083ef4d2c0bc8416835b2e441aa8a7b032e0dd4a85866907d63fec1ec81350a960f4c29c8d4a8173015c00680b90a5a149c29881ad0482026401c82f51b2106b60d680b90a62149c296851f00ae0034120809903ee00e49b082f51af20afc5d142f5885e18b4a344241817214c4293852d00ae0034120862d1b2d090617f842b09a645eca3441ad817214c42938057010206b404c80391abe53246ad41ad817214c402b80810132357c16f8c828173015c0078081001a090405c81ad013200e49b09365073642f417a856717390bd63188e1485170f6474941ad8172026401c9361071a49ac0d69365172e0c4c1d2819706ea4ac45168631007502e66ac809900724d847518355065219a414f80b8849f0e5487942418482026421b8c8c848300340248099010205cc21b84ad16e24a7c112c631191505ce04c8437190502e68d88b9280af05cc6a28173001e015c05c847307960f2410dce5d1a8502e66a2809b0485015e0b98081001a003c11280571b3a3704a728db280af08940e680b9043636dc1ca8349217a374c02b8dc884370734189916b217a034410d40b9839a02e46cd42259a8a0bf4112809b048218e464f424385fa0d12120c049254a29ec1e0950b1721089617e809b0c72325210dcdb50192116475141fd897a366a0b9c00f010200340b985330a5a06346aa8d6f1afa013410d4173801e0204006818d013a05cc6b781fd1aa9086e6bd820d80ae36020fec395217a3d747df86ab1c4a1a04a9941df8936354a0c6c4372a21020e2b68c2c8103020c0408c0c818709f49e6824c81532ebc2918bb28103))))) (q (q (q (ReplayFast.packedGroup 6 0x35546ae825323c1050e24584cb1eba15d48dd4081a6ca02040a1804a81034d947ae80350d560204609404b9822359c0258d508287391435f809d1aaa30541858d7c826735546be8fbd162d044662383db1861004e6a98191028500168988005000e0164009811100090176003805880270014003805900ba4f44009405d80ba04cc17c83890bbd0176099801300ba03cc00c8f5d1c7e0d54606405d80ba004e09980131a8104ce101800502660e749559510826707e40f88203003204cca318229013a2c5c12d8d7a8447359c2638d608407004c01a41f983f20014327951083f30014009809d03f217f46b141f9813a004c6b1801903e235f46bd8413162d07c6009809d00ba358a0e4c389190906a66098d7104aa2c52088c1410222043a009c1a91a8a06a400982f9071215220d4c2f900260e24a884013800a050400380590222043c21e8391002505c60cd8353231d004e009843d000a193c07981a8822314dc0b88110837f08a41b28f62802746ec21e81bf002610220dfc005037e10f432781c9039b2d846098c1906e643e20dfc1bf081246ea088c3e702223cf20e4d36506263b940d3c3491ae505c61f3909b26d608748344163826603ca0a1cc131d4635ca099c09d02e1043e34685cb1a8904068c8844a81ff4a7404e92a481c7161429885271b2903861bd91be800b44c400240d7978a148c5e040d1a9fe18aa032c0cb0155014e03f85072a650016002805301fe0afa029c00500a60e0478782f480a7014c02c806501ae089406840d79e1e0dac04e8d430406353a032c053044a016406b85cd0de639dc03280190772092c04e8019048e043a06bc053044a0164068d30d1af654846a24065844a074c04e82f9039a06a2029c059000a014c1c083270c12004c227874f27b619dc032405380a60f9c19e88c301a217346b781011ac5034604e8d411a860a646a7405385f2173402980731a8a035c0704053844a1734029809d0b9a03446a140d7813204ca05cc09d04fd021e87784a680cb2e6460a8b1702b20192029c05300ba3582029c0532a760aba029c27d1c8a1afc02c82f90172014c20f8203228e0dac7fa8c1080a72c7c2b58c1e80170fb46084005800a04ac0059400800b5004029822500b2021c071814302c60cfc18081a701ae072428280048393050428280c90511035e37e860f0de61bac73b861b222e0e843368f6323620ad45c88ab520ce088c06b41638092021a0a1cd6d1ac635942628fd902b639dc8d880491729014e1128059010e050c0e480531c5235145cc846b0de603bc73b8b17026a0d2c104909b1afd014e28b81f121360cf41948053098a146458f83c11b2d014e37981631cee014c5d041f183f21bcc73b81f1032e03bc09a8b0f04122c6a0f8cb91173e07c455a41c98a8e10f20a1c22500b2038c6b68143098a0f9c19e90250391050e13e8059010e038c6b68d631ad213147ec85dd1cee050c1de947b222a1d3a0a1c5471fbd021ea0081431efa089423a8e650de639dc071805905f20a9c6c18d631af635bc0ad91b117320fb460a8369010e3222153c143044a038c02c8f7d0de639dc17c82a702b646c41e283c71a862e5c04c82ba878f1bcc73b815b23620be420f83c71d0a54941ee8c0c878f54946a043c597460da433a424b9a9e36541258b1e85770da464342a79aca35c46c5841f1cf23a141538c168287016415d834b213640941ec82251efa038c37986f1028635f46a284631afe08242a84143844a0abc04d814305ce0f1a15dd401044a3df4071805905f20aec6b18d6f162e3b940778c1507da2e6215dcf7d1eba1aac15d909b067a0ca40e4903328bd07265898d41039235aa15dcf7d0de639dc1e283c7013a0be46a18d4f083e0fb415d43c7813a06a60d48c0c878b35a458981f11a810f060ac92a6877b51ec7e98b12855f35b41578d6081c3360c6b18d6f1afe038460a41338712050a05cc3890171038e9e8805d00b23df400c822501c6445c37983a11cee04cc2008f0e82670ef48d8943102650ef655a8b910b9e2e7a071c0730722038a1dcc09d1a8d0e8658c8d8501de2e6a1aecc510a46314a15fc35d057e0d740ae81d903a609f417c83a11a8a3b9460a83ab8712543a1d0c1d304fa0be40e6809d1dca30321aec15d068f0e0417ad3b7076a160a15fc27f04cf0274986415d87ce3a6c84d936b1e1e08740ae912304cd07e604e8518837f0dec9f640ff85f2017407f81bf03f20e2421e41f9828207e413e82bf182a2c5c1de8d7a857f0274087cb0f181a0ef46a3400b82820be426b800b00b20afc08783f727310afe08882bf03f10aee73c8b90821f0be415d827d021d0aee17c9239039b0e2433b410f982a0e241f6867b19122e646b7837324d1002e00581cd00b2135c08782bb068e131417a8518868f04443878f5d1c7e0d1c17a835d20ce0d960ab938e86bb36046c985b90a0a32421a3c3471a890aee38784d71efa0aec0ec433f867e14621adc58d12e1073607f810f89ae043c784800b0e1e3d7471f8047039a0d520fcce9b26d607e40f19526839b02746c08f6f162d011e1a28d468017043c02c81cd037e0504005827d06b609ac0238d6886b7011c6c34355828206d421443499ae209ac6b04347813614146404345813a35ea15dcee503a7150c6b141cd80b2043c2ab81410016) (ReplayFast.packedGroup 6 0x3dc1cd82ab02ae4a6c194801f161d0726010800b154a452c1f584d305fe102c16f926d013238b4648417b82f607220e8d5151a8107261188d9882f734fc6078e2d1ab904de6b3836f0ce1014e0b0805281e70f94ab4408d800a111202bd4cd01e5002e010853f00be0bfc0028141011a133c9d680571a8235846a884cb08ea399409b849723ea10549c3914700162e5209bc05f09963d7471f82ff081635ac98c8c11024302640e44057804214fc17f808d275a017c0a08057092e048407985b103a10486010805f0a7e0bfc04693ad0282015c24b80050b6204da02bc021011a133c17f8005081604840bd80f303a20edc82f83eb20060f641e7924700ae07e43a283710d3d07e60a0857b1aee0e6c86641d1899653320bdc005004214fc10181d082430bfc267840b028234fc1038d5d0132320c82f83eb219a0edc129408d8042017c0029365011a3d7423a8e450df61a9437f817b1aca35846b38d5100963dec1b78b131f5a0ca4090417ba6ca001423a8e651eba1aac29f805f03f2417c1f5831f040e0edc0bd42078726354a0fcc00526ca04de09b829b065a0526a898d46811b4d94010853f00be001423a86a51cca02346b08d67200e3542046d365000a008429f81d1011a001409b93651eba38fc0a4822103f235cc19c8c1883f3001409b81f924d6304a0fcc00503a23aa453d41498282052473e8c1924d615ea0e8c13707f20c6458a41378632354a06ac53f05fe0f947a48e9b26d6087409b855f0b8e12bc1b3402181aa00846a241bd94ba1bca06ac0d5037a00840e8809b1902077e21b80f283a3026c6408f21086e2e443028d4281ab00846a080d5037a00840e884cb01360e4c9428c810c2e0fac2238b0e83a3071c6064129981a0c2c6a440d583a206f401080d5025107362bf857d1e2a081a094cc0d1a86351c6a0832d02524dac0ab8142825302547ba809b071e4aac64040d5839a06f401084cf1a86350417e840b1a9a080c58780d51a9614dc9b5821d0bce04a4257855c839b07340e8c0210842350a0e6c021039a30346a48d4704d635020e6c021181a350c6a48d4105fa134c205854d1a9906f60108047800a34fa010c021013a011c790950e808f008404e804701d30bec1d540719afa01c460a4047808e064404e80e9182906ce0028d54835302646b784371911066e8c7813a80ef087481f8f3c806b3d7471f84750d5e3fb403b95328043008401a4047831a5302010c191008e008404e8d7b0336055c0b0938f162d066e26581431ade108460a41438b1639ea040c115016d011e0a080210102066c0d48005008e050a0d4c53726d608742f3855d2652081a023cf5d0df6011c85e832d013a36046bf82290b260a340d3c5010945050e0a18f5c833714ec04084cf004206440cd8201043a084437986f1034e055c09d819d232206f42fd85d10bb606a453c816107d6027458b823b1e2906a66c390451af5069e7ae86fb0cda069c1a2419b832204f40ab866d033606a46bd4081806a020401081b3013a4a720d9d36b02ae06447ae86fb033635f4ab38d7a833719b40d98f63044206a40da819b182d06a67ae86fb034f42f4196838283373d74355809b2572322a040c081006905f66c48c1d02fa35da040c2470101050e6ae8d550ae6355a040c1f9000a020401a8143033610849b2419b828600840cd8049000a530c04e8d6f091235ea0cdc421000a391435f819b1aa62e4c33f8d5883371bcc72a8e450d7e069c0cd837120e1066e6b7819b1ae5069e5cb84891735066e95a82a51b0d050e0fc8143000a012a0bdc17b182e1224609417b834e0e5418590bd1b09050e0fc81430a7600840bd8157027a04ec108918f033617ec0de904b08ee08ec8a9417b80424d940a18f63044205ec0d4819b12a506a6037853b035204fc10b82f70bf6454c23b904b037b3e84a8841a98a76463c0d085fb22a611dc2c782c5155905ee00281d0828700840a18005035205ec03781d083534d947ae8e3f02ae4e3c9b291bb03520d140bec395217905ee010800526ca14ec0a08f63044207449c7817b02fa0bdc0d785fb027e454c23b904b04ea54420bec21706b616620a1c00503be3d7471f814302ae04f409d817d039a08440de918e839b050412941bd8bf63d7471f853b029208848a98477209609d4a84417d82ae00149c781cd1aae095458841438282094c336402183b6008429b8e9b26d608740a1817d099e179c8c8855d05ca12bc25981290506000c1d9824482fb050c010936b02ae087474d824b02fa088c0de81671c05092e29b82fd09a60e5c257855d09f24d5a0bec00526d6060c0e8404b809635820b3d36b02fa08740ed816683a30274099c1331add059e29b848b0b36101417b85fb03a2059c2c342318132329a0eec1db058608c40ee88590275008601a8143000a0084a61809d084236046bf94c109960e4c942838b07d6026458b93f1022a3222123c005298602746be842124d65302010c48b07ea064404e8d6f09960e4c7ae86170d562c5c064831b030600820c8c0052985050e0a1803509a60bf420591bb000a064404e8d81073606d41148e87065e2c5c101c183271d07e6a8881f189a610c401791c683230e6c0c84143806a0014a60814323760e540c884cb072a3d7473883710aea11ec04e809917320da464441918282)) (q (ReplayFast.packedGroup 6 0x190402f82ff0016012c06280d7824211d43528053065e02641828321190d012e03b804b01ab0264067c05f1909012e005804b00ee0924029407180ee0bfc1c48012807f147493940138026001469f800b0026001401f84ab02e6354a01fc005002654240028013181e00140058d5f0a6201dc37e860f007e4c646ae403f80be354429e91f5067210b46a94013807e004c0058b0f02ee303403b805f1a8201c474d80f305b60a8c085807b8092350a038c07700be350400580e3090500fe0098077001600fc74d8f4901e60a8c08580490871012e04c82c0807f002c071801300ee017c0e8804b007d014e04c8ade8097002c04c8652807f3d74355809917ba047456f4013802600fc03b800b0282035405a842d00961054156805f01c6173423a80530d4a04dc0d2807a80a7050403b82ad00163d740e580eb0df62b2c60b81a5233a113412484f2809701dc02f8d6118262c546b88161028500fe0a0807700260ab4066800b086e012c13f803f1a85012e0058077086e004c06680050272017c01f933325021894074833700a6065201fc0e300be00fc06780d6802701dc02f800b028e01c421a8095016a069420a842d00263df46a180e301d63502009c00b1efa01dc02f82ff000a13540628013009603ae0e58acb1f7a3062009c07700be00140098d60807f03ac0718c11172a2a846b68b1306e201fc73986fd08ea106420e86290d4a00fc01e9163051e0ccc07e40d781c62b2c1278ab4819f0cbc0678475072a1a948b18b6080e3002c03b84370b9a017c0a3807122d6035c6a08077019e2c3a06bc00b0b9a01dc02f8b251b52034409940718016173403b813902ce063c02f81cf00e2035a0c7c07700be11d47328c1106b22e520b3c39300ee002c06781670a4e14c45ad416780ee0e4c06783191eba184456540c58a3e03140e7414785fe3d2421d80f2827301dc02f800b0b9a53fc58a8d610267185c1cd8c12823f08742c680f280cb084403240e98caa0cb426680fa80ef002c11280e91a8a063403b40e980ee037604e809b0909035617982f1042e068409c408b865e2c6203bc0d51ade00146aa80771d36022c0d28d7d06de002c6c1821d24d232245538379019204cc6b140d5801601dc74d808b034a001404e8d3f1a86353c0f58d488117002c06a930d03b201dc74d8193043a00145cc808b1aa903560ec80771d36064c10e800501aa107c266809d1a7e2e449c3837107a101ee05a90ed082a391a03bc077012a002c074930d1ade351403d81a522c248040ab919d034a391423a86fd0d7e1abc30780991912040c01390ed2ac63c841b581e91ac60bdc0a3903b045e088495c8c1480f701ec0748d7f1ade037403b800b1afa118c1b78d7d1ade002c98680050de646a493486f10326322409f81031e4208046b18551051604ca074c0dd00f601dc9f1841f099a02746a583150cee3c846a040dd8016360c06ac00b0cc102d6081802724ba3b7204ac217034204fa045c371037901de005807700f609fc6a78d43012a35145c8841f273901de03d8077013a2e646b78d63097e03a460a407780f6002c045809d1b064c345cc8d6f06e239cc9589269082a35ec64480771d19022e005809d261a2e6460a824f1add01ee00281911a7d01de08a802b03ba109a00fc335052245448b1401980f62cba005c00b0a3e00140a0801900be01dc00f842b016a022c6d6852123ea36ba045c0b50116452c1f5911f07b2134c17f840b023d02d6a8b85270a5a364a026c371065a3ddc7fb8e68803f006400f805f1a820504005851f003201dc00f804d0117167c6a6404d800a0064005801f1a7e0bfc28f84731a860e4c0388b9107da30340da85b702ae48046a48129009a1af40458d4681270f64801845c803f0064005851f0282007c03bc3e501aa01da00fc00b0a4e14b46c980190016149c02f801f1ad101c6239802186e2121a00fc0190042001400585271ab6007c90081570a4e0bfc28f83ed00e1008600c800b0a4e017c6b48021000a006400585271ab60bfc0498d751b1a361c02683ed1835024e01080050032002c2938d5b05fe122c2398d751b1a0dbc1f68c1b0b7a40ea038cd750b6e306a010c0190016149c02f8d69000a006400585271ab6007e293801f2a02026422e401f9aea2e7c1c98fb88033002c00f80190125007e00581c300330064024801905fa134c00f837700164dac10e8e9b0a3e0d9c0a080210bce07342ae402183c6134c17e8367035e4d5c28a84050aee174200cc0710016024c010801f016a01c4023936b02ae087474d81411a8200642fe816708463524606836f0a060372038c00b0a6606cc05a801f043a4dac74d80210a66055c0a08d63038600642fe816708463054281807082cf078c0d7935705e246ac0c740b59a86002c2998d6e804302d400f8e9b034a00840fc80471a864dac0ab8d4902ce351a0fcc021003e02d474d81a5001614cc0d98d6f26d6055c6be81671af507260e1809282cf0cb422f40b5801602d4010800b0a6606cc2998d7b1ade138c5cc402180160c4c00f81670042024e0498d4480430c4c00f81670386002a00fc10f0017007c010800b080e10ac0a0817b80be47d424b401f8042002c16f805f03a20014010805f00162a9416f914b07d6134c2158f4905fe102c0bd81db223e169c1ec81c9181a) (q (ReplayFast.packedGroup 6 0x13c274805f00a6111494d81d08163013c21e406583ca3e92027c04f03be05e405880f1020a01942f980d704ce014c0ac805f26660cbc0c183d92256031c1149503030219ca0c1c05300be4ccc19781591dda47140c0c20907d6438c2f74065809e077c0588179017201920bcc02502c73c6c0f0410589963352078c2f90162077c02784c101e202e4032917b03c103c62e680b1801e00bc12e81df009e02c403582df004a4dea058c1df02f202c404e930e8163014c260805f01624cc2032c4cb1a01013e032804f00120bfc0b140df82d204ea040cfa105ee08dc08b80b701e2027c09f40658306013e005802f00ca33ec027913126f5013e02985f3009e0274681805f20be400c2588d2680cb0194007808101be08dc0be40df8102019400784c101be02dc08b9191082204fc150913481bf02040b4802f00ca003c0be81170b9a16bc0b140a38bd6068c10b8105055102060178065001e130409e813b024616740b09191241e053c7d582cf0b9a028c05e900307fd01960408064814f0984132813c8103466c10880cb014e037c05b40658016003c029902d02ae05ac12f8259030209948ce8081035e2ff40328b7f1a0a007c0008cfc80cb003c8ce800b00a62e0c69780011a3e0cd4148861d0d420c1c1ec8064835f003c12e902d04b20994040825f233a06040b58157001601941ec8cfd00a62dfc6828bfd05224544908419184ae4dda07fc3411afd003e00793651e12064407f81a5954a0656817800c83234d940c88f08801f003c94a805f01fd06460358194801f3c2407f936500a6447c8a583d907d6003c7d786a91caa48440c841958986341a0c8d36509d24aa20c7cfa30432066a0c1c2fd1e7101ae005806a82ff02646874133813a34a2029c0530016023c0038ccf00a6023c05cc007001601ac0998cd4811f173405c82ff011e146c329417785fe122c2e040b9a61e037405c408f813205da029c08f00a607da0a4c09d16a1014e047814d262205245879103080e11bc0294149899605220b0d19b02c105f620891911f3d058611b91908293023c0a48161162905ce02f849502cf4244012416183c205360b6938e8293124c0fb9091162904a68c891e6823b0b7c1e18d20811f2bec98984cb09863404683808f19fa0f0c274811c811f4c4c0948d03099634042618d070856017c67f853f07aa2a941ec8bfd07363dd4194808f06c104a62658d01086e04a209cc025198d04de00580588267001c0058145001616b415b812081fb001c07e4129813631ca090c00b19a6001c6b6411f8a5614cc68d411d845a02642fc411b81920f3c1fd89ea82172ebc5d482d5156d03f6005814481530d7429780a881e70fac1ec836281d70564197832b277d03a60bf821281a32e641b88d6e818b17ec8a940a98a4a318204ac2fd09a242a2046c3930cdd022e18e831f00760cb47d78acf07322cd203bc5d9264a03d2034c48d09b20e7421f404b961e14c458f40218a3e0c941eb4013865a022a005c00b00ee01140028021002653546d385231b45011607980a9012a051c2ca40138042004c002807700be3542009c0050016008402280d7002601bc03b804b011a0bfc0348008811b0014607404b800a002c06b80351aa5011601084370119008603b800b00420254071804500ee017c6a08045001601dc0098021009609fc17f83ed1eba1aac06292010306350c60693452a650316022800b00ee0084025827f08ea399417f83ed0252350a025c0490043011403b805f1a8201dc06880c50026002c0258421004201c42b8406980e205047ae86ab00d2088411f8f630236055c9f882e11f6101a678a8aad07d601a418e83292071012e03b80d1018a004c00580210c7a15c2010c04500420344009938f0406055c02540d180ee051c068800b01c50346022807700be35040098077076e10dc022800b04fe042c9c780711a86055c0c18f5d006a1bec6158c2d247630a2038c2ff001247d41fd94fd01d50116038801301d2011403b82ff00be002c6b6853126661bf43078369271e03ac0ab82b8808b01c400585cd0089025604a821d015246742f84045802601dc17f80e907da01c40058009008a038c9c7815703060342074c071002601dc02f800b01d24ccc07e8d608217051c06240fd80ee017c5ca8371001635b42988487037e35aa074c07700e2004c00580e9076e031407180fd013232e207ec00b00ee0edc07580c90dfa11d430786a50132321c5b88c9122c6139c83340eb887247d2074c01300ee0bfc0048071001600c49c7814702ae060c07185cd01a33d8c11082291e2a0fec0be407180e201dc02f843703a101c6024807081530f9410e895e80e3004c03b842104064e3c21b81570c7a01dc062946120ce19ac3758099191648ec647404b82923d8c0a68a78802701c40094021801605da009c04b000a34fc00980770c820bfc1f683890096017c00580c5004203a46d88ba71b5217a464b40218ae202a401080d081d301dc00986410096350c58783930c2d012e038804a81af12ac6a94071802601dc00586410b99012e00280770096004c17f83892a11012e005807705fe017c009814100960ab432083ed0712038c06b404b8096004c03b82ff07120014a84404b80ee0bfc00983ed00ee01c402580c59d3603cc08f81a30215012e038801300ee) (ReplayFast.packedGroup 6 0x1f69e681e0807744c401d40658a4a4ab201dc03b00164de2030c27304ea0402028ceab1f4100ee1c2803b0b3a05a40b58fa108f2133c78c830d076a060c27880510b8a03d4050903680a30bac16593a08077018417c93cd0786133c7dd920f00a60bb417782750b5209c4126838900760e94028849f012e044406d83f10e1a1afc1cc9147082a17642fa93250176251c6b48d650b2635aa028c3c303b1009e8b484b8800310d4024817100020bac17781ab016a09d4267829305a60e4401385372301009e17682eb02e20f3c10f8246800305c4032805903260f3c0128103004e006c1bc80cb021a045417982f1052e04240c38edd07b210540008369009211ec219805d1a022ff467f83951d061af435d8e8b1cee018c098807d00a20dac1d883af032a12ec22a40b5879e02d208ac3cf02e20094024937900ba02d621980b481970f3c0b8802505260a5c13c805d26f1019601380cb053a04540c882f7209a0192065caa70206009ca0a80cb052e09e47d08613048905c61e78103004e05c41088ec700a2068405a837f086508461d98171079e43b40d080b5009210ca0b8c21102e210d2108c0cb04222a9a123c3e90e750916081802700a20794876423f8a4e14c468494c91a1908ee02f9378845f08bc6844109821249fc056423187b604ba117c3db0a4a04ba0bac3f117f9003e0078174809b003c0264035801e00d20d6c00f035908b60078fec8457003c1f94223801e0ce2110c00f25050866007829a842f003c2ba4213801e39a2106c00f0645081e0078f88840b003c8514203801e0af20fcc00f0885015600780548377003c0dd40ef801e03ba0f5c00f090d07a60078aa283c7003c85e41df801e40ea0eec00f05b1074600782dc839b003c9c341cb801e13820e1c00f218906fe007951c837b003ca9041b3801e54c20d3c00f248106560078e588313003c9584181801e47aa0b3c00f14f105460078ffa825f003c7b4410b801e1bf2082c00f0df103e600786f281b7003c72240c3801e139205dc00f0a1d02ce007850a8123003c30b401b80360da2046c00f07f100761f6801b80360bfc046800b003a33ea00dc0c90122006a00ec2ff26f5006e05982ff011a000c00e801b017606241d78fe681770d3400e40b385fe023466680b31cde0ea488340b385da466412f8259154e4142054cf1512a24fc2046c47b02cd01b62d3914280630654018808d18460654018808d00d900c60188c1b020a0032046c313007630540188c1b011a124c1ef809d018502360188c1b001a4cb4059809d001a00c460d80a9062600ec059808d05fa026485f8be6811b003c0ae809d16ce2b54619808d188d02ce189803b185e309c616822b013630940598bde815300c460d80c1001900c6006814d001e02a40418541041a03e406d8ad70df21ca456e8181062603c456d85f70b260a342b7822107d602f405d8031243652641a78acf24aa296a06dc00f01f202a40418541041a060406d834700620faca628037189100c60068061068e0bfc0048031021608dc029410b817a045c02940db801e02a40c080f901061504106800d021611d4357861f063a0fac0298237017a02ec16780bf01b6053a07cc0a90a8200340b7848f01e20542054c181062600ec0d3800d025e40bc2a080a9068e030c07c809d15aa0acc62740c3985e030c61341a7829a0032097c00d029a06040d38acf186604bc04e9042835f003c23a412f801e15040c08313007602a4097847482a305447f59175296248fc2e1412f830230cc357861f20660c740978c3a834f003c2a08181062600ec05486f908ea1ca43528c15001a3a941949255065e450c0b78add0b22048c32b8ada83330e9c89b41818302065602f9398830705ac267841123220a020c0c181184602740788c3e830306546218541001a31042c98c231d5616940068053046e01b40418c45213a17dc1f580bd022e45b41628be304da292a029ceab2322014a043c00f010d05f60078ee8827b0a1c14a90888223003c7ae403b8076410461f403b8222060460a803b027a0cbc1968adb0c62316209ec00f027a15a4851403b827a05f400783ef0a561be47ae86f31dfe1b2c3558e55065e0f348398309063e10541b5838f274a00ec3188ad2827b0f641ed813c82fb0fbc295832d02fa3bfc0cc8c1a8303305460e800d205e40d40c08271183506061f7852b030205f4194809d276e4a14612418187de060419493b7061a31241b584708303060462483c324510606007852b07de3c147e5417d801e43142c986f91eba1abc39486fb062e069c85d4111899e00348bd849307ea40bc84882f9069e0e940888acf1862042c1c988b88223003c17c834f074a495445c8393007645ac6238ad30a664a0c1ec8111027b01e460d4121801e4462085c32f066230d2082c083008903c678d863a8107017c608853f01060c640078083020a03c4006853f226230c41fc814d15a5020e082810b024208140414121989a14b4612410b820a18fc07840838a1a020a082c05f182213a416f905d01e206948a583eb05be10ac827800f065a008453c40f180ba2ff206bc00f04dd0176005805c818f04f409f81a3082102c60858ba4811f017c68a4057824233fa027c47b2aa1003e265804f00ae003c047405382fa04ea007c00f01620d841c7911f07b2)))) (q (q (ReplayFast.packedGroup 6 0x1be1ca836f06163efc17186bb0a3e0fac72a80ec80d3148c212406586e20e4c128831880c702645c0406180be119c688808d1a1d009e0b5848f004d0176138815c80a3002c042404381d23c5a020c00b1a0100ee1f183f10a3e0f4c2ad83d48023004406340238d561bec1df401f8c3a0442008d33d0061000e011809d003e0284011805d003e00ec2678d0f00060bf421892cf08160dac08f823103da3462001c03b00ba343c0008b81004634041b8822f00f20f6402e8001170200ec6878d0106e2000c0118679025d000e02e80030082014402e80030076010468784cf003e33fc0c28d0900460044118837100d23402020c0a1003d008e00f8043004640bc020402380ba007c011806104d233ea030c0230086017400f803b1a2a36748b9800100c22c9c5d486451b65008e021801f205e008a030c01f02de4b3c04084ed0275008e02e8023003e010c0ed806105ae028c08b81008087017403e804303e2008a021c01f00fa010402e803b099e345468782df02ee067c6808d1b1a120f3c29080171701010602e8cff0006023a01ec00b199d004602f8d1505f6019408f80111a31007e02e801f007a0c4c0018cfa807b007c01d803d05be017467f80231a1e53c468b403d803e010467f800b000e3e5c01e404181fa007c01d80411a1e345c0218d0109c601460008b80808700eca6e8d0e8083027400f80fd00464b3c1b592ab071e04747b98d34807b002c021401f803e0df4967401f80fa007c74d819d00a202da00fc01f00fa05340318077049a01bc35781ae803f01f4058803d0346010407284951d560bdc8bb8075000200ec16481b92a5a00c40ab8b0f1a7e2e446a1801f1a8d02c603e804100a101de031807d008201dc058406f80fa010403780b180a200f2037c063028201f400080b1008201f40d1803b00de058404583eb017a045c20881c1029d02c601d8003013d01de03e80010076133c17f805f0a7e10bc181814d071213bc275834f012e49ca01ec06300fa133c01e80b100ee01f48648063000200ec12694c3002605f404e80d08163018c267807d00ee00f412680b11b8603646dc403d807a04fa058c06300ee03e472a803b00fa432400080b1017603e472a81110d5603146cf84911b69031618981ef1ee240cc6d240bb9b3a36cc6df80a586e2062203bc07d2192018c00081410076133c001807709ea461404fcdab1b5a2e9c6d78d991b5207bc29080b480ef0504001803b06d606646d58dad1b5e36640f7852102f9018e03e8041099e018c04f406f80a6013c1c44063834617ac89a4041833a037a01ec53f200610bc03b4023800202ec0528d0100de2ff4011810d00060e5401d803d0b7e0dc40ef8f730d7a3a2c031809d00fe34d4582811703b604a2011cd0100de2ff405d80a50082000c01e809d004500f6001905f29920fac68485270459008e1ca803b1a420dc40ef8f730d7634d431181db007a018401140419a0201bc5fe8003072a105474186bd0d5610bc01d809d1a420c7c23e83eb27e22c1201ec041007a064c03f91e7160901be05d80a51a02027401d806f076e3482037c00306e2031483886bb0c4639545278d3500de52fc582406f805601bc8f3812900c2064c08c812c818b400ca6483d91a12149c09740bb9a0202ec00140a59a02000c05280bb8b5a033404e8b85152e0edc29f852704462ff2052cd01013a000c05d803b018a34840528241002d031600184cf20be05dc0cf83eb094a4a1205dc03b0176342405294c91a4102ee001803b0a4e33f41b881891a6a14fc10140a580f20f640018371297a0c22001c003047601d60cc82fb00be009424a93ad0a3e17f40b9803b259e000479c805300560bbc13a902f0b3a00c404b8157014a3ae43008075018a02ec0c086bf162a0d6455a40c580be075c02f809d1c222f241b8807f127a07d449f407580be009481780c5017601d2062c05f029102ee19a9395035d02968c28eba8007000c67f4081875e0752001c1790006133c02982eb05de09d405b80bb027e4c5404f80cb010214fc8018077814a01da040c05304ea02dc98a8eab05de0bac04f813f040200ec062802f010103166ed8dfd1bf237fc6fb859303f102ee0298003018a02ec065c42f019502ee13a84cf0176175a065c43128a903160298479017603142188d60818b09d42e982cd05a2055205dc4ef259e358205bceab00a6133c29b85e7043a40bc05b4003899e01f400185370bce40bc0298eab043a09d405bc55d0ba217ec2d44003800601f40d1819d00a63aac050809f02c2045c05b80bd0b5e0ffa05ac37102f90286817807c813f124cab7815302d60314208400380fa3a6c001407d804a0bfc03e400380a63aac98a80c504ee02ec0508371000611ec1c4951b073200c2001c05304ea02d409f84cf00060d9c2e28117206e027c07a40039d560bbc17580030101031629d84930472031205dc03b013a377401d84a11bc209a46ef900307b20bfc03e95531bc604fc10081e8816b133c89a40a1807602840008bb48143000434484a10142149c5e040a185fe400c134807d07b22ef48648221157500ee17c83c3007601f489880a1000a340405a80bb05f200ec03e800519f502ee1058132816b00ec02c40a1800a0be401d807d014209c468440a185f200ec03e83c31a0244c403282e702e9) (q (ReplayFast.packedGroup 6 0x122c6a64009803200ac0148d470006353c0108329001230340da839b21e23534174857907d6055c07b4009805644c469f8021065e2c3c29c82ff003a2e4403286870011008629c8019005600a46a391311a7e000c10c821b00420ba402d841507d6350c109845b07262e446068075003a012a014c019005644c469f815b050a050c6a1839f1819006609581f700890036015860a800744c40068003029a003400580290856105400c8003007200ac6808d170c160cb41c982131d062e0435e801d0d5639ec04140298a7e003400c84cf05fe05ec8544019800600e4267853f05fe00340058269024e4cdc9a48201046a342401f81050e0205940d78e65001610542158d01039a0102001c0432a72000c267842b009a14fc17f800d001642a401c8235223e0f641818595154a020c00c82691a1200fc01480568033017c24b805305de025c03081b700560d3c0e280190c6a07bc03f892b01a6250a030c05f040a00aca49405795fa02343054043809a08d401c853f001a017c021902f0056018402b818b011a2c92030cdaf1b5636b404f81ef260a06ca02bc1ff00321924594404d899e0bfc006917b001601160158cfa8087002c680802b15fa07fc305404180562e0201cc02b1a7d003601c800d0b5a017c0a28056807301040038039001a010c89591f52a2e0f6420a84031a01010e11a800d0072010400384cf0a7e3424021810504061c04680842b06c2447c18183ad07520f642ed90390aa208240304043800e00fc6844041801a001c001905a8073010c003800d0082000c0bf8038808701040068ccb005600f2020c059001a001c0208d012a722dfa020c003001a001c01c8041046a018c17f83ed0106001c0068d090a7e026430581ad1a3500e601c953916dd0106006802b000e0bfc3058b812a720fb489591f51a02020c08d83d9082a069c57e400d8d06003201fc5270a42346a01dc42d1af100de29e8493012900be2498042805700bc014806700160bfc0a38389005600dc0208bfd1a120e54293803b03b600fc06d81af04463db435784790a7e54cc68683290b4e12dc28880b30bee342a01fc02900ce051c00580371a12149c015802f00820bfc1c48bfd0a7a088a01dc02905fe019c1c4800b006e2ff40178041005600ec0148067028e002c01b8d090a4e0bfc1c48bfd005e01040158045007e01c49c780a907d608b201fc03700ce002c014802b005e01040a38d090a4e000401f40458a7e088a01fccfd16fe004c05a40378056017c0338029005e0bfc1c4814d205e44c402281af0d5e00dc01f404580ce00a481791311e3600ac0a38001005e149c2968571031614245ea804d1be100de81780530116045c11b8e98805700a4033814700be00dc0228f1b029a01dc00180530056045c11b80bd07d635ac6b284511ad101de0338045005200dc017803f80020534898838d00be0d3c17f8389074a00fc0b4813b03ce07941dd404580ce002c02f8cfe806f017c033800b205e33fa017c02900ce00bc0fe402980ce002c04c805f01aa00dc03b849901c21904022807908fe14e429e853f00fa0cb40f1818902ce04841c7836b07d600a44f580c9069e02042ce8c728103055ca9585a1010d01f613d84990016017c63b8ca919561184755814d0b2616941a78ae10662292203cc0d71905011601b8099008a545c88f83e5036d01160338099008a114a03bc0670132322c005902f18e500de04c8c8700ce002c04c8c7300ce3aac8178077006e14fc2d48079043a0d5a03cc0d50132330418c403780ce40bc04c8c8b0132019c06a804500ee0b1c03c814d0132035403e8331006e2b8203ec099058e42d203cc16701ae538c0c481e3065a042c07c845708f211fc2ce836b06da1884375909102ae12a425387230a2200542f28ae680ef02bc32080f080cf026403b80cf028a07dc04c807700f24ee429e8c73190601441fd84490216023410c860f00ce2b7a03cc1f7013201dc6488c73045214b40de8c8b00aa06ec0ab8adf069a3ec203bc07700be334c0008b9500f235440b18cff00ae14c403e8d6b045201540dd8157271e2c4a03ec05f225647d41ec8415085a100c6b0407980be00149dc81e119fd01de02c807d017201540ac807705fe001403c8b110712303c21b80351aa501de03e80b9010200bc21691f503f606bc03b86af0d4a11fc1eb80f307a9020603e805502b2055c05c807901024e3c58a407981c601e4025408180aa056400b800105fe2ad41c4803516c101f60fb809905fe08fc0008b7f226233f4004820f002e340203cc2ff00120f947a480e71d2500ae0058d0d1e36073c02f82ff1dee00ac5a18bc51e7200bc8178e011c1644c46f28371001d00ae0158079086e44c46f3407985fe00ac1c48f1b00f244c46f98df5187a4f140e1407986520bfc817838900f20cc459f81d115b901e68058dec80570bfc78d805f06023ce4017802b205e01e4040807d065a03ea040ce37014a07ca03ec07d1c72318c5ae8395045501f60e186af02fa0c6ca99836f00620ac203cd02f1c32388c710865501ae06cc0ab859c80ef0444355871121ca10b41c7836b063e18bc097407582b24a8494d86a907b239dc092406d81f239dc0cb83750baa04d42a58150807f0e3404b834f007d009e013816f091e170c1da806c804f009c8b483b52285) (ReplayFast.packedGroup 6 0x240878d45000e335c0058d03013232240d7902f086e00043528d7b002e4572006c00300350026001800719ae002c68180c10006001c66b800b1a060024aaa8d7a8013000c6a2818d0006003458b8005066a35bc0048b9922c61a8437d81bf071e005c24c800719ae002c681830126d6087400781570392129c7b280110a2200641a78a511af900360018b17000a0cd46b780091732458c350861d000e335c04482908013000c58b8005066a001c66b800b1a06063c0048c150732081c1b7932d1af900160018005000e335c6aa8029004a00340874025800600140038cd70016340c012902f1af500960018005004a2c5c0038cd70016340c0158d8101f2044430d86ab004e0064198815e804f000c002800719ae002c68180271aa900ae00180050052001c66b8d55005600346bf402b800603e437580051a8a009458b800719ae002c6818d55027a006415981a88053000c0028d45000600140038cd71aaa0be477b9510804b000c002801b800e335c005814d1a05002602783ec800b106c0048029000a002c9ba8003000a009400c801b005600b40e393988037006c006402d813a026c1218d428057000c087402981360be41c493de800b000c0038004804b000c003800500164dd404e8024804f0cec1434025a11205ac0ab82870652126401285ab1a9606cc6a6823d240e089c1fe85890a764962012c4fd0019002600483b8804314cc6a340098012001c02c800b26e9001600281388013000c8178024800f0084001812b004a0024001812b004a00740038d45044a009c0de8d7a804f000c0958025003a001c1128029182a009c5cc802b003201cc24683a30bda06c46be80ef162d00ae001812b004a00740038225021619a40d78d55005603ac58b402b800600a460a8421000604ac012801d1a8a001c1128d55004e005c0be8329053e0152014c0030256009400e80071a8a089404c80551912056c0ac8d7b162e041c21b8019006a35ba013c049000604ac010800106210086001812b004a007400380dd000a008404e8d3f1a9e2e442ff8d428043000433b401d80064de200dc3871e1d006600181d2802f000c068400d87ce01742cb40098006001468140038006003400b802b19f645d40fb4003805600140048d3f000601ea006c02b001a011c00c400d860200ac17f8009000613ec6a14003860200340158009000635241b7806f07263034845801d161d006602281f7002e006c00c93b9046605bc11c819b0011006e00b955503ed0026006802b0006352469f80091721006601381e0802f017c00b9131007200640158d468033006c00c802b1721006e024801b24a200da00dc00300350066015800900063522004c0290a820dd400c80330012105401d802d004201b401e842d006231ca01ec1371a0100ee1ba90c11cb6024c071402183ee00241ba8019005a0624301802122e6151458a40378056350a018c00300160144a0691a919250026004801900563202004c02900620f54801851f00da0022018c37507b20c2401880290d4a070c0f5802b1a9900c6014837507b20c2435281c323ea35dc16f93c91b2d00a601883e5005100b601b802d085a14c46a14037990e10ac224402986ea00dc18286a10d561a9435186bf005214e491140298032323c014803f216e181c6c9403786ea0cbc19680370bb600ec6c38b1b007a030c0c9819723ce337201dc0370bb60cb4197837523da00ec0618193032e01041a880431632336400590c91a09010e00180430b8e1352020c3750bb600ec0618197032647b400c80210082010e2da81450016479c57d40418b8e00260158009028900ee8f684150032000c17f870b0dfe39940e680210076052c2e38376807700ec8f64037865a006401b870b0dfe399401e91ed082a07340109339007700ec06d403d8e1639943838019191e00fc3038d9303ba352a01bc0371cca00f4018403f882a10b40e68d74807b0cb41948375003247b420a81cd0042072c01d895f04020064015810b0cd24db40a2803d001100ee01d8c91190e14a42158c928077400c2168342806f0cb400c92610a3e0f541e983eb006e00ec015821b007b400c640403b882a4ce410a8020806f147c1e983eb07aa1054647842d042a35d2018c02b1a9500b6217803a805336548018c8e804335c42168c8a803300840158cfb0056000c6a48029003200ac24e8375005200ac6a394e91a8500a600c853f005606940fb8d4322e60f8200cc02b0032353a010c02b003200a40058021005a33840358cd4805b00641af40298016000c2a9402186e2008486081af01a6189c95b81368043147c03240198006006400dc02b1a91006601583750b5a0334019800903ee333c67d8197235a46a45878d4b07ca0c3a004c375001633ec004821b0312351c3019173161d000e001800c802f00ac6a040038056000a004c66501e1000e00b8009199e44c469f803d19f6000c28f821b092600dc8488d4303fe012a00bc009007a33ec66782ff0032350c00b8f39005a0e6c01840178012333c01e8cfb2262005c69f4019a26234fc004803d19f6333c1c980178122078c58791731a8d002601580091a96000c07191311a7e353c00c8d4300d2005c1c98c811722024400d8b0e8033006401580031a9e00a46a3800901c60444010864118190086386821704c6))) (q (ReplayFast.packedGroup 3 0x5e0098009001e001c0068019000200145878533205e2c640d78111040a1abc37d83d926d6087474d8157015a12a4151859108222a44aa88e7b1595004e0048007001a0064002902f0025003e00180090016001c006801900020014087801b002e003a00dc00301fd005e009832f205e2bea007c3db0409001e00380590006000400785330022043c01781c88023002c67d400f801600740b69173001a006400080050246003c1f7809d02ce351a007d45f000100360068437001d0036008800d0002001404e8d4309222e42008c2fb00123bdc007c677000100360018f650391002600380588003000c0068b17000a) (q (ReplayFast.packedGroup 2 0xcbc9b5821d02ae00441ec80ab017e029c00a85990c364bd435481131a150046004800b000600040088533001a00640038afb000a0cbc10240038012003c0448003001240bc00680190026000400280170a3e07240108493047a008c10640178026001410283d9002e004c004800f043a02ac05f801f0029) (ReplayFast.packedGroup 0 0x50002003400c80070012002c007800315f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37773 : (runProg 6 (evenMask 217) (s37773,get4 s37773 0) p37773).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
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
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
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
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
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
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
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
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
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
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [63] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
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
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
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
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h55 h66 h67 h74 h75 h85 h89 h104 h114 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have u40 := (R u104 Z2030 104)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u104 Z2474 104) 112)
  have u110 := (R u112 (R u104 Z2478 104) 112)
  have u108 := (R u112 (R u104 Z2481 104) 112)
  have u128 := (R u112 (R u104 Z2484 104) 112)
  have u80 := (R u112 (R u104 Z2485 104) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37773 := ⟨⟨⟨⟨⟨⟨(R u65 Z29 65),Z4250,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1307,Z5376,Z1307,Z1307⟩,⟨(R u48 Z2243 48),Z7097,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R (R Z3261 u111 111) u119 119) u128 128),Z7775,(R (R (R Z3261 u111 111) u119 119) u128 128),(R (R (R Z3261 u111 111) u119 119) u128 128)⟩⟩,⟨⟨(R Z377 u40 40),Z4466,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u32 Z1520 32),(R (R Z6123 u21 21) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u113 Z2516 113),(R (R (R Z7423 u21 21) u85 85) u89 89),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3569⟩,⟨⟨(R Z697 u10 10),Z4674,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1712,Z6809,Z1712,Z1712⟩,⟨(R u55 Z2795 55),(R (R Z7570 u21 21) u85 85),(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z3794⟩,⟨⟨Z1030,Z5076,Z1030,Z1030⟩,⟨Z1956,(R Z6960 u89 89),Z1956,Z1956⟩,⟨Z3035,(R (R Z7671 u21 21) u85 85),Z3035,Z3035⟩,Z4036⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4302,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1360,Z5413,Z1360,Z1360⟩,⟨Z2313,(R Z7118 u89 89),Z2313,Z2313⟩,⟨Z3359,Z7816,Z3359,Z3359⟩⟩,⟨⟨(R u74 Z498 74),Z4522,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1558 96),(R (R Z6459 u21 21) u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2648,(R Z7441 u89 89),Z2648,Z2648⟩,Z3633⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4726,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1813 u67 67),(R Z6829 u89 89),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u49 Z2895 49),Z7590,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3842⟩,⟨⟨Z1138,Z5158,Z1138,Z1138⟩,⟨(R u104 Z2010 104),(R (R Z6980 u21 21) u85 85),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3093,(R Z7692 u89 89),Z3093,Z3093⟩,Z4098⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4366,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1413,Z5685,Z1413,Z1413⟩,⟨(R u48 Z2351 48),Z7139,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3432⟩,⟨⟨(R (R Z586 u10 10) u11 11),Z4574,(R (R Z586 u10 10) u11 11),(R (R Z586 u10 10) u11 11)⟩,⟨(R u96 Z1599 96),Z6726,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2681,Z7486,Z2681,Z2681⟩,Z3668⟩,⟨⟨Z936,Z4861,Z936,Z936⟩,⟨(R u104 Z1850 104),Z6850,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2946,(R (R (R Z7634 u21 21) u85 85) u89 89),Z2946,Z2946⟩,Z3873⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z5198,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u9 Z2087 9),Z7006,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨Z3134,(R Z7713 u89 89),Z3134,Z3134⟩,Z4156⟩⟩,⟨⟨⟨Z320,Z4408,Z320,Z320⟩,⟨(R u96 Z1451 96),Z5833,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2411 48),Z7171,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3489⟩,⟨⟨Z647,Z4626,Z647,Z647⟩,⟨(R u32 Z1636 32),Z6783,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R Z2755 u50 50),(R (R Z7511 u21 21) u85 85),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3737⟩,⟨⟨Z999,Z4934,Z999,Z999⟩,⟨Z1918,(R (R Z6889 u21 21) u85 85),Z1918,Z1918⟩,⟨(R Z2997 u114 114),(R (R Z7652 u21 21) u85 85),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z3982⟩,⟨⟨(R u96 Z1236 96),Z5299,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2170,Z7072,Z2170,Z2170⟩,⟨Z3181,Z7738,Z3181,Z3181⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨Z158,Z4262,Z158,Z158⟩,⟨Z1316,Z5391,Z1316,Z1316⟩,⟨(R u48 Z2253 48),Z7105,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7785,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z382,Z4482,Z382,Z382⟩,⟨(R u32 Z1530 32),(R Z6305 u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R (R u113 Z2521 113) u114 114),(R (R Z7427 u21 21) u85 85),(R (R u113 Z2521 113) u114 114),(R (R u113 Z2521 113) u114 114)⟩,Z3589⟩,⟨⟨(R u74 Z714 74),Z4686,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6813,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u55 Z2807 55),(R (R Z7575 u21 21) u85 85),(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z3813⟩,⟨⟨Z1037,Z5087,Z1037,Z1037⟩,⟨(R u104 Z1966 104),Z6966,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z3048,(R (R Z7676 u21 21) u85 85),Z3048,Z3048⟩,Z4050⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4318,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1375,Z5446,Z1375,Z1375⟩,⟨Z2319,(R Z7122 u89 89),Z2319,Z2319⟩,⟨Z3380,Z7826,Z3380,Z3380⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4538,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1570,(R (R Z6481 u21 21) u85 85),Z1570,Z1570⟩,⟨(R (R Z2652 u50 50) u51 51),Z7450,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3642⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4744,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1818,(R Z6833 u89 89),Z1818,Z1818⟩,⟨(R u49 Z2904 49),Z7598,(R u49 Z2904 49),(R u49 Z2904 49)⟩,Z3855⟩,⟨⟨(R Z1142 u85 85),Z5168,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u112 (R u104 Z2061 104) 112),(R Z6985 u89 89),(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨(R (R Z3103 u108 108) u128 128),(R Z7697 u89 89),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩,Z4114⟩⟩,⟨⟨⟨Z287,Z4382,Z287,Z287⟩,⟨(R u32 Z1420 32),Z5714,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2361 48),Z7146,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3451⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z4584,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u96 Z1603 96),Z6735,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u55 (R u49 Z2692 49) 55),(R Z7490 u89 89),(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,Z3675⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4881,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u104 Z1857 104),Z6860,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2962,(R (R (R Z7638 u21 21) u85 85) u89 89),Z2962,Z2962⟩,Z3877⟩,⟨⟨(R u32 Z1206 32),Z5206,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u9 Z2099 9),Z7016,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z3141,(R Z7718 u89 89),Z3141,Z3141⟩,Z4164⟩⟩,⟨⟨⟨Z328,Z4418,Z328,Z328⟩,⟨(R u96 Z1458 96),Z5862,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2460 48),Z7401,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3496⟩,⟨⟨Z654,Z4638,Z654,Z654⟩,⟨(R u32 Z1642 32),Z6793,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2774,(R Z7521 u89 89),Z2774,Z2774⟩,Z3760⟩,⟨⟨Z1016,Z4950,Z1016,Z1016⟩,⟨Z1923,Z6895,Z1923,Z1923⟩,⟨Z3006,(R (R Z7657 u21 21) u85 85),Z3006,Z3006⟩,Z3996⟩,⟨⟨(R u96 Z1244 96),Z5312,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2183 u108 108) u110 110),Z7076,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3191,Z7748,Z3191,Z3191⟩,Z4216⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4278,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u74 Z1347 74),Z5397,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2260 48),(R (R Z7109 u21 21) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3333,Z7797,Z3333,Z3333⟩⟩,⟨⟨(R u104 Z392 104),Z4494,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u32 Z1534 32),(R (R Z6353 u21 21) u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u113 Z2615 113),(R (R Z7432 u21 21) u85 85),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3614⟩,⟨⟨Z748,Z4698,Z748,Z748⟩,⟨(R (R Z1763 u66 66) u114 114),(R (R Z6819 u21 21) u85 85),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨Z2840,(R Z7579 u89 89),Z2840,Z2840⟩,Z3823⟩,⟨⟨Z1041,Z5108,Z1041,Z1041⟩,⟨Z1988,(R (R (R Z6971 u21 21) u85 85) u89 89),Z1988,Z1988⟩,⟨Z3052,(R (R Z7681 u21 21) u85 85),Z3052,Z3052⟩,Z4066⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4334,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u75 Z1394 75),Z5547,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2341,Z7129,Z2341,Z2341⟩,⟨Z3388,Z7835,Z3388,Z3388⟩⟩,⟨⟨(R u75 Z545 75),Z4550,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1575 32),Z6717,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2671,Z7455,Z2671,Z2671⟩,Z3651⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4764,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1828,(R Z6838 u89 89),Z1828,Z1828⟩,⟨(R u49 Z2911 49),Z7607,(R u49 Z2911 49),(R u49 Z2911 49)⟩,Z3861⟩,⟨⟨(R Z1146 u85 85),Z5176,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u112 (R u104 Z2070 104) 112),(R Z6990 u89 89),(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨Z3115,(R Z7704 u89 89),Z3115,Z3115⟩,Z4130⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4392,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1430 32),Z5764,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2402 48),Z7155,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3458⟩,⟨⟨Z622,Z4598,Z622,Z622⟩,⟨(R u96 Z1607 96),Z6739,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2713 113),(R (R Z7502 u21 21) u85 85),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3710⟩,⟨⟨(R Z985 u67 67),Z4904,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨Z1871,Z6867,Z1871,Z1871⟩,⟨(R Z2971 u50 50),(R (R Z7643 u21 21) u85 85),(R Z2971 u50 50),(R Z2971 u50 50)⟩,Z3881⟩,⟨⟨(R u32 Z1215 32),Z5273,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2131 u73 73),Z7028,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3153,(R Z7724 u89 89),Z3153,Z3153⟩,Z4178⟩⟩,⟨⟨⟨Z346,Z4434,Z346,Z346⟩,⟨(R Z1490 u21 21),Z5959,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 (R Z2471 u40 40) 48),Z7410,(R u48 (R Z2471 u40 40) 48),(R u48 (R Z2471 u40 40) 48)⟩,Z3505⟩,⟨⟨(R Z665 u73 73),Z4650,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1648 96),Z6797,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2781 u114 114),Z7533,(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3764⟩,⟨⟨Z1021,Z5060,Z1021,Z1021⟩,⟨Z1931,(R (R Z6934 u21 21) u85 85),Z1931,Z1931⟩,⟨(R Z3021 u51 51),(R (R Z7661 u21 21) u85 85),(R Z3021 u51 51),(R Z3021 u51 51)⟩,Z4010⟩,⟨⟨Z1255,Z5338,Z1255,Z1255⟩,⟨(R Z2211 u11 11),(R (R Z7083 u21 21) u85 85),(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨(R (R Z3208 u110 110) u128 128),Z7766,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩,Z4226⟩⟩⟩,⟨⟨⟨⟨Z187,Z4290,Z187,Z187⟩,⟨Z1351,Z5404,Z1351,Z1351⟩,⟨Z2303,(R (R Z7113 u21 21) u85 85),Z2303,Z2303⟩,⟨Z3341,Z7807,Z3341,Z3341⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z4506,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u96 Z1548 96),Z6425,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2628,(R Z7436 u89 89),Z2628,Z2628⟩,Z3618⟩,⟨⟨Z764,Z4714,Z764,Z764⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R Z6823 u21 21) u85 85),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u104 Z2882 104),(R Z7585 u89 89),(R u104 Z2882 104),(R u104 Z2882 104)⟩,Z3829⟩,⟨⟨(R Z1119 u21 21),Z5131,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u55 Z1993 55),(R (R Z6975 u21 21) u85 85),(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z3078,(R Z7688 u89 89),Z3078,Z3078⟩,Z4080⟩⟩,⟨⟨⟨Z263,Z4350,Z263,Z263⟩,⟨Z1404,Z5571,Z1404,Z1404⟩,⟨(R (R Z2345 u110 110) u111 111),Z7134,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3394,Z7842,Z3394,Z3394⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4560,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1579 32),Z6721,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2676 u114 114),Z7467,(R Z2676 u114 114),(R Z2676 u114 114)⟩,Z3660⟩,⟨⟨(R Z931 u114 114),Z4795,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R Z1843 u40 40),Z6842,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2927 113),Z7621,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3866⟩,⟨⟨Z1191,Z5188,Z1191,Z1191⟩,⟨(R u112 (R u104 Z2076 104) 112),Z6999,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨Z3130,(R Z7709 u89 89),Z3130,Z3130⟩,Z4142⟩⟩,⟨⟨⟨Z300,Z4400,Z300,Z300⟩,⟨(R u96 Z1444 96),Z5784,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2407 48),Z7161,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3464⟩,⟨⟨(R u9 Z631 9),Z4614,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u32 Z1628 32),Z6745,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2748,(R (R Z7506 u21 21) u85 85),Z2748,Z2748⟩,Z3716⟩,⟨⟨Z992,Z4919,Z992,Z992⟩,⟨(R (R Z1894 u5 5) u33 33),Z6873,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2991,(R (R Z7647 u21 21) u85 85),Z2991,Z2991⟩,Z3885⟩,⟨⟨(R u32 Z1221 32),Z5290,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2136,Z7068,Z2136,Z2136⟩,⟨Z3157,(R Z7732 u89 89),Z3157,Z3157⟩,Z4190⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4450,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R (R Z1514 u85 85) u89 89),Z6005,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u113 Z2512 113),Z7414,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3527⟩,⟨⟨(R Z670 u73 73),Z4662,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6804,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2786 u114 114),Z7555,(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3771⟩,⟨⟨Z1025,Z5069,Z1025,Z1025⟩,⟨(R Z1950 u40 40),Z6953,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z3031,(R (R Z7666 u21 21) u85 85),Z3031,Z3031⟩,Z4022⟩,⟨⟨(R u9 Z1266 9),Z5359,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R u75 Z2230 75),Z7093,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3234,Z7770,Z3234,Z3234⟩,Z4238⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4254,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1309,Z5378,Z1309,Z1309⟩,⟨(R u48 Z2247 48),Z7098,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R (R Z3262 u111 111) u119 119) u128 128),Z7780,(R (R (R Z3262 u111 111) u119 119) u128 128),(R (R (R Z3262 u111 111) u119 119) u128 128)⟩⟩,⟨⟨(R Z378 u40 40),Z4470,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u32 Z1521 32),(R Z6127 u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u113 Z2517 113),(R (R Z7424 u21 21) u85 85),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3572⟩,⟨⟨(R u74 Z702 74),Z4678,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1723,Z6810,Z1723,Z1723⟩,⟨(R u55 Z2796 55),(R (R Z7571 u21 21) u85 85),(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z3799⟩,⟨⟨Z1031,Z5080,Z1031,Z1031⟩,⟨Z1960,Z6963,Z1960,Z1960⟩,⟨Z3044,(R (R Z7672 u21 21) u85 85),Z3044,Z3044⟩,Z4038⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4306,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1362,Z5417,Z1362,Z1362⟩,⟨Z2314,(R Z7119 u89 89),Z2314,Z2314⟩,⟨Z3372,Z7817,Z3372,Z3372⟩⟩,⟨⟨(R u74 Z501 74),Z4526,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1559 96),(R (R Z6461 u21 21) u85 85),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7442 u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3635⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4730,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1814 u67 67),(R Z6830 u89 89),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u49 Z2898 49),Z7591,(R u49 Z2898 49),(R u49 Z2898 49)⟩,Z3847⟩,⟨⟨Z1139,Z5163,Z1139,Z1139⟩,⟨Z2016,(R (R Z6981 u21 21) u85 85),Z2016,Z2016⟩,⟨(R (R Z3099 u108 108) u128 128),(R Z7694 u89 89),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩,Z4102⟩⟩,⟨⟨⟨Z275,Z4370,Z275,Z275⟩,⟨(R u32 Z1414 32),Z5689,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2352 48),Z7143,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3434⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4576,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1600 96),Z6728,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u55 (R u49 Z2682 49) 55),Z7487,(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩,Z3670⟩,⟨⟨Z941,Z4863,Z941,Z941⟩,⟨(R u104 Z1851 104),Z6855,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2950,(R (R (R Z7635 u21 21) u85 85) u89 89),Z2950,Z2950⟩,Z3874⟩,⟨⟨(R (R Z1200 u85 85) u119 119),Z5200,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u9 Z2090 9),Z7007,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z3135,(R Z7715 u89 89),Z3135,Z3135⟩,Z4158⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4410,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1452 96),Z5841,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2456 48),Z7172,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3491⟩,⟨⟨Z648,Z4630,Z648,Z648⟩,⟨(R u32 Z1638 32),Z6784,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R Z2757 u50 50),(R Z7513 u89 89),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3756⟩,⟨⟨Z1001,Z4935,Z1001,Z1001⟩,⟨Z1919,(R Z6890 u89 89),Z1919,Z1919⟩,⟨(R Z2998 u114 114),(R (R Z7653 u21 21) u85 85),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z3986⟩,⟨⟨(R u96 Z1238 96),Z5301,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u74 Z2171 74),Z7073,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3182,Z7739,Z3182,Z3182⟩,Z4210⟩⟩⟩,⟨⟨⟨⟨Z159,Z4266,Z159,Z159⟩,⟨(R Z1328 u10 10),Z5393,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u48 Z2254 48),Z7106,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7786,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u104 Z383 104),Z4484,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u32 Z1531 32),(R Z6307 u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u113 Z2603 113),(R (R Z7428 u21 21) u85 85),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3591⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4690,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R Z1759 u114 114),Z6815,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u55 (R Z2808 u51 51) 55),(R (R Z7576 u21 21) u85 85),(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩,Z3816⟩,⟨⟨Z1038,Z5091,Z1038,Z1038⟩,⟨Z1969,Z6968,Z1969,Z1969⟩,⟨Z3049,(R (R Z7677 u21 21) u85 85),Z3049,Z3049⟩,Z4054⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4322,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1378,Z5464,Z1378,Z1378⟩,⟨Z2338,(R Z7125 u89 89),Z2338,Z2338⟩,⟨Z3382,Z7830,Z3382,Z3382⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4540,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1572,(R (R Z6485 u21 21) u85 85),Z1572,Z1572⟩,⟨Z2659,Z7451,Z2659,Z2659⟩,Z3644⟩,⟨⟨Z883,Z4758,Z883,Z883⟩,⟨Z1820,(R Z6834 u89 89),Z1820,Z1820⟩,⟨(R u49 Z2907 49),Z7599,(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z3858⟩,⟨⟨(R Z1143 u85 85),Z5170,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u112 (R u104 Z2064 104) 112),(R Z6986 u89 89),(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R (R Z3104 u108 108) u128 128),(R Z7699 u89 89),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩,Z4118⟩⟩,⟨⟨⟨Z289,Z4384,Z289,Z289⟩,⟨(R u32 Z1424 32),Z5751,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2362 48),Z7147,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3452⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4586,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u96 Z1604 96),(R (R Z6736 u21 21) u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u55 (R u49 Z2693 49) 55),Z7491,(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩,Z3703⟩,⟨⟨Z967,Z4885,Z967,Z967⟩,⟨Z1860,Z6861,Z1860,Z1860⟩,⟨Z2965,(R (R (R Z7640 u21 21) u85 85) u89 89),Z2965,Z2965⟩,Z3878⟩,⟨⟨(R u32 Z1209 32),Z5250,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u9 Z2102 9),Z7017,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z3145,(R Z7720 u89 89),Z3145,Z3145⟩,Z4166⟩⟩,⟨⟨⟨Z334,Z4422,Z334,Z334⟩,⟨Z1463,Z5871,Z1463,Z1463⟩,⟨(R u48 Z2461 48),Z7402,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3498⟩,⟨⟨Z658,Z4642,Z658,Z658⟩,⟨(R u96 Z1643 96),(R (R Z6794 u21 21) u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2775,Z7525,Z2775,Z2775⟩,Z3761⟩,⟨⟨Z1017,Z5014,Z1017,Z1017⟩,⟨Z1924,Z6896,Z1924,Z1924⟩,⟨Z3009,(R (R Z7658 u21 21) u85 85),Z3009,Z3009⟩,Z3998⟩,⟨⟨(R u96 Z1245 96),Z5328,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2189,Z7079,Z2189,Z2189⟩,⟨Z3193,Z7757,Z3193,Z3193⟩,Z4218⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4282,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1348,Z5399,Z1348,Z1348⟩,⟨(R u48 Z2261 48),(R (R Z7110 u21 21) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3335,Z7798,Z3335,Z3335⟩⟩,⟨⟨(R u104 Z395 104),Z4498,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u32 Z1535 32),(R (R Z6355 u21 21) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u113 Z2616 113),(R (R Z7433 u21 21) u85 85),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3615⟩,⟨⟨(R Z749 u11 11),Z4702,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1765,(R (R Z6820 u21 21) u85 85),Z1765,Z1765⟩,⟨(R u55 Z2841 55),(R Z7580 u89 89),(R u55 Z2841 55),(R u55 Z2841 55)⟩,Z3824⟩,⟨⟨Z1095,Z5109,Z1095,Z1095⟩,⟨(R u55 Z1989 55),(R (R Z6972 u21 21) u85 85),(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨Z3054,(R (R Z7685 u21 21) u85 85),Z3054,Z3054⟩,Z4070⟩⟩,⟨⟨⟨Z247,Z4338,Z247,Z247⟩,⟨Z1395,Z5549,Z1395,Z1395⟩,⟨(R (R Z2342 u110 110) u111 111),Z7130,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3390,Z7836,Z3390,Z3390⟩⟩,⟨⟨(R u75 Z548 75),Z4554,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1576 32),Z6718,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2672,Z7458,Z2672,Z2672⟩,Z3654⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4768,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1833,Z6839,Z1833,Z1833⟩,⟨(R u49 Z2913 49),Z7611,(R u49 Z2913 49),(R u49 Z2913 49)⟩,Z3862⟩,⟨⟨Z1148,Z5177,Z1148,Z1148⟩,⟨(R u112 (R u104 Z2071 104) 112),(R Z6991 u89 89),(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨Z3117,(R Z7705 u89 89),Z3117,Z3117⟩,Z4134⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4394,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1431 32),Z5766,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2403 48),Z7157,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3460⟩,⟨⟨(R u9 Z625 9),Z4602,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1608 96),Z6740,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2724 113),(R (R Z7503 u21 21) u85 85),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3712⟩,⟨⟨(R Z986 u67 67),Z4910,(R Z986 u67 67),(R Z986 u67 67)⟩,⟨Z1873,Z6869,Z1873,Z1873⟩,⟨Z2984,(R (R Z7644 u21 21) u85 85),Z2984,Z2984⟩,Z3882⟩,⟨⟨(R u32 Z1216 32),Z5275,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2133 u73 73),Z7029,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3154,(R Z7725 u89 89),Z3154,Z3154⟩,Z4182⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4438,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1502,Z5973,Z1502,Z1502⟩,⟨(R u49 Z2499 49),(R (R Z7411 u21 21) u85 85),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3506⟩,⟨⟨(R Z666 u73 73),Z4654,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1649 96),Z6798,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2782 u114 114),Z7541,(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3765⟩,⟨⟨Z1022,Z5061,Z1022,Z1022⟩,⟨Z1934,Z6937,Z1934,Z1934⟩,⟨(R Z3023 u51 51),(R (R Z7662 u21 21) u85 85),(R Z3023 u51 51),(R Z3023 u51 51)⟩,Z4014⟩,⟨⟨(R u9 Z1257 9),Z5339,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R Z2212 u11 11),(R Z7084 u89 89),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R (R Z3210 u110 110) u128 128),Z7767,(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩,Z4228⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4294,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u74 Z1352 74),Z5405,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2304,(R (R Z7115 u21 21) u85 85),Z2304,Z2304⟩,⟨Z3351,Z7809,Z3351,Z3351⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4510,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1549 96),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2645,(R Z7437 u89 89),Z2645,Z2645⟩,Z3619⟩,⟨⟨(R u75 Z767 75),Z4716,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6826 u21 21) u85 85),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u104 Z2885 104),(R Z7586 u89 89),(R u104 Z2885 104),(R u104 Z2885 104)⟩,Z3830⟩,⟨⟨Z1133,Z5134,Z1133,Z1133⟩,⟨(R u55 Z1996 55),(R (R Z6976 u21 21) u85 85),(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z3080,(R Z7689 u89 89),Z3080,Z3080⟩,Z4082⟩⟩,⟨⟨⟨Z267,Z4354,Z267,Z267⟩,⟨(R u75 Z1405 75),Z5575,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R Z2347 u111 111),Z7135,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3395,Z7852,Z3395,Z3395⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4562,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1580 32),Z6722,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2677 u114 114),Z7471,(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z3661⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4824,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R u104 Z1845 104),Z6843,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2930 113),Z7630,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3868⟩,⟨⟨(R Z1195 u85 85),Z5189,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u104 Z2079 104),Z7002,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z3131,(R Z7710 u89 89),Z3131,Z3131⟩,Z4150⟩⟩,⟨⟨⟨Z308,Z4402,Z308,Z308⟩,⟨(R u96 Z1445 96),Z5787,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2408 48),Z7162,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3465⟩,⟨⟨Z634,Z4616,Z634,Z634⟩,⟨(R u32 Z1631 32),Z6746,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2749,(R (R Z7507 u21 21) u85 85),Z2749,Z2749⟩,Z3719⟩,⟨⟨Z993,Z4924,Z993,Z993⟩,⟨(R (R Z1896 u5 5) u33 33),Z6882,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R Z2993 u114 114),(R (R Z7649 u21 21) u85 85),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z3886⟩,⟨⟨(R u96 Z1229 96),Z5292,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2144,Z7069,Z2144,Z2144⟩,⟨Z3158,Z7733,Z3158,Z3158⟩,Z4194⟩⟩,⟨⟨⟨(R Z352 u67 67),Z4454,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z6053 u21 21) u85 85),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u113 Z2513 113),Z7416,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3559⟩,⟨⟨Z671,Z4666,Z671,Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6806 u21 21) u85 85),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u55 Z2789 55),(R (R (R Z7567 u21 21) u85 85) u89 89),(R u55 Z2789 55),(R u55 Z2789 55)⟩,Z3773⟩,⟨⟨Z1027,Z5070,Z1027,Z1027⟩,⟨(R u104 Z1951 104),Z6954,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3032,(R (R Z7667 u21 21) u85 85),Z3032,Z3032⟩,Z4026⟩,⟨⟨Z1267,Z5361,Z1267,Z1267⟩,⟨(R u75 Z2231 75),Z7094,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3250,Z7771,Z3250,Z3250⟩,Z4242⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z4258,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨Z1312,Z5380,Z1312,Z1312⟩,⟨(R u48 Z2248 48),Z7099,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7781,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z379 u40 40),Z4474,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u32 Z1522 32),Z6159,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u113 Z2519 113),(R (R Z7425 u21 21) u85 85),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3575⟩,⟨⟨(R u74 Z703 74),Z4680,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6811,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u55 Z2797 55),(R (R Z7572 u21 21) u85 85),(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z3800⟩,⟨⟨Z1035,Z5081,Z1035,Z1035⟩,⟨(R u104 Z1962 104),Z6964,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z3046,(R (R Z7673 u21 21) u85 85),Z3046,Z3046⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4310,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1369,Z5422,Z1369,Z1369⟩,⟨Z2315,(R Z7120 u89 89),Z2315,Z2315⟩,⟨Z3375,Z7818,Z3375,Z3375⟩⟩,⟨⟨(R u74 Z504 74),Z4530,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1560 96),(R (R Z6465 u21 21) u85 85),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7443 u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3639⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4732,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1815 u67 67),(R Z6831 u89 89),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u49 Z2901 49),Z7595,(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z3852⟩,⟨⟨Z1140,Z5165,Z1140,Z1140⟩,⟨(R (R Z2029 u111 111) u119 119),(R Z6982 u89 89),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨(R Z3100 u128 128),(R Z7695 u89 89),(R Z3100 u128 128),(R Z3100 u128 128)⟩,Z4106⟩⟩,⟨⟨⟨Z281,Z4374,Z281,Z281⟩,⟨(R u32 Z1418 32),Z5691,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2359 48),Z7144,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3436⟩,⟨⟨(R Z590 u11 11),Z4578,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1601 96),Z6733,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u49 Z2686 49),Z7488,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3671⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4864,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1854,Z6857,Z1854,Z1854⟩,⟨Z2958,(R (R (R Z7636 u21 21) u85 85) u89 89),Z2958,Z2958⟩,Z3875⟩,⟨⟨Z1201,Z5202,Z1201,Z1201⟩,⟨(R u9 Z2093 9),Z7008,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z3137,(R Z7716 u89 89),Z3137,Z3137⟩,Z4160⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4414,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1456 96),Z5848,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2457 48),(R (R Z7399 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3493⟩,⟨⟨Z652,Z4634,Z652,Z652⟩,⟨(R u32 Z1639 32),Z6787,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R Z2759 u50 50),(R Z7516 u89 89),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3758⟩,⟨⟨Z1005,Z4945,Z1005,Z1005⟩,⟨Z1920,Z6892,Z1920,Z1920⟩,⟨Z2999,(R (R Z7654 u21 21) u85 85),Z2999,Z2999⟩,Z3990⟩,⟨⟨(R u96 Z1241 96),Z5302,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u74 Z2172 74),Z7074,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3184,Z7740,Z3184,Z3184⟩,Z4212⟩⟩⟩,⟨⟨⟨⟨Z160,Z4270,Z160,Z160⟩,⟨(R Z1330 u10 10),Z5395,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2255 48),(R (R (R Z7107 u21 21) u85 85) u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3326,Z7790,Z3326,Z3326⟩⟩,⟨⟨(R u104 Z386 104),Z4486,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u32 Z1532 32),Z6315,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u113 Z2604 113),(R (R Z7429 u21 21) u85 85),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3595⟩,⟨⟨Z724,Z4694,Z724,Z724⟩,⟨(R (R Z1761 u66 66) u114 114),Z6816,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u55 (R Z2810 u51 51) 55),(R (R Z7577 u21 21) u85 85),(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩,Z3820⟩,⟨⟨Z1039,Z5100,Z1039,Z1039⟩,⟨(R Z1975 u110 110),Z6969,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3050,(R (R Z7679 u21 21) u85 85),Z3050,Z3050⟩,Z4058⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4326,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1383 u11 11),Z5473,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2339,(R Z7126 u89 89),Z2339,Z2339⟩,⟨Z3384,Z7831,Z3384,Z3384⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4542,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1573 32),(R (R Z6489 u21 21) u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2662,Z7452,Z2662,Z2662⟩,Z3645⟩,⟨⟨Z894,Z4760,Z894,Z894⟩,⟨Z1821,(R Z6836 u89 89),Z1821,Z1821⟩,⟨(R u49 Z2908 49),Z7603,(R u49 Z2908 49),(R u49 Z2908 49)⟩,Z3859⟩,⟨⟨(R Z1144 u85 85),Z5172,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u112 (R u104 Z2065 104) 112),(R Z6987 u89 89),(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨Z3105,(R Z7702 u89 89),Z3105,Z3105⟩,Z4122⟩⟩,⟨⟨⟨Z293,Z4386,Z293,Z293⟩,⟨(R u32 Z1425 32),Z5757,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2363 48),Z7150,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3455⟩,⟨⟨Z618,Z4590,Z618,Z618⟩,⟨(R u96 Z1605 96),(R Z6737 u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u49 Z2698 49),Z7496,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3704⟩,⟨⟨Z971,Z4887,Z971,Z971⟩,⟨(R u104 Z1863 104),Z6862,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2968 u50 50),(R (R (R Z7641 u21 21) u85 85) u89 89),(R Z2968 u50 50),(R Z2968 u50 50)⟩,Z3879⟩,⟨⟨(R u32 Z1210 32),Z5256,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2104 u33 33),Z7022,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z3147,(R Z7721 u89 89),Z3147,Z3147⟩,Z4170⟩⟩,⟨⟨⟨Z335,Z4426,Z335,Z335⟩,⟨Z1485,Z5955,Z1485,Z1485⟩,⟨(R u48 Z2466 48),Z7404,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3500⟩,⟨⟨Z659,Z4644,Z659,Z659⟩,⟨(R u96 Z1644 96),(R Z6795 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2776,Z7526,Z2776,Z2776⟩,Z3762⟩,⟨⟨Z1018,Z5019,Z1018,Z1018⟩,⟨Z1929,Z6899,Z1929,Z1929⟩,⟨Z3018,(R (R Z7659 u21 21) u85 85),Z3018,Z3018⟩,Z4002⟩,⟨⟨(R u96 Z1247 96),Z5330,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2191,Z7081,Z2191,Z2191⟩,⟨(R (R Z3205 u110 110) u128 128),Z7758,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩,Z4220⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4284,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u74 Z1349 74),Z5401,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2295,(R (R Z7111 u21 21) u85 85),Z2295,Z2295⟩,⟨Z3337,Z7803,Z3337,Z3337⟩⟩,⟨⟨(R u104 Z398 104),Z4500,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u96 Z1546 96),Z6373,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u113 Z2617 113),(R Z7434 u89 89),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3616⟩,⟨⟨(R u75 Z761 75),Z4706,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1770,(R (R Z6821 u21 21) u85 85),Z1770,Z1770⟩,⟨(R Z2866 u40 40),(R Z7581 u89 89),(R Z2866 u40 40),(R Z2866 u40 40)⟩,Z3826⟩,⟨⟨Z1112,Z5113,Z1112,Z1112⟩,⟨Z1990,(R (R Z6973 u21 21) u85 85),Z1990,Z1990⟩,⟨Z3075,(R (R Z7686 u21 21) u85 85),Z3075,Z3075⟩,Z4074⟩⟩,⟨⟨⟨Z261,Z4342,Z261,Z261⟩,⟨(R u75 Z1396 75),Z5564,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R (R Z2343 u110 110) u111 111),Z7131,(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3392,Z7840,Z3392,Z3392⟩⟩,⟨⟨(R u75 Z557 75),Z4556,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1577 32),(R (R Z6719 u21 21) u85 85),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2674,Z7459,Z2674,Z2674⟩,Z3656⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4789,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1834,Z6840,Z1834,Z1834⟩,⟨(R u113 Z2921 113),Z7612,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3863⟩,⟨⟨(R u55 Z1167 55),Z5179,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u112 (R u104 Z2073 104) 112),Z6992,(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨Z3121,(R Z7706 u89 89),Z3121,Z3121⟩,Z4136⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4396,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1432 32),Z5772,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2405 48),Z7158,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3462⟩,⟨⟨Z628,Z4606,Z628,Z628⟩,⟨Z1624,Z6741,Z1624,Z1624⟩,⟨(R (R Z2731 u85 85) u119 119),(R (R Z7504 u21 21) u85 85),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,Z3713⟩,⟨⟨(R Z988 u67 67),Z4916,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨Z1874,Z6871,Z1874,Z1874⟩,⟨Z2985,(R (R Z7645 u21 21) u85 85),Z2985,Z2985⟩,Z3883⟩,⟨⟨(R u32 Z1218 32),Z5286,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2134 u73 73),Z7034,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3155,(R Z7730 u89 89),Z3155,Z3155⟩,Z4186⟩⟩,⟨⟨⟨(R Z348 u67 67),Z4442,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1508,Z5977,Z1508,Z1508⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R Z7412 u89 89),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,Z3510⟩,⟨⟨(R Z667 u73 73),Z4658,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1652 96),Z6800,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2783 u114 114),Z7549,(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3767⟩,⟨⟨Z1023,Z5066,Z1023,Z1023⟩,⟨Z1943,Z6945,Z1943,Z1943⟩,⟨(R Z3025 u51 51),(R (R Z7664 u21 21) u85 85),(R Z3025 u51 51),(R Z3025 u51 51)⟩,Z4018⟩,⟨⟨(R u9 Z1260 9),Z5353,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R Z2214 u11 11),Z7089,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3211,Z7768,Z3211,Z3211⟩,Z4230⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4298,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u74 Z1353 74),Z5406,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2309,(R (R Z7116 u21 21) u85 85),Z2309,Z2309⟩,⟨Z3352,Z7811,Z3352,Z3352⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z4514,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u96 Z1556 96),(R (R Z6453 u21 21) u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2646,(R Z7438 u89 89),Z2646,Z2646⟩,Z3620⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4718,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6827 u21 21) u85 85),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2888 u119 119) u128 128),(R Z7587 u89 89),(R (R Z2888 u119 119) u128 128),(R (R Z2888 u119 119) u128 128)⟩,Z3831⟩,⟨⟨Z1134,Z5146,Z1134,Z1134⟩,⟨(R u104 Z2004 104),(R (R Z6977 u21 21) u85 85),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3082,(R Z7690 u89 89),Z3082,Z3082⟩,Z4086⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4358,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u75 Z1406 75),Z5582,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u48 Z2349 48),Z7136,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3397⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4566,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1581 32),Z6724,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2678 u114 114),Z7472,(R Z2678 u114 114),(R Z2678 u114 114)⟩,Z3663⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4829,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z1847,Z6845,Z1847,Z1847⟩,⟨(R u113 Z2933 113),Z7632,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3869⟩,⟨⟨(R (R Z1196 u85 85) u119 119),Z5192,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z2083,Z7003,Z2083,Z2083⟩,⟨Z3132,(R Z7711 u89 89),Z3132,Z3132⟩,Z4152⟩⟩,⟨⟨⟨Z309,Z4404,Z309,Z309⟩,⟨(R u96 Z1446 96),Z5800,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2409 48),Z7166,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3467⟩,⟨⟨(R u9 Z637 9),Z4618,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1634 32),Z6747,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2750,(R (R Z7509 u21 21) u85 85),Z2750,Z2750⟩,Z3733⟩,⟨⟨Z995,Z4926,Z995,Z995⟩,⟨(R (R Z1897 u5 5) u33 33),Z6883,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R Z2994 u114 114),(R (R Z7650 u21 21) u85 85),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z3974⟩,⟨⟨(R u96 Z1232 96),Z5294,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2159 u10 10),(R (R Z7070 u21 21) u85 85),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3163,Z7734,Z3163,Z3163⟩,Z4198⟩⟩,⟨⟨⟨Z353,Z4458,Z353,Z353⟩,⟨(R (R Z1518 u85 85) u89 89),Z6115,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u113 Z2514 113),Z7421,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3563⟩,⟨⟨(R Z694 u10 10),Z4668,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6807 u89 89),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u55 Z2790 55),(R (R Z7568 u21 21) u85 85),(R u55 Z2790 55),(R u55 Z2790 55)⟩,Z3774⟩,⟨⟨Z1028,Z5071,Z1028,Z1028⟩,⟨(R u104 Z1953 104),Z6957,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z3033,(R (R Z7668 u21 21) u85 85),Z3033,Z3033⟩,Z4030⟩,⟨⟨(R u9 Z1270 9),Z5362,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨(R u75 Z2235 75),(R (R Z7095 u21 21) u85 85),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R (R (R Z3258 u111 111) u119 119) u128 128),Z7773,(R (R (R Z3258 u111 111) u119 119) u128 128),(R (R (R Z3258 u111 111) u119 119) u128 128)⟩,Z4246⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z4260,Z141,Z141⟩,⟨Z1314,Z5390,Z1314,Z1314⟩,⟨(R u48 Z2249 48),Z7101,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7782,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z380,Z4478,Z380,Z380⟩,⟨(R u32 Z1523 32),(R (R Z6301 u21 21) u85 85),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u113 Z2520 113),(R (R Z7426 u21 21) u85 85),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3578⟩,⟨⟨Z705,Z4682,Z705,Z705⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6812,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u55 Z2802 55),(R (R Z7573 u21 21) u85 85),(R u55 Z2802 55),(R u55 Z2802 55)⟩,Z3810⟩,⟨⟨Z1036,Z5086,Z1036,Z1036⟩,⟨(R u104 Z1963 104),Z6965,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3047,(R (R Z7675 u21 21) u85 85),Z3047,Z3047⟩,Z4046⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4314,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1371,Z5432,Z1371,Z1371⟩,⟨Z2318,(R Z7121 u89 89),Z2318,Z2318⟩,⟨Z3378,Z7821,Z3378,Z3378⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4534,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1561 96),(R (R Z6469 u21 21) u85 85),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7444,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3641⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4734,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1817 u67 67),(R Z6832 u89 89),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u49 Z2902 49),Z7597,(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z3854⟩,⟨⟨Z1141,Z5166,Z1141,Z1141⟩,⟨(R u112 (R u104 Z2058 104) 112),(R Z6983 u89 89),(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z7696 u89 89),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩,Z4110⟩⟩,⟨⟨⟨Z282,Z4378,Z282,Z282⟩,⟨(R u32 Z1419 32),Z5707,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2360 48),Z7145,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3437⟩,⟨⟨(R Z591 u10 10),Z4582,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1602 96),Z6734,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u49 Z2687 49),(R (R Z7489 u21 21) u85 85),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3672⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4880,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u104 Z1856 104),Z6858,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2959,(R (R (R Z7637 u21 21) u85 85) u89 89),Z2959,Z2959⟩,Z3876⟩,⟨⟨(R u32 Z1203 32),Z5204,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u9 Z2096 9),Z7014,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z3139,(R Z7717 u89 89),Z3139,Z3139⟩,Z4162⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4416,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1457 96),Z5858,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2459 48),(R Z7400 u89 89),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3495⟩,⟨⟨Z653,Z4636,Z653,Z653⟩,⟨(R u32 Z1640 32),Z6788,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2768,(R Z7520 u89 89),Z2768,Z2768⟩,Z3759⟩,⟨⟨Z1014,Z4948,Z1014,Z1014⟩,⟨Z1922,Z6894,Z1922,Z1922⟩,⟨Z3005,(R (R Z7655 u21 21) u85 85),Z3005,Z3005⟩,Z3994⟩,⟨⟨(R u96 Z1242 96),Z5308,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u74 Z2182 74),Z7075,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3189,Z7747,Z3189,Z3189⟩,Z4214⟩⟩⟩,⟨⟨⟨⟨Z161,Z4274,Z161,Z161⟩,⟨(R Z1333 u10 10),Z5396,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2259 48),(R (R Z7108 u21 21) u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3328,Z7794,Z3328,Z3328⟩⟩,⟨⟨(R u104 Z389 104),Z4490,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u32 Z1533 32),Z6349,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u113 Z2605 113),(R (R Z7431 u21 21) u85 85),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3613⟩,⟨⟨(R Z747 u11 11),Z4696,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R (R Z1762 u66 66) u114 114),(R (R (R Z6818 u21 21) u85 85) u89 89),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u55 (R Z2813 u51 51) 55),(R Z7578 u89 89),(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩,Z3821⟩,⟨⟨Z1040,Z5107,Z1040,Z1040⟩,⟨Z1977,Z6970,Z1977,Z1977⟩,⟨Z3051,(R (R Z7680 u21 21) u85 85),Z3051,Z3051⟩,Z4062⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4330,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1385 u11 11),Z5530,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2340,(R Z7127 u89 89),Z2340,Z2340⟩,⟨Z3385,Z7832,Z3385,Z3385⟩⟩,⟨⟨(R u75 Z544 75),Z4546,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1574 32),Z6713,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2663,Z7454,Z2663,Z2663⟩,Z3649⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4761,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1822,(R Z6837 u89 89),Z1822,Z1822⟩,⟨(R u49 Z2910 49),Z7606,(R u49 Z2910 49),(R u49 Z2910 49)⟩,Z3860⟩,⟨⟨(R Z1145 u85 85),Z5174,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u112 (R u104 Z2067 104) 112),(R Z6989 u89 89),(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,⟨Z3109,(R Z7703 u89 89),Z3109,Z3109⟩,Z4126⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4390,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1426 32),Z5759,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2364 48),Z7152,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3456⟩,⟨⟨Z621,Z4594,Z621,Z621⟩,⟨(R u96 Z1606 96),Z6738,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2712 113),(R (R (R Z7501 u21 21) u85 85) u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3708⟩,⟨⟨(R Z983 u67 67),Z4899,(R Z983 u67 67),(R Z983 u67 67)⟩,⟨(R Z1868 u108 108),Z6863,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2970 u50 50),(R (R (R Z7642 u21 21) u85 85) u89 89),(R Z2970 u50 50),(R Z2970 u50 50)⟩,Z3880⟩,⟨⟨(R u32 Z1212 32),Z5271,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2110,Z7025,Z2110,Z2110⟩,⟨Z3152,(R Z7722 u89 89),Z3152,Z3152⟩,Z4174⟩⟩,⟨⟨⟨Z336,Z4430,Z336,Z336⟩,⟨Z1489,Z5957,Z1489,Z1489⟩,⟨(R u48 Z2467 48),Z7409,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3501⟩,⟨⟨Z660,Z4646,Z660,Z660⟩,⟨(R u96 Z1645 96),Z6796,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2780,Z7532,Z2780,Z2780⟩,Z3763⟩,⟨⟨Z1019,Z5052,Z1019,Z1019⟩,⟨Z1930,Z6933,Z1930,Z1930⟩,⟨(R Z3020 u51 51),(R (R Z7660 u21 21) u85 85),(R Z3020 u51 51),(R Z3020 u51 51)⟩,Z4006⟩,⟨⟨Z1250,Z5333,Z1250,Z1250⟩,⟨Z2203,Z7082,Z2203,Z2203⟩,⟨(R (R Z3207 u110 110) u128 128),Z7760,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩,Z4222⟩⟩⟩,⟨⟨⟨⟨Z184,Z4286,Z184,Z184⟩,⟨(R u74 Z1350 74),Z5402,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2302,(R (R Z7112 u21 21) u85 85),Z2302,Z2302⟩,⟨Z3339,Z7806,Z3339,Z3339⟩⟩,⟨⟨(R Z400 u80 80),Z4502,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u96 Z1547 96),(R (R Z6401 u21 21) u85 85),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2626 u119 119),(R Z7435 u89 89),(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3617⟩,⟨⟨(R u75 Z762 75),Z4710,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z6822 u21 21) u85 85),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u104 Z2878 104),(R Z7582 u89 89),(R u104 Z2878 104),(R u104 Z2878 104)⟩,Z3827⟩,⟨⟨Z1114,Z5130,Z1114,Z1114⟩,⟨Z1992,(R (R Z6974 u21 21) u85 85),Z1992,Z1992⟩,⟨Z3077,(R (R Z7687 u21 21) u85 85),Z3077,Z3077⟩,Z4078⟩⟩,⟨⟨⟨Z262,Z4346,Z262,Z262⟩,⟨(R u75 Z1403 75),Z5570,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R (R Z2344 u110 110) u111 111),Z7132,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3393,Z7841,Z3393,Z3393⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4558,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1578 32),(R Z6720 u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2675 u114 114),Z7460,(R Z2675 u114 114),(R Z2675 u114 114)⟩,Z3658⟩,⟨⟨Z920,Z4791,Z920,Z920⟩,⟨(R Z1840 u40 40),Z6841,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2924 113),Z7615,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3864⟩,⟨⟨Z1180,Z5181,Z1180,Z1180⟩,⟨(R u112 (R u104 Z2074 104) 112),Z6996,(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,⟨Z3124,(R Z7707 u89 89),Z3124,Z3124⟩,Z4138⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4398,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1440 96),Z5777,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2406 48),Z7160,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3463⟩,⟨⟨(R u9 Z630 9),Z4610,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u32 Z1627 32),Z6742,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2734,(R (R Z7505 u21 21) u85 85),Z2734,Z2734⟩,Z3715⟩,⟨⟨Z989,Z4917,Z989,Z989⟩,⟨(R Z1892 u33 33),Z6872,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2988,(R (R Z7646 u21 21) u85 85),Z2988,Z2988⟩,Z3884⟩,⟨⟨(R u32 Z1219 32),Z5289,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2135 u73 73),Z7035,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3156,(R Z7731 u89 89),Z3156,Z3156⟩,Z4188⟩⟩,⟨⟨⟨(R Z349 u67 67),Z4446,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R Z5981 u21 21) u85 85),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u113 Z2511 113),Z7413,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3515⟩,⟨⟨(R Z669 u73 73),Z4660,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z6801,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R Z2785 u114 114),Z7552,(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3769⟩,⟨⟨Z1024,Z5067,Z1024,Z1024⟩,⟨(R Z1948 u40 40),(R (R Z6947 u21 21) u85 85),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z3030,(R (R Z7665 u21 21) u85 85),Z3030,Z3030⟩,Z4020⟩,⟨⟨(R u9 Z1264 9),Z5356,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨Z2229,Z7092,Z2229,Z2229⟩,⟨(R u55 Z3222 55),Z7769,(R u55 Z3222 55),(R u55 Z3222 55)⟩,Z4234⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4300,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R Z1355 u89 89),Z5407,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2312,(R (R Z7117 u21 21) u85 85),Z2312,Z2312⟩,⟨Z3357,Z7815,Z3357,Z3357⟩⟩,⟨⟨(R u74 Z497 74),Z4518,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1557 96),(R (R Z6457 u21 21) u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2647,(R Z7439 u89 89),Z2647,Z2647⟩,Z3632⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4722,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6828 u21 21) u85 85),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2893,Z7589,Z2893,Z2893⟩,Z3832⟩,⟨⟨Z1137,Z5153,Z1137,Z1137⟩,⟨(R u104 Z2007 104),(R (R Z6979 u21 21) u85 85),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3087,(R Z7691 u89 89),Z3087,Z3087⟩,Z4090⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4362,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R Z1408 u89 89),Z5583,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2350 48),Z7138,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3399⟩,⟨⟨Z565,Z4570,Z565,Z565⟩,⟨(R u32 Z1582 32),Z6725,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2680 u114 114),Z7473,(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3665⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4850,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1848,Z6847,Z1848,Z1848⟩,⟨(R u113 Z2936 113),(R (R (R Z7633 u21 21) u85 85) u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3871⟩,⟨⟨(R (R Z1197 u85 85) u119 119),Z5194,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2084,Z7004,Z2084,Z2084⟩,⟨Z3133,(R Z7712 u89 89),Z3133,Z3133⟩,Z4154⟩⟩,⟨⟨⟨Z310,Z4406,Z310,Z310⟩,⟨(R u96 Z1450 96),Z5819,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2410 48),Z7170,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3488⟩,⟨⟨Z646,Z4622,Z646,Z646⟩,⟨(R u32 Z1635 32),(R (R Z6781 u21 21) u85 85),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨Z2754,(R (R Z7510 u21 21) u85 85),Z2754,Z2754⟩,Z3735⟩,⟨⟨Z997,Z4932,Z997,Z997⟩,⟨Z1899,Z6886,Z1899,Z1899⟩,⟨(R Z2996 u114 114),(R (R Z7651 u21 21) u85 85),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z3978⟩,⟨⟨(R u96 Z1235 96),Z5296,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2162 u10 10),(R Z7071 u89 89),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3179,Z7735,Z3179,Z3179⟩,Z4202⟩⟩,⟨⟨⟨Z354,Z4462,Z354,Z354⟩,⟨Z1519,(R (R Z6121 u21 21) u85 85),Z1519,Z1519⟩,⟨(R u113 Z2515 113),Z7422,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3564⟩,⟨⟨Z695,Z4670,Z695,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6808,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u55 Z2791 55),(R (R Z7569 u21 21) u85 85),(R u55 Z2791 55),(R u55 Z2791 55)⟩,Z3793⟩,⟨⟨Z1029,Z5072,Z1029,Z1029⟩,⟨(R u104 Z1954 104),(R (R Z6959 u21 21) u85 85),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3034,(R (R Z7670 u21 21) u85 85),Z3034,Z3034⟩,Z4034⟩,⟨⟨(R Z1276 u17 17),Z5374,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z7096 u89 89),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R (R Z3260 u111 111) u128 128),Z7774,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩,Z4248⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37773 ok37773)
