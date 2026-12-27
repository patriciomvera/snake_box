import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s30582 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 981874339165716504) (lf 1138821) (lf 1138821)) (node (lf 11879653543) (lf 7822131141761518780444) (lf 11879653543) (lf 11879653543)) (node (lf 181424653697099) (lf 9224065668171392303116) (lf 181424653697099) (lf 181424653697099)) (node (lf 16577880275) (lf 909811792090644506) (lf 16577880275) (lf 16577880275))) (node (node (lf 7527046286980976582794) (lf 918828892922937388) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702701) (lf 8855274911780210950174) (lf 11879702701) (lf 11879702701)) (node (lf 14027432081) (lf 9002749776382260445198) (lf 14027432081) (lf 14027432081)) (node (lf 3219847) (lf 9224434976534976888868) (lf 3219847) (lf 3219847))) (node (node (lf 46732801187861) (lf 981894680869027912) (lf 46732801187861) (lf 46732801187861)) (node (lf 833265998702641304) (lf 88520752545812) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8120901705) (lf 1098969576328445972) (lf 8120901705) (lf 8120901705)) (node (lf 3359035) (lf 1126008766681628722) (lf 3359035) (lf 3359035))) (node (node (lf 103364831715482) (lf 8043492064049366286352) (lf 103364831715482) (lf 103364831715482)) (node (lf 466977) (lf 909835987185123398) (lf 466977) (lf 466977)) (node (lf 133056612024482) (lf 747680004334469142) (lf 133056612024482) (lf 133056612024482)) (lf 3375481))) (node (node (node (lf 40134926016521) (lf 954852741669879836) (lf 40134926016521) (lf 40134926016521)) (node (lf 1417261) (lf 7527109337371195686940) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 909804095509184524) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2023543) (lf 9224317877447106904090) (lf 2023543) (lf 2023543))) (node (node (lf 113810124972175) (lf 954870335063883822) (lf 113810124972175) (lf 113810124972175)) (node (lf 64324987412501) (lf 7822230229749414133804) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135158293) (lf 9076689875064563744782) (lf 64327135158293) (lf 64327135158293)) (node (lf 3244303) (lf 7748524314949199642662) (lf 3244303) (lf 3244303))) (node (node (lf 13745439023113) (lf 981897979403911246) (lf 13745439023113) (lf 13745439023113)) (node (lf 137451705696443) (lf 738672804677034006) (lf 137451705696443) (lf 137451705696443)) (node (lf 50033349713947) (lf 134148203626516) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260743) (lf 9076689904751377694788) (lf 3260743) (lf 3260743))) (node (node (lf 105014031999119) (lf 7822230214356251344912) (lf 105014031999119) (lf 105014031999119)) (node (lf 1663171) (lf 74769609424904) (lf 1663171) (lf 1663171)) (node (lf 2056427) (lf 945838390623223830) (lf 2056427) (lf 2056427)) (lf 3539325))) (node (node (node (lf 900812294115631236) (lf 878304192522305566) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 846773498580074636) (lf 9298140883638609985564) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1062963875027648652) (lf 9003074034455920082956) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16980599019) (lf 1098968476816850980) (lf 16980599019) (lf 16980599019))) (node (node (lf 82208726765350394861289480) (lf 954870335466537012) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 30239992635415) (lf 9298140900131284402234) (lf 30239992635415) (lf 30239992635415)) (node (lf 47834326425623) (lf 1098960780235292692) (lf 47834326425623) (lf 47834326425623)) (node (lf 3440925) (lf 134148203626538) (lf 3440925) (lf 3440925))) (node (node (lf 972878685320454280) (lf 1135024764781297750) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685107381) (lf 891802896977936420) (lf 12685107381) (lf 12685107381)) (node (lf 6241869901) (lf 945866977925742612) (lf 6241869901) (lf 6241869901)) (node (lf 3359055) (lf 9076743949046417866822) (lf 3359055) (lf 3359055))) (node (node (lf 1368227) (lf 7895909108658213191704) (lf 1368227) (lf 1368227)) (node (lf 1468220762757857351) (lf 1107960283043020808) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1135039063399416012) (lf 9224281846451064619030) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 878304191582781456))) (node (node (node (lf 1207006484530167821) (lf 900812295390167080) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 105015105872015) (lf 8855211861385427648542) (lf 105015105872015) (lf 105015105872015)) (node (lf 1712209) (lf 7305586271203111387150) (lf 1712209) (lf 1712209)) (node (lf 139105067245805) (lf 9076680879959936892964) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 188437) (lf 1080963977066709046) (lf 188437) (lf 188437)) (node (lf 1515577) (lf 88520081621004) (lf 1515577) (lf 1515577)) (node (lf 135804116164759) (lf 90163309215764) (lf 135804116164759) (lf 135804116164759)) (node (lf 3424553) (lf 1126015363751493674) (lf 3424553) (lf 3424553))) (node (node (lf 102815008776331) (lf 5829873768000938803216) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228243487) (lf 108862456250410) (lf 4228243487) (lf 4228243487)) (node (lf 778273) (lf 6125012669280108625942) (lf 778273) (lf 778273)) (lf 3440993)) (node (node (lf 100617059377319) (lf 7379472332187444281368) (lf 100617059377319) (lf 100617059377319)) (node (lf 119310502125765) (lf 675616911396077580) (lf 119310502125765) (lf 119310502125765)) (node (lf 1657395039200706640) (lf 747682203894595610) (lf 1657395039200706640) (lf 1657395039200706640)) (lf 774708756306296856)))) (node (node (node (node (lf 1597579) (lf 734173611149213724) (lf 1597579) (lf 1597579)) (node (lf 11879653541) (lf 711654511084814364) (lf 11879653541) (lf 11879653541)) (node (lf 129207314784459) (lf 7305649320498383061004) (lf 129207314784459) (lf 129207314784459)) (node (lf 68727597867061) (lf 1107970178647736346) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 25840603766799) (lf 981879287706239020) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879686289) (lf 7600977379558972555294) (lf 11879686289) (lf 11879686289)) (node (lf 8855378520966094717072) (lf 909805195020812302) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3449251) (lf 1062940778772643878) (lf 3449251) (lf 3449251))) (node (node (lf 47830836387863) (lf 927853684363739212) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638576115755) (lf 3355713556) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564384969) (lf 107756703268884) (lf 14564384969) (lf 14564384969)) (node (lf 3375425) (lf 1107996566926999602) (lf 3375425) (lf 3375425))) (node (node (lf 17044242358287) (lf 7822176171160722800656) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564857) (lf 1098993768604794962) (lf 1564857) (lf 1564857)) (node (lf 958533) (lf 7748380190965030502422) (lf 958533) (lf 958533)) (lf 3473785))) (node (node (node (lf 1188989886728962057) (lf 981891931620196380) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 59926403964965) (lf 837755300651417628) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724082829) (lf 882782497342373900) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577880247) (lf 7231871364596804927524) (lf 16577880247) (lf 16577880247))) (node (node (lf 113811198697611) (lf 981891932828155950) (lf 113811198697611) (lf 113811198697611)) (node (lf 134702591025317) (lf 810742498980167724) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307530437) (lf 9224317870850037137422) (lf 119311307530437) (lf 119311307530437)) (node (lf 3408145) (lf 9224281855247157641254) (lf 3408145) (lf 3408145))) (node (node (lf 84628054144109948558278664) (lf 963886879429279828) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 137451705688218) (lf 738675003700289562) (lf 137451705688218) (lf 137451705688218)) (node (lf 104576584825608357357961242) (lf 909834881834975252) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3457353) (lf 9224281871739832057924) (lf 3457353) (lf 3457353))) (node (node (lf 855771900802187406) (lf 7600977371862391160848) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 5167980613) (lf 909801896485748744) (lf 5167980613) (lf 5167980613)) (node (lf 8389533805) (lf 7305793441184017317910) (lf 8389533805) (lf 8389533805)) (lf 734172510832263184))) (node (node (node (lf 10403029131) (lf 954870333990141982) (lf 10403029131) (lf 10403029131)) (node (lf 1062952877763625100) (lf 7600815249972386922526) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12322848423588720623630) (lf 78068681179150) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 139105067032763) (lf 891802890870865956) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 82209907429036952849055752) (lf 1080962877555081268) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 93696104730989123407855638) (lf 10805583914) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151174) (lf 84665214124052) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3359007) (lf 945863679390810154) (lf 3359007) (lf 3359007))) (node (node (lf 50029859676187) (lf 1135039058432458864) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685058221) (lf 1062939679260966945) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 1126010965704917012) (lf 8389369941) (lf 8389369941)) (node (lf 3424597) (lf 9224434995226674561094) (lf 3424597) (lf 3424597))) (node (node (lf 99517413531813) (lf 6420178589958019465240) (lf 99517413531813) (lf 99517413531813)) (node (lf 963883583378350274) (lf 945830694041829384) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1135039063399170220) (lf 9224317875248083648534) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 963859940119330832))) (node (node (node (lf 95118293049483) (lf 954870334661230632) (lf 95118293049483) (lf 95118293049483)) (node (lf 855780697969049742) (lf 8043564129339985739806) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436465169) (lf 9224047654872394416142) (lf 5436465169) (lf 5436465169)) (node (lf 139105000128748) (lf 9002902910864219226148) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 221207) (lf 918836589504331834) (lf 221207) (lf 221207)) (node (lf 8120639543) (lf 891789696731193356) (lf 8120639543) (lf 8120639543)) (node (lf 1108004270019068054) (lf 945846087204503572) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3195179) (lf 891820483057057842) (lf 3195179) (lf 3195179))) (node (node (lf 981871590655615114) (lf 7379400270195359711248) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1564859) (lf 107762944606258) (lf 1564859) (lf 1564859)) (node (lf 663585) (lf 7305604289999667413014) (lf 663585) (lf 663585)) (lf 3539297)) (node (node (lf 100067236438178) (lf 7895981166252251250712) (lf 100067236438178) (lf 100067236438178)) (node (lf 114912455614601) (lf 76968632680460) (lf 114912455614601) (lf 114912455614601)) (node (lf 13577380161132188794928) (lf 8707610884998695272474) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 810737553325326360)))) (node (node (node (node (lf 13221568645) (lf 783715955829489692) (lf 13221568645) (lf 13221568645)) (node (lf 11879653513) (lf 6862963500321660567580) (lf 11879653513) (lf 11879653513)) (node (lf 8634004080183119200394) (lf 9002749775282748817420) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104664576213) (lf 9002893898167406329882) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1215997190170869775) (lf 1135001675037114412) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 16174686353) (lf 9298140884738121613342) (lf 16174686353) (lf 16174686353)) (node (lf 133605092925651) (lf 945833992576712718) (lf 133605092925651) (lf 133605092925651)) (node (lf 3178761) (lf 909818389160411174) (lf 3178761) (lf 3178761))) (node (node (lf 118208171548823) (lf 981896879892283468) (lf 118208171548823) (lf 118208171548823)) (node (lf 67623924949019) (lf 107762944606228) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564270233) (lf 129749620178964) (lf 14564270233) (lf 14564270233)) (node (lf 3506497) (lf 1126015363751493682) (lf 3506497) (lf 3506497))) (node (node (lf 52228882915343) (lf 7379472327789397770256) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548465) (lf 6124949611188743929864) (lf 1548465) (lf 1548465)) (node (lf 1966280) (lf 82466727870486) (lf 1966280) (lf 1966280)) (lf 3219847))) (node (node (node (lf 92919001325701) (lf 878294296917508126) (lf 92919001325701) (lf 92919001325701)) (node (lf 59926403915789) (lf 8043699236229295472668) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323589) (lf 1062926485121548300) (lf 130306155323589) (lf 130306155323589)) (node (lf 113643749955258445950812216) (lf 9002758795676143108132) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 927837190414786698) (lf 1135002774548742190) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 134153036562613) (lf 8043618181331607306286) (lf 134153036562613) (lf 134153036562613)) (node (lf 1098997070630109380) (lf 747680004065902612) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3522833) (lf 9224317884044176670758) (lf 3522833) (lf 3522833))) (node (node (lf 101715094462601) (lf 1080980469741125716) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094124061) (lf 891801247240732698) (lf 4094124061) (lf 4094124061)) (node (lf 138003407855771) (lf 1107993268392067092) (lf 138003407855771) (lf 138003407855771)) (node (lf 3195211) (lf 9224317900536851087428) (lf 3195211) (lf 3195211))) (node (node (lf 270365) (lf 6198808653873847435288) (lf 270365) (lf 270365)) (node (lf 117111747289221) (lf 1107960283042840584) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129722466349) (lf 9002893895968383074326) (lf 62129722466349) (lf 62129722466349)) (lf 756694357259911184))) (node (node (node (lf 13624369291) (lf 981891931754414110) (lf 13624369291) (lf 13624369291)) (node (lf 34637770743847) (lf 6420241643651337650206) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912858300559) (lf 945833992576466958) (lf 114912858300559) (lf 114912858300559)) (node (lf 9298289549712696230074) (lf 1098968476816916516) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 114908697059465) (lf 900819991971561526) (lf 114908697059465) (lf 114908697059465)) (node (lf 105015642742935) (lf 74775447896072) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748167) (lf 909811792090447892) (lf 119311441748167) (lf 119311441748167)) (node (lf 3490079) (lf 945864778902454314) (lf 3490079) (lf 3490079))) (node (node (lf 6107160603) (lf 6198790635077291409424) (lf 6107160603) (lf 6107160603)) (node (lf 16980091053) (lf 91270269976614) (lf 16980091053) (lf 16980091053)) (node (lf 8389369885) (lf 1126015363751493652) (lf 8389369885) (lf 8389369885)) (node (lf 3539287) (lf 9224434997425697816650) (lf 3539287) (lf 3539287))) (node (node (lf 774711505958748292) (lf 7526983234382605828120) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1646665) (lf 1125974681821003784) (lf 1646665) (lf 1646665)) (node (lf 1974447) (lf 738675004102967322) (lf 1974447) (lf 1974447)) (lf 89619862323216))) (node (node (node (lf 112710479126669) (lf 92369916461096) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719377) (lf 7896017198347805163550) (lf 3288719377) (lf 3288719377)) (node (lf 5436416017) (lf 7453178238191565750286) (lf 5436416017) (lf 5436416017)) (node (lf 2056439) (lf 9002920925262728740900) (lf 2056439) (lf 2056439))) (node (node (lf 679963) (lf 981886984287633466) (lf 679963) (lf 679963)) (node (lf 8120639529) (lf 88520215658510) (lf 8120639529) (lf 8120639529)) (node (lf 1777753) (lf 1125990074983677972) (lf 1777753) (lf 1777753)) (node (lf 3326251) (lf 1098986069003108402) (lf 3326251) (lf 3326251))) (node (node (lf 15944730714125) (lf 6198817656675055681552) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819226783) (lf 115459526115378) (lf 12819226783) (lf 12819226783)) (node (lf 1712289) (lf 9224065673668950442006) (lf 1712289) (lf 1712289)) (lf 3441009)) (node (node (lf 89462576903014139050622984) (lf 9298122867041077215256) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 114912455598217) (lf 909804095509004300) (lf 114912455598217) (lf 114912455598217)) (node (lf 1974481) (lf 882790193923702810) (lf 1974481) (lf 1974481)) (lf 878304192119652376)))) (node (node (node (node (lf 882795696314450053) (lf 837759151358033948) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1342104577880981547) (lf 7600842270470639566876) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 59928551710789) (lf 9224119711366920847372) (lf 59928551710789) (lf 59928551710789)) (node (lf 138554908754100) (lf 9224263834251578359834) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 87420906365067) (lf 900815593925050414) (lf 87420906365067) (lf 87420906365067)) (node (lf 1482805) (lf 6862999537914772619308) (lf 1482805) (lf 1482805)) (node (lf 1089990970954113218) (lf 9002893891570336563214) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 3195149) (lf 1125991174495420454) (lf 3195149) (lf 3195149))) (node (node (lf 117658348617879) (lf 954876381639639118) (lf 117658348617879) (lf 117658348617879)) (node (lf 94905178124558541550600218) (lf 115454224113684) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398212635) (lf 108856349179924) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293509) (lf 1126034055449444402) (lf 3293509) (lf 3293509))) (node (node (lf 86441664369572614550765582) (lf 774698308798349328) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1450145) (lf 675614712372822024) (lf 1450145) (lf 1450145)) (node (lf 16107765928) (lf 1125982378402332694) (lf 16107765928) (lf 16107765928)) (lf 3391869))) (node (node (node (lf 110512261177481) (lf 878297595452440606) (lf 110512261177481) (lf 110512261177481)) (node (lf 103915460010125) (lf 9298113862040845713436) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062963875027697860) (lf 9002893890470824935436) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 68727731871803) (lf 891802890870800420) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 9346855575561) (lf 900818892459933748) (lf 9346855575561) (lf 9346855575561)) (node (lf 1499191) (lf 9298113875234985246772) (lf 1499191) (lf 1499191)) (node (lf 134154915848388) (lf 891795194289242132) (lf 134154915848388) (lf 134154915848388)) (node (lf 3490073) (lf 108856349179946) (lf 3490073) (lf 3490073))) (node (node (lf 828750302635278472) (lf 981902377450422358) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8389107765) (lf 90170758414372) (lf 8389107765) (lf 8389107765)) (node (lf 137453652033690) (lf 1062958370958917652) (lf 137453652033690) (lf 137453652033690)) (node (lf 3342667) (lf 7748542346939895201862) (lf 3342667) (lf 3342667))) (node (node (lf 1319069) (lf 6862891440528599253016) (lf 1319069) (lf 1319069)) (node (lf 954873085387358340) (lf 738665109035188232) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 139104396091597) (lf 9076689879462610255894) (lf 139104396091597) (lf 139104396091597)) (lf 878297594512916496))) (node (node (node (lf 42334217707533) (lf 774711505823563816) (lf 42334217707533) (lf 42334217707533)) (node (lf 11142112670088899641358) (lf 7527046288075924013086) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 113813078204559) (lf 1125977980355641358) (lf 113813078204559) (lf 113813078204559)) (node (lf 114852675792889672658419772) (lf 7453367401470543560740) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 7674566190327676371080) (lf 954863187500105782) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1107989974287311014) (lf 88519813251080) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 119311441649815) (lf 1107970178647539732) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227943) (lf 945866977925742634) (lf 3227943) (lf 3227943))) (node (node (lf 120407194837147) (lf 6862873421732043227152) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341807) (lf 909818394999078950) (lf 4228341807) (lf 4228341807)) (node (lf 6376054863) (lf 1108019656671526932) (lf 6376054863) (lf 6376054863)) (lf 3539291)) (node (node (lf 30239724216359) (lf 8043492068447412797464) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135164195684672269221896) (lf 6051171644292049518604) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15772278959) (lf 7748371185964799000602) (lf 15772278959) (lf 15772278959)) (lf 734173610880778264))) (node (node (node (lf 112711552966797) (lf 878300894926897196) (lf 112711552966797) (lf 112711552966797)) (node (lf 7583703085) (lf 7527109338470707314718) (lf 7583703085) (lf 7583703085)) (node (lf 16174948559) (lf 738668407570071566) (lf 16174948559) (lf 16174948559)) (node (lf 16779231422) (lf 9002956954059747770404) (lf 16779231422) (lf 16779231422))) (node (node (lf 3557007381) (lf 1135009371618508858) (lf 3557007381) (lf 3557007381)) (node (lf 12416639129) (lf 88520215838734) (lf 12416639129) (lf 12416639129)) (node (lf 5973401625) (lf 891803990382395412) (lf 5973401625) (lf 5973401625)) (node (lf 3391797) (lf 945864778902454322) (lf 3391797) (lf 3391797))) (node (node (lf 85837127663781805736280076) (lf 6862900443329807499280) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 499769) (lf 945863679390810145) (lf 499769) (lf 499769)) (node (lf 1925283) (lf 7453223278585886048278) (lf 1925283) (lf 1925283)) (lf 3539313)) (node (node (lf 101716168335525) (lf 6641539521041959993372) (lf 101716168335525) (lf 101716168335525)) (node (lf 14564270217) (lf 6051225687487578062860) (lf 14564270217) (lf 14564270217)) (node (lf 16577896691) (lf 1062934181702877210) (lf 16577896691) (lf 16577896691)) (lf 954852741401444376))))) (node (node (node (node (node (lf 1335429) (lf 1080953530968047640) (lf 1335429) (lf 1335429)) (node (lf 101716168335497) (lf 7895918118056491204636) (lf 101716168335497) (lf 101716168335497)) (node (lf 181425459003467) (lf 6125057699778824273932) (lf 181425459003467) (lf 181425459003467)) (node (lf 16846315731) (lf 945840589646479386) (lf 16846315731) (lf 16846315731))) (node (node (lf 7527046286980775231620) (lf 927836092177694764) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702697) (lf 837756400163045406) (lf 11879702697) (lf 11879702697)) (node (lf 16174948553) (lf 747675606824828942) (lf 16174948553) (lf 16174948553)) (node (lf 3252619) (lf 9076897052742051069988) (lf 3252619) (lf 3252619))) (node (node (lf 1237015) (lf 1080973872671359048) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 88521021014036) (lf 1531963) (lf 1531963)) (node (lf 5973286937) (lf 1107976775717404692) (lf 5973286937) (lf 5973286937)) (node (lf 3391803) (lf 945866977925742642) (lf 3391803) (lf 3391803))) (node (node (lf 846764701413228684) (lf 9297870661063897497616) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 401441) (lf 1062958370958917665) (lf 401441) (lf 401441)) (node (lf 958573) (lf 747680004871340054) (lf 958573) (lf 958573)) (lf 3408249))) (node (node (node (lf 40134926082057) (lf 954870333855924252) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926672416811) (lf 7600896313666168111132) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344827939109294114897932) (lf 945832893065019404) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66528440148023) (lf 9224434971037418749978) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 113811198713999) (lf 963865988708352046) (lf 113811198713999) (lf 113811198713999)) (node (lf 64324987297813) (lf 7896017206044386557996) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 7748542316153569624078) (lf 64327135043605) (lf 64327135043605)) (node (lf 3293455) (lf 9076689888258703278118) (lf 3293455) (lf 3293455))) (node (node (lf 31337759285257) (lf 1080977171206242382) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126004373065261210) (lf 88520752709654) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626072694811) (lf 135247849472020) (lf 67626072694811) (lf 67626072694811)) (node (lf 3293511) (lf 9224263857341322543172) (lf 3293511) (lf 3293511))) (node (node (lf 7010483411371519295630) (lf 8043618164838932889616) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1728707) (lf 74770146295816) (lf 1728707) (lf 1728707)) (node (lf 1925323) (lf 1062931982679687190) (lf 1925323) (lf 1925323)) (lf 3383707))) (node (node (node (lf 900812294652502148) (lf 900809546275553310) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1062952877965025444) (lf 6420223629252828135454) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1695823) (lf 9076861010750892507148) (lf 1695823) (lf 1695823)) (node (lf 16980599003) (lf 1107975676205809700) (lf 16980599003) (lf 16980599003))) (node (node (lf 82209907356971112272592904) (lf 963869287243235380) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 65424633258023) (lf 8043735291414593568844) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426781003799) (lf 1107967979624251412) (lf 65426781003799) (lf 65426781003799)) (node (lf 3473693) (lf 135247849472042) (lf 3473693) (lf 3473693))) (node (node (lf 1269787) (lf 1080983768276009050) (lf 1269787) (lf 1269787)) (node (lf 12685107373) (lf 909817295487451172) (lf 12685107373) (lf 12685107373)) (node (lf 8389369947) (lf 1062960569982205972) (lf 8389369947) (lf 8389369947)) (node (lf 3440975) (lf 9224317901636362715206) (lf 3440975) (lf 3440975))) (node (node (lf 1351717) (lf 8043483061248158040088) (lf 1351717) (lf 1351717)) (node (lf 179225630408775) (lf 882780298319118344) (lf 179225630408775) (lf 179225630408775)) (node (lf 1135039063399415980) (lf 8707809041183276679190) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 900809545336029200))) (node (node (node (lf 86321394720907) (lf 918826693899681832) (lf 86321394720907) (lf 86321394720907)) (node (lf 12819226791) (lf 9297933719155262193694) (lf 12819226791) (lf 12819226791)) (node (lf 5436465229) (lf 7453160223793056235534) (lf 5436465229) (lf 5436465229)) (node (lf 139105067245757) (lf 9224254832549881741348) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 221205) (lf 100066497855542) (lf 221205) (lf 221205)) (node (lf 3825655861) (lf 88520081686540) (lf 3825655861) (lf 3825655861)) (node (lf 135804116066455) (lf 882795691481792532) (lf 135804116066455) (lf 135804116066455)) (node (lf 3457321) (lf 1099008059235991594) (lf 3457321) (lf 3457321))) (node (node (lf 120407194820747) (lf 6198808649475800924176) (lf 120407194820747) (lf 120407194820747)) (node (lf 12819325111) (lf 111061479538730) (lf 12819325111) (lf 12819325111)) (node (lf 761937) (lf 693636808805924886) (lf 761937) (lf 761937)) (lf 3473761)) (node (node (lf 819750800968704162) (lf 7527046284777389129752) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 13490512069) (lf 693631310173995020) (lf 13490512069) (lf 13490512069)) (node (lf 1657395039200706608) (lf 7231871359099246788634) (lf 1657395039200706608) (lf 1657395039200706608)) (lf 878296495538143256)))) (node (node (node (node (lf 106663500660868) (lf 878288799225069596) (lf 106663500660868) (lf 106663500660868)) (node (lf 101716168319113) (lf 9297870667660967264284) (lf 101716168319113) (lf 101716168319113)) (node (lf 120410282221707) (lf 7453223273088327909388) (lf 120410282221707) (lf 120410282221707)) (node (lf 8121131061) (lf 1125984577425653786) (lf 8121131061) (lf 8121131061))) (node (node (lf 43432789811215) (lf 981891932693938220) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174686381) (lf 8043708244528061857822) (lf 16174686381) (lf 16174686381)) (node (lf 1728595) (lf 1062927584633110542) (lf 1728595) (lf 1728595)) (node (lf 3482023) (lf 1125991174495354918) (lf 3482023) (lf 3482023))) (node (node (lf 47832447000599) (lf 954875282128011340) (lf 47832447000599) (lf 47832447000599)) (node (lf 67624193450011) (lf 10804936724) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564384921) (lf 108856349114388) (lf 14564384921) (lf 14564384921)) (node (lf 3408193) (lf 1126010965704917042) (lf 3408193) (lf 3408193))) (node (node (lf 34636696870935) (lf 8043537100045640073232) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564849) (lf 1126029660020228204) (lf 1564849) (lf 1564849)) (node (lf 958501) (lf 8707610882799672016918) (lf 958501) (lf 958501)) (lf 3506553))) (node (node (node (lf 84122371432581) (lf 89620667629596) (lf 84122371432581) (lf 84122371432581)) (node (lf 33538124898317) (lf 9297996768450533867548) (lf 33538124898317) (lf 33538124898317)) (node (lf 130305886871749) (lf 891789696731332620) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577650871) (lf 7453232293481722200100) (lf 16577650871) (lf 16577650871))) (node (node (lf 113811198828687) (lf 1080959579020197934) (lf 113811198828687) (lf 113811198828687)) (node (lf 134702859460773) (lf 9297969755648862617644) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704738771155) (lf 9224434964440348983310) (lf 134704738771155) (lf 134704738771155)) (node (lf 3440913) (lf 8707809049979369701414) (lf 3440913) (lf 3440913))) (node (node (lf 84628054252200188107210772) (lf 963886881576763476) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1548349) (lf 747686059164614682) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357895706) (lf 945863679390810132) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3490121) (lf 8707809066472044118084) (lf 3490121) (lf 3490121))) (node (node (lf 855771900802154638) (lf 7822347307946563190800) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 5704851525) (lf 945830694041583624) (lf 5704851525) (lf 5704851525)) (node (lf 7584194637) (lf 7453367393773962166294) (lf 7584194637) (lf 7584194637)) (lf 878287698908119056))) (node (node (node (lf 13624254603) (lf 963859941058854942) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488437388) (lf 7895963155152276619294) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12322848423588720590862) (lf 882783596853755918) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16846119099) (lf 909817289648783396) (lf 16846119099) (lf 16846119099))) (node (node (lf 79724190736521) (lf 98966986227764) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107859607) (lf 137449759055994) (lf 101717107859607) (lf 101717107859607)) (node (lf 103366625961301253300994070) (lf 84665750994964) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3408159) (lf 1062957271447273514) (lf 3408159) (lf 3408159))) (node (node (lf 3959660571) (lf 138549404860536) (lf 3959660571) (lf 3959660571)) (node (lf 12685058205) (lf 1098968476816801825) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 1062964968028782612) (lf 6241820701) (lf 6241820701)) (node (lf 3359063) (lf 9076897071433748742214) (lf 3359063) (lf 3359063))) (node (node (lf 95119098552453) (lf 6641539518842936737816) (lf 95119098552453) (lf 95119098552453)) (node (lf 113263121064130) (lf 1062924286098292744) (lf 113263121064130) (lf 113263121064130)) (node (lf 1974507) (lf 9076897045045469675542) (lf 1974507) (lf 1974507)) (lf 963877532305375248))) (node (node (node (lf 112711552835723) (lf 963862690173468712) (lf 112711552835723) (lf 112711552835723)) (node (lf 1450033) (lf 6862999530218191224862) (lf 1450033) (lf 1450033)) (node (lf 5436448841) (lf 693632410759413774) (lf 5436448841) (lf 5436448841)) (node (lf 139105000128700) (lf 9076689887159191650340) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 417815) (lf 927843788759089210) (lf 417815) (lf 417815)) (node (lf 3825639449) (lf 891801246301208588) (lf 3825639449) (lf 3825639449)) (node (lf 9076770979996205891734) (lf 1062939679260966932) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244331) (lf 909834881834975282) (lf 3244331) (lf 3244331))) (node (node (lf 981886983952629915) (lf 7600761199080276983824) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819292335) (lf 108862456250418) (lf 12819292335) (lf 12819292335)) (node (lf 106390194915959185433296928) (lf 7453178242589612261398) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3285391)) (node (node (lf 1384489) (lf 8043555118842196099096) (lf 1384489) (lf 1384489)) (node (lf 14564270279) (lf 76969169551372) (lf 14564270279) (lf 14564270279)) (node (lf 1974509) (lf 9076545766473557393434) (lf 1974509) (lf 1974509)) (lf 878300893584719896)))) (node (node (node (node (lf 11074117765) (lf 878297595318222876) (lf 11074117765) (lf 11074117765)) (node (lf 12416524425) (lf 7379472334386467536924) (lf 12416524425) (lf 12416524425)) (node (lf 8634058123378647646346) (lf 747674506776330252) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 139104664576181) (lf 9224254827052323602458) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1216014782356914191) (lf 810743601377476654) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 8855234388183685070992) (lf 6641602578033813061672) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 981902380739748034) (lf 1062927584633176078) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 3211529) (lf 945847186716246054) (lf 3211529) (lf 3211529))) (node (node (lf 118209782161559) (lf 1080976071694614604) (lf 118209782161559) (lf 118209782161559)) (node (lf 67623924883483) (lf 108856349040660) (lf 67623924883483) (lf 67623924883483)) (node (lf 977398781112287384) (lf 134148203560980) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3522881) (lf 1099008059235991602) (lf 3522881) (lf 3522881))) (node (node (lf 52231030431771) (lf 7527046280379342618640) (lf 52231030431771) (lf 52231030431771)) (node (lf 1548449) (lf 630578717978099720) (lf 1548449) (lf 1548449)) (node (lf 1966248) (lf 891795194289405974) (lf 1966248) (lf 1966248)) (lf 3244411))) (node (node (node (lf 110511187370117) (lf 774708756708950046) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318390243469) (lf 9298077833243826683932) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 1098955282677383180) (lf 114912724033677) (lf 114912724033677)) (node (lf 13872528070710259286072) (lf 9224119724561060380708) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 927837191354318991) (lf 1135014320159031342) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 134152768102564) (lf 7600977388355065577518) (lf 134152768102564) (lf 134152768102564)) (node (lf 118761551708356) (lf 82466190835732) (lf 118761551708356) (lf 118761551708356)) (node (lf 3408153) (lf 9224434977634488516646) (lf 3408153) (lf 3408153))) (node (node (lf 119307280507017) (lf 116559172272212) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107771) (lf 747687708901818404) (lf 8389107771) (lf 8389107771)) (node (lf 138003407790235) (lf 1126007667169984532) (lf 138003407790235) (lf 138003407790235)) (node (lf 3244363) (lf 9003074065242245660740) (lf 3244363) (lf 3244363))) (node (node (lf 270361) (lf 6346382606463792283672) (lf 270361) (lf 270361)) (node (lf 954875284611965122) (lf 1125974681820758024) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 7315497005) (lf 9076680872263355498518) (lf 7315497005) (lf 7315497005)) (lf 774708755769425936))) (node (node (node (lf 1155085) (lf 89620801847326) (lf 1155085) (lf 1155085)) (node (lf 25841409253391) (lf 6641602572536254922782) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027448519) (lf 1062927584632930318) (lf 14027448519) (lf 14027448519)) (node (lf 68727732084845) (lf 1107975676205875236) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 97316510998665) (lf 918834390481076278) (lf 97316510998665) (lf 97316510998665)) (node (lf 135802505322663) (lf 738678858701897736) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415315) (lf 945840589646282772) (lf 135804250415315) (lf 135804250415315)) (node (lf 3522847) (lf 1062958370958917674) (lf 3522847) (lf 3522847))) (node (node (lf 50031738740763) (lf 6346364587667236257808) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091037) (lf 91270270042150) (lf 16980091037) (lf 16980091037)) (node (lf 6376087639) (lf 1099008059235991572) (lf 6376087639) (lf 6376087639)) (node (lf 3359067) (lf 9003074072938827055186) (lf 3359067) (lf 3359067))) (node (node (lf 810740302977712260) (lf 7600770210677578252312) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 44535120453701) (lf 7748515291257270468616) (lf 44535120453701) (lf 44535120453701)) (node (lf 16174932143) (lf 738675004639838234) (lf 16174932143) (lf 16174932143)) (lf 1134996725959720976))) (node (node (node (lf 112711552868493) (lf 1134999476013858856) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703087) (lf 8043591150937750011934) (lf 7583703087) (lf 7583703087)) (node (lf 7583965201) (lf 7748326143371455447054) (lf 7583965201) (lf 7583965201)) (node (lf 16846348479) (lf 9076707901557701165092) (lf 16846348479) (lf 16846348479))) (node (node (lf 679987) (lf 981891933633462330) (lf 679987) (lf 679987)) (node (lf 8120639513) (lf 725164211931660302) (lf 8120639513) (lf 8120639513)) (node (lf 5973401685) (lf 91262283989012) (lf 5973401685) (lf 5973401685)) (node (lf 3359023) (lf 1107993268392067122) (lf 3359023) (lf 3359023))) (node (node (lf 85835946946058649289785356) (lf 6346391609265000529936) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564847) (lf 115457378631730) (lf 1564847) (lf 1564847)) (node (lf 14497218720) (lf 738672805616582678) (lf 14497218720) (lf 14497218720)) (lf 3457393)) (node (node (lf 10920724719606218145800) (lf 6198817663272125448220) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14564270277) (lf 945832893064839180) (lf 14564270277) (lf 14564270277)) (node (lf 1974449) (lf 891797393312661530) (lf 1974449) (lf 1974449)) (lf 900809545872900120)))) (node (node (node (node (lf 1122313) (lf 900809546141335580) (lf 1122313) (lf 1122313)) (node (lf 163830319906859) (lf 8043564128240474112028) (lf 163830319906859) (lf 163830319906859)) (node (lf 42336231399437) (lf 76969169731596) (lf 42336231399437) (lf 42336231399437)) (node (lf 134706416484532) (lf 9224281848650087874586) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 96216999387275) (lf 918829992434565166) (lf 96216999387275) (lf 96216999387275)) (node (lf 33538661834773) (lf 7379508371979579588652) (lf 33538661834773) (lf 33538661834773)) (node (lf 1744981) (lf 7453376396575170412558) (lf 1744981) (lf 1744981)) (node (lf 3293453) (lf 7748515307749944885286) (lf 3293453) (lf 3293453))) (node (node (lf 963870386419859607) (lf 954876383787122766) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 138001394393243) (lf 115459526115348) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626206978075) (lf 111055640870932) (lf 67626206978075) (lf 67626206978075)) (node (lf 3162439) (lf 7748524331441874059332) (lf 3162439) (lf 3162439))) (node (node (lf 87421577519247) (lf 7379481334988652527632) (lf 87421577519247) (lf 87421577519247)) (node (lf 855787295642878112) (lf 693629111150739464) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1941739) (lf 882787994900512790) (lf 1941739) (lf 1941739)) (lf 3416479))) (node (node (node (lf 110512261243017) (lf 810737553727979550) (lf 110512261243017) (lf 110512261243017)) (node (lf 130304812884133) (lf 8043744272225569259548) (lf 130304812884133) (lf 130304812884133)) (node (lf 936861435992506508) (lf 8707754992490189996044) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 207816020156474) (lf 909817289648717860) (lf 207816020156474) (lf 207816020156474))) (node (node (lf 26939175854093) (lf 918833290969448500) (lf 26939175854093) (lf 26939175854093)) (node (lf 31339772796967) (lf 8043708259921224646714) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 909809593067159572) (lf 1761367) (lf 1761367)) (node (lf 3522841) (lf 111055640870954) (lf 3522841) (lf 3522841))) (node (node (lf 972865490711134344) (lf 1080981569252753494) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4094009373) (lf 882795691481792545) (lf 4094009373) (lf 4094009373)) (node (lf 137453651968154) (lf 1098987168514752532) (lf 137453651968154) (lf 137453651968154)) (node (lf 3391821) (lf 9224281872839343685702) (lf 3391821) (lf 3391821))) (node (node (lf 1319065) (lf 7379400274593406222360) (lf 1319065) (lf 1319065)) (node (lf 954875284410613892) (lf 9002749773083725561864) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 139104396091565) (lf 9224263832052555104278) (lf 139104396091565) (lf 139104396091565)) (lf 810737552788455440))) (node (node (node (lf 42334217805837) (lf 810740302842593320) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524477583) (lf 7600833264370896437278) (lf 97318524477583) (lf 97318524477583)) (node (lf 13893197967) (lf 5682272792713718054926) (lf 13893197967) (lf 13893197967)) (node (lf 114852675792889672658288700) (lf 7748515306650433257508) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 7674638256168252850316) (lf 963870386754863158) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1107989974287310998) (lf 909815644542287880) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135804250415255) (lf 1125984577425457172) (lf 135804250415255) (lf 135804250415255)) (node (lf 3309863) (lf 1062960569982205994) (lf 3309863) (lf 3309863))) (node (node (lf 102814874558603) (lf 7600743184681767469072) (lf 102814874558603) (lf 102814874558603)) (node (lf 4228341791) (lf 1062940778772611105) (lf 4228341791) (lf 4228341791)) (node (lf 6376054815) (lf 1126034055449444372) (lf 6376054815) (lf 6376054815)) (lf 3318163)) (node (node (lf 161631296618535) (lf 8855148807692109463576) (lf 161631296618535) (lf 161631296618535)) (node (lf 12101460473106039095304) (lf 639588115719241740) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1695919) (lf 8707601877799440515098) (lf 1695919) (lf 1695919)) (lf 878288798956634136))) (node (node (node (lf 6346382602072256233604) (lf 819749701120606252) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288670225) (lf 7600896314765679738910) (lf 3288670225) (lf 3288670225)) (node (lf 14027448465) (lf 7231862345302922264590) (lf 14027448465) (lf 14027448465)) (node (lf 1056893) (lf 9076743930354720194596) (lf 1056893) (lf 1056893))) (node (node (lf 29139004497941) (lf 918844286085726280) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622761) (lf 88520215904270) (lf 12416622761) (lf 12416622761)) (node (lf 5973385289) (lf 909818389160312852) (lf 5973385289) (lf 5973385289)) (node (lf 3359031) (lf 1062958370958917682) (lf 3359031) (lf 3359031))) (node (node (lf 85837127663781805736230924) (lf 7600770206279531741200) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 499761) (lf 945863684692525124) (lf 499761) (lf 499761)) (node (lf 1990851) (lf 7748371183765775745046) (lf 1990851) (lf 1990851)) (lf 3211639)) (node (node (lf 92919941079177) (lf 6862900449926877265948) (lf 92919941079177) (lf 92919941079177)) (node (lf 7969930299079227113608) (lf 693631311247785996) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846332147) (lf 1125984577425588250) (lf 16846332147) (lf 16846332147)) (lf 954870333587488792))))) (node (node (node (node (node (lf 1597573) (lf 89620399194136) (lf 1597573) (lf 1597573)) (node (lf 12416524455) (lf 8043492070646436053020) (lf 12416524455) (lf 12416524455)) (node (lf 181425459019851) (lf 738667308058443788) (lf 181425459019851) (lf 181425459019851)) (node (lf 2007157) (lf 1062934181702942746) (lf 2007157) (lf 2007157))) (node (node (lf 7527046286980976582788) (lf 954857689941966892) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11879702673) (lf 9297996769550045495326) (lf 11879702673) (lf 11879702673)) (node (lf 14027399313) (lf 78068681359374) (lf 14027399313) (lf 14027399313)) (node (lf 3350935) (lf 9224471005331995918372) (lf 3350935) (lf 3350935))) (node (node (lf 2080579607) (lf 109962102505544) (lf 2080579607) (lf 2080579607)) (node (lf 67624059232299) (lf 90162369667092) (lf 67624059232299) (lf 67624059232299)) (node (lf 8120901657) (lf 1125991174495322132) (lf 8120901657) (lf 8120901657)) (node (lf 3506491) (lf 1062960569982206002) (lf 3506491) (lf 3506491))) (node (node (lf 103364831715468) (lf 6346436645261274316816) (lf 103364831715468) (lf 103364831715468)) (node (lf 96718788214909369626001440) (lf 1062964971585765458) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 892997) (lf 7231871356900223533078) (lf 892997) (lf 892997)) (lf 3424633))) (node (node (node (lf 1188972293469110281) (lf 963859940924637212) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 33538124898341) (lf 8043618171436002656284) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912724082885) (lf 1062926485121482764) (lf 114912724082885) (lf 114912724082885)) (node (lf 205616661053494) (lf 747687700915863588) (lf 205616661053494) (lf 205616661053494))) (node (node (lf 96217938911371) (lf 963877534318641198) (lf 96217938911371) (lf 96217938911371)) (node (lf 93091568025198314593337380) (lf 8043591158634331406380) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762089264516544363790356) (lf 9224281842053018107918) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3326223) (lf 9224263840848648126502) (lf 3326223) (lf 3326223))) (node (node (lf 48929945329673) (lf 113260637388878) (lf 48929945329673) (lf 48929945329673)) (node (lf 1126004373065261210) (lf 88520752775190) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626072629275) (lf 137447141163028) (lf 67626072629275) (lf 67626072629275)) (node (lf 3342663) (lf 7748542345840383574084) (lf 3342663) (lf 3342663))) (node (node (lf 720663361889681550) (lf 7527172381168909221904) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1613893) (lf 882780298318872584) (lf 1613893) (lf 1613893)) (node (lf 16846250187) (lf 1098960780235522070) (lf 16846250187) (lf 16846250187)) (lf 734170311808974864))) (node (node (node (lf 900812294652559497) (lf 927831144039825438) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1062946280693858444) (lf 6862945487022662680606) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232104534087) (lf 738668406630416398) (lf 52232104534087) (lf 52232104534087)) (node (lf 16980598971) (lf 1125990074983727140) (lf 16980598971) (lf 16980598971))) (node (node (lf 82209907429036952849072140) (lf 981883685752750132) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 65424633258007) (lf 9298113888429124780108) (lf 65424633258007) (lf 65424633258007)) (node (lf 65427317907479) (lf 738675003700232212) (lf 65427317907479) (lf 65427317907479)) (node (lf 3490077) (lf 137447141163050) (lf 3490077) (lf 3490077))) (node (node (lf 2080612379) (lf 119857707155546) (lf 2080612379) (lf 2080612379)) (node (lf 12685107357) (lf 945846087204503585) (lf 12685107357) (lf 12685107357)) (node (lf 6241869853) (lf 1098989367538040852) (lf 6241869853) (lf 6241869853)) (node (lf 3457359) (lf 9003074066341757288518) (lf 3457359) (lf 3457359))) (node (node (lf 29140078370853) (lf 6198817661073102192664) (lf 29140078370853) (lf 29140078370853)) (node (lf 179226167279687) (lf 891787497708077064) (lf 179226167279687) (lf 179226167279687)) (node (lf 1080994218401956012) (lf 9002956946363166375958) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 918823943845543952))) (node (node (node (lf 95117487743115) (lf 927833893154439208) (lf 95117487743115) (lf 95117487743115)) (node (lf 11745419407) (lf 6641611579735509680158) (lf 11745419407) (lf 11745419407)) (node (lf 5436465225) (lf 7748308128972945932302) (lf 5436465225) (lf 5436465225)) (node (lf 139105067180221) (lf 7748524313849688014884) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 417813) (lf 1135007172595253302) (lf 417813) (lf 417813)) (node (lf 3825655849) (lf 882782497342234636) (lf 3825655849) (lf 3825655849)) (node (lf 1108004270019068102) (lf 891802890870751252) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3506473) (lf 1126029657402867754) (lf 3506473) (lf 3506473))) (node (node (lf 120409073901723) (lf 6420169578360718196752) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325103) (lf 115459526115370) (lf 12819325103) (lf 12819325103)) (node (lf 761889) (lf 693636809342795798) (lf 761889) (lf 761889)) (lf 3490145)) (node (node (lf 95668787273890) (lf 7600833261072361553944) (lf 95668787273890) (lf 95668787273890)) (node (lf 110514274869385) (lf 738667307118788620) (lf 110514274869385) (lf 110514274869385)) (node (lf 13577380161132188794928) (lf 7453232287984164061210) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 783715955561054232)))) (node (node (node (node (lf 9463472261) (lf 756694358065217564) (lf 9463472261) (lf 9463472261)) (node (lf 12416524453) (lf 6420241642551826022428) (lf 12416524453) (lf 12416524453)) (node (lf 8634058124478226456770) (lf 7748371178268217606156) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 66528305913909) (lf 7748515301152875118618) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 43433863553039) (lf 1080958479508570156) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879653521) (lf 8855419026968287068190) (lf 11879653521) (lf 11879653521)) (node (lf 50033618231379) (lf 1125977980355821582) (lf 50033618231379) (lf 50033618231379)) (node (lf 3514795) (lf 882796790993535014) (lf 3514795) (lf 3514795))) (node (node (lf 47832447049751) (lf 954875284275494988) (lf 47832447049751) (lf 47832447049751)) (node (lf 32439015923739) (lf 8657453076) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564368585) (lf 111055640805396) (lf 14564368585) (lf 14564368585)) (node (lf 3440961) (lf 1062964968028782642) (lf 3440961) (lf 3440961))) (node (node (lf 52228882915351) (lf 6420241635954756255760) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564833) (lf 630578715964833800) (lf 1564833) (lf 1564833)) (node (lf 565285) (lf 9076545764274534137878) (lf 565285) (lf 565285)) (lf 3539321))) (node (node (node (lf 92918464454789) (lf 1134996726765027356) (lf 92918464454789) (lf 92918464454789)) (node (lf 59927477723179) (lf 7527172387765978988572) (lf 59927477723179) (lf 59927477723179)) (node (lf 112713566560397) (lf 909804095509250060) (lf 112713566560397) (lf 112713566560397)) (node (lf 135805928128694) (lf 7748380198661611896868) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 783713206245908618) (lf 1080971124630487086) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 103366442524836) (lf 7527172396562072010796) (lf 103366442524836) (lf 103366442524836)) (node (lf 134704470319301) (lf 693636807732150292) (lf 134704470319301) (lf 134704470319301)) (node (lf 3457297) (lf 9002956955159259398182) (lf 3457297) (lf 3457297))) (node (node (lf 84628054252200188107210760) (lf 981901277938794580) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094124085) (lf 88521021210650) (lf 4094124085) (lf 4094124085)) (node (lf 138003407855819) (lf 1062957271447273492) (lf 138003407855819) (lf 138003407855819)) (node (lf 3539273) (lf 9002956971651933814852) (lf 3539273) (lf 3539273))) (node (node (lf 1318945) (lf 7896161305839299887120) (lf 1318945) (lf 1318945)) (node (lf 1459212463857270853) (lf 1062924286098046984) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 68727060930637) (lf 7748515298953851863062) (lf 68727060930637) (lf 68727060930637)) (lf 734173610343907344))) (node (node (node (lf 10403045515) (lf 963877533244899358) (lf 10403045515) (lf 10403045515)) (node (lf 1433647) (lf 8043537107742221467678) (lf 1433647) (lf 1433647)) (node (lf 114912858300615) (lf 891790796242714638) (lf 114912858300615) (lf 114912858300615)) (node (lf 138005018534075) (lf 945846087204618276) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 97316511015053) (lf 1135006073083625524) (lf 97316511015053) (lf 97316511015053)) (node (lf 135802102669479) (lf 725156514947497992) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151126) (lf 882790193923571732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3440927) (lf 1098986069003108394) (lf 3440927) (lf 3440927))) (node (node (lf 6107144219) (lf 5756068777307456864272) (lf 6107144219) (lf 6107144219)) (node (lf 16980091061) (lf 1098968479837356068) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 1098993765584617492) (lf 8389369933) (lf 8389369933)) (node (lf 3424599) (lf 8707809069770579001418) (lf 3424599) (lf 3424599))) (node (node (lf 6641602578041397330052) (lf 6862900447727854010392) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 117661167575234) (lf 1098953083654127624) (lf 117661167575234) (lf 117661167575234)) (node (lf 16175161519) (lf 9224470997635414523926) (lf 16175161519) (lf 16175161519)) (lf 981874338628845584))) (node (node (node (lf 112709673787525) (lf 981877088682983464) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288719405) (lf 7379508364282998194206) (lf 3288719405) (lf 3288719405)) (node (lf 5436448785) (lf 693632411296284686) (lf 5436448785) (lf 5436448785)) (node (lf 139105000063164) (lf 7748542328248197529636) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 679959) (lf 954865386523361338) (lf 679959) (lf 679959)) (node (lf 8120639541) (lf 1062926485121409036) (lf 8120639541) (lf 8120639541)) (node (lf 1108004270018969750) (lf 1098968476816801812) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3260715) (lf 945863679390810162) (lf 3260715) (lf 3260715))) (node (node (lf 981886983818403978) (lf 8043483056850111528976) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12819292319) (lf 111061479538738) (lf 12819292319) (lf 12819292319)) (node (lf 1777873) (lf 7748326147769501958166) (lf 1777873) (lf 1777873)) (lf 3375473)) (node (node (lf 22542605918217) (lf 7600842268271616311320) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512009) (lf 882782497342128140) (lf 13490512009) (lf 13490512009)) (node (lf 16175177937) (lf 9224119719063502241818) (lf 16175177937) (lf 16175177937)) (lf 819744752580083736)))) (node (node (node (node (lf 13221601413) (lf 810737553593761820) (lf 13221601413) (lf 13221601413)) (node (lf 6789194545579406164104) (lf 9297933718055750565916) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8634058124478159274122) (lf 747674507313201164) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104664330421) (lf 7453376403172240179226) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1216014783430656015) (lf 819750800632234030) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 32439284441139) (lf 6641611587432091074604) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089988771796639938) (lf 1098956382189010958) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 3326217) (lf 1062940778772709414) (lf 3326217) (lf 3326217))) (node (node (lf 118209782210711) (lf 112161125761100) (lf 118209782210711) (lf 118209782210711)) (node (lf 94905178124558541550665770) (lf 108862456250388) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1794139) (lf 135247849406484) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 1126029657402867762) (lf 3547567) (lf 3547567))) (node (node (lf 86441664369572614550798358) (lf 7600833256674315042832) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1515697) (lf 639585915219591176) (lf 1515697) (lf 1515697)) (node (lf 16107765928) (lf 945838390623158294) (lf 16107765928) (lf 16107765928)) (lf 3277179))) (node (node (node (lf 92919001391241) (lf 878296495940796446) (lf 92919001391241) (lf 92919001391241)) (node (lf 130304007577765) (lf 8043708243428550230044) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323533) (lf 1125976880844259340) (lf 130306155323533) (lf 130306155323533)) (node (lf 13872528070710125068344) (lf 90163309264932) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 927837191354310794) (lf 819754099167117364) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 134153036538020) (lf 8043618184630142189620) (lf 134153036538020) (lf 134153036538020)) (node (lf 134154915848402) (lf 82466727706644) (lf 134154915848402) (lf 134154915848402)) (node (lf 3424537) (lf 9076897053841562697766) (lf 3424537) (lf 3424537))) (node (node (lf 119309428007063) (lf 116561319755860) (lf 119309428007063) (lf 119309428007063)) (node (lf 4094074925) (lf 90170758348836) (lf 4094074925) (lf 4094074925)) (node (lf 137453652033738) (lf 909835981346619412) (lf 137453652033738) (lf 137453652033738)) (node (lf 3260747) (lf 9076861041537218084932) (lf 3260747) (lf 3260747))) (node (node (lf 270353) (lf 6420169582758764707864) (lf 270353) (lf 270353)) (node (lf 7822338331541218279556) (lf 693629112761401352) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 68726792233005) (lf 7748524306153106620438) (lf 68726792233005) (lf 68726792233005)) (lf 878296495001272336))) (node (node (node (lf 24740957921293) (lf 1134996726899245086) (lf 24740957921293) (lf 24740957921293)) (node (lf 34637770743823) (lf 6862963501421172195358) (lf 34637770743823) (lf 34637770743823)) (node (lf 14027448463) (lf 1098956382188765198) (lf 14027448463) (lf 14027448463)) (node (lf 68727732019293) (lf 1125990074983792676) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 114908697043081) (lf 927841589735833654) (lf 114908697043081) (lf 114908697043081)) (node (lf 135801968320663) (lf 747686057956655112) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748119) (lf 1062934181702746132) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162407) (lf 1098987168514752554) (lf 3162407) (lf 3162407))) (node (node (lf 87421711769739) (lf 6420151563962208682000) (lf 87421711769739) (lf 87421711769739)) (node (lf 9298010295745849426076) (lf 882796797234806822) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6376087631) (lf 1108015258624950292) (lf 6376087631) (lf 6376087631)) (node (lf 3391835) (lf 9076897078030818508882) (lf 3391835) (lf 3391835))) (node (node (lf 810742502000967812) (lf 7822131139562495524888) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 40136939708425) (lf 9002893888271801679880) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925327) (lf 7231862351899992031258) (lf 1925327) (lf 1925327)) (lf 734172511369134104))) (node (node (node (lf 112710479093893) (lf 783720904101576748) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288703017) (lf 8043600158137004769310) (lf 3288703017) (lf 3288703017)) (node (lf 14027448525) (lf 9224065669270903930894) (lf 14027448525) (lf 14027448525)) (node (lf 2056383) (lf 9224281854147646013476) (lf 2056383) (lf 2056383))) (node (node (lf 1946361877) (lf 1080966176089964602) (lf 1946361877) (lf 1946361877)) (node (lf 12416639157) (lf 693632416597884942) (lf 12416639157) (lf 12416639157)) (node (lf 5973401673) (lf 91262820859924) (lf 5973401673) (lf 5973401673)) (node (lf 3457327) (lf 1126007667169984562) (lf 3457327) (lf 3457327))) (node (node (lf 85837127537679366701088780) (lf 6420178585559972954128) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564831) (lf 129753177489458) (lf 1564831) (lf 1564831)) (node (lf 1990891) (lf 7231862349700968775702) (lf 1990891) (lf 1990891)) (lf 3482023)) (node (node (lf 10920724719606218129416) (lf 6346391615862070296604) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 13490495625) (lf 1062926485121302540) (lf 13490495625) (lf 13490495625)) (node (lf 16175177937) (lf 909811792090578970) (lf 16175177937) (lf 16175177937)) (lf 918823944382414872)))) (node (node (node (node (lf 22541666230281) (lf 918823944650850332) (lf 22541666230281) (lf 22541666230281)) (node (lf 163831125213227) (lf 6862999529118679597084) (lf 163831125213227) (lf 163831125213227)) (node (lf 59928551710733) (lf 882782497342308364) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135041812513849524) (lf 8707809043382299934746) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 113809185431691) (lf 927837191689322542) (lf 113809185431691) (lf 113809185431691)) (node (lf 29140480991253) (lf 7527082324569524437036) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135158341) (lf 7748524301755060109326) (lf 64327135158341) (lf 64327135158341)) (node (lf 3326221) (lf 8707745999584586399782) (lf 3326221) (lf 3326221))) (node (node (lf 117659959230615) (lf 963883580894396494) (lf 117659959230615) (lf 117659959230615)) (node (lf 138001528610971) (lf 129753177489428) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626341195803) (lf 115454224252948) (lf 67626341195803) (lf 67626341195803)) (node (lf 3211591) (lf 8707755023276515573828) (lf 3211591) (lf 3211591))) (node (node (lf 105014032031895) (lf 7600842263873569800208) (lf 105014032031895) (lf 105014032031895)) (node (lf 1614019) (lf 738665108095533064) (lf 1614019) (lf 1614019)) (node (lf 16846266603) (lf 891795194289471510) (lf 16846266603) (lf 16846266603)) (lf 3473789))) (node (node (node (lf 756688309946753156) (lf 819744752982736926) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 130303739076749) (lf 8855419025868775440412) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062963875027697804) (lf 8707773006888699510796) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1702428837122097210) (lf 945846087204552740) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 26939175837705) (lf 927840490224205876) (lf 26939175837705) (lf 26939175837705)) (node (lf 65424767508519) (lf 8855419042361449857082) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254295) (lf 945838390622994452) (lf 65426915254295) (lf 65426915254295)) (node (lf 3375389) (lf 115454224252970) (lf 3375389) (lf 3375389))) (node (node (lf 972878685320454294) (lf 1080981571400237142) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8389107757) (lf 882795697723179044) (lf 8389107757) (lf 8389107757)) (node (lf 1126020317460381850) (lf 1107994367903711252) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3457357) (lf 8707809067571555745862) (lf 3457357) (lf 3457357))) (node (node (lf 1319057) (lf 7526974227183351070744) (lf 1319057) (lf 1319057)) (node (lf 1630279) (lf 747672308289945608) (lf 1630279) (lf 1630279)) (node (lf 132507057627309) (lf 7748542320551616135190) (lf 132507057627309) (lf 132507057627309)) (lf 819744752043212816))) (node (node (node (lf 1206988891270283277) (lf 819747502097350696) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 11879702695) (lf 7895981169550786134046) (lf 11879702695) (lf 11879702695)) (node (lf 13893165199) (lf 675618012249899022) (lf 13893165199) (lf 13893165199)) (node (lf 114852675792889672121417788) (lf 8707745998485074772004) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 7674638256168252850312) (lf 963877534855512118) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1107986675685179542) (lf 738667307118895116) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 135804116164807) (lf 747687700647411732) (lf 135804116164807) (lf 135804116164807)) (node (lf 3326247) (lf 1126010965704917034) (lf 3326247) (lf 3326247))) (node (node (lf 120407060603019) (lf 8043465042451602014224) (lf 120407060603019) (lf 120407060603019)) (node (lf 4228309039) (lf 3355787297) (lf 4228309039) (lf 4228309039)) (node (lf 6375989279) (lf 1126035154961088532) (lf 6375989279) (lf 6375989279)) (lf 3375457)) (node (node (lf 161631833489447) (lf 9297870665461944008728) (lf 161631833489447) (lf 161631833489447)) (node (lf 12101460473106039078920) (lf 639588116256112652) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 131957100495022) (lf 9002749782979330211866) (lf 131957100495022) (lf 131957100495022)) (lf 756694357796782104))) (node (node (node (lf 7526974222789667537028) (lf 837764099630121004) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7583703081) (lf 7822257243650597011486) (lf 7583703081) (lf 7583703081)) (node (lf 14027432137) (lf 7748371179367729233934) (lf 14027432137) (lf 14027432137)) (node (lf 1056889) (lf 9003074047650059616292) (lf 1056889) (lf 1056889))) (node (node (lf 46731190542357) (lf 918844288233209928) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622745) (lf 909815644944941070) (lf 12416622745) (lf 12416622745)) (node (lf 8120901717) (lf 945847186716147732) (lf 8120901717) (lf 8120901717)) (node (lf 3424567) (lf 1098987168514752562) (lf 3424567) (lf 3424567))) (node (node (lf 103914386186381) (lf 7822131135164449013776) (lf 103914386186381) (lf 103914386186381)) (node (lf 499745) (lf 1098986069003108385) (lf 499745) (lf 499745)) (node (lf 1990819) (lf 9002749780780306956310) (lf 1990819) (lf 1990819)) (lf 3252619)) (node (node (lf 11342766245) (lf 7379409283991684235292) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 693631311784656908) (lf 1663051) (lf 1663051)) (node (lf 16443662547) (lf 882790193923768346) (lf 16443662547) (lf 16443662547)) (lf 963859940656201752))))) (node (node (node (node (node (lf 1335435) (lf 1134996726496591896) (lf 1335435) (lf 1335435)) (node (lf 11342766217) (lf 8855148809891132719132) (lf 11342766217) (lf 11342766217)) (node (lf 120410416455883) (lf 7231862344203410636812) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727597867093) (lf 1098962979258777626) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1171471) (lf 963864889196724268) (lf 1171471) (lf 1171471)) (node (lf 11879686313) (lf 8043681222930297585694) (lf 11879686313) (lf 11879686313)) (node (lf 16174948497) (lf 891790796242894862) (lf 16174948497) (lf 16174948497)) (node (lf 3416479) (lf 91262820892710) (lf 3416479) (lf 3416479))) (node (node (lf 30238650343447) (lf 1135017068199903304) (lf 30238650343447) (lf 30238650343447)) (node (lf 67624059232283) (lf 2818842644) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564384981) (lf 3355787284) (lf 14564384981) (lf 14564384981)) (node (lf 3350935) (lf 1098989367538040882) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 6420223621556246741008) (lf 1302559) (lf 1302559)) (node (lf 1564861) (lf 1098993765584617505) (lf 1564861) (lf 1564861)) (node (lf 892965) (lf 7305658333195195957270) (lf 892965) (lf 892965)) (lf 3449251))) (node (node (node (lf 1188989886728896521) (lf 981874339434151964) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 24741897609229) (lf 8855274910680699322396) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323595) (lf 1125976880844193804) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577880279) (lf 747687701452734500) (lf 16577880279) (lf 16577880279))) (node (node (lf 113810124955787) (lf 981880387217866798) (lf 113810124955787) (lf 113810124955787)) (node (lf 93091568025198314593222676) (lf 8855247897879028072492) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400518164) (lf 9002956941965119864846) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3375377) (lf 7748542329347709157414) (lf 3375377) (lf 3375377))) (node (node (lf 84626873552489231146975240) (lf 1135020366734786638) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 137451571470490) (lf 909815645481811990) (lf 137451571470490) (lf 137451571470490)) (node (lf 104575551798932480008470554) (lf 891820483057057812) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3424585) (lf 8707773037675025088580) (lf 3424585) (lf 3424585))) (node (node (lf 855771900802187414) (lf 7822320286348798918672) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 46734412161093) (lf 891787497707831304) (lf 46734412161093) (lf 46734412161093)) (node (lf 1941613) (lf 1107967979624480790) (lf 1941613) (lf 1941613)) (lf 878285499884830736))) (node (node (node (lf 9597722763) (lf 954852741804097566) (lf 9597722763) (lf 9597722763)) (node (lf 1062952877965025420) (lf 7379454321087469649950) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 43435743043599) (lf 747675606019375118) (lf 43435743043599) (lf 43435743043599)) (node (lf 139105067163867) (lf 882795691481907236) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 82209907429036952849072136) (lf 981891933230809140) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 65424633159703) (lf 88520216551438) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 747682203089190932) (lf 65426780905495) (lf 65426780905495)) (node (lf 3522845) (lf 891820483057057834) (lf 3522845) (lf 3522845))) (node (node (lf 32437673631771) (lf 131952335061104) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091067) (lf 945846092506480676) (lf 16980091067) (lf 16980091067)) (node (lf 6241820749) (lf 1107996566926999572) (lf 6241820749) (lf 6241820749)) (node (lf 3391829) (lf 9076861042636729712710) (lf 3391829) (lf 3391829))) (node (node (lf 3557105701) (lf 6346391613663047041048) (lf 3557105701) (lf 3557105701)) (node (lf 179226167328839) (lf 909801896485994504) (lf 179226167328839) (lf 179226167328839)) (node (lf 1135037413930401964) (lf 9076743922658138800150) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 927831143100301328))) (node (node (node (lf 112709673787531) (lf 954855490918711336) (lf 112709673787531) (lf 112709673787531)) (node (lf 12819226767) (lf 6862972508620426952734) (lf 12819226767) (lf 12819226767)) (node (lf 7583965263) (lf 9076473702282449567758) (lf 7583965263) (lf 7583965263)) (node (lf 139104664527037) (lf 8707755005684329529380) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 679957) (lf 900822190994817082) (lf 679957) (lf 679957)) (node (lf 3825655833) (lf 882782501436162060) (lf 3825655833) (lf 3825655833)) (node (lf 972895731106496662) (lf 909817289648668692) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3522857) (lf 1108019656671526954) (lf 3522857) (lf 3522857))) (node (node (lf 837756402579759242) (lf 6862891436130552741904) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12819325087) (lf 129753177489450) (lf 12819325087) (lf 12819325087)) (node (lf 729121) (lf 7231817313704694988822) (lf 729121) (lf 729121)) (lf 3514795)) (node (node (lf 100066833784994) (lf 7822194189957278826520) (lf 100066833784994) (lf 100066833784994)) (node (lf 14027399367) (lf 747674506507747340) (lf 14027399367) (lf 14027399367)) (node (lf 1657395039200477232) (lf 7748380193164053757978) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 878297595049787416)))) (node (node (node (node (lf 11074084997) (lf 774708756574732316) (lf 11074084997) (lf 11074084997)) (node (lf 11342749833) (lf 6641602571436743295004) (lf 11342749833) (lf 11342749833)) (node (lf 8043708269824413548682) (lf 8707601870102859120652) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 68727329169461) (lf 8707745992987516633114) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 43433863667727) (lf 94568939716652) (lf 43433863667727) (lf 43433863667727)) (node (lf 16174686377) (lf 981871588239163422) (lf 16174686377) (lf 16174686377)) (node (lf 120410953392339) (lf 882783596854001678) (lf 120410953392339) (lf 120410953392339)) (node (lf 3547567) (lf 891803990382493734) (lf 3547567) (lf 3547567))) (node (node (lf 100615985504407) (lf 963882481382768716) (lf 100615985504407) (lf 100615985504407)) (node (lf 67623924949035) (lf 107756703195156) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564368537) (lf 115454224187412) (lf 14564368537) (lf 14564368537)) (node (lf 3473729) (lf 1098993765584617522) (lf 3473729) (lf 3473729))) (node (node (lf 34636696870927) (lf 6641602564839673528336) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548473) (lf 6051162634893771505672) (lf 1548473) (lf 1548473)) (node (lf 16174882985) (lf 9224119716864478986262) (lf 16174882985) (lf 16174882985)) (lf 3187075))) (node (node (node (lf 110510650499205) (lf 756694358199435294) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926403964941) (lf 7822338307344378200092) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886871693) (lf 945832893065084940) (lf 130305886871693) (lf 130305886871693)) (node (lf 13872528070710259515480) (lf 8707610890496253411364) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 927828394321764490) (lf 95668451344430) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1098981675520925860) (lf 9298113870836938735660) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134704738771141) (lf 738672804676943892) (lf 134704738771141) (lf 134704738771141)) (node (lf 3490065) (lf 9076743931454231822374) (lf 3490065) (lf 3490065))) (node (node (lf 84628054252200188107194376) (lf 981901280086278228) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4094124077) (lf 891797393312587802) (lf 4094124077) (lf 4094124077)) (node (lf 120410684874907) (lf 1098986069003108372) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162443) (lf 9076743947946906239044) (lf 3162443) (lf 3162443))) (node (node (lf 270367) (lf 5829873772398985314328) (lf 270367) (lf 270367)) (node (lf 117111747322053) (lf 1098953083653881864) (lf 117111747322053) (lf 117111747322053)) (node (lf 68727060930605) (lf 8707745990788493377558) (lf 68727060930605) (lf 68727060930605)) (lf 878288798419763216))) (node (node (node (lf 13624270987) (lf 981874339568369694) (lf 13624270987) (lf 13624270987)) (node (lf 26941189349391) (lf 9297915704756752678942) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027448523) (lf 909805195020632078) (lf 14027448523) (lf 14027448523)) (node (lf 138004481663163) (lf 1062939679261081636) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 114908697059469) (lf 837769597188259894) (lf 114908697059469) (lf 114908697059469)) (node (lf 135802102669463) (lf 630578723279699976) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215052822) (lf 891797393312530452) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3473695) (lf 1126007667169984554) (lf 3473695) (lf 3473695))) (node (node (lf 50031738724379) (lf 5829855753602429288464) (lf 50031738724379) (lf 50031738724379)) (node (lf 12684992669) (lf 1125990074983677985) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 1108000964973576212) (lf 6241755165) (lf 6241755165)) (node (lf 3473751) (lf 9002956974950468698186) (lf 3473751) (lf 3473751))) (node (node (lf 810742502202319010) (lf 7379409281792660979736) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 117661570228418) (lf 1107960283043086344) (lf 117661570228418) (lf 117661570228418)) (node (lf 1974479) (lf 9224480004834669281302) (lf 1974479) (lf 1974479)) (lf 1080953530431176720))) (node (node (node (lf 95118293082253) (lf 981891932425502760) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719401) (lf 7600869293167915466782) (lf 3288719401) (lf 3288719401)) (node (lf 7583965257) (lf 7305604285601620901902) (lf 7583965257) (lf 7583965257)) (node (lf 139104597409980) (lf 8707773020082839044132) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 417819) (lf 963872585778118714) (lf 417819) (lf 417819)) (node (lf 3825541145) (lf 1125988426924900364) (lf 3825541145) (lf 3825541145)) (node (lf 1108003719927611542) (lf 1107975676205760532) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3309867) (lf 1062957271447273522) (lf 3309867) (lf 3309867))) (node (node (lf 981886983952621706) (lf 702640714760290320) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1564855) (lf 115454224252961) (lf 1564855) (lf 1564855)) (node (lf 1777825) (lf 9076491721079005593622) (lf 1777825) (lf 1777825)) (lf 3408241)) (node (node (lf 31338833174537) (lf 8043618169236979400728) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027399365) (lf 891789696731086860) (lf 14027399365) (lf 14027399365)) (node (lf 16175177905) (lf 84665751126042) (lf 16175177905) (lf 16175177905)) (lf 837759151089598488)))) (node (node (node (node (lf 13221798021) (lf 819744752848519196) (lf 13221798021) (lf 13221798021)) (node (lf 32438747504683) (lf 6715398554930970476572) (lf 32438747504683) (lf 32438747504683)) (node (lf 1679437) (lf 8707610877302113878028) (lf 1679437) (lf 1679437)) (node (lf 138554908754132) (lf 7748524308352129875994) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 1216014783430770703) (lf 837765199141748782) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1378133375436881971) (lf 6715425585324827770924) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1089990970819895490) (lf 7748515294555805351950) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 3178765) (lf 1098969576328544294) (lf 3178765) (lf 3178765))) (node (node (lf 100066162573463) (lf 1135019267223158860) (lf 100066162573463) (lf 100066162573463)) (node (lf 94905178124558541550665754) (lf 111061479538708) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626206978123) (lf 107756703334420) (lf 67626206978123) (lf 67626206978123)) (node (lf 3178821) (lf 1108019656671526962) (lf 3178821) (lf 3178821))) (node (node (lf 86441664369572614550798350) (lf 7822194185559232315408) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1515681) (lf 639585917232857096) (lf 1515681) (lf 1515681)) (node (lf 1638568) (lf 1107967979624415254) (lf 1638568) (lf 1638568)) (lf 3375485))) (node (node (node (lf 110511187435657) (lf 783715955963707422) (lf 110511187435657) (lf 110511187435657)) (node (lf 130304007577741) (lf 8043735265026314502172) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 7748515293456293724172) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056315) (lf 882795691481841700) (lf 2056315) (lf 2056315))) (node (node (lf 1187857) (lf 837768497676632116) (lf 1187857) (lf 1187857)) (node (lf 1098981675520925860) (lf 9297996781644673400884) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134154714497220) (lf 882787994900283412) (lf 134154714497220) (lf 134154714497220)) (node (lf 3473689) (lf 107756703334442) (lf 3473689) (lf 3473689))) (node (node (lf 119309428007049) (lf 1135023665269669972) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094074909) (lf 90163309215777) (lf 4094074909) (lf 4094074909)) (node (lf 120410617757850) (lf 945864778902454292) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293515) (lf 9224471022924181962820) (lf 3293515) (lf 3293515))) (node (node (lf 1319071) (lf 6641530511643681980440) (lf 1319071) (lf 1319071)) (node (lf 918844288368394372) (lf 6125057697579801018376) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 130307900154029) (lf 9002902903167637831702) (lf 130307900154029) (lf 130307900154029)) (lf 783715955024183312))) (node (node (node (lf 42333143965709) (lf 1135014319085289502) (lf 42333143965709) (lf 42333143965709)) (node (lf 34637770711055) (lf 7379472335485979164702) (lf 34637770711055) (lf 34637770711055)) (node (lf 13893198023) (lf 1107963581577723918) (lf 13893198023) (lf 13893198023)) (node (lf 114852675792889672658419804) (lf 7305793448880598712356) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6493974569610265067656) (lf 927848737836482614) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 855785096552431766) (lf 88519813185544) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 135804250415303) (lf 1098962979258581012) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211559) (lf 1126008766681628714) (lf 3211559) (lf 3211559))) (node (node (lf 102815008792731) (lf 6641512492847125954576) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341815) (lf 891803996489564198) (lf 4228341815) (lf 4228341815)) (node (lf 6376087583) (lf 1126029657402867732) (lf 6376087583) (lf 6376087583)) (node (lf 3490139) (lf 9224480056511715786868) (lf 3490139) (lf 3490139))) (node (node (lf 1368103) (lf 7895918115857467949080) (lf 1368103) (lf 1368103)) (node (lf 48933166964745) (lf 5682236762817187397644) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925295) (lf 7305649328194964455450) (lf 1925295) (lf 1925295)) (lf 878287699444989976))) (node (node (node (lf 112711552835717) (lf 810742501865848876) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288702993) (lf 7379535385880762466334) (lf 3288702993) (lf 3288702993)) (node (lf 14027448521) (lf 738668407033200654) (lf 14027448521) (lf 14027448521)) (node (lf 2023615) (lf 8707809048879858073636) (lf 2023615) (lf 2023615))) (node (node (lf 3556974613) (lf 102265521111098) (lf 3556974613) (lf 3556974613)) (node (lf 12416639145) (lf 738678859104550926) (lf 12416639145) (lf 12416639145)) (node (lf 8120901719) (lf 882796790993436692) (lf 8120901719) (lf 8120901719)) (node (lf 3277107) (lf 909835981346619442) (lf 3277107) (lf 3277107))) (node (node (lf 85837127663781805736280084) (lf 6641539514444890226704) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516129) (lf 134151224066098) (lf 516129) (lf 516129)) (node (lf 1925315) (lf 7305649325995941199894) (lf 1925315) (lf 1925315)) (lf 3506545)) (node (node (lf 97318121824421) (lf 6420178592157042720796) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027399305) (lf 1098955282677137420) (lf 14027399305) (lf 14027399305)) (node (lf 16175177905) (lf 945840589646413850) (lf 16175177905) (lf 16175177905)) (lf 927831143637172248)))) (node (node (node (node (lf 40133852274697) (lf 927831143905607708) (lf 40133852274697) (lf 40133852274697)) (node (lf 163831125229611) (lf 8043591149838238384156) (lf 163831125229611) (lf 163831125229611)) (node (lf 100344237589254090412032012) (lf 891789696731267084) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 138554908508340) (lf 9002956948562189631514) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 96217938927759) (lf 954858789453594670) (lf 96217938927759) (lf 96217938927759)) (node (lf 64324987412517) (lf 7600869300864496861228) (lf 64324987412517) (lf 64324987412517)) (node (lf 46734814781461) (lf 8707754993589701623822) (lf 46734814781461) (lf 46734814781461)) (node (lf 3211535) (lf 9002893904764476096550) (lf 3211535) (lf 3211535))) (node (node (lf 117659959279767) (lf 963883583041880142) (lf 117659959279767) (lf 117659959279767)) (node (lf 104466222637210) (lf 134148203487252) (lf 104466222637210) (lf 104466222637210)) (node (lf 67626072694859) (lf 129749620244500) (lf 67626072694859) (lf 67626072694859)) (node (lf 3227975) (lf 9002902928456405270596) (lf 3227975) (lf 3227975))) (node (node (lf 105014032031887) (lf 7600869285471334072336) (lf 105014032031887) (lf 105014032031887)) (node (lf 1630403) (lf 747672307484491784) (lf 1630403) (lf 1630403)) (node (lf 15906726091) (lf 909809593067388950) (lf 15906726091) (lf 15906726091)) (lf 3506557))) (node (node (node (lf 900803498022609028) (lf 837759151492251678) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 130304812884109) (lf 981870488727535644) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062962225558880396) (lf 8707809035685718540300) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16980599027) (lf 1062939679261016100) (lf 16980599027) (lf 16980599027))) (node (node (lf 44531361882121) (lf 954862087988478004) (lf 44531361882121) (lf 44531361882121)) (node (lf 34638307680295) (lf 981886981401952314) (lf 34638307680295) (lf 34638307680295)) (node (lf 65426781003847) (lf 1062931982679457812) (lf 65426781003847) (lf 65426781003847)) (node (lf 3391773) (lf 129749620244522) (lf 3391773) (lf 3391773))) (node (node (lf 7969822190145161576584) (lf 117658683899990) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107741) (lf 891802890870751265) (lf 8389107741) (lf 8389107741)) (node (lf 6241869909) (lf 1126008766681628692) (lf 6241869909) (lf 6241869909)) (node (lf 3539277) (lf 9002956972751445442630) (lf 3539277) (lf 3539277))) (node (node (lf 1351843) (lf 7600761203478323494936) (lf 1351843) (lf 1351843)) (node (lf 47834058006599) (lf 74770146476040) (lf 47834058006599) (lf 47834058006599)) (node (lf 139104127393965) (lf 9002920917566147346454) (lf 139104127393965) (lf 139104127393965)) (lf 837759150552727568))) (node (node (node (lf 1207006484530069517) (lf 837761900606865448) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 11879702671) (lf 8043555122140730982430) (lf 11879702671) (lf 11879702671)) (node (lf 936862535504150670) (lf 675618012786769934) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 114852675792886373586534460) (lf 9002893903664964468772) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 7674638256168252833928) (lf 981884785264377910) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1107989974220062870) (lf 747686058225090572) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 118211661586583) (lf 90162772344852) (lf 118211661586583) (lf 118211661586583)) (node (lf 3408169) (lf 1098993765584617514) (lf 3408169) (lf 3408169))) (node (node (lf 120409073885339) (lf 9297843639466133225488) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228309023) (lf 10804936746) (lf 4228309023) (lf 4228309023)) (node (lf 1056863) (lf 6051225692985136201750) (lf 1056863) (lf 1056863)) (lf 3408225)) (node (node (lf 161631833538599) (lf 6641602569237720039448) (lf 161631833538599) (lf 161631833538599)) (node (lf 114912455614661) (lf 8707502790911056789516) (lf 114912455614661) (lf 114912455614661)) (node (lf 1974385) (lf 9224110711864247484442) (lf 1974385) (lf 1974385)) (lf 878294296514854936))) (node (node (node (lf 7527046280383705464964) (lf 900814494413422636) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7583703057) (lf 8043618172535514284062) (lf 7583703057) (lf 7583703057)) (node (lf 16174948557) (lf 8707601871202370748430) (lf 16174948557) (lf 16174948557)) (node (lf 1056881) (lf 9076861023945032040484) (lf 1056881) (lf 1056881))) (node (node (lf 46732801155093) (lf 954873083104755784) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416524441) (lf 1062927584633036814) (lf 12416524441) (lf 12416524441)) (node (lf 5973385241) (lf 1062940778772611092) (lf 5973385241) (lf 5973385241)) (node (lf 3522871) (lf 1107994367903711282) (lf 3522871) (lf 3522871))) (node (node (lf 87971467575436) (lf 7895918111459421437968) (lf 87971467575436) (lf 87971467575436)) (node (lf 466993) (lf 909835981346619425) (lf 466993) (lf 466993)) (node (lf 1597603) (lf 9076536757075279380502) (lf 1597603) (lf 1597603)) (lf 3277175)) (node (node (lf 97318121824393) (lf 7600770212876601507868) (lf 97318121824393) (lf 97318121824393)) (node (lf 50033081294923) (lf 8707556834106585333772) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846348531) (lf 891797393312727066) (lf 16846348531) (lf 16846348531)) (lf 963877532842246168))))))
set_option maxRecDepth 524288 in
private def p30582 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36e0de80da82ff06e40bf41838372060a208c3a1082106ae0db81aa834f06dc0d343b5873a0ed224ac3a30929124e1d184929eb319fc7ac43b3873a0eca1e6c39f07990f2e1cf83ca892f0e8c24b449987461262206c3a1081910561d08414828306ec0a0413b837604ea09ec1bb027907960e081e4881f0e8420744138742104a0f3c1c103cd07a60e081e883c707040f141d1837e07420e6c1bf0399073e0df81ce83ab06fc0ea41a5836e06920d4c1b7035141160de9058a0070e748014fbd83764112370c7870dc11c4e1c2856b1f7a1c4a841cdd320ca35ca384c709070942061c287150e2541fe0cd80aea0fb11741e7507b808e032c03f507983363faa832c04d20c941de25f851f1ed51bce3d186f2a0eb0e747ee50738c061602838c00d0f1d1a9638386a48d471d6c351506f805a002a3a7c7450eea1d3a3bfc52f08291dae3b5877e8f2b1dac3ca506d888e3df2835c525080941a6113821ca0cf066c08f5065833602d27becf7d03bd418e20e822f1f173e2c10e506181160234534505f803e09dc02a9012a0bb18442c04fed8cfe3fb20c2c56f0696061282dc28901b50866161830f03be3d7c10c5059890e0a4406e505786a619b27e9c4751fa54156006817ea0a711f42b945e78cfe179a828c1bb022206aa827c48501b5413630a866aa09706e40c250498512091a823c33f0cb9400e0089002a08b044c17c9032a0871424820c4770ae5402e1d3846b08453f2e2b5900b03311c2e19c867b04da16d47e5870b20711d660d88331029e05da369c1950a521d64369503f89f20424095503d836a015c2a7817aa07706c419d805502f540e633d85490c1e197a81bc29f05463462356c2f30a0a15ac356812aa06b012c20750338a1604f236ec6dd03b940c617881f4a05f03f42a59008a05b1ddc357c7670d5d40ae13f847301893e4e2a08f92a053137c08c502783660bcc282812b201e18d2812c551067e197c0bb90238f3e1b163b386c4a04317e42c0470b8f321c2a80fc39f0b0140761d784408d1f1a3c36950198362406280dc4fd03620bcc07e9019825e1afc0bb4ff1867e154432d8ff10c61166601a8598a02f07c435b86e38eea1b8a804c1b320111c361c2812d0e1a1ad63c386b4a02b1c341c2469f8d3e0252809c1b3025e032435a87870d551bfe34786fe8df71e8c37d501185e618c4097900f8f161ae63b386b8a01b013c0054ff58c123fd2805c6c90eb91ab635a87870ec11a2e34586ac8eb31a3c3ac46c98f461b22804c12f0d7e05ea3bdc7910ef5401e032800a83a706fc0e950058ad618d43448760a0070fd41db46b18d1e1ac2800c1fd0b251afe35f879b0d651dce34587729fff1e24394c7750e513ff6009800a9ff7070c15b46e78d1e1b9a7fcc05100153fde2c681f48daf1b5c38d45e984fe11cc2f44ff58672197a7f9c33f0aa218d432f8ff18f061e663cd87988e331d6c38c4fef8bfa160235dc68f0d753fb613e85e89fd701340b74f7b833605a23c7c04900151b5601386d50d231e3c34846dd8dba3dec1e24fe989be0f3a7f3c04d00153f661b3816103513f2e1ae82e3070928567e38fca94232844199832f14292846508833d14550f3e1cf83ce9f4f11f47ec47859f4e05ea0adc15b00151d1e024807e830306e40c046f98ad61e143b046878ad61d1c25342a78d0e1be41534fe5870a1e143864fe383720d147f0c36307353eee1b58fba9f9b3f3429b4f5b872a0e247ad4fdf811a022c4e44fdd8bf616027edc281048d3f661d783fa9faf0fbc2b94f878a1a12d21f0c2531f0d0eee1ce847707c215cc203850d07753f561d7843a9fa7101c22f4fd193a602244f64fcf8e160e121f0c47707c215ca7e6c493092a180c29d4fcb83d208527e4c39d07713f1e0df81c104293f161ce83ba87c30f8422f4fc3873e002a681c2c11a053f06024807a9f7f13dc7d34fbd8d1e1da27ddc1e105ad1e1631986898d121e127d3c56b0d7e1e6c3af47659f4e05ca3a3c75f0f361d1a346c68d0eca15aa7dcc79b0df13ede1888eb69f6b16742e34fb38b3a17127d8c287069207241204faf8bfe16027d6c1c906920aba7d5c349050e0e6a09cc1bb0271068e0db81a29f5316742c04fa78d8a0e1434687109f4b3afc2c18ec09f47160c74a4b5196a20e6a7d0c363063d3e7e74285831d013e7668885831a253db62008f6d043904fe0dd8511027d3e6e0dd813e8d3f100434f87910e613e661ce85809f2f1a8438f477d9eba1cc2350c77d0d411c063d187009f2b16842c04f9387fe107a341c6a10d061b640ed43c9873e0f227c8c79b0d7d3e3e33f85e7070a1dcc3ba870e8f271df43c94f8d80120f3a3a5c7a30e951d063d187409f173db42014f898dd2086a7c3c6811f091c8e3ad87229f0b094c10f46f1808e3dca342c6850de13e0e2028f819eda087a38bc71707853dfe34286dc9efb1b741e38f7b8d0a1c927bcc7910d3d1cce3be87329eef0e8400a842d07753dd61f185909ee7005400546978f1e1a5a37bc76b0ded3dc6065804701613dbe39b84049edb1bbc39bc75b0e6d3dae2028f69878e1c5e38e87308daf1e3c38b46818dd21a0436b81da80c308c420e817100c13d9e023800a9ecb07ac2c9471d8f221c72375c77d0dd53d8e10f8f6183be3d7e3748f5d8f221b5a7adc1c104d13d66237827d0bcd) (ReplayFast.packedGroup 6 0x393416190dd05be1c7c39086eb0ed63f5c200840321be189216fc0970b0e38b42c28e5b167a39942c18e7921ba168472682c30bf63e64001901b0886111c63e82df0dd23d7438281df098e03bc1268d7b20ca376216fc0970b0e2cf47328e2d0b0a396c2c18e790bf616847cc800321ba406c2238c7d088639341618b470c423f5c201851521be0f141e88fc901de12bc6ec902709d6236c16ec2df07120b7286fc515088e31f422184c71af6409c0778dd89faf17ec2d08f990006105c7e283b7095e3f5a80dd01b0785437672682c30e621c747ae870503be0774263824d04a607ac6bd8c7d01de376483284430786436e1e88596a1a3105c20143c1802a168430183a307a20f041e284430976125425483af21a216042b98007090612142ee807f00fa0a0486cc34f048538b62c390ab012e38b42d0860307462ccc2c18e31095a160486ac00321673f247e283f320a50f061e883c121aa101259ec5850b0e2cf25a6c4ad1f912cf68598583169a2cf486c83cb079a114c2688572a1b30f9c1f58572969b180c1cf85a10b02000c1f183cb079a3f2422984d1095a2d32369c5570da542ce04b90b31cb5435e83a85831cf142ce04b85a1168e0e7c2d383fd0b0639e47ee83e32176000c1e583b708a642cc21e50d58a2a12ec86550d387ba1ca43b050d187320e4c0dc81bd04860212867c015076d43362568494a197180c24c40978b0a025a843c20503c9025e2c38097210d432610282cb03cd08b607380ed195d025e04b85870b0607042d0822ca18f168483a50c184ba42fe10081e4a16f05a40dc8572a10703cc7b9c0e71a2d1a8e35186ee8ef71a1410d46d185e61c4a1efc3df079510ce1f183ca857b00447e4422da0ea03cc7284097812e161c2c2908684471b441c24097a16e0af4076822f012e43042c390bf0b0616cc7b4822d01e631e46b98c05008e00540788dd30336088c10f86e90dde1c7439b83c5078e100c1e884430a2a0edc057807102d1088e0788b391ed231e418182230db63dcc1f98fd684471cdc20180f10a2a088a116cf69049a03cc63c8d73167239446028015045a1c741e283d11f920edc25784330ae508b6398840101e2110c11642bda16e025c860858701da420c374871d1eba1dec07890bf078a0f1c1e88443088e0af412690c6857b189416182bc9ee73dcc863c1db218b07ac2cb4f73849a3dca841c21d0436093412990bf01e23dce18180f318f235cc6e9822320ca14542218f6a8e0b1dec31242bda10631e2116d0651ba5088e6b990791ba5025e2c385a10c6e0f8c1e580f10886117486282531ee6087c10d8223045a16cc20087311ef23d7404a809703be06d41af82c3058e0af418b87050e021b44384855f03293dce1ce86ef0e6e10042c18417083a0edc00180151ee62fe2862c0f318f1430e12981dea18312ec85d84bf0b0e42fe0798e48a17b039c5f547458e8a1d8285dc3e3079942e61e883c4a16f161c0798e26a16b160c71850b3802a42c67e490af8a0e15ca856c5872157161471450a984a6086a853c1eb03a1429678f8ff31931428e0fd81cca1430c6c84c4f69888e3da4200509f809a42760cd80aca13707a40f2819f063b0bdc16d431b86360c7284cc5fb0b42194433a86630735425e15481f903a5425624080dc863b0c741cd50938c7e1602848c3532095423e3c187990cb5423612e81f703c9422e05c805ea11312fc2618d76a10f03cc7234b4d969a15ca7b9d0751ee63042842c69b0ddd3dce0248f72a0bf09940f25047849a086a81fc049002a0e7400550118b420e7c808502f8686091a813d06520f20934181821e9feb0e7c0df8ff4a04b005c0ea501b88020f4420b83b6a02306fc7ee43e587ca00fa805c41d08013fd6009878e9fe7111c1e34ff18bca1dcc3b046d3835e1b4a3c2c1b10f091d960d887649fbf11c482f4fd18cf63fc2356c1b30d593eee33d8ff29f5719f480847a385ee3eea3cdc4ff205d1e462a5901a8f0f06c4812477f9fbe3f423bac0510efd1da633e90268ecf06cc81f47638a8e402a3adc67b208d1d5e33e8ff48e2b0bec7d546358cfa18d2319c67d0c6518be33e862e82f306c40bc4177836205da0b9c1b102e505d60d8817482f706c40bd40c1836a0302061c1b5018518c633e86308cb319ec32c40c9836a0322062c1b50189178e33f85e28bc319fc2f0412f836604ba094c1b3025104ae0d9812a824f06cc093412d836604b232dc67b0cb5197e33d865e8caf19ec32b465d8cf619722f2c67f0bc91b1e38a86c68e571d9c3ab47078ece1caa368c7670da11a76383869c8d2b1c1c34a469b8eb61a6a3a2c7750e891cf63ba873c8deb1dd437a474d8f0e1d323a4c7870e911c9e3c387268dfb1e1c37e47558f361d5239dc79b0e751c0e3cd87028ea71e8c3a946938f221a4a2b5c7690ad51d863b1856a8ebf1d842b5475d8ebe15aa388c75d0ad50e1638883848e1f1c3c1c246f1873a1bc20cac1af0329065e0d78196818f06d40634199835e06627f6c46f1fd941560dc9054a0b706f482d504f837a413a819c1bb20650ee600b83b8a06b0e8481a505986863f6a81cc339207140ae0da902a8eb315143ac45e98cfe17a27d3c50d1f4d3f660db8fd89fab11f47ea4fad85f63eb206fc1bd01bd03660de80d881af06f406b40dd837a03721dbc39d076d)) (q (ReplayFast.packedGroup 6 0x154402d85b502f2408c32e5157821e04f28aac2790bc943a61b7862b0cf1284e21590e893230d442df866c92d325a402b805b132125a6509805912d1454e14880dea2a31424288811ca29f16847ee866ea29b0034825514b89c60f3a842c22f169a421410d51498c260d342c085a10cd9451e1f98596a28b14b43018496a19f10dc86751438bd616428a0c373227f17ac2ee513d810601f414480dca27717ac2e24205840a0b340f343299b4212746cd4327861e0c4c66542b5864e0e1c19442b3856a0e3c1594a2b829228aa89cc43d002a10e289bc22f043544d6298816894bf08bc7b64a5593ea297c0a78a54a267123c29b51318116022416f512f819600fa896c179225740ac894c68b0d85449e17985050c6644962f387730f11448e00b81d0a2430034382511f87a20f0a83fc04d20fd447627182d8a2372b040a38a40a233137c24c5117845e0b7a83dc00d20f54456028852f0825444e1e89111888e1c5a887c4bb0789443600781fb0085441e0079106a217412c0b3510980220eda7c0cf810801441e0fd81d0a20b166c2c042df85be1002881c39f038216027fec1bf1ff9440601780dea1ff1e643ae50fd8bd240b48154f6f9ede1bba87dc4070a6943e685d843a8e2f1c5c20050f383821bc2877c1fb03c943ae2cf804b085e1042874c59f08210dfe0da87610ebe1a2c35a80c706fe04ba873c017076d43961a7824686e30dc40d450e380760bfc0a050e18c0614c424b50dd87a21652716c1bf1c59436e0738ccca1b30a1406f469d8d3a1ce2853c7991f9d1df63be8400a14b0234063509986ce0c7a106c20d0c060e8c04281bf1f29420e29890caa02306fc2c04f3f858e317a653c221214d2e2622183c696f70d0418f470587461e3a2d9c3a31fcd0a4e1a48281073508368088293010a2e24382858521c62dec79f86db0db21cdc375821b043e088411785b30606329c201820d0412437279fc1df05863bb2653c1d10026437c8744705810a16840df839d002e41d487087050b063c3c16180ef03be387c36d87230e6e0f047f38ca69713168480880850b4e0ff45c48f3f2182435c13190f921c52e262d09011010a06fc2c190751d5a2e240fe908d002e07440e981e503ce0d2413182f5073540461498085037e1684808908321ce16142c19099000a3f7486c5099810a160c2c284bf077a436c0f5820d0412076c36d86d90e461cdc37580f10436087c2d983030806145484c90a51c2241e46d880e11a5d42660798b692131436e0e8822104361ba438e90db21c9439e04284bf0b4206fc1ce801701e241d42c180f31c0e439c374821b045e40fc61950e78e3a3fcc87950d58bf618543285083a0220a4c84180850b4206fc83a858321aa07f487750d5802e12fc0e8822104361ba438e8ff301e63a5c64a826521ad404686a90110b0a43aa86ec51521314046042901121b9435604285a1037e41d486a858321cd43e60fe81bf1fba002400281d303a2425c1a48fdb073615c40dc81bd087201f2841c585210543de27281189bc7127468042938526378a87ac2fd204f143c09e4de3849a378c12990270b0a43c677690ed81ca34aa874c013185d437e0728bf2a04f168404281bf073a005c83a8583194e3c3c0778fe71c3d378e04290d71bc63cfe2c28e9a9bc7021486b85a1037e41d42c18eac8e0b168404281bf20ea160c79f4293810a160c87880f3052616140788dfc852702142c2858321d2093486f84bf21e2435c6f190f501e6188487b8ef105260ae416390271b350a4e0df85a11fba1884382873121da06fc2d08fdd000a2da42008405083a14541498c28a1ef03cc64750f58b0a021486b80f31d19409e0cd9067022e142c2724de3897e168404281bf04a6111c7f98b551d3e03c438f8fdd1bc61ccc00284050a2a409c10485f38be6164a878c24d21ae16840df907521e243d407980f11c0d43d600b839d037e03cc879cfe7192943c612990ef81e63a5a874c5830b0a168486f90e921d543b6221906505ba13bc46e4293a04e08242f980cd04660a4a875c0f31dd143a604281bf20ea439e0798efca1cb12fc1e250dfa1be021480890e121c716142c18f2ca1c318941cf90bb07c60ee42838583171215ca86fc0852022435486ec5850b0643660798ef0a1af07f40f250d58c4a0e7c85d83e30772141c2c180f316ee15ca859c5dd052202c2813d0a120370834154c2a903a538b60098f6698fb03cc0738cf4969b08bc02f477b841e0fb42ca42df8ef61ce215ec0e519d1025e1fa82bc810b025c30183a305be07047ca4081810a00040404b3d801a010a3b5d0d900f9189622983e70795025e16f80970b0e18942c28e5a8c4b16840e0809721ad0f06223901a85bf161c59e8e2d05be16141e08e4709d7039467143c18c060e8c2d085810006160c1e082c31672394425690b2878316142c184eb169a0f04390876b18fa12ec31243c18c060f042018515092e409c2568e508783180c1d185a10b02000c2d38417083a3f141db84ad07823042813c603092e12b40728cec969b180c1d185a10b02000c398871d18fa12ec1e2870507a20b0c7238b4d1ca131f63018495219614c463e84ad1c8e3f5e0778dd498fb39445a3c0ef1bb913ae2d086031682395c73484ad21aa3e6216fc5830b0a38b459e8587012e396c7328b471cf2) (ReplayFast.packedGroup 6 0x19ec5658a23150906460db81bd12f206e44fd857100a6015c80e8a78831f06dc0de8979072e0e4c0c780530192007415b81c91489063e1c985710732092c22081c9075e16520c6c585163905460a88171836e16a453f8171157a06341b085d1156106360dc85a9144a06dc53f88f311e205c455e8a3d22360cfc2a881bb13de2afc28282f30d5606f44d181b714fe06b42e885cf15622aec138855d08d21c4a0c5d08f0c6905c60dd85a913de2afc35581b9144a06f44d181b714fe06b41c98171223619b433788f111e628120b8c27f0a0a0bcc19f8171032606440c683850d5e1ae41854171867e1544239827f0a0a0bcc389856b031e062c358902b02e21ab2355c5a911e223cc0db8a7f060e06e41c9867b1596453c88d45a9836e27644b681470b52141454745a9836e25b40a381bd13020cc44ec8397072616a4526801d04f60bbc51f8a8d08e62a3c3719013019203ec3558a730d121b8431a90310c0a3fea371c2ef04f600740db81b907260e64029805502e22954097824b0d6e070c3719030947f06f40db8981035a173c2e88a8b016629a4234906106b22b1c8f945a9836e25b40a389d90b520bcc5474a178ee6467a2d4c96d028e06dc4278851060e285c1ac835714d229d40f085d1151a28f454885a9072e0e3416c45a98ce216a45c54a3d872619b4511ca050cdd285e4b68147037a06dc4c08a1704e209fc8fb4a1792da051c0db8a8f12da051c0db89d9037a26040d68a170662405435a83850d5e286c543858f151a42043d0878d0726288c3378a3b8c0a18d2511c96d0662051c18381b7037247d4548875b0cb618242d7860514e63eb452a4a1b803e11c409781710191285e0db867d151d25b60dc896d148206e41c9866d0cde20a4413915e940b0e34320902123c925b60db81b9140a0d6c0de896d13b20ccc51f8a170a0a0bcc33d81b9072e06b41c990810f1a18d430286090562287a50bc27104fe286c2e88a3c8c571d7c3a684cc860f0e4c31b866d036e06e4183862b02a6053c31c8a0a8c5718dc1c686790c4206f40dc8a290c56285c0a4896708e611a451385cf144518ae3158654946b06f40db897904fe2a02514c1b703722a0c0a48a28945706dc0dc8a2a942f06f40db89790df311cc2348a810b9e29ea32ac1b7037206ec4dc8149139918ae28e851b035a1be2185d02b02e204aa183c637071a19e431083930cda06dc0dc8ac106220c1c18586550c561bee51f8147151d18ae4ec8621037a06b40dc867d05e6141431987810f121e3437d877321022d9c37c91f9028e15742ad818d12da28d451d82c904e2176c3158a16a3f306f40db8981233e09c48fbca8d0ba229a25b3c1bd036e2d9c0a38981233e11a454685cf15152d9e0de81b912da467c2348a3d0b9e28d232ac313072618dc33681b7037247d4520865516cd47d60a38551152127660db81b9037627640a389c28df319f417985050df12b060de81b7035a06e40dd8a7f13462b0451289ef157e19ec2a882f30a0a18cc3c4878b0ee6467c55e85cf15761574234868ca3e7031c8f8c68b0e1d28ae5158a84a3df47bc676849f1cbd47be24e84a119c547b60d881b5035e258401b89fca3d70bf48f4c50f0281479e0ac8182a3cb457c33c51e389ea15642b54b3d81b62cf406e51e180f2412a8efc28901bd47762578572a3b710ac20951d985aa45fa8ebc3cd08ee0f3a8eac3490559474e1a882810481474620984750829473e2ce85fb0cc219428e6c0110769472e828850b02220e2409e51c9848a22027bdc0011ef5471e2ba8498a38b10b420751c388ea180c86590af092d470626a8492a37f168c20a43b9873a0ee27b3c00d1ecd46f60fe8594a37706f40dc83930ae20e6421c8081048646e60de81b9002601f288ec397036e0e340dd8117223a04628dbc1b703760b5408b51b5837a06dc05751b3837a06dc22c80ae968716345a151b18b1a2cd2814c1b7037640a25c2c585170946be0bb81950d921af28d6c6b5202946ae19f865aa3530d641c24acd837a06ec0f5801d008a2b328d3c4e105b1028e23d80a2a34b004c11e81d4a21701340cd910aa0b70fb41e54249807a010c242905a848b09141c88248a3470bd40e951a1808600f428484850ae5467e13f84730bcd46762bd86170c360d3417d839aa3370e8c1cf850909c946660448361033108ee1cf83a108ee117a11cc50d0a0e0f3211ac23b046a0e6a119c23304720e6a826c34d2099465e0278459082146563cc86dea21b168c22d8410a1df0b440f44293a11a035a0fdc00f03f6441c877908d03a6098c8868292a32707ec00790d703a6441c8c8c1e706d60bd4149510d801e443417e81d2a21b00f4827910ca31f0dd40d4518d8c123692051c2850146036a8c5c64b0cf146261b78678a083005c7e290e70a1a41028c3c3cb22e60f3a8c2c1d505f607428c1c00f041607428c0c00f0416074a8bfc26503d145f60e8834903a545ee0fe81e6a2f30d2c04150a3801e428a8bbc52d219545d610381e4a2e71424829517186da04540d5516f888602dc058516d850e0d0c1cd516b83fa165a8b4c1bd0376003c0fd803ca2cf0c840b3516596d2458e2c68b388d33170c1a6866a8d271a4c34c51618a5a104a8aac5af22a9457e2d08fdca2bb1384300849489f303ec27c812aa2b70d5c1718fcea2b3))) (q (q (ReplayFast.packedGroup 6 0x127c84a479f893e12746a9472b8e561e7a35dc6bb0f41438e14e8bf6a19b07cc85bc6e70ef13a2614f829d1a25304e74482311825425624e8d12a11f14342878a669deb14cc20a4ecf85ea0ab2709cecf1c260c3477a5061819600f2820c0cb00f540c61ea83c28277142c09d4a05940a010280ed00500794056142839aa00b04e409e851100813fee28384b29fe30a2c148807e9fcb01ec84a80829fbf06e40de807a9f770d2c1a48fbb07220d2c1a480dd00f512e628384b8855f0d0415746538ca618f27e7c43901053eee041848100f53eb621485729f570f541e2431d83d20c740f24b8b97162a1a62ec36318b93e4e8e8857298bb0d940f44b8b8ada12e25bbcc5f18ba0c3462d4b6780fa0d3c03f4ac7958e315414e8c94963b1344581c3eb07992bbe0be839a847f059c29d4237847e08dc1cd4acb81ce3122563c29f05463122560c457230e104255fc3eb09b20f3255ec4d509292aee2968a272386105255ac3ed07992ac627183cc952314e40a84a8f8a160f22546c49d093e3152355c1b30d5505ae0d9816a82e306cc0b84a8b86c60b6a543c049216d197e1ab865e852711948f141fb852645a40fd4a83865a456a540d041082129fe2818fde8d5b19f43564a7d83663eaa4fcc47513f129ee2fe90cc94f30d0c3054a7785ee468a53ac1bf239129ce2d08fae89f30bac27c4a69867a4562533c00d225d1e1e33d878694ab118c7c9446d8a0a11b2520c551235528fe2cf91da947b012c8e24a358b3644fa515c2f922ad28a62cd9140944f16948b0477587461dd23adc5510eb528961a791e09447013c8d94a2186ea19e250fc375035528768b491929437121c8a94a1186d2462a505c51121c5282628a84bb0931281617f813c940311ec06d49fd86a219b24fdc5eb0b25073e15581ce93f311dc1db49ef87160e5416b49678a0218ca414c28104d11cee17e82b08e1f06cc1758fce8e1b004c11e81d08da309cc2f3465f865a0b8c387465585060dac0f082688c9f0e541c882ac8c17193c190446d85e618ca0b5c50505e61c320a8c1510c16473c236816b11e623c44f7416b82d611b40a88655036e051c30591cf10a2213c4f7465588da054430591cf037220a441389ee88db05ac236814f036e06ec0dc8153135e28241798505037a25840a8860b0c0a169c31a87890ee617a42f58a0688db0544305860502d6169c0de81b90caa28a428282f30da2259c32f846d144218d43c187890f321dcc2f48a270b7228ac2a1865688db06dc0dc89fb0aae06f44b3865505e6141433e81ad08da1504802465f836e06e436889fb0aae06f44b3816b0caa28a417985050cfa182c30281ad0a36197c510846d2009197e0b5851b036e06e436889fb0aae06f44b386551452141433e860b0c0a05442d381ad0e761e0c3c587990d1a11cc51385b90b7a28ac508865e8e7705ac32a8a2905e6141451d860a8da305ac32a8a2905e6141433e81510b4e06f40db81ad029215144bc89f9145627f4292851d0e7629e42dc86d115011cee23680570eba1cec21049fd836e06f44bc81510c16473c302816b0b4e06e431a87890ee617a454085b90b76020453c8a5500b22bba4fcc16b0caa28a4179850502a2182c30285a71f7527be1c686790df7166c810460b82d627bc1cb8393056205ac0db81b913fa1bec0a7815313f2182c50446fb836e06e437d860b14e6051c50f46fb836e06e437d49fd82d627f455f860b156927f60db81b91452182c5358149143927be0778b7693b306dc0dd81189347012c209496d8b3a17ac2c0863f0b811e6e2c785c48df3180426e84988dc7116c8df4641a04605e20b5c1b7037205ac3208b2c8da309fc2398ff08d5714143684641836e06e40b583ae8b53167c025842f08250ebe0728b02861712b4183c5fd092d0ade107803c849744a40644151836e06e40b58151160603945964193841e07420c8c2eb0f35063e12982de82e30bcc2828fe482a306440dc817102a2054c0de81b7029e25840c78a0708e619fc4058809035a0e4c0c9919f0eee1a342a1853f14162804336866f0c8241720e4c7990cb906460dc817102a2053c0a981b7101620241c9819106660cb450589f9229219ba0c8c15102e2054c0a781b7037215544ff85db13ee0d640dd89af14120bcc0de8961031e281c239827f035a3e3a0c7c17102a2053c0a981b7037206442aa818e832305c40a88153029e064c0c881b70372202c4048a3d14160ccc2a1867b037a25840dd89af060e06b4346875f0f3e1b94393865b039227f400f83dd074a282430281b7037215bc30384b91401072630281b70372202c4048a3d141606f44b081bb135e0e5c1c9858f141227cc304801d04f640c47fd89f8832706dc0dd81b9135e1414504419182a206dc0b88153029e06e40de896108d2063e2e789fe82a306f40db815112f21be40c981710caa28a428281b7037205444fd8545035a092c2b586bb0d621a343c582f3107e06f44bc8841039229ec0c785d1147a299c31a8a2b04e202343038a1b018a29f40c88a76849705440db81710aaa29ec0e4c5cf031f054451a81b7150205c432a8a290a0a0bcc0dc89fb0a8a20fc0de897910820c1c51e919f14561ddc3b7833f0d5e1e640c5875b0c0a181c30485ad0b5e29f45358a79031e29520c9c1b702a220fc42083070726) (ReplayFast.packedGroup 6 0x1c0418b8831038a2c145a782a1169617ec30c4831835e291c5218a4b01460f24524882f877e2ba41138b3e8f5f08840e681af061e18e459b81c5105e20c40ae8a4c8a530ed47de8069160e06d40d7801b12fe20d44ba904b07220d3c1a28353069625cc4bc898312ee14a428787af0022003c01884b312e2420c0e28b4f061e2cda3d7c1af036a25dc4b9836b0f5e1eb42b2838307020df40ae8fe713021954134863912e207340eb81c515ba1cae0f891950cb914a60d781b512ee260c3d787ad028615941be897d0c1e20e40ae89810c7214a4395865a82bb05740054839835e06d44bb898312fa183c008800f00622b944b881c5160a2d2c24f8b450bfa1872294c5650ac218e42468528906b0ed458381b5035e412c1a7834512e6085c4bc43b580d201240068b2900d20be41da883502fa2c1c0d681af01a63f8c1cd836b1676210410b8838967706bc5838049001a41c44248217106d20d6024800d10690ed603481b5035e01bc3d687af20e101a61da806902fe00340658b29836a06bc3d687af00152b96572822716752b76114822f15b90ed6034804702fd01a68838b29005601a4583817f00c6034c1da82f91fc606bc41a8217109320fc420800a906b06bc41943b5965205fc0698063220e00ac424834b076920ce419883500150ed6594817f220e00ac03180d3076a212617c81ad035e0e6c1b58848876b441c594802b02fe01c40698063006e06bc1c38353076a212641c883700150ed613481c1076a143c00583b7074612ca1dac1af076a3f8493a8b0f109248ea93ac3a324753f8691d857b0c392ca60bf81b5035e2ca47f08978965301a40068b07035e06d44b9821712ea19544b88181069625dc0e68b2880d306d40d7834f24e61eb43d78183001a01a40054aff96b6094c57f5107836606d40d7894f220e49ce1a7806f0305441e0da81af0366253c583856907060e040d6801b138e3f844e68217139219541b5828504d227140eb910707360d4c1a589dd139607140f886e10ee245542e889daa20f06bc0d989c7160e0bd488389cb16530714594830d166d49c61a2831ea4df085c4e44b7d81962df2936c00d005e00b458c8594a4d70564930d0550015460601e82f716b92e1e1a7914c96fb0db40d44b79890201c421e4b2f85ea460258fc1e505ad2c66243926096272c4c0718b2e961f2c3c5bc8b1909462e1a587cb1f161e12845be4b1f893a127c58f526986960ab2877c48108752d761a7839b050e2d72872c28721c941660ab8fe1868a3e825aec28900792c1e5ae80e5160d3ca61a5904a9d6306cc0d881b5035e26bc01589609d5b0bd47f042638a6e473a12ec26321dd080611a905883c7097410081e2994731cc651852519513aa675485210a463ca2754cf310a4a3c92753c01703a537966f28eb11bce14947534de59d52148c28f8de49d533aa46f64e9f880e14ea6f1cde31d363a7c2508cf69bc73ab46f18cfc9d5b128c24f8eaca4cf13bc2748509079549960d380aca4c7188c6bf52618522036a92fc5eb0b8a170492ec3510cd5496e2838f92a49b493430b5247a48e3f2292cc47708f2164292bc91714ea16bc489525583823a1c0728cf2a4a711fc23e8590826b04cc09a92518b2e493e2c8828f1f8d49361a682aca4970db416c5249856a0c841b38168a48f45cc7e24e8b86223a2a922c2fb0b2d490e45c88bd077e230a920c23110fd48fe21683b6a47b22ac43a85af116148ee0e0800aa30f12748c346dd87aa07b436e42d380260b4a7d7c1c11f5d2aee2d28abaa2430704890523988ce1b421f2c01107c9456e028915a9deb014477a4a8f8a222a3a91bc04b158148d62c28e66a46717ec2ce9102a463115c1e7522f890614241fd522d874207042d28fdca45706fc7d44a23841e003c0e948518312214222cc459144548a60e0900d874240327dac6611f69489e2c58ec0a1bb1c747ae83c321ba076a8adc5a522b53bd62d28ef486331c0418c52258b3e3afa911c5070c590b4e0e981d503f208ca130c2d304c207a231dc67b0c7548860f58594a43f168c810521d8bf2186290dc59f204148662fc8616a42f083c38652158a423b7279dc5231e75484e33085c0a42316342c48ddca41f1614904520d8b121634728520b8b123482904c5891e25481e20b85c6a40b0a3406e50dd83d64372901c2f705b148062c48e30a3ff162474151fd8b1233b28fdc59d1fb947e62c28d42a3ef163c2e451f58a6e05428f9c1fd03a147962fc91a2a3c7162464051e18b123a128edc5891a993b961888ee4a39311342b951c5844e3e2a8e1c74b099d46fe2c48d5a952316246a94323871a0e4c1918a909d53148475451b38d3207526f5c2c51bd541ce2d09072a3570ae408d4a238796288c1e751978bf2186a511ca2322e6465a4fec9fd0c31468e259861aa3270c3c6f65191a1ae07f40e9919103a12b062d18ac09bd735bc1608dea9c8b0c341888e449cd30a8473446ff8dfe1e328c5c34105613ffe3198fff07b510d621a8572a30f128c68751698a6616a28b0c38b0485411e1109046a2b714cc209515986d609a28abc3111dad454e148828f0081018620e80610d3a100a7b5c4471ed53f3e2b68fce8de71bcc12c514f861e087a8a4c46d2283403c096513f8d1211b2897c22f043944a61518f12a23700f48278042a12b)) (q (ReplayFast.packedGroup 6 0x26bc031836d20e206a2051c1b3036200cc3ea87d7035e26bc583806300d2002c0218655136a085c7ec89b880d306c40d981b524da2532031c1b1036600cc3ea81b5129a06bc4d787d7014202644df8063022a066c00589c1005e26ec1e483bf1625018e0d881b3006606d44a681af135e027c1b680690132018a034c1b1036600cc17a89b700d226cc17b89b1038a06d44a681af135e02643ea87d70f6a002a034c1b1036606d4019894d019601a41c780a280d300cc0d881b3035e26bc0da894d013e02641b680638faa1f5c8378b1e806701a41b68063014a0d2c0d682f5073605740c18155076a0a245839059006606cc0ad87da82bb2c1c034905906da0d2c0d682f5073600cc0d981b502ba2d7401e8283092505761a582f502b7003c15640a58066018c0348b070aca0e0c1c0837d036606d400d815d059a075c0e090a30fbe0d141a9815b0b92103c3d3895712a62564249895112be2b7405281c524d607c44ae86df0c720722207c5c902b61f7c1a2838f00d20db404f8b1f0336103a2e4c15b0fbe0d14166815d006601a458381b3036a07842498099005a1f6a0adc7df06a60d141c8815d059a428c0e081d7006601a41b68b07036606d40ad8655092600b43ed81550351056e03491710066018c583856507060e041be81b3036a006c88d8001000a49ac0ad895712a625644ae895112be2b740e286390e550b36031806906da1f0416685c90306066c16b45c9859a1f040ae803300d20db458381b3036a0d1416b819b081e1e9c3d28493014a4982207c15d006601a458381b3013e026482a87da859b0574019806300d20db458381b3036a45c43ef8391068a0d4c8ac8493035205540ac815b001e1f6a0adcb1901b6413c5008481081e0f242e482cd02b51f7e03487c102ba00cc031836d160e06cc0d687df03060e6c0aa914d06ee1ebc14287e3850600f23e0c15d0066018c0348b07072a0e3c17b87c1229a446a3e0c1830fbe066c3e047df82ae060a3e0c7c1013e02640d9914d0fb70ddc3d7c7af0fb6002a3e0c1b3036a255c4a88953007a07143dac00f160a0384590449392aa254c10b895882bb00cc031806906da06b41a780a3170e2d72051c395165e0902019c06906da06b417c810f05ae00cc1a7839b03fe0a0458f403380d20db417c810f0f82018c05182d703ae05540d6815d0ace0e0c1c081b5003600cc4c787b5247600c451589850a1e26644cb860d0c6a06160f986e70f1900ce0319091160e018c03480a306da0be408787c105ae428c166815902aa06b40ae87df0065028e0c28a2a80670db417c810f039a06d40058011006200cc7de8a2b163e0f34287861f0356124c58780ab135a269c4c489a1014626aa3efc3a10aee0e742e185c708fe10ea3e0c06302fd0b3656e8b49044e2bb20aec035021e0be41b6815d076a2c7a0aec10f05f20db41c88b1f1456027c2b680da80c701a41b681ad00c60be408781cd02ba032c0698aef034507360e082d682bb01a4031810f05f200341b68b07035a06d40d381ab02ae05f47b387c10736401414382830f6a085c3dc4063801a06cc0da80630196011c3d387a50015018e034836d035a05740698063073605f40d44063960e01a40ae80d320b2018c0379171001a0db40d982f505ee07345be83770fce002c382839f0ffe1f8c3ef87eb0f5e07141348b3f168a0b3416584c1211235fa3f3cf5b0fb71f8410b87e48f5f1f8c10b87e686ef1fbc3f8800a82bb0034034836d160e06cc0d681b5230200f44a9865512aa085c4ac81570351056e0d989eb13ca27a44f189e107fe0efc5bf40a3838a20ca034c1b306ee06bc0518069009200343ed87d90015028e0da81af03660ddc4a787db0fb201a4051800f14ee056c4e382891fc620c410780a282b7028c00781af03660ddc3ed87d900d22c1c0ae815b139a20d4937415d8442028c00781d0814706bc0d983770fb61f640348b07105e14a44e38add014620e41a28353069627344ee89cb042e272441a89c5038a2d24582815d0f5e2cdc5a782a1239e2d2a41ac8350ca920e6583806906ee06bc0d9882f0a52271c05187db0fb2056c583806906ee06bc0d9882f0a52271c05181b5129e1f6c3ec81ad139a085c4e483b505ee20c641889cf209e20d60ae8fea90630f440214529869e0902051c1af036606d44a7802d138a00bc4e78011000206b400d8add15ca45341a2834b139a05bc4e58217038a272458285290146276c4e984871062275485789d7079220ce1df8b3e906306d40d781b3129e0e9c24f89d1168a14bc877482f836a06bc0d98377129e2c1c1c88289050a271c4e48217139a453403481af03660ddc3ed87d902b514a61c183811fda42dc0fa43b586d640521bbc3b5212214a401b802b076a01a41bb8fbd035e412c1c8834f106629745318a57009a036c58c8a01090229842e48a5b079229642d683bf17051c06144824086ef14a401a802b05f208841bb834b03a20ab21bbc2210a5200dc01a802b076a3ef40348b07035e0734380834506ee29b45388a6b042e29940518a6f079220ba380c3b520950dde11081cd15ba06bc1a2837710aa215c5278a8502ba07145828b49166e0a841878b4b239e2d3a1bbc345044207340d78377148a071458280e5166d0dde11081cd15ba050c2b2837d06ee085c3d7865d0f2e) (ReplayFast.packedGroup 6 0x20a42b8845f0dbe0414110814b0a2a3e2c1818145036e06e40b3414b836e06e40b4814595e6038c5784105844206f40dc8105088e2d5c85482530dde1cdc0a5896506620514201433187260e640a6c41723721b820a5d0a90dde1cdc1298447036e06e404589f7028a100c20b805723722baa0a2c515036e06e40a681691661041611081b7037204140a283311eda0b7c181825302961b92198c145037606dc3bf8221082e46e402b8adf15d642a412986e90e3a3d743684145836e06e450c808913fd041611081bd036e06e40dd899d12f6256c4b5825304aa2d5c37384170a9e46e456f841b16aa005c1db83d107861c7c3758733043a101407a8105028a0cc42ab91ae8dcf06dc0dc8f6d0606051c372c16716551b7e11f857108be0e3441481cb072e06f40db81b907260e640dd8b6316a22d8457c84470dbe25ec4ad86e5002601f420b91111ed210041e884bb02121cc45918f5d02360ae40ee81eb0046011456b46e587260e64370ca35048d1b7e3708447036e06e41c9839903761dfc04489ff0dca091c570859b00ae1b7c54446e5837a06e40dd86e48dc3111c0de81b9037627b44ce86e10dcb004c03e841722220f4400f803f15ad1b860de899d037228641c98399048e2b842cd805715661b7e2de85dc8da3076c88f8acc847f08fc192839f0926180c2d08560864b0e4c1c6832489d3038458b440f8b36404211fc38d073e072c1c98399047e172402482470b36404430086030cf108fe1cf81cb037e193453981cb0c9a0e7c0df856f072615c41cc823f0aca447412384e921f225b211fc64d0b420e7c2b0823f073e072c1c98399081e091a326c393071a0c8429a81508bcf0134056449387260e34249440f836e06e40b48535081e48aa2e4c1b703720e4c1c6913522cd0c96192853b02a115a691582468acb01242b44561a022072e1cc83930482072c0de81b90aca01f40048243009215842ce80070b0216de2b086030ad314dc1ee45679ede086a2b2c003000a0e641c98241000208fc12181b703720e347d491670ac314ec1c141cb83960e641c98241048610dc5b480e51621124e18f91f4885f15bc0db81bb073e0e8c08b811905aa1392205cf6b16d50b3610a859683970b341cc839300d609040e582470b7a164a166c571074a01ac21d83a107320e4c12081bf071a002c031840b059906361c08b2501d22cb203bc25303b501ae03b806b047a06dc0dc8393071a06342178151070644d418f438382a215bc0db83930ae20e341c1442f847a0e948dd83af8a5e0df61be838181de0eba1becb0b01c62cb20c6cb8501ce063203bc07707260e64121842f168501de1d28221082e15c41fe8439087608f42db85bd00ee01ac1be83810b1a2cd45a0844b15ee117c22382df049a1772225c1bd036e0994056423f836e06e41c9838d07ba103c3018321047d103e0db81b90a6e14d4326816687bb15bc0db83930ae20e340a88a87063d0e0e5438324870307047e1437d8ae20e941fe843b087216f42db823d0442105c1c6837d10521774221858d16662cd40c78af686fb15c41d283fd087601ac0de81b7015e105c2b883a507fa10e421d823d00d60884221837d049a0b7c8d8437d837a06dc05642cd863e05420fac64d0ade06dc0dc8393071a06ec881831f226a46dc87b41f3809e02d20f8c1ff04b607920e4c50b0a1e12520c2c28d01bd049e0d7810705ce46b4093416386260c3c6e941618092012c29d415d86da04740d2415b823a069a0aac62d0cf1044e3228a2081470edc259406980d2385479d8f3880d301a47a185251c2d01a6290851f1c31018e1d08ff880670ffc2a0875d0eaa14aa018c06305f2028c1b6810f05ae00cc03180a3021e0be40da81b107020e0c2b381d706da0b6c3108031039a01a4089800b00c6028c087836d00d201340d34031803600c4015896312de061431941138f5600d404f81e4814b0efc22540a3835e06c401980691d6206d44b088091016028c08989fe814702943a18033036206bc031806923da021c2b485610146112a052c1af036200cc00d806300d23ac48f685690ace1c9c0aa80a513fd05560d881af1012202c0da89610227027400540a587b6028e17c83bf1406044c819406980c600cc0d881b5035e006c051806912c247b401a8b1913e6281c2b4856707060e042f387770ef21c1c3738ff707b9028e0318065036200cc0d78063036a258401a89f301a600dc8f680a3001a2c1c2b4856707060e0400d80a503ae45644fb85950bd62bfc0aa83dd0e5a1b9c2c381f482ab06c40d78809101606d44b083830702055437081f50452401c4fa4155836206bc2b487710da2281c2f5858515fd02960d881af13e615a42b38383070207cc37286e10e0e1dc41ee81b1035e27cc7ac8a070ba607942f5858516b5028e05181b1035e00cc03180651f7a280a051c4bb079e018c01981b1035e01a48f689ff077e00cc0d781b11012202c8388b1280d3018c032c36d021e06aa031c03300c606c40d981af135e45c44e0806906da1f540da894d0fae002c05189b30512019406d8a01209e12044df83c9137606a44de83bf00a2058c5bf83ff1385028e0d981b100661f543eb81af135e2c1c0318069001606d44a680a3090a029406d8391050a26d410b89b902c23e82052c1b1036600cc3ea87d7035e)))) (q (q (q (ReplayFast.packedGroup 6 0x1ac1cd41bd809e1b8a0ddc07323bd06e682691f6836f066c83381ad8232064e17c8140831b10ac5098001076d0586008900c82a3111c200414d8856167c2e041458a3e100a08dc00f03250416027910c80d705340358b0100d60394592406b82c201ac08283dd15c50416035815107260e34082831f036e06e4217410582c22bec1d782b7047e04140358103072e06f40db81ad03720e4c1cc838d0376102c134821502362b245a88ad7166a07b405c898b12c625444b88987130a151419d81490aae09b412b91af032a048c111411b87320adc1cb83af081608541c6826907ca0df411f810500d6054418181bd037605145998ad30236094c05c8b41130e255401183e3133505160de81b70372089c10e86ef0d36051456a8253131a294450680572261051611381bd036e15c40dd80b9031a422c4b98953130a023c20b81450046117c1f1838088170ebc1f2837d073a0adc0358151060605841c9838d03822d7c1908b3915b2089c10e86ef0d36422c20b841d12da2dd21d7c3af06f90f9611f816116d90ebe00883f5075d0e0e1138f6c86fb0adc0b09164856f08fc082806b02a206dc0dc8393071a0adc18f8169000247ca15bc1bd03760adc0db81b900d60df40b4838286fb06fc000800906f90e0e1c9806b0ad2054208dc44704a63e1408d86e886fb08fc035815102c206f41c9857107320e345af831f16da0f745a9911d15b23f9c571845f16d62bec134844704a602e44ce43238cc2186211fc06b02a206dc0dc8393071a0c7c3688168831b02e4113898c8297052c7c2406b8a2a05840db81bb06fa06345b6806b07062bec205811880d705841be818d00d62da41ce8b6d020a2d7c0de81b90ae2193411f81bf002e3f9c0ea8fc115c6112c191843d0b3a0e741cb83931fba0ac2191c01703a206f487383e516ea08bc19189928897005c0e88417083a439c5ba83e58b3a1e6a11fc37d031a19340b0806b16d22db40828b5f0a2a2ce41f28015047e2b8c18186490c16089c8318f8b240e2dd21f2c161167215bc0de81b91f822b8c11383e5082e10745ba859d1f8a171c33084b487cb14540b081bd036e100c39787390d2e1a1402f821b049a179c191c51508061ce4342821b0e5e1a5c0de81b703762bec845913115b2023452c83e51fa6296a0c6c52f0a660c8a035c16106fa14540db81bb16da01ac026811915f60634205c4bb02c240a4205418d96e2039c585406b8ae201ac1d2843b16da04145718b5f0a2a06dc0dc8167031a0c0c324860b20c6171c5ba406b809201ac009916280d706f40dc8fdf00d601f21c1c04d0b9105861c1902902c2039458a43af837a06ec01f4381837a06e44b48a2d134a01545564161870616dc0b0856113b212ec1d780010896145434141618b6e14541c183a3072e06dc1c9838d03760e0408c81170976138416c81c10016058419086e5075e1a0e07286828dcb0e4c88592290a751a0e3418af087030e0c1c085b78b6e0df2370c3a31f2916de0dd81b7070606e40b481190b6e12441d1815107260e3419086df800e3e52368c393071a014418f46839ed62c5a1c0c5310701182e1c9838d0c1516de1c9838d02a2125c30183208ad30e3418f456588560eda2b0c383072e06dc1c681bb13b2469c08b43b18762125a274c68301290ade00782b6892707b40ed438381e6039458d4323864606dc0dc8393071a1934190805102cd0c961f18ab0847f00040db81b902a2059c29b41f58b9616420e5c41d04a6445a0a2c1bd0372265402d896a820b04140e581f5028a19c40c641f58c0217fc3264105847e0414192804d031904160fa8603074608fc0e58393073213a4082844b047d07d6082823f03960e5c1c68493009a07d41c144e9808e15a2217c04d02d108fe0e58105037e0e4c1cc823f031a13a421781f50c06002c009856883eb04140c681b703720e34249816702d229e40fa44e9839604141cb838d070508fe0e5810521ae08fc0a68001039613a432a81d303960e5c1c982b1028a17ec2fe864c828b00240df814489d306dc0dd811701ca2c021c1c2db22f508fe0a68221036e06ec5af8b6d164a2bec08b8119097608fc126865504361ba438e83831fe62daa1c1c393073240a42b2833193f6091a11fc1cb21ae04120a6c0eb01c22c2a082c1cb020a002411f81bf072615c41cc838d029a20a422f8a35048e012419285b71f290536082800903960e4c1cc804d008e0c9424982470c0648aa0a2c1450b01052e7af90c2828b00241c98399081e16841238161070504160de81b7020a052c05691b50bb2110c1268145047e0e5c0dc839307320e340dd818d029a124c08b811902ce05a415c84bb060614547c18b511efa2d820c6c3250b9219320a5c105028a06f40db81b9015a02bc12684430bb2052c0b4818c8297052c1928537029b0e8c3018560829714540db81b902ce0c0c7c185c916ca03cc5af4145820a08fc5c08b5902962d8c11081bd036e02b48da824d08863e2408dc1b703761c747ae83c703be12ec8d54105820a2bf436f8b5904a6088410d810515fa1b7c5ac8253047e2e041c68829039606f40db81bb0dd21c747ae90c303b60ae40f5814515b6052c08d84bb078a008c0108954829713a45934145837a06ec007803c820b08fc2b8845f071a20a40e58393073205340e5823f071a) (ReplayFast.packedGroup 6 0x2a7c045898e94bb2a641ad8147032a0cac07081768d1f2a640a3867d03620cac55084fd0eba15ac7c8868f02ee02ec4f34a3782060d441a3834d15320d6c0ca86cb1f221b242308353141e06c4195854f02f2015c4c78487090a2a9c54d867f0e221c4e2808aa885e3051c0d48a5281772a641ad8147035e0e3c1958391032a065c0818087027a04e4819856d09e214445548aa3153619f40868a970176263c01a80db1526014c17881790d8a1b1c1c2829304de2a7c2ed8a94817719f454c835b028e06bc195808908e22a543ae8f9102f202ec38982f10f462a4a4f3c9e713be03f455049e7820203ec4f3483990722fe46e8822f1bb528c652e8a37145e14fc5184a378a82151c51b4a5d8a96153c2a28ac2939b13f44e6462b891a154c3154a5b8aba3f2a30fc2990936183430f83a7020234ba52cc3670355295e08781a694a33dec7f341bb890206ea052c5590149293e0d985050d19031e23980c6949b293c5268ed30462307a527ce67181208bc71c4a4d8452089c61d497185d625c2525c50b04ad292607980f11c01291e3128b1d04ad0df65098a3f06fa1592522c4a904ad061623d8184948703bc520c0e319c127b623b82568047008c4f687a4945b0b1468147db8006001c3ed4a1991aa076444e49d193a21fb247cc32d067223e2506d1ff1cc1264e4c98e50940f15e42f885dc9407066c08b4a0188ee11e42ca49ff858627de6ce84bf1b4127d66d38d7f053e372a4f9c01f10c127b601087f293d7237c462829511e127a64328861077e21aa011c01d00461f0a4f2c33702e5278e27f850311fd27860a38d6493bb0b041618cc293b72174085886a93b3220c1df888693af275c46d81071095275e084810b1079207e40d8825077e207a4eac0ff01f620824e9cd871b1a12fc6c449d18fba07643f249c383820bdc4e149cf8382480a4e6c60d05da18c24e5c1bf0559272600382b506ca080a4e3c9b31afd26f62be89bc8f6b2f040df8e431d86345414e925503820b746cb82c1024222d43da87ec938b0be44e1c36f05b1270628384d521c2069a4dfc8db077e23424dec50d0a1212524ddc57904ae0e342f689b98c8617024dbc3cb136b114c12b49b19362095c0df8d7f0b1a0fbc6d949b1837e26c46bf49b38b1a36ca4d8c58d07e636ca4d7c10101fe1f524d6c94b126e183446649ab8afa06fc15982fd2499269e001800711e2052442449a5837e32bc0768ce89343144417f924e933b04740df893312521fe446c810b24c5266e1438fc6933324941df890482bb05740d44997868e0c824caca2106ea13840d3496f837e25ba4c9c5891c8d058e0df8162931b0a84727498999d608bc5f2416382c626224c5d1ef1cb639e42518ce8931306fc72a8e451bbd0a260018007037e09141a18288930f0a8c5f549858a4a0c4c47849838b0a345a144c07d0512090a4c0c58d1d6d25fe76082a31a0d25f68c38ec9094234224bdd0951d9925e60728d4c92ef335c14e8e0692eb06fc1a1824092e716f4122497181fe04ba2ddc351037e16ec4b7c28b04851e7e696879f1a9525b64b6829d225125b668f829f1aa525ae692829f1ab525a6003924888c7118c1ff844892cb0d0c0b64963844e305a4b0c58d1d19257e8ac88a692bb163467b48d791ae38fa4add0ab1c5d17be2f785dc92b3485477049579bea147c6fb4955a04629024a9c007068249224a8ceef08363c124a7c94d186a0c34600494d86260c3c5fe48fd837e23f41148c1d0832308247ecc070832302a47dcc31061a309246bc5851c6d215e0df926890ab181c0c546e38dc637da420c821074e207241cc8390462089c6fc483997fe08a45fd4835910a016c485483380aa015c4404831803604b2417c58d1d51202e0df82b290131554019c46300651ffe2c68f268fe306fc3f582271db6106c76547eb9cba106c737464f837e193a3f3c1c1198234041608d208fbf0bc431947d784e646a2063c27f018d1f061c8839505611ed617e81388dbf002436f41938232047c28781928f5f066c08c47ab99fe039474a420382d20d1419041ff83fe080c11f47a786a606023bcc77917722eec1508b9c8ef31de45e682a317451de614f829d175d1cae1f783b689bf000439584df21760f8c3a1c3b708ea172226fc58b0b1a384426f85fd21b6383226fc58d0b0e383c00480071f5216042cf87791c1a1e6c26f87428f3714ec24c47798b1a436a395c58d0ef21cac21990da8eff17f425686488ef310cc7f487439ace0384666472b8866383238ac3a30c063ea2383c39f001a06fc08d820f200e0fb61f680408dcf141c27246e58b1a3b22371ce21061e380a368c6d106ee1da447b46d18da21ebc10b8769111d1b463f28769115d1a0e2c68df08c9b235446b800a8c9301ac24a460b9f8a3f2420b91128bcf23ec47e858080d701ac92343b580d60ed22e4c06b216116de035925a8ae701ac7c9457180d642ba100c06b040115be0358eac85a701ac169443580d610d22b4c06b2321158603591c8889701ac55d442f80d63eb2205c06b246d0f960358ac0846f01ac11b43dd80d64772119c06b04650eee035919c846b01ac11a43af80d646821cdc06b22e50e66035916c872f01ac540439380d6428218dc06b06350e360359052870301ac821437d80d60eea15bc06b0e29095e0358572847f)) (q (ReplayFast.packedGroup 6 0xcac1c78353069a0d441a38a99017a028c05d80c30abe118450781b1010e0bc454f85590aaa2a8c552864321d22aa454b82e906ae0dfc553847f0ba22a740828a9500ae14ec13881430ec90dfe13f8f8e85e311d423c8a9d154e015c895903c8187283c1498aa10a9615b4061814113be0bc433f8ad1154e007c2418a9a85e315b423081b10f0a15ac02b86c7153a05dc23e80bf1536021c178837e8187283c550854b08c206c400d80c3154e19fc3b0856b0d161b1c06383db02ed030e05b8aa1141e120c23f8a9b239a2a7404083a700ae2fb205dc0b7070e0cac1c78a99141e0a4c550854b0ada11840d889e7027a050400d80bb154e120c23c847f1536473454f8a9d01020e9c20f805715ce030c2b540bb93ce0e3c2b68141003604f4081838706562a641498aa10a9611840d8867f0792015c54e847d08ea2a6c54f841f0e221d84364874b0e5202ec529811115460efc1ec849f0995107e2ac855d1546044452943c984fe19fc550854b08c206c443c80c3019215ac3548f9102f2050c0a3814f017e294c552811115463f342ac8451153d0a4e550854b0ada13ec27f84f31536277c551847d090a120c54e898f154e0a4c53281470e4e294a149ca170d85028e05e8351069a0f24553848315361c4c1a98351069a283c05e83c9154e11fc54e854f090e263c02b8479153e02042418a9b0ada11840d8834715320e3c195838705e2030c39f82930e5a0e941ec8a55083e0efc5528445154615ac2478acf0022028a149c38706560d341a8834715320d4c50780bd08c20f245538487131e11fc54e80570a9e0e3c2b6848315360bc40618479153e06c42598aa90cfa15ac14985551546123c55240c38d8e1ac40bc80c307b7021c05f43c986a20d341e48aa5017a0f6c23a8a9f0aaa11f454d8481131e0d4c50785450cfe11840d88aa90a021a343bb919e87b70d441a3834d15320d4c50783c9154a053c2a280bd08c20cac1c38a9d07b6154c2aa855715462a7c529847b08ee263c54d805704fe05e489686c3010e1a2c82880c9003e277a1edc351069a2a741a38a9906a6283c1e48aa5029e151433f80bd08c206c41958aa9146e294c264898f00ae0f6c0bc8fbf154513261a68351068e2a641a98a0f017a11842b6867f07922a940a78545036221dc43c848508f62a6c54f850107fe1a3438887770ea648e42938a950916175c82e84b487b719fc0d8805702f244b47c880870eba472c28289de8793190c1a8834d155202f4230838707b6120423e8475131e2a6c54f827f0a020f2433485a7084e179429a876d0916123c3a58aa3077e156426486210cf10f261a8834d017a0f6c23e8a9b09022aa42b68353071e199c308868f0a6a14ec256848f087e158c7e0800d02820f244ef468f86a20d341ed887710f2102482e43db86a20d3443b8353141e21e41c38a9d0a9e0f6c3088563091e14d490f86788ac70d441a68aa90cfe02f42b6846110ee0d1c54c887906560e1c55181550cf240842ea85d7153e2a542ac835904e628dc3558a531456277a1edc3510bbe19a42cd85c4817b0d441a68353141e02f42a28aa50a9e2a742a58aa110ee21e41c382570a1a143c54d8aa913be0f2455385b90b961b121e4c2f3070e0d441a68353141e151455286430cf218842a58aa10ac621dc43c8967224e1e241398773152a17842eb85a720ba19a21c2c6050cd102f605e8591070a0d441a680bd15360d4c50781b110ee0d1c54c8879071e0e1c55485010b9617442e78a95153e11943eb83c907b62a8c3628aa50aaa1a3c2b58a530d8e1d644f38727822240ca362c6430cf2408433443db88ca0efc2ac875f0e221c9c3a083db014a006c043808d0d890f261a8834d15422a7c54d8877068e2a6443c83870cca16e433c8a9d076616041d3862715460f241df8ee91e460c3c76347d786a20d3443b88790b9617442e78a3520ba424c33446c5a08a263a1c2c34d06a219f455442f18036007c0a089de817b095c1a683510fae263c1a98a0f068e2a64195838709e214242888a6115522a8c4ef82f305e2021c05e9009025e014c02b86b7153a1a2c0638aa70b720fcc22042f1817e05dc36086b502561d9c08181ab14a502fe0a182f0817b0d341a8851113be2aa4179867d0a122a8c1a98a0f14c213c40d8834715320cac1c3808714c6015c05e80bf153a0e140bb87590286051c5528a53034e040c3568559153e190c74f43858d821b147c886b5070a1d743b383590ab2294c54a80ab153d298e28889df003a2a4c530817b0d861a2c815858f154d1f5e1a98351069a283c0d8834715320cac1c8838714c6277c12b84f10a1229845548aa30cfa0bcc536801b01be0374029817b0d821b1435a876714a6027c54a83590fae0e14553826f0b1e2a4a536c2f30cfa40648048143028e014c1788a5301be027c0d38039152a040c549835904de05aa535c35b032d298e1c7851114c529960bc817700ae279c4c78a63806e0502530c50d0a22279a52ec45b087928de1a88347069a2a641ad8353141e051c51b854f153a120423f8475131e2a9c54f808b032e285c3674a3788c20d441a3834d15320d4c50781470cfa06c41c78a5d0d921c4428084f70a0a2a6c55189df08fa40cc51b8a9c94bb118454c835b028e19f40d8819714ba3e443ae850109ee2a6c5518381090a) (ReplayFast.packedGroup 6 0x20921bcc35f0aae150c31b81950d961b343cc87550dfa196c32b852b06f208341644adb90962b6446d880b037e35cc2c58da495b3070456ac67105b9202e1af864b127219141b481bf0c6e2b5456c880b118619c44fa4ad99282150c56c88c306820c7c0a180f30da52b662be82990c312b5e11f86c711452b562be864b0932070416180f31b112b4e2dd859286330c643844ad18b1a3742566c4bf0986364a564c8f7042e22ba562cac5053a0a7c69d4ac59cd23392561c1bf13ce29940df829d13cd2b060738d18957707046ce82c71d1d2ae66cd858d1ae52ade0e08f3f19052ad617d82ae9567072412b4ab1821a0b04477830d24a92abe07280f31a9d2ab62c68f2e8a8f152c2a3881c9557057c938498d89ea0efc23291c30e2116d62d885b5129125b60df896d19d6263473e42af837e0aba554c45504ad2a9e2a6854f1059269e4d3814f028e213a552c67f0cfa251a551c6610bf6185a550c1870976275c08687ec953f0e741cf847d07f52a7626182c711b50ee61dc82ac953716346d44a999af616346d6446d88da1414807812a8a5b08bc845440d8b4a14b42064a9797b208bc63f4565885615942868fc4952b277c150829f17c92a2602783e487eb180424c404595123614801809707ea046c511820f00e643d40224a9380963ff2544c585242e362a543c3a31b1203cc6c14a85a016107405c872f0d2e2d32540c04701964992340c2530d0242a253cc2c303b91d0e1f1874294ef30b42cf8585186129c60718bfc94df0e8c300910494db00043bf4a659cf20a847264a37997228dc6614a6194c233046d8849f1b8929865308cbd094636b2531cd7d1ae60a846574a618942127465b4a59814206aa52aca5515560cbc55b4a55867a0ce41998a9894a7294c55783351571294e19e8339154128e61df808b194128de25f8cbc8d77103420880510a7111ae23586bb207128ce19b8a3293e328bc19b810113e228ce1759018945f183c0808786945b28b451785490a9628ca517ca2d145e15445624a2d8a8e15342a78a3894570e7c1d080a108bd285e04f837093bb0a741518da492fb16e421c40bd835e02f24b8c0fb01fa22fa27fc9dd196911ae27f8970803b09bc00e90a4817b11ac2a380bc92f725f44bd8ede941f3474690849d1a2d279e6748d4d053e34724efcc1121c630ca4aacc21129b30f41148c0a90f325540bc47d78a12450a3c4c47f04ad1e1621282568f0715c41e74765809e0f742288a12849709dc125476388ee12140574743879a1d0c1e5475f802a48fa1d8c4ad0bfa0ecc1d88fc88d1f294434790788ebb005c2b444e389c648c23a9c5151ed5020604085c70e8e1e9a3a5d04501ba12042e2474984120742370c6030dc11cfe29185251db11cb607180e919791ca62b6845e80cf081c03347278502090c87582408e27475c11c8256865b0a74787849f1de10c5e196829515061c0c18b46df9bc607b44c5456f8a22143c2b68fc9087513e61a0856e82ef03ec19b84f90d7e05da252c47504ad026e0088ab5012e416c28389f904ad019e0f2839d07ea00448018041090248ec04d806709491b1e1c3839104d11b16300849509a6095a361c42514891ac60b786a982d21a3e1a2904a8d0f143412b4647850608541c482688c6b10ac6d646118172107484245d7859e18b22d5c16914b205b22b5c4192221158e2db84968abf03440574537a3ae095a293c375034d140e14782f7047d092e81d8055049513ee123922b0481029623280a48147183405144c98142287a010cfed004243320bcc551067e05e2253c0fd0a9605d2252c28501b511164ee8a2d1961107e1b9867887b70a741508ddc87b32fec4a68c00879317048e985c4870b0394702437f99ae160c66a42f18b163bf2176c6df07c90a4e284825682830d8c1cc413d87460e8429a40c788e2140c00f82eb01f6404a061d19f205a031a05fc1b10aa243fc3ad40bd89f60e9c34340bb87e63f22051c2ed0c6902661a8834d068e0d4c1c7832b1532283c0d880bd08c215b40518aa10a960a4c05d898f090e121423d8481154e2a6c54f8a9d0cfe0e9c04c89e7027a050420f801b21a502661a8834d017a02ec4c784851536028c5508481153a0e9c2438aa70cfe11ec1c3832b071e0d1c54c8353141e0a4c2a584610362030c2b5875f0d8e1d240bb8759094a050c0a380bf154a122c52980990a6e14e4323841081870d441a680bd0176263c23d8a9f090a2a6c2438aa706a6283c0518aa10a9611840d8834715320cac1c385590aaa15745518aa514a6190c874867915522a5c31082e906ae259c7c7878304e63e4454a8177013e02fa05dc0a3017a0d341a88353141e0d1c54c838f06560e1c05d80c30abe0bc454d847d08ee120c54e8a9f154e015c81e85590aaa09fc3618aa3154a1a2c321902b21d22aa40438a9705d202fc1ab876485e30e1c195838f06a60d341a88347153202f405180bb0186283c550854b05e202fc0bb86c10d861a2439e837f154e0e1454f8475153a015c2d58762870b0d341a883870ab215542ae8aa3154a294c32191710cf22aa454b862105d2259a1bfc32b06a60d441a68a0f01462a842a58347017a02ec1c38a9905e202fc0bb86c30e7a1b043a4838f01860a4c23c847f153e2a742aa8057074e2a943b184a70c86169c1c242f1870e))) (q (q (ReplayFast.packedGroup 6 0x10201dc339065215f427a89c5098a0ce405f832923ae15b40a481c105ba196c14c82ff1f36006c01d8035097a043446887bd0b2211e451c88d4897b12f441e885310860ba42c8846108f221141df8ffe938b0ca400387630c6623962e885908e9b09a4141829889eb19cc27a46578382365c6c6825318cd18ce00380ad08f602d22a4c4171f0113161948339017e494c33884c489eb18b40e682f70531131600181bf1afe26c41db89b2897b13dc27a8904884b11dc2c840bd8cf6232c45f883b1172181c05e435b8a92153448540bf8382188405f811f138a046205fc6210652475c23081490afa070416e84250916420c8bb90cb092a190c325835b0cb6131c26284bd0c6602fc55d8dff107a233c0a38816817f06fc31b82c5107a2394467867b102e051c05f8df3010a3852319c181071e409a1adc62103820d6c3198d6101de360a319c1bf058636446b98d9f010a368c31984310b1a366a319c5790bea1702265c57908ea11e42e0435b83820b74003883d119e0d6c46a85db08f622543de80ad01122dda1adc83d06b607042658b77011e27fa265c83d0ab6001c04387630332234436684f5077e1d3426544258c42070416e832923ae05240038579037e1e343aa883d084a18cc25f8acd0cae235451b80af016a120424380cf07922934122887a946f0704630825313ff022c44a87bd06e627de14282688caf070416e80070bb611ec44a80ad04a63182319c1c10f1a0b740038d951b6a18cc46883bf11aa176c23d8895015a094c6324633907a001c3b1848508ee18cc6324425907a0ca48eb81490006001c0df8a9d098e3b44732858d1e3610941db8763090a11dc64e86338f7a022c46a4425884a10c479c820d1e790ca60a4857d000607040df8657023e0ca431983cd04ae0724287862d1f921e344cc89a1153a131c4f0ce6513a7163478d49a18afa07244fb80e5146d26662be862d03920f34001850f1f9206fc4cc8da71afe371c6d98a371356127c14e88be933315f40e4899901da3d024ccc0030a1e3f242be81c9037e1304425caad1cf51e864d5861a8f1b274c3c68ea309823aba3c6c4c3098e3a823aac2c3058e27da319c3290a6f144412b449d8382274c4ff89b086530ca4199c3cd07d614da194c6570f2e052432d811f0652165c2c8828f066618cc27b849c8c670ccc19485910cae1e5c0a4865b023e07043c687550c66361a3c6c3290b22195c0a4865b023e18cc6ce4755858636e4319c5cf133112760f581c1037e188c1748da71b2e36346bf8db90c660afc3c086c9093a1f643f9855b077e06643aa825309d11276319878b0d721e040e081bf08da04b414e801b0f1a085417d883a8667195c0a4832911a2164432d811f04ae144c19985cf11a90cce0df83bf1aee162c6db84af15350ca632b87970292196c08f80030c6e1bf43d086430c96095c278850d01760ca43f688e311b2239446782f30666152442a43298afa185c0e089d3133a212c4058329093a0b0c6d9499d9b4a0b0c6e547a18292195c32d8797023e1bf43d0484b9266267431189b28f4307044e989b113ee0b0c3d088de9017371c1618da08f43000c0df82570a1a02ec46c848d15311e5e2be862c8f1b156c36480ef03291d560cc919901161f942ed87f68dfb26f412b465b9542275c3ec46578382195c17c811915a9195e1b781c105ae046412b852b8a2204d227cc9a10b2d05260a48339823e07041b7811905f20abe33882d88533165c2418592829319c449f81c105ba236c14c814911de212c00384f90672190c49c816f055e054c6f5433983820b7446d88ef0afa250429588c30c320a5430483388a57250442581c105ba236c08387fd11de15f400390f510ae24a430b8167104a181c0a38deb1c0d13e614c814911de212c003852b0c86195c27c885702ce278441244f9928215f427c88c28caf070416e88db11de212c00382951186215c0b38825028e0de2295c1c105ba236c477884b000e24e40b782af02a60de66b082c31add0a66425814911de0d6c0d782e1127e0de43fe829911860bec43586570a560cbc199888715a6250232bc26f04fa228c2e8893a8a57141433e81bf21021e3451d82b28533070456a829906f21ff449f814911de15f446d89d70c5a0a541578643128213e630c918c86f324fc0a488ef0afa070417c82fd11b618b44618295055e190c4a086190c12369419cce97058e3c5a157c8ef10960704003893902de054c7048d65058e37820a4c64512820de40a4865713ae1ff415782fd0a550abe1bc86451282052432b89d70ffa181415788c30c1e409c4944149927e13e41bc884b06d2192c49c81490aae19144a085430c6e2b6446d89d706be0ba43fe86fd0cb60cac19c89cb1185196e33d81af0382196c3cb87a10d9242040cb826b010e093c56b46fd8cf606bc0e082fd05fe230c43583390cb61e5c3d086c92102065c1378275010e228c414888689f30de41b4864b127219144a08543038218dc37e893f0d96236c4f782d709f20b8417c88c30ffa0ce4282818a8d9749542be82b90d951bf692a83790c8a25042be865711b61b2e16082c70c5a3b0a32bc1c113de13e4295c93f0c12230a1bcc64b0afa12641bc8d9501e636421bcc84b06d2192c49c81490c8a250456c8adb11b6181440583788293050c0a4831f068a) (ReplayFast.packedGroup 6 0x704003863705ba066c08986190b2e0fe41f980dd1fca10e402d865d0e891abe05d81bf04f2095c180857d05661abc30b86d18a1a165a357c3890076056c2be862d022502ee1c4803b05ee04743578a59079e000c0df838f072a090c003803b04f20bec35786d101060bdc08e857d0c5a0e2412b815b0356420c77a80cb087202ec1f983dd0e7a1db44b685870ec11dbe4ee8cb48ec307040df8a630ec2389c54e8e4c8ec306fc53181c115861d8454e8cdc8edb070446188b50eaa1e323b0c1c1037e299453182a1153a38c239ec1bf0f6a1cf472980f31cf51cf639e858712d91cf61e78877248608a47a346d1872a084c06f46af80060bec17b811d0afa18b40df838f072a090c1c482790076001c03d86d10356297435746d1800e000c0df838f072a090c03d838904f200ec368843d1dea069a368c007000606fc1c78395048601ec2be862d00761abe02d857d037e18dc293814302261d1430c865d952a277c4c38c048baf175c3fb44fd837e0e1c8b0405b89fa016c44045ed837e150c5f445e9853a490a13cc67104f111b6179846c8bcf0b5c17b85928baf06fc3fe87f310a61f822dad091084516c600180070da10c5e00383168b5f276443f43178c8619140b641b1901e21dc07d87e080b713f402d880e829f223443d880f10fa1ecc43b88890cfe09fc1ab81b1029e0c5a2afc5790b8a001c001807b02da06fc41c84fd0abe25342d68521187e08a460645ad922223c44a185b111f5157e6108c1b184614844f544fd8abe015427e455f8f52016440e45439312089c1148bf4884715f42bc8159084513f602d87c4896316d4258405b9066016c3d94421837e0914210892689eb1ecc00f87e0806b07040df828d006a0852212c1bf101e207c5264421837e25044488853120d0cf62be85d6862b3f1c14c42798be200ec1ba8339072a07042bc8279010e109213cc339062a251c13c838f072a15fc2be81bf067a223c12184fb0b4e014c87e433d862a251c13c833d24a6245219ec0590b6243f218ac279036a0ce4552803b06ea179c1c783950ada11840018007037e10843bb87730d5e0cf420b8543010e115424485ad062a13dc84190cb1376190c121807f03062a9c2d74315867209e421087770d5e0cf42a180870b5a00ec25e8455082e1dcc0da8aa506ea179c18a838f072a475c2b684610006001c27e855f00a601fc8158221124613d42ac84628abf105c0da8579037e0f24120866f0abe15342d7c7610ab2220c4918059205516b61c78395037e24ec815805300b2090444344fd89ee13f425a89288a8700ec1ba8339072a07042bc842584d210942ee433d88421ddc13c81b506722a9401d83750bce0c541c783950ada11842be8579037e0cf49298881121e090c27b85c10c86126448885530d1a14fc25a890a867b1dbc3cc803b06ea179c18a8339071e18dc929833c8847055c328433d8442000c0038579122601fc2e2866f122e16bc19e875b0cba20742a191e71221108613c8421233e24ea210c27909ee10848cf92531225108613c8339154a00ec1ba85e7062a0e3c1ca84610006070400385790c6e105c21085ad044209dc02c842300fe17143ce866f0d1616d406285e9184a305c043825304d222aa2d6c417071e0e540df84f50bd216b42d382430cde224227ac38f072a15e40df888d128626e41214423882e000c0038579037e088402c807f0b8a19bc2da85e9184a303c4a482250a9a1972210c417036a475c230857d0006001c2bc81bf0a2a154c2a0849923a21d8439e84210442016403f85c5149a19bc27a85b5074a108a210c1bf0842169c121866f096322342d68890884315042b684610afe15f42f4888d09f6014c2118421074a0ffc2588923126211dc1d3890284f30ce401d83750bce0c541c783950ada11842bf857d0af206fc31b87c90f9e09e43d9824309f6169c21a85c10f8a190c3e685530a8217b43bb85e08bdb1f445528461149e1e942f2c2ff053109e63e887cf071e11842bc822104f217b43e9866f0b4e17142f2847508fa1db42ee87c70f861d047ad8087014917b60df85af067a45543b787990cb2182415987ba8bcf121c3d6431586720e3c01d91d70006001c2bc831508f211fc24185d10bda25bc208807f076e02c48c79083138a179c443890f123a228c02c808d11fa2f7a2f3c579000e10440df85e710fe220c43a89d9011a328464f8c87010a326a2f3c003076e15e400384110afa06fc52684f50bce0efc48444f580b223f427a49c5837e1f243d987c70f86214e1df8a4c8e07042c24e43158672214c2be8643093215b42c9859105f60fbc8d142a5854a16c4474847d11cd0a96197827f036a0d5c14a865f15061dcc7dc87030bd20a94114831490a70ce42be861905f60a62421c281050e280450347b78be2164c2c8828308ee281a19cc5f10af216442c9833908ee0a0c2ee47ad8af211ec262809f0bb9044e00381130c8605b22afc5790b8a06fc4a487d3122e157c4484745919a22ec43b8a691029157e02c85b1149a13d662184bf187d13160e0857908f627dc2ee42bf857e47c2231c4630a821d1225ec455000e15e405884870bb90ce62f881c1037e164c2c883f704290ca62bc85dc8293070400381bf050608542af8268821b043441b808d0f590436047808b0f6d02fe00184870906)) (q (ReplayFast.packedGroup 6 0x205c43d88d111b21ef423880fd0a96007c125449d827209e4003845f0a6616aa196c7d50fc201543d24101820200cc2be81c10ce60b5c316410184f2095c287857d1356186c0018fc9006600ec0e0815b02021e344cc832d134104062be861b127e236c41289291186040430687e6863304e4841827904ae00cc01d857d000607042bc81570846062c1ba823f04d60c64288850f13960f347e4861b0cde169c24e82d703561324316808701561bf42e785c50ade014c089853f065a266446d892912762c3c2eb432d837e1db43b082c7153a279c151832d11b114fe2be827904ae070401d837500660b5c31680030a22143c7e483cd14c224a44d08998893b066c22f916920950c663ab827904ae1d54286803b06ea00cc0c5823f04d6055c0ac81392106050c2be81c10c6e066c05080ab05ae18b483e85cf0bde2a942f18319093a1ff218cc2f30a7e1c0c44388ef11460cbc1ab8217063114fe46d887b119e225447088df0f7a236419783590aa614fc23986aa893b15f431687ed0fb61b2c24e45e3836a178a3aac1390e8b173c2c845e383661e922ebc67f0bc643f43b987bb0cbe1efa212ca1f0ce2056c08e44218ba202c20c5c353084504e63aa81390c0a15f40e0803b0f6a067c019819b05ae0f3c841827904ae13c40df86370f920c6c11f83930656198c0ac86170a1e14343a282152286164453385d7084a10842e885510bde0bcc0c5474584f204e42be803b0f6a067c01987c9047e198c3a286168eab04e42be803b0f6a067c01987c9047e0d441a48618827306fc15981388bdf15f431681c1127e238c45788f7111e1e3410b87550d96365a09cc13904f2095c2f7879d8a2216422f7c7b50076067c0e0803303360b5c2f78423079e420c13c82570f3a13fe2be862d09fe144a09cc03b00661ed40cf857d0382066c16b862d0bde108c3e4831b047e0d541e7908304f2095c0df85d10f6609147b8899b0b2e04e428684ff8f5a13fa3d9c5d114691eb63d687b28f93001c2bc825f216517be2bc831706a608fc337825f0bdd1ed613c82570076287c3ab810f02691d5e01d8a1f06ea1d2e01981c1055f0abc08e462b8a7e18aa36fc65d12e21fa209ac11d22a204d20adc1c1249500ce13c80330a6e00cc17f85968177008c3d889f30fb900ce019803b0712056c05d82f713f50c0645f87f91042197419b88352011044e0e092551bc623b44428217113d00ce05d82790f9200cc3438aa2806706fc15987c90226420c0a18395071209e401d81c10602095c2868757228e00cc43b88bf0dbe25ec0ab88b7042e224c40e8268806702ec13c81130f9200ec12b8757228e14342789083028615e431b874b02b2108c40485c50b9e00cc3fc89331216246449681b30f6900ce2788b0f0fa621c4435886d10c600cc43248098b72164a3a5c80904f202ec08987c900760c0412b875700060704003807b0e9620760cd8ad48e970e542bc83f90e95202613c80bb02261f2412b8757228e14348418143071e15e482586df101210ec18b85c69013420c0df850d0cba279c0a18533101221ac433848d10d92026286865d0fa624a43fc8885104224b40e28545134a040c0bb46df838206fc46587e910b621dc45f88150dbe0cec3c8475782260c040e0875715a91f4e0e081bf0dbe0fe43bc47578226164c01d819b020615f42bf838f072a13ec02987c904f2095c28684f1028602ec2d38003000e16ec2de8423145a44f400d87cf0eae24a446189f110491f3e3f487f90faa28bc403475785c204b435987991f221d5c40a84a7117d1d5e0bb882b0eae20b2019c5590cfa00ca3e4c1130b2d0c8e2be83228f67047449f88db1252230c30689af0fcd044e17b811d0afa18b417d9083017609e401d8a1f04ae41f4089850d154613fc3d6893f11b624a4461860d01fe1f9a3d6c70311c622d446c860d01fe34ec66084c71ab11bf622d8ef489ff04742be862d03821ff440287e90ff21fb43c6860d0c463d2c7aa84c11339044e8a180ba821736e44fa924281770e3c1ca838904f200ec00381bf0c6e090c05d87ad0ce217442e7811304ae0bdc17d858f09e204740ad8a1f0286420c0ac81571dea02c45bc86fd036613fc08587ce89ff238c46f88d30cfa202446a410b879e07043c681bf0eaa042c6dc8d7f1b4e17a427f46fd823a0f3c3fe87f30fee1fb43ed83bf0d96364a089c2790f5a165c37e867101760e3c01d857d038218dc2e885cf04ae0f3c278850d228e1ecc0a1815908463bd433784390c360bd408e81130f921ff44e8878c8f930f3c0d987c90f9f24fc49c891d0f6a243a3e4c1b303821e3450c870311c6237c46987b58cfa2022089c11d02251ece1c781808f5b02ec1c7838900761eb433784230a4e056c19e89c30b251eb62c9857d05f6186c13c82570f3b14342c841138fba217443589db093902ee08980bb0d5f173c2c941138d5e0bd405d82790afa044c30d87458da2095a089c03b071e044c84c86af05ea02ec0df839504860b8413c86370cde095c278859707f20fcc37e850d0e8a1dde4658815119a295445f854b10a91d161c7866f037e0e5412181c112da23e43bc873d0dbe262c4bd822910b11cf61708821126e24cc2a88609031519764d789d50ff1044e338827900761abc12b8ef50286000c17a80bb037e0e3c1ca82430afa) (ReplayFast.packedGroup 6 0x62e00f8033026a1424001856d0b9202842bc80070c861054877864506ea2704285850709e2027c080857d037e0e541c782e101be1c0400d83af05f6186c2da811309fe0c5c518814f0a4e0c044f5810309b625ec3ed81290d663e440c582c3035333646a385211a9d062e40b8759119d056e3f0889108d622120a7c54d141e221209ac01f04ae121424385908257001c11f831b031605b2063cc0f18620a7c620401f8066007c2858257029e17c42c840578f7643f4464401f829e000c01f80c5003e053c019857d00ae0d4c063861b0cde04ac3eb8256825717d42c840c78066007c02b857106a6053c8258003000e031c929807e818f16ec2c84057803e053c2118003007e07040df81810722015a00fc14f000600fc00381bf003e01f403d8591051616f4121838f0a5500862be81bf0c2e0aca00fc01f029e000c01f80c4803f056c00f8033000e0084283825708f210848c7402186ea007c0d38103018e08840108101029e092c27f82e713c604ac3598f9104420c64001854d1f9207040df854b12ba3372064c003007e4942063c14f0192031c143828b0b2903260a78003007e21fc27a80c9026a03160628596826b06fc0d88bad0b0e2e72064c135037e0acc0644135806615e43308aa31f6a170c283878881930c8c06440c7829e000c01f857f0afa07040df84fb00af0e3c1664021803e053c001803f0bc604042bf857d038206fc31b87ed0fe61e943ea80570fc209142d380c70fd20b8c19b802109f625d41c786650fde085440383570fba19ec3ad827b214d0086135828705020a2c3ee89d10042200a063c1bf0692193c12040578fe61e9423887d5000600fc2f1805500ae03143ee802305ca031a062c1c1037e0bec327821480af1e943ea805504ee08843f98471000600fc2f187e900ae008c3ee81351f8e0e241c781a92132201404387ef0cfa0314345865e826b0e4414190990fb61fbc14a8c1a8193000c01f81bf10fe21dc27a8778818f2b3c0644057837e0cec5c7829d1719007e0a1814f000600fc080857f0afa070431b815b054a015c927828f071e0bec27d82bf003e24143f988d110361f0c45c805501f615342a58be6803f04040a786370286056c1528057000600fc92782fb0afa15fc147838f09f60afc00f88050fa220ac13c88cb04ee031a00fc101029e000c01f86370286056c1528057249e0b8417d857d0afe0a3c1c784fb057e0f9c18a801f065a1fa418b81350c12201a00fc1c1037e007c3d487bb01f615342a5925517ce089c66e454d837e2fac67082271a0d152e16082c308d90f9e3f687bd102e22d407d8a7e862b0f9c19d85010cfa178c18a87a50faa11c406443e7838206fc92a8bb7044e2e4219dc1bf17722efc1138b92862b0b041619148857f000c01f81c1037e21ec447887f036221dc3f084f5173a2e7c5d1829f05821da202bc003007e178c0df887110ba21843ee87b1101a19f4179801f08e2032442c8057048903260e0833b04ee01540648b91057e2e4a02bc5a70b7616f443988630a9a0cfc3ad80570c810a960a790c484f306fc3e8882b00ae015448a8973111d056e2c8814f806615e41c0850904ae120c2ee80330a12095c0ad814f033606740e0874c829f175c2b7854b0066142412b8483154a0f9c0ad81110af2001c1c0847d082211841e881010afa06fc31b8279213219441ba918f010e02c41e491d30cde016c0a786050c3620e44aa855f0b5a12b42f787c90c2a155411f88fd05c2234c15288ba84f3142412b8391071e09e418a45d78a9616d62da817e8adf152c1f3803302b604442bc850904ae11f4241857d0c86170430c856f02b205fa2b7c1bf048a15e400383810822000c02d856f1f8a13fc2f68bf117da2fd420c88808adf123c7c3454b8006001c019850904ae11f403f854b090615e42e085a700a62a940ad81110bc611841c083750c8615bc0d480870bae155487e89471006248c23189128aab178c3e887a50f8e1f14231c5050aaa118a30ac5ef21fa1f1c1ff87c48bdf248c1ff89128baf1f3487e89428adf0dd42bc81c10336154e41485dc8a97000c00380330a12095c23e807f00fa0d3c24183810af206fc12182810bb90f9e2a580330af2001c1c0850904ae11f4208857d037e0dd415983e70c2e44cc5bd90d487cf06fc019850904ae0acc338857d0c2a190c24b83e709c9152e0ad819b033a00cc2bc83810a12095c24181c10c9e14fe13485dc89ff197436f881484f314241fb825682b700cc28482570ce20f9c2764135900e21e43ea41018066070408a8ad480770bdc2cb4033807600cc338815b020209e412b81350a4d12765628efd206e3922212c1bf05661ff440287e90fe6201c3fb8609077e2b1477e4319926620ac3e8888f0a9640ea157c62f05e6450209cce530b1a3bca080c03b02020dd40198319069e08fc1438ad308450406019803b0202109413c8257027214340198319037e04048ea803b033641f427f4139807604e41e68101055e127405080330632000c01f852b9336165a157c033007607040ce82ae820309e412b8511079a420c2958100863309e412b83190a5600ec18c819d0e950c6613c825716060c6413c8257006615f40df87550a22143427f82b3055a198c30b44ff838200cc01d849d033e0b5c841827904ae15f430d84fe8497))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcc135857d000615e418d8283051a0a3c2ee8381249e00fc2858257136e11d427283b70972125a02dc26b003e00cc2be805b054a19c432580dd1386141c2848117092e0ade3a29266854b00cc28580dd84d6007c01986750ce20a9412b405b803e09ac01986750ce20a9412b85090b2200cc00f80a304d619d433882a504ae141c28489cf0a16045c0df82b301920adc00381670b9e1744933844b000e02d400185090a0e3f2410987d701ba10e402d42b78ce219d405180330afa08fc1aa85910c86173c24b926681930e5414680c8854b1edc148c56d139e0704003857906720bfc08b827b136e13b2144c67b0cfa252a13dc3810a12040412b80af090614fa13cc4b112d9031e0df80c684d700cc2cb850904ae15e400383810906007c3b185dd04873d6c19c42258c1e26b20d4d0e1030102fe0018041017e064606884c482f714242cb417580060edc0df8a0f01e6279a094c117107622d445f87e9020e298202dc003000e020c05a810d00b62f740778bd6814700cc09480a3020314242428256817b20f446a808f1129028e2c88101025206a40658175006603542dd82570a1601bc283802109fe15f430d8073145a13c400d8053003e1f5c4b782890656173c05188bd107622ec466855d0179028e00183b7037e05ec0518ce31a2e0a7c697417b8fe6206c0c888fe814721040bd86bd0d821b2434480a3108e227c48c88ed011e15740a38a6a81470e9c05141a98b2e266c2c8838f228625ba051c0a3122904a601981290a12000c285803f0352165a0bac1c102e906a6284899b0fae16441c7896e8253007c0e08007025216ec09a8175006615e42ee83810b2104d655480ae825304040018007037e095c094847f1fe201f41a785f5048504a612b8101003e07040038579025213f409a8475015e154a09ac007037e0404094800300fa0d3c121884304ad04a62bc84350b81040600f81c1000e15e40df8245020216f42df81350252095c26580af0bba05d61b98828826b04a409a415b89ae095a09ac1010257120412b4129837e091408085bd025200ca080c1bf048a17ac080410d821a21143e3808911390406019810104ae04a62848590820306fc122857d0afe15e42e08351108613ea066c83f0f7e022444b401f803e0334019812b035204040948003031615b424283cb0a6219c427241298af22c6450b85dc820304d4029812b019a00cc00180070ada13c4283850b0a123f24080814302b2287c081819d02b6020c89e801b075e0adc27f8317145a05d409487f5100a1f543f487f90c3e1fca0bac6b30d723e443c58175102a20ac051882082b7033450f8053003e01cc095810102b200cc2858507037e000c2848fc903523bd42b6843915460acc27f85a70a62050c27880cd003e18dc0818225208a25f400d87cf02521acc3cc8f9102b5089600f80cd020206740a78329035303348c78033003e033423d8257025614cc39484d9099104ae066801f006604ac1c08225035241142c84225800600cc00f80cd025611ec0c582570af201c426489a309b21ca20d4c0030066007c066812b08f6062c06981a904ae142c1d78507020215f400385ab02da13641a3831b08be0bec2d4861b0cdd06a60018033003e0334095847b0316095c28381010afa125c28584f1070217240e080070af218dc32884230c2e13242ed831b0042136427f845f0b9e104c2d48073035225ec6f1879f247a094c6288a8d189506a6529873d117d062e12b850b031505ce258890a82b700843e784ff0afa185c0ad81a914a605cc41041a9837e262c4bd84a7044a2054416882b0c1a1962095c0cd003e0dd401990510202000c0d4904505220ebc109812a8497283c25084a31dd906a6066801f06ea053c194418b81b6036414683ae829f07044fb4101a31e033601981350202142c2848a67019a141c2be8597018a493c30d838f0fae19ba066c033026a142c284810114ce49440df8033026a141c2be861705660334285850906ea2704001856d0b9213c400f809f0c6e0e3c170814f0206066c0c0831f09fe1ddc47c873d131625ec507829f0b61053e0198135003e0dd44e080a10ce2499a066c033026a007c08080cd037e053c3eb8242829f00cc09a850b02021424533838f24a104060198135037e04043eb8244820300cc09a85070afa062c30b837513821424001856d0b92142c00f80a1000e15e40df8101056616d427f8355029e092c325841521de171c2a18a7510fe2214447880f0c3e21da080c033026a141c2be818b0c2e0dd44e08509000615b42e4850b09e204040e08637035200840a7826b0fc221ec4488885111e203c43b82e70c12378c1618fd084d700cc09a85070a12000c2b685c906ea27042be818b0c2e142c0d48021029e13fc125801f0af206fc2a185c30522286c11f8213075d092e0df8cdf12f63a2445f415b82b621da0d4c4230305053e2be86170042053a0c5c033026a0dd44e0801f0a12000c2b685c90a16141c0c581a904d6092c1a9834d0cc6053e27f814e84d706fc1a887008353062c00f8033026a14241ba81a9069a092e11f828d0b2d06a600f80a10af2001c32184150c8a00cc09a837513821424001856d0b92142c283809f020215f430d85b513d613fc18b85270206136c2ee85bb022606a416188e30fda22d446c860d0ed1) (ReplayFast.packedGroup 6 0x7c15a81bf1c023aec18988f1066e0c2c68d82b30c7e3c1a320c01f0a7518fe15188b68c6b06fc159801f056a0d24317c49d116d18ae0df8a431ba518a62c58d208c4f183c00f82b5037e374c71a89851c95187e307801f056a332c4c28d068c2b15f40e484d502ba0462307c01f1c16007c0718d248c1b180424b85b707e9181e1fa8a208bdf070417645ed8bda17bc7728df88bdf0c3c1868e228bdb3afc78a83131c09175e11386808907120c12b45c7a38e44520c6c479090606322dec4ad14f60e041d9414d8b3e053492e85c48b770fbc1d9445188a2095a243c487016116b600a804b06f915862d18411089e095a0d6c01f0dc1037e0d6811e80db0a34240806d005a037a1a4c3491d72455c6f943498692137c1898f00869337fc1878e18848f1f041a4824689e740948c2918a89c710b402886b089bf0c441868ed689bb0a1c81744d987021d7a206c785081a27b41db4457803e3f72205c59f00a2158420843f1803e1c521f5c43107e24422176c5fd22090a167f3804d20ca02bc1429100851710c439541f987d603c42d1845709e6136420582ed0796138c26e858f05160f9402883eb03f216b426f45b58b0a376a2d6c58d0aab03cc6e944df81e2137c6ea45538b0a393a2a6c5851d7d14b6314918889b3136402883e489b313641f580f301da359226cc0f107d50a2e0e8917d05150fae1f2805109b20fac17685850aa513ee2c28eaa89eb161478644dd89ea115c2d1841f0bb9136626c83eb88ae0fac1e584f508ae168c23e8483082217747c684dd083d0fae1f584570795136622b85a309b213d435d44d989b2105c27a845715120f9420581f900a23b247958c971e6230dc706822f06260874377869b0a5a416c5e944d98aaa115c2d3854d079e136427d457f884e095a2aac1f90aa915be709855f8abe0c4c1878dfc8abf3edc6f8455581c203ac68b454d8c6a370a27ac01f0b460e847ee81f905da13d48a2854d0aaa3cac0738d2c8aab0bb427a91450a9a115c77a855301e648222a9ce1d01c6352a2a6c4571dea07e427a91450b0a43c407890da8a9716142c185871cbd14fe0738d1e8a573adc64782531d1913f65df8b9704a62ef2093c58d0b0a38fa02dc12717b6016c63b44fb871a0f2a27ac4570c4a1e0a279c00107c90bb622b85a3146a17ac279841f05da18fc2e0842707960fae1f5825689e70e841f29231000e189c88244d7882e422a145cfdb048e0a2c2ee41f988ae10ca0fbc1f703f208fa169c1f703f20b4c268c2ab047d0f8e1f1829082f31d6c81181788997163469744c9837a116c8328538898b180424a83a3204212ac2e5825707ee164225cd09102d9129e223907689470b0c187814a894312ec85c444b80a2112a238ca7b061612ec3a9446b803e29ca0d3c111034d06562ae819488d3013405a4437805e121406f442399563d242238f5083c30bdc0f044218a12139a1fdc59b227507fe0ff81e487cf28841efc53502dd0f662c28cea86f339842c28e7e86cb169483a435b885a04121aac6a301290cee2858a66866f0cdc78885251e050cde29085231e150cb600f839f23f50c8e4a783d918360c4461341e18506078410a431f8b26165c24183fa863327e41ef431789e618aa125c60504950c561728378860303ec51942e78b36497a172c1031bd5089624d8224803b11a400e42e38742487a100c36504010b361d08a92857f11fc4be42b781e21cb2152c36d14ad050617b8140852311741e5427b8a1a0e32136c5f90c2e0d348cb41a9a19e10dc11e870d234a163c7d981a884d70914143876a8073121401c92048373094c223877d03b506a689180171f8a06e4873417f8daa076a0b9c5871a8505ae2e9859081bb01c422040339bfa16346e9401f8066037400f857d0a0e186c30b86630a1206fc92282ac824f2a5c113822917bd0326156861a814715e42ee84870219016e11382311915007e06e81bf00b60acc135801f0066000c0e085070a16142427f86750ce2273c08b8127007e0a3405185db04d2499c06590e102fd028e051805b037e0acc01985070a1605d400f8173024e006c338826b0cea273c27f80030a123f24064816b02520cac0d4417590ee1f8407f888482e706bc0d987d8824f007c019850b0ce209ac33a89cf022e06fc02d82b30a0e13fc284924f071e049a0b5c67104d619d44e780330a1606fc159801f019220ec45a88cb0fd2224c1af81070cfa09b40b540c9803e00cc285867104d619d44e78117037e016c159850709fe14242788003000e1de401f82b708961344870817f0f4e2a0403882890e5203243f688070ff21fd438587e4819303fc42388d911fe246444f893706be041c232808f06b6296a02dc05b04d6007c01981c1000e15e433a8671138603241ca838f05fe0a4408b825704f6141c093c18121c20ada064c0330ce205cc13589c30cea016c051801f0afa15e40df81750a0e142c2848117249e0acc064801b047e164419583530b9e1744328828924ce14c409382251a4203bc66b4225844a26b430388ca824f221442388d90ff2227c1af826d024d05d619c825682e719d402d8345063e19141358ab5155619c44e180330146007c2be80030382001c2bc82a5072a0bfc148811704ae09ec28385c9092e04a493384ef0b9e0bb42e1843912da05d40b942a58ce2)) (q (ReplayFast.packedGroup 6 0x186c30b834d0cda0ab42dc812385f6165207ec9bd0796007c30a80fd069215b40198003038206fc159812324860a540c589ef06de0b5c17b8043167a02ec3bc418b937e2352091c1bf056615e400384150c2a03f44de856d003e000c24784d30b9215bc09184ff0302051e1c386788247070416e8033088a23441d588d881fb26f41e58579000e1054019801f056a000c0e081bf11ce0ddc47580fd056618d445b83bf11de123c26988ed05ba03fc22288ce81fb15b4019801f056a15f40e084ab0d8a23b416e8617119e1e9c22280fd103100ce00f82b50afa001c2bc81230066051c126818b060a0c6420885dd08fe463c12b85390462072430a84950956199218cc147060a062c0198123003e0ad42be81c1000e06fc74f85390ac212540e484ab0c2a05741598665064e230c3f4883b0212360c6c8825318bd0c16091845b031615f4019801f028e093429c8495024615e422c82b5000e1044058823104f6120447388eb11de095c1df84ab0c69062e0a3824d0066048c00f80070a720c14203818b132a02d20c5c12300660c142038147003e14e4247824d0af206fc2ee847f14961b1433c838707120ab40a3818109fe062a182c123000e15e420883810e8905d60ba824d042e1f6c164c8ed01fe22da0c5c1c11a0e33d41298c48828f001c0918579059210440a3925304ad051e019818b003e14e415a8147112e134c20f42c9803e0ad40a385db112d07ce122887c8317007c15a8147112e00cc091857d000e15e42ed85d10a72104424a827b0b21051e01981230c1e007c2be8003000e15e429c82c9091e19242af83190822051c20f92530d89051e00381230af200cc164860f0afa007c29c8003091e19242af8319082226540f98837060a37bc6428147021a2044240807103150c16307857d0066007c29c80030592123c324855f0632001c091857908220e6c1e5834911320f544ca81f3113e0c4c1828c6d021a12040c58071149622bc40887910fc90c6600f8539091e3a7c2ed83811136227c1d38898859300cc00f85390cde048c307857d0006001c2bc84950462104415183b7066d0a8e23b86868463007c01985390afa125438983490cde048c0df840704f60b242bf842f054617b4191824504622762164c01f0afa12543898349037e12ac159832724850a8e00f81bf0afe10bc2f68323048a4902019c60f003e0ad416488f106320c4c091803324620a8c49c813b1d7a13046c88579000e10542b983d30232173c3ce43198592048c2bc8007082a07046f78de10bb6229c22d825318d90b260918579000e10542ed8319024604ec1648579000e1054307801f056a070444b83570a463a4c129845b19210f4e22d918e86af0c6400f82b5112e00cc477812302760b2491882a30382380c6f084c104a635942648c6c8633048c09d82c90af2001c20984150c1e007c0e0866f0c720c4c6f083190bb6116c63682531162264443a4319803e089c11483230b5217b2164c60f1bde148c75e40338246001c01983e5054500ce2bc8007024615cc28584150702474400185c90276183c00f82b5037e00cc16488f106260c62164c003000e148c28d851d1dda3af418988e711ee0ddc1e980e901c61ab2151c1230276183c00f82b51bfe0d2477c852311e104ee2be80070af2158c24c41238c1e007c15a857d02460b2409d864105461e6c1ab8dff130a3ae21abc57d092e141c4da42a38246190409d82c90c1e007c15a865f11e20d24229860f0276197c091864105460e0400f82b511e2189c00185c9066f16342af42a38592007c15a864111e20ccc1a4413b8592007c09d853b05450b26091801f0afa000c164879b070214ec31384970a0e095c23a83b7066e16347754337824615f400f82c90f360e04001853b092e141c12b8475076e189c25d84430c1e0f1c38f873320d616346fe431981e23af2164c01f056a14f4307813b0cbe23c431381230886101439885870e3a17b41e183d1228504ee00f853d056a380409d833711e10a8e00f82b50afa07047488ef70276446437c8d9f05ba3c2416388ce8277183c70083131d75048e32086270b1a048c307801f056a37f4775862b1d6d048e00f81bf0246392c29d863e82470fac331860f003e0ad4151853d0cbe189c4788921024624e41e78349077e24041f783f304ad0496001806a8247183c32f865d0c3e048c46281250276209c0c08391071e0d3c7e38889038a21b209dc01f056a070407d8801027604448f489a705fe37840f6886c824b15f430d4123803e0ad4478800300d6181400f8003095e47ac40089450242049409190e911be095c1ab831909ca188431886ff05910a8e307801f0afa000c0df8649095a0acc32086270932187c1518659118a22f431c83ff119a22ec33484310ae10c9e337860f12fe0c4c32583268cdf007c0df81631c6919960df82b30006001c45b884911de0ddc0848cb513ba35ca331c60f003e0ad45da8bbf178e18ae29d898487d718ac320863f07d6187a32fc51f0a4a380a1f5c62b0c8218fc07183eb01ce380a32ec61f0c1e007c0df82b305461964462851f0a4a1b8a1f5c60f003e15f400181bf0c920c2c30f82b30cb20a8c4628639119a19a41f58a448547187c307801f056a0a8c760898512ed1966307801f056a23c445b85250c970a8c703463f8c1e) (ReplayFast.packedGroup 6 0xa8c1db818111d2023447383a901de359a0c0c0a3080e04fe0758032825700cc00f86e3061a0c44770408d8006001c0468376817b028c02a80bd0f2e04260e085cf0cee179a066c46f224d02f600f8539017a016c0ae80a300660ad40e082dd017e101c47888cf11de0c543c6880b0586148c6e740bf93ae196c3fe40bda4620222051c05b0301022602a85db0111023647781091091022604480550c82016c00f82b50afa000c0038257231e06043948239092e08c404684071092225c4788357066e06241298458811b15f402a86410112095c3948239092e08c4019801f056a0b0419990e9119e023446f4089a4b2015202dd18f00b6015400181bf0112028c6e880bd08ee11d41db8682817b095c0df8dd10006143c2888fc90d0502260448055089e174c3ce82568147022402d8055003e15f400180bd0146058c09581c90276095c74f8477076e01a2051c01f056a070444b80cd04a611ec1f5813b11e2095c6f3850b0a1e028a05ec05b00aa00cc00f82b518ea0c3c22783eb04ae04ec478850b0a1e31cc051c8ef091a23b2044c05b00aa007c15a857d0006001c32080bf011221244788897035e155c1b080bd18e231d40cb8af50a3e145c3648ca30f3604fc051838118de118423d847911ce1c443df88f507ae030a05ec0bf003e0ad40448055017a0332044c05500b6007c00181bf014611dc23a83b70ade2b4402a801f00b602fc051847b08ee11d4044848b02a61904019830f0612060c45388371136150407586d28113007c00183b70ade07cc3208c6b066e213c45380890f9907ce2c6816283070c3c1298c7482a700cc00f81c12326495209fc453014502fe2ed8054817b11ec051c25708be142c28883cc80d316342b7405b81de00ca02ac05500b602f4019801f00d2028c18683111dba323422384df151e02fa051c069003e015429d805b017a00cc2be815303920eac12b813f061e31d40518e1a827f015402d80bd003e31ac6fa80a3888e0d241e58fe907d2028c7ad813e82a7016c095c033003e0c1205fc62504ad01a600f80550a76016c4908069011b0c6419b4069803e015429d80691242016c019857d0382125c24c808d1bf631d46f68253113a02f400f80550a760eac2be849900b643a420f812b09c2101a046c01f0006001c31c892721d241343268295117901a6490805500b602f4019830d02a60cdc1d5884480ab15e40038415017a0fac2bc8007082a104402d80bd003e07040df856d085211fc240842708fa14e4122832307960d2419486c71eb60dc40c1841f06e6052405f8f9b09c2271440f80550b5d016e05e801f056a001c2bc81bf11d601a42088415064e225c04683eb0852109c02d81f287d7007c2be8ab30a71016e11083cf000e15e420881bf08521204213847d00b62712046c1bf1496142c2bf8429090209143df887d00b7023402d43278af2001c03484150822007c15a88eb017a07040df86c70e4e21f4003801f056a000c1b888490afa06fc1b98539029e07243df842f0afe022c02d4069803e14ec8c780bd00d2142c12b83270a16281c12b43279eb60dcc0a4829880d315f424c918f064e047c0e0806922b219542f94069817a007c15a88eb11de15f424c88f1079e01a41df88e70a2215e424185dc875715f40d28111093102f605e8181803e463c07ec11921d2045a05ec0fd003e0ad40018007075602f41bb818107a714ec4784181800e007c15a81a5000621244758181112e023c1e98c8d18d6149464443d3803e0ad44758007034a000c4248181112e023c2be851509320fac1ff88cf020e0f4c22cc98518c50ffe00f857d21d212621f5c8eb112e023c00f8c69020e43a446741818a2a001c00f82b5034a000c42481c10d8e0fac467810703020f4e01981c11ad60c5462d84470df235a20c0c9a70302206205ec3ab034a03f4019801f07a6145420380bd07d604ac92a82c111aa20f40a98df518d6111c1a486f9083d04ae2be85150932125c2838033003e0704186830f1c3631d46f682c111aa20f41ff808b11a604ac3de43eb83820faa05ec4070a2a0694019801f0382146c186830f1c3631d46f682c104a602f444e845905b9146e203857d0a2a12640d28033003e4954160851b062231ac87480bc8a37101c0199255058214540d2801f03823b746468dfb017a054c16e884508b31be42238348880f00cc00f8407061a0c446cc44078066007c6b1830f1ae10f4e0d280fd07a62ddc3208921109e022c3e68407011e229a203c373029d0f4e07e801f0a760f4a1f5c9ef22b10f4e1d581a5003e15f424c8801109e041c87488de875703f40d28327803e14f401982b50006001c19388f110920d5c0c485250a4603ac6de41898756148465481891b910eae65281891b810d5e00f82b50a7a23c4019835701e638821abc35701d635b21abc51f14910cde00f833712ae37ea19bc73f003e2562193c01f0a7a00cc18c832706223b747708d99191a14840c4884e864f0c64118801f0a7a00cc0e086e31bf6358c6fa8c6b0a3e0b04490884f11be023c4f7895e863300cc00f830d060b03cc3714231803e14f401982b50382379492a88f1061a464a07ec01f000e15e420a85390af2001c20880fd04ae0e3423f84810b2a000c01f81c1037e191c50340fd8af2001c4de8411003e15f40df80fd0956))) (q (q (ReplayFast.packedGroup 6 0xf9a0b5c87b10fa220414a895080b31eec43b80591175058e1128153117d057617b924e825722fc45b889310ee085c4bd40398b9e00e42c84109840605ba01cc47704ae0e0408481030066050c00f8003000e144428689bd22a21ebc08c819d0bb61abc17b89cf007218842f185cf025624fc402893302ba43ec0b2815900fa151c0b5882b1f6205dc465412b806604241c085110f5e1abc5818729020604648a882f7033a273c31085cf0bb605c4095816507f214342888fc71336058c32787f909fe11b20b8caa50a1a144401980070af2055c0ac8413144a05ac49888ed113e1fe4442827306b20cbc0b8416b87f2058e4de850d0a22007c2be8fc707e60e44327861b0cd625ec11280bd0b610576552893f1266251c4a287d108e60c5a052c0a50559054e11289ad0c1224ca09fc1bf1a263b0414e8e408277007c78b8f57061e3b9a084c13b0382042416e413b8e8a0e042be862d027607ac357413b8e8a04fc42e8477003e095c09d8678827f007c510813f0e8a11dc1c0801f04ae144432d81530c4619e409d887082a726c43a2413b838206fc1c4838b027504fe3a284770702007c2be81c1037e095c0aa85cf07120e2c7b2886b02770fe410a412b88ee00cc00f81c1000e06fc0b68969011a0e4410a83f904ad041e3cb867881ff1fc413c8876819b15e42e284b124ad02f60ba87db113e03fc44940a38fb629f4564888e8143007c33c409f811a0d8c0e6408d803e0e241c78320811316347744055803e36746c9830f1b7500ce019805504ce09340518089003e02340f5809f04ae18941a481db0db61c8c2f8801f0afa0ce42c882f707a2443c0aa409f811a00cc02a826711ca007c2be81bf07f214240f08154811b022400f829913f6165c0668256806715e404f85dd006602240468055003e15f405086410f36125c2838aa88143116c02a409f81120154019801f0afa001c0df809f04ae04fc20380a1016a068405e83cf0692055415281070a26054c264812b0ade0f7409d41538112007c1e78349006606fc255813b8566490c09d830d061e058c1ed896a82770224019801f037e3a247228dd08257041c044801f014202f41e7834900aa001c05a86410c0e04ac19b890112720efc490410780aa027c08382568257022400f81f2820f022400f85eb019b0fcc2f685850add02961a680208143022409f840700aa027c12b803308b60294044801f0afa1e6c05040bd8112015409f8407013e095c01980a589aa0232051c08900664954186815281430234019409f800e11e4243408d81e604aa044c055003e0ad42be80070146023433b809f097a095c04488f50b9e02d429384db02a9022600f82b5014615f40468055013e12f412b922311da13c4467889706ba188404380330006001c2bc85df04e6177422d864111e2125c11882c103b2217c05287bf01420a3442485570332022436682fb0d1223dc4e688b6814b007c15a808d119e00cc02a809f0af2177c2ee845b0afa028c25e82572446190424b8231058223c433f88ed0cee188400380b7036a11cc932831709b623ba04fc01f011a028c33b857d02aa007c15a85db11d6174447a84670cfe028c04688cf0c4201540438003000e23dc174809f109202bc0d7855d06be040447389670a021e043c587410d921a34224819707fa14641e9409f803e0ad405188f70bb623ac2e888f508ce19dc3108003000e027c0d3912706ed023600f82b511ee43a4046801f056a02942ed85cf112e09cc47a40a5814619dc0468055003e0ad40e08007014a149c16b80b505ee174442f827d11e9029600f82b511d6028c47784f7011a188402a8087000e040c05288e7017a027c08c87630a6d02f62bc88970bba09bc2c7885e813f015400f82b50ba2027c47a827f0f7d02360518621003e0ad4001800721d223bc47b808d054a149c1bb82cf020e0bcc0d98527020619f427b80a30cee188402a8087003e0ad444b84bd04ae02f447587c90ab208fc19580a511ce26f42868539099223b44788231091a0cdc266825121021d42052c559077e02943a784ce817b06cc29381030cfa028c3108055003e0ad422d85cf0142190447a87bf11e211cc066831711ce1434476408d803e0ad405188f721d223bc27b80550cee001c04681cd023202f405a80ad0b9e00d42c940bd8146188402a801f056a001c2ed85d111d602bc47a803508ce217c89287de811b001c00f82b50006212405188f70cfa43a4477862100aa021c01982e105f20bd41bb808d116e02f41b08897020f176c2e888eb11ea119c89340bd8ab606bc0cc86cd0d921ad4384829b0ecd028e00f8a21003e107c00f82b5000e000c42480550066070444b80b5015a18cc22d85cf04ae19048c4867911ea13c447888cf07120e2c139855701120b940838ab10a161fba044c01f056a233c44b836100aa021c0198003000e06fc0cc86cd0d9e1ad437a82590576076442f8035142a20c41bb405b939e165a02ac01f056a060405e80550702016c0b5889680b7007c15a8181017a0154044844f04ae141c47683810006172400383e500b60ddc05181a510920574467810711ce00cc0e0818309de195c09d82c31d3e36141d388e8830723dc31085cf11ea09cc066415d803e43a405ec0a30112016c02a8033003e0ad42be800302ba02f409d84951d3e) (ReplayFast.packedGroup 6 0xb3c310825709e200e40818065051206fc286801d0566215c30280c5003600c402d82af0ffa1fdc3f9880700461f5202dc28900722494415893f120a252c011c5590aa2263200ec02100aa1884019803b04ae13c401c8115079e066c1b680650afa000c0df8619084a00740a78655007e02ec3bc805a803b00e4010803b022a0f3c032857d0c321094019825709e2066c08180030af206fc2ee80a3008602fc82282ef004604b43bc86b7117a224c3dd868b0039028e01c8021007604541e780650afa186421280550c4200cc12b84f10336040c1b68143000606fc0ae8503051e006c01f80db00a605f402d849d05d6207c09680fb0d7e279202dc039248622f446588b905e611947ff40218076007c010811d04ae136c510402180760194019857d00b6056412b80210c320154316922309a6058c27f806b9a4203cc6a6405580aa00ea010c03b04ae019400f857d0042488c510405b80ca00cc00f857d000e06fc02d82b30c2e095c286806b12a605b2035d24510ad016e01d805b003e095c510857d0c5a1424472405b80ca15f430c803b00b6095c02a922302c613fc69080eb1981016e01d803302ae01942be86190072001c0df825709e20154310862d2446056c2698a1f0976058c09280b100b602f40898d3b1a261f9c6768d2f0dba028a02dc1bf069e01bc3804055803e288201dc033003e001c01d816902de0d141b483208077019401c8033003e15f400180070af206fc01d857100d60a4c12b86170566058c02a80dd09fe057c09484db09aa14d42088a25017a0dac02d40bd837e0acc09580bd027d04a60df857d00ca00ec2b886170566000c149825702c6015406e84ff0072007c0e080070af20b744f7859709a61e8c0ae8535016a00fc208807101b5037615c80390066007c0e08d131a02356c690830f01e6052c6a6859718aa13543d1846880ab00ec2b88065037e15f430b82b302c6000c0358055099633b202ac065007615c41498257022e15f430b81bf000601ac1598163007200cc00f81c1000e15e427f815f028e01542cb84d30a6a04a4208813f144a02f414183730ba209a42e180dd015d01560df82b3027601540a980e11b49054e0a981bf05660b0c187813f1169054e0e09255061e3a5a0a3c2c90fdd049e2c68ef080ab007c0df8f191b9a0604742403b823200ec02a814680f30e1c82540558066070400381888077019403c8033023207040038055013e27bc0b3817d06de1a1c01d823e817f06fc1598039079e216c4f4849c80ab00cc2be80070c5a049c2be862d017e019403c8033023200e41e7801f037e057c0be868702aa0e24156861902a601543174153807207040df818b2486298c3b789dd0889042e01c83cf037e042a03cc1190afa185c24a819700f202fc31681770066057c0df82b30072007c003857907ce107c2088f77016a01c4094810d158e298a03cc1bf0afa185c1598495007200cc00f81c1000e15e404f89ef02ce05f41b78535047e10447bb807900e202bc7ad810d0256054c5638c80832f00cc08c81c1000e051c0c4c09f02ce412c1b7838f05ad051e00f857d0c5a05dc0a3904a82ef15f43168033000e049e508816681b300e401980d921b211a2032c17704ae007c33c857d034a488c03281cd071e0bdc4fd866c80cb095c0d2850d003e01948a1866c80cb007c00380390af205dc0cb8033031205b412b867900ca059c0d981a50a1a066c0d781b50a6a10444c88605020641341d2862109e2000c0e081bf07221b1c33384411fca006c0d88126835f007c0d741a582ee095c00f8679000e065c019818902ce05b401c857d038215e40d2915d09b60cf40cd85350822029430d866b0cd21b1c2dc85dc814b06fc05241a582ee095c00f8007032e00cc0c48167007215f40d587c903b20e3c0d2866d0fae05520ecc01f0afa070411f82d7069a07640aa41b38afa0704285862d05f2043c16b418984ae007c82b818902ee095c00f867906a619ac82b857d0c361f5c2be81bf1d9e18b2032c01f02ee065c0198007037e01940b6835320ae06cc15682fb13f506ce00f8177032e00cc003806502da0d4c335905704ae15f430d81898a1a450a032c189003e019429a418982ee095c00f8679137a06d40d7406582ee095c00f8679031200cc2be81c103660e3c1a6806503360b5c0aa922303b3186c3eb866880cb06cc1a68391003e001c01c8579082226440bb83e50066095c33c818902b2188427881970afa07040df81ab04d2040c26d85dd0c5a16e403286690c0a186c34383dd0b2e057400d81b11a123b1c75b85e91c6d06c605187db03620abc56441b3803e05dc00380390af210440e0866d0b7217740d98039003e05dc336866b0afa1f2411f81d90c361a1c8a141d985f6164a0c4c197007200cc00f80070312059c1a990570cd606d429a90eb209506d62be89bd09a607242558512836709a414185f2835f450c33441a780720f3c0df88b5031634f477f829d1cd5069600f857d071e0bd40ccc61b0cd5065e00f8996831300cc00f800702d205bc1a9832082ef05dc12b4181858a0a7445a417786ea007c1c3866b0cda00e4019800702ee12ac0c090eb030714d41b4816e83030dd40198387000e412c1b4816682ef007c1c3866b071215f40df80c882eb15f428787a082e300cc00f800706d2)) (q (ReplayFast.packedGroup 6 0x3af40738d068007066c00141f383e60c8c0f981cc86471634876415f82be027a18cca0908090c5e4a88c30831716340c54315802a1d0a188ca35208e0fea184c0f1013d0c162c38cbe85eb06b46a042f381ca342a176c0e51a510ba634d84d685cb163468442e38b162f32170c2c902b50abe2c382ae8593161c29f42c595823be215dc0ed1b450abe2c58f12854b039c6914071888e17ac12990dd0dd21cc410d80710801049e2c581268547162c64a414f873a053a14dc0e70c510a662c3858b1dc509461288f02852b11d422f42938b0a324a147c58d18950a260c98494850b162c689427f8b1a32da13ec58b1b6109e62c380c71b5d09de1d1846a84e7038c68c426f8b06324a12dc5831df509662c38f0484a3039c68d42438b0e090a122c58b1e9d090e2c58f528473162c79941138b12396a03ac0db00ea044a0c8c58d032108c62c68ec6844b478c63d421781ce338210ac5871da5080e07980e701da32d20fac5a50742115a0f9c0f30b1a3dca0f0c5831ca1076e2c681d98b0e3bba0e6c58d1dd906d62c681b4839316342c38f348383161468f41bf8b0e34420dac58b1e5906ce07780e3189106c62c38c92835f161c68f41a781c6345a0d2c58b1dbd065e0f685d68323161c765418b8b163b320c4c0c71795055607881548303031c68f417b8b1a162c64c41778b16161c7a241758eca2a8a0b5c58d02d505c62c38efa82d7161c78e40e981de038c0748cb482c7163479041618b1a162c78f415f81de05520aec58b1e1d056e2c38f0c82ab038c68e415381e6379a0a7c011001502d605a8dda82970fbc14941498bd6170a0a3c0eb025632b209fc25b217d04ee0728ccc825b031c702412b81c203946b240558bf201542ea914a8007000c142412980063fba092c00306c904860018a6e822b000c347411380062942088c00305c5043e001816080c7000c031410d80064032085c0030df5041e0018f668207000c8af40ff800641c207ec0030e0903ee00185b281bf000c7cc40dd800640fa06dc0031fcd0336001878e817f000c378400b8006002a01cc4e10071027e04f80bd81ce03cc665409f814a027c05f80bd073a17f406640d981ca2e6a066c0c70b0e0e1466a40c780064412062c53b076102fe2c58cd701ca381a05ece0301ca334a05dc003073a441205ac5831bb902966e980e51989028e001839d20e5027e04f90db013e38346ea80030746162c2c38e1105da383a04fc58d013d028620f8a34813f1554908858d000637641d185fd220a16d2038c41700e1027634c9024811b000c8fd407184420fea032c4bf1f55016e00190c680b3000c1ce81f52041015e001839f001e002c007820f20b61c1c3bd83ed013a2c6202ac003203d00ee00185808073000c262403783fa164c917916a806709b41569196804338040728cd0803f000c1d0921a803b281401f4007891e3fea001c01d24a6000c00e803900aa001c1fb8488800f00e402a85790bba0dcc00181910039000e00e85f10042007423080390066007c00181c1000e15e40df85dd083e18842c986470f460a0c01b80871f8e0e3c04682fb24a6164424287630bc600ec029874700fa09ac0ac85a700ae01642f090fd0ee21e9489f87d080b32a9400e84610072200c491894708c6250a02bc91321fa1f1201dc01d0b220fbc2428007007215e492984110c42118400f81bf04820f2433680cd243a00ec02c80ff02d61fd448987c5122a09dc893403b818e015a01bc021003a15b42f28f9a804300742f8801d007200cc0e085790bba0dcc010819b0e990086010801f01f9008600e8039000615e4010803b026200dc23e847f090201042ee8373029100de010803b00aa001c00e805b0ec600dc01c8033003e000c0e080070af217743638373064220a40b387472095016e01c801d0b32122201dc03b00ab17c400e403b80aa008400e80390066007c00385790bba0dcc33c84e100b641fc24084110a6a00ea02dc0390af21774121801c80ab008400e856d01bd00d62238f8280430444019819d021e007c083401d803a016c035809f007201541e78021003a00cc00f857d0006001c2bc81bf0c5a00d450f82570cf20724287851102ea01941c3836902e226ac7e4876d02ce104424e904b144a01c40c58113021a0b0c55b406580aa15f404f801d0c5a01940e0850f0a2205d44d581630216069c75a82c11e2d00d602a857d013e18b401a409f803a0be402d81c106de0b5c035c13304ad016e00e8537003a13e412b405594960072010c01d1496008201dc9c902dd008600e85370042007401c80330afa0704003803b0c5a0be41b782d70336419483f8167076a095c0be813301b100ee01c8033000e028401a819f016900d61b980a0804315f4010809f0c5a00e4019801f144228444e484688043023401c801d0066419483f80350ba2165200ec065038200ec010836d003a027c16e82d7071e0bdc17a8a1f04ae0154368816280ab13c42be86190c42016c368805480b7007c0e081bf1a42344c6808d5b19da0c3c47b87ef10be07b453e4055806615f427f81592096125c02d817b00a9016e001906080ab039401c83cf1b4a3bf47878bcd098204843fe401d804200ec032857d022a0154167801d0c2e1254052816300d6008c018c0e71e1d008e0798978803b00ec010811500aa) (ReplayFast.packedGroup 6 0xfc415741f18a5a02ea0e6c0e51a2506d62c3858b01ca354a0d2d18922fd059e0cd816682530e8c094812682eb167c1ee41618746420c870853103360d8c26a8339171505060728d2c822710242dd8256817b0af477640aba45a0582036c1750156393403681cd00b60572055c175015638f43728e3d00da016c0d240ab815619c403640ab822605d4055858d00da07c40a08f2f041a3cac05e81b483e301b4792805b0489044e0368175015619c4736806d1cf6083473b80bd1cf2044c0a0c141071506162c58022810b3d040428f3c82eb02ac03680f3030a19c405e8225061205068798361040902f6132908720be45fc03685fb018e05040048671017a02b41468175072506ee2c28ee8830b03cc164850e82eb16742f591750c86170c0dd85c08283167413186610282052205ec2650af902ae055850f017a01b491681b4817b02ac28780bd009e01b451f81750a1e14cc2c58d4d01c6387a05ec06d245a090a058c49b1546092a055c0f10a1e02f4055806d074206148b4808d0b1611a2055c06d017a143c91480190b2e07c402785a50a6614fc055857f033e421c0ff85ff063602c432845978742162c0c2808d08d115fe29f80ab0afb066c84d44698b1a38420c2d22d047102f6078806d0b4a0e847d7806d017a013c0a790f30156061218ec2bd1d7909861879068840b09940c2c20503360612102c1e9063a0db40c2c04d08d202b40c281e4827f098409f820504da08fa15bc2b7013d057e0788cca80db15f4036815e8afb0c24036c06d23b20b6e101857e80db0994843917f00da15f416d457f868e36840728cbc8afb066c026806d0a6a41e42be816902fa15fa2c0c0cb001a407225cc0cb001a00f216dca8b05b501b6914804f08b609940368104895f12bc1d9434781c203ac68e42ab85561872058c347097101b6058806d03c915fe62e83208afb066c02686a920f115e6523857399ca039472442db8a6a0b6a265c4cb20c915c6256826d0cda48622b1c589168d154626a85508ac314bc306455f87aa2eea26dc13309b61eba228c187012500ce102803280eb01d4228455d8bfa0e1e2558abc86f30e1c1bc8d728ab703ac0778d5e8ab30e8c08a436387460d8a115cc7901ca3112111c22b0445155e2db849888a30e8c2978114814b290c0524075874614bc03a83e9206a135422840ab9dea02ac29f4555823e04cc272453f80a214cc358422d845a14fa2a8c2570ec60ecc2a5c481094a41fa1fac4e107e9151e53d8e7085ab180416a84e10c5915063928739078114fe6bd80e119d114de7cb80948a4739d42518e728a430394673451d8d423de438f87310781146e0798e3c8a33063428bc42b144e451400083ee831b1334215814d031a095c52283f30765144e187912e8a1f143410bc2171c99143607280f319d1142e0728cdc8a073944280c5831c9d13fe0728cf089f3039423144f780a2053a271c0e501de331226fc0e519bd135e297830a89a739fc2c18e82899f160c72044cd885629b42de8a128997436483f44c98bd6354a262c0b720fd0b6e026907905b512f607982bc8877039467e43ff88760fea15eca4707fe0af2258c45d18a112360858d4e87ff291c246843301d603941ff8cbc895303946a5449f81ba2fca246c58d0919122e523832880af026c02b849f09163dcc2c682168917291c2458eec893f026c0798057093e291c072858d19d1127e079848d948e43b2245c58d1c9911ce2398eea891316242c68e70834f069c6fe44878aa6391a242c58d1c4d0a862c28e8c853f03bc010429d853e0a7415042db85b6067c0b743bf877e3ada23fc9811c6911f62c4858d1c8109062e08351048111360c888d68797095c226847d079511ee78384251e0911e62c48dbe88e71624783446f8b063c12236c29d19f5119e72c85851cdd11962c18e9c85430a84718429f99ba0a7c680446399da160c67544619ec2453a22ccc5508a7160c62944498b0634b2213d20f084d111669685831a5d11062c28a90885f17ac7ba442983a643940ea44279de2160c77744258bfa031a1bcc0e119c107260e4837887b30f64671441f8d0a3e12209c2a318f11046071809e84fb10442c6827c882335f42c48d74844b049c4c9417b82f6089211cc54b082208e472e44118b12163473e40e981d2332a206cda501c234821dac3b51b21101e746840181ca33da1ffcabf13690fde00b8742806f287401b43ef89521032125c3a504950536215814c87db14bc271412b81c604aa1f5c0f101790fa629785c687cb0e8c2f743dd874604a21edc47b14550f5e9008e2886cb0e141b243ab8756363a1e9c9611c4d0f3e74685851d290f368f08e62877f162476043b581c2341a1d8cd8101c233ca1d5c0e11a090e9e2c68e9c8723398c2c28e80871703bc04f438781d60394657438581d6039465843819b36038468b4377818e076a1b8c9b508650d966c180e119e90d8e298811480071d8c0014361809a053a1acc4ad012d0d5e2c28eea869303cc0da43458b0e1ffa19ecf731dd9092e507824b093e3c3a19bc0e5066d0ce605f8114866f162c6a24333865e16340708d9a865f163468b4327835a0c9a195c0eb01ca32ca193c32703e60e742c5810300450ca60728baa864f07cc1ce83270b16040c7874327873a162c2c3818181ce34842fd81808647)))) (q (q (q (ReplayFast.packedGroup 6 0x1464025c0250a1d00a60148025045500a6012813b016a03a4025808501de027c27f84eb09be00a40749121061e02d40258085004a16140669175040e09344fd84471f021fac607402989be03940148447019b161424483e51cdd00a618780cd0b120ea41e1871b0e3e1c8434886eb0f261bdc10f821d0c76093412a824f03ca07a40f582b9052e0cd45ce802905d60a9c38740cd819a0f941ec40cd8b1212242af87168113166c0448264816b00942d180e9016a012c27580510a5e07e407291fc816b00940258fd70b4603a41ee85628097019c0254079883a297a025c04b002a0e74066838a8097012c09d8085004a01e40728ce719be111c2cd80bb19e20c3c2f58265049a15241e440798096021401280e50a42111c66f8ceb17ca2a145ce404b873a01e400a804b001501e62d180e900f202d40a0c0510a5e44548e886c32382095a05ac0e9004a04ec0c6817101de02d203cc0e90282168c028852f222a0fb42d5807903550506012855a827706b4074c50d004b03a40bb8024825303cc87640e981d204a40ed412b888e402a094c0e90b1a161c0a040f781de04ea074c0670049035e85e8c2e8133080c06b4093825603a202ec05106f9009602e8093004a02641f282a28133024c01281b080bb024c15e80258126009402e859b0252163401280930679017e2cf812880bb009404981da804b02140498155004a026402e8471073a016c2cd810b007603dc0ae8d1d01c2368412e80dd185e3af405c82270bd606d4864823f0cce170420b81510d3a017a0aec39d0216016c15284a7042903e61188bc880bb021404c802508e2017207bcbc917a2129c5e740d7868e368204cc0250126055404c84d70b0e0f94782409982aa024c012805d030a094202ec09305c100960e6817b012602140aa815d030e0b8c1598447077a166c05d81e304ba03742c58d211d8230cc2f590c9036a02e411f80d7004a0004305851d092211440c940258172089c04c81c701f203dc02e8693004902664c7899f013214a41a185c11fa605b20f1c58b081907360ae809303fd06d629681e282bb024c0ae80930535061e04982ae82f7024c0aa858b055e3c1c14681268127161c049817b030e0f940728c52830f024c07280f318a1024e0bd80850126061c23885870b1a03941f28d2c830f05ec04985fd02aa061c18483e50689061e2c384d701ca0f946a1409382f60554042818b036a03cc2c680eb01ca34ac223805b1aa22eac65e80dd17e6098405c86e90dde1c747bc87370782024c202825d0002061c12c41b5831605ec0aa80e501e606d42c3858d1a5603cc07286051a8203cc072814300a206bc6a8830f1a9616b451f851517e6089c13080b90dde1bb434d879500ba1e1c31e41b581e603940bd81f51a81062e07280f31a1d06160288a130856113c12b83f3095d05ee0bd858b01ca31520bdc155030a02140bd858b0b0e16340c581b501ca34bc2238d5b1aa60c3c06e8bf70706132420b859b07f6430412041b58b0e162c07283f11aa5062e2c581cc82f70cdc0aa81b5063605ec297818b0b5208e20c5c18b0896162c2c6823917aa30e4121859f044e1bbc1749114863706d41a442439e6e098461c41b582aa090c22581270369090e0aa80f30636049c121431b80a214cc51f8242835f03940798baa82ab027c0d9831b071602140aa81af063a038c2388d1a835f0e2c18d815501c606bc2c3858d064906be26681ae864b0f9477741558716055218ec0e3065d0c6e1c580e30c510c261d083058b4600ea0b8c5a307b9036607780d8828f03bc0a34085810a05c42b942658a5a07a20b8c125010b0994042830505e20f940b843078b123bf2182c08504ca0b12164c4e70c59099613280850b16161c0728d3b07ca34e2132c08504c507e62fe8557060d0536216852f07d2136451e41278bd60532042c4bd059212f404283150b1a02f6523833c810b163425e81f904ca02145238127017a0d1c6d08abf06e1096628a8108824f096410a80ed060a3bac6148d9b03b6049c28f82272192430412e85eb0b3608fc33385c1082e100c34e908a860b039c2198d1b17d6080c221851f044e0c942b3824d231207a2164ca47057b2b2c6484265897a099212cc0570463039c5d1421581ce3492044c5eb0791021604480851c920496523850e811302140928089010a04942c38efb073a02341784125810a08c40929233036104961189233010a076c1189233148e021410a809b024a09643a18433002a110c1648bc91e1a2a146174231810a0894042842f055d021625e8085046105de10389fa82d700543bf40ab896a3f12042c08501e612f40b583f113a5021607980ab097a08540728d35010a0fc41314085873a06b42358084815712f4055850d01de112c6eb40ab897a02ac07985a5074212f407781770856145c8ad8e16851b10ac8ad4215842a3ae410a8265948e0c8a0bbc45702ed085610a8e39148e146a118c0f3035a399210ac26504620e742c582151da9099652380f30639098e072824581e634da10ac08d0429081607580e5197104fe102813f00da069416a82450665092e2c280c71c9d04fe03681a505aa091430080bb06f2161c2c5813f1e250916102806d034a0b5407580e502420c12106c58b198104fe256813e840b06948ec8378834b01b40d681a483ff) (ReplayFast.packedGroup 6 0x347a066cd1901ce3be42c28efb0b3e0f7418340b7816e039452380cd01e6074465e85851a96036655f8066816f098c0728d3f01d632e40778ccf0a5e01d41fa8c4d094634f205ac01f039a291c1798eb880cf0f2c2054065858606aa00fc065035a007a032c01f00ca0e8c03385850b122f342fe818880cf03941d185890b0a2ebc2128bac80cb007c03283a300ce16142c48c31084a30ca033c3a301ca16145fa8589084a2fda032c065003e0e8c2c28067016a02dc2c481e2816f16240db40b581ca16141ea80ef004202d466a40678b0a03641ea8065003e0e8c0c381db0b1203840f4841b22221c5c22180670bfa031c6d18c9301b6419483f824d04be02dc50d8437244205fa033c3a500ce109a0f4c3a308f5076e68d80b51a3d061e2c283d5074603940758589030e106c88887170886076c2fe81e903df031c6ab41e98746031c65f8c5303364194144824d09c211841618d5483b716240338d52830f0e8c6a284251a850366032801f074603642a68589084a3b0206cc3d50b0a03946868d11016b106c38b844300cf0484050406580ca019c00f80b50b1216145e68175179502d606c852f01ca03ac5d98b9900ea0fd45ca84a31761019e032801f00ce02d45f58589186629c41fe80510a5e29dc0fc40b581ca03bc0758be30b12161405a406780ca007c1d18585030e019c2c481db03c7038c70385fd0259076e69081751a3d06ce0d98c6c80cf1614028852f0b12076c07080670b4607e2033c589241e36942cf80750eea3254221806683b7348468f859f03f106de1d18d21084a347a0c3c5850746162407280ef01d602d466b842519a902d605a85a307ba356c66084a300ea315205ac52f030e0f7405a8d58830f15d42cf84991aaa138465f415f81ca2e82032c065003d037e0718dee816303940778cc880cb161403292250b120f74760406581ca162468881751a25007e00f806506522f22032c01f004f03cc118401f803e01941ea8027016203942c480e3185e02641288f0f09ea380c20d91110e2e037c64840b1819a0f541de8bf31a3a350465e80ef08364444669871718a2110c26586710ada13940db402782be03940718e030b0a009c0588f0c82bf34742c280ef1a96334c013849b1546476a032c3d5003e019410180f301ce09441f58beb2416106c2c291110e2e347c62480df888617ac83f84cb0902037a032c0f301ce0fac01385850162347a013c3d51dea456c221841720621b5c1d6401f839a01940af8c2f17920f540ed85851e1a007c781841b22221c5c6488443009a28a404c819b0a6a042200fcc2f1792161478685891e1e076c066801f02860f545b98b6f0142110c22d90311922009c392415f80ca073407280ef19a6061c6a885890b0a008c6a5801f1a9e128c0f18c5080cb03cc0e680e717d634945d183d501da482c65a806502be346c20d8585028a444438b8d1f0e723124221868506220796265848120fd01965f58ba301e2019462485851a3e007c0f1c45b014107861f581d183a2076e68e80e31c05074607280ef19a5061e5f98bab1a820f542c2841b01d6352c8888717197a3144221819b145214d40c3406587aa03b45848b0d004e1c9403285891a46044469041cd83160c8a0e5c1d122fa412401e40b3807617745108a1b016500ee1d1803a80cf094c03341c9844217ac8d941c78cee0f9a0d8c23d036246920dac3130a4a3e2a0d8c59b0bd61a620d5c25320d9069e11981d08343099c0d080ac834b08d43a4826882a328d4145845e80ef15047bf868502a201da0cecf4f0b063d320aac1551df506562378f068327160c702418d8d0a15020c3c04d021106165e38197185905ee7af826082ef0754753842909ba05b20aec5a3072d05562c18efc82a3329c854414183aa3a9c11081eb0d0104fe00b84f2827703dc0d340e98ada152a06fc59d242503760fd80248127051c04940cd81da0d1a05ac0510ac1029609f8024812b0694012406d80da009200ac015045502460ce823e804f02e412986950d4a3dfc3428027012a024486190a904ea07bc1af822303290226129914e802b00542868015042d019e81880b90a6d005600a85788077180401d40158112005403385a309c605041bc4089802a168c03380df035a17f472881270a01005603380250112005430080bb014a39bc0758d790b0613842a340a58c0202ec23884f8802b028c0528015019a02d423884d309463e7a00ac0a51c4a38ac7178e33088e0c3c03c8c03002a1dfc85a40a58a16028c05280cd8a4638ea052c07109bd022601280670112029471d80b59c7e11c426740a58112389c72584471c9e072c602816b03c102267138e4b00e238d2042c4770141019e0338e37010a17f423e4085889a0e8c2d380c71c7d019e52380671cae0094042923480cf009403383a308d600940428067011208e408884668113021403386010746111c4ad8253090e0e4401d914f0dd2172c86e40858242019e0d68067010a121c0e484a3072102164ad80678746019c30180c680cf166c1ee822507ae0f342518a0c8097117c05040298b0e162c6a94025804a00a4033804b241a0f942a94067804a00a405a808518f2012c72381ad00ce392c5dc8447014a38d406e8c0501722a1472780bb04ca022412684170d3d02d601280290096391c0b88e510a02)) (q (ReplayFast.packedGroup 6 0x16002803b011a001401d801f004e06b45e4401f800a00ec5e2801f1786005c1ce8ba3177e009c5e480e30efe2ed406d8b9700ee2f1c0938074807700140af803b000a007c031804b002e1dfc0558017148e039407780eb174e2ea45cd8b9900ee05845ca404b948e012a01dc00502be007c0028055002e0e740318a4701ca03bc3bf8ba7173600ec06d8ba900ee2e52031c005035d01560728ba4800f019c0e84005803e001452380d9000a291c00f8054800b001c0028063014e005c05880ab00ca04440e640b1800a02c40538063000a028c06fc017073a094416280770289029e0318005000e007c68b8c29014e3bac0738eed089604ea053ceb71dd2075c0538c8f030204aa053c13b067a05841c04063800a001c00f804b002e018c055806501e60394053802281570fbc8a24065885615940554063803e0014025806301e6039403280b1835a0732032c2f5002e019403b81ad18a101960d68d3680c7007c002804b002e0e7407980db035a0742025c0e500ca3422002c007003e001401d8063024e012c0e68d0700ea037a025c04b002e044403a81b30282091c89181eb0d020f842f6822f129d01d600b80510161018e0eb833d18520e0409d80750a56323c05c842700a214bc2cf8415088613a40f589fa8077007c01d80ef01ca049c1bf801f0076005c03140b18a5e05dc1238f29027e05b2053c5831a95024e0a88d3a8097005c086403b81d6039407980f71a1234ac699817f196d0016003801f000a07341d1803b1d6e341c00b80e31bde036c0258fa480770e8c07280b11a12344c00b80db0b06012c6884005800e007c01d8005031e024c05080a7032a096c03b826e814f001c01d8093003e00140c780a700960942053c0070076024c00f8005031e029c054cd1900ee3122053c0e7000e00ec002801f031e024c1ce80a700ee012c0a240a7800e00ec049801f000a063c77c804b8516048402540a19e0e3bf403b8c948127007c002818f073a061c04980db0326038c2c18d1e81270e740438145034a024c005812100b6029c05480a0814f166c05341a5873a021c07d8144831f3ba419e813b1de23bac1d180db0b06323c095c0711ddd001600f80171dd20e0409d8ef11dd6160c777800500e2323a059c60109c20a2201dc007003e0394077803b02560e74059837f01b6051c0a8818f0b06350a0c7c07708a505462c18d388167039407980b3031e054462c80771a9105460a88d41189e04842518d4682a301dc628812118ae0b0c230824d02a1063e69b8c4d1a7e128c0908d3c828f351462a80771a7502ce1ce80ef01ca03cc0c781d1028e336c005859b024233641618461049a016c053c1f10166029c08b418f873a036a095c0e501e603dc6948bed1a4e34ac69983a301b6312c12980890172111c1aa403b81d603940798007003e005c07b8d2f1a5632dc2248d330b3600ec0958005800a062e02d815d018d062651a8a29034a0e5413441879a42036c0718e06820b116c0f2810482bb066c296811680b7450c50589fa800f001c523801f00b603661fb833c80b7291c02ac0f301ca0fdc695400780aa001c00b877f039a044402d80d88223005c1ce82c5028a094c03b825101ae0e7400b81450172057407383eb0222347a0aec1d11e1a04460289085082e057206cc0170efe0e7407980e504c607446a880db18a2128c03b8d4f02223502003c055003e075c06c813b030e3bbc19e83810896001c775418780ca02da06cc055003e075c09d80d91dde0cf41c0800702e23baa003c3a31d6e30a40c0800701b5060675b852b0c22323a003c0010bfa15640cd85150512418c003830302ce442c84882aa81b303cc07280eb016e34b46998bed1a4e32dc69585130dde1a6c39b80d91a5205fe297807507ea04ae62584a31a61036620e900b02562d3422184c5189501760009137083a402c126916f1699015602a80d9002e0e743bf81cd058a0514043807704a201740f04145828a039c1f580db189105160e880db1921036602a801f019a0cf2032c0eb01ca03cc07b8d27196e34ac29883630896420c1fa8c4b1a5212ec0328d3080ab007c02a80b78316039468480b5802e1dfa02ac0cd00a9019e06d8c5080ab007c13180f301ca34ac0e8839d002e036c628805d00ee350200fc055003e019c5e2808d9746291c0738bc880cf007c02a806701e6122a033c0e5174d015600f805500ce02341cf85890b0a06045238f0f065a3c32046cd1901ce06b477c406780aa0234033400383360e7c148845d000502360798a47073e03942c28d4b0b120234011406780aa007c0d6826280ab007c02a806717d630ac52380e7185d019e0338a4701e6437a033c0e517dd015605a801f074a019c05b80d9148e094404c841b02fe347469281450b0a16243978d1f1a421a5c02a862501420ffc22e8221211631220bfca4704a2106c04c83a501ce161478685891e1e0154523862501420ffc221845d0442063c64840d99a32162477e80e70b0a3be477d80cd8746109205bc0b701e6291c0728d510b0a352c1cf85890046042c24680a1094612c205bc26301ca03bc1028d3f199e161469c83a5024234f416184a308c231341269065009a066c22a80ad23be0ffa033c0b7019a291c04c806701ce07442c280d91e19019e52380991a3a0fac55f858500ce) (ReplayFast.packedGroup 6 0x5141f580990002000a007c01f148e003c18a8c2e801f007c52383bd001e013c00f8a4703da175c1f18c90809f0014092801f803e1634027801f000a01741d185fd04950176002850e809f0014906801e8057419c01584bb171241fa00fc005003e0054027805d067a161c02f8eee80bb007c0278c8f000a00547748eeb0b0e04aa027c05d058a01740388005003e0054027816b06b230ac0cb8bc480e30174002801f05e2005202ec04f000a007c00a858700ba01c42cf85ad01120f740f080d709ee065c07c4089800a017400f80150b0e01c4193812680e3347c07380e31e1a381426b82ae80bb001400f8015009e017404480a100e20942050c47102d60d640c24089803e013c02e8005002a162c0388f0680bb001400a85871e0a347c07380a1055d013e00f8c49009e039c648404f873a013c6498425000a104a027c0050043161c00a401f803e017419e8021021e013c193835b08b6029c509815b0b0e0aea010c099017e0e74193802103c10176002801f0a1d008629a8114803f007c1d180210bfa017400283771c8d01760b8805c80ef199c2dc8123077101760028a7b09761dfc0b585fd074601dc04f8089064e031406383d104e60f1438d871f01c61a5c37587331a362fac02e8d1e81130014520407782d629ec3bf85fd00aa13b42b68509095e450c89c4057809a17f402b40598746041c02385fd03360a2426a8257019e04d202bc19b070e095c06881348063095c27680e90b7500860028225006200841938005055e162c69080e100b23692018c3a3018e00c2010c0a3000a338407080571ae6008402cc05b02ba104202bc3a3018e008202ac361009a15640cd8289091e154200fc277003d00ee53d814b00b1007e1d1803b003e042c0ec80051c8d007e30083a3018e007c01dc601017615c4018c2af00430014281401f8472001600282cd003d00160028021003e0154018801f004208f400280cd234a166c0a48613018e002433b836907ce0782018c3a3004210940024021804200c401d8d29004200c48fc403b804200c468d8005016a04fa018c0210062007c02b80771a72344405480050bfa06b401d8d5718a603f4044405780ae00c4010810500ae008405880570062008406f8057003e00c401080b70b0a342205bc5850746001408180050bfa0e8c699830f1c5a312c20f814680ef291c0544057803e004c3a1801f0062008402b824500260e941ce800500c601dc05b4105948e037e2c280f31a5502c62c28d26815303cc6a540318042347c4c180170e86008402b8d1d1a0e005c1ce80a901e2036c66540218062044401040318042291c018402181be0084058810481bf0394010810500423c1402b8356819b004c80d823301b2075410484d080ab1684330823d029100860728021003e0b1400283a30bfa01540638efa80ab0014009877f0375008600f8021019a046c11e80df0a9a046c11e801300aa039c7868c910832043202ac013000a406c02a40df823608f42a68005007617f41d1811b0442037c85480fd8d0a051a066c021003e03340e680e717920f5407e8c910ad601c478640fd813207840098087028a1614786823d00b6450c1fd87af0a122a7a066c021003e00141d185fd019a2efc1ea803b190a15ac0638ebe819b00142fe83a30042007c071803b018e00142fe83a3002603341ea82930ad603f409640cd83ae2e5c5e584fd083203320a8c0c71925037e07f81b28043007c01080de80ab046c119823d008e015406581a081bf0cf400980fd0275008600f80df002600820a3c4470e4a1ce418c8ff2819b111c06640df81be0732086c44704a603360dc8ca705bd02c6066800481433c342388c928127082c1544057802e00863bf8004801f3be402b8bc8800b00841668005001e0434511820f023645f439d824880770e8c71640218076008405880e5007600841df403b804200ec0d48f9d01ca00ec0d480211f4900c67fa81e0804300ec00980310142024c8d2870d047a1f0417d82b10696051c0a8820f1fca03bc024802082a3004c68d825101c60e8c010804901fe3f920a3d1a50e1a0bec15883410696011c23980eb028e03bc010816708f1051e6d58167053d04fe07280f31a81028601d81a9012700c404980a101e60672050c093006200ec00980ef01fa0082049c1950063024c01d8031014206a4011c0e5004603cc2c48d2a814300c4050803b012600c4009813f02aa057c3a18151028d057e072803082ab0e7403b8062827f00ec009809300620e74043806381e6018a018c093007600c4386820f027d05060239040827f469438682fb0562004c09f8fbb0092078209fd1a50e1a0bec15883410696011c04c816703c100c6049813f0062160c0738f0c8143039404e4093835a00ec0d8803b0142039404e80e5148e004c05f809300ee116209fcd1f0b063482050c427148e0554523803b002601dc09f8583017e028209fc0bf1925044602b8004807700ec002410581ca094206cc013034d0156107858100a902c668980ab8b123422046c08d1a4d029e0828539037902762208444811b162469d40678442166c2f5809c80cb031c696406381ca001a02ac00f041e046c511917d0396412417e900480970134056819b2039007e00f80048077083c08d8a2313f6091a00fc00f041e046c8be85f30661))) (q (q (ReplayFast.packedGroup 6 0xa0c140807b01a6010403f85110719012e02f801d008e0e8c04d80df019601a483f83a1013e0e8c1ce8671056a14e40254069803a3dc400480cb015e017c0838671021e149a02fc01d008e0e8c04d839f0036017c04380cb1ee201a4277878d0f961744061893c80d3017c09481310266011c1d1809b00d101f61b7855500f9017e02f82110be5017e00e83a3013615dc02f85dd06e609a202fc05f0be201ac2f585f100be011c1d1809b073a0e7c1d0801b00fa02048c78143011602c408e823f09ca1b9c0be84f1019210e46f182b3121a23043fd88230a9e0c02045ca2100be01f41d1809b05b245c408a80a68103017c03e83a30136045c08c82d921d2084c053407d86ea0dbc08b403f807e163c01e407b8746026c006837304d2034c3f1405f808e0e8c04d80df003a0e7c277878d143e247c426808f011622943e5837301a609a200ec0470746026c00e805e80d30e8c1ce81230192378c159806880973794479856f01ae121200ec39f074204d400e85db008e0e8c04d800900a6006c0258087015a42740cf807b05ae04341d1839f09de1e343e588dd04e203041ae86f30d4d01ee1d1839d0152423c259404b874600241d0804b06d219d40e3404b873e0e84394800d009627b402ec04105fe00fa025c39f07421ca42bb800d009608dc21a808080970e7c1d0845f0012003423a847700ba010200ec39f00120e840068139027a01ec0b7816d02fa012c394845f047611d4020803f003a01fc17f82870121012e09c800900f605b40be85db02de04f43dc80470746026c1ce800d00a6021c22a909d033e095c84788a11bc601f403f80a9047e0a1c02540a98746026c0828107015101f61ce857b074210e42d390fd115a0afc30b407b827a050c2ed83a3073a00241d0800d00a6034422a80ad0a6a056431b881300f601f421c85a70b7e05e445940d1827a176c02383a301360e741cf8009074200343948fd304760104259853500ba0344450413d873e0e8409a4139873e0e8409a85db001a04e41cf8009074202b4394813d00fe0da44f68041007e0bfc1cc413d873e0e8400480ad052904e60a1839f00120e8402983db06ce05940ab87b900f601f44548813068611d42a2832108be021c2e788ad0c8a44b419f88b2826b0354065845e825f379408f410b87460e8429e8de5021503f66f280fc825b31f4095c43b1d25049e2368e9081530e8c1ce857b073e186c054411f87460e746f184b7125d03f606f8a8703462142058c131072a0e2402383a301360e741cf800d023a139428383af07760bec6f1806981622302023c04700060e7423f4047871603f4093806909b6011a07ec127019601a41d1809b025204c409980fd023e0e8c0cd81e0823f0e8c1cf84e5023d04a606583a3013612e4533919b023a045407ec0fd05b1049e1d18015073a07ca084c129067903262bd81090191048e1d1839d0965045609882f7023904461d1839d00120e8490e91e50cce0d4c7e741098af6186c1a6861680d304441c4838f022a041c0518a1f027a028c00a800902120c84034809e820f0e8c2bd839f020e18b42738421067504561d1809b073e13bc16e8115024604541d1809b05ba0e7454c83a3073e13bc1ce812a822b0e744e383a301360b741cf84ef024e04bc77f8e6b0582045446e412787460e74425411187460e740888127025a03b4425412f873a130446e82c1027104b61ce89c6824f0e8c088809b05ba0e7c277839d0246049c095c12b153635da095c39d097e23741618ab8824f0e8c1ce8a9882470e8c1ce839f058e237426384c313c104561d1839d022a2ab41ce839f0982058a08ac39d136504460048111022a048c00a80cb1ee202b40cf810d8ce20024006810c824704540888009001a0c9c09180cb1ee202b40cf810d827a043422a85cf073a15ec2bb83a1047e1604156828704ae41ec84784390332170a091c327022a002450f8123027a0422092c3a300120e840be853502d1048e1d18a1f064e045400483a1030504560888123002a028c08a41238012032c29380ac822b0e841d1853d013e0ad4034c069022a23ca034c39d00d104461d1822d064e0adc087c10f022104561d1839d074220ba088c3a3013600341b9826901a60a0c80e410f874600241d0800d04be099c29a823f021b05f44b281408217231c43781c51115041e17c82f70971041617e82fb097103f6004836b06da02b2078c2ef201204bc1bd901680c7018c0a240e181320092010c58300ea008405a85fd074603840728c4b0b0a103c62940e1874602d42fe8c8f0b0a054203acc5501ca3252028c52f00a202d451f814d00e9037e62380e51905028e00280a281af0c3474540d189362a8c6f140cf8eba0092066d08d04ba08fc16580cc81430b2c05040cd84ba07dc0f340bf86c601640b040bd804a476404a40bb85fa0bfc0e940138026425c16980d8816f3f5417340b1853a0f4a054c4ef1bc61e3449540a78972028e193801481430b4411a409b943a01b204cc1fd13f5011e0658047033604d2044c00509bd01c6251800280bf017c077815280bf37840788e9280bb09ac03f404f8b0e0e9a013c0050899000e027858d0005003e2468d4a8007000c05e801e8007007c18a801f0136000c007804f003e291c07380d7004e065c6244003810e003c00f8a47073e) (ReplayFast.packedGroup 6 0x39402b80fb06c600d4187821f0dd21c747ae81df057200ac501405781ca0054051858d0b1600d46978075061e13dc0088f85031a351200dc05901ca006c24983270db21bac2c6805d00ae087a02ec58b00ba342200dc0a500aa005400d80e506f2066c05f80b300ae33bc1618f6280b302940728cdd014a0394025895c80af0164187805700c2029407291bf0ad2005c6994059861e03941d185fd00b216140f74059803a34ca02bc30f01ca001401a85fd003a34cc1d1858d0b0a031c7404035800a356c2c58cf0802700dc2fe801d148e0e8c06383dd00b201ac00981fd143a435c21f905f039e09342ec85cd01ba08841a891bd05560f4424d803500ae03942c28d43175a2fd469c8c530172106c22389a880af153410d86ef0e320eb42c28316806b007401a82ed1dd500d61d18103003a00dc02c806b03fa073c1a7801320be432486b8201049a15a40008a1d0bfa031c523805702da145403e8d091a2e349c6998c4b061e00d203ec01d00fa0394777407d803a03945e18c8f1d6e18446144059800a007420383a30bfa031c2c280050f55004e12e801280af007409d4019803a0e8c06d805900ae006201bc07d00fe0de4002803706c901fe0e1801d00fe03ac001858d014a3a3203fc5fd003a0e8c2c6827880fb17f41d180c700fa0074226407d800a0ec401bc5fd003a291c03e8037092901f60fe8a1d003a291c255831e80ab0154712407b8b1616346938a47003a34ea03bc58b00e901ce16582d1047d002e1ce8017001501be0728e9280db0864001406b819a02f2034c0050019018668280e51d31017600e8d1280ab00140448e34805300a4231405385ce3e9c8a1404b803a0102023c04b008e014c63e404b81320172023c1ad0096011c02980991d25012e023809900a60152023c05300ba015402e804b00a6011c4b04053800a014a00fc005003e38d202fc0f30005015602f80f3007e015421d405f808e100202ec3f100d901562ce83dc808f011c029c327009706b4287404787e21d74002812c8077001401d800519e900ee2c28cf7007603cc67e403b800a00ce00e80428063007401e8fa31d0e06b40188417003a3a6400b839d0b3600cc06d8de1039206d2019c1ad006210c45238e8f002e037c522860a8063007401e801707fa3f141db85831d2a06a405b401d816a012c0298033003a011c748401d8076014c53d80310c6e00741cd80c4803b00cc025803b082e29ec0b5835906161454201872f0d2e015426a8257086203a400a805d182a2ef406f801d211501760258a4700063ae42388c8480ab0ed40018364809712b404b80b502d6012c195804b0076014c53d80310c6e13541858257094a14ec21881e5002a03940df404b8076105c0298a7b006218dc187804b09aa0c2c12b84a50a2a14ec21881e5002a03942a18f8b02e5012e018830f0076105c029837901ca03ac1858cbb17c214548e24033895a00ca01dc03b14f5011e0018eba807712b40a583b2806312b401880b5006700cc04a4031835a00c42fe84ad148e0e747528d0500760c2c24a816b016a145426a8c191c66011c006847101be01540638ded00c23aca023c4ad02260f7201dc031035a0eaa018c1ad148e00c47808a470062039469f4031809605ac25680470e4a00c453d84a1076500c625685fd006200ec218825680770fcc1d9861700ee186a018c5fd095a011c3928053092a12ec1e283d1076610f42b685fd095a011c39280530076291c24a84bb078a0f1c1e880c50062161c21140538bfa0e74182404b8bfa12b40238725092e145439c8005073a125425d83c507a20c141d990d11ce9011e00283590076011c02584ff1efe07b453c80e51ab9012e0728bb2808f000c76240458b121192021c583007901062c5803c807f162401ecd0101ca3a5a00ecc130452258a004c00901fd003674880e519f50026006805300360e741d1809b0012070c002801d041602ec8c18093007a01bc03984b71bc6208c3fd890d10d224d42a7850501ea03c200ec39d0746026c0048005003a011408d823d01da13ec74d401d801200741ba803f07460e7c03e403f801219dc00ec20f01b10026025808700be011c1d1809b0cee19c401f80d30012007411f8041007e002406a806a8083287c0928042803b0e8c2bd839f026204dc17c82c88013017c33886770096021c02383a3013600241d0801d071e0c8402082cf143e0f7c021c3a30742027c29e80fc8083017c0068069008600fc2bd81010c59007602f8677007e034c11f800d00d2010c004801d0566017413d826c803b017c33b803f01a608fc0068069008615dc00e80410bba19c40258087002a011c1d1809b073a0e7c00483a100f60204041835107f24874091807e8103021c00a83a3073a15ec1cf83a1057e09ec30e807f9bc6230448d849d088e049a03dc17d24e6042a034c03f01a603542bb801d0082177402f86710cee011c1d1809b073a00241d0800d0bd6084c11f853508720174034817d24e63794088811e80d30e8c2bd80090742020c4fe806880bb47548bc403f8aee007402085dd001a017403d803e80bb15dc00e80410bba017c33b839d00120e84006915300ba08fc5b385f10bd610e2034c39900d101ee2bb801d00821774288848280d305b4097404180be19dc02580870746026c004800d04d2)) (q (ReplayFast.packedGroup 5 0x5c0258e2e802f004c0198001002642b2000c0010012009400b801d00260e8c0158cff01c6036c00f402b8026010a014c0010055009601480138026417c0fe80a48027033c000802500260024213402d80120112015ce9500660a82014c009079d007e0048df9000637a200cc00900023a52004c0010012006400f80990149007e523801f1c4e3a342c48021807a004e2fe83090025006e05081cf00e5006600480190002000c4c0401983860294004800112c1002e00080028013006400e800b0002002402040198016070c052400b801600363ae80a480171464523800b0002007a005c00d000200c471340098006489a000c00b0002002407580e50eba32dc2c480371981002e0008009000a0e12000c009000a0394523800119f2002c00b8d2703fa00642ae858504ae34e42fa85928033291c07280010012002c00b808c8017002400280e5148e00042b48cf88003006c004800b000200ac00c800b009a002400280e50052037c070802118a500a6072801900160124004800500522f9c223801b000201340168a47035a018418780790f5604840c485eb08be02142c8402d800a15a4679402b8ad201a2014c00b000215a4004400b8036002407280130052344c00580aa8053006c004802f005a0064014800905aa14c4015402f803200a4298801b0012004c28a83a3005e0b54015402f800a03940348061007a33dc187801701b6037c22384050e6a1ce43ca86850ca6087403387aa8053006c00c8009000a039452383a3005201a401d87ab008e00b467b8017016a053c06d80df00a6182a016c005002600fa014c00907ea06b4015401b803214bc00d83f508960024028800501ca00a467b802ba31245ea014c019001201440728589005205c404e4029800a05d404c803c80370064004805101d6039465b85890b0a33040ba8cbe803303bc0728009000a331c0fe875d01ee16144fd8cd4801303bc04f80e5148e002403d8ce480130394052800900aa163402e4009814a03941d1800919ba162c01e801d0bfa031c02740098012094c12680eb01ca006c014801d006a01ac00c828e805300a401580fb06c209f484f85eb005e00b42ca402b80ee005200dc0e5003600541bc806b017e066c01480b300b64624501401b81d603941d1858d0b0e006c00e85fd00c9006e2c3858b064e354c03a818b19810026072801b00122e742c5858d175e00745d2400980b20394015801d00ae002403582e5064e0074072858d1a662fb4113806d007101ae00c8014807300742c680391a61015e07580e5006b09fc657402b81d60394015820d195d00ae072802b050a337a015c00900b2) (q (ReplayFast.packedGroup 4 0x7840f682c3093e05ec0ee40078002005c0848003000203940798019010e0e7400880068033003c0018019073a00440048003001a0004009800b01e6039403180711aa100660058013002e00040068003003203cc7988071192d006600b8001001e002c009805f1e5d005e2c68004802b001400081f2801f0014000858d021200140018001002a03942c3858b0c420e740078d4c802b03cc001400d864e0012001c00b0006004a005c00b014a070c002c017002a0014006800a802f000400a80170032007c0118585003a006c01084a9004d006e0fe801b0bee4002013c00100423c32012c001035e03e2011c001004607f44fd8426804303cc07381c0803f00548bd8016803b000416d40198002042200bc015002e00640028c7c803300040028cfc802f001400080e700dd0056000850e802700040e6400b98fa00040954009955e000600085870002002400a8017003a06440058012802f004c004800b1dc500562c580008027004c00480288003004c0008015000a00840098001002a0014016801d000200540098005007a160c00980050031000600f80170002001401285851c6e0074267402580020024002801f001638fa00fc009002e007c00e8298803f002400b80270001005e00580018002002400980171c5e013c00480130002) (ReplayFast.packedGroup 0 0xd000e003c000800b0006004c00280f301ca354400a80250012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30582 : (runProg 6 (evenMask 217) (s30582,get4 s30582 0) p30582).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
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
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h67 h74 h85 h89 h110 h111 h115 h116 h119 h124 h127
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have good : Claims4 f s30582 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z4102,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 Z1022 116),Z5066,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6945,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2933 113),(R Z7436 u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z297,Z4334,Z297,Z297⟩,⟨(R u96 Z1229 96),Z5264,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2071 112),Z7092,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3320,Z7560,Z3320,Z3320⟩⟩,⟨⟨Z478,Z4570,Z478,Z478⟩,⟨(R Z1463 u124 124),(R Z6170 u74 74),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u48 Z2259 48),(R Z7224 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3589,(R Z7704 u89 89),Z3589,Z3589⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4779,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u32 Z1637 32),Z6570,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R Z7320 u85 85),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,Z3858⟩⟩,⟨⟨⟨Z160,Z4162,Z160,Z160⟩,⟨Z1095,Z5139,Z1095,Z1095⟩,⟨Z1948,(R Z6974 u85 85),Z1948,Z1948⟩,⟨Z2999,Z7473,Z2999,Z2999⟩⟩,⟨⟨Z335,Z4396,Z335,Z335⟩,⟨Z1317,Z5436,Z1317,Z1317⟩,⟨Z2146,Z7143,Z2146,Z2146⟩,⟨Z3385,Z7598,Z3385,Z3385⟩⟩,⟨⟨Z567,Z4630,Z567,Z567⟩,⟨(R (R Z1514 u85 85) u89 89),Z6237,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2313,(R (R Z7245 u74 74) u89 89),Z2313,Z2313⟩,⟨Z3647,Z7739,Z3647,Z3647⟩⟩,⟨⟨Z767,Z4831,Z767,Z767⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6752 u74 74) u85 85),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z7346 u89 89),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z3879⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4212,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R Z1142 u85 85),Z5185,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z1976 u110 110),Z7028,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u127 Z3133 127),(R Z7509 u85 85),(R u127 Z3133 127),(R u127 Z3133 127)⟩⟩,⟨⟨Z374,Z4444,Z374,Z374⟩,⟨Z1374,Z5745,Z1374,Z1374⟩,⟨Z2204,(R Z7185 u74 74),Z2204,Z2204⟩,⟨Z3454,(R (R Z7640 u85 85) u89 89),Z3454,Z3454⟩⟩,⟨⟨(R Z617 u74 74),Z4686,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1546 96),Z6366,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2350 48),(R Z7265 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3680,Z7780,Z3680,Z3680⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4915,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6827 u85 85),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R Z2781 u114 114),Z7376,(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z4008⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4274,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1191,Z5218,Z1191,Z1191⟩,⟨Z2030,Z7059,Z2030,Z2030⟩,⟨Z3189,Z7529,Z3189,Z3189⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z4498,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨Z1413,(R Z6054 u85 85),Z1413,Z1413⟩,⟨Z2231,(R (R Z7204 u74 74) u89 89),Z2231,Z2231⟩,⟨Z3510,(R Z7672 u85 85),Z3510,Z3510⟩⟩,⟨⟨Z658,Z4751,Z658,Z658⟩,⟨(R u32 Z1580 32),(R Z6458 u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2460 48),Z7294,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3760⟩,⟨⟨Z967,Z4956,Z967,Z967⟩,⟨Z1846,(R Z6901 u74 74),Z1846,Z1846⟩,⟨(R (R Z2861 u52 52) u55 55),(R Z7412 u89 89),(R (R Z2861 u52 52) u55 55),(R (R Z2861 u52 52) u55 55)⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4122,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u116 Z1028 116),(R Z5070 u124 124),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1905,Z6950,Z1905,Z1905⟩,⟨Z2959,(R Z7442 u89 89),Z2959,Z2959⟩⟩,⟨⟨Z308,Z4350,Z308,Z308⟩,⟨(R u96 Z1241 96),Z5277,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2079,(R Z7110 u85 85),Z2079,Z2079⟩,⟨Z3333,(R Z7573 u85 85),Z3333,Z3333⟩⟩,⟨⟨Z519,Z4590,Z519,Z519⟩,⟨Z1477,(R (R Z6189 u74 74) u89 89),Z1477,Z1477⟩,⟨(R u112 Z2273 112),(R (R Z7228 u74 74) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3614,(R Z7710 u89 89),Z3614,Z3614⟩⟩,⟨⟨Z735,Z4792,Z735,Z735⟩,⟨(R u96 Z1644 96),Z6642,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u50 (R u49 Z2530 49) 50),Z7325,(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,Z3862⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4172,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1102,(R Z5145 u124 124),Z1102,Z1102⟩,⟨Z1954,(R Z6982 u89 89),Z1954,Z1954⟩,⟨(R u127 Z3038 127),Z7491,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z342,Z4404,Z342,Z342⟩,⟨Z1348,(R Z5440 u124 124),Z1348,Z1348⟩,⟨Z2164,Z7157,Z2164,Z2164⟩,⟨Z3393,Z7611,Z3393,Z3393⟩⟩,⟨⟨Z587,Z4650,Z587,Z587⟩,⟨(R (R Z1518 u85 85) u89 89),Z6293,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2318,(R Z7249 u74 74),Z2318,Z2318⟩,⟨Z3656,Z7747,Z3656,Z3656⟩⟩,⟨⟨(R Z774 u111 111),Z4868,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u50 Z1724 50),(R Z6756 u74 74),(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u50 Z2745 50),Z7353,(R u50 Z2745 50),(R u50 Z2745 50)⟩,Z3978⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4228,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1146 u85 85),Z5200,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R Z2001 u55 55),(R (R Z7042 u74 74) u89 89),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z3141,(R Z7513 u89 89),Z3141,Z3141⟩⟩,⟨⟨Z379,Z4454,Z379,Z379⟩,⟨Z1383,(R Z5907 u85 85),Z1383,Z1383⟩,⟨Z2210,(R (R Z7190 u74 74) u85 85),Z2210,Z2210⟩,⟨Z3460,(R Z7645 u85 85),Z3460,Z3460⟩⟩,⟨⟨Z622,Z4714,Z622,Z622⟩,⟨(R u96 Z1556 96),Z6381,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2360 48),(R Z7271 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3710,Z7790,Z3710,Z3710⟩⟩,⟨⟨Z920,Z4923,Z920,Z920⟩,⟨(R Z1812 u115 115),(R Z6832 u89 89),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R Z2786 u114 114),Z7382,(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z4026⟩⟩,⟨⟨⟨Z281,Z4288,Z281,Z281⟩,⟨(R Z1195 u85 85),Z5230,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2039 48),Z7067,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3205 u110 110) u128 128),Z7536,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z4518,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u32 Z1420 32),Z6065,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2238 u111 111),(R Z7208 u74 74),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3519,(R Z7688 u89 89),Z3519,Z3519⟩⟩,⟨⟨(R Z666 u73 73),Z4758,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u127 (R u96 Z1602 96) 127),(R Z6494 u89 89),(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨(R u48 Z2469 48),Z7298,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3764⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4960,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1851,(R (R Z6905 u74 74) u85 85),Z1851,Z1851⟩,⟨(R Z2866 u52 52),Z7418,(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4134,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 Z1034 116),Z5091,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1920,Z6956,Z1920,Z1920⟩,⟨Z2978,Z7450,Z2978,Z2978⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4362,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1247 96),Z5305,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2112,(R Z7121 u89 89),Z2112,Z2112⟩,⟨Z3351,(R Z7580 u89 89),Z3351,Z3351⟩⟩,⟨⟨Z545,Z4602,Z545,Z545⟩,⟨Z1485,(R Z6194 u74 74),Z1485,Z1485⟩,⟨(R u112 Z2286 112),(R (R Z7233 u74 74) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3618,(R Z7717 u89 89),Z3618,Z3618⟩⟩,⟨⟨Z739,Z4803,Z739,Z739⟩,⟨(R u96 Z1649 96),Z6718,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R u116 (R (R Z2675 u114 114) u115 115) 116) u124 124),(R (R Z7332 u85 85) u89 89),(R (R u116 (R (R Z2675 u114 114) u115 115) 116) u124 124),(R (R u116 (R (R Z2675 u114 114) u115 115) 116) u124 124)⟩,Z3868⟩⟩,⟨⟨⟨Z181,Z4192,Z181,Z181⟩,⟨Z1114,Z5160,Z1114,Z1114⟩,⟨Z1962,(R Z6987 u89 89),Z1962,Z1962⟩,⟨Z3075,Z7498,Z3075,Z3075⟩⟩,⟨⟨(R Z349 u67 67),Z4414,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5537,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z2183 u110 110),(R Z7175 u74 74),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3399,Z7617,Z3399,Z3399⟩⟩,⟨⟨Z599,Z4658,Z599,Z599⟩,⟨(R u32 Z1522 32),Z6314,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2340,(R Z7255 u74 74),Z2340,Z2340⟩,⟨Z3663,Z7753,Z3663,Z3663⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4905,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1756,(R Z6762 u74 74),Z1756,Z1756⟩,⟨Z2750,Z7359,Z2750,Z2750⟩,Z3986⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4236,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1159,Z5208,Z1159,Z1159⟩,⟨Z2007,(R Z7046 u74 74),Z2007,Z2007⟩,⟨Z3156,(R Z7519 u89 89),Z3156,Z3156⟩⟩,⟨⟨Z386,Z4474,Z386,Z386⟩,⟨Z1403,(R Z5963 u74 74),Z1403,Z1403⟩,⟨Z2217,(R Z7194 u74 74),Z2217,Z2217⟩,⟨Z3465,(R Z7653 u85 85),Z3465,Z3465⟩⟩,⟨⟨(R u9 Z631 9),Z4735,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1560 96),(R Z6402 u85 85),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2364 48),(R Z7277 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3724,Z7811,Z3724,Z3724⟩⟩,⟨⟨(R Z932 u114 114),Z4928,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨Z1818,(R Z6838 u89 89),Z1818,Z1818⟩,⟨(R u127 (R u119 Z2822 119) 127),(R Z7399 u85 85),(R u127 (R u119 Z2822 119) 127),(R u127 (R u119 Z2822 119) 127)⟩,(R Z4038 u124 124)⟩⟩,⟨⟨⟨Z288,(R Z4302 u124 124),Z288,Z288⟩,⟨(R u32 Z1209 32),Z5241,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2048 48),Z7074,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u127 (R u119 Z3248 119) 127),Z7543,(R u127 (R u119 Z3248 119) 127),(R u127 (R u119 Z3248 119) 127)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4534,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u32 Z1431 32),(R Z6102 u74 74),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2242,(R Z7214 u74 74),Z2242,Z2242⟩,⟨Z3525,(R Z7694 u89 89),Z3525,Z3525⟩⟩,⟨⟨Z676,Z4768,Z676,Z676⟩,⟨(R u96 Z1606 96),(R Z6506 u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2485 112),Z7306,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3828⟩,⟨⟨Z1010,Z5045,Z1010,Z1010⟩,⟨Z1857,(R Z6909 u74 74),Z1857,Z1857⟩,⟨(R u119 (R u116 Z2872 116) 119),(R Z7424 u85 85),(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4146,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R (R Z1064 u17 17) u53 53),Z5107,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1930,Z6970,Z1930,Z1930⟩,⟨(R (R Z2994 u114 114) u124 124),Z7460,(R (R Z2994 u114 114) u124 124),(R (R Z2994 u114 114) u124 124)⟩⟩,⟨⟨Z328,Z4382,Z328,Z328⟩,⟨Z1307,Z5432,Z1307,Z1307⟩,⟨(R Z2135 u73 73),Z7134,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3373,(R Z7587 u89 89),Z3373,Z3373⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4622,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1490,(R Z6205 u74 74),Z1490,Z1490⟩,⟨Z2304,(R (R Z7239 u74 74) u89 89),Z2304,Z2304⟩,⟨Z3639,(R Z7731 u89 89),Z3639,Z3639⟩⟩,⟨⟨Z749,(R Z4810 u124 124),Z749,Z749⟩,⟨(R u96 Z1655 96),(R Z6748 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R u116 (R Z2680 u114 114) 116) u124 124),(R Z7342 u85 85),(R (R u116 (R Z2680 u114 114) 116) u124 124),(R (R u116 (R Z2680 u114 114) 116) u124 124)⟩,Z3874⟩⟩,⟨⟨⟨Z186,Z4200,Z186,Z186⟩,⟨Z1138,Z5176,Z1138,Z1138⟩,⟨(R Z1971 u110 110),Z6998,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3115,(R Z7503 u85 85),Z3115,Z3115⟩⟩,⟨⟨Z354,Z4430,Z354,Z354⟩,⟨Z1360,Z5636,Z1360,Z1360⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z7179 u74 74),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3437,(R (R Z7634 u85 85) u89 89),Z3437,Z3437⟩⟩,⟨⟨(R Z612 u74 74),Z4674,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1532 32),(R Z6358 u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z7260 u74 74),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3670,Z7769,Z3670,Z3670⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4910,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1762 u114 114),(R Z6795 u89 89),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2774,Z7368,Z2774,Z2774⟩,Z3996⟩⟩,⟨⟨⟨Z263,Z4254,Z263,Z263⟩,⟨(R Z1173 u55 55),Z5213,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2016,(R Z7052 u74 74),Z2016,Z2016⟩,⟨Z3180,Z7523,Z3180,Z3180⟩⟩,⟨⟨Z401,Z4486,Z401,Z401⟩,⟨(R Z1408 u89 89),(R Z5986 u89 89),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2224,(R Z7200 u74 74),Z2224,Z2224⟩,⟨Z3501,(R Z7660 u85 85),Z3501,Z3501⟩⟩,⟨⟨Z648,Z4740,Z648,Z648⟩,⟨(R u32 Z1574 32),Z6418,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2406 48),(R Z7290 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3741⟩,⟨⟨Z941,Z4932,Z941,Z941⟩,⟨Z1840,Z6887,Z1840,Z1840⟩,⟨(R u119 Z2829 119),Z7404,(R u119 Z2829 119),(R u119 Z2829 119)⟩,Z4054⟩⟩,⟨⟨⟨Z293,Z4320,Z293,Z293⟩,⟨(R u32 Z1216 32),Z5259,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2064 112),(R Z7084 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R u127 (R Z3260 u111 111) 127) u128 128),Z7549,(R (R u127 (R Z3260 u111 111) 127) u128 128),(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩⟩,⟨⟨(R u9 Z465 9),Z4546,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u96 Z1445 96),(R Z6122 u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2249 48),(R Z7218 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3564,(R Z7698 u89 89),Z3564,Z3564⟩⟩,⟨⟨Z695,Z4773,Z695,Z695⟩,⟨(R u32 Z1632 32),Z6541,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u113 Z2517 113),Z7312,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3832⟩,⟨⟨Z1017,Z5060,Z1017,Z1017⟩,⟨(R u116 Z1864 116),Z6932,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u113 Z2921 113),(R Z7429 u85 85),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4106,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,Z5067,Z1023,Z1023⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6946,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2936 113),(R Z7437 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z298,Z4338,Z298,Z298⟩,⟨(R u96 Z1232 96),(R Z5265 u124 124),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2073 112),(R Z7096 u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3322,Z7564,Z3322,Z3322⟩⟩,⟨⟨Z512,Z4574,Z512,Z512⟩,⟨Z1466,(R Z6174 u74 74),Z1466,Z1466⟩,⟨(R u48 Z2260 48),(R Z7225 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3591,(R Z7705 u89 89),Z3591,Z3591⟩⟩,⟨⟨(R Z721 u110 110),Z4782,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u32 Z1639 32),Z6581,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z7321 u89 89),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z3859⟩⟩,⟨⟨⟨Z161,Z4164,Z161,Z161⟩,⟨Z1099,Z5140,Z1099,Z1099⟩,⟨Z1950,(R Z6975 u85 85),Z1950,Z1950⟩,⟨Z3009,Z7482,Z3009,Z3009⟩⟩,⟨⟨Z336,Z4398,Z336,Z336⟩,⟨Z1327,Z5437,Z1327,Z1327⟩,⟨Z2156,Z7145,Z2156,Z2156⟩,⟨Z3388,Z7603,Z3388,Z3388⟩⟩,⟨⟨Z579,Z4634,Z579,Z579⟩,⟨(R Z1515 u89 89),(R Z6246 u85 85),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2314,(R (R Z7246 u74 74) u89 89),Z2314,Z2314⟩,⟨Z3649,Z7740,Z3649,Z3649⟩⟩,⟨⟨Z771,Z4854,Z771,Z771⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6753 u74 74) u89 89),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z7348 u89 89),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3881⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4214,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R Z1143 u85 85),Z5194,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1977,Z7029,Z1977,Z1977⟩,⟨(R u127 Z3134 127),(R Z7510 u85 85),(R u127 Z3134 127),(R u127 Z3134 127)⟩⟩,⟨⟨Z375,Z4446,Z375,Z375⟩,⟨Z1375,Z5797,Z1375,Z1375⟩,⟨Z2205,(R Z7186 u74 74),Z2205,Z2205⟩,⟨Z3455,(R (R Z7641 u85 85) u89 89),Z3455,Z3455⟩⟩,⟨⟨Z618,Z4694,Z618,Z618⟩,⟨(R u96 Z1547 96),Z6370,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2351 48),(R Z7267 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3683,Z7781,Z3683,Z3683⟩⟩,⟨⟨Z883,Z4916,Z883,Z883⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6829 u89 89),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R Z2782 u114 114),Z7378,(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z4010⟩⟩,⟨⟨⟨Z275,Z4278,Z275,Z275⟩,⟨(R u119 Z1192 119),Z5220,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u48 Z2032 48),Z7060,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3191,Z7530,Z3191,Z3191⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),(R Z4502 u124 124),(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u32 Z1414 32),(R Z6058 u89 89),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2235,(R Z7205 u74 74),Z2235,Z2235⟩,⟨Z3512,(R Z7679 u85 85),Z3512,Z3512⟩⟩,⟨⟨Z659,Z4752,Z659,Z659⟩,⟨(R u96 Z1599 96),(R Z6462 u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2462 48),(R Z7295 u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3761⟩,⟨⟨(R Z984 u115 115),Z4957,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R u116 Z1847 116),(R Z6902 u74 74),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R Z2862 u52 52) u55 55),Z7413,(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩,Z4064⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z4124,(R (R (R u65 Z34 65) u67 67) u73 73),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨Z1029,Z5071,Z1029,Z1029⟩,⟨Z1906,Z6951,Z1906,Z1906⟩,⟨(R u50 Z2961 50),(R Z7443 u89 89),(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨Z309,Z4352,Z309,Z309⟩,⟨(R u96 Z1242 96),Z5287,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2083,(R Z7113 u85 85),Z2083,Z2083⟩,⟨Z3335,(R Z7577 u85 85),Z3335,Z3335⟩⟩,⟨⟨Z522,Z4594,Z522,Z522⟩,⟨Z1482,(R (R Z6190 u74 74) u89 89),Z1482,Z1482⟩,⟨(R u112 Z2275 112),(R (R Z7229 u74 74) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3615,(R Z7711 u89 89),Z3615,Z3615⟩⟩,⟨⟨Z736,Z4794,Z736,Z736⟩,⟨(R u96 Z1645 96),Z6686,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z7327,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3863⟩⟩,⟨⟨⟨Z178,(R Z4178 u124 124),Z178,Z178⟩,⟨Z1103,Z5146,Z1103,Z1103⟩,⟨Z1956,(R Z6983 u89 89),Z1956,Z1956⟩,⟨(R u127 Z3044 127),Z7493,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z346,Z4406,Z346,Z346⟩,⟨Z1351,Z5441,Z1351,Z1351⟩,⟨Z2165,Z7166,Z2165,Z2165⟩,⟨Z3394,Z7613,Z3394,Z3394⟩⟩,⟨⟨Z588,Z4652,Z588,Z588⟩,⟨Z1519,Z6298,Z1519,Z1519⟩,⟨Z2319,(R Z7250 u74 74),Z2319,Z2319⟩,⟨Z3658,Z7749,Z3658,Z3658⟩⟩,⟨⟨(R Z775 u111 111),Z4876,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u50 Z1726 50),(R Z6757 u74 74),(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u50 Z2746 50),Z7354,(R u50 Z2746 50),(R u50 Z2746 50)⟩,Z3980⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4230,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1147,Z5202,Z1147,Z1147⟩,⟨(R Z2002 u55 55),(R Z7043 u74 74),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u127 Z3147 127),(R Z7514 u89 89),(R u127 Z3147 127),(R u127 Z3147 127)⟩⟩,⟨⟨Z380,(R Z4458 u124 124),Z380,Z380⟩,⟨Z1394,Z5951,Z1394,Z1394⟩,⟨Z2211,(R (R Z7191 u74 74) u89 89),Z2211,Z2211⟩,⟨Z3462,(R Z7647 u85 85),Z3462,Z3462⟩⟩,⟨⟨(R u9 Z624 9),(R Z4722 u124 124),(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1557 96),Z6389,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2361 48),(R Z7273 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3716,Z7794,Z3716,Z3716⟩⟩,⟨⟨Z921,Z4924,Z921,Z921⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6834 u89 89),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u127 (R u119 Z2815 119) 127),Z7395,(R u127 (R u119 Z2815 119) 127),(R u127 (R u119 Z2815 119) 127)⟩,Z4028⟩⟩,⟨⟨⟨Z283,Z4290,Z283,Z283⟩,⟨Z1201,Z5236,Z1201,Z1201⟩,⟨(R u48 Z2041 48),(R Z7070 u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3207 u110 110) u128 128),Z7537,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R u9 (R u1 Z420 1) 9),Z4522,(R u9 (R u1 Z420 1) 9),(R u9 (R u1 Z420 1) 9)⟩,⟨(R u32 Z1425 32),Z6066,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2239,(R Z7210 u74 74),Z2239,Z2239⟩,⟨Z3521,(R Z7689 u89 89),Z3521,Z3521⟩⟩,⟨⟨(R Z667 u73 73),Z4760,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1603 96),(R Z6498 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2471 48),Z7299,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3823⟩,⟨⟨Z989,Z4961,Z989,Z989⟩,⟨(R u116 Z1852 116),(R (R Z6906 u74 74) u89 89),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u119 (R u116 Z2867 116) 119),Z7421,(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4136,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 Z1035 116),Z5092,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1922,(R Z6959 u85 85),Z1922,Z1922⟩,⟨Z2979,Z7452,Z2979,Z2979⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4370,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1250,Z5314,Z1250,Z1250⟩,⟨(R Z2131 u73 73),(R Z7123 u89 89),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3352,(R Z7581 u89 89),Z3352,Z3352⟩⟩,⟨⟨Z548,Z4606,Z548,Z548⟩,⟨Z1486,(R Z6197 u74 74),Z1486,Z1486⟩,⟨(R Z2292 u124 124),(R (R Z7235 u74 74) u85 85),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3619,(R Z7724 u89 89),Z3619,Z3619⟩⟩,⟨⟨Z740,Z4804,Z740,Z740⟩,⟨(R u96 Z1650 96),(R Z6720 u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R u116 (R (R Z2676 u114 114) u115 115) 116) u124 124),(R Z7334 u85 85),(R (R u116 (R (R Z2676 u114 114) u115 115) 116) u124 124),(R (R u116 (R (R Z2676 u114 114) u115 115) 116) u124 124)⟩,Z3869⟩⟩,⟨⟨⟨Z182,Z4194,Z182,Z182⟩,⟨Z1133,Z5163,Z1133,Z1133⟩,⟨Z1963,(R Z6989 u89 89),Z1963,Z1963⟩,⟨(R Z3077 u52 52),Z7500,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R Z351 u67 67),Z4416,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5551,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R (R Z2184 u74 74) u110 110),(R (R Z7176 u74 74) u85 85),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨Z3433,Z7626,Z3433,Z3433⟩⟩,⟨⟨Z600,(R Z4662 u124 124),Z600,Z600⟩,⟨(R u32 Z1523 32),Z6350,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2341,(R Z7256 u74 74),Z2341,Z2341⟩,⟨Z3665,Z7760,Z3665,Z3665⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4906,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1759 u114 114),(R Z6763 u74 74),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u50 Z2753 50),Z7360,(R u50 Z2753 50),(R u50 Z2753 50)⟩,Z3990⟩⟩,⟨⟨⟨Z247,(R Z4242 u124 124),Z247,Z247⟩,⟨Z1160,Z5209,Z1160,Z1160⟩,⟨(R u119 Z2009 119),(R Z7048 u74 74),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z3163,(R Z7520 u89 89),Z3163,Z3163⟩⟩,⟨⟨Z391,Z4478,Z391,Z391⟩,⟨Z1404,Z5974,Z1404,Z1404⟩,⟨Z2218,(R Z7195 u74 74),Z2218,Z2218⟩,⟨Z3467,(R Z7655 u85 85),Z3467,Z3467⟩⟩,⟨⟨Z634,Z4736,Z634,Z634⟩,⟨(R u96 Z1561 96),(R Z6406 u89 89),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2402 48),(R Z7284 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3733,Z7824,Z3733,Z3733⟩⟩,⟨⟨(R Z933 u114 114),Z4929,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨Z1819,Z6841,Z1819,Z1819⟩,⟨(R u119 Z2823 119),(R Z7400 u89 89),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z4042⟩⟩,⟨⟨⟨Z289,Z4306,Z289,Z289⟩,⟨(R u32 Z1210 32),Z5242,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2050 48),Z7075,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u127 Z3250 127),Z7544,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z4536,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u32 Z1432 32),Z6110,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2243 48),(R (R Z7215 u74 74) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3536,(R Z7695 u89 89),Z3536,Z3536⟩⟩,⟨⟨Z692,Z4769,Z692,Z692⟩,⟨(R u127 (R u96 Z1607 96) 127),(R Z6507 u89 89),(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨(R (R u112 (R (R Z2487 u110 110) u111 111) 112) u128 128),(R Z7309 u89 89),(R (R u112 (R (R Z2487 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2487 u110 110) u111 111) 112) u128 128)⟩,Z3829⟩,⟨⟨(R Z1014 u52 52),Z5057,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 Z1858 116),(R Z6910 u74 74),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u119 (R u116 Z2873 116) 119),(R Z7425 u85 85),(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨Z141,Z4150,Z141,Z141⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5110,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1931,(R (R Z6971 u85 85) u89 89),Z1931,Z1931⟩,⟨(R (R Z2996 u114 114) u124 124),Z7467,(R (R Z2996 u114 114) u124 124),(R (R Z2996 u114 114) u124 124)⟩⟩,⟨⟨Z329,Z4386,Z329,Z329⟩,⟨Z1313,Z5433,Z1313,Z1313⟩,⟨Z2136,Z7137,Z2136,Z2136⟩,⟨Z3378,Z7590,Z3378,Z3378⟩⟩,⟨⟨(R Z561 u73 73),Z4624,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1502,(R Z6206 u74 74),Z1502,Z1502⟩,⟨Z2305,(R (R Z7240 u74 74) u89 89),Z2305,Z2305⟩,⟨Z3642,Z7734,Z3642,Z3642⟩⟩,⟨⟨Z761,Z4816,Z761,Z761⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z6749 u74 74),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u119 (R u113 Z2708 113) 119),(R Z7343 u89 89),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3875⟩⟩,⟨⟨⟨Z187,Z4202,Z187,Z187⟩,⟨Z1139,Z5178,Z1139,Z1139⟩,⟨(R Z1972 u110 110),Z7004,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u63 63),(R Z7504 u85 85),(R (R (R Z3127 u53 53) u57 57) u63 63),(R (R (R Z3127 u53 53) u57 57) u63 63)⟩⟩,⟨⟨Z356,Z4434,Z356,Z356⟩,⟨Z1362,Z5727,Z1362,Z1362⟩,⟨Z2189,(R Z7180 u74 74),Z2189,Z2189⟩,⟨Z3439,(R (R Z7635 u85 85) u89 89),Z3439,Z3439⟩⟩,⟨⟨(R Z613 u74 74),Z4678,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1533 32),Z6361,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z7262 u74 74),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3672,Z7775,Z3672,Z3672⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4911,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1763 u114 114),Z6803,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2775,Z7369,Z2775,Z2775⟩,Z3998⟩⟩,⟨⟨⟨Z267,Z4262,Z267,Z267⟩,⟨Z1180,Z5214,Z1180,Z1180⟩,⟨(R u119 Z2019 119),Z7053,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z3181,Z7524,Z3181,Z3181⟩⟩,⟨⟨Z403,Z4490,Z403,Z403⟩,⟨(R Z1409 u89 89),Z5998,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2225,(R Z7201 u74 74),Z2225,Z2225⟩,⟨Z3505,(R Z7662 u85 85),Z3505,Z3505⟩⟩,⟨⟨Z652,Z4743,Z652,Z652⟩,⟨(R u32 Z1575 32),Z6429,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2408 48),(R Z7291 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3756⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4933,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1843 u52 52),(R Z6889 u85 85),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u127 (R u119 Z2833 119) 127),Z7406,(R u127 (R u119 Z2833 119) 127),(R u127 (R u119 Z2833 119) 127)⟩,Z4056⟩⟩,⟨⟨⟨Z294,Z4322,Z294,Z294⟩,⟨(R u32 Z1218 32),Z5260,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2065 112),Z7085,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7550,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z471,Z4554,Z471,Z471⟩,⟨(R u96 Z1450 96),(R Z6126 u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2253 48),(R Z7219 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3572,(R Z7700 u89 89),Z3572,Z3572⟩⟩,⟨⟨Z697,Z4776,Z697,Z697⟩,⟨(R u32 Z1633 32),Z6542,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u113 Z2518 113),Z7313,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3852⟩,⟨⟨Z1018,Z5062,Z1018,Z1018⟩,⟨Z1866,(R Z6934 u85 85),Z1866,Z1866⟩,⟨(R u113 Z2924 113),(R Z7433 u85 85),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z4110 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 Z1024 116),Z5068,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6948 u89 89),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2946,(R Z7439 u89 89),Z2946,Z2946⟩⟩,⟨⟨Z299,Z4342,Z299,Z299⟩,⟨(R u96 Z1235 96),Z5266,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2074 112),(R (R Z7107 u85 85) u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3328,Z7565,Z3328,Z3328⟩⟩,⟨⟨(R u9 Z513 9),(R Z4578 u124 124),(R u9 Z513 9),(R u9 Z513 9)⟩,⟨Z1475,(R Z6177 u74 74),Z1475,Z1475⟩,⟨(R u48 Z2261 48),(R Z7226 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3595,(R Z7707 u89 89),Z3595,Z3595⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4784,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u32 Z1642 32),Z6634,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u50 (R u49 Z2528 49) 50),Z7322,(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4166,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1100,Z5143,Z1100,Z1100⟩,⟨Z1951,(R Z6977 u85 85),Z1951,Z1951⟩,⟨(R (R (R Z3025 u51 51) u57 57) u63 63),(R Z7489 u85 85),(R (R (R Z3025 u51 51) u57 57) u63 63),(R (R (R Z3025 u51 51) u57 57) u63 63)⟩⟩,⟨⟨Z340,Z4400,Z340,Z340⟩,⟨Z1329,Z5438,Z1329,Z1329⟩,⟨Z2158,Z7151,Z2158,Z2158⟩,⟨Z3390,Z7604,Z3390,Z3390⟩⟩,⟨⟨Z580,(R Z4638 u124 124),Z580,Z580⟩,⟨(R Z1516 u85 85),(R Z6250 u89 89),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2315,(R (R Z7247 u74 74) u89 89),Z2315,Z2315⟩,⟨Z3651,Z7741,Z3651,Z3651⟩⟩,⟨⟨(R Z772 u111 111),Z4859,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1712,(R Z6754 u74 74),Z1712,Z1712⟩,⟨(R u113 Z2724 113),(R Z7350 u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3974⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4222,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R Z1144 u85 85),Z5197,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1988,(R Z7039 u74 74),Z1988,Z1988⟩,⟨(R u127 Z3135 127),(R Z7511 u85 85),(R u127 Z3135 127),(R u127 Z3135 127)⟩⟩,⟨⟨Z377,Z4450,Z377,Z377⟩,⟨Z1376,Z5800,Z1376,Z1376⟩,⟨Z2208,(R Z7188 u74 74),Z2208,Z2208⟩,⟨Z3456,(R (R Z7642 u85 85) u89 89),Z3456,Z3456⟩⟩,⟨⟨(R u9 Z619 9),(R Z4698 u124 124),(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1548 96),Z6373,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2352 48),(R Z7269 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3684,Z7788,Z3684,Z3684⟩⟩,⟨⟨Z894,Z4921,Z894,Z894⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6830 u89 89),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R Z2783 u114 114),Z7380,(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z4014⟩⟩,⟨⟨⟨Z276,Z4282,Z276,Z276⟩,⟨(R u119 Z1193 119),Z5222,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2035 48),Z7061,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3193,Z7532,Z3193,Z3193⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z4506,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u32 Z1418 32),Z6061,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2236 u111 111),(R Z7206 u74 74),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3514,(R Z7681 u85 85),Z3514,Z3514⟩⟩,⟨⟨Z660,Z4754,Z660,Z660⟩,⟨(R u96 Z1600 96),(R Z6466 u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2464 48),(R Z7296 u89 89),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3762⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4958,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1848,(R Z6903 u74 74),Z1848,Z1848⟩,⟨(R Z2864 u55 55),Z7415,(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4126,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 Z1030 116),Z5088,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1918,Z6952,Z1918,Z1918⟩,⟨Z2962,Z7446,Z2962,Z2962⟩⟩,⟨⟨Z310,Z4354,Z310,Z310⟩,⟨(R u96 Z1244 96),Z5303,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2084,(R Z7117 u85 85),Z2084,Z2084⟩,⟨Z3337,(R Z7578 u89 89),Z3337,Z3337⟩⟩,⟨⟨Z531,Z4596,Z531,Z531⟩,⟨Z1483,(R (R Z6191 u74 74) u89 89),Z1483,Z1483⟩,⟨(R u112 Z2279 112),(R (R Z7230 u74 74) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3616,(R Z7713 u89 89),Z3616,Z3616⟩⟩,⟨⟨Z737,Z4799,Z737,Z737⟩,⟨(R u96 Z1646 96),(R Z6714 u74 74),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u50 (R u49 Z2532 49) 50),Z7330,(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,Z3864⟩⟩,⟨⟨⟨Z179,Z4182,Z179,Z179⟩,⟨Z1104,Z5148,Z1104,Z1104⟩,⟨Z1957,(R Z6984 u89 89),Z1957,Z1957⟩,⟨(R (R Z3049 u115 115) u124 124),Z7494,(R (R Z3049 u115 115) u124 124),(R (R Z3049 u115 115) u124 124)⟩⟩,⟨⟨(R Z347 u67 67),Z4408,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5464,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2170,(R Z7173 u74 74),Z2170,Z2170⟩,⟨Z3395,Z7615,Z3395,Z3395⟩⟩,⟨⟨Z590,Z4654,Z590,Z590⟩,⟨(R u32 Z1520 32),(R Z6306 u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2338,(R Z7252 u74 74),Z2338,Z2338⟩,⟨Z3660,Z7751,Z3660,Z3660⟩⟩,⟨⟨Z777,Z4883,Z777,Z777⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z6759 u74 74),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨Z2748,Z7355,Z2748,Z2748⟩,Z3982⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4232,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1148,Z5203,Z1148,Z1148⟩,⟨Z2004,(R Z7044 u74 74),Z2004,Z2004⟩,⟨Z3150,(R Z7515 u89 89),Z3150,Z3150⟩⟩,⟨⟨Z382,Z4462,Z382,Z382⟩,⟨Z1395,Z5954,Z1395,Z1395⟩,⟨Z2212,(R Z7192 u74 74),Z2212,Z2212⟩,⟨Z3463,(R Z7649 u85 85),Z3463,Z3463⟩⟩,⟨⟨(R u9 Z625 9),Z4733,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1558 96),Z6390,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2362 48),(R Z7275 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3719,Z7798,Z3719,Z3719⟩⟩,⟨⟨Z930,Z4926,Z930,Z930⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6836 u89 89),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u119 Z2817 119),Z7396,(R u119 Z2817 119),(R u119 Z2817 119)⟩,Z4030⟩⟩,⟨⟨⟨Z286,Z4294,Z286,Z286⟩,⟨(R u32 Z1203 32),Z5237,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2045 48),(R Z7071 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3208 u110 110) u128 128),Z7539,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z4526,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u32 Z1426 32),Z6081,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2240 u111 111),(R Z7212 u74 74),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3522,(R Z7690 u89 89),Z3522,Z3522⟩⟩,⟨⟨(R Z669 u73 73),Z4763,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1604 96),(R Z6502 u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2481 112),Z7300,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3826⟩,⟨⟨Z992,Z4971,Z992,Z992⟩,⟨(R u116 Z1854 116),(R Z6907 u74 74),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u119 Z2869 119),Z7422,(R u119 Z2869 119),(R u119 Z2869 119)⟩,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4138,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1036,Z5100,Z1036,Z1036⟩,⟨Z1923,(R Z6960 u89 89),Z1923,Z1923⟩,⟨Z2991,Z7453,Z2991,Z2991⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4374,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1255,Z5418,Z1255,Z1255⟩,⟨(R Z2133 u73 73),(R Z7125 u89 89),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3359,(R Z7583 u89 89),Z3359,Z3359⟩⟩,⟨⟨Z557,(R Z4610 u124 124),Z557,Z557⟩,⟨Z1488,(R Z6198 u74 74),Z1488,Z1488⟩,⟨Z2295,(R (R Z7236 u74 74) u85 85),Z2295,Z2295⟩,⟨Z3620,(R Z7726 u89 89),Z3620,Z3620⟩⟩,⟨⟨Z747,Z4805,Z747,Z747⟩,⟨(R u96 Z1652 96),(R Z6731 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z7336 u85 85),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z3870⟩⟩,⟨⟨⟨Z184,Z4196,Z184,Z184⟩,⟨Z1134,Z5167,Z1134,Z1134⟩,⟨Z1966,(R Z6991 u89 89),Z1966,Z1966⟩,⟨(R Z3078 u52 52),(R (R Z7501 u85 85) u89 89),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R Z352 u67 67),Z4422,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5603,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R (R Z2185 u74 74) u110 110),(R (R Z7177 u74 74) u89 89),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3434,Z7630,Z3434,Z3434⟩⟩,⟨⟨Z601,(R Z4664 u124 124),Z601,Z601⟩,⟨(R u32 Z1530 32),(R Z6354 u85 85),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z7257 u74 74),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3666,Z7761,Z3666,Z3666⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4907,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1760,(R Z6782 u89 89),Z1760,Z1760⟩,⟨Z2754,Z7363,Z2754,Z2754⟩,Z3992⟩⟩,⟨⟨⟨Z261,Z4246,Z261,Z261⟩,⟨Z1162,Z5211,Z1162,Z1162⟩,⟨(R u119 Z2013 119),(R Z7050 u74 74),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z3166,(R Z7521 u89 89),Z3166,Z3166⟩⟩,⟨⟨Z392,Z4482,Z392,Z392⟩,⟨Z1406,Z5978,Z1406,Z1406⟩,⟨Z2219,(R Z7197 u74 74),Z2219,Z2219⟩,⟨Z3498,(R Z7657 u85 85),Z3498,Z3498⟩⟩,⟨⟨Z646,Z4737,Z646,Z646⟩,⟨Z1570,Z6410,Z1570,Z1570⟩,⟨(R u48 Z2403 48),(R Z7285 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3735,Z7830,Z3735,Z3735⟩⟩,⟨⟨(R Z934 u114 114),Z4930,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨Z1822,Z6845,Z1822,Z1822⟩,⟨(R u127 (R u119 Z2827 119) 127),Z7401,(R u127 (R u119 Z2827 119) 127),(R u127 (R u119 Z2827 119) 127)⟩,Z4050⟩⟩,⟨⟨⟨Z291,Z4314,Z291,Z291⟩,⟨(R u32 Z1212 32),Z5253,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2058 112),Z7081,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u127 (R u119 Z3252 119) 127),Z7545,(R u127 (R u119 Z3252 119) 127),(R u127 (R u119 Z3252 119) 127)⟩⟩,⟨⟨(R u9 Z460 9),Z4538,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u96 Z1440 96),Z6111,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2247 48),(R (R Z7216 u74 74) u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3540,(R Z7696 u89 89),Z3540,Z3540⟩⟩,⟨⟨Z693,Z4770,Z693,Z693⟩,⟨(R u127 (R u96 Z1608 96) 127),(R Z6514 u89 89),(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨(R u113 Z2515 113),Z7310,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3830⟩,⟨⟨(R Z1015 u52 52),Z5058,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u116 Z1860 116),(R Z6912 u74 74),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2878 116),(R Z7426 u85 85),(R u116 Z2878 116),(R u116 Z2878 116)⟩,Z4086⟩⟩⟩,⟨⟨⟨⟨Z158,Z4154,Z158,Z158⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5116,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1934,(R Z6972 u85 85),Z1934,Z1934⟩,⟨(R Z2997 u114 114),Z7469,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z330,Z4390,Z330,Z330⟩,⟨Z1315,Z5434,Z1315,Z1315⟩,⟨Z2144,Z7138,Z2144,Z2144⟩,⟨Z3380,Z7592,Z3380,Z3380⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4626,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1508,(R Z6214 u74 74),Z1508,Z1508⟩,⟨Z2311,(R (R Z7241 u74 74) u89 89),Z2311,Z2311⟩,⟨Z3644,Z7736,Z3644,Z3644⟩⟩,⟨⟨Z762,Z4818,Z762,Z762⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6750 u74 74),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2712 113),(R Z7344 u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3877⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4206,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1140,Z5183,Z1140,Z1140⟩,⟨(R Z1974 u110 110),Z7011,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7505 u85 85),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z365,Z4438,Z365,Z365⟩,⟨Z1369,Z5743,Z1369,Z1369⟩,⟨Z2199,(R Z7181 u74 74),Z2199,Z2199⟩,⟨Z3451,(R (R Z7636 u85 85) u89 89),Z3451,Z3451⟩⟩,⟨⟨(R Z614 u74 74),Z4680,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1534 32),Z6362,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2346 u110 110),(R Z7263 u74 74),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3675,Z7777,Z3675,Z3675⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4912,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1765,(R Z6807 u89 89),Z1765,Z1765⟩,⟨Z2776,Z7370,Z2776,Z2776⟩,Z4002⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4266,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u119 Z1181 119),Z5216,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u119 Z2022 119),(R Z7056 u85 85),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z3182,Z7526,Z3182,Z3182⟩⟩,⟨⟨Z404,Z4492,Z404,Z404⟩,⟨(R Z1410 u89 89),Z6045,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2229,(R Z7202 u74 74),Z2229,Z2229⟩,⟨Z3506,(R Z7666 u85 85),Z3506,Z3506⟩⟩,⟨⟨Z653,Z4746,Z653,Z653⟩,⟨(R u32 Z1577 32),(R (R Z6449 u85 85) u89 89),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2410 48),(R Z7292 u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3758⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4935,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1844 u52 52),(R Z6890 u89 89),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u119 (R Z2836 u115 115) 119),Z7408,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,Z4058⟩⟩,⟨⟨⟨Z295,Z4326,Z295,Z295⟩,⟨(R u32 Z1219 32),Z5261,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2067 112),Z7088,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7558,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z472,Z4556,Z472,Z472⟩,⟨(R u96 Z1451 96),Z6138,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2254 48),(R Z7220 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3575,(R Z7702 u89 89),Z3575,Z3575⟩⟩,⟨⟨Z705,Z4777,Z705,Z705⟩,⟨(R u32 Z1634 32),Z6557,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u113 Z2519 113),Z7317,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3854⟩,⟨⟨(R u116 Z1019 116),Z5063,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1871,(R Z6935 u89 89),Z1871,Z1871⟩,⟨(R u113 Z2927 113),(R Z7434 u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4114,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 Z1025 116),Z5069,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1899,Z6949,Z1899,Z1899⟩,⟨Z2958,(R Z7441 u89 89),Z2958,Z2958⟩⟩,⟨⟨Z300,Z4346,Z300,Z300⟩,⟨(R u96 Z1238 96),Z5272,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2076 112),(R Z7109 u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3331,(R (R Z7567 u85 85) u89 89),Z3331,Z3331⟩⟩,⟨⟨Z518,Z4582,Z518,Z518⟩,⟨Z1476,(R (R Z6185 u74 74) u85 85),Z1476,Z1476⟩,⟨(R u112 Z2269 112),(R (R (R Z7227 u74 74) u85 85) u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3613,(R Z7709 u89 89),Z3613,Z3613⟩⟩,⟨⟨Z724,Z4785,Z724,Z724⟩,⟨(R u96 Z1643 96),Z6641,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u50 (R u49 Z2529 49) 50),Z7323,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4170,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1101,Z5144,Z1101,Z1101⟩,⟨Z1953,(R Z6981 u85 85),Z1953,Z1953⟩,⟨(R u127 Z3037 127),(R Z7490 u89 89),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z341,Z4402,Z341,Z341⟩,⟨Z1333,Z5439,Z1333,Z1333⟩,⟨Z2162,Z7155,Z2162,Z2162⟩,⟨Z3392,Z7605,Z3392,Z3392⟩⟩,⟨⟨Z586,Z4642,Z586,Z586⟩,⟨(R (R Z1517 u85 85) u89 89),Z6262,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2317,(R Z7248 u74 74),Z2317,Z2317⟩,⟨Z3654,Z7743,Z3654,Z3654⟩⟩,⟨⟨(R Z773 u111 111),Z4861,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1723,(R Z6755 u74 74),Z1723,Z1723⟩,⟨Z2734,(R Z7351 u89 89),Z2734,Z2734⟩,Z3976⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4226,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1145 u85 85),Z5198,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1990,(R Z7040 u74 74),Z1990,Z1990⟩,⟨Z3139,(R Z7512 u89 89),Z3139,Z3139⟩⟩,⟨⟨Z378,Z4452,Z378,Z378⟩,⟨Z1380,Z5883,Z1380,Z1380⟩,⟨Z2209,(R Z7189 u74 74),Z2209,Z2209⟩,⟨Z3458,(R Z7643 u85 85),Z3458,Z3458⟩⟩,⟨⟨Z621,(R Z4710 u124 124),Z621,Z621⟩,⟨(R u96 Z1549 96),Z6374,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2359 48),(R Z7270 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3708,Z7789,Z3708,Z3708⟩⟩,⟨⟨(R u50 Z898 50),Z4922,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6831 u89 89),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R Z2785 u114 114),Z7381,(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z4018⟩⟩,⟨⟨⟨Z277,Z4286,Z277,Z277⟩,⟨(R u119 Z1194 119),Z5224,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u48 Z2038 48),Z7066,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3202,Z7534,Z3202,Z3202⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4514,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u32 Z1419 32),Z6063,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2237 u111 111),(R Z7207 u74 74),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3515,(R Z7685 u85 85),Z3515,Z3515⟩⟩,⟨⟨(R Z665 u73 73),Z4757,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1601 96),(R Z6474 u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2467 48),Z7297,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3763⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4959,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R u116 Z1850 116),(R Z6904 u74 74),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R Z2865 u52 52) u55 55),Z7416,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4130,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 Z1031 116),Z5089,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1919,Z6954,Z1919,Z1919⟩,⟨Z2965,Z7448,Z2965,Z2965⟩⟩,⟨⟨Z320,(R Z4358 u124 124),Z320,Z320⟩,⟨(R u96 Z1245 96),(R Z5304 u124 124),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2110,(R Z7118 u89 89),Z2110,Z2110⟩,⟨Z3339,(R Z7579 u89 89),Z3339,Z3339⟩⟩,⟨⟨Z544,Z4598,Z544,Z544⟩,⟨Z1484,(R Z6193 u74 74),Z1484,Z1484⟩,⟨(R u112 Z2281 112),(R (R Z7231 u74 74) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3617,(R Z7715 u89 89),Z3617,Z3617⟩⟩,⟨⟨Z738,Z4800,Z738,Z738⟩,⟨(R u96 Z1648 96),Z6717,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u116 Z2673 116),Z7331,(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3866⟩⟩,⟨⟨⟨Z180,Z4190,Z180,Z180⟩,⟨Z1105,Z5158,Z1105,Z1105⟩,⟨Z1960,(R Z6985 u89 89),Z1960,Z1960⟩,⟨(R Z3073 u52 52),Z7496,(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨(R Z348 u67 67),(R Z4410 u124 124),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R Z1355 u89 89),Z5492,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2176,(R Z7174 u74 74),Z2176,Z2176⟩,⟨Z3397,Z7616,Z3397,Z3397⟩⟩,⟨⟨Z591,Z4656,Z591,Z591⟩,⟨(R u32 Z1521 32),Z6313,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2339,(R Z7254 u74 74),Z2339,Z2339⟩,⟨Z3661,Z7752,Z3661,Z3661⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4904,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1749,(R Z6761 u74 74),Z1749,Z1749⟩,⟨Z2749,Z7357,Z2749,Z2749⟩,Z3984⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4234,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1151,Z5206,Z1151,Z1151⟩,⟨(R u119 Z2006 119),(R Z7045 u74 74),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z3151,(R Z7517 u89 89),Z3151,Z3151⟩⟩,⟨⟨Z383,Z4470,Z383,Z383⟩,⟨Z1396,Z5955,Z1396,Z1396⟩,⟨Z2214,(R Z7193 u74 74),Z2214,Z2214⟩,⟨Z3464,(R Z7651 u85 85),Z3464,Z3464⟩⟩,⟨⟨Z628,Z4734,Z628,Z628⟩,⟨(R u96 Z1559 96),Z6397,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2363 48),(R Z7276 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3721,Z7800,Z3721,Z3721⟩⟩,⟨⟨(R Z931 u114 114),Z4927,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6837 u89 89),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u127 (R u119 Z2821 119) 127),Z7397,(R u127 (R u119 Z2821 119) 127),(R u127 (R u119 Z2821 119) 127)⟩,Z4034⟩⟩,⟨⟨⟨Z287,Z4296,Z287,Z287⟩,⟨(R u32 Z1206 32),Z5239,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2047 48),Z7073,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3210 u110 110) u128 128),Z7541,(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z4530,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u32 Z1430 32),Z6098,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2241 u111 111),(R Z7213 u74 74),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3524,(R Z7692 u89 89),Z3524,Z3524⟩⟩,⟨⟨(R Z670 u73 73),(R Z4765 u124 124),(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u127 (R u96 Z1605 96) 127),(R Z6505 u89 89),(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨(R u112 Z2483 112),Z7305,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3827⟩,⟨⟨Z997,Z5007,Z997,Z997⟩,⟨(R u116 Z1856 116),(R Z6908 u74 74),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u119 Z2870 119),(R (R Z7423 u85 85) u89 89),(R u119 Z2870 119),(R u119 Z2870 119)⟩,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4142,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1044,Z5103,Z1044,Z1044⟩,⟨Z1924,Z6966,Z1924,Z1924⟩,⟨(R (R Z2993 u114 114) u124 124),Z7454,(R (R Z2993 u114 114) u124 124),(R (R Z2993 u114 114) u124 124)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4378,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R (R Z1276 u17 17) u57 57),Z5431,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R Z2134 u73 73),Z7130,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3372,(R Z7585 u89 89),Z3372,Z3372⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4614,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1489,(R Z6202 u74 74),Z1489,Z1489⟩,⟨Z2303,(R (R Z7238 u74 74) u89 89),Z2303,Z2303⟩,⟨Z3632,(R Z7730 u89 89),Z3632,Z3632⟩⟩,⟨⟨Z748,Z4806,Z748,Z748⟩,⟨(R u96 Z1653 96),(R Z6737 u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R u116 (R (R Z2678 u114 114) u115 115) 116) u124 124),(R Z7341 u85 85),(R (R u116 (R (R Z2678 u114 114) u115 115) 116) u124 124),(R (R u116 (R (R Z2678 u114 114) u115 115) 116) u124 124)⟩,Z3873⟩⟩,⟨⟨⟨Z185,Z4198,Z185,Z185⟩,⟨Z1137,Z5173,Z1137,Z1137⟩,⟨Z1969,Z6994,Z1969,Z1969⟩,⟨Z3105,(R Z7502 u85 85),Z3105,Z3105⟩⟩,⟨⟨Z353,Z4426,Z353,Z353⟩,⟨(R Z1359 u74 74),Z5606,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z7178 u74 74),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3436,(R (R Z7633 u85 85) u89 89),Z3436,Z3436⟩⟩,⟨⟨Z611,Z4666,Z611,Z611⟩,⟨(R u32 Z1531 32),(R Z6357 u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R (R Z2343 u110 110) u111 111),(R Z7258 u74 74),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3668,Z7767,Z3668,Z3668⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4908,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1761 u114 114),Z6793,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2770,Z7367,Z2770,Z2770⟩,Z3994⟩⟩,⟨⟨⟨Z262,Z4248,Z262,Z262⟩,⟨Z1165,Z5212,Z1165,Z1165⟩,⟨(R u119 Z2015 119),(R Z7051 u74 74),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z3179,Z7522,Z3179,Z3179⟩⟩,⟨⟨Z400,Z4484,Z400,Z400⟩,⟨(R Z1407 u89 89),(R Z5982 u85 85),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2223,(R Z7199 u74 74),Z2223,Z2223⟩,⟨Z3500,(R Z7659 u85 85),Z3500,Z3500⟩⟩,⟨⟨Z647,Z4738,Z647,Z647⟩,⟨(R u32 Z1573 32),Z6414,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2405 48),(R Z7286 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3739,Z7852,Z3739,Z3739⟩⟩,⟨⟨Z936,Z4931,Z936,Z936⟩,⟨Z1827,Z6886,Z1827,Z1827⟩,⟨(R u127 (R u119 Z2828 119) 127),Z7402,(R u127 (R u119 Z2828 119) 127),(R u127 (R u119 Z2828 119) 127)⟩,Z4052⟩⟩,⟨⟨⟨Z292,Z4318,Z292,Z292⟩,⟨(R u32 Z1215 32),Z5258,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2061 112),(R Z7083 u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u127 (R u119 Z3255 119) 127),Z7547,(R u127 (R u119 Z3255 119) 127),(R u127 (R u119 Z3255 119) 127)⟩⟩,⟨⟨(R u9 Z462 9),(R Z4542 u124 124),(R u9 Z462 9),(R u9 Z462 9)⟩,⟨(R u96 Z1444 96),Z6114,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2248 48),(R Z7217 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3559,(R Z7697 u89 89),Z3559,Z3559⟩⟩,⟨⟨Z694,Z4771,Z694,Z694⟩,⟨(R u32 Z1630 32),(R Z6522 u89 89),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u113 Z2516 113),Z7311,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3831⟩,⟨⟨Z1016,Z5059,Z1016,Z1016⟩,⟨(R u116 Z1863 116),(R Z6914 u74 74),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2879 116),(R Z7427 u85 85),(R u116 Z2879 116),(R u116 Z2879 116)⟩,Z4090⟩⟩⟩,⟨⟨⟨⟨Z159,Z4158,Z159,Z159⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5122,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1946,(R Z6973 u85 85),Z1946,Z1946⟩,⟨(R (R Z2998 u114 114) u124 124),Z7471,(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩⟩,⟨⟨Z334,Z4394,Z334,Z334⟩,⟨Z1316,Z5435,Z1316,Z1316⟩,⟨Z2145,Z7140,Z2145,Z2145⟩,⟨Z3384,Z7594,Z3384,Z3384⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4628,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6221 u74 74),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2312,(R (R Z7243 u74 74) u89 89),Z2312,Z2312⟩,⟨Z3645,Z7738,Z3645,Z3645⟩⟩,⟨⟨Z764,Z4830,Z764,Z764⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6751 u74 74),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2713 113),(R Z7345 u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3878⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4210,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1141,(R Z5184 u124 124),Z1141,Z1141⟩,⟨(R Z1975 u110 110),Z7017,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u127 Z3132 127),(R Z7507 u85 85),(R u127 Z3132 127),(R u127 Z3132 127)⟩⟩,⟨⟨Z366,Z4442,Z366,Z366⟩,⟨Z1371,(R Z5744 u124 124),Z1371,Z1371⟩,⟨Z2203,(R Z7183 u74 74),Z2203,Z2203⟩,⟨Z3452,(R (R Z7638 u85 85) u89 89),Z3452,Z3452⟩⟩,⟨⟨Z616,(R Z4682 u124 124),Z616,Z616⟩,⟨(R u32 Z1535 32),Z6365,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2349 48),(R Z7264 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3679,Z7779,Z3679,Z3679⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4913,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1770,(R (R Z6818 u85 85) u89 89),Z1770,Z1770⟩,⟨Z2780,Z7374,Z2780,Z2780⟩,Z4006⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4270,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u119 Z1184 119),Z5217,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R Z2025 u111 111),(R Z7057 u89 89),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z3184,Z7528,Z3184,Z3184⟩⟩,⟨⟨Z405,Z4494,Z405,Z405⟩,⟨(R Z1412 u89 89),Z6050,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2230,(R (R Z7203 u74 74) u85 85),Z2230,Z2230⟩,⟨Z3509,(R Z7670 u85 85),Z3509,Z3509⟩⟩,⟨⟨Z654,Z4749,Z654,Z654⟩,⟨(R u32 Z1578 32),(R (R Z6450 u85 85) u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2459 48),Z7293,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3759⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4953,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1845,Z6896,Z1845,Z1845⟩,⟨Z2840,Z7410,Z2840,Z2840⟩,Z4060⟩⟩,⟨⟨⟨Z296,Z4330,Z296,Z296⟩,⟨(R u32 Z1221 32),Z5263,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2070 112),Z7090,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7559,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z475,Z4562,Z475,Z475⟩,⟨(R u96 Z1456 96),Z6149,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2255 48),(R Z7222 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3579,(R Z7703 u89 89),Z3579,Z3579⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4778,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u32 Z1636 32),Z6569,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2520 113),Z7318,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3855⟩,⟨⟨Z1021,Z5065,Z1021,Z1021⟩,⟨Z1873,Z6941,Z1873,Z1873⟩,⟨(R u113 Z2930 113),(R Z7435 u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4100⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30582 ok30582)
