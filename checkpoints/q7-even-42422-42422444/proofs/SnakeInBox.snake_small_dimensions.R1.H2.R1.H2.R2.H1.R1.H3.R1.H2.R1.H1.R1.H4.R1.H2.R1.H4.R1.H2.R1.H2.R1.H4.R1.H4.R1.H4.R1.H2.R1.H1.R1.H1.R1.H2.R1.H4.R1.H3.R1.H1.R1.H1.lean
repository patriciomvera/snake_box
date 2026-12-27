import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s32620 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3408225) (lf 9224263847445717893170) (lf 286725)) (node (lf 12416622757) (lf 9372026940224896368670) (lf 12416622757) (lf 12416622757)) (node (lf 119861130461395) (lf 13153894433) (lf 119861130461395) (lf 119861130461395)) (node (lf 1153054011731837136) (lf 1125991174495322124) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 118209782161559) (lf 981868287690563608) (lf 118209782161559) (lf 118209782161559)) (node (lf 11585104751533025091634) (lf 8043744282121173909550) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 5973286937) (lf 1125990077601628196) (lf 5973286937) (lf 5973286937)) (node (lf 1153058410315055288) (lf 137449960325156) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 98967590600869) (lf 6862945479326081286160) (lf 98967590600869) (lf 98967590600869)) (node (lf 1564849) (lf 9371900862525073948744) (lf 1564849) (lf 1564849)) (node (lf 14967070927) (lf 1157560358258262098) (lf 14967070927) (lf 14967070927)) (node (lf 2105593) (lf 1071939182068449302) (lf 2105593) (lf 2105593))) (node (node (lf 1360121175547961382) (lf 9297978754052024352796) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 972891882211803272) (lf 141303082745889) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1941739) (lf 7305658325498614562824) (lf 1941739) (lf 1941739)) (node (lf 3506477) (lf 108858631045146) (lf 3506477) (lf 3506477)))) (node (node (node (lf 40134926082057) (lf 3178861) (lf 1098986069003403332) (lf 40134926082057)) (node (lf 93696104730989123407855638) (lf 9298077839840896450600) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134705007206611) (lf 16510099574) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905641205973) (lf 1062958370958917644) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 7969822190145161576584) (lf 1144009971319816227) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107765) (lf 9372062981116543303732) (lf 8389107765) (lf 8389107765)) (node (lf 67626206978075) (lf 1107976778603741222) (lf 67626206978075) (lf 67626206978075)) (node (lf 1144052860663447738) (lf 130853829984306) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 126456052383911) (lf 6862891440528599253016) (lf 126456052383911) (lf 126456052383911)) (node (lf 46734143692805) (lf 8855401037858544992332) (lf 46734143692805) (lf 46734143692805)) (node (lf 1056857) (lf 1157560360137310318) (lf 1056857) (lf 1056857)) (node (lf 3514795) (lf 9002902903167637831702) (lf 3514795) (lf 3514795))) (node (node (lf 3288703017) (lf 8043708243428550230044) (lf 3288703017) (lf 3288703017)) (node (lf 1062970472298815684) (lf 945844441561317384) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 139104127639725) (lf 9224263824355973709832) (lf 139104127639725) (lf 139104127639725)) (node (lf 3359035) (lf 137447141605402) (lf 3359035) (lf 3359035)))) (node (node (node (lf 42334217674757) (lf 3252619) (lf 9224434995226674561094) (lf 42334217674757)) (node (lf 9076653869361651925142) (lf 9298275998224501112872) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426780905495) (lf 1125988427595989014) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440148023) (lf 97866601611286) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 52228882915351) (lf 1144026463994478627) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228341807) (lf 9372026953419035902006) (lf 4228341807) (lf 4228341807)) (node (lf 6241869909) (lf 107759119400993) (lf 6241869909) (lf 6241869909)) (node (lf 139105067245789) (lf 134153707094086) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 101716168335497) (lf 6198817663272125448220) (lf 101716168335497) (lf 101716168335497)) (node (lf 1468220762757857351) (lf 8855419053356566134862) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1777825) (lf 1125974681820692488) (lf 1777825) (lf 1777825)) (node (lf 3408153) (lf 1062939679260966938) (lf 3408153) (lf 3408153))) (node (node (lf 8855234388183685070992) (lf 8043555122140730982430) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 130855844044998) (lf 141298250317836) (lf 130855844044998) (lf 130855844044998)) (node (lf 69826572574799) (lf 15972810764) (lf 69826572574799) (lf 69826572574799)) (node (lf 3162439) (lf 7748515306650433257508) (lf 3162439) (lf 3162439)))) (node (node (node (lf 14295474329) (lf 3391869) (lf 14295474329) (lf 14295474329)) (node (lf 12416639145) (lf 9298122878036193493036) (lf 12416639145) (lf 12416639145)) (node (lf 135804653068439) (lf 17247830042) (lf 135804653068439) (lf 135804653068439)) (node (lf 1144050661371723990) (lf 851994) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 1319069) (lf 1135043453861691427) (lf 1319069) (lf 1319069)) (node (lf 12819226783) (lf 9150566947541339553850) (lf 12819226783) (lf 12819226783)) (node (lf 14832803997) (lf 108862456528966) (lf 14832803997) (lf 14832803997)) (node (lf 140204578889951) (lf 135255768875116) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1925307) (lf 6862945485923151052828) (lf 1925307) (lf 1925307)) (node (lf 40136939708425) (lf 9372026971011221946454) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 9224047651573859532808) (lf 16577847527) (lf 16577847527)) (node (lf 3522847) (lf 945853783786012698) (lf 3522847) (lf 3522847))) (node (node (lf 33538661834789) (lf 8855274911780210950174) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027448521) (lf 141303753916428) (lf 14027448521) (lf 14027448521)) (node (lf 9372026984762366017742) (lf 6979534860) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3162451) (lf 8707809049979369701414) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 4630585349) (lf 3514795) (lf 1071954575231877170) (lf 4630585349)) (node (lf 16443220149) (lf 9150404808059149271080) (lf 16443220149) (lf 16443220149)) (node (lf 14631485651) (lf 17248600134) (lf 14631485651) (lf 14631485651)) (node (lf 1153054011597390000) (lf 97863514603532) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 963870386419859607) (lf 981871586225446942) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819325107) (lf 9371927869829187059758) (lf 12819325107) (lf 12819325107)) (node (lf 16711885015) (lf 1157532867514368038) (lf 16711885015) (lf 16711885015)) (node (lf 69827377979451) (lf 115459861659686) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 125356406571173) (lf 9371765723749927010320) (lf 125356406571173) (lf 125356406571173)) (node (lf 1548465) (lf 9150566955237920948296) (lf 1548465) (lf 1548465)) (node (lf 17114587351) (lf 141303216980072) (lf 17114587351) (lf 17114587351)) (node (lf 3195139) (lf 7305658333195195957270) (lf 3195139) (lf 3195139))) (node (node (lf 11879702695) (lf 7600896313666168111132) (lf 11879702695) (lf 11879702695)) (node (lf 22146564172) (lf 141296371073032) (lf 22146564172) (lf 22146564172)) (node (lf 1941613) (lf 7748434226463977652232) (lf 1941613) (lf 1941613)) (node (lf 3440943) (lf 1107994367903711258) (lf 3440943) (lf 3440943)))) (node (node (node (lf 110512261243017) (lf 3375473) (lf 9076861041537218084932) (lf 110512261243017)) (node (lf 101717107859607) (lf 9150512894450206359592) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443416787) (lf 801729254424723478) (lf 16443416787) (lf 16443416787)) (node (lf 139104664461493) (lf 115455700910092) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 50031738740763) (lf 981884780365135907) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107381) (lf 7896125297933001785398) (lf 12685107381) (lf 12685107381)) (node (lf 8255135827) (lf 891810593559330866) (lf 8255135827) (lf 8255135827)) (node (lf 2072701) (lf 108864805060676) (lf 2072701) (lf 2072701))) (node (node (lf 22542605918217) (lf 6862900447727854010392) (lf 22542605918217) (lf 22542605918217)) (node (lf 1459212463588810756) (lf 9150666036628746534988) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 106390194915959185433296928) (lf 1157562559563251828) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3293449) (lf 9224317875248083648534) (lf 3293449) (lf 3293449))) (node (node (lf 7583703081) (lf 8043744272225569259548) (lf 7583703081) (lf 7583703081)) (node (lf 129757137707204) (lf 1157554855733985288) (lf 129757137707204) (lf 129757137707204)) (node (lf 139104396091565) (lf 9224470989938833129480) (lf 139104396091565) (lf 139104396091565)) (node (lf 3375425) (lf 1126029657402867738) (lf 3375425) (lf 3375425)))) (node (node (node (lf 26939175837705) (lf 3375481) (lf 9224480031222948347974) (lf 26939175837705)) (node (lf 1515577) (lf 9297978762848117375020) (lf 1515577) (lf 1515577)) (node (lf 135804250415315) (lf 90168610816026) (lf 135804250415315) (lf 135804250415315)) (node (lf 1684412239320891446) (lf 10067181590) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 122608365592727) (lf 1135020364117164067) (lf 122608365592727) (lf 122608365592727)) (node (lf 4228309023) (lf 8855337977568157040698) (lf 4228309023) (lf 4228309023)) (node (lf 6241820749) (lf 1062957275004371012) (lf 6241820749) (lf 6241820749)) (node (lf 9445872510601273245884) (lf 129756465823826) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 828759099802173604) (lf 6715326497336932417564) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 179226167328839) (lf 9150666037728258162766) (lf 179226167328839) (lf 179226167328839)) (node (lf 2900002) (lf 91268592222216) (lf 2900002) (lf 2900002)) (node (lf 3522841) (lf 1125990074983677978) (lf 3522841) (lf 3522841))) (node (node (lf 1378131176279400482) (lf 6862999530218191224862) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 1712209) (lf 107762944606220) (lf 1712209) (lf 1712209)) (node (lf 1648379043718479918) (lf 82465117093900) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3342663) (lf 7748524313849688014884) (lf 3342663) (lf 3342663)))) (node (node (node (lf 14228357272) (lf 3506557) (lf 14228357272) (lf 14228357272)) (node (lf 12416622745) (lf 7896026214343152943150) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061571222) (lf 137449758998554) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1144050110474928310) (lf 16509747226) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 319523) (lf 6715299469142098378768) (lf 319523) (lf 319523)) (node (lf 516157) (lf 9298239979323086733370) (lf 516157) (lf 516157)) (node (lf 1826911) (lf 1157559257941311558) (lf 1826911) (lf 1826911)) (node (lf 140204578693311) (lf 137454926381166) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 11068316686594672459788) (lf 8043555121041219354652) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 99135754527527676485861384) (lf 9150666044325327929434) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577781927) (lf 891787497707880456) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 1098976173398310938) (lf 3309861) (lf 3309861))) (node (node (lf 11363464596172608782372) (lf 8043681222930297585694) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 16174948557) (lf 17248206870) (lf 16174948557) (lf 16174948557)) (node (lf 9372026984762097385646) (lf 135247849275404) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3293523) (lf 1098969576328986662) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1122313) (lf 3228003) (lf 8707755023276515573828) (lf 1122313)) (node (lf 31339772796967) (lf 8855274917277769089064) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135158341) (lf 1319016) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528305913909) (lf 891820483057057804) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10330573028833030774806) (lf 927836086473162787) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1126004373065261234) (lf 9371765743541136310324) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14564368537) (lf 1157540564095877158) (lf 14564368537) (lf 14564368537)) (node (lf 1702429936701104186) (lf 134151559610406) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 1324087979945549858) (lf 7822347307946563190800) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1515681) (lf 9298276015816687157320) (lf 1515681) (lf 1515681)) (node (lf 17114587295) (lf 137449758998632) (lf 17114587295) (lf 17114587295)) (node (lf 3260675) (lf 7748515298953851863062) (lf 3260675) (lf 3260675))) (node (node (lf 16040452263) (lf 8855274910680699322396) (lf 16040452263) (lf 16040452263)) (node (lf 7315529805) (lf 74775447945224) (lf 7315529805) (lf 7315529805)) (node (lf 68726792233005) (lf 9224173752363426136072) (lf 68726792233005) (lf 68726792233005)) (node (lf 3277107) (lf 1071972167417741338) (lf 3277107) (lf 3277107)))) (node (node (node (lf 109962438312073) (lf 3482023) (lf 945864780378947654) (lf 109962438312073)) (node (lf 100617327796375) (lf 9371909852132142661672) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002018649834406084) (lf 88520753217558) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1135043461982748852) (lf 1126015363751493644) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1286173) (lf 981886979388424227) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 8855364996966898057270) (lf 12685058221) (lf 12685058221)) (node (lf 138003542139091) (lf 141299190399026) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732019261) (lf 130855037943876) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 57727112224777) (lf 6862945483724127797272) (lf 57727112224777) (lf 57727112224777)) (node (lf 125908377215173) (lf 9372062994310682837068) (lf 125908377215173) (lf 125908377215173)) (node (lf 2105567) (lf 738665108095467528) (lf 2105567) (lf 2105567)) (node (lf 3408145) (lf 9076861016248450646038) (lf 3408145) (lf 3408145))) (node (node (lf 11879702673) (lf 9298140883638609985564) (lf 11879702673) (lf 11879702673)) (node (lf 6375989319) (lf 1157560353292206088) (lf 6375989319) (lf 6375989319)) (node (lf 139104127393965) (lf 11006148620) (lf 139104127393965) (lf 139104127393965)) (node (lf 3506497) (lf 1126034055449444378) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10035389090458612408328) (lf 3473785) (lf 9224480037820018114642) (lf 10035389090458612408328)) (node (lf 8120639543) (lf 7600977387255553949740) (lf 8120639543) (lf 8120639543)) (node (lf 122609976631495) (lf 97865192325146) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204444672183) (lf 135249997512726) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 122058542678175) (lf 1135024762163740707) (lf 122058542678175) (lf 122058542678175)) (node (lf 8523341855) (lf 8855364999165921312826) (lf 8523341855) (lf 8523341855)) (node (lf 6241755165) (lf 1157559257807093828) (lf 6241755165) (lf 6241755165)) (node (lf 69827243728959) (lf 137453047332946) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 828759099802157192) (lf 7600770212876601507868) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 127008023109831) (lf 9372081009808703979598) (lf 127008023109831) (lf 127008023109831)) (node (lf 15705358564) (lf 115457848393736) (lf 15705358564) (lf 15705358564)) (node (lf 3391773) (lf 91266444738586) (lf 3391773) (lf 3391773))) (node (node (lf 102266796671155) (lf 8043600158137004769310) (lf 102266796671155) (lf 102266796671155)) (node (lf 5436465169) (lf 115459526115340) (lf 5436465169) (lf 5436465169)) (node (lf 140203907735759) (lf 1107967979624251404) (lf 140203907735759) (lf 140203907735759)) (node (lf 3162443) (lf 7305793449980110340134) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1237015) (lf 3408255) (lf 1237015) (lf 1237015)) (node (lf 16711622809) (lf 9371783754641110941742) (lf 16711622809) (lf 16711622809)) (node (lf 1777753) (lf 1157522971775352868) (lf 1777753) (lf 1777753)) (node (lf 66528306077753) (lf 107763145932836) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10773132750418941878306) (lf 6862891436130552741904) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 499769) (lf 8855355999663247949896) (lf 499769) (lf 499769)) (node (lf 6376087583) (lf 141301337882706) (lf 6376087583) (lf 6376087583)) (node (lf 9445881518900173848766) (lf 738672804676976662) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 15906250925) (lf 8855220867485170778140) (lf 15906250925) (lf 15906250925)) (node (lf 114912455614601) (lf 9372063002007264231514) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642281) (lf 1071931485487054856) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260711) (lf 945863679390810138) (lf 3260711) (lf 3260711))) (node (node (lf 11363716799950966136868) (lf 7896161313535881281566) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16174948497) (lf 11007172644) (lf 16174948497) (lf 16174948497)) (node (lf 62129856946257) (lf 882795691481792524) (lf 62129856946257) (lf 62129856946257)) (node (lf 3424597) (lf 9076897053841562697766) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 40134925950981) (lf 3178857) (lf 9002956971651933814852) (lf 40134925950981)) (node (lf 65424633258007) (lf 7600959370658021179432) (lf 65424633258007) (lf 65424633258007)) (node (lf 12544308438262711230532) (lf 15973228654) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1675405039931916340) (lf 1107993268392067084) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 12416393367) (lf 927837185984806947) (lf 12416393367) (lf 12416393367)) (node (lf 4094124061) (lf 9371864822732938641460) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 1071947978161569825) (lf 1794139) (lf 1794139)) (node (lf 140204578791643) (lf 108863597101106) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 127005875364007) (lf 9372080975723843518480) (lf 127005875364007) (lf 127005875364007)) (node (lf 2105505) (lf 9298086866831360507980) (lf 2105505) (lf 2105505)) (node (lf 761945) (lf 1157560360003092588) (lf 761945) (lf 761945)) (node (lf 3350935) (lf 9002893895968383074326) (lf 3350935) (lf 3350935))) (node (node (lf 1450033) (lf 8043681221830785957916) (lf 1450033) (lf 1450033)) (node (lf 59928551661581) (lf 882794046778015752) (lf 59928551661581) (lf 59928551661581)) (node (lf 1639378441399271468) (lf 9224254817156718952456) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3424565) (lf 129749620686874) (lf 3424565) (lf 3424565)))) (node (node (node (lf 24740957921293) (lf 3277173) (lf 1062958370959196230) (lf 24740957921293)) (node (lf 135802505322663) (lf 9371927866530652176424) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426781003847) (lf 1071945232067444758) (lf 65426781003847) (lf 65426781003847)) (node (lf 9298276040562678857908) (lf 1126034055449444364) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10478164998020239958028) (lf 981896874993221667) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 16980091053) (lf 9298122883533751631926) (lf 16980091053) (lf 16980091053)) (node (lf 1126021967399051474) (lf 1157560356110778418) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 114852675792889672658288700) (lf 115462009143366) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 97318121824421) (lf 9371864807339775852568) (lf 97318121824421) (lf 97318121824421)) (node (lf 125358554284229) (lf 8855401038958056620110) (lf 125358554284229) (lf 125358554284229)) (node (lf 2105565) (lf 891787497707765768) (lf 2105565) (lf 2105565)) (node (lf 3522833) (lf 882795691481792538) (lf 3522833) (lf 3522833))) (node (node (lf 16174686381) (lf 6862945487022662680606) (lf 16174686381) (lf 16174686381)) (node (lf 131405666967751) (lf 2105356) (lf 131405666967751) (lf 131405666967751)) (node (lf 9298240007368015970476) (lf 13288128524) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3195205) (lf 7748380198661611896868) (lf 3195205) (lf 3195205)))) (node (node (node (lf 114361021759633) (lf 3219847) (lf 114361021759633) (lf 114361021759633)) (node (lf 3825541145) (lf 9371864818334892130348) (lf 3825541145) (lf 3825541145)) (node (lf 118211661586583) (lf 115454224113690) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310323415) (lf 11945787418) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 270365) (lf 1135026961187029027) (lf 270365) (lf 270365)) (node (lf 17114325179) (lf 8043744288718243676218) (lf 17114325179) (lf 17114325179)) (node (lf 16980353243) (lf 1126007669787672644) (lf 16980353243) (lf 16980353243)) (node (lf 115457138711704186634616894) (lf 16509747304) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15772115117) (lf 8855148809891132719132) (lf 15772115117) (lf 15772115117)) (node (lf 126458200129735) (lf 9372081013107238862932) (lf 126458200129735) (lf 126458200129735)) (node (lf 16443547845) (lf 134149546344456) (lf 16443547845) (lf 16443547845)) (node (lf 3522845) (lf 1107976775717404698) (lf 3522845) (lf 3522845))) (node (node (lf 12483739827) (lf 7600896314765679738910) (lf 12483739827) (lf 12483739827)) (node (lf 7583965257) (lf 141303216979980) (lf 7583965257) (lf 7583965257)) (node (lf 140203773485231) (lf 97859890528268) (lf 140203773485231) (lf 140203773485231)) (node (lf 3342667) (lf 891803992664358950) (lf 3342667) (lf 3342667)))) (node (node (node (lf 47832447049751) (lf 3539327) (lf 47832447049751) (lf 47832447049751)) (node (lf 67624059232283) (lf 8043708253324154880046) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973385289) (lf 1157554857613033508) (lf 5973385289) (lf 5973385289)) (node (lf 136905775554777) (lf 129753378816036) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 99517413531813) (lf 7379409277394614468624) (lf 99517413531813) (lf 99517413531813)) (node (lf 1056817) (lf 8855365006862502707272) (lf 1056817) (lf 1056817)) (node (lf 8523604047) (lf 1157555960211685458) (lf 8523604047) (lf 8523604047)) (node (lf 1056889) (lf 891795194289274902) (lf 1056889) (lf 1056889))) (node (node (lf 130304007577765) (lf 8043591149838238384156) (lf 130304007577765) (lf 130304007577765)) (node (lf 7969930299079227113608) (lf 9372081032898448162936) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1621357445551554600) (lf 6125057697579801018376) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3424553) (lf 1098986069003108378) (lf 3424553) (lf 3424553))) (node (node (lf 12685058227) (lf 8855419026968287068190) (lf 12685058227) (lf 12685058227)) (node (lf 185823237144659) (lf 11141128230) (lf 185823237144659) (lf 185823237144659)) (node (lf 111225898279994892218925104) (lf 945847186716147724) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3424599) (lf 8707746006181656166450) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 17314365444) (lf 3440993) (lf 8707809056576439468082) (lf 17314365444)) (node (lf 134702591025317) (lf 9372080983420424912926) (lf 134702591025317) (lf 134702591025317)) (node (lf 119861130461395) (lf 13154656324) (lf 119861130461395) (lf 119861130461395)) (node (lf 1153054011731837104) (lf 882803388063301644) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 118209782210711) (lf 918820090991108124) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685107379) (lf 9150548926545760272430) (lf 12685107379) (lf 12685107379)) (node (lf 8120901657) (lf 1157562554194542628) (lf 8120901657) (lf 8120901657)) (node (lf 1153058410180837560) (lf 97867675353126) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1026919682631073957) (lf 8043537100045640073232) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1564833) (lf 9298122893429356281928) (lf 1564833) (lf 1564833)) (node (lf 17114587355) (lf 1126015366369067090) (lf 17114587355) (lf 17114587355)) (node (lf 2105585) (lf 1098960780235325462) (lf 2105585) (lf 2105585))) (node (node (lf 11142328850567662002214) (lf 9371765730346996776988) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6107553869) (lf 141303619682337) (lf 6107553869) (lf 6107553869)) (node (lf 16846282987) (lf 7748380183268449107976) (lf 16846282987) (lf 16846282987)) (node (lf 3522861) (lf 1062958370958917658) (lf 3522861) (lf 3522861)))) (node (node (node (lf 9740205152083657170948) (lf 3244397) (lf 1107993268392362052) (lf 9740205152083657170948)) (node (lf 101717107957927) (lf 9371864816135868874792) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832804051) (lf 17248993398) (lf 14832804051) (lf 14832804051)) (node (lf 136905641205941) (lf 1098987168514752524) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 32437673631771) (lf 918833285130780707) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094009373) (lf 8043618185729653817398) (lf 4094009373) (lf 4094009373)) (node (lf 6376087635) (lf 1157560355305472038) (lf 6376087635) (lf 6376087635)) (node (lf 1144052860663316666) (lf 134152364916786) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 126456052433063) (lf 7895909108658213191704) (lf 126456052433063) (lf 126456052433063)) (node (lf 46734412128261) (lf 9298122895628379537484) (lf 46734412128261) (lf 46734412128261)) (node (lf 729121) (lf 1126030759531855982) (lf 729121) (lf 729121)) (node (lf 3547567) (lf 9076689879462610255894) (lf 3547567) (lf 3547567))) (node (node (lf 3288702993) (lf 9298086840443081441308) (lf 3288702993) (lf 3288702993)) (node (lf 120960239378628) (lf 1157540562082611208) (lf 120960239378628) (lf 120960239378628)) (node (lf 139104396091621) (lf 9076743914961557405704) (lf 139104396091621) (lf 139104396091621)) (node (lf 3391803) (lf 1071986461069115418) (lf 3391803) (lf 3391803)))) (node (node (node (lf 42334217805837) (lf 3277175) (lf 9003083073541012045894) (lf 42334217805837)) (node (lf 9076626847213796245654) (lf 9372062974519473537064) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215151126) (lf 1157562553255018518) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826975031351) (lf 107762206408726) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 52231030431771) (lf 963883575726948387) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228341791) (lf 9372062982216054931510) (lf 4228341791) (lf 4228341791)) (node (lf 6241869901) (lf 107762944901188) (lf 6241869901) (lf 6241869901)) (node (lf 9445872513900345131196) (lf 135253218738246) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 97318121808009) (lf 6346391615862070296604) (lf 97318121808009) (lf 97318121808009)) (node (lf 1468220762757857351) (lf 9150566958536455831630) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105553) (lf 82472499068936) (lf 2105553) (lf 2105553)) (node (lf 3424537) (lf 1071946878649925658) (lf 3424537) (lf 3424537))) (node (node (lf 1466419) (lf 9297933719155262193694) (lf 1466419) (lf 1466419)) (node (lf 130856783577295) (lf 91270269943820) (lf 130856783577295) (lf 130856783577295)) (node (lf 69826572574767) (lf 16375513100) (lf 69826572574767) (lf 69826572574767)) (node (lf 3211591) (lf 882795693897973796) (lf 3211591) (lf 3211591)))) (node (node (node (lf 14295670937) (lf 3416479) (lf 14295670937) (lf 14295670937)) (node (lf 12416639129) (lf 9298140892434703007788) (lf 12416639129) (lf 12416639129)) (node (lf 135804116066455) (lf 141303082745882) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144050661371723958) (lf 15838576666) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1319065) (lf 1144050653250650147) (lf 1319065) (lf 1319065)) (node (lf 17114325167) (lf 9298140900131284402234) (lf 17114325167) (lf 17114325167)) (node (lf 16980353229) (lf 141300532576326) (lf 16980353229) (lf 16980353229)) (node (lf 140204578889919) (lf 137454792163436) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 128655344124076) (lf 8043537106642709839900) (lf 128655344124076) (lf 128655344124076)) (node (lf 57729259986953) (lf 9298276023513268551766) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 738665108095582216) (lf 16040911047) (lf 16040911047)) (node (lf 3178789) (lf 97863514603546) (lf 3178789) (lf 3178789))) (node (node (lf 64325524299827) (lf 9150422816960100646942) (lf 64325524299827) (lf 64325524299827)) (node (lf 16174948559) (lf 137449758998540) (lf 16174948559) (lf 16174948559)) (node (lf 9372026984762366017710) (lf 129749620047884) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3195219) (lf 9002956955159259398182) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 2483134469) (lf 3539297) (lf 1125997771565629490) (lf 2483134469)) (node (lf 16443154597) (lf 9371765736944066543656) (lf 16443154597) (lf 16443154597)) (node (lf 1744981) (lf 14093533217) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 1071954575231434764) (lf 2007157) (lf 2007157))) (node (node (lf 117659959230615) (lf 954855485616750627) (lf 117659959230615) (lf 117659959230615)) (node (lf 138001528610995) (lf 9372026949020989390894) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564384921) (lf 891803996489564198) (lf 14564384921) (lf 14564384921)) (node (lf 68727731871803) (lf 11140923430) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1368103) (lf 8043618164838932889616) (lf 1368103) (lf 1368103)) (node (lf 1548449) (lf 9371927884122838220872) (lf 1548449) (lf 1548449)) (node (lf 14967038111) (lf 141303619682408) (lf 14967038111) (lf 14967038111)) (node (lf 3219847) (lf 7748380190965030502422) (lf 3219847) (lf 3219847))) (node (node (lf 16040468655) (lf 7822257242551085383708) (lf 16040468655) (lf 16040468655)) (node (lf 22146662476) (lf 10805641224) (lf 22146662476) (lf 22146662476)) (node (lf 68727060930637) (lf 801715507442368520) (lf 68727060930637) (lf 68727060930637)) (node (lf 3457327) (lf 1126008766681628698) (lf 3457327) (lf 3457327)))) (node (node (node (lf 92369178460297) (lf 3408241) (lf 9076897070334237114436) (lf 92369178460297)) (node (lf 135802102669479) (lf 7896161319033439420456) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368581) (lf 1157522970835828758) (lf 14564368581) (lf 14564368581)) (node (lf 139104664330421) (lf 1071972167417741324) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1270064574955225115) (lf 1135007169977434147) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12685107373) (lf 9298077847537477845046) (lf 12685107373) (lf 12685107373)) (node (lf 6107586587) (lf 1157533967831318578) (lf 6107586587) (lf 6107586587)) (node (lf 68727732084845) (lf 115461874925636) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 57727112241189) (lf 7379409281792660979736) (lf 57727112241189) (lf 57727112241189)) (node (lf 1459212463857246212) (lf 9298239989218691383372) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1827037) (lf 1157562559697469558) (lf 1827037) (lf 1827037)) (node (lf 3326217) (lf 1062931982680129558) (lf 3326217) (lf 3326217))) (node (node (lf 7583703057) (lf 9298122869240100470812) (lf 7583703057) (lf 7583703057)) (node (lf 1062970472298815684) (lf 1098966828892192776) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 132507057627309) (lf 9224479997138087886856) (lf 132507057627309) (lf 132507057627309)) (node (lf 3408193) (lf 1108016358136594458) (lf 3408193) (lf 3408193)))) (node (node (node (lf 44531361882121) (lf 3408249) (lf 1126015363751673938) (lf 44531361882121)) (node (lf 3825655861) (lf 9371765739143089799212) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748119) (lf 141298250317850) (lf 119311441748119) (lf 119311441748119)) (node (lf 1684415537855774774) (lf 129752439291926) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 104464343359638) (lf 1144027563506122787) (lf 104464343359638) (lf 104464343359638)) (node (lf 8523341879) (lf 8043699252721969889338) (lf 8523341879) (lf 8523341879)) (node (lf 8389369941) (lf 1157554859760517188) (lf 8389369941) (lf 8389369941)) (node (lf 2089087) (lf 130855977467986) (lf 2089087) (lf 2089087))) (node (node (lf 792726454291169416) (lf 6862900449926877265948) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 118211393167559) (lf 9298239990318203011150) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892581) (lf 97865662087176) (lf 1892581) (lf 1892581)) (node (lf 3244315) (lf 882796790993436698) (lf 3244315) (lf 3244315))) (node (node (lf 1378133375302656034) (lf 8043591150937750011934) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 5436465229) (lf 141300398063628) (lf 5436465229) (lf 5436465229)) (node (lf 1648386740299874350) (lf 891795194289242124) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3408201) (lf 9224317882944665042980) (lf 3408201) (lf 3408201)))) (node (node (node (lf 14228553880) (lf 3539325) (lf 14228553880) (lf 14228553880)) (node (lf 16711622837) (lf 9150404811357684154414) (lf 16711622837) (lf 16711622837)) (node (lf 9076770979996205891734) (lf 141304022384666) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2039929) (lf 16778215450) (lf 2039929) (lf 2039929))) (node (node (lf 417827) (lf 7895891089861657165840) (lf 417827) (lf 417827)) (node (lf 516153) (lf 9372026955618059157562) (lf 516153) (lf 516153)) (node (lf 6376087639) (lf 1157560357452955718) (lf 6376087639) (lf 6376087639)) (node (lf 140204310388959) (lf 135256305746036) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 11068532865974057410596) (lf 9297933718055750565916) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 114912455614661) (lf 9298239996915272777818) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 945830694041632776) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 1107983372787269658) (lf 3326245) (lf 3326245))) (node (node (lf 93091568025198314593337380) (lf 8043699237328807100446) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027432081) (lf 1318938) (lf 14027432081) (lf 14027432081)) (node (lf 9372022478413690945710) (lf 137447140966412) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3342675) (lf 8781713119864653971494) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 13745036271621) (lf 3260771) (lf 9002902928456405270596) (lf 13745036271621)) (node (lf 34638307680295) (lf 9150422822457658785832) (lf 34638307680295) (lf 34638307680295)) (node (lf 12544308438262711230546) (lf 2105448) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 68727329169461) (lf 945863679390810124) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 84628054252200188107210760) (lf 981879282806915107) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548349) (lf 8043618184630142189620) (lf 1548349) (lf 1548349)) (node (lf 16711885001) (lf 91270270484518) (lf 16711885001) (lf 16711885001)) (node (lf 1702428837122097210) (lf 135251071254566) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1324087980348203042) (lf 9298122862643030704144) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 2105529) (lf 9372062992111659581512) (lf 2105529) (lf 2105529)) (node (lf 9371950412022486253726) (lf 141304022384744) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3293443) (lf 882787997316579350) (lf 3293443) (lf 3293443))) (node (node (lf 16040583343) (lf 9150422815860589019164) (lf 16040583343) (lf 16040583343)) (node (lf 7315497029) (lf 738678858701897736) (lf 7315497029) (lf 7315497029)) (node (lf 1639378441600868428) (lf 7305793433487435923464) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3309875) (lf 1098993765584617498) (lf 3309875) (lf 3309875)))) (node (node (node (lf 900812294652559497) (lf 3506545) (lf 8707809067571555745862) (lf 900812294652559497)) (node (lf 135801968418983) (lf 8855419032465845207080) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761367) (lf 141297311350806) (lf 1761367) (lf 1761367)) (node (lf 1135043461982617780) (lf 137447141605388) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 33537051025421) (lf 981894675969933347) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685058205) (lf 9150512902146787754038) (lf 12685058205) (lf 12685058205)) (node (lf 138003676356819) (lf 1157554858552557618) (lf 138003676356819) (lf 138003676356819)) (node (lf 68727329366109) (lf 134153572876356) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 89462576903014139050622984) (lf 8043537104443686584344) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1026937276964864197) (lf 9372081008709192351820) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1826977) (lf 747672307484426248) (lf 1826977) (lf 1826977)) (node (lf 3440913) (lf 9224470997635414523926) (lf 3440913) (lf 3440913))) (node (node (lf 16174686383) (lf 9371927859933582409756) (lf 16174686383) (lf 16174686383)) (node (lf 7449731143) (lf 270348) (lf 7449731143) (lf 7449731143)) (node (lf 9298240007368016167116) (lf 11140382732) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3522881) (lf 1126035154961088538) (lf 3522881) (lf 3522881)))) (node (node (node (lf 82209907429036952849055752) (lf 3506553) (lf 1108016358136594536) (lf 82209907429036952849055752)) (node (lf 3825639465) (lf 8043699245025388494892) (lf 3825639465) (lf 3825639465)) (node (lf 135804653068499) (lf 141300398063642) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905775440087) (lf 137449020801046) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 999903581619609750) (lf 1144031961552699427) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12819325111) (lf 9298086856935755857978) (lf 12819325111) (lf 12819325111)) (node (lf 8389369885) (lf 1107993268392067105) (lf 8389369885) (lf 8389369885)) (node (lf 69827243663455) (lf 15838576744) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 12550791341) (lf 7822131141761518780444) (lf 12550791341) (lf 12550791341)) (node (lf 1035945575865450695) (lf 9298122900026426048596) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16443613413) (lf 9127657480) (lf 16443613413) (lf 16443613413)) (node (lf 3440925) (lf 1062940778772611098) (lf 3440925) (lf 3440925))) (node (node (lf 102266796671155) (lf 9371765731446508404766) (lf 102266796671155) (lf 102266796671155)) (node (lf 5436448841) (lf 141301337702412) (lf 5436448841) (lf 5436448841)) (node (lf 140203907735727) (lf 1125982378402168844) (lf 140203907735727) (lf 140203907735727)) (node (lf 3195211) (lf 882796793409601574) (lf 3195211) (lf 3195211)))) (node (node (node (lf 30238650343447) (lf 3441023) (lf 30238650343447) (lf 30238650343447)) (node (lf 1531963) (lf 7600959373956556062766) (lf 1531963) (lf 1531963)) (node (lf 5973401685) (lf 1157532867380150308) (lf 5973401685) (lf 5973401685)) (node (lf 113643749955258445950812216) (lf 108862657576996) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10773096719422698307588) (lf 8043483056850111528976) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 499761) (lf 9150503904843137646664) (lf 499761) (lf 499761)) (node (lf 6376054863) (lf 1062964971585765458) (lf 6376054863) (lf 6376054863)) (node (lf 2105473) (lf 747680004065935382) (lf 2105473) (lf 2105473))) (node (node (lf 12684992677) (lf 9297942725255005323292) (lf 12684992677) (lf 12684992677)) (node (lf 114912455598217) (lf 9298276037806919712880) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129453998121) (lf 1098953083653931016) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309863) (lf 107759119400986) (lf 3309863) (lf 3309863))) (node (node (lf 101716973740197) (lf 8043735266125826129950) (lf 101716973740197) (lf 101716973740197)) (node (lf 8855378520966094717072) (lf 11006910500) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129722695761) (lf 945846087204503564) (lf 62129722695761) (lf 62129722695761)) (node (lf 3490133) (lf 9224471006431507546150) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 22541666230281) (lf 3211625) (lf 9076743947946906239044) (lf 22541666230281)) (node (lf 65424633159703) (lf 9371846801737359360040) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311307530437) (lf 17248927854) (lf 119311307530437) (lf 119311307530437)) (node (lf 1675407238955171892) (lf 1126007667169984524) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 14563877015) (lf 963865983540641827) (lf 14563877015) (lf 14563877015)) (node (lf 8389107771) (lf 9150512901047276126260) (lf 8389107771) (lf 8389107771)) (node (lf 6241869907) (lf 1157555957258895398) (lf 6241869907) (lf 6241869907)) (node (lf 140204578660539) (lf 115460666966066) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 100067236446375) (lf 5829873772398985314328) (lf 100067236446375) (lf 100067236446375)) (node (lf 9445588753034933305504) (lf 8855392030659290234956) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 761937) (lf 1126029660020228204) (lf 761937) (lf 761937)) (node (lf 3416479) (lf 9076680872263355498518) (lf 3416479) (lf 3416479))) (node (node (lf 3288719405) (lf 8043699236229295472668) (lf 3288719405) (lf 3288719405)) (node (lf 100344827939109294114897932) (lf 1157532865501102088) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057873101) (lf 891787499989942280) (lf 132507057873101) (lf 132507057873101)) (node (lf 3359031) (lf 130849266532378) (lf 3359031) (lf 3359031)))) (node (node (node (lf 42333143965709) (lf 3309941) (lf 1126008766681907270) (lf 42333143965709)) (node (lf 135801968320663) (lf 9150666016837537234984) (lf 135801968320663) (lf 135801968320663)) (node (lf 47834326425623) (lf 1098966829831716886) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023543) (lf 10066542614) (lf 2023543) (lf 2023543))) (node (node (lf 120958896832669) (lf 1080976068271767587) (lf 120958896832669) (lf 120958896832669)) (node (lf 16980091037) (lf 9371909859828724056118) (lf 16980091037) (lf 16980091037)) (node (lf 137453853442267) (lf 1157562555134066738) (lf 137453853442267) (lf 137453853442267)) (node (lf 114852675792889672121417788) (lf 13288407110) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 101716168335525) (lf 9298122867041077215256) (lf 101716168335525) (lf 101716168335525)) (node (lf 125358554316997) (lf 9150548944137946316878) (lf 125358554316997) (lf 125358554316997)) (node (lf 1810593) (lf 945830694041518088) (lf 1810593) (lf 1810593)) (node (lf 3277079) (lf 891802890870751258) (lf 3277079) (lf 3277079))) (node (node (lf 11879653521) (lf 8043537107742221467678) (lf 11879653521) (lf 11879653521)) (node (lf 131406606491847) (lf 141297310679052) (lf 131406606491847) (lf 131406606491847)) (node (lf 9298226494919463764140) (lf 14093533196) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3227973) (lf 7748434241857140441124) (lf 3227973) (lf 3227973)))) (node (node (node (lf 936845490254913672) (lf 3244411) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 8120639529) (lf 7822347323339725979692) (lf 8120639529) (lf 8120639529)) (node (lf 135804116164759) (lf 115459526115354) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310323383) (lf 13153894426) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 270361) (lf 1144034160575987747) (lf 270361) (lf 270361)) (node (lf 12819292335) (lf 9298122885732774887482) (lf 12819292335) (lf 12819292335)) (node (lf 14832853149) (lf 1157562556342026308) (lf 14832853149) (lf 14832853149)) (node (lf 115457138711704186097745982) (lf 16778215528) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1925293) (lf 9150296715071022415900) (lf 1925293) (lf 1925293)) (node (lf 126458200178887) (lf 9150566962934502342742) (lf 126458200178887) (lf 126458200178887)) (node (lf 16443547813) (lf 135249057988616) (lf 16443547813) (lf 16443547813)) (node (lf 3359007) (lf 1125991174495322138) (lf 3359007) (lf 3359007))) (node (node (lf 1482805) (lf 7822257243650597011486) (lf 1482805) (lf 1482805)) (node (lf 5436416017) (lf 134151224066060) (lf 5436416017) (lf 5436416017)) (node (lf 140203773452495) (lf 107756703137804) (lf 140203773452495) (lf 140203773452495)) (node (lf 3457357) (lf 9002902911963730853926) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1252047979033067543) (lf 918813493921341456) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 67624193450011) (lf 8855364992568851546158) (lf 67624193450011) (lf 67624193450011)) (node (lf 8120901717) (lf 1157555957124677668) (lf 8120901717) (lf 8120901717)) (node (lf 1153058410315284696) (lf 130852890460196) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 125905692598437) (lf 7526983229984559317008) (lf 125905692598437) (lf 125905692598437)) (node (lf 96718788214909369626001440) (lf 9150512912042392404040) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6375989279) (lf 1098993768604794962) (lf 6375989279) (lf 6375989279)) (node (lf 1056881) (lf 945838390623027222) (lf 1056881) (lf 1056881))) (node (node (lf 130304812884133) (lf 6863008536317934354460) (lf 130304812884133) (lf 130304812884133)) (node (lf 936859236700815496) (lf 10805583884) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1621361843598065704) (lf 7231862342004387381256) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3457321) (lf 1107993268392067098) (lf 3457321) (lf 3457321))) (node (node (lf 12148170917) (lf 9150566932148176764958) (lf 12148170917) (lf 12148170917)) (node (lf 185823505580115) (lf 17248337958) (lf 185823505580115) (lf 185823505580115)) (node (lf 132507192107217) (lf 91266444738572) (lf 132507192107217) (lf 132507192107217)) (node (lf 3539287) (lf 9224254840246463135794) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 872488965) (lf 3473761) (lf 9002956961756329164850) (lf 872488965)) (node (lf 12685058213) (lf 9371720700947792756776) (lf 12685058213) (lf 12685058213)) (node (lf 14363033811) (lf 17248583748) (lf 14363033811) (lf 14363033811)) (node (lf 9445818464107209818288) (lf 891810587452260364) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 100066162573463) (lf 981870486713819164) (lf 100066162573463) (lf 100066162573463)) (node (lf 138001394393267) (lf 9371909855430677545006) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564384981) (lf 1157522971909570598) (lf 14564384981) (lf 14564384981)) (node (lf 2056315) (lf 107763280150566) (lf 2056315) (lf 2056315))) (node (node (lf 125355869667493) (lf 7896026197850478526480) (lf 125355869667493) (lf 125355869667493)) (node (lf 2105535) (lf 9371909869724328706120) (lf 2105535) (lf 2105535)) (node (lf 14967070879) (lf 1157562557281550418) (lf 14967070879) (lf 14967070879)) (node (lf 3162371) (lf 1107967979624284182) (lf 3162371) (lf 3162371))) (node (node (lf 1360147564766560303) (lf 7379535384781250838556) (lf 1360147564766560303) (lf 1360147564766560303)) (node (lf 181425459019852) (lf 137449759055994) (lf 181425459019852) (lf 181425459019852)) (node (lf 1958123) (lf 7231925392399170682888) (lf 1958123) (lf 1958123)) (node (lf 3359023) (lf 1071965570347876378) (lf 3359023) (lf 3359023)))) (node (node (node (lf 110511187435657) (lf 3244399) (lf 1126007667170279492) (lf 110511187435657)) (node (lf 101717107957911) (lf 7896134297435675148328) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470319301) (lf 17249026170) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641074869) (lf 1107994367903711244) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 50029859676187) (lf 981883680853491747) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107757) (lf 9297996782744185028662) (lf 8389107757) (lf 8389107757)) (node (lf 6376087579) (lf 1125991177113255974) (lf 6376087579) (lf 6376087579)) (node (lf 1135045110511911098) (lf 135251876560946) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 1384489) (lf 8043483061248158040088) (lf 1384489) (lf 1384489)) (node (lf 1459212463857270853) (lf 8855419052257054507084) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1056849) (lf 1157562559160598638) (lf 1056849) (lf 1056849)) (node (lf 3178761) (lf 9224263832052555104278) (lf 3178761) (lf 3178761))) (node (node (lf 7583703085) (lf 7896161312436369653788) (lf 7583703085) (lf 7583703085)) (node (lf 129756332400836) (lf 88519813693448) (lf 129756332400836) (lf 129756332400836)) (node (lf 132507057823917) (lf 1125974681821446152) (lf 132507057823917) (lf 132507057823917)) (node (lf 3522875) (lf 1099008059235991578) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9887797121271134789636) (lf 3309943) (lf 9076870049835984470086) (lf 9887797121271134789636)) (node (lf 9076653869361651826838) (lf 9372080988917983051816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215052822) (lf 90162369667098) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1684415537923154006) (lf 108861718052886) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 52231030431767) (lf 981897974504865827) (lf 52231030431767) (lf 52231030431767)) (node (lf 8523341883) (lf 9372080996614564446262) (lf 8523341883) (lf 8523341883)) (node (lf 8389369947) (lf 107760797417540) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513900345000124) (lf 137452242026566) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 101716168319113) (lf 6420178592157042720796) (lf 101716168319113) (lf 101716168319113)) (node (lf 179225630408775) (lf 9298140911126400680014) (lf 179225630408775) (lf 179225630408775)) (node (lf 1712289) (lf 9127018504) (lf 1712289) (lf 1712289)) (node (lf 3473689) (lf 1098968476816801818) (lf 3473689) (lf 3473689))) (node (node (lf 32439284441139) (lf 6862972508620426952734) (lf 32439284441139) (lf 32439284441139)) (node (lf 1071978771065200838) (lf 97867339808780) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 62129856700463) (lf 16509747212) (lf 62129856700463) (lf 62129856700463)) (node (lf 3260743) (lf 9002893903664964468772) (lf 3260743) (lf 3260743)))) (node (node (node (lf 14295670941) (lf 3441021) (lf 14295670941) (lf 14295670941)) (node (lf 16711622839) (lf 9372026947921477763116) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061571270) (lf 141303216979994) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144050661371592886) (lf 15972810778) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1319057) (lf 5829855753602429288464) (lf 1319057) (lf 1319057)) (node (lf 17114325151) (lf 9371927876426256826426) (lf 17114325151) (lf 17114325151)) (node (lf 14832738461) (lf 1157554859894734918) (lf 14832738461) (lf 14832738461)) (node (lf 140204578824415) (lf 134156391448686) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1417261) (lf 6862963500321660567580) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 9372062999808240975958) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 801715503818293256) (lf 16040911015) (lf 16040911015)) (node (lf 3195173) (lf 1062947375842476058) (lf 3195173) (lf 3195173))) (node (node (lf 64324987412517) (lf 9297996769550045495326) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027448465) (lf 141304022384652) (lf 14027448465) (lf 14027448465)) (node (lf 8855513644349823500462) (lf 130849265893388) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3227987) (lf 9076743931454231822374) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 4630618117) (lf 3162467) (lf 7748524331441874059332) (lf 4630618117)) (node (lf 9002857885867424759972) (lf 7379535391378320605224) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327403610195) (lf 14094180434) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727597867093) (lf 1098976173398310924) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 117659959279767) (lf 981877083783626787) (lf 117659959279767) (lf 117659959279767)) (node (lf 16845889723) (lf 9372062977818008420398) (lf 16845889723) (lf 16845889723)) (node (lf 14564368585) (lf 1157533967026012198) (lf 14564368585) (lf 14564368585)) (node (lf 69827243499579) (lf 129753513033766) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10846928735012546469922) (lf 8043699229632225706000) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 2105533) (lf 9298239987019668127816) (lf 2105533) (lf 2105533)) (node (lf 17114587343) (lf 141303753916520) (lf 17114587343) (lf 17114587343)) (node (lf 3227907) (lf 7748434234160559046678) (lf 3227907) (lf 3227907))) (node (node (lf 131403519221927) (lf 7896044218846057807900) (lf 131403519221927) (lf 131403519221927)) (node (lf 22146662478) (lf 17248092168) (lf 22146662478) (lf 22146662478)) (node (lf 68727060930605) (lf 8707664918298619166728) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506479) (lf 115455700910106) (lf 3506479) (lf 3506479)))) (node (node (node (lf 109961364504713) (lf 3441009) (lf 9224471022924181962820) (lf 109961364504713)) (node (lf 105015642841255) (lf 8855392010868080934952) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832804037) (lf 1157533965952270358) (lf 14832804037) (lf 14832804037)) (node (lf 134705544077493) (lf 1098993765584617484) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1270064576834273307) (lf 1144014369366392867) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12685107357) (lf 9371864823832450269238) (lf 12685107357) (lf 12685107357)) (node (lf 67626072694811) (lf 945853789087875122) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727732084829) (lf 13154189380) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 57727649128487) (lf 7895918115857467949080) (lf 57727649128487) (lf 57727649128487)) (node (lf 117111747322053) (lf 9372026965513663807564) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827033) (lf 9126903816) (lf 1827033) (lf 1827033)) (node (lf 3178765) (lf 1098960780235964438) (lf 3178765) (lf 3178765))) (node (node (lf 11879702701) (lf 8855419025868775440412) (lf 11879702701) (lf 11879702701)) (node (lf 1695823) (lf 1157559253780561928) (lf 1695823) (lf 1695823)) (node (lf 139104127590605) (lf 10066509836) (lf 139104127590605) (lf 139104127590605)) (node (lf 3440961) (lf 1126030756914511898) (lf 3440961) (lf 3440961)))) (node (node (node (lf 44533509398537) (lf 3424633) (lf 9224435001823744327762) (lf 44533509398537)) (node (lf 3825655849) (lf 8043618180232095678508) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415303) (lf 91270269943834) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204444672231) (lf 130851950936086) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 122056529404054) (lf 981902372551442467) (lf 122056529404054) (lf 122056529404054)) (node (lf 4228243487) (lf 7896134307331279798330) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 1071964474259128388) (lf 6241820701) (lf 6241820701)) (node (lf 69827243729007) (lf 134154512400466) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 828755251310133384) (lf 7379409283991684235292) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 127007486189767) (lf 9298276019115222040654) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925349) (lf 107761266884616) (lf 1925349) (lf 1925349)) (node (lf 3293467) (lf 891803990382395418) (lf 3293467) (lf 3293467))) (node (node (lf 1378133375436873762) (lf 6863008537417445982238) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 5436465225) (lf 108862456250380) (lf 5436465225) (lf 5436465225)) (node (lf 140203907735783) (lf 82470351585292) (lf 140203907735783) (lf 140203907735783)) (node (lf 3457353) (lf 9076870031144286797860) (lf 3457353) (lf 3457353)))) (node (node (node (lf 14228553884) (lf 3359103) (lf 14228553884) (lf 14228553884)) (node (lf 12416524441) (lf 8043618181331607306286) (lf 12416524441) (lf 12416524441)) (node (lf 9076798002144061472918) (lf 747687708901818404) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528440393833) (lf 91270471270436) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1351717) (lf 5829873768000938803216) (lf 1351717) (lf 1351717)) (node (lf 516145) (lf 9298276008120105762874) (lf 516145) (lf 516145)) (node (lf 6376087631) (lf 1157562556476244038) (lf 6376087631) (lf 6376087631)) (node (lf 9445881521099733975230) (lf 137455329034356) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11068532865974057410572) (lf 6862972507520915324956) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 119310502125765) (lf 9372026973210245202010) (lf 119310502125765) (lf 119310502125765)) (node (lf 1108016365720617126) (lf 74773770223624) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3162407) (lf 1125997771565187098) (lf 3162407) (lf 3162407))) (node (node (lf 11363716799950966136882) (lf 8043708244528061857822) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16174948553) (lf 2105370) (lf 16174948553) (lf 16174948553)) (node (lf 1974385) (lf 747687700647411724) (lf 1974385) (lf 1974385)) (node (lf 3375445) (lf 9224434977634488516646) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 40133315338245) (lf 3309923) (lf 9076689904751377694788) (lf 40133315338245)) (node (lf 30239992635415) (lf 9297996775047603634216) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544308436063486623812) (lf 15839010924) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1675407239156768852) (lf 107759119400972) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 10330573028833030774792) (lf 1080958476085461027) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4094124085) (lf 8855355988668131672116) (lf 4094124085) (lf 4094124085)) (node (lf 14564270233) (lf 141298385092646) (lf 14564270233) (lf 14564270233)) (node (lf 1702429936633724986) (lf 137450094542886) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 100617059377319) (lf 9371909838938003128336) (lf 100617059377319) (lf 100617059377319)) (node (lf 1450145) (lf 9372081006510169096264) (lf 1450145) (lf 1450145)) (node (lf 778333) (lf 1157555961956515948) (lf 778333) (lf 778333)) (node (lf 3318163) (lf 8707745990788493377558) (lf 3318163) (lf 3318163))) (node (node (lf 131404458746023) (lf 9297996768450533867548) (lf 131404458746023) (lf 131404458746023)) (node (lf 5167947789) (lf 1157516372826439688) (lf 5167947789) (lf 5167947789)) (node (lf 1639378441600868396) (lf 7748515291257270468616) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3326259) (lf 1108000964973576218) (lf 3326259) (lf 3326259)))) (node (node (node (lf 15944059559941) (lf 3539313) (lf 9076743949046417866822) (lf 15944059559941)) (node (lf 135801968418967) (lf 9150566937645734903848) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106587207) (lf 1062938032812687382) (lf 48934106587207) (lf 48934106587207)) (node (lf 1117027413064843444) (lf 1099008059235991564) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 51129237069837) (lf 1117002666804314147) (lf 51129237069837) (lf 51129237069837)) (node (lf 16980091061) (lf 7896161326730020814902) (lf 16980091061) (lf 16980091061)) (node (lf 1126021967399051474) (lf 1157555958064201778) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 114852675792889672658419804) (lf 135253084520516) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 89464347826477860678582308) (lf 9371765728147973521432) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 116561924391109) (lf 7896161339924160348238) (lf 116561924391109) (lf 116561924391109)) (node (lf 1810649) (lf 801715503818178568) (lf 1810649) (lf 1810649)) (node (lf 3457297) (lf 747687700647411738) (lf 3457297) (lf 3457297))) (node (node (lf 11879686313) (lf 9372026939125384740892) (lf 11879686313) (lf 11879686313)) (node (lf 61029271330887) (lf 1318924) (lf 61029271330887) (lf 61029271330887)) (node (lf 9298240007368016167084) (lf 11945787404) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3547567) (lf 7231871364596804927524) (lf 3547567) (lf 3547567)))) (node (node (node (lf 96767761850504) (lf 3539321) (lf 1126034055449444456) (lf 96767761850504)) (node (lf 3825639449) (lf 9150503889449974857772) (lf 3825639449) (lf 3825639449)) (node (lf 122609976631447) (lf 108862456250394) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905775440055) (lf 11006148634) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1318945) (lf 1080983764853276707) (lf 1318945) (lf 1318945)) (node (lf 12819325103) (lf 9371873833230728282170) (lf 12819325103) (lf 12819325103)) (node (lf 14832853205) (lf 1107993269130674244) (lf 14832853205) (lf 14832853205)) (node (lf 69826975227967) (lf 15972810856) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1433773) (lf 7895918118056491204636) (lf 1433773) (lf 1433773)) (node (lf 117661570236615) (lf 9371909876321398472788) (lf 117661570236615) (lf 117661570236615)) (node (lf 15906676933) (lf 129751499767816) (lf 15906676933) (lf 15906676933)) (node (lf 3473693) (lf 1071947978161569818) (lf 3473693) (lf 3473693))) (node (node (lf 12215287987) (lf 7379535385880762466334) (lf 12215287987) (lf 12215287987)) (node (lf 7583965261) (lf 17247830028) (lf 7583965261) (lf 7583965261)) (node (lf 132507191861423) (lf 90162369609740) (lf 132507191861423) (lf 132507191861423)) (node (lf 3244363) (lf 9076680881059448520742) (lf 3244363) (lf 3244363)))) (node (node (node (lf 47830836387863) (lf 3473791) (lf 47830836387863) (lf 47830836387863)) (node (lf 33539064487963) (lf 8855337970971087274030) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120901719) (lf 90170758856740) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445145505848) (lf 115459727441956) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10773132748219717271556) (lf 6198817656675055681552) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 466993) (lf 9371864833728054919240) (lf 466993) (lf 466993)) (node (lf 8523604055) (lf 1157554860700041298) (lf 8523604055) (lf 8523604055)) (node (lf 1056895) (lf 801723200399687702) (lf 1056895) (lf 1056895))) (node (node (lf 15906218149) (lf 9371729701549977747484) (lf 15906218149) (lf 15906218149)) (node (lf 119310502109321) (lf 9372063014101892137072) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500509225) (lf 1107960283042889736) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326247) (lf 1062957271447273498) (lf 3326247) (lf 3326247))) (node (node (lf 12416622771) (lf 8043744273325080887326) (lf 12416622771) (lf 12416622771)) (node (lf 1728595) (lf 17248321572) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991998988336) (lf 90166933094412) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3539285) (lf 7305793456577180106802) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 40133852274697) (lf 3309929) (lf 9224317900536851087428) (lf 40133852274697)) (node (lf 93694038668630720082395158) (lf 8855355982071061905448) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564368595) (lf 16375881844) (lf 14564368595) (lf 14564368595)) (node (lf 139104933028053) (lf 945864778902454284) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12416393353) (lf 981880382318559267) (lf 12416393353) (lf 12416393353)) (node (lf 4094074925) (lf 9150666023434607001652) (lf 4094074925) (lf 4094074925)) (node (lf 51133398278171) (lf 1098969579348983846) (lf 51133398278171) (lf 51133398278171)) (node (lf 138004481663163) (lf 11946229810) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1035927981531660455) (lf 6198808653873847435288) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1613893) (lf 9150539935839179931724) (lf 1613893) (lf 1613893)) (node (lf 1056861) (lf 1157562559026380908) (lf 1056861) (lf 1056861)) (node (lf 3449251) (lf 9224254824853300346902) (lf 3449251) (lf 3449251))) (node (node (lf 3288719377) (lf 9371864809538799108124) (lf 3288719377) (lf 3288719377)) (node (lf 130306155323589) (lf 891801246032773128) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057873069) (lf 9002902895471056437256) (lf 132507057873069) (lf 132507057873069)) (node (lf 3424567) (lf 134148204068890) (lf 3424567) (lf 3424567)))) (node (node (node (lf 42334217707533) (lf 3162487) (lf 9003074066341757288518) (lf 42334217707533)) (node (lf 7010591510958326464662) (lf 9298239969427482083368) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426781003799) (lf 1157559254720086038) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827109511255) (lf 90170020102166) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1302559) (lf 1117004865827602467) (lf 1302559) (lf 1302559)) (node (lf 9298010295745849426076) (lf 9298140897932261146678) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 137453719216338) (lf 891820489163980868) (lf 137453719216338) (lf 137453719216338)) (node (lf 114852675792886373586534460) (lf 129755660517446) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 92919941079177) (lf 9372026936926361485336) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630279) (lf 9298122896727891165262) (lf 1630279) (lf 1630279)) (node (lf 1777873) (lf 74773770108936) (lf 1777873) (lf 1777873)) (node (lf 3293463) (lf 945846087204503578) (lf 3293463) (lf 3293463))) (node (node (lf 16174686377) (lf 6862963501421172195358) (lf 16174686377) (lf 16174686377)) (node (lf 1071978771065200838) (lf 17247191052) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 9298240007367613317292) (lf 851980) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3293509) (lf 8707664933691781955620) (lf 3293509) (lf 3293509)))) (node (node (node (lf 936845490254913672) (lf 3277179) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 8120639513) (lf 9298086849239174463532) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068487) (lf 141301337702426) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310192311) (lf 13288128538) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 270353) (lf 1135039055815114787) (lf 270353) (lf 270353)) (node (lf 12819292319) (lf 9371909862027747311674) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 945864784204152902) (lf 14832804045) (lf 14832804045)) (node (lf 115457138711701987074490430) (lf 130857722298476) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1532079) (lf 9297870667660967264284) (lf 1532079) (lf 1532079)) (node (lf 1646665) (lf 9298140915524447191126) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 137448081276936) (lf 15369543845) (lf 15369543845)) (node (lf 3408159) (lf 882803388063301658) (lf 3408159) (lf 3408159))) (node (node (lf 31339638579237) (lf 7896044219945569435678) (lf 31339638579237) (lf 31339638579237)) (node (lf 7583965201) (lf 141303619682316) (lf 7583965201) (lf 7583965201)) (node (lf 140203773452463) (lf 108856348983308) (lf 140203773452463) (lf 140203773452463)) (node (lf 3359055) (lf 9076689888258703278118) (lf 3359055) (lf 3359055)))) (node (node (node (lf 100615985504407) (lf 981863889644052496) (lf 100615985504407) (lf 100615985504407)) (node (lf 67623924949019) (lf 9150512897748741242926) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973385241) (lf 1157559255659610148) (lf 5973385241) (lf 5973385241)) (node (lf 1153058410315284664) (lf 134151425392676) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 125906229469349) (lf 7895918111459421437968) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564861) (lf 9298086864632337252424) (lf 1564861) (lf 1564861)) (node (lf 8523603999) (lf 1157559258746617938) (lf 8523603999) (lf 8523603999)) (node (lf 2105599) (lf 82470351618070) (lf 2105599) (lf 2105599))) (node (node (lf 1062952877965025444) (lf 7896026204447548293148) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 972888033719779464) (lf 1319041) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040960235) (lf 7748371176069194350600) (lf 16040960235) (lf 16040960235)) (node (lf 3522857) (lf 1126007667169984538) (lf 3522857) (lf 3522857))) (node (node (lf 134702322573477) (lf 9298140884738121613342) (lf 134702322573477) (lf 134702322573477)) (node (lf 185823505596499) (lf 11946696754) (lf 185823505596499) (lf 185823505596499)) (node (lf 132507192107185) (lf 1098969576328445964) (lf 132507192107185) (lf 132507192107185)) (node (lf 3318163) (lf 7748524321546269409330) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 2483101701) (lf 3490145) (lf 9224317890641246437426) (lf 2483101701)) (node (lf 134702859460773) (lf 9371756729744811786280) (lf 134702859460773) (lf 134702859460773)) (node (lf 14631469267) (lf 13288874054) (lf 14631469267) (lf 14631469267)) (node (lf 1153054011731607728) (lf 945853783786012684) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 117658348617879) (lf 1134992876326117404) (lf 117658348617879) (lf 117658348617879)) (node (lf 16845873339) (lf 8855419035764380090414) (lf 16845873339) (lf 16845873339)) (node (lf 14564384969) (lf 882796797234806822) (lf 14564384969) (lf 14564384969)) (node (lf 69827377979483) (lf 108862791794726) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 125356406538405) (lf 9297978747454954586128) (lf 125356406538405) (lf 125356406538405)) (node (lf 1548473) (lf 8855419050058031251528) (lf 1548473) (lf 1548473)) (node (lf 14967038159) (lf 141303082745960) (lf 14967038159) (lf 14967038159)) (node (lf 3187075) (lf 1125982378402201622) (lf 3187075) (lf 3187075))) (node (node (lf 11142328850567662002214) (lf 7527109337371195686940) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 181425459019852) (lf 88519812939784) (lf 181425459019852) (lf 181425459019852)) (node (lf 2056427) (lf 7305712368694143107080) (lf 2056427) (lf 2056427)) (node (lf 3408175) (lf 1098987168514752538) (lf 3408175) (lf 3408175)))) (node (node (node (lf 110512261177481) (lf 3285391) (lf 9003074065242245660740) (lf 110512261177481)) (node (lf 135802102669491) (lf 8855364989270316662824) (lf 135802102669491) (lf 135802102669491)) (node (lf 14295916741) (lf 1157516373765963798) (lf 14295916741) (lf 14295916741)) (node (lf 139104664461525) (lf 1126008766681628684) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 50031738724379) (lf 918834384642424867) (lf 50031738724379) (lf 50031738724379)) (node (lf 8389107741) (lf 9371846809433940754486) (lf 8389107741) (lf 8389107741)) (node (lf 67626341195803) (lf 1157562554328760358) (lf 67626341195803) (lf 67626341195803)) (node (lf 1144052309766652090) (lf 137450899849266) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 26940786663461) (lf 6198817661073102192664) (lf 26940786663461) (lf 26940786663461)) (node (lf 1459208065542299652) (lf 9298140910026889052236) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 663585) (lf 1157560360539963508) (lf 663585) (lf 663585)) (node (lf 3211529) (lf 9076743922658138800150) (lf 3211529) (lf 3211529))) (node (node (lf 3288670225) (lf 8043735265026314502172) (lf 3288670225) (lf 3288670225)) (node (lf 129757137731789) (lf 141296371826696) (lf 129757137731789) (lf 129757137731789)) (node (lf 139104396091597) (lf 9224434961141814099976) (lf 139104396091597) (lf 139104396091597)) (node (lf 3350935) (lf 1108015258624950298) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1187857) (lf 3342711) (lf 9224471024023693590598) (lf 1187857)) (node (lf 9076653868811560468630) (lf 9297942734051098345516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748167) (lf 90170758299674) (lf 119311441748167) (lf 119311441748167)) (node (lf 1684415537923153974) (lf 115458787917846) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 10551960982613844549654) (lf 1080977167783411747) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 4228309039) (lf 8043681238323460374586) (lf 4228309039) (lf 4228309039)) (node (lf 6241869853) (lf 141300398358596) (lf 6241869853) (lf 6241869853)) (node (lf 9445872513899808129212) (lf 14093713490) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6789194545579406164104) (lf 6641539521041959993372) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 179226167279687) (lf 9371927887421373104206) (lf 179226167279687) (lf 179226167279687)) (node (lf 9445732885817342951584) (lf 90169080578056) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3490073) (lf 1107975676205760538) (lf 3490073) (lf 3490073))) (node (node (lf 11289668611578937106466) (lf 8043564129339985739806) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 130856783569094) (lf 141299189956620) (lf 130856783569094) (lf 130856783569094)) (node (lf 69826438094895) (lf 16778215436) (lf 69826438094895) (lf 69826438094895)) (node (lf 3293511) (lf 9076680879959936892964) (lf 3293511) (lf 3293511)))) (node (node (node (lf 12080873624) (lf 3473789) (lf 12080873624) (lf 12080873624)) (node (lf 12416622761) (lf 9372080991117006307372) (lf 12416622761) (lf 12416622761)) (node (lf 8191327264458147414166) (lf 141303619682330) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1117028512710705334) (lf 16375513114) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 303139) (lf 6198790635077291409424) (lf 303139) (lf 303139)) (node (lf 9371806279240076607646) (lf 9150666026733141884986) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16980353181) (lf 1157555959406379078) (lf 16980353181) (lf 16980353181)) (node (lf 140204578824383) (lf 135255903092846) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 59926403915789) (lf 7527046286976412385308) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135754527527676485877828) (lf 9372081014206750490710) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577781959) (lf 882780298318921736) (lf 16577781959) (lf 16577781959)) (node (lf 3227941) (lf 1071954575231434778) (lf 3227941) (lf 3227941))) (node (node (lf 64325524299813) (lf 9371783745845017919518) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027432137) (lf 10805755926) (lf 14027432137) (lf 14027432137)) (node (lf 9372026984762365821102) (lf 134148203429900) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3277139) (lf 9224317884044176670758) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 4630814725) (lf 3195235) (lf 891820485338775620) (lf 4630814725)) (node (lf 1499191) (lf 8043618178033072422952) (lf 1499191) (lf 1499191)) (node (lf 64327672045651) (lf 17248698450) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727597867061) (lf 1107983372787269644) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1253401) (lf 918828887084204067) (lf 1253401) (lf 1253401)) (node (lf 16845856947) (lf 9372080992216517935150) (lf 16845856947) (lf 16845856947)) (node (lf 16711885013) (lf 945847192018108454) (lf 16711885013) (lf 16711885013)) (node (lf 1702429936701104218) (lf 130853024677926) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 1324083581899038754) (lf 9371864802941729341456) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1515697) (lf 9372026963314640552008) (lf 1515697) (lf 1515697)) (node (lf 14966972575) (lf 137447141605409) (lf 14966972575) (lf 14966972575)) (node (lf 3252619) (lf 7305793441184017317910) (lf 3252619) (lf 3252619))) (node (node (lf 12819226791) (lf 8043618171436002656284) (lf 12819226791) (lf 12819226791)) (node (lf 1679437) (lf 74769005494280) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 9002812823478508863496) (lf 62129722466349) (lf 62129722466349)) (node (lf 3195187) (lf 1062964968028782618) (lf 3195187) (lf 3195187)))) (node (node (node (lf 109962438246537) (lf 3457393) (lf 9224480030123436720196) (lf 109962438246537)) (node (lf 105015642841239) (lf 8043744278822639026216) (lf 105015642841239) (lf 105015642841239)) (node (lf 16443416773) (lf 1157540563022135318) (lf 16443416773) (lf 16443416773)) (node (lf 1135043461982748884) (lf 1108000964973576204) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1270064576834289691) (lf 918836583665713187) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 16980091067) (lf 7896134305132256542774) (lf 16980091067) (lf 16980091067)) (node (lf 8255135771) (lf 97867340251186) (lf 8255135771) (lf 8255135771)) (node (lf 68727732084797) (lf 129755526299716) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 57727112241161) (lf 8043492068447412797464) (lf 57727112241161) (lf 57727112241161)) (node (lf 125907840344261) (lf 9298276018015710412876) (lf 125907840344261) (lf 125907840344261)) (node (lf 1827025) (lf 74768535617544) (lf 1827025) (lf 1827025)) (node (lf 3375377) (lf 1107967979624923158) (lf 3375377) (lf 3375377))) (node (node (lf 11879702697) (lf 9150566931048665137180) (lf 11879702697) (lf 11879702697)) (node (lf 7449747535) (lf 1107974028146950152) (lf 7449747535) (lf 7449747535)) (node (lf 139104127590573) (lf 213004) (lf 139104127590573) (lf 139104127590573)) (node (lf 3473729) (lf 1108019656671526938) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10035389090458612408332) (lf 3449251) (lf 9224471030620763357266) (lf 10035389090458612408332)) (node (lf 3825655833) (lf 9371846803936382615596) (lf 3825655833) (lf 3825655833)) (node (lf 135804250415255) (lf 97859890585626) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204444672215) (lf 134150485868566) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 999903581619609750) (lf 1080981565829988387) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 8523341871) (lf 8043708259921224646714) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 1157555959272161348) (lf 8389369933) (lf 8389369933)) (node (lf 69827243728991) (lf 135254024044626) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 828759099802173576) (lf 7526983236581629083676) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 127008023060679) (lf 9372062995410194464846) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925351) (lf 108860778528776) (lf 1925351) (lf 1925351)) (node (lf 3326235) (lf 945847186716147738) (lf 3326235) (lf 3326235))) (node (node (lf 102816619602099) (lf 7896026205547059920926) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583965263) (lf 115454224113676) (lf 7583965263) (lf 7583965263)) (node (lf 132507192058063) (lf 1062931982679457804) (lf 132507192058063) (lf 132507192058063)) (node (lf 3539273) (lf 7748434242956652068902) (lf 3539273) (lf 3539273)))) (node (node (node (lf 116560313417880) (lf 3383707) (lf 116560313417880) (lf 116560313417880)) (node (lf 16711622825) (lf 8855274920576303972398) (lf 16711622825) (lf 16711622825)) (node (lf 9076798001593970114710) (lf 1157516374705487908) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306077785) (lf 97867541135396) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 29139809902597) (lf 6198808649475800924176) (lf 29139809902597) (lf 29139809902597)) (node (lf 1056831) (lf 9372062984415078187066) (lf 1056831) (lf 1056831)) (node (lf 8523604059) (lf 115459526295634) (lf 8523604059) (lf 8523604059)) (node (lf 9445881521099197104318) (lf 137455463252086) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 11879686309) (lf 8043564128240474112028) (lf 11879686309) (lf 11879686309)) (node (lf 110514274869385) (lf 9298276025712291807322) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642313) (lf 1062924286098096136) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211559) (lf 891820483057057818) (lf 3211559) (lf 3211559))) (node (node (lf 11363716797751741530148) (lf 8855364983772758523934) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14027399313) (lf 11006148641) (lf 14027399313) (lf 14027399313)) (node (lf 62129856946281) (lf 801730896981164044) (lf 62129856946281) (lf 62129856946281)) (node (lf 3391829) (lf 9224443984833743274022) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 40133852209157) (lf 3342691) (lf 945863680867319876) (lf 40133852209157)) (node (lf 65424633258023) (lf 9371783751342576058408) (lf 65424633258023) (lf 65424633258023)) (node (lf 12544308438262509879364) (lf 17248911468) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1675407239156768820) (lf 1098986069003108364) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 10268893321) (lf 1135001672419213347) (lf 10268893321) (lf 10268893321)) (node (lf 4094124077) (lf 9150503893848021368884) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 1157554857747251238) (lf 16711884953) (lf 16711884953)) (node (lf 140204713140459) (lf 107764085456946) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 127005875314855) (lf 9372026932528314974224) (lf 127005875314855) (lf 127005875314855)) (node (lf 2105521) (lf 8855365009061525962828) (lf 2105521) (lf 2105521)) (node (lf 778329) (lf 1157559260491448428) (lf 778329) (lf 778329)) (node (lf 3326211) (lf 8781532967083465801750) (lf 3326211) (lf 3326211))) (node (node (lf 1071961176731410598) (lf 9371783744745506291740) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7315496973) (lf 801729253485199368) (lf 7315496973) (lf 7315496973)) (node (lf 1639371844329504812) (lf 9076680864566774104072) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3391797) (lf 1126015363751493658) (lf 3391797) (lf 3391797)))) (node (node (node (lf 42332338626565) (lf 3178869) (lf 9224317901636362715206) (lf 42332338626565)) (node (lf 105015642742935) (lf 9298140890235679752232) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232641470535) (lf 1157554856673509398) (lf 52232641470535) (lf 52232641470535)) (node (lf 1135041811574325428) (lf 1108015258624950284) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10478164998020239958042) (lf 954875276826345507) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12684992669) (lf 9371900852629469298742) (lf 12684992669) (lf 12684992669)) (node (lf 122060556427474) (lf 1157559256599134258) (lf 122060556427474) (lf 122060556427474)) (node (lf 114852675792889672658419772) (lf 137452107808836) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 89464347826477860678565896) (lf 8043618169236979400728) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 125358017413317) (lf 8043744299713359953998) (lf 125358017413317) (lf 125358017413317)) (node (lf 1810641) (lf 882780298318807048) (lf 1810641) (lf 1810641)) (node (lf 3490065) (lf 801730896981164058) (lf 3490065) (lf 3490065))) (node (node (lf 11879686289) (lf 9372080982320913285148) (lf 11879686289) (lf 11879686289)) (node (lf 12322920488879407095878) (lf 1056780) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 8855504637150434525356) (lf 13153894412) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3178821) (lf 7305658340891777351716) (lf 3178821) (lf 3178821)))) (node (node (node (lf 114359947894920) (lf 3187075) (lf 1126035154961088616) (lf 114359947894920)) (node (lf 8120639541) (lf 9298077842039919706156) (lf 8120639541) (lf 8120639541)) (node (lf 135804116164807) (lf 141300532297754) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775308983) (lf 11140382746) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 270367) (lf 1117012562409111587) (lf 270367) (lf 270367)) (node (lf 12819325087) (lf 8043735281518988918842) (lf 12819325087) (lf 12819325087)) (node (lf 14832853197) (lf 1157560357318737988) (lf 14832853197) (lf 14832853197)) (node (lf 115457138711704186634747966) (lf 16375513192) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1532077) (lf 8043492070646436053020) (lf 1532077) (lf 1532077)) (node (lf 126457663258823) (lf 9372026969911710318676) (lf 126457663258823) (lf 126457663258823)) (node (lf 15906676901) (lf 130851011411976) (lf 15906676901) (lf 15906676901)) (node (lf 3490077) (lf 1098969576328445978) (lf 3490077) (lf 3490077))) (node (node (lf 12483723443) (lf 7527109338470707314718) (lf 12483723443) (lf 12483723443)) (node (lf 5436448785) (lf 141303082745868) (lf 5436448785) (lf 5436448785)) (node (lf 140203773485263) (lf 91262015455244) (lf 140203773485263) (lf 140203773485263)) (node (lf 3293515) (lf 9224254833649393369126) (lf 3293515) (lf 3293515)))) (node (node (node (lf 47832447000599) (lf 3506559) (lf 47832447000599) (lf 47832447000599)) (node (lf 67624059232307) (lf 7896134300734210031662) (lf 67624059232307) (lf 67624059232307)) (node (lf 5973401625) (lf 141298250874916) (lf 5973401625) (lf 5973401625)) (node (lf 113643749955257345633878072) (lf 11006705700) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10773132750418740527108) (lf 6862900443329807499280) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1056825) (lf 8043708267617806041160) (lf 1056825) (lf 1056825)) (node (lf 6376054815) (lf 1071972170840522834) (lf 6376054815) (lf 6376054815)) (node (lf 1056893) (lf 882787994900316182) (lf 1056893) (lf 1056893))) (node (node (lf 15906349229) (lf 6862999529118679597084) (lf 15906349229) (lf 15906349229)) (node (lf 972891882211819716) (lf 9372081028500401651824) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1621361844068098088) (lf 1125974681820807176) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3375401) (lf 1071964470836232218) (lf 3375401) (lf 3375401))) (node (node (lf 103915996995749) (lf 9298122870339612098590) (lf 103915996995749) (lf 103915996995749)) (node (lf 50033618231379) (lf 11141390374) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279995991730552880) (lf 891803990382395404) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3359063) (lf 7748515314347014651954) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 40134926016521) (lf 3342697) (lf 1062957271447568452) (lf 40134926016521)) (node (lf 93696104730989123407855654) (lf 9150503887250951602216) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510330785989) (lf 17248977012) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104933028021) (lf 108858631045132) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14563877001) (lf 1080959575597105187) (lf 14563877001) (lf 14563877001)) (node (lf 4094074909) (lf 9372026952319524274228) (lf 4094074909) (lf 4094074909)) (node (lf 8255152219) (lf 1157559255793827878) (lf 8255152219) (lf 8255152219)) (node (lf 1144052860663447770) (lf 129754318340146) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 126455515512999) (lf 6715317487938654404632) (lf 126455515512999) (lf 126455515512999)) (node (lf 46734412161093) (lf 9371900864724097204300) (lf 46734412161093) (lf 46734412161093)) (node (lf 729169) (lf 1157559260625666158) (lf 729169) (lf 729169)) (node (lf 3482023) (lf 8707754997987748134934) (lf 3482023) (lf 3482023))) (node (node (lf 7583703087) (lf 7822347314543632957468) (lf 7583703087) (lf 7583703087)) (node (lf 130306960629957) (lf 1157533965012746248) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639757) (lf 9076689871766028861448) (lf 139104127639757) (lf 139104127639757)) (node (lf 3473719) (lf 135247849914394) (lf 3473719) (lf 3473719)))) (node (node (node (lf 42333143932933) (lf 3211639) (lf 9076861042636729712710) (lf 42333143932933)) (node (lf 9076653869361651925158) (lf 9372026945722454507560) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65427317907479) (lf 1157560354231730198) (lf 65427317907479) (lf 65427317907479)) (node (lf 69827109511223) (lf 91269531746326) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 34636696870935) (lf 1135019264605519907) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228341815) (lf 9371927874227233570870) (lf 4228341815) (lf 4228341815)) (node (lf 137453853434066) (lf 1157533969039278148) (lf 137453853434066) (lf 137453853434066)) (node (lf 139105067245805) (lf 130855172161606) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 97318121824393) (lf 9372080980121890029592) (lf 97318121824393) (lf 97318121824393)) (node (lf 47834058006599) (lf 9371909873022863589454) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105561) (lf 1107960283042775048) (lf 2105561) (lf 2105561)) (node (lf 3375385) (lf 90166933094426) (lf 3375385) (lf 3375385))) (node (node (lf 16174686353) (lf 7527046288075924013086) (lf 16174686353) (lf 16174686353)) (node (lf 122059751022790) (lf 90170758299660) (lf 122059751022790) (lf 122059751022790)) (node (lf 1957999) (lf 15838576652) (lf 1957999) (lf 1957999)) (node (lf 3342661) (lf 7305793448880598712356) (lf 3342661) (lf 3342661)))) (node (node (node (lf 12147990681) (lf 3375485) (lf 12147990681) (lf 12147990681)) (node (lf 12416639157) (lf 7896161321232462676012) (lf 12416639157) (lf 12416639157)) (node (lf 122609976533143) (lf 10805379098) (lf 122609976533143) (lf 122609976533143)) (node (lf 135805189939383) (lf 14093533210) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1319071) (lf 1144046255204073507) (lf 1319071) (lf 1319071)) (node (lf 17114325175) (lf 8855419042361449857082) (lf 17114325175) (lf 17114325175)) (node (lf 16980353237) (lf 1157540566243360838) (lf 16980353237) (lf 16980353237)) (node (lf 140204578889967) (lf 134156257230956) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 15772115119) (lf 9371657643955939688476) (lf 15772115119) (lf 15772115119)) (node (lf 57729259987013) (lf 9371927891819419615318) (lf 57729259987013) (lf 57729259987013)) (node (lf 1099008066820014244) (lf 675614712641273864) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3490079) (lf 891810587452260378) (lf 3490079) (lf 3490079))) (node (node (lf 64325255864371) (lf 8043618172535514284062) (lf 64325255864371) (lf 64325255864371)) (node (lf 14027448525) (lf 135250735710220) (lf 14027448525) (lf 14027448525)) (node (lf 140203773255855) (lf 115454224056332) (lf 140203773255855) (lf 140203773255855)) (node (lf 3490127) (lf 9224263840848648126502) (lf 3490127) (lf 3490127)))) (node (node (node (lf 118208171548823) (lf 1134986279256350736) (lf 118208171548823) (lf 118208171548823)) (node (lf 11584834534455804051482) (lf 7896161322331974303790) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 8120901705) (lf 1157560355171254308) (lf 8120901705) (lf 8120901705)) (node (lf 9445854497302812229816) (lf 135250937036836) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 125906229502117) (lf 8043492064049366286352) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564857) (lf 9371873840927309676616) (lf 1564857) (lf 1564857)) (node (lf 14967070935) (lf 1108000967859552338) (lf 14967070935) (lf 14967070935)) (node (lf 2105597) (lf 1062931982679490582) (lf 2105597) (lf 2105597))) (node (node (lf 1433647) (lf 8043600157037493141532) (lf 1433647) (lf 1433647)) (node (lf 972891882211819656) (lf 17247830049) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16846266603) (lf 7231871349203642138632) (lf 16846266603) (lf 16846266603)) (node (lf 3391789) (lf 945864778902454298) (lf 3391789) (lf 3391789))) (node (node (lf 16443154611) (lf 9371927861033094037534) (lf 16443154611) (lf 16443154611)) (node (lf 120410953392339) (lf 17248436274) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507191877809) (lf 1107976775717404684) (lf 132507191877809) (lf 132507191877809)) (node (lf 3375457) (lf 8781541989675883348018) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p32620 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5740ec47498e461d228cac7010dfe0c5c18985510c6215ac8c9c0f9029120f605d89828f6f1edc42b883ca323344c2548cf0a31f082c318518d814e1a2c635518b864e17a62a487b710ae20322f3c5e90a9e179a8c4c30d060a071c148518799da0ecc69250918ab642423f3c7030dfe15f42d9471180061f9c4138710a30b15842f051838ac60d6a392c8570e4942d685f81128eeb1dd485a8346a30311641ad517f8e061bfc2c085b2a2fb136c05d517b85ae03424b5d17b05360a5c4b5517b92ca0a944ca5179a2ba1eb28add15b017145de182853101a145562949155083145d63cb81f0a2e7038415682d3063545c616d81d722bd2f2e20284b68c131c0c1f6860897932f245e5831aa2df14c4299831aa2db0cb426e83a2a2d71c0c304516989aa135c19d51678b0a178a8b2c7ab05f517262f785c8a297452c17d516381f205428b0c7231015457e08a823ca2bb1c74426515b8a521d444318800a2b3218c3bf515781c2139405d51559002454e43187ee900f1c844038528a2a314b41df514b8f5221b6437886c9f9712ac7e541e985f6452c0f4514f90c61e5a8a6c2fb22971e5c43187aaa293124c340514785a60b54891474b90821d2a8a2c57f0b75450e217820ca2830a2c11681d8a27f1574084513d97822efc18d4c819902320c18d513b81c6446c29f831aa27302e40f88753109e1e6289bc5870aa144d607c913385620832898c2b1036a0c6a897c5570aba0e82065c0df019544b61968380a25715fc2a8512989c61b22893c6e70bc54496100813b020d448e2b58122a24307ec0eb511f8922446a88ec1fb00cd125607184950141446e07180a0a233037c16b80caa1bb43743b751178faa1f9288ac5630aa1444e2c28550a2231614887c5610aa1443636f85610cd11e8643787a0a217160c2a846dd8dea13e436e51098dea1b72883c6f709a60bec05c87ab220b218c3a851038df617dc880c2fb105e20c43d750ff884e101a87ec84110b543ee2ad8550a1f321bc3fb47dd90de1f72410c857104143de38388210b2543d61058108a1e742fc087470b8e1643c640785488e77209c39d50a98e061bfc37e8b510b862d2a508c54306320c5c02c4a0d8e061c045098a0d0ade28420e3c6ff0dfa071c2c190d1215143be3fe87c68e1b1c34001476da1561db2579c39515e543b61d6908e8e331c643df50eb80061c4e38a8712a1d31c643ba50bd8eea0d2485ac7190f9142a60e3858302161bfc37e85390a6242a42b0869f178e12da854c1c70b061c0c37f86fd21d2152c2f186a102fe09cc85490bd17fd42a618290e902160c4c11f8cb9038e160c37f86fd0d4209cc381854b0bc605fc85490b50a620c1418c80d1038e160c37f86fd0d3e1c0c2a585e10a7212dc2a18531077e116404650e9838e160c38186ff0dfa43a42f3815d0d4142a607490a9022542f60748217217a42c2874c1c70b06150c29885510ac60efa873c5390a6212da872c43921c70d24870c3fd21bf1f0c86ec8590fc51f5642087d4838f1bfc37e8587038e1a7a86dc32b21b31edc38387058e0a000a86bc00f01ed42c607490b0a1ab14c41e150d38e321daa868c28f0d411f8683f87e0a1871c0c37f90c2a0eb000c83a80f6838f14e429881c7096d433e2e385c31561433684483faa1971ff43f4481390261522864c613218f15241fd88139026431641387e6a18705d42da50bf8a921dbc42c880ea1730ff40e690898fd21ff43c941c78932161c08580e90dfe1bf43508273051e071c5e38bff211241ec84c90b5842e42ca856c12b02214226844838d2146429e69083b319d5428e07482172133152484c81cc978f1c0437e8313060a1984331845b0479071e2c386ff0dfa1a84147849901d21c0c2a581c7178e32cc85185b2978f126407490bf178d071e2c386ff0dfa1a841478499214e42b42a581c703b64302854c76f0e161e3c0e641c78b0e1bfc37e86a1051e126485390ad2172152c202827301d2055c0828125216a430c22d8c23042e42a40e350b581d2085485a50c3977642fe1cb908aa173126485390ad0a960ffc85f90b92183055c08450bf82ae041285ec113217741943c750b983b609cc07487010dfa049485c8665041e42d685a81c6a17303a46118217216f072485ac78f0e161dbc08850b3842a30fa856c54b01d20c4c186909d041a42b2858c217039942be4098548a15b14e418683190176422c1cb839321422f2a855c8570ec5429e2a587030dfe429c1c785b317ae0e5484a8ccaa14b4294854d0990a91429e074908aa14b07940e5472d90ae1cb2851c38f21154286213806ca13f419c3ea509d8e021bfc214862ea137072c84cc8130f23209c3c850978716000c3ea88410e194256213833a951b190c54650938c822d3a848c7010dfe07f4318508fa10e0e323ebc7fd0fad4236639812b198d422e843838aa11303a4843c70f0fa942161c68349210741bc3e950818fa241fe42b87b6a0fb1c0437e84570cc141ee2a1853108b20f0c1ad507983fe18c283bc0f5000641d63b188570e0941ce2a4834920e3203c837c8590f851c3e387906d90221522835cb470b862d02834c4590811419e4208810a0cb21643b750638e061bf40c885e2a0c303a4089505f81d6072282ec3d9035215cc2fb505b862e0c4c08a8148a0b3150c29f834b06ed) (ReplayFast.packedGroup 6 0x18e4553856f00c21bfc562852712121bf43808ac30dfe2b14428860f15222adc49a825d0e062b0431c8aa70ade11fc1ec80610a8614e418b830d075605f418e80ed01f20da450587cf035204dc391877c90a31bf43808ac3156e24d412e883d0e062b0431c8aa70ade11fc1ec80610dfe2b1437985430a72345c33b858b10a22ab438f87cd121246541b449098dfa2adc49a8639154e004400e91ad12112ade3f786fd0e062b043808ac30c722a9c2b7847f00c21bfc56286f3062e0c3455d8ab700c62a4415082570cee212c0be871b01da45d255bc7ef0dfa1c0456186ff156e2b1255dc83d0fde1bf43818ac10e022b0c03086ff158a292c2c68d17156f183c55b483d8dfa1c0c5608701158618e4553856f00c21bfc56285430a72341c2c58aad107a0eaa55bc063152120f621787ef8dfa1c0c5608701158618e4553856f0dfe2b1455b860d0fde0ce42ac8d0a8fdf1bfc37e8ac5156e1c0c5608639154e01842a185391576162c18f8cca8f97156419d46398dfa18e455687cb0022150c18c831700ba20f4484463980c2150c29c91a90dfa1c0c5608701158618e4505857104b6018437f8ac50de6150c29c8ab70c1a11ec265867710961c6c3f78419232b0c741d046398f96004403087010dfe150c29f8317062646548d88d1707020544196832f041618e28dac7010dfe18ba8d9c009064d46c603086fd0e022b0c37f8ac50a8614e43068ab723530cb41d0519580c2150c29c83a10dfe1bf4562832d156e1c04561860d065e1c0c56087cb0022163452585430a7e0c5c189837f02a2053c07c856b024618e468585ef0322347a3e5c0610dfa1c04561870315821bfc56285430a7e0c5c18987cb0ae2282c8ca8ba9070205442c6858b0aba292c55680f9065a2a4431c860f1759465637e870315821c0456187cb0ae2282c0138909232a2ab441ec6fd0e062b0437f8ac50b16018429c8319061a2f5c01d883ca32b01842a18539074d274e029884d8e661c743a18094818b01c437f86fd158a1bcc2988319060a134c153852905f6031406789d28f97018437e870315821bfc56285430a7246542c58aad235221343e583aaa3531bf43818ac10dfe2b142c68a4b00c21c045618317061a096c12b8a0b1522469e07c817c909b2e9c37e870115862adc23d86ff158a1834379867710a21c7c3bd8703158246542c58aad0b1a292c03085430a720c5c186884d075605f419780ed1a1604dc31c80f9141546560308d06957f41fc3e04abb87562ab2426c1a90356282c01389088f97018437e870315821bfc562832d0a4f2ab42c58d0680c31bf43808ac30dfe2b1438185430a720c4c1868581232a01842aa85570aa6342c3078a91041a07640ab83a30b7101862c086fd0e022b0c38186ff0a7e14e42d9852700c211ec23f8483156e2a9c49a832d0862018c31840618a4e1c0c37f85810b6646542c486fd0e022b0c56286f30a7e14e429880610c1618343078ab7152210c40318065063a0cb449a8983154e036c26982a70f961c6c3a88861016e1aec25b84af157d1f2e37e870315820f643808ac304ba036c379853f0a621d043e5884b01220d9c33a8071088218ec2348aba80c346542c486fd0e022b0c3818ac10dfe2b14379854306320c5c030898309a60a9c8d386bd05ea096c12e8861141624d438d882b0bf20f641ee8aa7121200a402e40618e0646542c486fd0e022b0c56086f3235219dc425884d10a61c6c38e872110c220b43a38061126a036c04a8011235a24248d7c1ab07ba17e2030c6ff0dfa2b14379806100be2adc54884cb23570a8435e51a984ba095c49a805f1521469e15384d30cee1af4456c84b0e33218c43045278dfa1c0456187191416096c1fa86ff232a2b1437991a7156e22b48d491ab0cee183c5488527174e46b4484801b00c624d28d6c54306320c5c02e45278dfa1c0c56081a90e022b0c12d91950b121bcc00881370ef21dec38e871f105a1d142fc852707b20f7404a8aa71212009449a51ab8de61bfc37e8ac50e022b0c8ca83f50e32282c12d91a7115a2adc3818ac1035216042d985890a8614fc28f847508fe17e455d8aa7105a0cb438e85510ef20d3c09b801106f146a637e8703158206a43808ac304b646542c486f30a860c6418b884d10a21c7438f882d0ef617e409b83dd0022017448451a78c1a11ec26586770826454c42548ad8e061bfc2c085b3071e16d40b291950dfa22b43808ac3158a2adc21484271a16331c307800f233b467419551a5864a003c8cec7bf21a603da38cd09d0e311ef63b4876b8ffa1ef238cc6fd0e022b0c38181250dfe16042d9838f0b6a05948ca88ad158a467454880f91a16183455b842718ee331c078800f0ed61c6419551a3893210cc204519d8dfa1c0456186ff232a2b143078d0aa32b160437e870115861c0c56086ff0a8614fc2b8856f14162a9c8ce85530b6a16cc3179195065a0dda8ced19d0dfa1c0456186ff0e062b042b88a0b062616048d185b5226a1bf43808ac30dfe2b14548860f183d468e8ce86fd0e062b043808ac30ade2a9c2b88a0b0a8614fc29c831906260c342aa85570702083401491a18176019a8cec6fd0e062b043808ac30ae2282c2c08317062607648ce854b0aae05248cfc15d0245467638186ff02ae16d28cdc7992333213c43251978246)) (q (ReplayFast.packedGroup 6 0x8638a8a230aa6152c31c86ff0e0218cc0ff8021080a41f422c8a068e2b288c2a986390dfe1c043db41c9812a1df405c40219446154c2a6854b0c721bfc380863303fe082c56181db0f96008437e8cf51966281433086630866083c0e487930e2a1fa41fe84990d3e2aec68e4a05996634645038097140a10cc553820f0392192c3c7883f90b220fa553c31922ee0212511c6392369281618c9177010d1ede319820b1446019231cc7ef0f6e18e450287cb00420194553890915ea149a585c27d21312b0e07380eb18e12a9e2b584290816332c67a8cb301d62a9c5858a07012e2b0c1ae8b05001a2f5a585c0eb0e021bfc37e86610cc618c4219820f03b60fe484481c8954f10a4205855b18f2003c67a8cb301d62a9c04b8ac306ba2c162f483289587150c18c831700b200b2553ccb301d61c0437e8a070cc210cc38883f8940f30dc6598313060a090468c821900c11ede31c8a050ad610a420587cb00ca14fc298909103fe075411887cd0a4e083c1198469121234641ac8ccb19ea31e461b835d001e10f432587b70651281630580650e021bfc37e86f3062e0c4c55381c3212207fc3e68527121205246838c9718f204ac5218a45140e2814267829d04ae1af48cd81ec954f18e45538af515861c0437e85670cc52bd638086ff15e92b0e03287ef14462142553c7010dfa0c4c182823d047e159c23186608c731f2c2a1853f06ee18e254cc0e9216d286e04b808a8c731f2c01080650e021bfc3f78639130601943e580210fde18e421487030e021bf429f8531062e0c4c54c854b154e24246658ce51a0e0d7c5878b13158615c433086631436119c11d8148954f1fbc2934a998e021bfc3184a238a4e242231cc20b00c600c409281db0c7224246658c7906d3039c00790768043019438187010dfe1bf42a1853f0a7214c418b831300420de454c8369161e2c4c51185530f9a16cc2bf820b02a2427450d84b50ae246445854a238a7e150c1bc8a230e021bfc18b8313154e054457ac20b1307156c318436986d20d944c14ac38a6214fc23286fd14462c14560cce519ea10e468c4a99804214fc2a1837900ca1c0c38086fd062e0c4c5cd8cbf198e0d8c5878b13144615c46658a1b15321f32511c7030dfe1bf458a858b161d242638186ff0dfa24245118b76957712b4631499d8e021bfc83c493981ce41da428ccb31a320c4c1828850804301942a1853f07021fbc0108939154e2b041058abb0b162672560c6ff0dfa2ab455d858b0b1e149c5334abb8e061bfc37e8b770a4e2422553c5430a7e0e0438187010dfa2a9c6838b75161e2ade2ba8a3e955b156c0834939862e0c141868313227605440a7820b0ab604242b583590102055409140218a720c6418b8313061a00840a8820b234100862a1853f07021c0437f86fd12722a9c2c58b79162a24fc522856f00412a9e2a1853f07021c0437e8d0719962ea41b28a5916252a66105815095230e4c66b4a598ae2286a525c6ff0dfa1c045bc870316ee150c29f8381162a15bc00e8ba69447163c533499d8dfe1bf43818b770a860c6418b830d00ba05f448c8a67007a163c5eb49098e061bf4484498386c2338a49cc7030e021bf45ba893d147e2c3c2ba802180422e9a487ccb92166328a484c58b0b2229923e5c42f0f951f3e11d866487b30c4c186914280cb01943e786fd0dfe2ccc3818b2d0a720c6418b830d02fa296450883d88e731c8c39c43d9921e0f6405d899c905f41c42a4479781b244e2032c0ed0e021bf45988703165a20bc2b7857115ea288c484890f00ca03744c180f901f62a6438086fd1662095c37f8b3305421c0c5968571144615bc57a87cf03e21e5c38d874114960044014893909060252525c5430a7e0c5c189838106fe053c19d856b085e345c2f78d1f14171614831498380ca1bf43818b2d0f9e1bfc5998a590b1a345c49ac55b21e9019637e870116621c0c596882f0ade2bd42b88a231212243c3e786ff1666183c3068a99163e03e452c83d900c924262a18319062e009c02e48c1842e071c6954851992e08fc41ec21700c120be3e787010dfa2cc437f8b330e062cb4683858d14b220bc2ad80ff1a16183c54c482f8f9e1bf437f8b331a0e23043808b31105e342c30786ab1a26161c37f86fd0d4209cc1478549213632c2417c6ff0e02463a406c80d0a9120b62a4909f07111f3e3e787ef8aa645fa3e7c7ef03b61bfc38185b902ca1bf4460870116622ccc59685430a7e14e43e7860d163e20b48bf854b0aaa10c4417866d0ade2bd41bb907d19ae469463f482f97aa31dc663800b233920b637f870302ea16e23e7c7ef0dfe1c0c2dc86fd11821c045988b2d0f9e03e451185711a151fbe37f87030b721bf4460870116622ccc5968a990f9a183c0ba87cf97ba1bfc38185b902ca31f48bf800b0aaa342c668856f0ae20c9c3de80f28f9b1c0437f85530c610196032899c8efb1d4443187408b7b1c7c41745b98b7a15342dc46398a860c6418b852701f201640174527862e0c340be43d98b1a00e45eb4369973e2e6c1af8ba6818b20c43e640618dfa1c0c5608639154e0f643808ac30ade1bfc56283691496163437981a50bf220bc38f88050f5e20b438e8743107a018468b860f15222adc49a825d01b61fbc23f8065012203144c143698dfa1c0c56087011586) (ReplayFast.packedGroup 6 0x1c8452c85508e2b1c544d989970152257a38ac71513ce0294572475d862e0c342ad855302f91d6e37f86fd0a7214c425d857f0d411c8e39187608e431c0c37f85530b691c7638186ff0aa61d6a2fcd1010bf100be1b7802e8e37012c38086fd15de15c450b4715814e028c4ff443f8ab21542209c27d21710f6602586fd0bde17146318d1d095e2d1a0f8c6fd12ea1bfc37e8a8f1512463453840b7814e31aa03fcc951a1a085c658404b8e061bf429c8319061a012c05d89b480bb0dbc016404b8dfe1bf43818b770e022dd42a18319062e0c4c186830500fe01c405b805d2276245c49e804b00ca00ec5c4801b147e00845ee860f153e1c542dc890917ad012e37e87010e062dd418b8305061a0c4c03f8071016e44ec49e825d0906150c18c805d122e1bfc5bb82a709a6012c3068b5707b245b4587801d03e1012e02585430dfa1c0c18b8305061a0c4c03f8071016e44ec49e831900ba245c0588bad17ba007400d8039161e28fc532916d0e2a01ba025c5430a720e8c1d385550b121bf4380870316ea0c5c182830d062601fc03880b7227624f412e84830632017448b86ff16ee0a9c26980d90de614fc298860b165a1af4430871b1002212c339863b08d22d8421e843f17a62e8c0258528816f1bfc37e870316ee0a9c269870116ea00442098b5707b202dc49e84830ef91a761cb8bbc83e303643ae40b787b21bfc37e870316ee0a9c26980d90e022dd437985430a720c5c1868a4f00c62a7c05b87530eae1c74390879910d207c435e80ed0b1205f43cb43d980fe01c438186fd0a8614e42988319060a033c50080a3014a2bac5b684bb096e1a741ec893d149e2a9c2138bdd19a20e8c1ca8064882701fc03886ff0dfa1c0c5bb82a709a61c045ba86f30a7214c418c83050c1a11ec45680cf140202945b684bb096e1a141fa86b910ca1c7420948ad8dfa1c043818b7508f61bfc5bb860d054e134c06c86f30a8614e405b87530eae1c7439087f110d2106435e831d07460194010839917b91df606c825d0ebb02543be80b68ea3073c14844138fe2104a1ecc6fd0e060c14298807f00e20c640678a010dfe2ddc3808b750de614fc29c848304ba01d40398b6100c20ffc23484b90c76197c34285510ea2182c3078431153e15740e783d88ea30a9c26986b9115a19ca03fc6ff0dfa1c0c5bb82a709a61bcc03f871b10c22a2c2c486bb0ea2299434286ff0dfa1c0c5bb85390a62055c57a47518dfe1bf43818b7709a6036403f871b0ea21edc2a18319062e00e43ae4a8b8a72150c1d38a8a95eb2bac25d8af495171bf438186ff16ee01fc38d80650ea2134c06c854306320c5c3db803b0eb91eae2ae83388f2f0e9c48480648ebb016448b41f18c1e095c0f84475854e134c128c0d9017101fe37e870301b21c045ba874100fe24f4241825d012101fe37e87030f2e2a7c38086ff00fe293c0318c3d0042288c2ac862e80ff1bf4381854306320c5c03f8917012e017203fc6fd0e021c0c5ba807f16c21d7406c847505d60944030807d140213dc063447590961bf43818797153e1c045ba807f16c211d458087ab0dfe2ddc15380d90de60bec52786730c82018403e8a01059a0b0c545815d15d52c0638186fd034e068c51f8a65012e1c5203fc6fd0e061e5c54f87ab0dfe2ddc15380d90e022dd4379854306320c5c03f80811402018412882c905f6025c02e8917034e068c51f871514c91e5e3d5875d0e821bfc37e870316ee0a9c06c870116ea1bcc2a18319062e183c12b8b9b127a1e5c28b847508f611fc5b08b57161e2e7c03f80811402018416482fb00b22c0448b4b9f973e30f2580c7030dfa14fc18982ed034e28fc0638029140201fc88d47978dfa1c043818b7504ae1bfc5bb860f0de6212c33b8741173624f440087970dfe1bf43818b770e022dd430781db160230f43198b9f804210bc5114b018dfa1c043818b7504ae1bfc5bb860f03b60a9c26980d901621bcc2a185390a620c6418b8313012e017448b803b00ca2e7c587871f07b6054429480ed00da07c45118799084e1c743a98865016e1ae42538b00973f150c29f8381065a01b23cbc6fd0e021c0c5ba82570dfe2ddc30782a709a60c5c1898bbb0f2e025c0768b8902a204c451f4b9b84ae0364241809097031c0437e85690466198a598c7450ef720c43bd41c981b60722596c7010dfe1094317477f8e361dfc0b44743909e1d0a58fc7ad05f52c0634284b916d92bd63458b6c95771c0c37e856322cd2ade8bc82fa93a7036c4e947338e86213c3994aa78a8614e4010909d0aa629662ac83a08fe71c843f94a4f8dfe1bf43818b770e022dd4306860f16ae018c54f479b90de1e6a511c5430a720e8a502c8090e8d20ae67183b31a111fa6040911a8f6f0a9c05c47638c1e46aa3adc5810b691cd639080db0e8e025238fc7030dfa1c7c2b78ab68e3f1c0c37e8a59161d1c5618b831322c51c1e1ea87fe8c731d0c42788028a4f1c7c39a43d590de1d6a1dad1990fe10d062aa833a8043019438187010dfe1bf437985430a7e182c3e586390c66076c10581ff1586288c2a9871519962e0463c8d07001e0084672837706be2c045898b0f162a132423d83d50ae203d43b187070f820d042938a4e8683069415286bd10c2219438d871d100220ac3f885290bea104c1da84370681))) (q (q (ReplayFast.packedGroup 6 0x290e5218aeb19d5290e5738a42961b03a44094b018b862d22534c7030dfa29a453b4af582fe42d2557caaf0c7e2cea575ccdf087a30b2573c439088230ba564c2310119289e31f90b8921f289c613890f04323212506c71f0e061c045478689141a2b9c2ba8ac8951f1c0c38086ff151d290e680843b187d1c7e38086fd00961c7c5218573162520f61828313047e306c5fd8c2317fe1b3441e4a318e021bf40258b650ae228c256ac63f21312b4e4b887030dfa2b442e18ad4958b10cc8394a7d869228a600187c310b21c22409c81307f9289e4878217043630aa50cca27145215bc50c4a438e021bf438f8a4294f71b342e5493f8e021bf449f4a738e061c0453e8a7b0ade29ca542c5310a7e11b438186fd1a4a34ac676918718861104534cb3f0b862ce249fc93f150a18fc31e8a68950b1bf4380893f00c219045424aa79a4e34043cb8cd6954b2d743448b5e953f10cc1a44a8f96e628f42ba8b0c951b325c68c821719652a2e37f806115461a1c5524a898d1a1a2c0104a8394d62d1c3448b4494e334541d98ce494df25c437e90a90d122d1a535c6ff0dfa2b3c56a868715a5299637e802115121a2c5384a598b822a1a34ec69d095e293a528cbd9072e345234ec69d18c5293e5f283971a3902de05b89718b8e171402540b78e0607c42e08a6f12e21a3405b4a3f98ca12bc6924a038dfa153c37f8a3f0d42071c0ab85430a72152c2a787030dfe16d41d3853117722fec60b85650ad60e5c1e18c1b18120ecc5014a3f8a86153c2a587030dfe1bf42988a3f0ac60efc2f381550b6a2912525c0e921e529162a18539074e14c425d87030dfe2ee45f68c25182e12bc1cb8a16947f14e429884bb147e1bf418b830518362fb461283b3095e30242b58567032e308c366804b0b8a2a2251fc5310a860f0c60d85390a6212ec6128a3f095e12a462e90ff095e2ef437f85430a720e8c629839500ca1a1c58c4a3f8e061bfc37e8b41168a2d1c2e1868914f205745674a238ade2d0a50bcb27164a16345294a0380ca1c0c37f8b170b8229442c68b18940329cc57f85c315f126d606c8259012926ce00e81a30072274a313c6270aa1265e0db805892bf140c378493f94d62a34541493d813a01aa1bec22f03b20b5c042437b86f614f41be490985761b1a426c3df077d212e1f384d70a8d17de37d85f6902f0fbc02c47f78c56137c36247cf8dfe09ac30f867e8eeb0a9c35d47618aaa0cda39fc52b0a5e0e9a383c4870a0e0f842a346718a521c1c063466f8b620d0205cc0dd0076134405c463981b20a8c01c80b8888b10a420341a984ba120c2948639012102863ba811080b7037412e8483109a0142013c335067215541d340218dfe1bf43808b7900960c5c1898909004e0084609856f0ae22c54522836f02a1008648480210dfe1bf43808b7900b60284069c56720f9016e6028021183e1bfc37e853f0a7219c460740278dfe1bf43808b79009624f402d86ff0dfa0c5c013870116f2012c189814f148a15c4609405b86322424298830501a60d2c06886ff0dfa016c010870116f2023411d80a081a724242b5805b0dfa1bfc010870116f20d6c23180a1983e304c3368c2280b706a437e86ff0a860c5c18c802700b6246406e8909067a14fc2988313060a0284069893f1406007400d8b15148a11141a5876117d201cc562915f03f605748b844458dfe1bf43808b79090609740108b6700ea13dc61e80910e7e21bc3fb84450cda30ca0d4c02712121bfc37e870116f20c6429f83130cde028449f848304ba06a23dbd0bf02211d1e40b85488ce310c42088b588cdf00845d686ff0dfa1c045bc804b062e0c4c5d385710cda29145d8814f08c61f3a0d4c04b0dfa1bfc2a183170632009c02d891907ba06ac3808b79011e274c0d4856f0ae2292c58a8a45109617bc5d483ab8b02245a0d4cba7004f03b437f86fd0e022de4025801112be06a41d58027004a291449f857104b604dc06d8483166202521d5c021183e1bf437f895f0e022de40258c130ae22914014893f027a246406e890906de1edc0d480110de6150c2988317060a19c4337809513a61d1c4048833075617d42df819707861d8248bc55721850eae37f86fd0a8614e42c48917075626dc01d8b32826f096c09b49098a86242429f837f12bd25d62c283bf0bc1257e37e86ff0e022de4025893d962a15bc60949098dfe1bf43808b7900960044609856f0ae22c5452281a90052009c49f891904ba120c1ee890913a5212e02583dd0dfe1bf43808b79127e120c12e80db0de602543a38809106617d448b89b7109600ec5338b3301f20cb40354917863214e418680ba9213012c37e86ff0e022de4609856f162a15c45228027123200a42a1853f06ee0c6429c830d121202ec03449098dfe1bf418c8539061a0cb4599803b017626da3dbc6ff0dfa012c18c8543062e0f7402c89188353012c37f86fd035206ac522802712311d8637f86fd16a2012c54785c50dfa1c0c2f38c1a8e6f202439b475d83560f74027402180421d743db854b0a9a1d823dbc02114461bfc38087b6915b10bc19c47b7885e18ba3aec0210a8614e43ae842f07451d763ae91b48efb134c3db877d0d79218622c80869097012c37f86fd0b1a00e44db479986de0cda3cbc55916591df6434875790121d5a3b0c5430a72) (ReplayFast.packedGroup 6 0x2ec451181492122245c674881119c91f1e671897519ce1a1403f854d0216150c29f8317062633ac53c86cd122e15540a483770e3d104e342810b01d225d450187010dfa20f43318661041e10cc3e38bc7231229ac67c8cb5147e104c63247c78a7e01fc38086fd140620f433085310cc608d42338433041e25d42a183bd0d0a03a429c84bb080e2ec43e38c1b12e242d241eca81107920ae5dc854312ea14c41de868500fe14e425d89ef080e20ac5d88a6518352a062a189750a620ef4342807f0a7212ec540840708122ec42198a830f8f042c07483490f861f1c42c87fd0fa61dcc5968a19024a2ee40888a87841e0752540c5390d0a14c425d8abd15022a0e1d98a62950314fc29884650a8625d41de868516da2de45458b7280ff2a0403f858718490f660e38cec80ff2a042a189750a620ef403f8a0302160f645e3853915062a1c68284b51a4a344c63584ab230e2a2e38187010dfa2d1c5a18b410ae2170c5254a878dfe1bf43504a8387b24622540c07f1406042c1ec8bc701d225d438086fd0a7214c434284b51502338c66f8cab09522a0c2c086630cc22d24107843317da2cda541ca8100fe280c08583d9178e337c2548ce312ea339c29c85310d0a12d42a183bd062e0c4c54189ef166e2d242e08917029228e2541c3d9127d2a061ec807f1406042c5e38a6314df24fc535c5390a621a1425a854312ea0ef41d989ef94d62a244f74a6392ea306a49fc685061a0c1414843d980fe03a44ba8a030e021bf433084330aa2161c1ec8ced230e41ca1ecc54312ea14c4501807f0aa20ef42c085870e0614e425d893f07b2338c62b8b49095e2d0459b897102be2a1a1ecc5390a6212ec2a183bd0a7e1c0437e8a030cc2198c11a846702161bfc18b831314c618c43cb9091039e0ddc0a483d918c220ac25789ee87b30f64532c71f0b822832531c3b315ba0f648548d070d56342a1ecc5390a6212ec3818add21520f642e18687168124fe501807f0e021bf433085310cc6154429c8587097625d4219820f01d2339c6848a3f127e2cdc38580e90f861dbc1a38573022127be37f86fd150524fe2c08d150e061c0437f8159039e18c468f86ab2116298c2c78b6a82c319b4559407f821625d438185430a7214c41898305038e058411f918916ba16041de84bb00fe349465d8d2b1a2634748c382170bde2ac203fc5430a620ef40858305062608fc545807f127e2a342f7804b166e1b348538af6907b25d408581c7107924fe65a82171a4105860e3893f12ea280c38185430a7e14e429885510b020ef425d840908da05840ec820f010629946358d251a2634748c385ef15a22d0405489ee94cb03a457a8539038e14c425d854312ea0ef460d8c230d9a29945698a8914dd058650181610aa124fe4ba8b5d0b0e160453c85390a6212d429f846502160c4c1828b45127e2af411f918915722a2c59b807f0bde2a3253ccce719d6338c6768b49133b1b34025493f8a7214c45ae8587096a160429f846512ea2d1455e893f10b62cdc5bc8b730bde2b0249fcb5d12ea042c2c38b45157a150c29883bd0a7212d42c0853f08ca03a438086ff04e6057c53c893f039e18c44ce84391582204467e499d96ea2a044b88b3e927f267449f4b5d9406154249fc5310a7212e429f846512ea1c042a183bd168a2af453c893f16ee20ac4b88b5d1a3e19b45ad497594061c0c37e85430a6225d25f4c0eb17d12fb613990b897d307940784add94061c0437e86630cc2083c2198adc977711041a44bb9862e0c4c07e81489763150c29f833106ed2ea637f86fd21a12e7e38086fd173e424c0304b9f8c7a190c5594b098e021bfc588868716112d2667385ef19c92bee5cf8adc95f319b43244a198e06286457d85750ae22be257dc7030e022d242b98afa9747083c3324b9f8c7a2aca421c82710852e6e07390d690bb209c42e4b3f8e021bfc6908c9b1a12347c68a866d16c61aac0e38d24967b12dc34f4acd8e061c0437f86fd159a2ce459f8b3b167a28942b886891a252abe5578b3e96f32d746904b778a6214e425c853f08ca1c0c38086fd02fe2dd45b08abd16862d045a3863d0b8634825baca6916da349250cc7030e0228625b0cced16c234aa5b4cb69194523064608cba96e7338c686843919e12dc60758cb096db14e429884b915b52da6646843919212d8621c8d0496bb339c21c8cf896b303ac0e64b5790b21f0c1a24abd895212bc62e4a398e021bf40258b710ae228e241ec83d18492a2e5458a890dfe0184545868915792cde38186ff00962dac3448ade95ef1c0c37f804b0d0e2d2a511c71f18ae33b467387010a8614e429884bb077a12bc58385c114462bda516c60d1459204635585490d2643f44084adda17a418256dc6ff0dfa2cf459f8687166d216e37f86fd10b62a2456e868715b52d46420882494f31c0c37e8d211a020ecc2548a78968b461c6958d0518d612ac87247b9a0ca1ee2599c58b00c92cc629c853109761c0c37f8d15147e294450b4b2d98c22a96257838c94f341ac53c485b8dfe1bf45528ad88e1f1a54387885a961732ac6768b0b18ad2c560759098960f1c0c3808b0716d215d4519471380061c4c3b94aeb81d62c2a55cc305062608fc37f8d251936348465a8cf901d2085c21c806115721a2434390b895cf152400187131029)) (q (ReplayFast.packedGroup 6 0xe224dad0cb07f126ce841838890c70d741c7833690b31c24837834690af445c1c5484f87f21f8419548418c26072a41cc39707111e963d28528906f12ac1fe48318bea16f440048278c960ff436584990d4d208e0739074816f126405b481b81b2456a404c3db136506a606d81a88efb03643be47fd81b2441a3efc47d13691dd637b87748ec71be43b147b584ce44c233bc6f90ced19d637c86748db31bd436c46db8dea1b6a36bc6f50dad19ce37c86728d6f1bdc35b40f381ce03ca07bc0e701ed03d607380f481e3039c078405381ba014a027c0dd009d025606d80948123036c048409381b6024a35cc6f70d711af637b86bc8d6b1bdc35a46bb8dee1aea2fac6fb0be91e963da87a48f071ed43c147598f6a1d623d3c8090fbd1d7e404875e80071e9c00147958f4e1e523a7c7a70e9d1cae3d3872a8e9b1ff43a6473d8ffa1cf2394c7fd0e511f6e41887da8f1720c43c547f9909e1fe23f8c84f0fe11e76427879c8f47218c3d14819904e20e240ac8411045202e42c881a8e4f2164393480590ae20da401c8571031152640a85488a53202c2944801900a14a23ffc8030a511ec640085288f5f1ffc29442fb8f620bea38bc7af05f5000e38b80028e131c24001405181ba01420e5c0eb039504460748110821b03a4086410f81d2043a063c0d7018d2136280884c92bf1bf44af47f78dfe1fda521c7012291242637f8908932f03944cb481781ca205a3aec0dd0eb928fe37d91ae946303848be4a2781be45ea512c3e722d9288e37f91289417099c89a405781ca015a02ac0e500a9016607280588177038405d40cf81be033a303c7030c0d181638186048c071c0c30146018e0618024bac6fb20b91b2637f86c88d071c0434146f18dfa1bc2340c7010d0119fe380867e8cfb1c0433e467b8e0219ea066c0df0199034606f80d08ddf1bf437746ed8dfa1bb2363c6ff0d8d1b1637f86c48d871bfc361493f9576018248bc2b722ad21be2b28a0a8f5b0bec3d68779909e1de242dc6a90d491ece17d852922c21eca3d4c7a905f520ae17d87b50f65209607490ac822710e408943c78a92419c41243c1878e14bc1e0480f876641ca3e1c39321151e1621384048edf21bc3c243c58dfe1bf434f41cd81d2028203fc0eb041e0732030cc0900c225d450187010dfa150c298807f0cc619841078433078a161c2c083bd0ede298c1d983490f8621643c787d3101e20ac6898cb101d60e3454481cc9057216c4158cb3071a17bc57b476f8e0614e42988b81193632546538c970bde0ecc57b84bb16810f1603f87010dfa280c330843312ea1bfc1e2869f0932306c209c3b321090f16609807f0826280c53187010dfa198421985310a8625d41e283b306921f0c42c880f0ede216e4158cba8edf0d243e18859101e1dbc415c0eb0a911dbe1a487c310b21f4c407838d15ee17bc659891715861522209c07f00c22e045fd43d981d642e218cc3b3022712a4871407f80fe01844ba8a030dfe1bf42a1853f0a620ef44158a6302261dbc1d9893f0b0e154434f86a1093209cc42d83d908da0ffc209808106320c348be80688827280c8cf43d98826083c2028bb107b22c5465843d988261c0c3808a1907b204545348a730c7a2c0249fccbb01d6421c1c68499158a102242dccb901d6423a3b7c07f0a8625d429883bd00c220ac53183b30ede1bf42c386ff0a722cf23b7c53f0a62119438187011a56344c5b08413167629a459c8571022a2892089c06100fe20ac2a189750a620ef429f883d1a561dbc8c3811303b208c42368c43150a110453b811515991dbe03f876f107b161c5d4482b92ea1bfc37e8c9b194e0ecc2c38ba9190a03ac385c69f0932423a209cb9f0e021bf455743d98e021bf40258b4f0ade2bfa03fc4130d0a25d42a185390a620ef403f83b3097627ba03fc93f00c201fc209854312ea14c41de870b0d0a14fc29c83d88e171c0437e85430a7e325465186cd0766012c5a7866d0ade327c57f879706ed104e2098975196a03ac69086850e021bf429c8531061a0c1425d829118ca28fc13e8ae515aa2b82209c07f12ea018464d86850a7e14e429883d982260764118846d1079044e501853f0a7214c425d840908da08c48cf407f822601fc537411380fe14fc298846512ea32d46908b7901d633e434287010dfa14e429884b510b612a41398b5b144e2d7a03fca6300fe14fc298846512ea0c642a183bd0226290c11891770119044e29c85310d0a12d41d98ada80ff14fc298846500c20c5c1898c9519462da4366807f146219b40a49091193d01fe34287010dfe1bf429c853116c62d9434384b916b5018620983d900c2280c0748413038e1c0437e8663041e198421989751a4a1c2c08940618826042c4ba8313060a01fc11f81c71a5623040308d250e061c042a18531077a433c8c38afa80ff20ac209807f0a9a2ea44ba80e9230e2b1403f854d175214c429c883d89761022415c41300fe15345d4876f92ea2d12089c0e90f861dbc1a4897102251c3e366870e8f8f003c19444138d0a03a450187010dfa104c3e38663041e2c2c380807f14061bf420987c70cc61984085853f0a6208d4233883d1056075a41ec53f00fe1c0437e8a0308261f1c33085310cc608d4233897519c61a142a6810b01d214e418b831304e612ec62b8407095e) (ReplayFast.packedGroup 6 0x1c7419387efa0fe039c406471d872a2f521e2c0b714061c0437e871d00c216041d580d311820f1457487ef224e1984331843320b61c6c6418d0519b62f940078411072a0c9c3f083f88fdf2ba42c0871d11820f141d58a030a8614e43f783a30aaa15423f7c0b714061c0437e87ef1a52198c82d871a9183018406990e6916b43340e5471d8e3a15fc50483f50e4314e429884b707891c7645a871d0afa230469487210edb059405b817f075621bc6418ca717ca04ac53b876d021d230638e88b51a5602dc0bf866d075621bc6418ca7025615ec08787cda1d2207a38ec8b51a561c74694866d14120fd450185430a7e14c403083ab1182320c07390f1101615ec092812b194e04841e1823108d20d6a38ec8b507561c74641816517ca002c41181db0f99282645a8bdd1a0a28245b78d28941322d45ee8d2b0cda280c2c085510aaa2a2466d87010a8614e45f283a315e523061d58c831a5619b43058701062e0c4c1868305197608340f28a9b194e23040a4823f0256282254dc7010e062a7437e8aa10a8614c44378d250786170454d4bdd8dfa1bfc2bf869f0932280c8839093107a0e3c561908a96df154c84e4b378aa61542589c20f1613076c0ea4aed824a317250ac57d0aa11c6e50a871a916b22d4544c0b70b020554576471b8e362a2451c4aed8e061bfc2a185390b7216d419783a295d3057405b4a158e061c0437f8b0915121a1c5748aed0ae22852584c6ff166e2c242b88a370d12283a584c7010dfe2dbc3448ae0916b449c5ee87010dfa2c2466b83ab0cda22d458990f10d9a202c667857b10de42346444b0997ba1a1438086fd0a7214c45f0866d162612ec5844be1875631fc073800f0a921dac193839517c1449e2aa913097bb44d489380e720da20343ea907f22722f74668855522fe0e3c1c54bdd801e2f741935139895e319a89ac5532263280c894c5810aa1449e1d58c7ca203039c0078b04a15b19b43224bd997b21b345f05093816e1c0c37f86fd0b7227be0a986a08d2b217434a475b8a7e14e41ff8430816f01848498a030e061bfc2a185390a6216041d585510aaa0e8c2dc8165016e2f646678c7b001a0e5488080f30ed21dac193835d215902de38186ff0b02280c2a885550a8614e41d185b90756424c37e8531062e0c4c186830502ae02ec350875b078602dc4f78c8117ca336c07383951059441e2ab8550a203424c64d8d08a1eb1c643d850f3871e102c5324c23984615ea872c4a907f9438e2548812a1af1c0437e866d0d9a191c47190cf908642ba861c0e9105942de074906ca16b280c859c5430a6242b61e18356918323046534a5999e210446854971842a2c520f8c00f01e502de3818971016e29640f850a99a261b3468647658eca419408850a7901615ea84fc71302212d5e1c48b570fa5426e09e811ea1331d0c04a47358e6a0bea64dca030256049408f8c9a974f00341af8327157f2afc1a24b95a1322e9c0958b94a13304a40988c94a127280c38186fd0afa178a842c5430a6221bc1e14bdd97ba0e3c1ca8cd10aaa45fa840c05900ae06ec018507d81760acc035507989c20ab405d507789aa12ea83ac2e101a141ce2f78b6b0b2d30166018c050a8d28a65148344a0e319b42bb506b8cd61922833c3b30711418e16d8240986730cc618831aa0c31ae482ec71922c935e61c9832b071634062058499080d33b6107812099d7085c0884ce984360442673c43319cb102c202440188161002671c21916b1337e1d69180997f0ac40d6831a9973158c1ab4bd38d4e1a8426c8b7697a32f4c5e8831a996b160c0ca9126996319b42bd4cab8c561a92651c21720bd32463368616991b0fa48b54c71872e0e4c701428583ee0a12632c1b90c0931760ed810696cb085c088812516c9315e421877096cb2d940834c53812e01aa621c5ed0af130fe21c8346987b0f8c1ab4c2fa2961b6a616c7d5071530ae133814e8407080c5564c2787f2308e1ae843306b1303e0048d789813152c1ab4bff893210242198b4297db102c2034bc787260caa531c70d23161f545314bb9880e10142238b6c97630ee45a24ba98d4a1a8416f895e973f1a9c34f82af0d912de626f8b77856a1b225b9c2650cfd091e2038405066a12cc5b94243848e0bfc1214b75825e0442211c423080d298e1ae8a6296e7121c2364b6d896212cc2a34b6b904220325b4c42508092d960ed905e86670d741994b63a22e0fea5b0d0ef068d2d7e365864a96bb160c21f4b5b8bde15e25a7d081064d2d261b78338968f09743d94b4586d60d5a5a1c3b306912cfe1d98342967b001c8754b3b8ebe0bea4dac9b5108920be417834696730e3c596c40b06752c2e1c9882c956317a45584b01812e00c257fc00f000e35fa57dc1e520bd2bde1ae840b06712bd6324857502212b961af834695bb0d8c1a34adb841e04940904ad5827a0402569c66d0c312b464da8548959b0d1c562d0df07f12b063c9905e850b0a140eb4abb84c2090255cc49700d52ace1028108831b15940c68139023d2ac61c991b2955f0d741a34a8d87c62a32531ca6306ad2a360de916a951704c400380f2950b12ac1ab8359075a10cc1c68a83a22e20da540c3f92112417a53cc35d075a0d5a53bc00b01e529ce8788a6f907e1922535c09700d129a6403887694cb157419d4a63875a)))) (q (q (q (ReplayFast.packedGroup 6 0x12d450186fd0e0219840258543016e0e84381875b0d0e15d666d8a131906003c5948a1d10a215d4193475b8e062d041a58b068e431c840258559066201840d0855f0eb631f407388b71a521c2e37e86ff0a9a1c2a45bca030e021bf436686870d12349c330866301a610cc1078cfd21722c323adc1a10c260cc43558c250dfa1bfc2a6869f093220f4561908e8e43156419886130342157c2a686ff0dfa17bc2c58c771a16039c3558d130d3e126436ad08707090cc6309855f066217bc60943318eb61b542ac83ad00c20684381870117ea304c60f8a8906620dbc3908b8c8eb71b542af83ad00c2184c0d08a030e061bfc01085c1147a0d5c197836f16560e5c6098bc102622e2236ac55f016e1c0c37f85430a720e843ad80650daa1704595475b8a8614e4309853f0a621d6a36ac55f0c26150c29c80b707421b540d083ad00c2280c1ab835d17ea150c29c80b707421c0c29f853110a23014445c00f064d214645d85e88eb70e4c6024721826228b451d46d58b822cca309c61300c10f1e1e38a7a8c2702dc0d08c7901ce1b5468c87211a3a42bc83687910c251c8605b855f034231e436a8d190a7214c434286cd0e421d6c42884b51472341a428c0b718f21b5468c80e70eb61c3c13986cd080a21440ec81d7041e18b468b90d71a0d214605b8a03140e214484291808eb702dc3ad4721816e068463c80e70abe1b54390875b895e318a390c0b71a3242bc42186cd0866192c10790c50e1e09cc1fe8cf508b2076450346d581ce02dc50187010dfa1984069843319ea1b548718d1c8e3b104419446d58a9a1c82309c7d5016e153450186ff0dfa14e4298869f0d421264139883d196612dc6718c3719be0e321ded0cf0e390ebe857879120bd068605b855f0aba156c0d08ccb1a2e341c1de83af0c261b54205841119ea034c2028d190866116461b875b215e29cc4218cb315f207ec543475b816e1c0437e88b68dab157c2ae855b034202dc68383bd075e184c38086fd0a7e14e436a843101a63464445875b101a22de5b788e30d9a34723add07f0eb5222e2ae81a115420ef23adc0b70aba332c2b983248dab15742ad81a1016e341c1de83af0c26332c2a18539225e1c042b98b1c8c2702dc68b8ccb14061c0437e853f0a7215c43368d190cc2034c219843119ea10444458ad0875f068405b855d1996150c29c912f0ab6345c68383af0ae70e545eb43bd816e341c2a1853f0a620ef41bb8a7114310ebe3818701117a2ca450e88bb0c1a15d430941a18a8614e4897855b0aba157c2a687030e021bfc37e81a11a16331c1c9806500c20ebc68686cd1a261a7c27c8b2b165227bc31e875b164113e637e86ff0a9a1a7c24c85c1070a1f54836883d16e10ebe50186fd0e02198421985430a7244bc2ae8cc70ab614fc069843119e2296445b8ad0834306841898317060a0e4c2ae830d072e2f220d0c5ef0096150c29c912f0ab6157450187030e021bf4379853f117a2ca450e88bb04b615d457883770ae62e0c50f8b1b08f6132c0d08d270ce619844299059162e13e41d788068343096c36686d520e60a940d09060943f334420586138bd20c922b9c70311761c04594853f0a7219b44f7860d08622034069907f064a335a2afc54d016e1bfc37e85430a723454684855f1a42184c2ae855b225e333c68f8393117a1aac2b98d2493df1c0c3808b290c1a2c6a45ec7030e021bfc5958a210ae22cba309cc7b0abe34843098d2501ce1c0450186fd0cc210cc03090e315d1184e37e854d0dfe15ce460869e8abf02dc5288d09016e34542af855d18f6039c83687d50ab2347c33687010dfe15cc19786131a4a1aac5208b108c27153437f86fd0d3e12641c545739a12157c2ac8d1f0cda157463d80b71a2a153438187010dfe1bf45978a1f16521aac4f78c9a8abf342405b8d150e061c0437f85430a72333c1d083930abe156c68f866d117a2cbc50f8b29101a16342b9907f14aa0c9407f8613152d157e05b8d15199e0e4c2a185390742342438187010dfe31ec2af80e7001e2034855907f178e0c9c2058a410c66076c41180f50b1a15d459449ef8b1a34944f78a54972b42ac07b4b0d94061bf43808661086632dc5c08b0d193d16665c085988fcb2c3464a459994061bf4380866108660ff43f290c5102a16643808a030dfa198c107866108661aac34483d9196e156c56190ae96df02dc075883d1965204e21e881296d727744e680771251279e34389e695e710a42024ae99a42034c67c4aa186ba42d2539c21914e52a76189830501a611641204a9b8c761b62547c13d0061284e1c98cda9423280c89b4a0d8e3e347a3f3c43307f91f4e1ae806114061c7c859476da16a018238fca0322251c763668644878b292c64b43ab96d6166205bc06115360eb41d58a8f10de02dc1c78a9d218631ba05bc3c50e3a0eac18b8313151e21bc0a48a4106ba1c7c2be80b70e061c0437f85b92126054c3b68a0d0d1215cc2b78a128e3b018454d83ad075631dc07387d30e3a20b23e9c06115362a3c4378c9507560c5c189814918ee0eb405b817f0aaa1f9c1c78a1107121f4c832810f005e2e5238ec71d198d2a76073882c951f150c03090d5153529061ae87010dfe2a3c2b9856f14812a6e1e2835d1513280c1ab4a09827a04121e2d127078a0eac63b8cc7001e) (ReplayFast.packedGroup 6 0x1a0a324c09f06ea00b2309c4d709ba101a010c021197d17c60108bb88b3300845b645758042212a2b9c0210e0d157e01087b48a8f00848b945438042151a18dc021063514fe19889fc8a7302944ca45318ed620ea25ac79503950f1600783290f7a03d21d0c13d02410d9e0928106862f104442743138fde0caa186d0f110162d6a182c95500e6248a0e3c94900ea247a0d0c99b13d6028c5654021878a008461240d39286270405389bc816f0ffc25b40658a4e1d52030c80b107e15ec56d8648809703a43db4021816e305c03081a101a60c3405b804b0fa60fd450187030e021bfc2a18539038e00845538d27063a0e4c31785510742102c2c2832515d21dac2f788bb0a9100861868065062e0082032c5ef1339008601081c7034202dc02587d30e021bfc2a185391a3e1e5c31783a1199e102c1c9832500ca1eec3438c2c8043071c03081a101a60c3438086ff06260c1401086cd06ce238431e863f11a222ac22c824510de306a1b3c0610096280c878906506ce0e3c1c984b52226333a25ac04b0f2e1e6468f8bad10de24fc64f817f025e043a1b3c5490ed6012c1b3879714190d9e01080b700961f4c03087010dfe150c29c83a1165e18f431f871f16462aac68f8ccf153a222c8488c7a838f1aac01080610342034c18687030dfe0c5c0e385ef11ba41b440a8593072e2f620e3c06103420c341fa86850e021bfc29c853115d219b447090af1032185420581c6862f012c38f430d80c20684069804b016e280c6838d0d061a342c35580210d9a444c684430d80c206840698d0d016e341c0258a030a8614e43cb83a1198e15441c9858500ca1b3468441a18a721a1429884b5016e1bf42a183a7157a0c3418b83671a2a068407480eb11b6325c65986cd170234620d0c0b70a8614e41d3804b2116431c59681a086cf02dc50187030dfa21bc2c28c970bc203a48764317816e150c29c83a70e061bfc1b381a1062e431c46c858b11a90c5e0258b2c861b02dc18b8313061a0c1467a8bd1072e0d9a050c0e90882086c050449f842a417a23fc35d06890f160258a10870b118c11f433195c6028c4d841c78976101a025c331038e012c4378bfa866302dc2a18539074e14c425d83850662318c68e84af06cf22e48454331870a14e429884bb016e150c1d38367078a0cc423f43c5870a127a198c0b70a8614e41d3838500ca1bf42a68a030e06012c2f083ad0dfe1a1c1984367878a156c2ae83850a7214c425d80b70a860e9c2a687030dfa280c02585e301f6054c24f871b06cd127e025886f0dfa153450187030bc20eb48618ca6878b0e1429c853109760c3405d80b70a860e9c18b8313060a05f41e2847f093e32046358be502ce259c06880a5137d127e05b830d062e05f403286ff095e1a1c6258a5702ce2ef223fc7030dfe285a1e2c0b7061a0c5c0be83850a7214c425d80bb0a860e9c5eb8c631a3a12bc529899b0072016448643858dfa15345018703009617841d680b70d3a06841c6855d070a0e5c63c8d070a9a1c0c37e8a030096178c0bf80b710de325c0958a4a870b0c141868313062e44f40739086866322fc41641a1862e0c4c1868305078a0e5c5e483930789012e05b849f0eda0684025847f01f614fc2a1855d07022cc429c8531097604f407e855b024a0e141988367816e1bfc6838d0b198e31843558393095e2c9a198c0b70e060cc468b8cd118ce17bc1c984af16490cc61b383c50bde0e4c19843c5816e15cc6654367816e01941b385ef0b860f121c2c0b71a52293c68e83851a25127e025876d08fe14fc2a1855d070204f41bb854d14061bfc37e85390a621a7c350883d118209cc8c484b720f632144878b1488ff02dc23f849f107a291224fc0611406127c2a1853100960c5c189814908fe0f0c1ad854d016e1bfc37e8a9d024605743508a44893f1db4189804b062e05440148149093e2e040308a030a8614fc2988305078603441ad846909f308c4042449f8eda0c4c025831702a2018423f80290292153450187010dfe1bf42a1853f0a7214c41868305078612dc068835b0d3e0a440b181150cc60214234447f861a0c5c05b817c870b17bc1b3c7030e021bfc5958b290c1e2a52198c7030dfe0c5c189830d060a336c5e486ab072e2caa062c4ab07f5012e30985750096157c2f7839717a9012e02583310dfe150c29880c50b32068605b85430a720cbc1d040c580960cc438086ff0a8614c406283c31699031602583310dfe150c29880c507862bf2062c55f0c2615d42f781a118ee039c5bf804b004217c41988061067a1bcc23f8367018a41b427c87d51a260e14369849f10010d9e05b86ff0a8614e42988367063a0e842ccc3c3163115d602583310e061bfc2a1853107862d2a025c5430a7202dc39083a10c26157c02585ef0b1601942ba84f9215115d62af8613009617bc2c6858b0a8614e405b872107420194030854d14061c0437f86fd0cc2034c460843319e21a7c68986870b321f92025c04b0dfa1bfc2a6869f0932150c29c80b70e420e841988613034215d41c98c7301ce1c2a2bac70311761b52025c04b0a8614e405b872107420cc403086130342157c38187010eb642a42ba86cd0d0e31fc54880e70da91d6e02585430a7202dc1d087030a62034c25a875b198e344c1c9868716491d6e29c853101a6)) (q (ReplayFast.packedGroup 6 0x2e841b18cee963b0d74016486181be038c43043ab8d560eaa58dc0910e862c7a58cc2a70d712c5e2a085330ad215ac2364b11881601ba586c36506be2e72583c14100662bf6131812095e3099c12f8120903b0d943368329103a15ea05bc4d509fe02da574c4ad07f9265e015803107de265a475c8fd00e623aa56dc0310056121c1f785428e6706ac1ee85f688df097424180930e660142235c46f0a5a11aa561c48708c92af616680c6955709840d78115029d144612e8672819f14440674aa7954e0764550d11905ae034422a8aa0954f0b7404180d115431414204448d891a12141ac4a9d8ad612f425d850108a20d6a54bc6690cc611343414a958a5614dc1e1417b82f605e418d47e18fc20ca2548c2b50fed20763b5881c83df45340f74573869615cc19b84dd0f552a3e45d8c3d0c0d28ee3048c3d22d519be0d9883b11761f92319c66f0c65243e2b4855091c7081418d48dd891219ea468c2370245229e21d83f89123159409e8a09213606340838195004207060e0826904c6057e448810682b3056447180eb02be05d474f415f82be238c082815911c6155c45341c18056205c5474159947605640c488ab031e238c0af81910b12180c0e0831b02aa2342463c6c30d9214ac26c86f10d4d1646892831a838305cc2c481050202157415a83a51129057e51d8159031e062447188ab027604542c8831a82b328ec0af856511c605642a7816302ea05bc301856b0382229a44cc2e50a2203420afca3b11c6057c44c811f01f6154244cc15b02bd0ea626c86c683830f040758ea11d3a2a242f788c682bf238c51d815901d6058c2a685810b0e16140828109024604e4301815f1d3e22541d4873f075a0704377889883830eb416f889882bf238c15a89350d85056651d88e3038215340ac81050272238c0e0854d02b228ec0af88dd148a0aa42c285811156180c18d82d305b2448c1e0889891bb07040ac854d0212238a0e0ca3b11c622ac0e08189031e054c468831b0b220aa408a810091a3238c51d813b115f080408041c191c628ec4688a3b11c6055c0e082ad027204f402a42ad915e047a0e0c1571476238c45580eb0382155c082810902720aa418d82d3051a0b6489181230aca15a41e08ea71d423a94544890e8383055c51d88e31156070415688dd0636180c16c876d8aca1db246ec139140622be2a58104855b238c07582a9055a0abc14381090ab63a8c6da8e9f10fe3a9a0e0c1571476238c45580eb11ba0b4c0e0831b115e3a7a0e0c1390381237651d88e311561644891811b024604e42b2831b07820b6444cc0eb1d3a3a7c750889911b92a360c7831a95133a841d98e98950f05d42ab85b691bf0d7c193485188222142450c6890d1a236244fc8a11133226444f85c7118d22662e185c11131232e281869b0dd9228646588df0b8a228253dc493091e1eaa538c50d05be1bb2532c5e114b317ac52bc1b322d515ce2b985070f5612142a1457589fe15d252ac395064d294e0ba85570b7529462859074949f43d435c4a458212099c0824a41840205140834a3d890a11b2510c6ab0d21164647181730b222aca45dc3ed0c0d1dfe09e8a268e03124c341459191c615742ab854b061203ac0b98a3b0f6a048c09088a30c0603f40ae83a500aa3a7c51082930efe1c042c888ba90ff1aac44b8887007221fa51dc0eb01d23a0a51cc7c110062d6a516c4dd0a85289e08282b1020d2326231808a8f9b155c2c081730612042415a87cc915f05cc0b182a9055e042444a855d0749229e0758e9e9147282409e88918a9604822c8c8e301d6164463882b5227d0ea644a873f075221ee1ef83c287532244463858d11910e961d4853707491dfe0758c71111d1c0637d80e70b1e0694441887b114e22bc45180d900721dfc3804a218576225427283a8912b164445d888f0b1a22fa2c8c5910b1e162c44b45918b22225246ec5ef11bd16462c888dc943f198c33484890d05287628686ee94330d841934a1784da0212509c14102351fbe33687ef0af5259e25489669423114c2044a0d8a02141c2044a07880a41dc2044a03831227be0de811e8f5b039c074801b04b21eb409949c18b0a15942f549bf87c60efa4dec3f1037e01624cec65d12bd15d6243857492cf0e344a1d11707f924fe1328b370d05248e2b5835a81070b74041850b019d247e2c386a6921f1b34465490d8ad219a2471c0e701d639ba470c5850322159447087b505ba0342470c50f0a2217aa155c1b505560c6a468c13b224a152c08f48c186960efa45ec0e501c622f227cc0df01c613e245ec13d005522ae45580e717e122de07080e322392146428832a91570384071806703f603ac5fe46d58ace1b52445c03910f521be49a843090a31f841fd484b81c2038c034483d856a169c3fb8a6489c716d42db82b509c61b1241dc3e30baa06cc30347efa1de20723f2c56b06ad1f4e2a7854b0f9b16ec3dec5b50f6f0fa430347b58322159409147978ac21b7c330476d8bc617ac546811e8eb7419483783470c820442390c0e9042a427a38fc2650d051c6e32b8b728e17122434045238a3214842918689058a4182383c45b08091c0e13786828e030afc12591648dff45640b6425784ae183c33946fd8a120b7c32e86ec8de704bc2bd87cd02211b56231835a8da7142c513469d892e) (ReplayFast.packedGroup 6 0xa6406a80e10a8a14ec17d87570172068417791a913e50bbe07080e316210616070830b0a76038c17789b10d9206142eac61f0c3a01ba13ac01b034e1cd20c2c53b0616038417789b10d8e1b2406f8957058624bc2a28315135e45ac4d685d50d2e061414b829504ea25a44bc867512c615c465781fd02f919d61858315234d061607080e511e60f740d5848304ba1be4305853301aa0c0c41587a905f621543b787370cee14442b785710c7626644b186f10cea16fc06f80e112ae035459d818512fe18344b7467581c2039447980df12ae15042a284fb09ee26844d48051069600441bf460d86220c542ee811521f605222eac0e105de26c429d830b08f7247c36342ef81be03844ab82c3125e0a6c17789af0d520974241847b0d461bdc07080e511e614cc06a8545062a0c0c8b589ad03560f7441582fb10aa28142ea8675220618ec2df86f08bab21ac07083150a8a45ac4d6804d01be14ec2b789990baa1adc35d860d099e269c8d481a08bab038418a854522d626b42b7899901ca23cc1ee848304ba1bdc06f895701aa162c0d085d50a521ac606080908bab03842a2853b099646a44d3447b8dee038407288f301be255c026853301aa151418a83031a3611ec376871509fa17548b589ad035617bc61745d581be03844ab84fd0dee039447980d50baa26b40d583dd10561ecc42a86b30ced175606f80e112ae13f437b80e511e603542a283150c0a16fc36d887310ee21e48ae882b0cee0674359896f100e17541e889a088f718ec0268d1b0dee038407288f30a82037c06a85450a760c548b58d11135a17bc0d5856f0ae2162c2c6882b1332258c0d0896910f2215436b867308f6095c38a860b134e25e4505832d0862188e0ec865d08110bbe14d86f70d52037c070895705860394479892f009a150418880d50a8a0c5417786a30e2a346c8b586810d0634444d6863b0c1617bc0d586d710e221e438c882b0d7209542658979094f18944d3444381ca038c01642ef8d5214cc18182ef0de21bb42c186a485df1aa406f80e112ae24bc02680e30ca2193c4bf808900e63104110c5870d49074e3d4879b0441013629980df01c20c2c29d830301c61a143638a690dda1bbc2b082ef0ca2193c044804d088609f449784a701460cc44d4897f00f2074a253c0df01c6022429d830b0d0a1b1c4fe89d113ea01dc0e9cc3518521aac0e985850c4630ea221c0df01c614ec18586850d8e039406a80e10a8a0c544ef890b15c6263c49b8ad915461bdc26982a708ee13dc12782c922d62b7c0d583dd0f650136342853306061bb431d86ef0a760c2c36380df01aa038c25084ad094e1abc49085390dee0134052892916d6277423b87ff0ff2110a026c6f701be038c04480e501aa03844a588f112f62634039824f059211dc2218c350ff643e435887490f521ebc02680928d5f037c07086ae85df29a429d830b0d0a1b1c06f80e117ae0bbc357c0a9014e1a2c4ae42ef8d0a14cc18186ed0c761bbc07280e113260bbc3578929014a23c41ee83d1132217444c446af9242120c12e853b06161a1436385390dee129c25080e501aa03842a28315100e214c8b586730d5e1ecc5ec80a511e206ac4c84bd981ca037c47b81ab13c10bbe29d830b0d0a1b1c29c89210a660c0c37785bf0dda18ec5ec82ee9327037c07089e3014a264a29cc0df01c214e25ecc0e501c224a405282cd11e225b41ee85d3132124a607280df11ee0f741e889e10ba22762490c0df01c2038c49080a512510bbe17682eb05de129c25080df01aa03842a283150906201c429883322d619cc35585f513c202944c84bd78d0a14cc1818a690dde16fc376863b0a760c2c36380e501be03542a2831501c645ac5ee8bd913be242c571893715c22b7c37b82a704ba120c0d583dd17ae1d2441580bf01212f6607280df01aa09e413d892f014627ec4fe88ff17b227e25eec0e501aa0384071898f136226bc4798925135a09e413d8bd98dee097424181ab07ba20ac5ebc855106a19cc35585f4979326bc05189fa977b028c26989fc925f037c07080e3125e028c4924a698a760c2c34286c701ca037c0708545062a1c545d68b8d12162ef453481ab17a929a6070898f0a760c2c34286c715c6134c15380df13be13f416886f501aa151418a8a69105621e4884863b17922f568b58ade97930354071893701ca242c2a0831107ba1ecc241868115c129a606f89df09fa0b44071893701ca242c37a854106220354127825d04aa2a8c5708a9317822b7c1ee868116de18ec32b8ad722122b642398a689783151418a916a977b14ec18586850d8e037c0708715175a2e342998545062a16fc3028adf0b820f0c5674bb980a2149c38b4b3b80e6093c59d80c6975b037c070868d0d1214fa5c6c0df01c21a1c29cc53913c9188e31185509713097c12249b387660ce419d835d071e26cc59f4b8385c617740cb85690de12e0614181d696ff036406e80d711da00944a64b7189fe119a417c35f105d11ee23d860d0ce52dbe13586250d052db60748002969b0d641f0835a969715fc3534b418afe1afc3524b338b9e0f8c3034b318aba4252597c36f06b128660048a189657102c03645c9a0da2d442e44b2982ce29da1c2c31101be0c0c0718085070a021a593c6df23092c9613981ca964715940c885e49643))) (q (q (ReplayFast.packedGroup 6 0x39447b80e11296151429d803b2352275a2ecc0df01ca23dc2a283150a230f7423d4185826e037c070810d1296131c06a88070f6214a4434910522a61d240c2447ba2d627820c2c13701be0384086894b098e24840268541062206143058682830b037c07288f701c2252c455830b0a762c644f286c90c3a187c4ed89c904aa0a7c3598734821b061429d830b08f604340708137014a2f044c88185009a1a8c0c3cd1b1a4617bc688410d81ca038409b80a511e22f044c883dd01be061438a86f5021a13c4490804d0a820c4406a830b0a7616fc36d887707aa1b1c29c84c5100e120c4c981870d050f562c186a6830f182c438871910ee035407084c50d72201c150847d12ee18944c5418581c204dc0528545062a06148b58990830b04340708137014a248402685410622037c07181850a22061c4c9865104ea25ec044807318821b7c34041878b7e039407080a511e225b41ee81ab0df613c449088ab01aa120c2ec88070f5e14a43c6883307aa1ce40c385f7157a01442b880730222004c38945d981c2150418585450a761314260849d132a262c36386c90d2e19d42b18c11181a15bc21283771309144609b80a501c206144b684f1124214cc185853b06061bc437785d90c76264c24185df098a265436486970c1619d428886590cb621244c6897b07aa01e455e4185821a04dc052853301c20c5418181850de21bbc31d85d91326177c26289950d2e2e0c33a45df826e2484241825d01ca038405288f107ba1bec27880d5061614ec40388530ce6182c36482208bb30c0c07080a512420c4406f830b062a038c328827512f602240398c35187217bc619418581ca038405288f107ba1bec278892101aa16fc2ec85dd0bbe262433a81851326194413a897b131a01cc23b8670830b120c0c2467581c20c2c29d84c5098226544c5860d8c4e1b220c2c0e501c223c41ee81ab0df6150406a8545100e1ebc29488330fba1ce42fb83b700a215bc19e801106fe2612086c0e501c204dc05288f11242013445580df05da0b4405f82cd05921c544b6897b0dae19444c8899307ba11bc00d801321d625843b9860d022a04343fc8ca50bb21b7c42a4137826e151418a8bd501c604dc49b818515c2120c12e867501c2263c072890b01be277c18880d5062a06ac1ee867701860a7c15180b3152629344e986b18022006c8b18a0e8cef038c49b80e51216037c4ef80bf059a0b242378a6d15460cc6008801b1556283a061c0c307ba06ac3d982fb016a1cdc3ae40c38356030a0d4c1ab0906097415381a90187030c0608b1a83530a9c26983dd0356120c12e87b3017e06a20c2c675026e038c49b80e101ca242c06f89df009a1504358818504b2093c12a8a0f15462a4c5e0865115be1c541ee84fd0e06038c49b80e1131e037c4ef80d50c16189430f8ad70662133423e8a4e8ceb04dc2a283150df62f520c2c1370e8a1ac40c280e3126e03844c780e51216037c4ef804d0a820c4406a82fb22ca281438c8677141e006c3ef8ad70cea1a0a33bc1370e8a1ac40c280e5121601345e0867707ba2b7a3a2c0df13be038416882c90e2a194455146b181c204dc4c780df13be0c2c29d829f054e2a4c43983308cef038c49b80e1131e037c4ef854101aa0bec8b28a050e321c0c33a8ad7099a11f435887b28ceb182c30e833109a61ae20c2c0e5121606ac5e08ade826f013407280df01aa0384497818501460a6447f81370a2e148428c847d08ee120c4f989f513f605f413a871505de193c33a882a8c9f150406f825904aa26ec4e586250e050bbe2a0831101be21e443586d90c7619fc305861d0f4109d62a083110c9e1a020bec0df01c20afc16289d10ca21c5209bc0df030a028c07288ff053224bc06a80e105de26ec00d81a704b219dc38a89af13f21bec1ee8275057e274432889fb0ae2274c12c81a70036037c070830b062a00e4069809502fa1d14076877b026d09d612c8274935f039406f88ff01aa151418a86050ba21b5c4f689c707a20b045be8bb88cef24bc12c80e501be028c47f829901aa1bd4162827485df037c0c280a301ca23fc497804d01aa0384185853b0cee0bbc175824f04ba09544e889fb13962f044fc83dd0ca21c543fd863b0cae27d427a86d910ee201c5de88738c3e1b223fdc54106221a02328c5410622194434042ef830a028c06f804d01c20bbc16082bf058a271c4e887150dae27e430689fd0ff217643fd88558a660c0c35286ec8ff722ac36f8d1b0b16422a3fcc53306061fe2306c1150a660c44185853b062a0c0c36386c90d2e18340a486f10cb643ea3fcc2210ddd1b5e2a283150ba61812177c1850146039406f88ff05de19d60d5867485df0614051867701be0a64026854101aa20ac43582ef13961b5c4fd87030c16187c5de87a18d7227f236bc1850146037c17789cb125e039447f80d50cee0a6458f874305f61acc5e089f90eae1ea43d0882b0fea21ac455830b0a761b5c364860b0c5627cc266873485df03540c280a30cee0a6458f8743125e0bbc04a4735812a02e420c801323151b5e0c282990146013406f80e1177a27f43ba86b90c1e163430589cb01a6282c0e182808d67007404a467781be1bec33acbc113f10bbe06f81850146151418a82ef0df645ac4fc42ef830a037c051892f01ca23fc00e89e903b6) (ReplayFast.packedGroup 6 0x39448580df13be2fac026858901aa03840d1819d149a29b414f85ab0ba614fc565871509a61af41eb84fd21e90bc62a083110d062fac3a28251012202cc072890b01c624dc06f89df009a162406a80e10aa62d0439a87150dea0bc456f81ab018620ac28c847d10d62b5c35e861d15c50bc602685530d71094604880b301ca242c071893701be277c5f5804d0b12035407082f7049e097412a85ad0c1a2a4c328871509fa094430f86250a7e2b5c269847d0d7a1df443480390076201c52681a107ba16ac56f425181c624dc12e860d049e16b42a0871e8123038c49b85410c160244127825d0b5a1c7c306409181ca242c1288a4d034602cc071893717d6035404885210a32120c31c860d0eae1d1417d409181ca242c1288a4d0072068c071893717d6150406f80e10a8a202456380910a36134426689d303422b5c008912c8123039448580e3126e094452680390346182c05980df13be2fac2a080d50c7207243a9875700361d0c50780910e0602fc30686f905f5094630580b301ca242c071893701be277c5f5804d0a820c4414f853f0dee134c0d482f503562b7c34185ab0c1a2b2c24183d70076094440d875301821d0c04841a9853e14fc072890b009a06a456f85ab15960f5c01d82f10a4e013a178c0e51216013414f853f03522b7c2d58acb01661d5405c41a98dee039448580e3126e037c4ef8beb0a820c4406a81a90d06183214fc0b301ca242c02685a90b622b7c565803b09a20a7c3aa8250853f039448585270eb902ce5f5804d05e20bcc15180b3053e0a9c5268a9315c616a456f86b101ca242c1ee80e3126e15044e9847d09062b5c5b7860c8d63293454980e51216038c49b8311062a1ac23d8c6bd07ae43d22fcc1ab07ba17e23d0c0e101ca23cc4c78beb009a068c0d589690b521b5a39ac53306061bbc34586ec8cef169c5c645d597d61e840268b410c16162406f80e101c619dc38a85d501be03844a582d109e215041888539171a131439a86b48f4301345a0860b17d616242a0831101be038405380a90cee1c5434684ef058a1c4c4ae829b0d6e1cd642f886d0e671b6431d86808e27038c07085d483db037c0708beb009a2d0433b871512ae0b0c497860b01aa09e45d6827d0c3e25e412a9165229e07b236bc0df01c226b405189f88d731fec34bc545062a181c345c57d221d19de29983030dde1bb432686758afa2cda306cbeb0c1a2b8229fcbeb01be038429f4671a17604420cbc3150606065c0b1465982ea058a306c0df01c22f222d6cbeb01be038455189cd014a25ea030c66d00c1148e2bf85ad0aa11446219808689d7115c2044481835617d21eac1ab07ba20c212bc483168d061e0ec8551081208c458b41378d9a192a086c1d70fee101a032c06500a502860c8811e8113250c1c5407780ee1a2c34489fe80ef279c4ef404d97d6150418880e501be0354070830b0a76038c0268137021a02a4053891b11da2f044ac86fb07ba13ac03b85bf01121c541ea82c50d8e1b6c4ae887110da131414d87190f5e1ae4241860b0d06256a044c0770b7e13ac0708137021a02a407280df014e23b45e0895907ba1bec06a830b0a76144404480a10e6620cc40384c5098225744a986c70d921a5c31340a1826e043405480a70a2201dc27580e101ca037c4768bc112b20f740d586fb01c6246c026854106220354185853b062a028431d86df0d8e346c4ae84c5053616343d887ff100e034c38c915d0d72182c341895b04ba15c412b82fb1282251c15f80f91416252411981488143022407080df01c6246c2a0853306220c2c29d83030dda1a042c1895b04ba02840c384c5098225743068952830f144407080e501be23b41ee86fb01c6246c06a8185a1321ffa050c0e101ca037c47680e308f6246a044c0e101ca037c47683dd0356038c48d88ab0a820c442b185650ac21a044ad8c21180e30445fb856f0ae21d6c0508709002611ba03bc0df01c204dc08680a9014e2f044ac80e3123614cc1818185030e1bc432c865b011225544a48077187230d42f78c30830f06142a780e1026e043405480df014e2f044ac804d0d4e061a0c2c4eb01c204dc08680a901ca037c05388ed178225641ee81ab0df6038c48d804d0616151429d81850d922574262829b0a461c5435182c51a36162c4a7867108fa12044a991a9129919c606f80e301c2246c2a080d50f5e1ecc436824f04ba1b644a4895b0c762dca291c53b06161b243fc451181c2037c071891b08ee120c4aa827512b5061627580e1026e043405480e501be029c4768bc112b20f740d586fb01c6246c02680d50c1606144ae84c505361ae4434880708fa11dc241895312aa256c3128275128e1c5412a8522830b0c2c29d86c7030a18a489b41858a760c2c363891f01c214ec18586c701c61a5c313806e821b039406f8545062a043447b8511030911ee00988ab15cd061623d8137124206144c9848301be0384086894b098e0354275852904ba039447b88ab0bb2177e0098ae68bb31d2404a44eb894a04da0c2c47b01be043409b80e10bb2177c0c284eb09de277413a871488f7037c0868545062a1bec23d45df81be0434070894b026e24842a0831108fa11dc24089db13ba275413a871517822f642ef86810d062dbc32b861d1392273429c82a104aa0b2c3fe45df81be)) (q (ReplayFast.packedGroup 6 0x14e415384c7009a162435e886b01c2154c5a087350e2a1bd406a882b01820b2c2d640c18a820c4434086550b0224fa03bc04917d6150418880770baa1a0a059c46306b101de06f80e1132602a44ad404997d601342a0831101ca038403b898f11e603040d181ab12d21b5c2d280490c1a1a5c3404049809a01dc0608beb01c2263c07288f303561b5c02481a312d216942ce81a712c606744b782f501be255c071892506220c0c24180b3012601c4039807512fe26a408a82450cbe1542059c07701821e8429f80e101ca23cc0d18969009a2fac4c781ab0dae16ac4cd84cf07ae0bcc17c80df12ae162406a87410e861c643ff86bb09f602cc4d0404981c203944798049176905f62ef8092818306840be80e100ee263c5f580df12ae0b0c071892501ca23cc02688ab01aa0c2c29d80c10d0a09e436285530e6a1c5437a81ed0c1a097438b8527030f177c02840c181c6038403b892501ca23cc23d80c08187004c87588ab0a9103060d0817d01c201dc4c780df12ae0b0c07288f3009a150418880d500a21cdc06080c30c1a19fc0d487cf168225e45c2829505f5030e07080e500ee23cc0be80510e6e06844c780df12ae0b0c0718925009a1504299831101aa0c0c37c825d08de0bec038807300ea0a5c4bf89a912d2090412284690b4216bc0c340c181c2039403b88f302fa0144397886d0e6e263c06f89570586038c4928beb0c76030c306846f00e601d4060897f13521b6432e8714818706840708077131e037c4ab82c3009a03540d4825705f60a5c14a896912f216842d782510185095e0708077131e2fac02680df0df61bd45c286d70e2a15fc2d182518c9a15420d4c0e301c201dc492824f04aa25fc4bc8651018506860be80e100ee263c5f580df12ae0b0c07288f30a7e06a428a84cf099606844d3825104ae1c54351827b00a21cbc13a886d153509ee07180e1124a039447988ab003a004c4cc918b065a336213ac1a904a2038403b898f0a7e0a6c37b80df12ae0b0c0718925009a16242a0831101aa1cc439b871905f61adc12e860b0cfe183212bc0e100ee14fc0d484cb134e037c5f584cf034214544c7829b0dee05f44ab82c301c6249407288f301aa2cec4bf86510c1a097438b852700a20074512899884a314fc06f80e100ee263c5f5804d0a660c0c34286890d5a1c5437786ed0afa158459b8c1c8353038403b898f0a7e0a6c37b817d01be255c16180e3124a2fac06a81a90d121c5405989a109f62cec12b897f0ca21832059c6850a660c0c06f80e117d614fc03b898f0d121c54376863b0dde15842df804d0a820c4405985d7166e1a0c5ee41a981c201dc4c7829b0dee05f406f89570586038c4928beb009a16242a0831101aa1aec42f886910d621b4415824f04ba09544bf860d12f2194438a84fd0db2201c31d847d094e19fa0bec0e100ee263c06f89570586038c49280e511e62fac02685890a82035418a85250a360f5c1ee83d103421b5c4d085ab0b36169c29f896b01661aec435882b049e09744bf860d166624fa059cbeb0a66037c07083030d0a1a24048c7150ba21bba03bcbeb009a162406f8091125e028c03b81a901660bac13d817d0c1a120c128853f177a1dd44328743012a2fac04880a301be039447f892f00ee06a405982c1138e0afc13a89d084a32fac048892f014601dc0d480b301be038416287150582271c15f89d101ca23fc14c804d0b12094436b83dd0592034c2d885af13d600ec17888330e6e013a178c0e501be23fc1ee853306061204177c5bf0dde1bc432d913685930f7401c816d0f021cdc02982758022006c55589ba84a3151418a829e8353039406f8beb0122028c47f804d0df61bdc36b89fd0b4e27ac01d8b7a80ef039406f8beb0122028c47f804d0a66038418181a3033a06ac06989c70dae16742d480770173174c35286ee80ef039406f8beb0122028c47f81ab0dae013407081a301a616ac4f585a9177a14fc14c858900ee1dd44348757017102ce06f8beb0122028c14c892f01aa0384185853b0166145c28c847708fa120c4fa89f30c1a09d4327871510560bbc3428bad0c3a1b12059c0df17d60244051892f009a162407080b3049e097412a89d10c1a272c3288715018614fc5de8bad0eea217c43681a909ea27d432b87fa83531b6431d87fa81870134185853b0c3e02d65a586c481670354048829922ca02cc415886b0e2e16f429380e501be2fac05188ff009a162429980e1060602d40278515007200ec06981a10b6216ac29f86d70d76120434280770b7e1bba059c0e501be2fac04880a311fe0a64026858901c20f5c1ee81a10dae16ac06980390dfd02465f5804d01ca037c06a80e10a8a0c5407189df126e242c059825105e2183437c84830352154c5a087350e2a0b440618adf0c0e15f40488acf16661542048c0d517d6037c4ef80e51216038c49b82f10c1a1be424182510166038402681a90aa62d0439a871505a2030c56f84fd012216241e880b5034629342d4853f09a6201c43486bc816b1c5c3d98527016a013a0d4c0e3126e0bc430684830df2094405980e51216037c4ef8beb01aa06a456f81ab07ba030c05f82cd059211bc53683310b590a7e2e9860683530244072890b0a8a0c54303829f0352293401c8bda853f038c49b82f10c1a120c37c80910166) (ReplayFast.packedGroup 6 0xc0c04888350126034c14b81a3012a146c26284c3098225744a789530b4e25642fc85f50ade16fc4a686ef0de20cb4291856706ed0256435858901be035407085290d76016c4ae409381c2039406f88ed01aa024c29483d707ba253c2d589588127037c0708094812301dc5f580490076029c06f80e301c202a448d825d01ca23b437c804d01aa024c0698091012b1314261895d0b62253a048cbeb01c2037c024803b0152035403b86f9014e039447680e31236097404980d300a61c54241804d0b1214cc1888315060602444ae805b100216f42d085a90b5e25640d583d504ae1ecc2df8941052a1bc44a380f90aa215a40a44093852e068c415409180ee2fac024803b014e037c07180e10152246c12e848301ca23b437c804d0b12035414d86bb105621a40d581a3100e256406983d70b56253a029c07717d6012401d80a701be038c07080a91236097424180e511da1be4026858901aa1a3427782c500a62574262829b0d7621a4435880710560f5c1ee81a3129e25642d580d280a700ec162804909de1a3403b8beb014e037c07180e10152246c12e80e511da1be402685890a8203542a28053098613044a789530b4e16c44ac80d303560a5c2fc882b0ade21e44a686db0db20cb42e0863d06ee25441a5895480a701345f580490076029c054805b058a13bc34686cb00ee037c07180e11236097424180e511da1be4455831101aa0c2c18187af0a5221b43a486d90c7618fc31e894912aa02442ef809300e2014a048c0df01c6038448d80e511da22ac2a0853308d201c40be405b81c2039406f88ed07ae0f744a785a712b1014e1208b4b021900ee02480df17d601340298b4100b6029407288f7012200ec2578be2812301245f5805b014a037c070804d00a6154c5a087350e2a13bc07288f7098e01dc490825d09061be44eb80910392037c07288f701aa27841ee81848123037c072847b11ed016e0248beb01c222ac07288f11242030c06f80e117d60134029855316821cd438a8049129613c407288f10c1601dc490825d09061be42c480d500b602444c8809505e6068c4b285ab0b52261c3d88538812b038406a80e511e2037c4a584f101222644168827507ae068433b8986812306ac1ee827480b72fac026805316820124250849d088a340a029c0e100922fac05a80a51242024426184c1131602545f58049016a02940708053132201dc02d8920812b038404a898680b7039407088f107ba06ac02d409581ca038447885410a8a004400e912d1309024607280e100922fac05a80a511e2014c4c883dd035613c403b892109061be445580d50a521ce40c3405381ca03840248beb016a029447884f100ee248412e84830df201342c4853301be0354181827b0122258406085291002201c39c87490fb621a404a89650346014c4c385a703da14e44b586850d0e1ecc38a82cd0dde174c4b6409584f60384490825d0906162418883150b5214e43b1897701f20254008815080a7039407088f10a8215140d1803d00a60e6c008801d063a0e044c241ed84f6162407085ab0b4e25ac35d8538818301245f580b5014a038407288f100ee248412e86f9009a037c1eb83d1130e26242d589650182068c38a82d103da0682048c04d17d60124052827b01ca038447884f100ee248412e84830df214cc06f80d5060609e41eb83d1130e26242d38539053e1a143438090853f029407080e511e2035449084f104f609e41eb89870b4e14e42d5896b0036069c2c481a10d7602fc4328743012509ee07084c5098614e42d3898684f3006c0d382758a521ce402841a181ca0384478858901aa146c1eb89870b56169c4b58539105621ac35d40b580ee2fac024892104ba120c02680e501be038447b894b098e06844dc801b04ea02d41eb83dd13ae27840e4c5ab01a60a8c01c81c884eb037c0d089b901ca23dc03b804917d60134299830304ea0f5c1ee892913ae2784377859b0b4e1a9213ac92101be039447b801b01c2252c263825d09061be42c480d50bb220d429484ed13b2095c06089e084af15c451f41a181be039447b8beb009a03842a2831503422f640d1819d01a627142d589d707ae0a7c05a41a18092037c070894b098e039447b807717d6248412e86f9009a162406a81a10e2a07b405a83d707ba0f444eb89e113b216ac2d3883b01a614e44e282a30d760b3c82e40b597d6012406f80e10e2a07b4277894b098e01dc49084830df201342c480d5061614ec40388690eea02d429c41ed861614ec34286c51719068602480df01c2252c263807717d6248412e84830df201340d080df01ca23dc2a080d50a8a0c540f689e10c0e03042df892913b21ebc29487dd0e9217641db86b300220cf41bf89d483db1624299831101aa0c5418183dd07aa14a42df85d90de21bbc008857f029e05440d4c569220d06865f584a5009103062a283150ba2181a03bc04917d6150418880df00ee029405389e30d0601245f58077014a037c05389e3098e01342c480e10a8a0c54305855316821cd438987150a7213bc5c682a70d7a217c43680c105da2f6436d85bf0c0d0306305807717d6012405380a501be278c3898539054e131c02685890d7a217c43680e10aa62d0439a8715171a13bc2a0831101820bac39940c18c1601dc5f58049014e029406f89e30e26))))) (q (q (q (q (ReplayFast.packedGroup 6 0x214e1918ae6906720dc25588329093160459b483b89562d8c267483583b61ab431a4833886643b41ad47e18822431a3a0c4110fc21d0217dc3030a760c2c14882fa90630e546e7459789c60422079c59701e519ce55b86729057142437747dd84321f7240ec21504323f9240dc45708c63ca23aac7550cc1204600690ea901305cc5594801917a2002403c27d16b11c8e88480c70e4621e2389c00d0e2518c6257838a816b18d405a863090031dfc84d813d1412048408381ad05b62bc418d436786ce04423fdc0eb217e1fea3ffc00d1bf11ff634f82d90de1081e10381088ff708541788aed02211fe631b862f04d61c2a3fbc0e915cd1f7e38586348fbb3c1410a8f588fb71aa43d747b1a0d618d23d7c1db0c6d1eb628783c28a4708a429147a1801a37ca1b2c00906ca462a3c1c13116b51896312832a8a5306240c785288f03088c18d477d8ee604423bac6290d411da625587c28ecf10f410c89b515f11d8e865884485df19b421e82ee8eaf1fac3df8c2706511d5633382df14391d4e10c81368e870e4c3a147498a9a2e7a304c2750ca217fc3044515887620da067c5152232033c353474588222b423a1c4ab10ae1d0620880c48e73156c2ac8f388e6b38b42ad8df28e67379c2ac8dda8e630eb454f472f8dbe1a9a38dcdef0aba380a38ccfbd0aba3fe238acf450aba3de2389c39921b51c4630e90df114d1c0e21d8411158a187237fc1bb01711b6e0a98ad48daf03ac256827d10211b4e015881700611af673b855d1d591aee36f81910ed91ae61cc88de8d6f064404946b387b242ec34b469d8d3a238c56a45e98bd2237a358c21502521abe3b280f48cff0d8433f46ad8cd615ea34bc12b0d2d1a8e0918261023d1a760a288ae8d2f0854088468d842e0732344c54d0a962992343c43b21c2187233fcabf143119de08f812304c205422deca390689165e2de85968ceb08ec09046578856195a32cc27d05d5195e1ba8334894f10ec25342f589560bd2328c54d0a961b7c52c82748c9f10ec1a4463da1b2030a313c8c71751189661687ba8c3b10ec1a3460d8a5614d423345f9863645bc2a084668bef140483b45e1812e286c52880848bbf0d741d687e48bbb04ac0948d528bb3083415980688baf09ac34145d584d2122c88d45d3816202b2276c35f09d9174635586928b7b20543b345b185b607622d7c25f03b113462a584d08b5b42241fc45a785c6198a2d2c2d30635168e09185a19576047a1b8c371005916762a5859c8b3f19b4177459d888e1234202459b812e02640408121024606bc0a8457382620bca2b8c4411cfd14fe1148a17024114e62a6854b032a048c16f85ea8a530c6c11585228a4b1b7c34f452382820482290c54d0a9617842d1869e8a2b141406644fb9cca0ecc72e44f19d8619b475d44ef81c6038403344ed86c2354a268c6df0cc5133e255838a898f1da43c984c581ea0494676905e898708cc0ea444f8a9608ec36f910d0242198c2278702898308c40ea44bf81ce1d1c0078002897b10e456844b982561292253c0030fd620da252c21b0222315c57c44a183ca328a24fc44b083a101224ec40709fe11b2240c08f004511ee14781d681ab0d7c06a447789aa150a237c45708090f76255909687b3079424f43d787260ba21eac6e3051a1a821e2c35f16090ebe25490c6873704ac1af83c486a7083c365866886630d8409483c4862709f425683d885f712e401d42f9a2361254245835285ef019c88f806c85eb1c441fd42f380122072178c0eb075d0bbe0758a72814f029c0b142ed8ace2a5a175c0e721490afe06e87ac81a7155c069405b857e016a0e0c13d03810ba6007831285cb22f444842c98aba15ca160c0e71679014e0cf8052854f158433a429f8b06443a13dc5810cb105362ac88ac82970534187814a84f3161459142758b062c9a12bc2df133907b60c889c08393159465a41ab89a61dd2024c2d9009106862478b6e819f0b9406741978ad60d620c3c2710d390616244871a82fb0b64465416d8aba0cda08ac4e7121104361af80db8eb615ea06ac411187e10e456240d382ea0422061c00906ca0ca2060c121024604ec09c8a8c81730f9402c40b58572137c36340a9897e14ac25e40a7812e286c3698084812b11041a340938ad208ec091409189b21b1203bc0db04aa459202dc29504961c5a029c5c50bed013675d83b31da9012634d85030ddd00ee06f80e117d6014c38a80490076013403b84a500b501de185853b0d0a1abc36285530e69016e06f80e117d6014c38a8077009200ec05380e30152246c24180e511da1be402685890a660354181809105d20afc1608949128a02d402d895d0d7621a440383d707ba253c4ac859b0171016e02680770df22fac024803b014e02a406f80e301c2246c241809105d2014c38a82bf12920b044a280b5012a1e0c17680e511da162429980d50606016c40085bd0126253c06080d30b5216bc4ac82ef07a9030601e816c8127016c2c480df01c2169c2cf85b10126256205ac0df01c20c2c29d84c5098613044ae894f12a6167c05a85dd0a46189c36240b58a660c0c37786f10cb6148a049c0e101ca037c47682570bea25042df8115032d024606f80e117d6014c38a8077009200ec05380e30152246c12e848301ca23b437c804d0b12150429980d50a8a) (ReplayFast.packedGroup 6 0x143c46d808b0c0e2314321827111aa19942e08fcc80b705640fc8b8102b1013e14188b10146031c44240478036056414485b0807b00f443e81a31126055400d403d803602e446a81a502aa224a00dc89d0036067c0ce88d5017221f200dc89d009e007c0ac88ab01ce03a4023887d02d222240c087890ef21e7401e828305120c6c124805b11520984131888d1102006c099405b8492056407580e9043a087c03c80730c762334440827111ae18fc46d850912ad00f644e80e9009e011c43e8169111206043c387a30ede056406e801f115603ac458803d110a031c0b588d90dee0a6c3d4824900b60c6a063c2b303ad016e075889d009e05a444480e9008e21f40c087870f4622c401e88850f161dbc06e82fd018e22a4458816b11b21bdc14d805b0f522294127805f110105ae27380ba818f22c40b4888902b2007c02980e701d20b7c11688db1cda395c74a827b0146031c4504169913a013c023887d01ba007c0b480e91132236c0b581830b7e170c2e388d5118a0f8c3d6416b9132236c37a88b102b222ac07587890f0e1dbc3ce87a302d606b416e80cb01a20c6c03e82350a5a0a4c44087a90502097412a88a111ae1f3c45241ad83b205620b5c15901d603a417f8249019601c411286dc82d3013c00f8159115603ac07482830512446418d807104920894454821d0f3e1e2c0c0404f859e0b3446d88991111011e023889d01d2013c0c140b9803e2562023c01f008e2272029c1591156161c14786a702c61a940eb81d90572097c16f831a809f227400f81590ede20a405c8059102e23141e4853d07d60fc445988b911aa171402985f512ea15bc2c5858f111a235c46c889304de1a0c30f815703ad011e023895911a900f6051829904fd007e0ac80e90602066418481ad113a007c43e81bf036e06ec446804f02d22224065895f1132069c28788db0bce0b3c64c803c82d3227407480d7059a00f601e8182818f0454442404f803e21f40df88d5035a2274023c5bf0b86171446d88c507ca14341e1403d91aa1bec44980e70f0e1dbc8ac803d110a0a8c3d4816902d6094c12d80430b12163445288d71172236430f8a22807b224c07380bb09ca139c46c8895054a05aa00fc1ad113a0c240cc80e9003e22340da81bd112623540278889059a06043c687370eba00e401e888522ae22e200fc301018e032c18780c7003e04940d6889d0332039c0748889059a06043c687890e6e1de40238e6d00a204cc08f83db04b615a44598a4311ad007e00d801f1101011e0d6889d01d2066444482cd03021dbc063812501ba05bc44982ad17f238fc02388a900e6093444082590f51011e44981ad113a03a40cc8889059a06043b7812501ba011c0ac8bf903d2073c452829d04a61ea20f4c893035a227444482cd052d031e09281ad113a06640ac80e701d2069c736816f1126013c4448bf9018d069e118811a818f0b3403880c7034e0964440404f835a22741808159154e226406888db09d2143c28583b7118a23340278884818f01c406e80e9059a06040d3878d0ede22043af87a9018e093427b88a9010223320d6c30102b206240c581b3036206bc0d688d511261bec1e880d111121ddc46d86ef051e22c416181e88eef0c041e881ad036206bc0d988d50df60344444889303120b440ae8297916207a614b887d111a03740ac80e701d207a445281fb1cd9007e008801f092a22ca0f4c19901ce03ac12981e884b30a7415188a500be22120d3c15901ce03ac074801b04b2069c099829d052e1ddc45288b10f36073c36ec21d11510f460d8887d035e06b40c4852b11260c240ac80e701d202ec44280391bda07ec08043b78a560c2405d404f87a2066407380e9059e171c0c1878d0f161cdc3d38875009e0edc36e80390872224c0b78e7492bf0c04068495b812e021a3c0c15905120a0c455856514061e043da495987e201624abc289051e1bb2156c16f03120ab24a9c2db03660c6a249c6370c5e124c1358680878b003c07383c492a31e5c38f910c8a4b160c292494d86c628a22bac5750671252e1ca838a8d1f12a43474575867615d420349498a02150a4a3c20f14351ce619c8337090a28b238ac20b15591ae61b08129039914a62b48528857f003435c41a7834e0afa1e7c7390e29070618781c080a70f3c02940b38ace02ca34ec8bd2136063c0c481550d3925160ba855710e704244398104928706442b2811e924b0004492494183160c6a49bc1bd14751aee2c386ba925f1bf43b649298aa644da34fc6bf0d3d24960758ae68f732dd43dc80c2924314b425b491ba23614d405d400189560002485c3b30689242635f914491ff1f143e4879111ef43a45b2436788720d9a479c411159916b6105863680030004863832321150d9e2d683f90fc61fac83287951946076c0e283668b5b10e42d690b091e310e41fc48e3a1de432c30e8321114d237e00680028fb71e4442e81cb0fb61a4a18cc43b0631214e25590c710a6422a465c3b3022522be35f85b2894b10f425248ad8d9a1a3a09bc43d026d224607480e71e6921e6255838c826f086c09b47d38d7e2d0435087d310ef0c044af487383b6049454c486b84c208fa42bc031005a06ec0a447fd8d7e1ff45a047638d7e18da2c8c8090b2104de25481370ec60ff242ac175126920ce2a490cb1065)) (q (ReplayFast.packedGroup 6 0x76400f822d22de05cc063404f803603a40c181a502b6010c297801b0932056420481d90a0e14240c0830105b609ec02780770106319203bc0e9113e179c03b404f8a5e058c2c286050e7e013a0d2c15b008605640fd8159051222ac141831b003e006c24c80e903aa060c0c0c40908aa114c122415b82b222ac0fe855b017e0a0c144831b02de042205fc15903fa075a021c1591156010c0b7817306360a240ad82db03f602fa0adc159051205d40b7801b093203a40ad81d701fe03e40c081830812101c0ec8551090a08bc32f86fd08da158c1a880770c06227a0c0c22d0235010e0ac80430506031e0fb80c70579010e0ac88ab0172010c2c08557023a06040d9895306360a240ec418182b222ac0b18289063606f408240b982b222ac00f831b0512063c11681630a9e0302021c01b093222ac07480b903061024203819d090a150c02183eb0176060203bcfef095e3d52021c19d0176006c07480431fda380444a839707e201da0cec01b093203a42118182808703a42578f531bae1aac021418383063f9c2578f4e830712a42558f5a8173006c0748ff3095e3d5a021c887117e010c44b4077911e222c441403d8b02294a00dc159007a0a0c00d8a31017201dc147815903f641dc036418181d23a547488e8d10fe36ca027c0e9009d04762ab85b48173039c07480b91cd903ae11a8668817301dc0ac803d0512034405c8159007a006c024817d019706442b28233024502e601e815d007a02e42c285650f02178a05cc07702b200f414782890506006c45580b90196448c2b582230976047c18d8a95037a03aa05cc07702b200f414782890506006c4558231010a069c13680b881970604065807702b200f414782890506006c455846d0466130c2b48663023a09ac05cc31b037a02e20c0c07702b200f4147801b02a714d425d40cb80ee05640738ac902d2032c1e183e307c2065c0c081531cfd060607388d31136233c2e18e7a82a7039c71e80e7088239ca065c15902d22b24073892302a501de0ac803d051e0a24141801b1156039c29585010a06141427f818100ee07540658a9d03da2b240b48223063606240a9c1531ce615c471e40cb807a006c28085030302032a03bc159007a073c0fa803d00361404281818102b20a2414188ab063601dc0c181890195060e07380e9023639b203bc1af037a01da0c0c15903f605641448283115603a40ea81570202098418d81af037a179c44f81391d1d05a6119890c82a7039c46188d31136171c73d413583b22e240eb40cb81ce03a4736403d807a032c07380e91cda056401e818f031222ac09a80478636088c0234135826a07e40ac413583ae0562099cf410d563d12081c15903e6088c05f40cb82b2032c0fd815881bb44840ac404783ea074201ec01b007a056445580e701d2076402380dd0b0e058c0eb825f0abe0ac418d81b902e2040c099813504f239b209ac0e701d2176c08f8e6c8267039c07485e30aca39b2081c07702b2075c0758a9507860f0425b81030d422f4c3158629080a0d442a841038de2196c12b8b4c81d7056407380e91cf639b444f82330de101de073807681bb056402381d9007a22ac07381d704be03740b182b1063606e407580778a02140c2f3807681d702a425d8a07017214dc37e85e70bc60d441df40dd8a9e16042c280eb09761bbc54a80dd097614dc30280b881d7039c29785010a0603ac302807681d7140c28080dd81ce03a473d8e6d13de227a05cc0e709761bbc54a8077913e39ea023c03d02b2039c07481d9045a39b201ec03d02b2075c0f981f704f622ac074831b02de058c2a685870b0a04141d481bd0272011c37784bb09ae2a54027404781d21cfc2808503009d00f60ac81d904f601dc0b1830102b203a416f822d008e02e425d852f0a02020c01e40b983ae07f45e940478a5614dc0238083077e158c51d85e2810745ac2f3407786020bf413d815901d2161c2c2815b03b20ea416f822d010612ec29b84d7152a01da041c0e90a5e1cfc28080778c0a013e44a889f1fd5011e0748537152a00f6632889f1d1d007e09c82ac80370564023801b0172011c0ac81fb003602fc00f88ab02b20a2418d8047003607cc0ea81588037011c00d801f02b222ac16d80dd063607cc130803d1162054c080403d803e006c16d88ab02b2011c06e831b04ca235c37c8225009e22240f982631102229401e80eb052a0b0c03b80830f4609fa06ec1f7019705740eb40bf83a2056205cc28303ee0742041c88901ae006c16d8047007a007c0ac88ab063609240f9826504c2229446b80dd11b2020c14781530206034c2ad86c28107222445880a302d62212027c2db0195011e0ac80e701d239b402380b9010608c41198409119a38f473f843d1ce9011e07380e91cda011c00f81591156013c71e8231035a0214141831b00e709a40ea404f81ce056472a888917e603a47368bef008e00f400d801f115602fc027831b0492088c4548073110209c4134826d11ae22944468133052a0a744588153112504ce07380eb01d21c5c8b28b1f0ef6453c3ce813503d619b410f40dd81ce03ac150860f03dd013e07381591caa013c44440b9808e007c0ac88ab0172074406e81f9063503760fa81588173056402388a90036064400f88ab01ce0a0c88c8a5120ea226418d88cd0a5e) (ReplayFast.packedGroup 6 0x13e418880e5062a038c0a4802a8a2322dc03f433181be038c316807f09f21c5c28888b718da001c1988545886616ba198c51100fe13e43af8c8f05f6321c45b8717067a00443828ca1080a13bc205842903b6327406183308a23037c07185110e2e1d7c03f854518191c5e382833d0eee037c07185110b5e1c5c5c3800d05f62e6238bc07f09f21c5c5e1800d05f6321a3afc705067a150429980df01c60fd43b747058e0a01fe03f8bfc8dbb12ac0ae46b9839e13ba32fd06507e10cc66708ba51926330c1988c748a8b22dc17d8bf10d72300a1ffd0c507910efe8378378870b003c07a415d8e1a0ff203fc07f02ba218460342b986a22b0203fc07f02ba037c07080e307fd01fe0ae838510c21504072854501c60ddc016815d10c20e1415c803b081210cc13983470f8a1e4406f80e300fe02121c2c15d05f70384071842700d10ab6213870682bb070c188830b070a0574156875f077e323c277865f041a1b745d08c8f06220c5417d829f19ee33bc590814f025e0414186817519e51b7607280df01c60214043802b041e10cc36e4745800e04a449c465f86220c2c27787450aba08322f2c3b316ad0efe06f80e3047602120aec0e301be0214156815d0386037c07180870cbe1da2156c385067a1dda0aec385067a1ddc2a28541070a0cf41bb85330622039406f853b062a038c04280870476197c32e877b0a9a156c2a9814922d600cc15c84b7007605741df85e5055a1de23bdc0df01c6070c17d8085010e197c89b477999862e646668c87199204bc18647778a8214cc06f80e30edf119404347698e6e0bea1c2c3850ebf0384071806909de102c0ed80df01c60214043820f08662a023aec00506a11c3600187ea870b037c0718cdd070a18b61078084870b0e142b581c301c2038c386874500d213bc3168747a26e0bea3a2c5410a7610c4425470d8e1a33fc06f80e101c613bc043806903b610cc217905f19f61e3c41f8af919dd1cde2ac913685f714cc17d438583860e1238bc0e501c600ac0168713824a0d740e6470581be038c382470f872e0a82386c0df01c6118c04346fb8faa0f6a15cc6fb057232f2384c5650d191c1611a80848de719b437946fb8572330c1b18b988dbb0c44072831501c604940a78b1d03991b1e57c86c390860f22346c57d220d196e2bf910687ff021c1ff80688037006c84f463d80362532314c01b0f85189600d8ab0897b006c25e46238036203a30fc01b0e89183e00d88de8c0b006c40845f5803620ca1d7c01b075d17a600d885286cb006c1b245db80361da22e4c01b0e25171600d87e08b87006c40945c1803617a22d8c01b0c790f7600d83dc85eb006c17a44a78036129a2d7c01b10b1169600d882e8757006c1d5458d80362b9a2c5c01b218d15c600d85c88adf006c847430d80360c322a4c01b15a10f1e00d83c6877b006c1de4531803641ca27bc01b0e1d139e00d8a628857006c416442180362c2a1f8c01b0e110f8e00d870487b7006c38643d180361d1a1e4c01b215d0ede00d880c8753006c836437d803615221bcc01b21e10d4600d90ea8007006c00142cf803629f2166c01b21910b0e1b0801b23150af600d90da855b306418a854522d630541568c1085732c345d2836119c10ab62a2831d0a820de458685ef140229d42e38b0e854710ac21685428543006c84540c3818614c4569429d84de06d40a741f3a196229a0afc13b03e6057a14dc50708d10a6653d8680852f123c55c429383b20c0416a837d034e0a0604b815084bb093c09182e1063506762ae8143033a00ca12dc3950c4909660fd81d484af15a4119824e84ab1b0c36484b109be101a129c48f0809093e09081af024509262bf8ba883171b0c1d4818b0d8d089e24584910809089624485d684433a3c1d98e86843f181c153916a819b0b7404580cc843b0ad436241fd83ea40dc2578f7e83eb12ac2548f8a83df155c08241eb87d20e8a0f4c55d020902ae25580aa836f05bc0d6c1430209069616e886a833b06dc08241938ad620020c5c421080d016e131805a8303097c2d2415b907e41948378439042e2bd461f4159844e07d40ea4103832a2342073c097132d0376033806b09c202ea05cc4390d19016e24587e880a7397c2578ed0808f064c4a04043808612ac257901c80873df42548f708037010c0ac847b01ba011c0ac80430036126414782210b0e016c029816301ce05c42038cab16f1016e06e80b9008e016c0218587003612640ac828f0d4e22ac171831b0316039c0ec81810c461bc2074c28f224103760ac8043051e0372073c0e701d222442558fb881730564021828f0b5e11ea023c05b02b2010c14788ab0172063c0c48046818f0ad45c040b982b2006c24c80430b0e0a3c11080e700a6058c1808309003e06d40b881d703b2047c1198565118e18ac2038e55095639d2021c0e7008602e472a40bf8b0a159450185e28173006c25780e700863a02041c28303f2075a03bc04f1e9212a479e404f895e3f2a021c043060e013c0ce80bb02b207cc0ea826300cd013e0ac81f3020604ec0ab810080870564455804300ee0a0c144831b003e013c36386c503fa034a027c01b093203a426f804e80ef056403b81f703ad01de02180bf0036126407486c30d8a05d426f80b9009f101c0c1404382b6010c0d2804f02b2))) (q (q (ReplayFast.packedGroup 6 0x6d40f747e98ad604823f0c21716e917fe36f858304ea29942ff8c8c8f9f158c1ab835b06da117c11e432d865a1dea19bc33706720f7c15147c38fca065c1ef82c8833b0cb404b805d033a0fac02c47ad80d6097c2ec44e589ca01a22cdc53501361dea1c0c35912b6021c04d838086ef025c1bb43ef8b3601ac0348af10f590dde018802b07de0dda106c097080e1014035806908aa0acc26d820d04ce0c2a2ecc5d900d51eb6159820c8ecb1d941c247a9872620c2379c2170de51e9e2198ce506511e8e184830f04190da609883688f3f0e4c2e0479d876616623cdc3b308411e36231823b0116061c333478b82560e12072c45b01ca1c1a3c4c45902f1186630c8787900a0eda3c0c38f054111be213846e8efb1264314477ba0fa01a23bac191125e1ed22eac5d500d105e60bc840883f3025c2a581f909811dbe2a681cf0ee91d4e5dd84410f8a210c3a947678462448a3a8c39707550abe157816a8e470aa416987508123024410e82bb00d9019631c803900c913f627e85c70e451d1e3cc836f1811134e14681ee8357036426990f503551ce60de88ba8e5f11e418f91548e2f075c11f469584e2125c88d464f85961b62310cfab1e02086c7aa45f985520b540f7425d89520a82079c00b02ce0e5c2f780f283f32bc411881f904ba02121dfc3bf187d17de004800d1a6117c634a83c888cb142c232459d8a1602142354599877e0d121dcc3b90479033606680d08b23109c00945758ad6248c5a6850104790ade04b8067056e03722afc5870b0a1bba2a1c13f028207ba2a0c5830e5d0c6e283833707be0c6a299c4050bee1022294c30704ce0372277c48508c9139e254856e88ef0d7c1924013802610121f6c3e107da09d2234c1d903aa451c15481ee869b04bc1794013802615d2023c013008d0c6e00987388547004c15141818026060212ec01304b90c5600985908623004c29440c1802603020bdc01302f50c2e0098ada8593004c16442ab80260aaa010c01300410c1600985f08607004c2cc42fb8026157a11ec0130a8507be009831a838f1b7c5e981d682f3004c2a5835b0a022d34202859d08ed03962a5823b0242199c1378621091e1a0a071cb5f0d4d038611a81d881bf05e40de81e880eb41fc1db403380260dbc22c835506b2152c019833920d2184c1ef841b1291005600a8356806f156448740358afe243a019c54b069a0cda00cc3bf0c9d005e1d98aa48027004c2c640158ace11a2009c77d00262ed40f784e700321504299831101ca037c070830301c60bec45b8017048211a400a4017916e07bc17d855d09ce00642a085330622039406f80e10606038c3a385690ace08f42338015802a005c03a81c7006a23a200bc0e501c225f401a8904802b139c07280df01c2038c03c8305006a23aa009c77d006e004c0f787ab081615742738015002e2e9417d88b7085e2e845cb8bab0ece2ebc0198787173900ce27380190a8214cc19e843b08ce1dea00bc1ef05f6038c0f780e500ba00642a0853308ce1dec07181ef01ca017401988bd116e1dbc277401583de03940718b8705f60174185401381be038c00b8013002a24aa185c30306220c2c18a8bd109ce00642a0853308ce2f3421d8780806f07bc3be855d01da139c188830b062a0c0c2fc80370e2e0bec5e8843b087a2f345ef87878ace1d1a01bc1ef006e0cb4425476f81f207bc2ae84e70f0e10ec647876f19591e1e0f7855d09ce322c3b78ca8806f039406f80e10f0e23b401b894e8f0f039406f803f006a23ea2fcc77d0bf222dc3bd81ef0aba1e1c1a782fb0e8d1e1e0f780190a8214cc17d84668bf31df43c081ef0aba03b400c831106160c54181871705f617e41a787468f0303b427380190622039406f830301c623f44968013170e1c5c45e8bc5047a2f0c10a89ce8efb2fc40058bb48ef7039406f80e111fa00d44aa476f842a21ca0f7cc0303de003c00680090ede2efc5c38bc509ce22f45e1821509de1de60ed82f083df2ed41ca81ef05791dde2a989088edf003c38b4769801a0af23afc43d02b91c5e45b8bbe8e0b2e543e846b98afa4452316c00d0b1914ee41e810889f307fc23d410d82560432273c01917cd110e005858c8663434c1e841ef8816212a0a3c00b104503c61ae87aa802f039406f80e311f2005c47240a582ea07ba051d06506f101fe1c984e680770a3c0ec401d825603c200cc01917160cc41ae8442803301fc27c8019003a313401d8c8f1096102c17a403b866201fc27c886105f6322c1b08c8680330044198807f09f20c44072831501c6005c00a80190146239a00ec07f003a029401d8129116e311a052c33110c231541b18c5e8077007403f8c5b01be038c04380850866083c08887732196029424c803b051e12a463440a587fa316a051c8b7028d007600e807f116e2fc200ec33102520c5403f84f90622004407681470a66039406f80e10a761ae400e88ef11ea028c05289010c5a240a35cc07f0a66037c070853b01c6247449380a3014a24c4499862d851e12ea288c129000e006a198c07f116e0cc427c80df01c62ed45fb8bf1000a04a40428351041e1df2198c3310a2201fc27c80e501be038c3168c8b173a0214107802b024a006a316c0e301be01fc04288610a6614ec25b86b900751446288862d170e002c5c9462d80fe) (ReplayFast.packedGroup 6 0xb8416d808483bb141c28485ea837f0ffc1fe405780ae00b202cc05f0479015e11e848b00b2015c0dd830a8373374410a8e0e83673abc1ca8dbe83573c9c10b8f0c83333bcc10b8f0480a307740f08496804b1afc3b185530c5e09ac01282b100a206e40f7828d0afe1afc35086e30dce181c29e868080cb0b8c16a86a0807300e4744405f8d4a140c350402185aa0082028c5530d7e017c24987630c5e09ac340857f0b660534028405f8d7e15fc2a98763004a0ac4317826b00be0f540f7405f82e20092028c5350a7a0e8a01cce571d06249474240258ec607fc3bb81eb0d3e135c0d5882d0afe154c35f85b507d208f428289290c5e1d8c1358681043e06cc0df8199060213a432986550ace0a7c31d84990d420aa4139805f03b61624305868500ca023451883a3011e1a5418e814d00220d7401c8025049a0aec12884cd08321fb43fa886d0eb20a9431c8a4914ce270c52e8051148d0aee2658419076a1ad2128c9a3136e25744b9898100a30b2c27e4025847a13a434285190a3e11cc01286b510be219c436852700a223f41688914807322d45448db5133e244401c8a5a849b09343e984cd0996257403c8980849b10643f687f50fe621b43ac88690d6a093412882a50c7226dc3278980854b2464327890684a3292403c89c2849b29844898639135506ae3bb81eb0d3e017c1fa81aa83d71ddc2bf85530d7e16d41f4862f0ec609ac12684d703d509363bb857f0aa61afc2da83e904d62d0415482d903de17f412682510ff9017e2bf855300be1542126c52d0dc907ae281823d0cf207ac37385fd041207ba0f5c8770c0d017e2bf85530d7e18bc02f86a50d4219342e6405f8aa61afc317857f0b6a017c219877707d20e3c20281eb04e2193414f85670d3e135c1d1814d06ba3ae42f28eca83d7017c21984050ec6154c35f862f0afe16d43bb83e904d6019418082d9043e1a7c34081ab89ae2482032c7630552154c35f862f0afe16d43bb826b03de17f40d580650d3d06ae26b877a80cb1934340852d0ff9017e2bf85530d7e18bc3b1826b035611c402f869f04a21a0202fc1ab0a32145c23887630eee15fc2a986bf0b6a0fa4317826b0b12182c34284d7047a140c28284ff00be2d4c4f88b550d6a217c43686810c760b4202fc3e908e2135c11e84ff0a3e1464305868508f211f401286b510ca1fc420b831d074500961358b0314c224ec521859300be009400889ab00ca244a0d5c763041608243bb857f0aa61afc2da83e90c5e09ac2c4860b0d0a1224274852d03d60c740a6835d148618ec370890f0d3e0aec28284ff0a0228c421f8593043e20a40cc81b3037e00ac5bf81ab049a10543f687f310da21a435a89f705a22d9a126cab514fe2d4c59a8b551456297c16585c7054a093424b41ab8a3a146c3e98b5303562692244c7770afe154c35f85b507d218bc44784d7047a12245e547d3899a132c4d545cd8afe154c35f85b502fa17343e9488f8ec608242bf85530d7e16d4317826b0d3e2d0416c81ef0bfa094437841eb8a561ddc2bf85530d7e07ac2da488d96c20df2441c00d0b8112461ba87ab092200b20d0c1d5081210140d0888282a713fc0a9846c845708e411581ee8bab1754202488b8a9a0cea298c3970a6122261ae830c910f0edc2f790f68287050c0804851872a21423c3c20b00d91cbe2c080a50e722a1a396c56b023d1bd635f86c1074d192604b802c889f113c14f40b186ea192404f8059027e00c2022c72d20fe011419580b116551b9637086e50d020c3c30342bb837a05220b5c2bb02d5125e37a8c2e84e3125c138868087a70f4c264872e8db307943c342d185a21b62442c231232d119e297853d08cd1d8e2a98762854f04ac35741858f2e0a9c34581852219220e0ec86670cca1584024469f8afe1a7a2fcc5f903b122062128406853b023c3bd4253841624d438a829d0c6906162a6854b030a094c49f47878f0e185a415c6670cc60b6441545f9849e048c57885f8908310242038451083e08f23d3c78715a50aae2ae81fb03470aac0ea4065834601922f9c5590b21164e2a8856706fd128e35490c50f22160c36f85250d421264139884107f5113625184f507f90e462f983910b251006226819686870d7c3d38ae485370d6414d835681b30d840048343071a10cc24c84010651035e04b80848157036406b80aa83f3286c04b825703f21674561833887730eec1dc487f965e0c6c1ab43eb87d6420243ec38f075a1d1a218c4e1086121d60ff81d490e700240068d2c8efb1694219877d081118de2ad820b0852111431b806d057628c2435c4390c451f7e21487df15e521860af81fb0982075c0ea82f7003e151a42cc1ff098517de00785f690a715a432d44c183f61302425c4af0c5119ee27f84ba832b06543b682df024516661af8598852f0a5c33d483d86be30fa111c3230b15057e111815e906714f48a840bd817a10cc046425782b2130c2b4823304ae07642fc81229063159c417c457081210141ad8b4d0a021354246823c83030aa40c0482d8a020f7c11e42ab85a60424083826105551c362ae880087f31c341fc45d1879221742e840f1881603c2414c2650caa290a157c5590c6e075c157806c90470e6450c48138cda429c1bc41cf839e2ea2408c4af0541203e117828903a1203640481070212)) (q (ReplayFast.packedGroup 6 0x76c0e882730be218fe31f8643146a2374517465f8cbe1f82448c43321c9192604b90810c91223e21c848891070de41e8906521a61a5c3c58f0503ca11645798fae90ff217c6eb4877904a35b2312c3610c4921d60ed87fc90db33ac72c410d90163d8c0868f5e90d3085c10d8ef490cf04ac432c20f00950a9e107828f03ae076c153485f872a0a8468082e890af0e5444140ef842e0bc402580ef0fed210625f8e549077079441ac21705e120b67b184a11f3920a64068f5c902f3e347b0880f842e028a3b4c3950ed1203610b804a8e5b15540c885650a62148439680bf043d1ff604b82b700ce01ac83c8162810b0214528808a8ff30d8c1df47c38f8605b2319c20b126a10bc31944818116049424046e188721b823fac0070b19169e2b4822b03de169c891438587a20edc88090d31006102c41a83848fe7102c25e45278416053401485268c370eac355838f165a186a3f8c55d085e094a155c2ab2241071e14781c6839b10ec10a81cc8567156404b842f067629ac03582b322ad1fbe09483d10096434c1078b0906150fee0f283fa833b15743cc819d16911fb63f78c3e8fbb0dbc34c40f18aba23fc07847d388720d8c3f78adc8f8f07ec407880c81e315741b380f1187d06ee32481bb16011a663248b010d3206ee0dd826102911a6650d80d708be00c2072c5690e0e08ec07284090cd21544281869920ed1e860bb81628df3025c50d84270f590c3e4ad809714360b7418745058a0a256a358c3610f8d176604b85d8841b109c1064021827a228c010811a8abf15440ec866305b2157a2e3c20f10e9154e22b8451088e156421287390dda08f223bc5c721350a1614281ee834707ec0d143fb800e1ac211fc78908b2064c50d895b05ba290411f437588721b1a1a2c3751e720de4837879d068a0efc1a38f43075a3d1c219829f070715542a9437586fa1dac1e490c508220fec23b83830b310dce1ba8372891f158436f8797091e1c7a339c2150f41078637c81e503c219ca3d0d0bd02211dbe25484af1ec1021e0668086807f00fc05641e982ea07a238fc6610e3e19a23abc3bb2305100e1f282a286d70b6437740918122100a1a7c27d03950d2e2138785066a0dbc3b7842708a2116419a836b06960d3c4208757047912361b68799066a152c246478d8f32152c597476f88360db419a45018ede109c26b850117951dbe21384028ec715342c847598a961642397c4270e5d1d5e26d82688e7315643fc84d911011cbe1b783df066a184c01346fda2d6295c0de872c8ddb0dac19c43df86d62d2419a854b07be2d122e9c5d300d90dce1b9823c884712c421146e5873a0dcc3b046e18a922bdc1df45e5851e07640eb8bd3041e179236dc33b071e0972361c55d0b211ad6107803a8d3f05d489f46958aaa1642340c23d06061154204467989320a82338c36f1692018c42b43a38ad213ac22b83a3080909a6036826900d10aa60ec82a903a919be00787a08cab195400580051af519566f880071a6d0be6097857884d309a417c44e589ca1dea09cc139027607ba329c61d15ee229a145c54d051607640eb82df0ede2f4a158c2830561143628686ec85630ac40b1414382de050a2bac54d050615d2327c28303dd19361af83be8c8f218431cc54b213607ec36d91208bff17fc580462f83b617e604b85f88bff152c1ab86ff0c9117f621986c68b6b0edc1e890ab21d216d21fcc411087a0fe2051c0a3104917ee09283768bf3152c21845d58b1a36fc2a5854d220e17540078db08bcb1b2c29d45d59b7e15546db45cd83ca24e2263c40b04190956208825485ff07941a8854b098d00c604b8649006206ec0a482ff01a1171e0aa8ad4886301ac033848d08610c3e11f82af861e1b4a12ac0030ead06c60908123031e150a015c031005606c440b40c7818e09520ffc1ff055d16ee21c837d21962ba2290c6fd14e20d6a1bbc49f06ed09d622b8178830b061436f8275089214842fd83028b73003c3fb45b5870a2c4c08845b1846216c2192c39306fa1dac19245b387b6000c3ea87bf1af116c62a59196802b14f4297801508cd164e2a1811e80e7098c039457582c60bec0eb4571851205640f745538ab2194429e89508a7719b4361864688d3093c2348af103a914c62b582d0863715ac1ab831b06b1149e217806a8a3f0ecc5dd430d8242048c092817f061914761368afc8a37059c2984519895612bc803430d8ae229e4186451786de2a12284c433165d12d613e84b484df13441378a1e89d3085c27444fd842e04ac274c67115f513360c781ee828f059c0a344cb871e20ea261c22b0181122625481be88fb15740318201092a0ce2238c5d500d910660f2830a882f19b46118af8882b159c1ffc4c3046617e21f4c363025e202c06d43d58a0e23021dac23b01190e8e26a848d0ae9068e0d181d6862b0d7c23b8ce7068d0c2e09882db800e03d2048c4d901210a4e2b4878c845f08bc149419985b60662058c53d01610b8e2b085fe832b15940ca42c380120b0a170c55d0a750b6e03887dc83d307a489f42d5836a464a168c36f10fd0abe21782ae8597158c5d840bf831202fa081c56502050aee00485b0854b007c18a426b8cde1cb20f4c1e90aba0d040b68a910b7216ec2be873884a31cbc0b6424d9ec608547a8421f82a2052c130912283d7) (ReplayFast.packedGroup 6 0xc41e781c71caa09d42de81a11f0109d6383845b083e106c2048613097508967af8f87022635a20e3c841038e109c87f8499096612c41b987810669071e4208031079e03cc0098e55055a0b340d08427080a10cc1bc83c920de1e4456e84a083433d7c7c386b31df103ce0098841006203cc0d08f8d1ec2071c7c986b303ca3bec2318b2f0e8a35aa0e3c55905a21fd46b541a1908200c413a855308ae13ac202841b0c2641da079c46f1e79004e42080311caa03cc0e38e5f0062210418e827f052e17f409580131cc60edc1e4804b215621741078b29034207540ec8453044a09cc2af86630d961ccc5108dea802715543728013083e106c11e84531422184e281871e8bfb3e042dec37920de109c87f84050866114c1a384bb06ba184c19a4297908222a40958739052e1fbc1db90ab165234ba14bc7ef1add09fe01888411136161c01d82970cba1e120e3c5590be63e3439c8f8f038e44447c841c79efe04ac13f83b30b7903ce01888411caa07fc4178f8d1f2604ac0798f97216e012c87e820f02b207643f781d505da09cc6b586710d96155434886ab1f1d03ce44d80f31f22160c0e340f391363e3c0798f8c8a231b7c14b438d8df60e3200cc3b30031142641581d888c302cc28482db86ba1ab211ac6d5075a139a070c12905b5034607082350512035c50d846101a1142e7b68d771e0e085428845098daa118c3aa44a19abe35cc1ec8d64884b0d7c3ce43fb8cd61852198c41100ea2f1a079c12b01e6377a153c2a700750b367b18f9d1dfa0fec6b642b9872a2e9a13ac03104ea44da14bc0c721a10a562c5840b041b1e0419d411386621062018ce5710820ae40188fb31e8e044c7b58f9f06f20f2483290c50d2e3c141068f950952162c872840b08661fd46ba809705661eb450d420d9e8e3e7c7b583d121a60de483286971e0a10947d78419041a35d2099c40b0b15044e15c80311f663d1c42081ff1f5e3e7c1bc83c920ca43142288f950952044c6ba86431f12209410784651e0a10ec872411387a2434c85b90fd061614440ed820f03a209cc166869280630ae4420813300620fd40548113052e0f443ca850b0bfa0de483283d10f2a20b40958ce909520f24862883f0a1218fc32284a1052a3e1a322cf691dea1906409835d0721142632084a121ca14246b946419aca1f7477a45fd87a21e54416812b0a160f24862837920ca17f43f08f69102618861ae88928a173db42508fb0852f142c14b8621095205341ae864502560f441db83c921d2200c86281110af619048724645829a0d746b68f8105661a1c77e46219eda3e2c7d085e782b60de2285c55905a20a5c6b6880f1ac90a5e14b8559090f10bc36d4297800e3db432f8fa084ff0d740a64113857200c41fa80a9026621040ff829704fe142c1e884a906f243a441f863f0d320f448748ce906f220fc1db880307ea012c525820f02fe119477e8f031df241c433681130872232c2f68645075a188436585e688cb035c50d8391090e119234cc3c9218a04ac44a8f808c7f052c6b48d7310ee35b421c812b0c7e42b2285cd771f623e2c7d0843902561fb425c835d1e0e0e460dd850a84ff00440948007029609fc1c8450184e607421c8cfb11f161f4c7d042978266210415c803107ea02a41c881ff0a020f4425483c921a6431414b864386de224a14bc14b1ae635b4697866d0256002c07a8a3503b60a5a280cd771f623e84597836f08661a6425c8f0687232284099427f87a212a428890d3041e190c07a421b84ba2ce41d740318266210410d827f072214042fe837920ca00c441283d10f2a3d8c57d8f9c8063083c10b88691ec63da46b2812b10261be406b835d08aa00c22fec511042e0de47b183e91ebd14061a588690a221cbc6b68d651ae61acc6af434b86961164280918084ff04cc42082b9043611447c68f9307a204ac40990e919d20d7477d827f1efe04441b1820f1ad6142e06b8a1b0a1600c213fc69904fd1146206844b884e43fc20281530896115425d85370c26136c19a8a6b06fd10361a5842721fe184c20284510975086e42082b90266086c40b83cf8be6210210dc3cf084a3e347bf812b06f2012c1f4821b1ad60acc77d43cf8ab2154c168827e87233e4c41d8f6084ff22846b541338572210418e8f4911563cfc0998f37042e09fc6b182951e760b4459785fd079d0a5621c815b0fc6439213fc217113904ce79f81ff1e8a0f2440c81c3095242dc87e88150cda312462287391e8204cc2e88c9107221a3c30a82950d9e1b44206840f0f4a09fa455c2b910823cf479f88ab1e6e085c4588f450d8e10cc3c248b18be63cf2455cf3f1e9210947a2866d0792206439c8133192218540ed840b03aa101410785fc8e731554894467b8aaa2852212c42516d2220439c867a8573210472a82b91f3e04ac44d8fa707a2434c5948de88d6b04ac35a804a857339544208737116222d415c812b115613a445bcf6507a2434c5948dd8916b00ec147820f03ae076c05188b39f32051c6f048b19136210215ccf631f3a378410b81e500160ae2455cf9d101e3da2454c8a11ad922963c883c8914707943a248a187a2434c09480070a22227e58980f48bcb161c2f2489d825e012a2a9c55316d1226e2aa912a9083210472d48978016376a44ac43921c9224e44883588c87)))) (q (q (q (ReplayFast.packedGroup 6 0xffc00881910b0a02843da82390166087c18481b50522058a059c2d1165e1554108401180be074c009884100c20ffc72c8e550226093c00882d106de2cbc2ac8e67038e1f9421981e5061a0eb44b380f301663eb2127ce611cd6399472f8d451cc60df41db81312196200c3108b5a822716242aa82d11cc23514089807683a7018402f884100261ce40e982358b0a0644108876d0dd6281a0e9c013108201841d1873906fa1f5c27d8e63107236ba0cfc19f1f2d01de73388491cc50186030805f05d609d4734406185d6018402f8841002608d47348e55049e01dc0c885850f6a083c43a82f080ef39841db83c9215620143c882b31cce079457d87391922083c03b81210d5604940e9424f817e07d60fa8e5c846b0bac030805f1082004c72a81c3058e156473584871cbd0836217820c817f06440818677140602fc286827883eb39ac73288cb1cbd051e3fa8d7480ef3ea47d18f8f11963e0a030ce5900c2017c00982cd1cd2093c72a8235028e1ed41168076828f051c77c81f51efd093e11881230242093c042851d05010b3602f80610896210203bc1910b0a02842c985750aa1018672c80131082017c175822500c20b441b78b2f0b621f9414d850710f61232030c0131082017c1758225081e01dc0308e68844b089439687b480c307fc03082cd05f20f3c1bc8469101620fc107841706fe1b1a166cf8d1f1e3e4428d8dde80c307fc2aa82cd05f20de418d835d079e204c030837f826210f46af42cd8aaa0b347c942759cd638ec13a8e5e80ef017c7a38d631de23cf403b837f0ebd103e3b38231031202143f481518a3a0542175c84100be114211ac7f51a89051e1bc906f1cca0ecc5a18bbb08723bea02fc01300be210411a85871caa10fc0a38e58833739840898d44828f399c0f281e10335017e00988411caa44dc2c38147038610fc0e38e671cd207942c3866d05d60bc436c8273041e1aa43da812300ca1a8402f86f0861b3e447c7830d1f25100e3da81950b41071e0e3800b1bc1051e0a3858d001637620a3c587087e0a3c39c81d703b60f3c45985e51f4e051c6f443cf8886379a163ce6703ca066c0058007058e34b21c6cbed0f4d0dfe0028dd4861b0794059c0b306190ce621d848881e735bc1b78b2f0fca10cc0794333884e101487f833188661264209430b96ba113a10cc21916290bfe2ac814d085e0acc19d83e70b360dfa17dc43902b907d60fa85c285f33e846b68efd0952001c3af42cf887a4392166c591063635ac7c6835d0262204a163c36f0fca2cbc04b802d07de117c201427f912e3ce213bc2870b2509d625485c2849b0034198424b859e468c1c64235846600ea072c45b01c908962c280a10f6a064449b85210bc508462c2877483cf217c6f041cf801617320e3cf9d05fe3d8a0d0c2fb02c5066e1db83c921561e44262413394de0de2063c587018e11ec0e7803a821f12a412e838f02660d02059c20f05e1004e0098e5680631564887401380262104018863b04ea06840e380b31caa08d40958379076e0f2483290ab218a043c72c869703a60ebc872840b0866066c1758be904e60594525825d02fe0e3c445816283a73ec40f280f5001637aa0cdcf03128e0442087c235079243141db90ab06f2419409582250222043c16381d3066608441d790e508e610dc3fa8b91171e35cc1758be9081e09dc0cd87b304ba0f2c27341d3858e31446278f6d1ed23594254830b15160d8c12581e703361a1c0e942359e7e3e747d08f6303ca12a41db82f1079242ac107824d218a3bf41fe8433143603846b640b38026071c0d08275108200c416680b306f20f2483290c5046a09fc3218b2f1eda118c34b8f0684ff0edc855812b05f209fc59487f51a5d0cce7d884191aed08d61e487910aaa0b443fa8d77046a128217cc7f51ac90b360188841002609d40d081c701663cdc7a483790792419486286431ac62dd410a82351de102ce79f8f9d1f423d8c0f283b705e20f24392820f049a431477e8643119202cc6b6808f06ba04a40038022838f21040e382cd1ca90b6e832906f0dbe160c088810f041e05fc88687310bd50b36095889b076e42ac7318b291b5d071e420889b04ea068479f8f9d1ec607940e3427f9f4a10646b741a184ea004c42080310ab209fc39b91110e720b3416d812b116e0be415981a085f3156409583c9218a0edc85583791016419417c84a9075e439420584330fb6044410781c50cce0c2c3358d6f1ae217bc2bb42f98fea35da16dc3f51e763d2403b8f43075e0a843ce840b071e0cca166cf811f423e6c156c3b309cd09fe42080310ab2154413a801307ea0b440a5858722221ce40548e6104fe04ac1bc90651016118428583af0952102c376860114660a5c34b8f010bde3bfa14bcf650bde3d9a13fcf371ac63d0c7a0812f1112012c05982151de109d61bc83b720ca42ac7308e550256044410781d503b603d40f0c00b1b5d071e4598f3e83430de41e4804b10164314107819f075e4394205843306720b6c333419f9f163c1c00c8fac81e70eb42158549071e102c19a4013806218ec00980f303423cf462c8f8d1efe3d840958379076e292c025906f0e4e202c85582c7041e08541088efb033e35ac50d8433155e0e420cfc12b000e0d8c185802305f215ec241819f03c1068607980131082) (ReplayFast.packedGroup 6 0x15120cfc427033d0bae34d853d0d1105260a486d285d30c243d180dc85b711644ad4185830a0a7a0fac58d001607d46dd42b5842a012a0fac58d000e002c0fa8d2c841b001c0058d2c83eb0ad42c6800b001e0834166858709562ecc6de8bb702560b1c2b7804b09d20ecc1078dc503ea3702166c00b001e36da106c2b50b1a002c007810b1b6e12ac1068db90fba36b46de86b31b8508362ac820c856b163400582b4858f0a842b783790b160f2c1d8906f09920f4c1a3843522a90ad66da86b51b790ace005800f1c250abe09588128063160c14f803112a220cc1c142a98dbe160c2a082918d42136436442818ace17d211cced51d4208e4772427f87f61e5a05ec20f017909d63cc8b490816132a137c56705a1097e2558397071508e609585cc845f001431e421f8b6e0d7462141f5853e1b7c2b0803104de158436f84d1143e061c15741f19ce200346d841e788160fdc2e941c7a1de432c0e341e182562ca20e3c8f115ee30fa0dacdbb07323b220ccc20f08c905c62b082da81b72db41f8881f01b5044e7c585631f5901de03b817100320ab473540778b7e006400980110332044c0fa801100ee06660b88019002239540cc81a78ace39720ccce691cc204ac1d490fd0a96066473584a9115a1aa41d7840b1cb2085c27482f10f5e399a0ccc19904e639ac25484f6833304ac43281d882e3004c72f408b81163eac2b28f58828f051c2b385611f09051e7d585631f11044e13a8f890ad63d62030cf910ac63dfa00cc01100c20064089411784723d542b58f848033018408b80110026006472a81471cb205c419e812b02160de402587f502b6083c10a81990ac239920cccf0508ca35d20b8c0130022006403081171caa39640958f910ac220347ca414780c2045c00880191caa04ac08c81471f0a15844068f88828f004403081171caa158c2b3880f1f5504667b385631ebd045e00980110a963e347cd85610ac63e7c7c081170dc23dca08bc4bf1e7d018672a80610022152c1be87d70b1a003c72e8e5b0f3a218c8334061802215ac72b8e550022159c00c8e6107a243a4734812b10d9006603080110032044e72b810d8aca399207bcf510aca3e6a00cc01100760a3c0eb825f03b60064030854f0b7e0f448698e570ad2450408c8163056205940f780f7173605c413f81ff0c4d022e2b485611ea9006600880611e6a15947a1808b1e76004c79e85691e8e10e479f854f0a96109479c8019051e00ec23d8ba90c5626ca00cd1411e7a3d141a2837506ba0d8c00c820f1ac63bc415485431601022e030801100ef15ac72b40619caa39840f082a68027004400985610ace15a40e3854b00c23d347aa83b30b32044a030c0110a9639542dc85911cb5004e0e380110a963954086814700263e241668f590aca10947d540138022071c72a810d00c2152c03b80110026071c72a810d033201840a3854b0ada16441e488431efa3dbc7ae8f7707661d4c12786cd1dee359c1bb8097022e022c2b78433093242b42228f7880c3051c0304199802204340e38e550a9606640d38f89036a0b320d3c199021a071c72a80130022152c1bc906f00c216447be8f4b1ede15947bb83b3049e147c1e38d671dee05fc11881a714260aa4117854280c306d40304199821a395400881478a9615ac0f38112821b071c72a80110a9606640a38591021a16e47bd410d825620a4407810c828f00443ac81c71caa0664008856303e2051c095837920ca33ac16341f19ef6220c7b541998022152c2c881c71caa04ac0858379114241940cc85b51ef633a40e98ef70c823de20ccc5b51acd004e008854b1caa066425f801300ef15940894013802239540cc84bf0a960acc0088e55038e066425f801300ee152c14081f1043d093e1b1879c83e30df43eb83b30a9616447bd8ddb107215bc0f8849903ca0e3203bc24f0a9601da009c54b056600ec23d825f051e153c2a58ba9056a044c2b59141023207bc0b18171018e17cc3158f7700263dba0f3c56b10fd06660088e55033212fc2b3854b0ac201dc2c8805f1eed06660e380111caa079c0cc812b0a960a4440682cd8b223dea0f8c5911eea024c7bc41998022071c72a81e703e2158c08680a3001e042c10b81991f121e7c7d380931f5e07941b4839b098e35d2086cf6b021a0de20f8c1f1028f042c2b6812b0a960a04025810b042e06647bd8033028d07c6085856d058e04ac1e8885f21a643a43c581f10d2e07946e4816508b2101420583d705d20e3c6f187771bcd0b1e42f8dd883cf11ec0ed803b041e3954095854b03ce164413f86ae83cf076c107812b0ec9071e0088e550a96079c0e342b38ad2044a148c54b050316447ae42758ad2159c7a6424f8a9615ac08942398aca158c7a6421f8b223dda0e9c37920ca171c41241c78b223dca0dac35f06fa217c1e290ef081610142198b3f1bca159472b419f87be0c120cdc3950629044e2c88f4a81e711141988af2812710a401240778b223dba030c85f1bb9017e1d9837d0ade43bc5ff4013880a0cc42034011802621040308e550022032c72c87b5041e0c74888858d05e2002c0f287328023004c0308e550022074c02f83ff1cb201dc049819f1cba399472f83191c75024e11d85e1012501de72e8e61076e200c7328d45033601dc1b187828023018402f88410026)) (q (ReplayFast.packedGroup 6 0xf443078e06807300e4492807e836712ac1ee82a0807300e413c807f03660a0474282511d6907de3ca88f6836701fc25581f70bb606cc15041f78956067e75782a1072e36da03fc03903ee01fc2b38069068a196c06981db033e3b4203fc03903ee09e411f807f01a6076c03483c905e21e4410781ab039609cc2f0827a80ff01a42b185bf06fa0be403f8605034a085c71742f980d20f243c8855b05f22c540e5862f03550be61be80ed04fa01fc30282f900d238bc39a8bcf025901fe0348fe10ffe01fa11fc06904f200e411f80d303b63a2441a8ece847f01a418f8ed100a63b3c11f8eca863f01a40fb82790702153c7448ecf1d8e3b2476590a3063e0e4c139849910b6221a1c2c00d0fed0e060fb834580d23b2403f8311801a36ea13cc0390ad6426c13c831102aa0cc61028ad4863f18a476442f980d238a213cc3910ad604f4090820f0ef2064c2ad80690bf100e6034803904f20be428c8331068a39bc7538e831d3a162c2fa812b04ba17142a5831f070a3a8a1a2c0691f7616e47e7433184f20be41e280691f76003c034834485f30cc413c41ab903a06ac7854279807209e474b81f705023a1475a83811d6d09e61e281f684ef0a340c8827681030e542ea402d8f6a250c13c80810dfe0be4016422386fa0a84111835087bb088c3fb43cf801a21420a4c3cf02910e6e2c1839a879f09b436943c58ad617d21cdc19102060e6c2c94345868a381a1cdc2870f4100e60348039073617a425f8fba873700e4198c92506fa01a43378350807339c401381f700d200e20fbc0691d5500e62fa856b0071068e0d1817882bf057c0fb430f801a0c3a11cc00d0471096e006825a861f0e545a7894a85b7147488d42d3800a1632142c15f050907de11681f681c709cc071423f84fa13da0cfc27d114a072a034c069081a067c034c06907a620c40d1864705a505e61e2839a80d320c40348179033f0cc40cf8423084e43fc20284710ef6111c5188307223505e62c683df0b1a0f5c1e9823f072205e41ee8e4282f3163416d800d02f236ca16dc1791d09028670b859f1c2901a6418806905b608fc05042db80d21e242c883d685ab085c0d2c04b15da0bc2050c06905aa06940508068834b116416d8a1b034a0c3a16ac0690f12164416a858c86ff2bfc1bf40698b1a01a41e783dd0e5e390a1eec00d1b590f3e034858d1a8600146d6406987ba1cbc1ee83cf166201a4213913f08fa13921eec3cf0b1a0f5c1c883dd0b1a05e41efcdb5001a3a5a1eece85001a36ca1ebc58d07ab21cc6a680051b6d0f3e1e7872f07a707c42c642cd9cda003c74241f1859a07c21e7c58d078f08346a380051b610f16004800d1a690e8e6c580051c110e6e6c280051c0505e63fd821502f2012c1e482f10866049439d81db00f60404047899680d3109c5988917214211f40344399873236640068d40873300140048e1a87070e0c6b3800d1a5d0e361c68d97001a34fa1c8c13d038215ac84d906302410e3600280091c310e0e00480051bb50e0613e90a286ff303c7da437583b632421b9c1250095094610b8944823b16040ba8251014a04740de87b680bb0dbc3cc83eb00b90b4e0d181fb22421e240ea82d3048a0c1c03981fb01b90ca603a832886d3049439041f7803e07bc0fb8b80850b0634142434ba0521b1c8134345872a0edc83f842b0bbe0c9a050c56b230211645a680a10786143c18d856b06950cc63c48590816715ac059432f95e61be218dcb4d07010c36141857084db09b4294430b8ad20c2a184c3030fe10b862d482e08607149c38a42d58bee1952133c26705a90be61f083d484a715a433a402781da009a022c00d008907e611881f8817f156c12940a18eae158c1ac80a1017e00a404341e3895e15ba0efc2f91af904b610b82f1162a1b1c29d804b03c6077c16284f5025a125a17cc0051be50bae0138e7485c710f467490dd106d0af62558294856b0f7459c82f4851710e40df424b8956006211cc0030fb20e544a58d01057907d621c843b1e3500ce76780331ca1009e013801880cb15fc35f8064826b12ac06dc3b30add02de1d98878804f07d41848027016e2284003812904960d4400183f10ee61f2406d84270b2210142ac843304722b740b88e9d19d63b6206dc00707e204a47568eb106c6036c0b88eb4816f0d8400380030b5e1efc2198ce50d61009e184833d03ea02dc2c6800f001604d414582b5084e43fc2c88333080a15546e0802708920c0c123c3ed066a21341714027a1fe12cc21384050b22108c123846d065e14f401342b59d5a390c75986b31d2d0a2e2f98ead1c863a5c09582b4826b0cf408584f91b6e109c87f8591066615342aa8dc10a22155414584b3080a091c2368135109a0baa153c0f31d61035e22084b8816f0c240fa80d7001602dc69640d781ae07d41848423093e1a04297810b06a20fc41258773054e177418681711aad0a9e04b839105f2021a06bc1f508460c2455382a70016035c69642a783ea2a9c211830901ae0a9c6a9430d9ab6352c2ee8cea84970ecc12543098fea16340058d2d0016003c0fa80cd033e36da066c00b1b7102de2118587012e127c06b877b0d022264550852f0d4e02dc06640d78216256c06b839108aa0dca06bc33d0216256c06b837708660e441078712860b10cc4ad42f986ba) (ReplayFast.packedGroup 6 0xd42c6810d056500d62c6810d0052105401a805706ad05de01484150ad608940a8c02f005105062fa8e5a80af15ac02b413f859e40fa08cc2310f6904362b5810b030d00d62b580290ece08c42d88189010a1fa42988150805f45042c18191051e250c0d0847a805300bc737803500520c740178119026a36c40f8810d072a050473b835f064e1eec3ea86311d021e7c09f8e78828300a4017839502320b0c6a34035805e39d40a08029805e39c4014820d006900a60178e75023200bc7388177026a23843da820f021a00a4740833906260c1471e4029823200bc09a856503221a8c3da858500520d4c1048195048105de1e3802f1ce205dc73a81c9041b04640178e77026a1ed42f9810d041e39f41068aeb1d0108360178119026a08ac09f86bb0d9614ec73f41c9805e39c40bb8e75006b00bc6a38db1044e1d7401a8e8082ef00bc08c8135021a129c2558e3d05f61adc73f4141924a0432058c6df0616101a01bc7bf0f920d0a014c119005e04d40a38028806b1e4c08c802f026a1ed4086820f100d00be2c681f1005e08342c6800b02320cf41998dc10aca0cbc21380b1080a0d5487f84ff046a11b2017c20d0b1a002c00781191b762ecc5db80351b8e12a419c83af058e0a546d6840b0c16152c01740358b1a002c1068dbb02320cf46d784ab01b6161c6e080370aca09d40c883450053155401a85870aca250c0c88277041205040b185a3226605dc0e480dd0b5600a43b0432d812e0cb432443458412100a115c583032204fc3b64167908609cc1a2413f8aca442c2be894303221ed41cd8277027e0e040b38162836315a411581b0846b1aec11a430b8a4a137c3a4427584ea0c2a1aac5650cf50836106858c821b004403b810c844f108c21385f30b2210143bd854b07de1474113911a806f05342178559006e124c1aa833a865f109c2f983ef065d0e9e4388693220a11d205ec27d095a2ba45ac80bd015d0e461dc87ce86171b7c2c18569061600c42a8860d08ce1d24328883316e1051e2b28b5c8233051c08c8e9882cf05dc1154119828e15ac0348e9b0bea04620a3c1671ce601a40a38331878a0cc20b3c167088636e2043c52b0866021a0b3c10b02cd08260c888e10a7e161c08182770b261ff40b1820922650e0603485a3039214e450689be86ff0d840d943718aca442a1acc4ab079d0d5e00580071a750d561f386f486a7159433d83528493092408d43538b061b7c3b64133887212f4178861102650d1621c8826868310e421d8dd0866301dc00885651e850c7e03b8fac82630d8c09887ec828f051c7dd431586c62232135c3c90f2209f45ac83530be1094610786ab04a106f62b5826b037a2a3a17ec2f9002504d673d81350b1a0ecc2cc800d1be90be625780da826b39c419981351cf50bb605b8076826b39d409a807681b31f243ec87bf01b10bae004836106f241bc1a38ce706510b262038a3d08110a6e471837c84a708ec2408252850316c42c8427988b610220fcc23104ae025c0fc8a1b0b3a13ba13ac555006909be213834084a30754128850884c304bc3e9425183b619ac30b419786fa43bc3b58314802b09440b38197028e1fd401381c3002a06746d5425181de059e3fa81670b1908fe25585f50a960a520cec4a909ce0df414a83ad2196152c0ce41678016051c0e18015067a34cc1e28166832f12fc0cb419d91220d6a0cbc197038600542c6800701de365a0cbc197038600541bf858c832f15ac0a3833d030f17d40b341478b1a048c03481c3002a077a091c7f507a2070c00a80690006002c69d402d802a00b472c4119802201dc08c403386de0b442ff8056802b048c0a3819d0246051c2ae82d10ac60dbc3d5816d09ba00cc034873f074e21ec00a835482ff158c008414782fe00b419e8e55002201dc077814680c301a419e801100ee01820bfc123005a05fc1b787c31cad015e1b78069165e015c1ab417f867a00b40b3c01100ee045a091c02d024616340068dae824700b472d40e3872e097202bc507053614f4245853500ad02ce0ed869e80a703e40b1404f83ce0ff201cc155031e0cc40f7402f8a461762016c02d005e00e2019c69f00c60172017c36f04ea152c542402d80720dbc034802f0ac60b2c65c835905a20b242ac855500663eec8029003005a381c7e7839702ce0bac1d59006806700e4017856305a215542ac836f19720b2c1ac82c9075a01a4016803305d6014c034856f009e12bc0bf405385d615bc02784af042e4142019cfb91fc63f846fc81e502ce20e40058704805b158c16885550a9a0dbc165835901661ed44a181950dfa1aec130802d048100be0348e9b00d200bc01c836f02da0e3c029806906de1f0c744855d05a2153c1b7816d071e09bc1e482a108561fec4218499075a00cc1aa8217214610cc071402f807200bc091802f06de01a41d487d51d12014c1c7848d0f1a1e643a3854b0ab20eb42ff804f154a0a6c0bfc2151035014e02982a0824701a41758e88805f0dbc034856b0a62065c3f285590aaa0eb42838a95078612dc29e83e506e217fc0178b07030e0a6c09f85a705fa048c37782ed041e013e1e4856f0f2212bc0278afb209d048e3a486cb0cba048c0bf83a916a2172c76541b3801a295201cc23f007209441e281b31d05094601c8e96847f00e4034807f9fee))) (q (q (ReplayFast.packedGroup 6 0x3a9a019c1150106043c2c28033206240dc09583d106f2434c4058f7f10220e3c70e819b14ee40cc0b281ec8067020c2b1836f165e00cc1688cb908ba0b2c2aa83ad00c20a8c19a838f07121f4485581e3027f412c82681e11c61048e0918e9a822b043c089c1490b19043e041810f022600b408a85550092086c800903b208e1acc79241158106043c089802d022a12a40a883b706fa42ac865815d009204ac09f8b2921ca389421e8dca82a3020c0878113005a04542b0802d06fa432c872843307a212a40018011001609ac7024115a08240ec1e8812b21a62ca47134113821e020c0898555222200cc10d810b0229044e08780830226054401981771c46038c81e417789520574095837d21960edc402819902ee04fe09f8f1e82ef12a407181770d560dd4712419982ba042c0bfc86708c9057681c870f1c3d05460ac85610157004428b84a9063a20441d7837d07a20f242b7838f09920f2c3a690cb21d2217432b80ab15d21a0c219847309e6199c330820f0d961a3c37b91550d56209481c4113821e020c08581130066045681d9049208e04ac25280a303323c92019c5630065044e2df811309560454820870f1c4d0456255856106de2cbc65c843308ba0b2c1d682a3066a0e3c5418386821f020c087811502a2155435c87f502b905463fa821f095205440aecd9b1b3a361c27e8d9e82a300546c6870f1a6904560878083022a155409887f5043636446d08da91b4a05443598d608297228c82a41158106043c104821f09521584085814b06fa1f5c86580a902fe031441b8879081610cc1d6826b1b1e362c6c38d8d02561b5413486ab022a28da087c08302ba082411285550262043c6d08da91b4a36ac0a8812b094a3582112c0830412087c254837d0b1a432c00584e7052a439469c83ad0a9610cc1ad417f82fe35a210fcda71b4a0f4409590d316523502104c7f50105044e089801082bb05642b08739002212ac0ae81df08160824106c81106fa0e3c865833521ca1c042198667041e0d44051800b1a7908266d3870f1a81057625580070e8a0bd41ed815d03b61d2c0eb827303cd07e600587f683e70af400c41bb837611920f6c555043e1d820f2c2bd1a89077e255858a81c3079407041d184363b8a02ec36f012e17fc02e41c9800a0ad20b3c08302ce3b446dd819b1cbd059e0b3855d057a39aa0e0ceef1ca60b8c735418986f206241e441ab8b7638ea0d0cf250ff640020cdc39710210626862906f0ca5061e43281d082ef012c2e8820f0a0105a6083810503b6059430d41678aba086a0adc1c3035505261ab81de8033006418f413580260b32075c57f115d00560768014818f0704009409380263ee2041c0c71cea03ac0418135012639e209ac0c71cea01a473980831cee17cc2228af31ce2126421983930716420c5724083818e39d4041869507a5020e73c80c71cea020c73881f10b65020e0098e6d01d6031c73a8e7d0d0a01a473981350b7e2fbc2c8842721fe39dc24c80831cde0a842b7812d071e0eb40a48e7e8107031c73a80eb00d239cc09a8e771cfa0a3c2f28083055239fa0a9c60f006d03ae74080eb018e39d472a84af05420e3c0a9826f1ce1054e0638e7500d239cc73b837d0ed60de4837819b1b6103ae73c8e55095e056a063c1671ce2031c0a980eb1cf2009420587691b6103ae0b38e710bb63952063c0eb1cfa059c73880c71ce639fc21c88f306be39da075ce7d02ce39c420880131cda031c739813502a6092c36f85611cee0d7c4798687086638f43cb910d091e03ac132820f0bb21ee46a34167818e39cc1e490c502ce39fc21c88371ca9059e0638e7302a60f24862813504961f9c01840c7818e0f4a0a9c1531d0212a4738837d0fae252c6d8415b8e1e36c20a9ce81021e097473c83971b6104c62aa813082a30b2c3e7839107760db419b41498c120cd2098c39f085a0cea08cc21702b620f43c787e30f8a059c85840cd86fa43bc1a383210a91032e0f9877280e30f242a48819094610cc13f40498026025c1748148807716ec72a402f86c61bca014c003006d004e0178131002600a40348e73026a032c038402f802600a4017803b1cea01a47398071026900ee0668029046615a40178013023205440ec804908a6056442c803b06d6287a0a8c4151f9104660658028819b00a400980cb026900be014825707ea00a4066802f002639fc1fa80cd1ce2395408c8e3d087a3a0457487eb0c1e36c208cc119005104c606680131cea054474081311ce6004c0148119067238f2098c177019b004c09a8e731cea004c19840c7847e3952009c02904ae004c1e9403580be3ac2009c035005201c40668013005200d40348281018e391472982fd1c99033634a8034802700d434a8029006a004c038c02f0199004e03880130b1a002c01a805f1b81004e01a8013005201a47618ebd1d7e031c7628131095e3b041d486ab21fa22b2098c069026103362b2888500d206442c2816902a60334202416980d210240ee82c8819b14cc06641319102054c5b4404984660764204804902d1031e2f980c6819b135425d850303d900d61e980350b1a002c6dd83c7001600a412b8029019a0cf401481f90682188c6e0410d849e3b1a066c7b5128606442c2822d0a860a0c15881d680af3b4c6aa8ee102623b7a01ac58d019a) (ReplayFast.packedGroup 6 0xd2c1cb80a11c3101de78d8f131e32085c363405d8066000c02e8557128a08548888e431c9a1094724405d8066017403d835f10ae014403b8e4a80f701ec14d858c80f73cac79684110c3e0c9419f842080ef1c0c71a405d8b0e01dc10a83c905e21cec3c890c503b6017203bc0031c8501260b88f168067161c001810b009201dc2ab8175014a25145228109041e085c0ed8071029e00cc0d78793164a09ea03bc0490b0e01ec03b811910ae38dc028c35f00a2169203bc07700f7000c03c85e700063ad203cd0232042085c09940498b0e000c08580490aae05d405289450212083c0ed8071185606bc13d827303961e4c1ea835080e3025c04280a6809301c403b835f0f3a215c6e080491b8501de7698ed70e863982038c00306fa1f5c7578db704be396a037c809036e29040f7406d8b0e0a34371804080c3085408887730ee21cf4865879100bb10ec03d88a707fa2d64047840b093209cc037816b0d49015e2ca85770d5219ac4c140078ab6001a028c32507ee18a2024c41100e1010614886a680670e341a84007842e0d9c21c81f70816211c3d84003800e009c001801d8b2215740414003800e009c04182ab00063a6c2ae82ab057a3962001c01d0005006e26790f30189000e00182ab005a006c2ae80330b1a0af471780051b4500ce6ba82d31bd100762ae82d4802b286c16e895a8007005408580070612006c155855d0b0e20240018a41036e07bc146803307a21fec0fb8f22800715741e881f70006367c0028e248037001c2ae91370ace005400d82bd1d71006e0d391368033039c0824015800e009c04182ab0aba005400c83031482161c40481b703de0a340198e9b0312390200cc015000e009c04182ab0aba006200ac007004e020c155855d0216161c404801b060629040db81ef051a00740198243002a011c37380cf05cd0056003802701060aac2ae880900360c0c52081b703de00740858587051a00cc1218299067a0f0400a80411d963b3c0ad8ec71d9a0ecc0b0404181e212ac06d8ee68067025c0f587fd0da6282c0b1401d851a161c2ae86e3123e1a848b484b70d9214b427f869f128a175c5d1401b800e009c041868502161fc400d801d0b7e00cc7678ec71d9a302c0964033800e009c041855d01e200546e281c91ab500760858007004e020c2ae833d0ada44da00dc01b1b760b4c6a8401b800e009c041855d053e006c2558e651a8a093c730401b800e009c041855d0529006674d8db51a96072472c40159cd203c472f401181920b9a003c0070d86001c2138407080a13fc21985910aaa126403480830976136c26b806d066a076c1ae888d06f20edc150815d101642ac095801d0af203d4020858f1c41001e08580070612001c0768167021600540088ec8802b157440480a50262160434f817503d20e7413686c5015207ec271811d01be26f402381ef029e09ec0168491065a0b5c39182d90d0608f400a846b0d1a173c28940158ac207743324011800e03b40b3855d03a1001e0418007002a00440a6835d1d9600641bc906f12163ae200cc1ff024500463e5838f04ba15640f94007800e00447688019216e1f5400d80571d71006e030881110fa2a9200cc083002a001c2218e2a8023044c003c019010600540088007005a006c1e487910066012418c8e9907b23b02024c2ad1c8900ce0198e4c800f0edc855804906f241941be80070d2e0b046a540499c82393c0708d4280671e4486290e50876410c1ec8ffe803300cc0088015010600642548051216e01241e4874b0faa431402e831921ca3aec051820f00f2076403b8273015d01767228057802e01da028c19d09520f248628e4d059e439421d904502b20a542a585550155006600a8ee900923b1485b87d5016e0062024c23f00ed00ce0088015010600cc3fa8d431ab2355c18c81371a9e356c1db8567100a1ce42ee8d5504a2012a019c7f51ab900460418033002201243fa8d5080230054019808302160144068805d06f20df41e884650ada004483287d721a6083c39c813f154a2094026405191423542019c015010600cc0248050806700cc041810b00ae034402e817e80af020c00a805186fa1f5c3fa80511a9e0bb46ab4051847e01dc6b840079aa604a40038ed70b9a3a72019c01500660cf402684e71db500ce00a80830066017402684e7207500ce3fa8d52802b020c00a80330ab20534888835d00a23b1c0958379101615ec3ad8ece80a31f2c1c7825d029a0d742ac911103fe0cf42df805102560bfc0e04051a016343c82b84390172085c0e38c3f024e1e4c42287c5194642c432590c5058a113402840338066020c2218dba80670054041803300ae043c19c804901de1fda087c3c70fed015e02b80490037006c753812b021e1634359800b1c71043e6e981cf1e65015e02b83d121a6357477684191d4d015e805814b1b4900ce00a80830066015c087833d02160454051820f08ca0ce40d58e50822b12a41458ed8821f03442c6833901df002c6d6405781de1fd402b855503c9015e02b80e31a5903be0ac8561002222840ef840b041900ce041858d0016371a00dc4431c65005604180330ab207fc888801500363ff4077903480371f2c1c7825d03fe400481d90490256085c713800b0035005601981ff0106048c2ac9111002a07fc3e5838f04ba)) (q (ReplayFast.packedGroup 6 0x13c430c402b80ea208a000c05b0001001e2ad80428003000c00380010aae00ac75b8db71d5e066c72d4001800600ac74b803300560004003800307a21fec8748e43003201140928ceb1d6900ae01583851b6900ae019800100d2001c001810b005a01242ab802b009608542c6800d1bba2bac713404b809e3c92024c007000201a401680330096017406981db0ff6012202ec033005a012c003800100d21fec0d0804f9b963be40cd8f1e8097001c00080690032011409283d121d233ac761404987a2068425a8ef8805b00b4024402b8a9a01a404b802b06ee019c03587fd028a41e402281eb0e2e0212024c033000e00040248043901221540c5804280930f4487487fb009206dc003804b02ea160405280d309c604940388ceb0d163942025c37d0ed60f443ca87fb0092001c02581650212076c027834f0c1e374a027ceff1b920afc77e404b9b5a393c72987511c950126404806f0002001c0858097003207ac06e8045024a099c025820f042e286c05384330b0a16943119052808b09e4383845b0a0a41da021c4290b5900ce00183d6805b012400040158c060f041f94001800e000c085804f002a011400081fb03ae07540a1807705120c3412240018006001c0008015009e01140168ff7203a3c444b8827d1ee100b600180011d2e0054027802d0006001c000855b008a155c039804306fa432c1fe843b00650056027806f00ba07ec00a405d80060004755800100063a5c000804f000e000c021837d00ba162c865809708160ff4043877a80bb000c3fd8e42809f013c02dc1fb00b9013e0008003009e36541698e12809f013c2ab800700060004076807900860f441be805b0b1a162c3a790cb03b60e641c183fd04fa079a03cc71b0e32038c7fd40739e2a3c6477b86d71e39013e00180011d56000c02b80030002001c021800700060f441be858d034a016c2c5874f21960e0c0ed81c5009d016e1e8858d0f2a0e641a78382802b041c1448125030d000600083110b1900060018015000207ec02d814300ee075c144864e80b707ec039854b03ae075414180dd04c6016c011807d063501ce0fd880900a21f1c0114001802a000c016800080bb075c0ea82890506083c06e807303de05bc1b981008047008c06e4051840209b40834015802a001c0018051008a01e40fe805d054101e61be858d001a238c6d6401580a2001c00a81fd04450056037837d0b1a003447180cd1b5a10cc00a4077860e027406e40458a9a025c015806b008a1ff4242852d20ea256a015c0970a9a03f407f802b014e1c8c0b140718c0e1edc29b821d0079014600180018b1a00041c1402f8952096a011c91b05ed001e0748023005e001c001837d0ed61f5c028805d00d20e2c24c840708160cac036c00d1b7101460348ea8805f008c0178007009301740cb8037847236f2017c0031d2e001c0118071000e156c2ab80ed000616fc34286bd18023acc7578db70e1e04b424c80b11d69008e01180070846202405d8061226e01a4085802f1b723aec1ca83651a9e01bc023828d0ada1b8c0368679169500be011800700d20122011c0070846202405d806100d200bc028805f00ee2a246da8e9d1d460a7c023800d06be00dc75280231a9501de2118809017601840018077053e011c0d180791c1a383c69a8e0906c20364011c72b004501e61ca8ba70cfe362a03bd0090572382a028c02f00063a5a017c0070846202405d8061005e014402388730fed014602f8ed500a23702030c4290f0d00be0038003021601c414f8061008e3ab475a8eb3005e3532023c8090b0e29040378047051a1b9c13d804080e3000c01a4023869a04bc205829d004501862148af3041618d405f893d0e1501460068152800f03a40288007000601fa028c0e9000e01441be802d000605e41a8405782f21632028c057000e014442a8e991d3a39647518db506be00343a040519d3e014474c40578006001c74b405180a23a72003c057000d01761c9808080af000c2c681c3005a0f52022c097056e01ac03384e110dd001e0018007008a40343168e1c808b001c00180450066015c030800d00ba215438a83691e3d01864928ddc80bb003402e80a5024a1c8479083591df101764928f8280af176c3168ddc80673c3c10a89451c2200cc80840458092042c02b805d10aa24d4105807702ca102c0308e21072a0112030c5db0b92377202ec58700ba01840ba862d1c4610444a282bb041e01c469c40618c5a388202ec5db1bba176c1268f8680af18b470f404980063aa2019c70f09563dba003c00700063aac01988571b7500ce003862d1c51001e2c3803310aa24d438a820b02ca049402e8061000e1ea40228dcd00a2373a003c58704161c540928061000e24d40b288550c16000c03c8f1b1e2a156c02b87fb00920de203cc003198a407c6608f131c2a10ec0e6867300f20e5c0448479079a0ec424d915480af0edc2f788031042015a03cc2150196044202ec715126a156c0858077081605bc08581a50a92083c2198a1b00b901de1058c53017d0116006804507c50176136814e8067070c001810b00660174235824300ee01e410a843b128a0e9403d8aa90b1a0d7c191871080f3070c03c8945042e06e442b8f2e80f3161c03d811900a23cc203bc1c30216090c0fa8077042a25141d280791552) (q (ReplayFast.packedGroup 6 0x3a2c18a824f086610e47478e9300623a5402e8e8d01c636ca02ec555006a3a241be82bd0eba375a027c0351d123a4c743843906fa432c017c8371cad005e01a8e89047e395a000c00900860004753819b1b69000600084af04fa005c31b85d1004d005e000827d095e005c2df8013010600d40fc90a307522bac2b785f10e9643f410983b122120e9c0564001800200240098083005e00d2000c0170012000401a856506fa06446e3909b0eba357200bc009002e013c77483b306fa1e6c21590ef1d6e0e3c23f816c809f005c31b8027006e12bc13e85d0806f010c0048ea705f23a8200bc009002e03cc01b884b1dd1005e00980350106002401383a90faa005c32c802f897e00ba00bc04300123a9c00b8ea0809300041e940438086012400180348093004c3618043808600d40098259008600d40af80128087000404183b7215607c402e8ead10be36f2014c36106c63ab2013c00b1d9a00a402180270002157474881930e1a0b9476085691dca21ac77540278052370c0058ecd0026020c74880271dda038c10d85551dbd010e6e182d31ab1002e6e1800b1dbe0024776819b1ccd002e2c680290aaa370c005800501063564000817514123a42014c0291d8201a402140298052010e0218eb280533acc76b8029001a370a021cecd0bd2399a01ac0351d0a002474a80691d0e3a2c1af8db30092395a01ac6951d1a43fc24c870f1b6500766a78ea905763aea004c00900261b0c2c68069003a01b4754401d80be0024009803510a615a400e8edd00861574758877d1da9010e400859100773ac46ab86251db900d600e800900261b0c01a8009003a004c361803b00be3b5201dc01300d216642d28029076621cc021813d06ed00de2f982a6803b007401b801d0012160c0098029007221ca00ec00900260dc42ae8709003a12640cf401d80260dc42ae85831d5a159487d8eb30e1202c42048eb508661b1c18a820f07423532004c00900d200ec7438423003a3a1421390ff0d2a10142598333089208f41238e8e803b00ec745803b001201a4743801d0b3200ec03483ad030a088200ec03b00d23a1c3be8e8c801301a401d8e871d263a2c0048e9106fa16341bc90ef10160074742835f05d632c403585fb1a91007600e803b001636ca004c5f300763a2c7428089026a00242ad8d49009e082c3ef408980d200ec0148e86810f04f40834085948a020600f807300ff007c03f827b0f9a133203fc19104f501f63e1801280b7040c03a830700b6289a03dc3070132037203ac18d020607bc114807480f3016c08240779cc2397473387d31cd101d62b281030272048202dc55700b500f62ab81750f7a00f2039c28709a500e600f80c70082152c01c909a8083031c09e80a5003e28243bf815502ae07bc08d82df0e2a0102033d1410509016e09c817b156500860c08020808f155c400403b8002016a017c0031d6d003e0078003001e00bc2a585bf00760af408b403b805e15942b0800f0a9600ea01fc2bd1cad00ee3708e92805f16342b2802f001e152c7a7803b1bf200146c182ab06123f3c0238fe704fa060c1e888110e9e00fa01dc565005e1634049800b1bf100be001800f8ac200bc000807300ea003c7e0901b07a2028c86982171fee0acc02e400f80e600bc000800f0c16158c2b0803b202a3f1c6698cd5004e40bc7bd84ad058d00ee0178067007601cc01780271d6d00ee03a8073005e003c2b183d121d200ec09581d319d601da01dc00100763efa03bcf5d0b763fd203ac073005e00042b185612046403c7e18027204a3dcc2dd901680e701cc017405b804e020a017c5630aca3a1c017805b001e16fc03a8439011501d603a85610aca01dc03c88571bfe223c70040798aca375c00683950f3e213c20580251ea501de2df80f680eb15947a5405b8aca00bc2f48e84801f016c007802f8aca3a22007c05b001e00bc2b085651faa10e47e987f91afe01d416686dd1e9501d62b2854b008e12247eb402f8ac2159401780750aca1584017807700f215842b28e9280f310e41ca831680ef003403acdfb01aa37fa017c5610aca3fc47f4835f107a1f0483f81b31bf9003e2b2805b0ac63f440178fdf0aca158c7ed84110ac23f747ec80751f6e003c2b98d811e9a0fe478481bb06ba1d0203ac5650ac63f6c2b08fdd1fb2152c0238d8105e62bb4061402f8aca016c2b18fd11fb610440178df680b7158c2b08565000201cc03a80771f7e403c80a9013025612942748f0f1fea016c409835d037501de03985610aca158c03a800100f240ac7e28439004e40b403b87e315d23de203bc07900e600047e290210256158481585650ac601d4837906507d230fc674807680f301cc2b085650ac601d403c80011f86009c8128561204616ec7b940798002020c03985611d6a04ac2b285610ac601cc03a80d704c21fb403bc07306ba00042b185610aca35340dd8e4280eb00048068fc1202e406c80c80d71e2201d41ae83630376365203ac0011f820abc80b4073800216e4041406f8f4e2bdc409406b9d26025471f40678002020a02ec12b113e028a02dc8a11b250116027855b02f6081c022404f828a080a026ce0b1a6a093c704404b9d860a7c75f40458aae0112024c4af061d01160f7817b0359010e72684411dcd00ce1a38349009a0d7c56e8d4c805b) (ReplayFast.packedGroup 6 0x300920002001c0030003005c00680050002001c0068005001201ec00b801f03de037400e801b031e08dc4688097013609c4891854b021243040ba800b130602d417f86c1002a08f43748010801700340028017003e002403d81ef031e23442a582370236049489180dd012e006c000800b06fa009c15e80771a89002e004800501ba025c1eb4009802e00340028009060e449406e854b0a390026002800d002e00242a58809010e008a004c00b002e003400280010046001e0048808800b00040038017001a007c100820503de063c0fd820b004a00142a7856b0026003c0ed800d002e0f241788791041e072c08d827300a5003e544856f0ede003a009c017031e003400f807317a6058c16f80f90235003e28c8f6c800b003400b801b031e076c84d80c1023e083c09280fd226e004c2c682f107460edc401801900fa0d740078579000a0a5c11f8d8880332a242b781fd0ede1464026822f1aed004e1788056800f005c006801f040208140f78709005d00060068017000207ec00c88608003005c0068025003e004c000854b0a9a15740058007128606443da802d027603ec07e81630a8e0bda005c00d0d3a005a000c013002e003401282a5005e00042a787631002001e02f803a8003005c006801f004a0a94017860300d20f0400086c3084600840158015093e1a02000c069001a005c01282a5005e004c003800b0052021c0004029801a005c01282a5005e063c0ed80f90236083c17880371cb1002e0068007002e01a401282a5005e004c504800180520004005402f802e16140ca4025801a005c00f81750aae215438480d3004a29140408070802b0e9402a837b002900b600b800d01ca16140c8876d003a05cc0b1828702fa08442044013801a01a40098db8805700344048051004a1b0c1d2801700d2007c2c380730846008405d805506f6008c030847107e62ddc20e8058804b003400b81750aae2154042802480271b0c03482391d510036009801680030df40008d550eba36fa000c3b710060f2440c80011b5e39946a28e6b005617bc1b18e5b0af2049400640299d763b4c0008e60804f36ec3ae8d50804300e4009401d80ea004a00dc01f0ad2130a007ce0d1c1e204c70440098026156c00780090526007400780130ab615742a584310a3a0b6c24a84008013003c009855b004e15742a5801d0012006c7548ead1a9a0c54010843304760ed444c86688013004c2ae80091d563b1c75c8873036a1702010c37d21de006c7548ead1a9a390c1b1861c803b007c0d8817315a9006e1be876b0039003e009854b08ee004c2ad80270a96006c007802110e60952010c0130aba152c0a0400f8026156c013855d06fa1dac00e8ea91d6a003c6a6401d90e6104438e84ed0039006e009855d001235447558ec7036a0d9200cc639010d003e2ae8018801b15740b440098026002442a80268013004c2ab800f067a0034004813d008e021c5048569132e018c04b8405013e1272004c00d0012182c00780210026007c2c0803d003600a4170802480530cf41ea837d21de00cc219802d0052182c00483290816024200dcd571a5a0ecc215838f072a07a46a6400d801e0cf4010800d005e004c00d855700623b2c0868d5080630df410d8d5d0eba371a017c02f0025006e009801b005f04f4052402d9d6235341278eac8037003c1ea801b1a9a00a41be800f1d5643bc3948c3f068e187475a843304a6390a00dc00f06fa1dac00d8d5106fe36ea00dc4ed0e39003e3058021001e06f400d8013004b155c0ba85810b2d006e009856b0cb5003e009800f0ad2011c2c68d4f000a36e2007cec30c16004c2ab8ebb075219b41e4874b0f2243140078e99224a19f400d8e45043209cc03f400f9d863aec33680211d7e004c0218eb9001e3b141de843d0982391200dc0210026006c75f8237004a002476283bd0d9a10cc046889905ae397413e8aee804b3ae40078ec5017a3972010c7090025006e2ab912502f601e200cc029077d003e009800d001e011c03385bf0aae3ae474c8ebb0032051c025802705de016c722400d8afe004c2ab890f00190066754801b0039003600680131d72006475480b3001a3ae400c8ea91d76004c7618557005e049409d806f053218cc0134019863a006c00e80130aae021c01081db005a009a006c025003200c401a800d06be3b62006c01b1b8a00341944035803612f2010c0130d7e155c022813d010e031c18080650042092200dc40b0822006a018cecf1d8e0d7c0098557076e200c0178125027a204c2bc8873004e17b42e0838f01d500be0528012803300bc0188ecf1d8e0df487780130aae093c28f8d510032391a018c02f00623ad400985571db20624728824f1ab6006609e8018806310e42bf80130aae00c4756831500823532018c02f002610e43f98557136500be7658ee7005e3ac400985570dc100be3268ed4804b15fc0d48012803700940134017802e3a143168db2802f005c2ac8035007e3a2200bc027002e3a1c02e80351d1200bc74a84a91cae0cf402780351d120df43eb83c9218a182c0df8515018a006c2198e3f0816286c04b80d10f5900be19e804f006a3a241e490c500d600c4219802e80d700d4744837d0fae3a3c05b8e5680bb352474380351d12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32620 : (runProg 6 (evenMask 217) (s32620,get4 s32620 0) p32620).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4517 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 12] [63] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [63] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [63] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6669 := (m.poolC false [51, 60] [15] 0 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h3 h7 h9 h37 h50 h51 h53 h57 h69 h74 h85 h116 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s32620 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3759,Z7704,(R u1 Z6 1)⟩,⟨(R u74 Z1347 74),Z5309,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z6129 u7 7) u71 71),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R Z2887 u116 116),(R Z6970 u70 70),(R Z2887 u116 116),(R Z2887 u116 116)⟩⟩,⟨⟨Z548,Z4101,Z548,Z548⟩,⟨(R Z1488 u21 21),Z5572,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u48 Z2260 48),Z6398,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3103 u116 116),(R (R Z7094 u7 7) u71 71),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4788,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1645 96),Z5773,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2429 112),Z6648,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7303 u77 77),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z1169 u7 7) u21 21),Z5136,(R (R Z1169 u7 7) u21 21),(R (R Z1169 u7 7) u21 21)⟩,⟨(R Z1870 u116 116),Z5934,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u113 (R u85 Z2714 85) 113),Z6809,(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩,⟨Z3533,(R (R Z7455 u77 77) u116 116),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z161,Z3810,(R Z7756 u116 116),Z161⟩,⟨Z1383,Z5388,Z1383,Z1383⟩,⟨Z2168,(R (R Z6162 u7 7) u71 71),Z2168,Z2168⟩,⟨Z2986,(R Z7004 u70 70),Z2986,Z2986⟩⟩,⟨⟨Z616,Z4417,Z616,Z616⟩,⟨(R u32 Z1532 32),Z5651,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2305,Z6442,Z2305,Z2305⟩,⟨(R Z3153 u121 121),(R (R Z7124 u7 7) u71 71),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z4910,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1727,Z5803,Z1727,Z1727⟩,⟨(R u48 Z2466 48),Z6696,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3337,Z7367,Z3337,Z3337⟩⟩,⟨⟨(R u32 Z1212 32),Z5167,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z1971 u101 101),Z6002,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨Z2769,Z6855,Z2769,Z2769⟩,⟨Z3589,(R (R Z7478 u77 77) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z266,Z3854,Z7790,Z266⟩,⟨Z1409,Z5415,Z1409,Z1409⟩,⟨Z2209,Z6290,Z2209,Z2209⟩,⟨Z3009,(R (R Z7057 u7 7) u71 71),Z3009,Z3009⟩⟩,⟨⟨Z737,Z4617,Z737,Z737⟩,⟨(R u32 Z1574 32),Z5704,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2349 48),(R Z6545 u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3190,(R (R Z7142 u7 7) u71 71),Z3190,Z3190⟩⟩,⟨⟨Z1023,Z5057,Z1023,Z1023⟩,⟨(R (R Z1786 u33 33) u51 51),Z5828,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2483 112),(R Z6730 u70 70),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3433,(R Z7406 u77 77),Z3433,Z3433⟩⟩,⟨⟨Z1250,Z5217,Z1250,Z1250⟩,⟨(R (R Z2026 u71 71) u101 101),(R Z6048 u70 70),(R (R Z2026 u71 71) u101 101),(R (R Z2026 u71 71) u101 101)⟩,⟨Z2795,(R (R (R Z6897 u7 7) u70 70) u71 71),Z2795,Z2795⟩,⟨Z3642,Z7524,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u74 Z498 74),Z3874,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1444 96),Z5497,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2234,(R (R Z6328 u77 77) u116 116),Z2234,Z2234⟩,⟨(R Z3046 u121 121),(R (R (R (R Z7076 u7 7) u71 71) u77 77) u116 116),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4721,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1606 96),Z5744,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2387 112),(R Z6578 u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3249,(R (R Z7165 u7 7) u71 71),Z3249,Z3249⟩⟩,⟨⟨(R u85 (R u69 Z1088 69) 85),Z5077,(R u85 (R u69 Z1088 69) 85),(R u85 (R u69 Z1088 69) 85)⟩,⟨Z1822,Z5859,Z1822,Z1822⟩,⟨(R u113 Z2612 113),Z6778,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3467,(R Z7437 u77 77),Z3467,Z3467⟩⟩,⟨⟨Z1312,Z5264,Z1312,Z1312⟩,⟨(R u112 Z2061 112),(R Z6096 u70 70),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2834,(R (R (R Z6940 u70 70) u77 77) u116 116),Z2834,Z2834⟩,⟨Z3697,Z7613,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3763,(R Z7719 u116 116),(R u1 Z39 1)⟩,⟨(R u74 Z1352 74),Z5360,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R Z6136 u7 7) u71 71),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R Z2892 u116 116),(R (R Z6986 u70 70) u116 116),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨(R Z561 u73 73),Z4233,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u85 Z1503 85),Z5580,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u112 Z2274 112),Z6412,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3109,(R (R Z7100 u7 7) u71 71),Z3109,Z3109⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4848,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1649 96),Z5780,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2433 112),(R Z6660 u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3319,Z7323,Z3319,Z3319⟩⟩,⟨⟨(R u85 Z1175 85),Z5140,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53),(R Z5956 u70 70),(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53)⟩,⟨Z2734,Z6832,Z2734,Z2734⟩,⟨Z3539,(R Z7459 u77 77),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z187,Z3826,Z7761,Z187⟩,⟨Z1394,Z5394,Z1394,Z1394⟩,⟨(R u74 Z2172 74),Z6250,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2990,(R (R Z7016 u70 70) u116 116),Z2990,Z2990⟩⟩,⟨⟨Z634,Z4493,Z634,Z634⟩,⟨(R u96 Z1546 96),Z5674,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u37 Z2312 37),Z6498,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3158,(R (R Z7128 u7 7) u71 71),Z3158,Z3158⟩⟩,⟨⟨Z992,Z4926,Z992,Z992⟩,⟨(R (R Z1736 u33 33) u50 50),Z5811,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2471 48),Z6708,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3357,Z7382,Z3357,Z3357⟩⟩,⟨⟨(R u32 Z1219 32),Z5178,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z1975 u70 70) u101 101),Z6012,(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨Z2775,Z6882,Z2775,Z2775⟩,⟨Z3614,(R Z7482 u77 77),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z365,Z3858,Z7796,Z365⟩,⟨Z1413,Z5452,Z1413,Z1413⟩,⟨Z2218,(R Z6295 u77 77),Z2218,Z2218⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R Z7062 u7 7) u71 71) u116 116),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z769,Z4641,Z769,Z769⟩,⟨(R u32 Z1578 32),Z5713,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2359 48),Z6550,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3210,(R (R Z7153 u7 7) u71 71),Z3210,Z3210⟩⟩,⟨⟨(R Z1037 u116 116),Z5061,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5832,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R Z6735 u7 7) u71 71),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3439,(R Z7410 u77 77),Z3439,Z3439⟩⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z5236,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2030,(R Z6062 u70 70),Z2030,Z2030⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z6917 u70 70) u77 77),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3651,Z7532,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3878,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1451 96),Z5526,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2238,(R Z6346 u77 77),Z2238,Z2238⟩,⟨(R Z3051 u121 121),(R (R (R Z7080 u7 7) u71 71) u77 77),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4739,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u32 Z1627 32),Z5748,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2401,Z6592,Z2401,Z2401⟩,⟨Z3253,(R (R Z7169 u7 7) u71 71),Z3253,Z3253⟩⟩,⟨⟨(R Z1116 u21 21),Z5097,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1844,Z5863,Z1844,Z1844⟩,⟨(R u113 Z2616 113),(R Z6784 u77 77),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3495,(R Z7441 u77 77),Z3495,Z3495⟩⟩,⟨⟨(R Z1328 u10 10),Z5272,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u112 Z2070 112),(R (R Z6108 u7 7) u71 71),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2838,(R (R Z6944 u70 70) u77 77),Z2838,Z2838⟩,⟨Z3704,(R Z7620 u116 116),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3769,Z7736,Z141⟩,⟨Z1362,Z5369,Z1362,Z1362⟩,⟨Z2144,(R (R (R Z6146 u7 7) u71 71) u116 116),Z2144,Z2144⟩,⟨Z2962,(R Z6992 u70 70),Z2962,Z2962⟩⟩,⟨⟨(R Z588 u10 10),Z4337,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R Z1515 u77 77),Z5597,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u112 Z2281 112),Z6424,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7104 u7 7) u71 71),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4876,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u96 Z1653 96),Z5786,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2437 112),(R Z6670 u116 116),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3323,Z7355,Z3323,Z3323⟩⟩,⟨⟨(R u85 Z1187 85),Z5144,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1927 37),(R Z5971 u77 77),(R u37 Z1927 37),(R u37 Z1927 37)⟩,⟨Z2754,Z6838,Z2754,Z2754⟩,⟨Z3559,(R Z7470 u77 77),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3830,(R Z7776 u116 116),(R (R Z191 u66 66) u67 67)⟩,⟨Z1400,Z5407,Z1400,Z1400⟩,⟨Z2183,(R Z6270 u116 116),Z2183,Z2183⟩,⟨(R Z2994 u121 121),(R Z7021 u70 70),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z671,Z4533,Z671,Z671⟩,⟨(R u96 Z1556 96),Z5683,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2327,(R Z6512 u116 116),Z2327,Z2327⟩,⟨Z3167,(R (R Z7133 u7 7) u71 71),Z3167,Z3167⟩⟩,⟨⟨Z1005,Z4941,Z1005,Z1005⟩,⟨Z1752,Z5815,Z1752,Z1752⟩,⟨(R u112 Z2475 112),(R Z6717 u70 70),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3393,Z7390,Z3393,Z3393⟩⟩,⟨⟨(R u96 Z1235 96),Z5185,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u37 Z1988 37),Z6024,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨Z2780,(R (R (R Z6887 u7 7) u70 70) u71 71),Z2780,Z2780⟩,⟨Z3618,(R Z7487 u77 77),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z378 u7 7),Z3862,Z7832,(R Z378 u7 7)⟩,⟨(R u32 Z1420 32),Z5473,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2226,(R Z6307 u77 77),Z2226,Z2226⟩,⟨Z3032,(R (R Z7066 u7 7) u71 71),Z3032,Z3032⟩⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z4685,(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨(R u32 Z1582 32),Z5728,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2363 48),Z6560,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3224,(R (R Z7157 u7 7) u71 71),Z3224,Z3224⟩⟩,⟨⟨(R Z1041 u116 116),Z5065,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1808,Z5837,Z1808,Z1808⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R Z6741 u7 7) u71 71),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨Z3452,(R (R Z7417 u77 77) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5253,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u48 Z2039 48),(R Z6074 u70 70),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2821,(R Z6930 u70 70),Z2821,Z2821⟩,⟨Z3661,Z7588,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z512,Z3882,Z512,Z512⟩,⟨(R u96 Z1458 96),Z5541,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2242,Z6360,Z2242,Z2242⟩,⟨Z3067,(R (R Z7085 u7 7) u71 71),Z3067,Z3067⟩⟩,⟨⟨(R Z905 u50 50),Z4757,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u32 Z1632 32),Z5757,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2405 48),(R Z6632 u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3262,(R Z7293 u77 77),Z3262,Z3262⟩⟩,⟨⟨(R u85 Z1125 85),Z5111,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1851,Z5867,Z1851,Z1851⟩,⟨Z2646,(R Z6789 u77 77),Z2646,Z2646⟩,⟨Z3503,(R Z7446 u77 77),Z3503,Z3503⟩⟩,⟨⟨(R Z1333 u10 10),Z5292,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2076 112),(R (R Z6114 u7 7) u71 71),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2843,(R Z6949 u70 70),Z2843,Z2843⟩,⟨Z3710,Z7630,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨Z157,Z3793,Z7751,Z157⟩,⟨Z1376,Z5374,Z1376,Z1376⟩,⟨(R Z2162 u10 10),(R (R Z6154 u7 7) u71 71),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6999 u70 70),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z594 74),Z4389,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u32 Z1522 32),Z5624,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,Z6433,Z2295,Z2295⟩,⟨Z3145,(R (R Z7119 u7 7) u71 71),Z3145,Z3145⟩⟩,⟨⟨Z980,Z4903,Z980,Z980⟩,⟨(R u96 Z1657 96),Z5794,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2461 48),Z6684,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3328,Z7359,Z3328,Z3328⟩⟩,⟨⟨Z1201,Z5152,Z1201,Z1201⟩,⟨Z1943,Z5990,Z1943,Z1943⟩,⟨(R (R Z2759 u50 50) u53 53),Z6847,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3566,(R (R Z7474 u77 77) u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z261,Z3847,(R Z7782 u116 116),Z261⟩,⟨Z1404,Z5411,Z1404,Z1404⟩,⟨Z2203,Z6278,Z2203,Z2203⟩,⟨Z2998,(R Z7035 u70 70),Z2998,Z2998⟩⟩,⟨⟨(R Z697 u10 10),Z4601,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1560 96),Z5696,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2344 u77 77),Z6528,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3181,(R (R Z7138 u7 7) u71 71),Z3181,Z3181⟩⟩,⟨⟨Z1016,Z5028,Z1016,Z1016⟩,⟨(R (R Z1762 u66 66) u97 97),Z5824,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2479 112),(R Z6722 u70 70),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3399,(R Z7401 u77 77),Z3399,Z3399⟩⟩,⟨⟨(R u96 Z1242 96),Z5197,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2009,(R (R (R Z6032 u7 7) u70 70) u71 71),Z2009,Z2009⟩,⟨Z2784,(R (R (R Z6892 u7 7) u70 70) u71 71),Z2784,Z2784⟩,⟨Z3633,Z7494,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z3868,(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨(R u32 Z1430 32),Z5480,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2230,(R Z6321 u77 77),Z2230,Z2230⟩,⟨Z3042,(R (R (R Z7071 u7 7) u71 71) u77 77),Z3042,Z3042⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4701,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1602 96),Z5738,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2377 112),Z6566,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3234,(R (R (R Z7161 u7 7) u71 71) u116 116),Z3234,Z3234⟩⟩,⟨⟨(R u85 Z1077 85),Z5069,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R (R Z1815 u67 67) u97 97),Z5852,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u113 Z2556 113),(R (R Z6745 u7 7) u71 71),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3458,(R Z7421 u77 77),Z3458,Z3458⟩⟩,⟨⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5260,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R u48 Z2047 48),(R Z6088 u70 70),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2828,(R (R Z6935 u70 70) u77 77),Z2828,Z2828⟩,⟨Z3670,(R Z7599 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z531,Z3886,Z531,Z531⟩,⟨Z1476,Z5561,Z1476,Z1476⟩,⟨(R u48 Z2253 48),Z6384,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3081,(R (R Z7090 u7 7) u71 71),Z3081,Z3081⟩⟩,⟨⟨Z920,Z4774,Z920,Z920⟩,⟨(R u32 Z1640 32),Z5764,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2409 48),Z6640,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7298 u77 77),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1134,Z5122,Z1134,Z1134⟩,⟨Z1866,Z5872,Z1866,Z1866⟩,⟨(R (R Z2651 u50 50) u51 51),Z6793,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3510,(R Z7450 u77 77),Z3510,Z3510⟩⟩,⟨⟨(R u74 Z1339 74),Z5303,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6119 u7 7) u71 71),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2866,(R Z6964 u70 70),Z2866,Z2866⟩,⟨Z3719,Z7692,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),Z3760,Z7713,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33)⟩,⟨Z1348,Z5312,Z1348,Z1348⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z6130 u7 7) u71 71),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R Z2888 u116 116),(R Z6982 u70 70),(R Z2888 u116 116),(R Z2888 u116 116)⟩⟩,⟨⟨Z557,Z4153,Z557,Z557⟩,⟨(R u85 Z1497 85),Z5574,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u48 Z2261 48),Z6400,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3104 u116 116),(R (R Z7096 u7 7) u71 71),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R Z931 u81 81),Z4794,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1646 96),Z5777,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2430 112),Z6650,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7304 u77 77),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z1170 u21 21),Z5137,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1873 37),Z5942,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u113 Z2718 113),Z6811,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3534,(R Z7456 u77 77),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3813,(R Z7757 u116 116),(R Z165 u3 3)⟩,⟨Z1388,Z5389,Z1388,Z1388⟩,⟨(R u74 Z2169 74),(R (R Z6164 u7 7) u71 71),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2987,(R Z7006 u70 70),Z2987,Z2987⟩⟩,⟨⟨Z621,Z4433,Z621,Z621⟩,⟨(R u32 Z1533 32),Z5658,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u37 Z2306 37),Z6444,(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨(R Z3154 u121 121),(R (R Z7125 u7 7) u71 71),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z4915,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1730,Z5805,Z1730,Z1730⟩,⟨(R u48 Z2467 48),Z6698,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3339,Z7368,Z3339,Z3339⟩⟩,⟨⟨(R u32 Z1215 32),Z5170,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z1972 u70 70) u101 101),Z6004,(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨Z2771,Z6867,Z2771,Z2771⟩,⟨Z3591,(R Z7479 u77 77),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z267,Z3855,Z7791,Z267⟩,⟨Z1410,Z5416,Z1410,Z1410⟩,⟨Z2212,Z6292,Z2212,Z2212⟩,⟨Z3018,(R (R Z7058 u7 7) u71 71),Z3018,Z3018⟩⟩,⟨⟨Z740,Z4625,Z740,Z740⟩,⟨(R u32 Z1575 32),Z5706,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2350 48),(R Z6546 u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3206,(R (R Z7143 u7 7) u71 71),Z3206,Z3206⟩⟩,⟨⟨Z1027,Z5058,Z1027,Z1027⟩,⟨(R (R Z1787 u3 3) u33 33),Z5829,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2484 112),(R (R Z6732 u7 7) u71 71),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3434,(R Z7407 u77 77),Z3434,Z3434⟩⟩,⟨⟨Z1254,Z5220,Z1254,Z1254⟩,⟨(R (R Z2027 u71 71) u101 101),(R Z6050 u70 70),(R (R Z2027 u71 71) u101 101),(R (R Z2027 u71 71) u101 101)⟩,⟨Z2796,(R (R (R Z6898 u7 7) u70 70) u71 71),Z2796,Z2796⟩,⟨Z3644,(R Z7525 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u74 Z501 74),Z3875,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1445 96),Z5501,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2235,(R Z6332 u77 77),Z2235,Z2235⟩,⟨(R Z3047 u121 121),(R (R (R Z7077 u7 7) u71 71) u77 77),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4725,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1607 96),Z5745,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2388 112),(R Z6580 u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3250,(R (R Z7166 u7 7) u71 71),Z3250,Z3250⟩⟩,⟨⟨(R u85 (R Z1090 u81 81) 85),Z5083,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨Z1828,Z5860,Z1828,Z1828⟩,⟨(R u113 Z2613 113),(R Z6779 u77 77),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3488,(R (R Z7438 u77 77) u116 116),Z3488,Z3488⟩⟩,⟨⟨Z1314,Z5265,Z1314,Z1314⟩,⟨(R u112 Z2064 112),(R Z6098 u70 70),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2835,(R (R Z6941 u70 70) u77 77),Z2835,Z2835⟩,⟨Z3699,Z7615,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3764,(R Z7722 u116 116),(R u1 Z41 1)⟩,⟨(R u74 Z1353 74),Z5362,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2136,(R (R Z6141 u7 7) u71 71),Z2136,Z2136⟩,⟨Z2946,(R Z6988 u70 70),Z2946,Z2946⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4285,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1505,Z5583,Z1505,Z1505⟩,⟨(R u112 Z2275 112),Z6414,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3115,(R (R (R Z7101 u7 7) u71 71) u116 116),Z3115,Z3115⟩⟩,⟨⟨Z936,Z4854,Z936,Z936⟩,⟨(R u96 Z1650 96),Z5782,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2434 112),(R Z6664 u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3320,Z7325,Z3320,Z3320⟩⟩,⟨⟨(R u85 Z1178 85),Z5141,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53),(R (R Z5958 u7 7) u71 71),(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53)⟩,⟨Z2748,(R Z6833 u116 116),Z2748,Z2748⟩,⟨Z3540,(R Z7460 u77 77),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3827,Z7766,(R (R Z188 u66 66) u67 67)⟩,⟨Z1395,Z5397,Z1395,Z1395⟩,⟨(R u74 Z2177 74),Z6252,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2991,(R Z7018 u70 70),Z2991,Z2991⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4505,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1547 96),Z5678,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u37 Z2313 37),Z6500,(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3163,(R (R Z7130 u7 7) u71 71),Z3163,Z3163⟩⟩,⟨⟨Z993,Z4927,Z993,Z993⟩,⟨(R (R Z1737 u33 33) u50 50),Z5812,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2472 112),Z6712,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3359,(R Z7383 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u32 Z1221 32),Z5181,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z1976 u70 70),Z6018,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z2776,Z6883,Z2776,Z2776⟩,⟨Z3615,(R Z7484 u77 77),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z366,Z3859,(R Z7822 u116 116),Z366⟩,⟨(R u32 Z1414 32),Z5453,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2219,(R Z6296 u77 77),Z2219,Z2219⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7063 u7 7) u71 71),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z4645,(R (R Z771 u71 71) u77 77),(R (R Z771 u71 71) u77 77)⟩,⟨(R u32 Z1579 32),Z5720,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2360 48),Z6552,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3211,(R (R Z7154 u7 7) u71 71),Z3211,Z3211⟩⟩,⟨⟨(R Z1038 u116 116),Z5062,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1796,Z5833,Z1796,Z1796⟩,⟨(R u113 Z2506 113),(R (R Z6737 u7 7) u71 71),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3445,(R Z7413 u77 77),Z3445,Z3445⟩⟩,⟨⟨(R (R Z1279 u9 9) u57 57),Z5242,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u48 Z2032 48),(R Z6064 u70 70),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6923 u70 70),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3653,Z7551,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3879,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1452 96),Z5529,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2239,(R Z6348 u77 77),Z2239,Z2239⟩,⟨Z3052,(R (R (R Z7081 u7 7) u71 71) u77 77),Z3052,Z3052⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4745,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u32 Z1628 32),Z5749,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2402 48),Z6596,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3254,(R (R Z7170 u7 7) u71 71),Z3254,Z3254⟩⟩,⟨⟨(R Z1117 u21 21),Z5100,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z1845,Z5864,Z1845,Z1845⟩,⟨(R u113 Z2617 113),(R Z6786 u77 77),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3496,(R Z7442 u77 77),Z3496,Z3496⟩⟩,⟨⟨Z1329,Z5280,Z1329,Z1329⟩,⟨(R u112 Z2071 112),(R (R (R Z6110 u7 7) u71 71) u77 77),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2839,(R (R Z6945 u70 70) u77 77),Z2839,Z2839⟩,⟨Z3706,Z7623,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z3771,Z7738,Z152⟩,⟨Z1371,Z5370,Z1371,Z1371⟩,⟨(R Z2159 u10 10),(R (R (R Z6148 u7 7) u71 71) u116 116),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2965,(R Z6994 u70 70),Z2965,Z2965⟩⟩,⟨⟨Z590,Z4349,Z590,Z590⟩,⟨Z1519,Z5603,Z1519,Z1519⟩,⟨(R u112 Z2285 112),(R Z6426 u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7105 u7 7) u71 71),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4892,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u96 Z1654 96),Z5787,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2453,(R Z6672 u116 116),Z2453,Z2453⟩,⟨Z3325,(R Z7356 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u85 Z1189 85),Z5145,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z1930 37),Z5974,(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨(R (R Z2755 u50 50) u53 53),Z6839,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3560,(R Z7471 u77 77),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3831,Z7777,(R Z193 u66 66)⟩,⟨Z1401,Z5408,Z1401,Z1401⟩,⟨Z2189,(R Z6272 u116 116),Z2189,Z2189⟩,⟨(R Z2995 u121 121),(R (R Z7026 u70 70) u116 116),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z679,Z4569,Z679,Z679⟩,⟨(R u96 Z1557 96),Z5684,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2333,Z6516,Z2333,Z2333⟩,⟨Z3175,(R (R Z7134 u7 7) u71 71),Z3175,Z3175⟩⟩,⟨⟨Z1010,Z4947,Z1010,Z1010⟩,⟨(R Z1759 u97 97),Z5816,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2476 112),(R Z6718 u70 70),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3394,Z7396,Z3394,Z3394⟩⟩,⟨⟨(R u96 Z1236 96),Z5186,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u37 Z1989 37),(R (R (R Z6029 u7 7) u70 70) u71 71),(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨Z2781,(R (R (R Z6888 u7 7) u70 70) u71 71),Z2781,Z2781⟩,⟨Z3619,(R Z7488 u77 77),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z379,Z3863,(R Z7838 u116 116),Z379⟩,⟨(R u32 Z1424 32),Z5476,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2227,(R Z6312 u77 77),Z2227,Z2227⟩,⟨Z3033,(R (R Z7067 u7 7) u71 71),Z3033,Z3033⟩⟩,⟨⟨(R Z775 u71 71),Z4689,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u96 Z1599 96),Z5730,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2364 48),Z6561,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3225,(R (R (R Z7158 u7 7) u71 71) u116 116),Z3225,Z3225⟩⟩,⟨⟨(R u85 Z1070 85),Z5066,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1812 u97 97),Z5841,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2553 113),(R (R (R Z6742 u7 7) u71 71) u116 116),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3454,(R Z7418 u77 77),Z3454,Z3454⟩⟩,⟨⟨(R (R Z1302 u81 81) u121 121),Z5257,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u48 Z2041 48),(R Z6076 u70 70),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2822,(R Z6931 u70 70),Z2822,Z2822⟩,⟨Z3663,(R Z7591 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z518,Z3883,Z518,Z518⟩,⟨Z1466,Z5543,Z1466,Z1466⟩,⟨(R u48 Z2243 48),Z6364,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3075,(R (R Z7086 u7 7) u71 71),Z3075,Z3075⟩⟩,⟨⟨(R Z906 u50 50),Z4763,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u32 Z1633 32),Z5758,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2406 48),Z6634,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3264,(R Z7294 u77 77),Z3264,Z3264⟩⟩,⟨⟨(R u85 Z1126 85),Z5113,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1857,Z5869,Z1857,Z1857⟩,⟨Z2647,(R Z6790 u77 77),Z2647,Z2647⟩,⟨Z3505,(R (R Z7447 u77 77) u116 116),Z3505,Z3505⟩⟩,⟨⟨Z1335,Z5293,Z1335,Z1335⟩,⟨Z2079,(R (R Z6115 u7 7) u71 71),Z2079,Z2079⟩,⟨Z2852,(R Z6952 u70 70),Z2852,Z2852⟩,⟨Z3713,Z7631,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3794,Z7752,Z158⟩,⟨Z1380,Z5381,Z1380,Z1380⟩,⟨Z2164,(R (R Z6156 u7 7) u71 71),Z2164,Z2164⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7000 u70 70),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z595 74),Z4397,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u32 Z1523 32),Z5629,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u37 Z2300 37),Z6436,(R u37 Z2300 37),(R u37 Z2300 37)⟩,⟨Z3147,(R (R Z7121 u7 7) u71 71),Z3147,Z3147⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4904,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1658 96),Z5798,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2462 48),Z6686,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3331,Z7360,Z3331,Z3331⟩⟩,⟨⟨(R u32 Z1203 32),Z5160,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1950,Z5992,Z1950,Z1950⟩,⟨Z2763,(R Z6850 u116 116),Z2763,Z2763⟩,⟨Z3572,(R (R Z7475 u77 77) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z262,Z3848,(R Z7786 u116 116),Z262⟩,⟨Z1406,Z5412,Z1406,Z1406⟩,⟨Z2204,Z6282,Z2204,Z2204⟩,⟨Z2999,(R (R (R Z7053 u7 7) u71 71) u77 77),Z2999,Z2999⟩⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z4605,(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨(R u96 Z1561 96),Z5697,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R (R Z2345 u77 77) u101 101),Z6532,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3182,(R (R (R Z7139 u7 7) u71 71) u116 116),Z3182,Z3182⟩⟩,⟨⟨Z1017,Z5045,Z1017,Z1017⟩,⟨(R (R Z1763 u66 66) u97 97),Z5825,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2480 112),(R Z6724 u70 70),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3427,(R Z7402 u77 77),Z3427,Z3427⟩⟩,⟨⟨(R u96 Z1244 96),Z5203,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2020,(R Z6040 u70 70),Z2020,Z2020⟩,⟨Z2785,(R (R (R Z6894 u7 7) u70 70) u71 71),Z2785,Z2785⟩,⟨Z3635,Z7515,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z404 u71 71),Z3869,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨(R u32 Z1431 32),Z5481,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2231,(R Z6322 u77 77),Z2231,Z2231⟩,⟨Z3043,(R (R (R Z7072 u7 7) u71 71) u77 77),Z3043,Z3043⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4705,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1603 96),Z5741,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2378 112),Z6568,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3235,(R (R (R Z7162 u7 7) u71 71) u116 116),Z3235,Z3235⟩⟩,⟨⟨(R u85 (R u69 Z1078 69) 85),Z5070,(R u85 (R u69 Z1078 69) 85),(R u85 (R u69 Z1078 69) 85)⟩,⟨(R (R Z1817 u67 67) u97 97),Z5854,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u113 Z2557 113),(R (R Z6746 u7 7) u71 71),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3460,(R Z7422 u77 77),Z3460,Z3460⟩⟩,⟨⟨Z1307,Z5261,Z1307,Z1307⟩,⟨(R u48 Z2048 48),(R Z6090 u70 70),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2830,(R (R Z6936 u70 70) u77 77),Z2830,Z2830⟩,⟨Z3675,Z7602,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R Z536 u3 3) u9 9),Z4013,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1482,Z5562,Z1482,Z1482⟩,⟨(R u48 Z2254 48),Z6388,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3099 u116 116),(R (R Z7091 u7 7) u71 71),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z922,Z4775,Z922,Z922⟩,⟨(R u32 Z1642 32),Z5765,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2410 48),Z6642,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7300 u77 77),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1139,Z5127,Z1139,Z1139⟩,⟨(R Z1867 u116 116),(R Z5879 u70 70),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6796,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3512,(R Z7451 u77 77),Z3512,Z3512⟩⟩,⟨⟨(R u74 Z1341 74),Z5304,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6120 u7 7) u71 71),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2869,(R (R Z6965 u70 70) u116 116),Z2869,Z2869⟩,⟨Z3724,Z7696,Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3761,Z7715,(R u1 Z36 1)⟩,⟨(R u74 Z1350 74),Z5326,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R Z6132 u7 7) u71 71),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z2890,(R Z6983 u70 70),Z2890,Z2890⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4169,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1499,Z5576,Z1499,Z1499⟩,⟨(R u112 Z2269 112),Z6408,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3105,(R (R Z7097 u7 7) u71 71),Z3105,Z3105⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4843,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1647 96),Z5778,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2431 112),Z6652,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3317,(R Z7305 u77 77),Z3317,Z3317⟩⟩,⟨⟨(R (R Z1172 u7 7) u21 21),Z5138,(R (R Z1172 u7 7) u21 21),(R (R Z1172 u7 7) u21 21)⟩,⟨(R (R u37 (R Z1892 u33 33) 37) u53 53),Z5951,(R (R u37 (R Z1892 u33 33) 37) u53 53),(R (R u37 (R Z1892 u33 33) 37) u53 53)⟩,⟨(R u113 (R u85 Z2720 85) 113),Z6829,(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩,⟨Z3536,(R Z7457 u77 77),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z185,Z3821,(R Z7758 u116 116),Z185⟩,⟨Z1389,Z5391,Z1389,Z1389⟩,⟨Z2170,(R (R Z6168 u7 7) u71 71),Z2170,Z2170⟩,⟨Z2988,(R Z7007 u70 70),Z2988,Z2988⟩⟩,⟨⟨Z622,Z4449,Z622,Z622⟩,⟨(R u32 Z1534 32),Z5661,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u37 Z2310 37),Z6446,(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨(R Z3156 u121 121),(R (R Z7126 u7 7) u71 71),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z989,Z4916,Z989,Z989⟩,⟨(R (R Z1733 u33 33) u50 50),Z5807,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2468 48),Z6700,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3351,Z7369,Z3351,Z3351⟩⟩,⟨⟨(R u32 Z1216 32),Z5172,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z1973 u70 70) u101 101),(R Z6006 u116 116),(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨Z2773,(R Z6873 u116 116),Z2773,Z2773⟩,⟨Z3596,(R Z7480 u77 77),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3856,Z7792,(R Z272 u5 5)⟩,⟨Z1411,Z5417,Z1411,Z1411⟩,⟨Z2214,(R Z6293 u77 77),Z2214,Z2214⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7059 u7 7) u71 71),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z743,Z4629,Z743,Z743⟩,⟨(R u32 Z1576 32),Z5707,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2351 48),(R Z6547 u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3207,(R (R Z7144 u7 7) u71 71),Z3207,Z3207⟩⟩,⟨⟨Z1029,Z5059,Z1029,Z1029⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5830,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2485 112),(R (R (R Z6733 u7 7) u71 71) u77 77),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3436,(R Z7408 u77 77),Z3436,Z3436⟩⟩,⟨⟨Z1255,Z5224,Z1255,Z1255⟩,⟨(R Z2028 u71 71),(R Z6058 u70 70),(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨Z2797,(R (R (R Z6899 u7 7) u70 70) u71 71),Z2797,Z2797⟩,⟨Z3647,Z7528,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u74 Z504 74),Z3876,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1446 96),Z5505,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2236,(R Z6336 u77 77),Z2236,Z2236⟩,⟨(R Z3048 u121 121),(R (R (R Z7078 u7 7) u71 71) u77 77),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4734,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1608 96),Z5746,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2389 112),Z6584,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3251,(R (R Z7167 u7 7) u71 71),Z3251,Z3251⟩⟩,⟨⟨Z1095,Z5091,Z1095,Z1095⟩,⟨Z1834,Z5861,Z1834,Z1834⟩,⟨(R u113 Z2614 113),(R Z6782 u77 77),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3489,(R Z7439 u77 77),Z3489,Z3489⟩⟩,⟨⟨Z1316,Z5266,Z1316,Z1316⟩,⟨(R u112 Z2065 112),(R Z6100 u70 70),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2836,(R (R Z6942 u70 70) u77 77),Z2836,Z2836⟩,⟨Z3701,Z7616,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3765,Z7734,(R u1 Z42 1)⟩,⟨Z1355,Z5363,Z1355,Z1355⟩,⟨Z2139,(R (R Z6142 u7 7) u71 71),Z2139,Z2139⟩,⟨Z2958,(R Z6989 u70 70),Z2958,Z2958⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4293,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u85 Z1507 85),Z5585,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2279 112),Z6416,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3121,(R (R Z7102 u7 7) u71 71),Z3121,Z3121⟩⟩,⟨⟨(R Z958 u51 51),Z4871,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u96 Z1651 96),Z5784,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2435 112),(R Z6668 u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3321,Z7346,Z3321,Z3321⟩⟩,⟨⟨Z1181,Z5142,Z1181,Z1181⟩,⟨(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53),(R (R Z5960 u7 7) u71 71),(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53)⟩,⟨Z2749,Z6834,Z2749,Z2749⟩,⟨Z3542,(R (R Z7468 u77 77) u116 116),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3828,Z7767,(R (R Z189 u66 66) u67 67)⟩,⟨Z1397,Z5399,Z1397,Z1397⟩,⟨(R u74 Z2180 74),Z6260,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2992,(R Z7019 u70 70),Z2992,Z2992⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4509,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1548 96),Z5679,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2314,Z6506,Z2314,Z2314⟩,⟨Z3164,(R (R (R Z7131 u7 7) u71 71) u116 116),Z3164,Z3164⟩⟩,⟨⟨Z996,Z4931,Z996,Z996⟩,⟨Z1749,Z5813,Z1749,Z1749⟩,⟨(R u112 Z2473 112),(R (R (R Z6713 u7 7) u70 70) u71 71),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3372,(R Z7385 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u96 Z1229 96),Z5183,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1977,Z6020,Z1977,Z1977⟩,⟨Z2777,(R (R (R Z6885 u7 7) u70 70) u71 71),Z2777,Z2777⟩,⟨Z3616,(R Z7485 u77 77),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z372,Z3860,Z7826,Z372⟩,⟨(R u32 Z1418 32),Z5459,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2223,(R Z6298 u77 77),Z2223,Z2223⟩,⟨Z3030,(R (R Z7064 u7 7) u71 71),Z3030,Z3030⟩⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z4673,(R (R Z772 u71 71) u77 77),(R (R Z772 u71 71) u77 77)⟩,⟨(R u32 Z1580 32),Z5726,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2361 48),Z6554,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3222,(R (R Z7155 u7 7) u71 71),Z3222,Z3222⟩⟩,⟨⟨(R Z1039 u116 116),Z5063,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1797,Z5835,Z1797,Z1797⟩,⟨(R u113 Z2507 113),(R (R Z6738 u7 7) u71 71),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3447,(R Z7414 u77 77),Z3447,Z3447⟩⟩,⟨⟨(R (R Z1280 u9 9) u57 57),Z5247,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u48 Z2035 48),(R Z6066 u70 70),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2818,(R (R Z6926 u70 70) u116 116),Z2818,Z2818⟩,⟨Z3656,Z7562,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3880,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1456 96),Z5537,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2240,Z6350,Z2240,Z2240⟩,⟨Z3054,(R (R Z7082 u7 7) u71 71),Z3054,Z3054⟩⟩,⟨⟨Z883,Z4751,Z883,Z883⟩,⟨(R u32 Z1629 32),Z5750,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2403 48),Z6600,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3260,(R (R Z7171 u7 7) u71 71),Z3260,Z3260⟩⟩,⟨⟨(R Z1119 u21 21),Z5104,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1846,Z5865,Z1846,Z1846⟩,⟨(R Z2626 u116 116),(R (R Z6787 u77 77) u116 116),(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3498,(R Z7443 u77 77),Z3498,Z3498⟩⟩,⟨⟨(R Z1330 u10 10),Z5287,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2073 112),(R (R (R Z6112 u7 7) u71 71) u77 77),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2840,(R Z6946 u70 70),Z2840,Z2840⟩,⟨Z3707,Z7626,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨Z154,Z3773,Z7739,Z154⟩,⟨Z1374,Z5371,Z1374,Z1374⟩,⟨(R Z2160 u10 10),(R (R Z6150 u7 7) u71 71),(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z6995 u70 70) u116 116),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z591 u10 10),Z4353,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1520 32),Z5621,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2286 112),(R Z6428 u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7106 u7 7) u71 71),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z967,Z4893,Z967,Z967⟩,⟨(R u96 Z1655 96),Z5788,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2456 48),Z6676,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3326,Z7357,Z3326,Z3326⟩⟩,⟨⟨Z1192,Z5146,Z1192,Z1192⟩,⟨(R u37 Z1931 37),Z5980,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨(R (R Z2756 u50 50) u53 53),Z6841,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3561,(R Z7472 u77 77),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z258,Z3832,Z7780,Z258⟩,⟨Z1402,Z5409,Z1402,Z1402⟩,⟨Z2191,Z6274,Z2191,Z2191⟩,⟨(R Z2996 u121 121),(R Z7028 u70 70),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z680,Z4577,Z680,Z680⟩,⟨(R u96 Z1558 96),Z5687,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2342 u101 101),Z6520,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3179,(R (R Z7135 u7 7) u71 71),Z3179,Z3179⟩⟩,⟨⟨Z1011,Z5001,Z1011,Z1011⟩,⟨(R (R Z1760 u66 66) u97 97),Z5817,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2477 112),(R Z6720 u70 70),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3395,(R Z7398 u77 77),Z3395,Z3395⟩⟩,⟨⟨(R u96 Z1238 96),Z5189,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1994,(R (R (R Z6030 u7 7) u70 70) u71 71),Z1994,Z1994⟩,⟨Z2782,(R (R (R Z6890 u7 7) u70 70) u71 71),Z2782,Z2782⟩,⟨Z3620,Z7491,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u71 71),Z3864,(R Z7841 u116 116),(R (R Z400 u70 70) u71 71)⟩,⟨(R u32 Z1425 32),Z5478,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2228,(R Z6314 u77 77),Z2228,Z2228⟩,⟨Z3034,(R (R (R Z7068 u7 7) u71 71) u77 77),Z3034,Z3034⟩⟩,⟨⟨Z777,Z4693,Z777,Z777⟩,⟨(R u96 Z1600 96),Z5731,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2375 112),Z6563,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3229,(R (R (R Z7159 u7 7) u71 71) u116 116),Z3229,Z3229⟩⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),Z5067,(R u85 (R u69 Z1071 69) 85),(R u85 (R u69 Z1071 69) 85)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5842,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u113 Z2554 113),(R (R Z6743 u7 7) u71 71),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3455,(R Z7419 u77 77),Z3455,Z3455⟩⟩,⟨⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5258,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R u48 Z2044 48),(R (R Z6080 u70 70) u116 116),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2823,(R (R Z6932 u70 70) u77 77),Z2823,Z2823⟩,⟨Z3665,Z7595,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z519,Z3884,Z519,Z519⟩,⟨Z1472,Z5547,Z1472,Z1472⟩,⟨(R u48 Z2248 48),(R Z6378 u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3077,(R (R Z7088 u7 7) u71 71),Z3077,Z3077⟩⟩,⟨⟨(R Z907 u50 50),Z4768,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u32 Z1636 32),Z5760,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2407 48),Z6636,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7296 u77 77),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u85 Z1128 85),Z5114,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1859,Z5870,Z1859,Z1859⟩,⟨Z2648,(R Z6791 u77 77),Z2648,Z2648⟩,⟨Z3506,(R Z7448 u77 77),Z3506,Z3506⟩⟩,⟨⟨(R u74 Z1336 74),Z5298,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2083,(R (R Z6116 u7 7) u71 71),Z2083,Z2083⟩,⟨Z2864,(R (R Z6953 u70 70) u116 116),Z2864,Z2864⟩,⟨Z3715,Z7688,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3799,Z7753,Z159⟩,⟨Z1381,Z5386,Z1381,Z1381⟩,⟨(R u74 Z2166 74),(R (R Z6158 u7 7) u71 71),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2984,(R Z7002 u70 70),Z2984,Z2984⟩⟩,⟨⟨(R u74 Z605 74),Z4401,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1530 32),Z5647,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2302,Z6438,Z2302,Z2302⟩,⟨Z3151,(R (R (R Z7122 u7 7) u71 71) u116 116),Z3151,Z3151⟩⟩,⟨⟨(R Z984 u81 81),Z4905,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1712,Z5799,Z1712,Z1712⟩,⟨(R u48 Z2463 48),Z6688,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3333,Z7361,Z3333,Z3333⟩⟩,⟨⟨(R u32 Z1209 32),Z5164,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1962,Z5994,Z1962,Z1962⟩,⟨Z2764,Z6853,Z2764,Z2764⟩,⟨Z3575,(R (R Z7476 u77 77) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z263,Z3850,Z7788,Z263⟩,⟨Z1407,Z5413,Z1407,Z1407⟩,⟨Z2205,Z6284,Z2205,Z2205⟩,⟨Z3005,(R (R Z7054 u7 7) u71 71),Z3005,Z3005⟩⟩,⟨⟨Z724,Z4609,Z724,Z724⟩,⟨Z1570,Z5700,Z1570,Z1570⟩,⟨(R (R Z2346 u77 77) u101 101),Z6534,(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3184,(R (R Z7140 u7 7) u71 71),Z3184,Z3184⟩⟩,⟨⟨Z1018,Z5053,Z1018,Z1018⟩,⟨Z1765,Z5826,Z1765,Z1765⟩,⟨(R u112 Z2481 112),(R (R Z6725 u70 70) u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3428,(R Z7404 u77 77),Z3428,Z3428⟩⟩,⟨⟨(R u96 Z1245 96),Z5211,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2024 u101 101),(R (R Z6044 u70 70) u77 77),(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨Z2786,(R (R (R (R Z6895 u7 7) u70 70) u71 71) u116 116),Z2786,Z2786⟩,⟨Z3639,Z7517,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z405 u70 70),Z3870,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u32 Z1432 32),Z5486,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2232,(R Z6324 u77 77),Z2232,Z2232⟩,⟨Z3044,(R (R (R Z7073 u7 7) u71 71) u77 77),Z3044,Z3044⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4713,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1604 96),Z5742,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2385 112),Z6574,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3236,(R (R Z7163 u7 7) u71 71),Z3236,Z3236⟩⟩,⟨⟨(R u85 (R u69 Z1082 69) 85),Z5071,(R u85 (R u69 Z1082 69) 85),(R u85 (R u69 Z1082 69) 85)⟩,⟨Z1818,Z5855,Z1818,Z1818⟩,⟨(R u113 Z2558 113),(R (R Z6747 u7 7) u71 71),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3462,(R Z7434 u77 77),Z3462,Z3462⟩⟩,⟨⟨Z1309,Z5262,Z1309,Z1309⟩,⟨(R u48 Z2050 48),(R Z6092 u70 70),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2831,(R (R Z6937 u70 70) u77 77),Z2831,Z2831⟩,⟨Z3680,Z7603,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z544,Z4029,Z544,Z544⟩,⟨Z1485,Z5563,Z1485,Z1485⟩,⟨(R u48 Z2255 48),Z6392,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3100 u116 116),(R (R Z7092 u7 7) u71 71),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z924,Z4778,Z924,Z924⟩,⟨(R u96 Z1643 96),Z5766,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2411 48),Z6644,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7301 u77 77) u116 116),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z1147 u70 70),Z5132,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R Z1868 u116 116),(R (R Z5883 u7 7) u71 71),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u113 Z2708 113),Z6799,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3515,(R Z7452 u77 77),Z3515,Z3515⟩⟩,⟨⟨Z1342,Z5305,Z1342,Z1342⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6126 u7 7) u71 71),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2870,(R Z6968 u70 70),Z2870,Z2870⟩,⟨Z3756,Z7698,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3762,Z7717,(R u1 Z38 1)⟩,⟨Z1351,Z5351,Z1351,Z1351⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R Z6134 u7 7) u71 71),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨(R Z2891 u116 116),(R Z6985 u70 70),(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4181,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u85 Z1501 85),Z5577,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2273 112),Z6410,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3108,(R (R Z7098 u7 7) u71 71),Z3108,Z3108⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4847,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1648 96),Z5779,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2432 112),(R Z6656 u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3318,(R Z7306 u77 77),Z3318,Z3318⟩⟩,⟨⟨(R Z1173 u7 7),Z5139,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u37 (R (R Z1893 u5 5) u33 33) 37),(R Z5954 u70 70),(R u37 (R (R Z1893 u5 5) u33 33) 37),(R u37 (R (R Z1893 u5 5) u33 33) 37)⟩,⟨(R u113 (R u85 Z2725 85) 113),Z6830,(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩,⟨Z3538,(R Z7458 u77 77),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z186,Z3823,Z7760,Z186⟩,⟨Z1390,Z5393,Z1390,Z1390⟩,⟨(R u74 Z2171 74),Z6244,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2989,(R Z7008 u70 70),Z2989,Z2989⟩⟩,⟨⟨Z628,Z4477,Z628,Z628⟩,⟨(R u32 Z1535 32),Z5671,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2311,Z6448,Z2311,Z2311⟩,⟨(R Z3157 u121 121),(R (R Z7127 u7 7) u71 71),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z990,Z4921,Z990,Z990⟩,⟨(R (R Z1735 u33 33) u50 50),Z5809,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2469 48),Z6704,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3352,Z7381,Z3352,Z3352⟩⟩,⟨⟨(R u32 Z1218 32),Z5173,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z1974 u70 70) u101 101),(R Z6008 u116 116),(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨Z2774,Z6877,Z2774,Z2774⟩,⟨Z3613,(R Z7481 u77 77),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z353,Z3857,Z7795,Z353⟩,⟨Z1412,Z5429,Z1412,Z1412⟩,⟨Z2217,(R Z6294 u77 77),Z2217,Z2217⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7061 u7 7) u71 71),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z749 u7 7),Z4633,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R u32 Z1577 32),Z5712,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2352 48),(R Z6548 u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3208,(R (R (R Z7152 u7 7) u71 71) u116 116),Z3208,Z3208⟩⟩,⟨⟨Z1036,Z5060,Z1036,Z1036⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5831,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2487 112),(R (R Z6734 u7 7) u71 71),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3437,(R Z7409 u77 77),Z3437,Z3437⟩⟩,⟨⟨(R Z1275 u9 9),Z5230,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R (R Z2029 u71 71) u101 101),(R Z6060 u70 70),(R (R Z2029 u71 71) u101 101),(R (R Z2029 u71 71) u101 101)⟩,⟨Z2807,(R (R (R Z6900 u7 7) u70 70) u71 71),Z2807,Z2807⟩,⟨Z3649,Z7529,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3877,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1450 96),Z5508,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2237,(R Z6340 u77 77),Z2237,Z2237⟩,⟨(R Z3049 u121 121),(R (R (R Z7079 u7 7) u71 71) u77 77),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4735,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1624,Z5747,Z1624,Z1624⟩,⟨(R u112 Z2390 112),Z6588,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3252,(R (R Z7168 u7 7) u71 71),Z3252,Z3252⟩⟩,⟨⟨Z1114,Z5093,Z1114,Z1114⟩,⟨Z1839,Z5862,Z1839,Z1839⟩,⟨(R u113 Z2615 113),(R Z6783 u77 77),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3491,(R Z7440 u77 77),Z3491,Z3491⟩⟩,⟨⟨Z1325,Z5267,Z1325,Z1325⟩,⟨(R u112 Z2067 112),(R (R Z6106 u7 7) u71 71),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2837,(R (R Z6943 u70 70) u77 77),Z2837,Z2837⟩,⟨Z3703,Z7617,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3767,(R Z7735 u116 116),(R u1 Z45 1)⟩,⟨Z1360,Z5368,Z1360,Z1360⟩,⟨Z2142,(R (R Z6144 u7 7) u71 71),Z2142,Z2142⟩,⟨Z2959,(R Z6990 u70 70),Z2959,Z2959⟩⟩,⟨⟨Z565,Z4333,Z565,Z565⟩,⟨(R u85 Z1510 85),Z5586,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u112 Z2280 112),Z6422,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z7103 u7 7) u71 71),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4875,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u96 Z1652 96),Z5785,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2436 112),(R Z6669 u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3322,Z7353,Z3322,Z3322⟩⟩,⟨⟨(R u85 Z1185 85),Z5143,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1924,(R Z5969 u77 77),Z1924,Z1924⟩,⟨Z2750,Z6836,Z2750,Z2750⟩,⟨Z3555,(R Z7469 u77 77),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3829,Z7768,(R (R Z190 u66 66) u67 67)⟩,⟨Z1398,Z5403,Z1398,Z1398⟩,⟨(R u74 Z2182 74),Z6268,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R Z2993 u121 121),(R Z7020 u70 70),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4517,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1549 96),Z5681,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u37 Z2315 37),(R Z6510 u116 116),(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3165,(R (R Z7132 u7 7) u71 71),Z3165,Z3165⟩⟩,⟨⟨Z999,Z4932,Z999,Z999⟩,⟨Z1750,Z5814,Z1750,Z1750⟩,⟨(R u112 Z2474 112),(R (R Z6716 u70 70) u77 77),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3392,(R Z7386 u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u96 Z1232 96),Z5184,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u37 Z1980 37),Z6022,(R u37 Z1980 37),(R u37 Z1980 37)⟩,⟨Z2778,(R (R (R (R Z6886 u7 7) u70 70) u71 71) u77 77),Z2778,Z2778⟩,⟨Z3617,(R Z7486 u77 77),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z377 u7 7),Z3861,Z7831,(R Z377 u7 7)⟩,⟨(R u32 Z1419 32),Z5472,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2225,(R Z6305 u77 77),Z2225,Z2225⟩,⟨Z3031,(R (R Z7065 u7 7) u71 71),Z3031,Z3031⟩⟩,⟨⟨(R Z773 u77 77),Z4677,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u32 Z1581 32),Z5727,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2362 48),Z6556,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3223,(R (R Z7156 u7 7) u71 71),Z3223,Z3223⟩⟩,⟨⟨(R Z1040 u116 116),Z5064,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1799,Z5836,Z1799,Z1799⟩,⟨(R u113 Z2511 113),(R (R Z6739 u7 7) u71 71),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3449,(R Z7416 u77 77),Z3449,Z3449⟩⟩,⟨⟨Z1281,Z5252,Z1281,Z1281⟩,⟨(R u48 Z2038 48),(R Z6073 u70 70),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2819,(R Z6927 u70 70),Z2819,Z2819⟩,⟨Z3660,Z7581,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u74 (R Z511 u66 66) 74),Z3881,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1457 96),Z5538,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2241,Z6352,Z2241,Z2241⟩,⟨Z3066,(R (R Z7084 u7 7) u71 71),Z3066,Z3066⟩⟩,⟨⟨Z897,Z4752,Z897,Z897⟩,⟨(R u32 Z1631 32),Z5751,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2404 48),(R Z6630 u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3261,(R (R Z7172 u7 7) u71 71),Z3261,Z3261⟩⟩,⟨⟨(R u85 Z1122 85),Z5110,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1848,Z5866,Z1848,Z1848⟩,⟨Z2645,(R Z6788 u77 77),Z2645,Z2645⟩,⟨Z3500,(R Z7444 u77 77),Z3500,Z3500⟩⟩,⟨⟨(R Z1331 u10 10),Z5288,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u112 Z2074 112),(R (R Z6113 u7 7) u71 71),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2841,(R Z6948 u70 70),Z2841,Z2841⟩,⟨Z3708,Z7629,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨Z156,Z3774,(R Z7748 u116 116),Z156⟩,⟨Z1375,Z5372,Z1375,Z1375⟩,⟨(R Z2161 u10 10),(R (R Z6152 u7 7) u71 71),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6998 u70 70),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z593 74),Z4361,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1521 32),Z5622,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2287 112),Z6432,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3133,(R (R Z7118 u7 7) u71 71),Z3133,Z3133⟩⟩,⟨⟨Z971,Z4900,Z971,Z971⟩,⟨(R u96 Z1656 96),Z5792,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2457 48),Z6680,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3327,Z7358,Z3327,Z3327⟩⟩,⟨⟨(R Z1199 u71 71),Z5147,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u37 Z1934 37),Z5986,(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨(R (R Z2757 u50 50) u53 53),Z6846,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3564,(R Z7473 u77 77),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z260,Z3842,Z7781,Z260⟩,⟨Z1403,Z5410,Z1403,Z1403⟩,⟨Z2200,Z6276,Z2200,Z2200⟩,⟨(R Z2997 u121 121),(R Z7029 u70 70),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R Z694 u10 10),Z4593,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1559 96),Z5692,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R (R Z2343 u77 77) u101 101),Z6524,(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨Z3180,(R (R Z7136 u7 7) u71 71),Z3180,Z3180⟩⟩,⟨⟨Z1015,Z5007,Z1015,Z1015⟩,⟨(R (R Z1761 u66 66) u97 97),Z5823,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2478 112),(R Z6721 u70 70),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3397,(R Z7400 u77 77),Z3397,Z3397⟩⟩,⟨⟨(R u96 Z1241 96),Z5192,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2002 u7 7),(R (R (R Z6031 u7 7) u70 70) u71 71),(R Z2002 u7 7),(R Z2002 u7 7)⟩,⟨Z2783,(R (R (R Z6891 u7 7) u70 70) u71 71),Z2783,Z2783⟩,⟨Z3632,Z7492,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),Z3866,(R Z7842 u116 116),(R (R Z401 u70 70) u71 71)⟩,⟨(R u32 Z1426 32),Z5479,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2229,(R Z6316 u77 77),Z2229,Z2229⟩,⟨Z3035,(R (R (R Z7069 u7 7) u71 71) u77 77),Z3035,Z3035⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4697,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1601 96),Z5733,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2376 112),Z6564,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3233,(R (R (R Z7160 u7 7) u71 71) u116 116),Z3233,Z3233⟩⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),Z5068,(R u85 (R u69 Z1076 69) 85),(R u85 (R u69 Z1076 69) 85)⟩,⟨(R (R Z1814 u67 67) u97 97),Z5849,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u113 Z2555 113),(R (R Z6744 u7 7) u71 71),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3456,(R Z7420 u77 77),Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5259,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨(R u48 Z2045 48),(R Z6084 u70 70),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2827,(R (R Z6933 u70 70) u77 77),Z2827,Z2827⟩,⟨Z3668,Z7596,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z522,Z3885,Z522,Z522⟩,⟨Z1473,Z5560,Z1473,Z1473⟩,⟨(R u48 Z2249 48),(R Z6380 u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3078,(R (R (R Z7089 u7 7) u71 71) u116 116),Z3078,Z3078⟩⟩,⟨⟨(R Z908 u50 50),Z4773,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u32 Z1638 32),Z5763,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2408 48),Z6638,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7297 u77 77),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u85 Z1130 85),Z5116,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R Z1865 u116 116),Z5871,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6792 u77 77),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3508,(R Z7449 u77 77),Z3508,Z3508⟩⟩,⟨⟨Z1338,Z5301,Z1338,Z1338⟩,⟨Z2084,(R (R Z6118 u7 7) u71 71),Z2084,Z2084⟩,⟨Z2865,(R Z6962 u70 70),Z2865,Z2865⟩,⟨Z3716,Z7690,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3800,(R Z7754 u116 116),Z160⟩,⟨Z1382,Z5387,Z1382,Z1382⟩,⟨Z2167,(R (R Z6160 u7 7) u71 71),Z2167,Z2167⟩,⟨Z2985,(R (R Z7003 u70 70) u116 116),Z2985,Z2985⟩⟩,⟨⟨(R u74 Z606 74),Z4405,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1531 32),Z5649,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u37 Z2303 37),Z6440,(R u37 Z2303 37),(R u37 Z2303 37)⟩,⟨(R Z3152 u121 121),(R (R Z7123 u7 7) u71 71),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z4909,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1723,Z5801,Z1723,Z1723⟩,⟨(R u48 Z2465 48),Z6692,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3335,Z7365,Z3335,Z3335⟩⟩,⟨⟨(R u32 Z1210 32),Z5165,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1967,Z5996,Z1967,Z1967⟩,⟨Z2768,Z6854,Z2768,Z2768⟩,⟨Z3577,(R (R Z7477 u77 77) u116 116),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z265,Z3852,Z7789,Z265⟩,⟨Z1408,Z5414,Z1408,Z1408⟩,⟨Z2208,Z6288,Z2208,Z2208⟩,⟨Z3006,(R (R Z7055 u7 7) u71 71),Z3006,Z3006⟩⟩,⟨⟨Z736,Z4613,Z736,Z736⟩,⟨(R u32 Z1573 32),Z5701,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R (R Z2347 u77 77) u101 101),Z6536,(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3189,(R (R Z7141 u7 7) u71 71),Z3189,Z3189⟩⟩,⟨⟨Z1021,Z5056,Z1021,Z1021⟩,⟨Z1770,Z5827,Z1770,Z1770⟩,⟨(R u112 Z2482 112),(R Z6729 u70 70),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3432,(R (R Z7405 u77 77) u116 116),Z3432,Z3432⟩⟩,⟨⟨(R u96 Z1247 96),Z5213,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2025 u71 71) u101 101),(R Z6046 u70 70),(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,⟨Z2787,(R (R (R Z6896 u7 7) u70 70) u71 71),Z2787,Z2787⟩,⟨Z3641,Z7522,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u74 Z497 74),Z3873,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1440 96),Z5488,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2233,(R (R Z6326 u77 77) u116 116),Z2233,Z2233⟩,⟨Z3045,(R (R (R Z7075 u7 7) u71 71) u77 77),Z3045,Z3045⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4717,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1605 96),Z5743,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2386 112),Z6576,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3248,(R (R Z7164 u7 7) u71 71),Z3248,Z3248⟩⟩,⟨⟨(R u85 Z1083 85),Z5072,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1821,Z5856,Z1821,Z1821⟩,⟨(R Z2574 u116 116),(R Z6764 u77 77),(R Z2574 u116 116),(R Z2574 u116 116)⟩,⟨Z3465,(R Z7435 u77 77),Z3465,Z3465⟩⟩,⟨⟨Z1311,Z5263,Z1311,Z1311⟩,⟨(R u112 Z2058 112),(R Z6094 u70 70),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2833,(R (R Z6939 u70 70) u77 77),Z2833,Z2833⟩,⟨Z3686,Z7604,Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z545,Z4041,Z545,Z545⟩,⟨(R Z1487 u21 21),Z5566,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u48 Z2259 48),Z6396,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3101,(R (R Z7093 u7 7) u71 71),Z3101,Z3101⟩⟩,⟨⟨Z927,Z4779,Z927,Z927⟩,⟨(R u96 Z1644 96),Z5767,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2428 112),Z6646,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7302 u77 77),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1148,Z5133,Z1148,Z1148⟩,⟨(R Z1869 u116 116),(R Z5930 u116 116),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2712 113),Z6808,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3528,(R Z7454 u77 77),Z3528,Z3528⟩⟩,⟨⟨(R u74 Z1343 74),Z5306,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2110,(R (R Z6128 u7 7) u71 71),Z2110,Z2110⟩,⟨Z2876,(R Z6969 u70 70),Z2876,Z2876⟩,⟨Z3758,Z7701,Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32620 ok32620)
